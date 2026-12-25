"""Write docs/api.html from each package's interface file and the `///`
comments in its sources, so the reference follows the code. Usage:
python scripts/gen_api.py, from the repository root."""

import html
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent

# Logical order: root entry first, then IR and front end, then trying the
# theories, the SAT core, proof checking and the formal laws.
PACKAGES = [
    (
        "moonsmt",
        "src",
        "Root entry: run SMT-LIB scripts, parse DIMACS and reach the re-exported IR types.",
        "根入口：执行 SMT-LIB 脚本、解析 DIMACS，并访问重导出的 IR 类型。",
    ),
    (
        "ir",
        "src/ir",
        "Hash-consed term DAG, sorts, values, deterministic budgets and the theory propagation contract.",
        "哈希驻留项 DAG、排序、值、确定性预算与理论传播契约。",
    ),
    (
        "smtlib",
        "src/smtlib",
        "SMT-LIB v2.6 and DIMACS front ends, the incremental SmtContext and DPLL(T) dispatch.",
        "SMT-LIB v2.6 与 DIMACS 前端、增量 SmtContext 与 DPLL(T) 分派。",
    ),
    (
        "sat",
        "src/sat",
        "Deterministic CDCL SAT with assumptions, scopes, DRAT tracing and IPASIR-UP theory propagation.",
        "确定性 CDCL SAT：假设、作用域、DRAT 痕迹与 IPASIR-UP 理论传播。",
    ),
    (
        "euf",
        "src/euf",
        "Congruence closure for quantifier-free uninterpreted functions and sorts.",
        "面向无量词未解释函数与排序的同余闭包。",
    ),
    (
        "dl",
        "src/dl",
        "Difference logic with Bellman-Ford shortest paths, negative-cycle witnesses and SCC clusters.",
        "差分逻辑：Bellman-Ford 最短路、负环见证与强连通分量聚类。",
    ),
    (
        "lra",
        "src/lra",
        "Exact rational simplex over DeltaRational and the Farkas certificate verifier.",
        "基于 DeltaRational 的精确有理数单纯形与 Farkas 证书核验器。",
    ),
    (
        "lia",
        "src/lia",
        "Branch-and-bound integer linear arithmetic built on the rational core.",
        "构建于有理数核之上的分支定界整数线性算术。",
    ),
    (
        "bv",
        "src/bv",
        "Bit-blasting encoder and decoder from fixed-width bit-vectors into CDCL clauses.",
        "定宽位向量到 CDCL 子句的位爆破编码与解码。",
    ),
    (
        "str",
        "src/str",
        "String and regular-language constraints plus SMT-LIB and Unicode helpers.",
        "字符串与正则语言约束，附 SMT-LIB 与 Unicode 辅助函数。",
    ),
    (
        "proof",
        "src/proof",
        "Independent term evaluation, model validation and DRAT/LRAT/Alethe/SOS proof checking.",
        "独立项求值、模型核验与 DRAT/LRAT/Alethe/SOS 证书检查。",
    ),
    (
        "pre",
        "src/pre",
        "Reversible preprocessing with ModelConverter undo stack.",
        "带 ModelConverter 逆变换栈的可逆预处理器。",
    ),
    (
        "maxsat",
        "src/maxsat",
        "Weighted partial MaxSAT solver over CDCL with relaxation counters.",
        "基于 CDCL 的加权部分 MaxSAT 求解器。",
    ),
    (
        "asp",
        "src/asp",
        "Answer Set Programming (ASPIF) stable model solver via Clark completion and reduct check.",
        "基于 Clark 完备与约简核验的回答集编程（ASPIF）稳定模型求解器。",
    ),
    (
        "fp",
        "src/fp",
        "IEEE-754 floating-point theory values, exact conversion and non-associativity witnesses.",
        "IEEE-754 浮点理论值、精确有理转换与结合律失效反例构造。",
    ),
    (
        "arr",
        "src/arr",
        "Extensional array theory solver (QF_AX) with McCarthy read-over-write rules.",
        "外延数组理论（QF_AX）与 McCarthy 读写公理求解器。",
    ),
    (
        "dt",
        "src/dt",
        "Algebraic datatype solver (QF_DT) with injectivity, disjointness and occurs-check.",
        "代数数据类型（QF_DT）单射、互斥与无环检查求解器。",
    ),
    (
        "icp",
        "src/icp",
        "Interval constraint propagation with ReasonedBox premise tracking.",
        "带前提文字解释的区间约束传播器 ReasonedBox。",
    ),
    (
        "nra",
        "src/nra",
        "Nonlinear real arithmetic core with Sturm sequences and root isolation.",
        "非线性实数算术核心：Sturm 序列与实根隔离。",
    ),
    (
        "nia",
        "src/nia",
        "Nonlinear integer arithmetic solver combining linear screening and exact search.",
        "非线性整数算术求解器：线性初筛与精确搜索。",
    ),
    (
        "qe",
        "src/qe",
        "Quantifier elimination for Presburger arithmetic, real quadratics and QBF.",
        "Presburger 算术、实二次型与 QBF 量词消去。",
    ),
    (
        "omt",
        "src/omt",
        "Optimization Modulo Theories over integer linear arithmetic and bounded model counting.",
        "模理论优化（OMT）与有界整数模型计数。",
    ),
    (
        "verify",
        "src/verify",
        "Bounded model checking, k-induction and IC3/PDR inductive invariant synthesis.",
        "有界模型检验、k-归纳与 IC3/PDR 归纳不变量合成。",
    ),
    (
        "sl",
        "src/sl",
        "Symbolic heap separation logic satisfiability and entailment solver.",
        "符号堆分离逻辑可满足性与蕴含求解器。",
    ),
    (
        "laws",
        "src/laws",
        "Formally proved status-code, scope-depth and budget-remaining laws.",
        "形式化证明的状态码、作用域深度与预算剩余律。",
    ),
]
SHORT = {pkg: pkg for pkg, _, _, _ in PACKAGES}
ALIAS_TO_PKG = {pkg: pkg for pkg in SHORT}

DECL = re.compile(
    r"^(?:pub(?:\((?:all|open)\))?\s+)?(fn|let|struct|enum|suberror|trait|type)\s+"
    r"(?:\[[^\]]*\]\s+)?([A-Za-z_]\w*(?:::[A-Za-z_]\w*)?)"
)
TRAIT_METHOD = re.compile(r"^fn\s+(\w+)\s*\(")
USING = re.compile(r"^pub using @(\w+)\s*\{(.*)\}$")


def docs_of(folder):
    """Collect `///` doc comments keyed by declaration name, including trait
    method names as `Trait::method`."""
    out = {}
    for path in sorted((ROOT / folder).glob("*.mbt")):
        if path.name.endswith(("_test.mbt", "_wbtest.mbt")):
            continue
        pending = []
        trait = None
        for line in path.read_text(encoding="utf-8").splitlines():
            stripped = line.strip()
            if stripped == "///|":
                pending = []
                continue
            if stripped.startswith("///"):
                pending.append(stripped[3:].strip())
                continue
            if not stripped or stripped.startswith("#"):
                continue
            if trait is not None:
                method = TRAIT_METHOD.match(stripped)
                if method:
                    text = "\n".join(pending).strip()
                    if text:
                        out[f"{trait}::{method.group(1)}"] = text
                    pending = []
                    continue
                if stripped.startswith("}"):
                    trait = None
                if not stripped.startswith("fn "):
                    pending = []
                continue
            match = DECL.match(line)
            if match:
                kind, name = match.group(1), match.group(2)
                if line.startswith("pub") or line.lstrip().startswith("pub") or kind == "struct":
                    text = "\n".join(pending).strip()
                    if text:
                        out[name] = text
                pending = []
                if kind == "trait" and line.rstrip().endswith("{"):
                    trait = name
                continue
            if stripped:
                pending = []
    return out


class Item:
    def __init__(self, kind, name, sig, attrs=None):
        self.kind = kind
        self.name = name
        self.sig = sig
        self.attrs = attrs or []
        self.fields = []
        self.variants = []
        self.methods = []
        self.implements = []
        self.origin = None
        self.origin_kind = None
        self.reexport = False


def parse_mbti(folder, docs):
    """Parse one `pkg.generated.mbti`, attaching source docs and members."""
    path = ROOT / folder / "pkg.generated.mbti"
    lines = path.read_text(encoding="utf-8").splitlines()
    items = []
    by_name = {}
    impls = {}
    pending_attrs = []
    derives = []
    index = 0
    import_depth = 0
    while index < len(lines):
        raw = lines[index]
        line = raw.strip()
        index += 1
        if import_depth:
            import_depth += line.count("{") - line.count("}")
            continue
        if not line or line.startswith("//"):
            continue
        if line == "package" or line.startswith("package "):
            continue
        if line == "import {":
            import_depth = 1
            continue
        if line.startswith("#derive(") and line.endswith(")"):
            parts = line[len("#derive(") : -1].split(",")
            derives.extend(part.strip().split(".")[-1] for part in parts)
            continue
        if line.startswith("#"):
            pending_attrs.append(line)
            continue
        if line.startswith("pub impl "):
            match = re.match(r"pub impl(?:\[[^\]]*\])?\s+([\w:]+)\s+for\s+(\w+)", line)
            if match:
                impls.setdefault(match.group(2), []).append(match.group(1))
            continue
        using = USING.match(line)
        if using:
            alias, body = using.group(1), using.group(2)
            origin_pkg = ALIAS_TO_PKG.get(alias)
            for part in body.split(","):
                token = part.strip()
                if not token:
                    continue
                pieces = token.split()
                if len(pieces) == 2:
                    origin_kind, name = pieces[0], pieces[1]
                else:
                    name, origin_kind = pieces[0], "type"
                item = Item("reexport", name, line, pending_attrs)
                item.origin = origin_pkg or alias
                item.origin_kind = origin_kind
                item.reexport = True
                item.derives = derives
                items.append(item)
                by_name[name] = item
            pending_attrs = []
            derives = []
            continue
        match = re.match(r"pub(?:\((?:all|open)\))?\s+(struct|enum|suberror|trait)\s+(\w+)", line)
        if match:
            kind, name = match.group(1), match.group(2)
            item = Item(kind, name, line, pending_attrs)
            item.derives = derives
            body = []
            while index < len(lines):
                chunk = lines[index].strip()
                index += 1
                if chunk == "}":
                    break
                if chunk and not chunk.startswith("//"):
                    body.append(chunk)
            if kind == "struct":
                item.fields = body
            elif kind in ("enum", "suberror"):
                item.variants = body
            elif kind == "trait":
                item.variants = body
            items.append(item)
            by_name[name] = item
            pending_attrs = []
            derives = []
            continue
        match = re.match(r"(?:pub\s+)?type\s+(\w+)(?:\[[^\]]*\])?\s*(?:=(.*))?$", line)
        if match:
            item = Item("type", match.group(1), line, pending_attrs)
            item.derives = derives
            items.append(item)
            by_name[item.name] = item
            pending_attrs = []
            derives = []
            continue
        match = re.match(r"pub fn(?:\[[^\]]*\])?\s+([A-Za-z_]\w*(?:::[A-Za-z_]\w*)?)", line)
        if match:
            full_name = match.group(1)
            if "::" in full_name:
                owner, method_name = full_name.split("::", 1)
                owner_item = by_name.get(owner)
                if owner_item is None:
                    raise SystemExit(f"gen_api: method {full_name} has no owner in {folder}")
                method = Item("method", full_name, line)
                method.owner = owner
                method.short = method_name
                method.doc = docs.get(full_name, "")
                owner_item.methods.append(method)
            else:
                item = Item("fn", full_name, line, pending_attrs)
                item.derives = derives
                error_like = False
                items.append(item)
                by_name[full_name] = item
            pending_attrs = []
            derives = []
            continue
        match = re.match(r"pub let\s+(\w+)", line)
        if match:
            item = Item("let", match.group(1), line, pending_attrs)
            items.append(item)
            by_name[item.name] = item
            pending_attrs = []
            derives = []
            continue
        if line.startswith("pub "):
            raise SystemExit(f"gen_api: unparsed interface line in {folder}: {raw}")
    for name, traits in impls.items():
        if name in by_name:
            by_name[name].implements = traits
    for item in items:
        if item.kind not in ("method", "reexport"):
            item.doc = docs.get(item.name, "")
            if item.kind == "trait":
                for method in item.variants:
                    match = TRAIT_METHOD.match(method)
                    if match:
                        item.methods.append(
                            {
                                "name": f"{item.name}::{match.group(1)}",
                                "sig": method,
                                "doc": docs.get(f"{item.name}::{match.group(1)}", ""),
                            }
                        )
                item.variants = []
            for method in item.methods:
                if isinstance(method, Item):
                    method.doc = docs.get(method.name, "")
        if item.reexport:
            item.origin_kind = item.origin_kind or "type"
    return items


def inline(text):
    if not text:
        return ""
    escaped = html.escape(text, quote=False)
    return re.sub(r"`([^`]+)`", r"<code>\1</code>", escaped)


def prose(text):
    if not text:
        return ""
    chunks = [chunk.strip() for chunk in re.split(r"\n\s*\n", text.strip()) if chunk.strip()]
    return "".join(f"<p>{inline(chunk)}</p>" for chunk in chunks)


def anchor(pkg, name):
    return f"{pkg}-{name.replace('::', '-').lower()}"


def slug_kind(kind):
    return {
        "fn": "fn",
        "let": "let",
        "struct": "struct",
        "enum": "enum",
        "suberror": "suberror",
        "trait": "trait",
        "type": "type",
        "reexport": "re-export",
    }.get(kind, kind)


def build_index():
    loaded = {}
    for pkg, folder, intro, intro_zh in PACKAGES:
        docs = docs_of(folder)
        loaded[pkg] = (folder, intro, intro_zh, docs, parse_mbti(folder, docs))
    # Origin lookup for explicit `pub using` re-exports and for functions
    # expanded by the interface generator (such as parse_dimacs on the root).
    origin_docs = {}
    for pkg, (_, _, _, _, items) in loaded.items():
        for item in items:
            if item.reexport:
                continue
            origin_docs.setdefault(item.name, []).append((pkg, item))
    missing = []
    for pkg, (_, _, _, docs, items) in loaded.items():
        for item in items:
            if item.kind == "method":
                if not item.doc:
                    missing.append(f"{pkg}.{item.name}")
                continue
            if item.reexport:
                candidates = [
                    (other_pkg, other)
                    for other_pkg, other in origin_docs.get(item.name, [])
                    if other_pkg != pkg
                ]
                selected = None
                for other_pkg, other in candidates:
                    if other_pkg == item.origin:
                        selected = (other_pkg, other)
                        break
                if selected is None and candidates:
                    selected = candidates[0]
                if selected:
                    origin_pkg, origin_item = selected
                    item.origin = origin_pkg
                    item.doc = origin_item.doc
                if not item.doc:
                    missing.append(f"{pkg}.{item.name}")
                continue
            if item.kind == "trait":
                for method in item.methods:
                    if not method["doc"]:
                        missing.append(f"{pkg}.{method['name']}")
            for method in item.methods:
                if isinstance(method, Item) and not method.doc:
                    missing.append(f"{pkg}.{method.name}")
            if not item.doc:
                candidates = [
                    (other_pkg, other)
                    for other_pkg, other in origin_docs.get(item.name, [])
                    if other_pkg != pkg
                ]
                if len(candidates) == 1:
                    other_pkg, other = candidates[0]
                    item.doc = other.doc
                    item.origin = other_pkg
                    if item.kind in ("fn", "let"):
                        item.reexport = True
                        item.origin_kind = "fn"
                if not item.doc:
                    missing.append(f"{pkg}.{item.name}")
    if missing:
        raise SystemExit("gen_api: missing documentation for " + ", ".join(sorted(missing)))
    return loaded


def render():
    loaded = build_index()
    nav, body = [], []
    for pkg, folder, intro, intro_zh, docs, items in (
        (pkg, folder, intro, intro_zh, docs, items)
        for pkg, (folder, intro, intro_zh, docs, items) in loaded.items()
    ):
        route = "moonbitstack/moonsmt" if pkg == "moonsmt" else f"moonbitstack/moonsmt/{pkg}"
        nav.append(f'<details open><summary>{pkg}</summary><ul>')
        for item in items:
            if item.kind in ("fn", "let", "struct", "enum", "suberror", "trait", "type"):
                nav.append(
                    f'<li><a href="#{anchor(pkg, item.name)}">{html.escape(item.name)}</a></li>'
                )
        nav.append("</ul></details>")
        body.append(f'<section class="pkg-section" id="pkg-{pkg}">')
        body.append(
            f'<div class="pkg-head"><h2>{pkg}</h2><span class="route">{route}</span></div>'
        )
        body.append(
            f'<p class="pkg-intro lang-en">{inline(intro)}</p>'
            f'<p class="pkg-intro lang-zh" lang="zh-CN">{inline(intro_zh)}</p>'
        )
        groups = [
            ("Functions", [i for i in items if i.kind in ("fn", "let") and not i.reexport]),
            (
                "Types",
                [i for i in items if i.kind in ("struct", "enum", "suberror", "trait", "type") and not i.reexport],
            ),
            ("Re-exports", [i for i in items if i.reexport]),
        ]
        for title, group_items in groups:
            if not group_items:
                continue
            body.append(f'<div class="api-group"><div class="api-group-title">{title}</div>')
            for item in group_items:
                ident = anchor(pkg, item.name)
                body.append(f'<article class="api-entry" id="{ident}">')
                body.append(
                    f'<div class="api-entry-head"><span class="kind">{slug_kind(item.kind)}</span>'
                    f'<h3>{html.escape(item.name)}</h3></div>'
                )
                if item.reexport:
                    body.append(f'<pre class="sig">{html.escape(item.sig)}</pre>')
                    origin_pkg = item.origin or "moonbitstack/moonsmt"
                    body.append(
                        f'<p class="reexport">Re-exported from '
                        f'<a href="#{anchor(origin_pkg, item.name)}">@{origin_pkg}</a>.</p>'
                    )
                elif item.kind in ("fn", "let", "type"):
                    body.append(f'<pre class="sig">{html.escape(item.sig)}</pre>')
                elif item.kind in ("struct", "enum", "suberror", "trait"):
                    if item.fields:
                        sig = item.sig + "\n" + "\n".join(f"  {field}" for field in item.fields) + "\n}"
                        body.append(f'<pre class="sig">{html.escape(sig)}</pre>')
                    elif item.kind in ("enum", "suberror", "trait"):
                        body.append(f'<pre class="sig">{html.escape(item.sig)}</pre>')
                    else:
                        body.append(f'<pre class="sig">{html.escape(item.sig.rstrip(" {"))}</pre>')
                    if item.kind in ("enum", "suberror") and item.variants:
                        chips = "".join(
                            f"<li><code>{html.escape(v)}</code></li>" for v in item.variants
                        )
                        body.append(f'<ul class="variants">{chips}</ul>')
                traits = []
                if getattr(item, "derives", None):
                    traits.append("derives " + ", ".join(f"<code>{html.escape(name)}</code>" for name in item.derives))
                if item.implements:
                    traits.append("implements " + ", ".join(f"<code>{html.escape(name)}</code>" for name in item.implements))
                if traits:
                    body.append(f'<p class="traits">The type {"; ".join(traits)}.</p>')
                if item.doc:
                    body.append(f'<div class="doc">{prose(item.doc)}</div>')
                for method in item.methods:
                    if isinstance(method, Item):
                        mid = anchor(pkg, method.name)
                        body.append(f'<div class="member" id="{mid}">')
                        body.append(f'<pre class="sig">{html.escape(method.sig)}</pre>')
                        body.append(f'<div class="doc">{prose(method.doc)}</div></div>')
                    else:
                        mid = anchor(pkg, method["name"])
                        body.append(f'<div class="member" id="{mid}">')
                        body.append(f'<pre class="sig">{html.escape(method["sig"])}</pre>')
                        body.append(f'<div class="doc">{prose(method["doc"])}</div></div>')
                body.append("</article>")
            body.append("</div>")
        body.append("</section>")
    template = (ROOT / "scripts" / "api.template.html").read_text(encoding="utf-8")
    page = template.replace("<!-- nav -->", "\n".join(nav)).replace(
        "<!-- body -->", "\n".join(body)
    )
    out = ROOT / "docs" / "api.html"
    out.write_text(page, encoding="utf-8", newline="\n")
    print(f"wrote {out.relative_to(ROOT).as_posix()} ({len(page)} bytes)")


if __name__ == "__main__":
    render()
