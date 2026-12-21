"""Static checks for the moonsmt documentation site and repository wiring.

Run from the repository root: python3 scripts/check_site.py
Exits nonzero with a list of failures when a page, asset, link, style rule,
interface anchor or workflow detail drifts from the site contract.
"""

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOCS = ROOT / "docs"
PAGES = ["index.html", "guide.html", "api.html", "demo.html"]
REPO_URL = "https://github.com/moonbitstack/moonsmt"
PACKAGES = [
    ("moonsmt", "src"),
    ("ir", "src/ir"),
    ("smtlib", "src/smtlib"),
    ("sat", "src/sat"),
    ("euf", "src/euf"),
    ("dl", "src/dl"),
    ("lra", "src/lra"),
    ("lia", "src/lia"),
    ("bv", "src/bv"),
    ("str", "src/str"),
    ("proof", "src/proof"),
    ("pre", "src/pre"),
    ("maxsat", "src/maxsat"),
    ("asp", "src/asp"),
    ("fp", "src/fp"),
    ("arr", "src/arr"),
    ("dt", "src/dt"),
    ("icp", "src/icp"),
    ("nra", "src/nra"),
    ("nia", "src/nia"),
    ("qe", "src/qe"),
    ("omt", "src/omt"),
    ("verify", "src/verify"),
    ("sl", "src/sl"),
    ("laws", "src/laws"),
]
failures = []


def fail(message):
    failures.append(message)


def read(path):
    return path.read_text(encoding="utf-8")


def anchor_ids(text):
    return set(re.findall(r'\bid="([^"]+)"', text))


def check_page(page):
    path = DOCS / page
    if not path.exists():
        fail(f"missing page docs/{page}")
        return
    text = read(path)
    label = f"docs/{page}"
    if not text.lstrip().lower().startswith("<!doctype html>"):
        fail(f"{label}: missing <!doctype html>")
    if '<html lang="en" data-lang="en">' not in text:
        fail(f"{label}: root must be <html lang=\"en\" data-lang=\"en\">")
    for needle, name in [
        ('name="viewport"', "viewport meta"),
        ('<meta name="description"', "description meta"),
        ("<title>", "title"),
        ("assets/site.css", "stylesheet link"),
        ("assets/pages.css", "page stylesheet link"),
        ('src="assets/theme.js"', "theme script"),
        ('src="assets/site.js"', "site script"),
        ('src="assets/logo.svg"', "header logo"),
        ("data-lang-toggle", "language toggle"),
        ("data-theme-choice", "theme choices"),
        ("data-tz-list", "time zone list"),
    ]:
        if needle not in text:
            fail(f"{label}: missing {name}")
    if '<link rel="icon" type="image/svg+xml" href="data:image/svg+xml,' not in text:
        fail(f"{label}: favicon must be an SVG data URI")
    icon = re.search(r'<link rel="icon"[^>]*href="([^"]+)"', text)
    if icon:
        uri = icon.group(1)
        if "%3Csvg" not in uri or "xmlns='http://www.w3.org/2000/svg'" not in uri:
            fail(f"{label}: favicon data URI must carry xmlns with single quotes")
    header = re.search(r"<header class=\"site-head\">.*?</header>", text, re.S)
    footer = re.search(r"<footer class=\"site-foot\">.*?</footer>", text, re.S)
    if not header:
        fail(f"{label}: missing site header")
    else:
        nav = header.group(0)
        for href in ("./", "guide.html", "api.html", "demo.html"):
            if f'href="{href}"' not in nav:
                fail(f"{label}: header nav missing {href}")
        if REPO_URL not in nav:
            fail(f"{label}: header missing repository link")
        if f'aria-current="page"' not in nav:
            fail(f"{label}: header nav has no current page marker")
    if not footer:
        fail(f"{label}: missing site footer")
    else:
        foot = footer.group(0)
        for needle in (REPO_URL, "guide.html", "api.html", "demo.html", "mooncakes.io/docs/moonbitstack/moonsmt"):
            if needle not in foot:
                fail(f"{label}: footer missing {needle}")
    if text.count(REPO_URL) < 2:
        fail(f"{label}: repository entry must appear in header and footer")
    if page in ("index.html", "demo.html"):
        if 'src="assets/solver.js"' not in text:
            fail(f"{label}: live solver script missing")
        if "data-solver" not in text or "data-script" not in text:
            fail(f"{label}: live solver markup missing")
    if page == "demo.html":
        if "data-certificates" not in text or 'data-cert="drat"' not in text:
            fail(f"{label}: independent certificate cards missing")
    if page == "guide.html":
        blocks = re.findall(r'<pre\b[^>]*\bdata-lang="mbt"[^>]*>', text)
        if len(blocks) < 10:
            fail(f"{label}: expected at least 10 compilable guide snippets, found {len(blocks)}")
        if text.count('output-block') < 8:
            fail(f"{label}: guide chapters need real output blocks")
    # Every local href/src must resolve; fragments in local pages must exist.
    for match in re.finditer(r'\b(?:href|src)="([^"]+)"', text):
        target = match.group(1)
        if target.startswith(("http://", "https://", "mailto:", "data:", "javascript:")):
            continue
        if target.startswith("#"):
            if target[1:] and target[1:] not in anchor_ids(text):
                fail(f"{label}: missing local anchor {target}")
            continue
        path_part, _, fragment = target.partition("#")
        if not path_part:
            continue
        resource = (DOCS / path_part).resolve()
        if not resource.exists():
            fail(f"{label}: broken local link {target}")
            continue
        if fragment and resource.suffix == ".html":
            if fragment not in anchor_ids(read(resource)):
                fail(f"{label}: missing anchor {target}")


def check_assets():
    logo = DOCS / "assets" / "logo.svg"
    if not logo.exists():
        fail("missing docs/assets/logo.svg")
    else:
        svg = read(logo)
        if "<svg" not in svg or "xmlns=" not in svg:
            fail("logo.svg must be a namespaced SVG")
        if "<rect" in svg:
            fail("logo.svg must not fall back to a boxed rectangle")
        if not re.search(r"<path[^>]*d=\"[^\"]*[Cc]", svg):
            fail("logo.svg needs smooth cubic curve paths")
    for css_file in (DOCS / "assets" / "site.css", DOCS / "assets" / "pages.css"):
        if not css_file.exists():
            fail(f"missing docs/assets/{css_file.name}")
    css = read(DOCS / "assets" / "site.css") + "\n" + read(DOCS / "assets" / "pages.css")
    clean = re.sub(r"/\*.*?\*/", "", css, flags=re.S)
    if "font-variant-ligatures: no-contextual" not in clean:
        fail("site.css: disable contextual ligatures")
    if "prefers-reduced-motion" not in clean:
        fail("site.css: reduced-motion media query missing")
    if "-webkit-user-select: none" not in clean or "user-select: none" not in clean:
        fail("site.css: global non-selectable sheet rule missing")
    if "user-select: text" not in clean:
        fail("site.css: editable/code selection exception missing")
    if "-webkit-user-drag: none" not in clean:
        fail("site.css: image drag guard missing")
    if "html::-webkit-scrollbar" not in clean or "pre::-webkit-scrollbar" not in clean:
        fail("site.css: custom webkit scrollbars missing")
    if "html.at-top::-webkit-scrollbar-thumb" not in clean:
        fail("site.css: top-hiding page scrollbar thumb missing")
    # scrollbar-width / scrollbar-color may appear only inside the guarded block.
    without_guard = []
    index = 0
    guard_re = re.compile(r"@supports\s+not\s+selector\(::-webkit-scrollbar\)\s*\{")
    while True:
        match = guard_re.search(clean, index)
        if not match:
            without_guard.append(clean[index:])
            break
        without_guard.append(clean[index : match.start()])
        depth = 0
        pos = match.end() - 1
        while pos < len(clean):
            if clean[pos] == "{":
                depth += 1
            elif clean[pos] == "}":
                depth -= 1
                if depth == 0:
                    pos += 1
                    break
            pos += 1
        guard_body = clean[match.end() : pos - 1]
        if "scrollbar-width" not in guard_body or "scrollbar-color" not in guard_body:
            fail("site.css: fallback guard must declare scrollbar-width and scrollbar-color")
        index = pos
    outside = "".join(without_guard)
    for token in ("scrollbar-width", "scrollbar-color"):
        if token in outside:
            fail(f"site.css: {token} must appear only inside @supports not selector(::-webkit-scrollbar)")
    # No single-side colour bar combined with rounded corners in one rule.
    for block in re.finditer(r"([^{}]+)\{([^{}]*)\}", clean):
        selector = block.group(1).strip().splitlines()[-1].strip()
        body = block.group(2)
        if ("border-left" in body or "border-top" in body) and "border-radius" in body:
            fail(f"site.css: single-side border with border-radius in `{selector}`")
    if "grid-template-columns" not in clean:
        fail("site.css: responsive grid not defined")
    for js in ("theme.js", "site.js", "solver.js", "samples.js"):
        if not (DOCS / "assets" / js).exists():
            fail(f"missing docs/assets/{js}")
    theme = read(DOCS / "assets" / "theme.js")
    for needle in (
        "system",
        "light",
        "dark",
        "scheduled",
        "sessionStorage",
        "prefers-color-scheme",
        "navigator.languages",
        "Intl.DateTimeFormat",
        "hourCycle",
    ):
        if needle not in theme:
            fail(f"theme.js missing {needle}")
    site = read(DOCS / "assets" / "site.js")
    for needle in ("dragstart", "selectstart", "ctrlKey", "metaKey", "toLowerCase()"):
        if needle not in site:
            fail(f"site.js missing selection guard token {needle}")
    if "supportedValuesOf" not in site:
        fail("site.js missing IANA zone enumeration")
    solver = read(DOCS / "assets" / "solver.js")
    if "../engine/moonsmt.js" not in solver:
        fail("solver.js must import the compiled engine from ../engine/moonsmt.js")
    if "solve_smt2" not in solver or "certificates" not in solver:
        fail("solver.js must call the compiled solve_smt2 and certificates exports")
    if "fetch(" in solver or "eval(" in solver:
        fail("solver.js must not fetch or evaluate substitute solver logic")


def check_readme_skill_and_wiring():
    readme = read(ROOT / "README.md")
    if "docs/assets/logo.svg" not in readme:
        fail("README.md: logo is not wired at the top")
    for url in (
        "https://moonbitstack.github.io/moonsmt/",
        "https://moonbitstack.github.io/moonsmt/guide.html",
        "https://moonbitstack.github.io/moonsmt/api.html",
        "https://mooncakes.io/docs/moonbitstack/moonsmt",
    ):
        if url not in readme:
            fail(f"README.md: missing entry {url}")
    for marker in ("CHANGE-ME", "greet.mbt", "TODO"):
        if marker in readme:
            fail(f"README.md: leftover {marker}")
    skill = ROOT / "docs" / "skills" / "moonsmt" / "SKILL.md"
    if not skill.exists():
        fail("missing docs/skills/moonsmt/SKILL.md")
    else:
        skill_text = read(skill)
        if not skill_text.startswith("---\nname: moonsmt\n"):
            fail("SKILL.md: frontmatter must start with name: moonsmt")
        if "description:" not in skill_text.split("---")[1]:
            fail("SKILL.md: description missing from frontmatter")
    moonignore = read(ROOT / ".moonignore")
    if "src/examples/" not in moonignore:
        fail(".moonignore must exclude src/examples/")
    gitignore = read(ROOT / ".gitignore")
    if "docs/engine/" not in gitignore:
        fail(".gitignore must ignore docs/engine/")
    browser_pkg = ROOT / "src" / "examples" / "browser" / "moon.pkg"
    if not browser_pkg.exists():
        fail("missing src/examples/browser/moon.pkg")
    else:
        pkg = read(browser_pkg)
        for needle in ('pkgtype(kind: "foreign_library")', '"format": "esm"', 'supported_targets = "js"'):
            if needle not in pkg:
                fail(f"browser moon.pkg missing {needle}")
    workflow = ROOT / ".github" / "workflows" / "docs.yml"
    if not workflow.exists():
        fail("missing .github/workflows/docs.yml")
    else:
        yml = read(workflow)
        for needle in (
            "name: Docs",
            "ubuntu-26.04",
            "actions/configure-pages@v6",
            "actions/upload-pages-artifact@v5",
            "actions/deploy-pages@v5",
            "docs/engine",
            "gen_api.py",
            "check_snippets.py",
            "check_site.py",
            "check_engine.mjs",
        ):
            if needle not in yml:
                fail(f"docs.yml missing {needle}")
    for script in ("gen_api.py", "check_snippets.py", "check_site.py", "check_engine.mjs"):
        if not (ROOT / "scripts" / script).exists():
            fail(f"missing scripts/{script}")


def check_api_completeness():
    api = DOCS / "api.html"
    if not api.exists():
        fail("missing docs/api.html")
        return
    text = read(api)
    ids = anchor_ids(text)
    for pkg, folder in PACKAGES:
        if f"pkg-{pkg}" not in ids:
            fail(f"api.html: missing package section pkg-{pkg}")
        mbti = ROOT / folder / "pkg.generated.mbti"
        if not mbti.exists():
            fail(f"missing {folder}/pkg.generated.mbti")
            continue
        for line in read(mbti).splitlines():
            match = re.match(
                r"pub(?:\((?:all|open)\))?\s+(?:fn|let|struct|enum|suberror|trait|type)\s+"
                r"(?:\[[^\]]*\]\s+)?([A-Za-z_]\w*(?:::[A-Za-z_]\w*)?)",
                line,
            )
            if match:
                name = match.group(1)
                expected = f"{pkg}-{name.replace('::', '-').lower()}"
                if expected not in ids:
                    fail(f"api.html: missing interface anchor {expected} ({name})")
            using = re.match(r"pub using @\w+\s*\{(.*)\}", line)
            if using:
                for part in using.group(1).split(","):
                    pieces = part.strip().split()
                    if not pieces:
                        continue
                    name = pieces[-1]
                    expected = f"{pkg}-{name.replace('::', '-').lower()}"
                    if expected not in ids:
                        fail(f"api.html: missing re-export anchor {expected}")
    for anchor in ("pkg-moonsmt", "pkg-ir", "pkg-sat", "pkg-smtlib"):
        if anchor not in ids:
            fail(f"api.html: missing {anchor}")


def main():
    for page in PAGES:
        check_page(page)
    check_assets()
    check_readme_skill_and_wiring()
    check_api_completeness()
    if failures:
        for line in failures:
            print(f"FAIL {line}")
        print(f"{len(failures)} site check(s) failed.")
        return 1
    print(f"site check passed: {len(PAGES)} pages, assets, links, styles and API anchors.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
