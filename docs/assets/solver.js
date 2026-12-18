import { SAMPLES } from "./samples.js";

const $ = (selector, root = document) => root.querySelector(selector);
const $$ = (selector, root = document) => [...root.querySelectorAll(selector)];
const api = window.__moonsmt;
const t = (en, zh) => (api && api.lang === "zh" ? zh : en);

let enginePromise = null;
const loadEngine = () => {
  if (!enginePromise) {
    enginePromise = import("../engine/moonsmt.js").catch((error) => {
      enginePromise = null;
      throw error;
    });
  }
  return enginePromise;
};

const VERDICT = {
  sat: { text: "SAT", subEn: "witness accepted", subZh: "见证已核验" },
  unsat: { text: "UNSAT", subEn: "refuted", subZh: "已反驳" },
  unknown: { text: "UNKNOWN", subEn: "budget/undecided", subZh: "预算内未决" },
  error: { text: "ERROR", subEn: "see report", subZh: "见报告" },
  none: { text: "NO VERDICT", subEn: "no check-sat", subZh: "缺少 check-sat" },
};

const verdictNote = (verdict) => {
  switch (verdict) {
    case "sat":
      return t(
        "Satisfiable. A concrete witness was produced and passed the mandatory ModelValidator gate before sat was returned.",
        "可满足。求解器给出了具体见证，并在返回 sat 前通过强制的 ModelValidator 门禁。",
      );
    case "unsat":
      return t(
        "Unsatisfiable. The clause trail refuted every assertion; DRAT and Farkas checkers can certify the same refutation.",
        "不可满足。子句推导反驳了全部断言；DRAT 与 Farkas 核验器可独立复核同类反驳。",
      );
    case "unknown":
      return t(
        "Unknown. The deterministic work budget ran out before a verdict; raise max_steps or simplify the script.",
        "未决。确定性步数预算耗尽；请提高 max_steps 或简化脚本。",
      );
    case "error":
      return t(
        "The script could not be evaluated. Check declarations, sorts and closing parentheses, then grade it again.",
        "脚本无法求值。请检查变量声明、排序与闭合括号后重新批阅。",
      );
    case "none":
      return t(
        "The script ran but contained no (check-sat) command.",
        "脚本已执行，但其中没有 (check-sat) 命令。",
      );
    default:
      return t("Awaiting a script.", "等待输入脚本。");
  }
};

const isStatus = (value) =>
  value === "sat" || value === "unsat" || value === "unknown";

const paintVerdict = (container, verdict) => {
  const stamp = $("[data-verdict]", container);
  if (!stamp) return;
  const info = VERDICT[verdict] || VERDICT.error;
  const textEl = $("[data-verdict-text]", stamp) || stamp;
  const subEl = $("[data-verdict-sub]", stamp);
  if (textEl) textEl.textContent = info.text;
  if (subEl) subEl.textContent = api && api.lang === "zh" ? info.subZh : info.subEn;
  ["idle", "busy", "sat", "unsat", "unknown", "error", "none"].forEach((name) =>
    stamp.classList.remove(`is-${name}`),
  );
  stamp.classList.add(`is-${verdict}`);
  stamp.classList.remove("pop");
  if (verdict !== "idle" && verdict !== "busy") {
    void stamp.offsetWidth;
    stamp.classList.add("pop");
  }
};

const renderReport = (container, report) => {
  container._report = report;
  const verdict = report.ok ? report.verdict : "error";
  paintVerdict(container, verdict);

  const note = $("[data-verdict-note]", container);
  if (note) note.textContent = verdictNote(verdict);

  const logic = $("[data-logic]", container);
  if (logic) logic.textContent = report.logic || "—";

  const outputsEl = $("[data-outputs]", container);
  if (outputsEl) {
    if (outputsEl.tagName === "PRE") {
      const lines = report.outputs && report.outputs.length
        ? report.outputs
        : report.ok
          ? [t("No command output.", "没有命令输出。")]
          : [report.error || "error"];
      outputsEl.textContent = lines.join("\n");
    } else {
      outputsEl.replaceChildren();
      const outputs = report.outputs || [];
      if (!outputs.length) {
        const li = document.createElement("li");
        li.className = "empty-line";
        li.textContent = report.ok
          ? t("No command output was printed.", "没有命令输出。")
          : report.error || "error";
        outputsEl.append(li);
      } else {
        outputs.forEach((out, index) => {
          const li = document.createElement("li");
          const idx = document.createElement("span");
          idx.className = "out-idx";
          idx.textContent = String(index + 1).padStart(2, "0");
          const body = document.createElement("span");
          body.textContent = out;
          if (isStatus(out)) li.classList.add(`is-${out}`);
          li.append(idx, body);
          outputsEl.append(li);
        });
      }
    }
  }

  const modelEl = $("[data-model]", container);
  if (modelEl) {
    let modelText;
    if (report.model) {
      modelText = report.model;
    } else if (verdict === "sat") {
      modelText = t(
        "No model requested — add (get-model) to inspect the witness.",
        "未请求模型——添加 (get-model) 可查看见证。",
      );
    } else if (verdict === "unsat") {
      modelText = t(
        "No model: the assertions are unsatisfiable.",
        "无模型：断言不可满足。",
      );
    } else if (verdict === "error") {
      modelText = report.error || "—";
    } else {
      modelText = "—";
    }
    modelEl.textContent = modelText;
  }

  const errorEl = $("[data-error]", container);
  if (errorEl) {
    if (report.ok || !report.error) {
      errorEl.hidden = true;
      errorEl.textContent = "";
    } else {
      errorEl.hidden = false;
      errorEl.textContent = report.error;
    }
  }

  const gate = $("[data-gate]", container);
  if (gate) {
    gate.textContent =
      verdict === "sat"
        ? t("ModelValidator · passed", "ModelValidator · 已通过")
        : verdict === "unsat"
          ? t("certificates optional", "证书可选")
          : "—";
  }

  const engineState = $("[data-engine-state]", container);
  if (engineState) {
    engineState.textContent = t(
      "compiled from src/examples/browser",
      "编译自 src/examples/browser",
    );
  }

  const elapsedEl = $("[data-elapsed]", container);
  if (elapsedEl) {
    if (typeof report.ms === "number") {
      const ms = report.ms < 1 ? report.ms.toFixed(2) : report.ms.toFixed(1);
      elapsedEl.textContent = t(`${ms} ms`, `${ms} 毫秒`);
    } else {
      elapsedEl.textContent = "—";
    }
  }
};

const renderEngineOffline = (container) => {
  container._report = null;
  paintVerdict(container, "error");
  const note = $("[data-verdict-note]", container);
  if (note) {
    note.textContent = t(
      "The browser engine is not built yet. The docs workflow compiles src/examples/browser into docs/engine/moonsmt.js.",
      "浏览器引擎尚未构建。文档工作流会把 src/examples/browser 编译为 docs/engine/moonsmt.js。",
    );
  }
  const logic = $("[data-logic]", container);
  if (logic) logic.textContent = "—";
  const outputsEl = $("[data-outputs]", container);
  if (outputsEl) {
    if (outputsEl.tagName === "PRE") {
      outputsEl.textContent = "engine offline";
    } else {
      outputsEl.replaceChildren();
      const li = document.createElement("li");
      li.className = "empty-line";
      li.textContent = "engine offline";
      outputsEl.append(li);
    }
  }
  const modelEl = $("[data-model]", container);
  if (modelEl) modelEl.textContent = "—";
  const errorEl = $("[data-error]", container);
  if (errorEl) {
    errorEl.hidden = false;
    errorEl.textContent =
      "docs/engine/moonsmt.js is missing — run `moon build --target js --release src/examples/browser` and copy browser.js there.";
  }
  const gate = $("[data-gate]", container);
  if (gate) gate.textContent = "—";
};

const wireDesk = (container) => {
  const scriptEl = $("[data-script]", container);
  const gutter = $("[data-script-gutter]", container);
  const tabs = $$("[data-sample]", container);
  const reset = $("[data-reset]", container);
  const runButtons = $$("[data-run]", container);
  const defaultKey = container.dataset.defaultSample || "lia";
  let runSeq = 0;
  let debounce = 0;
  let reportCount = 0;
  let busy = false;

  /* The gutter mirrors line numbers and scroll offset of the script. */
  const paintGutter = () => {
    if (!gutter || !scriptEl) return;
    const lines = scriptEl.value.split("\n").length;
    const numbers = [];
    for (let index = 1; index <= lines; index += 1) numbers.push(index);
    gutter.textContent = numbers.join("\n");
    gutter.scrollTop = scriptEl.scrollTop;
  };

  const setRunState = (text) => {
    $$("[data-run-state]", container).forEach((el) => {
      el.textContent = text;
    });
  };
  const markTab = (key) => {
    tabs.forEach((tab) => {
      const on = tab.dataset.sample === key;
      tab.classList.toggle("is-on", on);
      tab.setAttribute("aria-pressed", on ? "true" : "false");
    });
  };
  const setBusy = (next) => {
    busy = next;
    container.classList.toggle("is-busy", next);
    runButtons.forEach((button) => {
      button.disabled = next;
    });
  };

  const runNow = async () => {
    if (!scriptEl) return;
    if (busy) return;
    const seq = ++runSeq;
    setBusy(true);
    setRunState(t("grading…", "批阅中…"));
    try {
      const engine = await loadEngine();
      const started = performance.now();
      const raw = engine.solve_smt2(scriptEl.value);
      const elapsed = performance.now() - started;
      const report = JSON.parse(raw);
      report.ms = elapsed;
      if (seq !== runSeq) return;
      reportCount += 1;
      const no = $("[data-report-no]", container);
      if (no) no.textContent = String(reportCount).padStart(3, "0");
      renderReport(container, report);
      setRunState(
        report.ok
          ? t(`graded · ${report.outputs.length} output(s)`, `已批阅 · ${report.outputs.length} 条输出`)
          : t("script error", "脚本错误"),
      );
    } catch (error) {
      if (seq !== runSeq) return;
      renderEngineOffline(container);
      setRunState(t("engine offline", "引擎离线"));
    } finally {
      if (seq === runSeq) setBusy(false);
    }
  };

  const loadSample = (key, shouldRun = true) => {
    const sample = SAMPLES[key];
    if (!sample || !scriptEl) return;
    scriptEl.value = sample.script;
    paintGutter();
    markTab(key);
    if (shouldRun) runNow();
  };

  tabs.forEach((tab) => {
    tab.addEventListener("click", () => loadSample(tab.dataset.sample));
  });
  if (reset) {
    reset.addEventListener("click", () => loadSample(defaultKey));
  }
  runButtons.forEach((button) => {
    button.addEventListener("click", () => runNow());
  });
  if (scriptEl) {
    if (!scriptEl.value.trim()) {
      scriptEl.value = (SAMPLES[defaultKey] || SAMPLES.lia).script;
    }
    paintGutter();
    scriptEl.addEventListener("input", () => {
      if (tabs.length) {
        const match = tabs.find(
          (tab) => SAMPLES[tab.dataset.sample]?.script === scriptEl.value,
        );
        markTab(match ? match.dataset.sample : "");
      }
      paintGutter();
      window.clearTimeout(debounce);
      debounce = window.setTimeout(runNow, 380);
    });
    scriptEl.addEventListener(
      "scroll",
      () => {
        if (gutter) gutter.scrollTop = scriptEl.scrollTop;
      },
      { passive: true },
    );
    scriptEl.addEventListener("keydown", (event) => {
      if ((event.ctrlKey || event.metaKey) && event.key === "Enter") {
        event.preventDefault();
        window.clearTimeout(debounce);
        runNow();
      }
    });
  }
  window.addEventListener("moonsmt:lang", () => {
    if (container._report) {
      renderReport(container, container._report);
      setRunState(
        container._report.ok
          ? t(
              `graded · ${container._report.outputs.length} output(s)`,
              `已批阅 · ${container._report.outputs.length} 条输出`,
            )
          : t("script error", "脚本错误"),
      );
    } else {
      setRunState(t("ready", "就绪"));
    }
  });
  markTab(defaultKey);
  setRunState(t("ready", "就绪"));
  window.setTimeout(runNow, 30);
};

$$("[data-solver]").forEach(wireDesk);

/* Independent certificate checks run once on the demo page. */
const certRoot = $("[data-certificates]");
if (certRoot) {
  const paintCerts = (data) => {
    const setCheck = (key, field, ok, extra) => {
      const el = $(`[data-cert="${key}"] [data-check="${field}"]`);
      if (!el) return;
      if (!ok) {
        el.textContent = t("fail", "未通过");
        el.classList.add("is-fail");
        el.classList.remove("is-pass", "is-wait");
        return;
      }
      el.textContent = extra || t("pass", "通过");
      el.classList.add("is-pass");
      el.classList.remove("is-fail", "is-wait");
    };
    const pending = (key, field) => {
      const el = $(`[data-cert="${key}"] [data-check="${field}"]`);
      if (el) {
        el.textContent = "—";
        el.classList.remove("is-pass", "is-fail");
        el.classList.add("is-wait");
      }
    };
    if (!data) {
      ["drat", "farkas", "model"].forEach((key) => {
        ["accepted", "tampered", "steps"].forEach((field) =>
          pending(key, field),
        );
      });
      return;
    }
    setCheck("drat", "accepted", data.drat.accepted);
    setCheck("drat", "tampered", data.drat.tamperedRejected);
    setCheck(
      "drat",
      "steps",
      true,
      t(`${data.drat.traceSteps} steps`, `${data.drat.traceSteps} 步`),
    );
    setCheck("farkas", "accepted", data.farkas.accepted);
    setCheck("farkas", "tampered", data.farkas.tamperedRejected);
    setCheck("model", "accepted", data.model.accepted);
    setCheck("model", "tampered", data.model.tamperedRejected);
  };

  let certData = null;
  loadEngine()
    .then((engine) => {
      certData = JSON.parse(engine.certificates(""));
      paintCerts(certData);
    })
    .catch(() => {
      certRoot.classList.add("is-offline");
      paintCerts(null);
    });
  window.addEventListener("moonsmt:lang", () => paintCerts(certData));
}
