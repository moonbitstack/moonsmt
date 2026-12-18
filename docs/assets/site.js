const api = window.__moonsmt;
const $ = (selector, root = document) => root.querySelector(selector);
const $$ = (selector, root = document) => [...root.querySelectorAll(selector)];

/* Page scroll indicator keeps its width; a red pencil thumb appears once the
   reader leaves the top of the sheet. The same pass drives the reading
   progress hairline in the masthead and its compressed sticky state. */
const root = document.documentElement;
const head = $(".site-head");
const progress = $("[data-read-progress]");
let scrollQueued = false;
const paintScroll = () => {
  scrollQueued = false;
  root.classList.toggle("at-top", window.scrollY < 8);
  if (head) head.classList.toggle("is-stuck", window.scrollY > 14);
  if (progress) {
    const span = root.scrollHeight - window.innerHeight;
    const ratio = span > 0 ? Math.min(1, Math.max(0, window.scrollY / span)) : 0;
    progress.style.transform = `scaleX(${ratio.toFixed(4)})`;
  }
};
const queueScroll = () => {
  if (scrollQueued) return;
  scrollQueued = true;
  window.requestAnimationFrame(paintScroll);
};
window.addEventListener("scroll", queueScroll, { passive: true });
window.addEventListener("resize", queueScroll, { passive: true });
paintScroll();

/* Theme drawer: four modes and a filterable IANA time-zone ledger. */
const lamp = $(".lamp");
if (lamp) {
  const modeButtons = $$("[data-theme-choice]", lamp);
  const tzSearch = $("[data-tz-search]", lamp);
  const tzList = $("[data-tz-list]", lamp);
  const tzCurrent = $("[data-tz-current]", lamp);
  const lampStatus = $("[data-lamp-status]", lamp);
  const lampLabel = $(".lamp-label", lamp);
  const trigger = $("summary", lamp);
  const zones = (() => {
    const curated = [
      "UTC",
      api.browserTz,
      "Asia/Shanghai",
      "Asia/Tokyo",
      "Europe/London",
      "Europe/Berlin",
      "America/New_York",
      "America/Los_Angeles",
    ];
    let supported = [];
    if (typeof Intl.supportedValuesOf === "function") {
      try {
        supported = Intl.supportedValuesOf("timeZone");
      } catch {
        supported = [];
      }
    }
    const fixed = new Set([...curated, api.tz]);
    fixed.add(api.browserTz);
    return [...new Set([...fixed, ...supported])].sort((a, b) =>
      a.localeCompare(b),
    );
  })();

  const modeLabel = (mode) =>
    ({
      system: api.lang === "zh" ? "自动" : "Auto",
      light: api.lang === "zh" ? "亮灯" : "Lamp",
      dark: api.lang === "zh" ? "夜读" : "Night",
      scheduled: api.lang === "zh" ? "定时" : "Timed",
    })[mode] || mode;

  const paintDrawer = () => {
    const mode = api.mode;
    modeButtons.forEach((button) => {
      const on = button.dataset.themeChoice === mode;
      button.classList.toggle("is-on", on);
      button.setAttribute("aria-pressed", on ? "true" : "false");
    });
    if (lampLabel) lampLabel.textContent = modeLabel(mode);
    trigger.setAttribute(
      "aria-label",
      api.lang === "zh"
        ? `外观与阅读灯：${modeLabel(mode)}，打开设置`
        : `Appearance and reading lamp: ${modeLabel(mode)}, open settings`,
    );
    const tz = api.tz;
    if (tzCurrent) tzCurrent.textContent = tz;
    const hour = api.hourIn(tz);
    const hh = String(hour).padStart(2, "0");
    if (lampStatus) {
      lampStatus.textContent =
        mode === "scheduled"
          ? `${hh}:00 · ${
              hour >= 7 && hour < 19
                ? api.lang === "zh"
                  ? "亮灯"
                  : "lamp on"
                : api.lang === "zh"
                  ? "遮灯"
                  : "shaded"
            }`
          : `${hh}:00 · ${tz}`;
    }
  };

  const paintZones = (filter = "") => {
    if (!tzList) return;
    const needle = filter.trim().toLowerCase();
    const matches = zones
      .filter((zone) => zone.toLowerCase().includes(needle))
      .slice(0, 90);
    tzList.replaceChildren();
    if (!matches.length) {
      const li = document.createElement("li");
      li.className = "tz-empty";
      li.textContent = api.lang === "zh" ? "没有匹配的时区" : "No zone matches";
      tzList.append(li);
      return;
    }
    matches.forEach((zone) => {
      const li = document.createElement("li");
      const button = document.createElement("button");
      button.type = "button";
      button.className = "tz-option";
      button.setAttribute("role", "option");
      button.textContent = zone;
      if (zone === api.tz) {
        button.classList.add("is-on");
        button.setAttribute("aria-selected", "true");
      } else {
        button.setAttribute("aria-selected", "false");
      }
      button.addEventListener("click", (event) => {
        event.preventDefault();
        api.setTz(zone);
        if (tzSearch) tzSearch.value = zone;
        paintZones(tzSearch ? tzSearch.value : "");
        paintDrawer();
      });
      li.append(button);
      tzList.append(li);
    });
  };

  modeButtons.forEach((button) => {
    button.addEventListener("click", (event) => {
      event.preventDefault();
      api.setTheme(button.dataset.themeChoice);
      paintDrawer();
    });
  });
  if (tzSearch) {
    tzSearch.value = api.tz;
    tzSearch.addEventListener("input", () => paintZones(tzSearch.value));
    tzSearch.addEventListener("focus", () => {
      if (tzSearch.value === api.tz) tzSearch.select();
    });
  }
  paintZones(tzSearch ? tzSearch.value : "");
  paintDrawer();

  document.addEventListener("click", (event) => {
    if (lamp.open && !lamp.contains(event.target)) lamp.open = false;
  });
  document.addEventListener("keydown", (event) => {
    if (event.key === "Escape" && lamp.open) {
      lamp.open = false;
      trigger.focus();
    }
  });
  window.addEventListener("moonsmt:theme", paintDrawer);
  window.addEventListener("moonsmt:lang", () => {
    paintDrawer();
    paintZones(tzSearch ? tzSearch.value : "");
  });
}

/* Compact labels carry their Chinese text in data-zh; block-level prose uses
   paired .lang-en / .lang-zh siblings toggled by CSS. */
const translated = $$("[data-zh]");
translated.forEach((element) => {
  if (!element.dataset.en) element.dataset.en = element.textContent.trim();
});
const paintLabels = () => {
  const zh = api.lang === "zh";
  translated.forEach((element) => {
    const value = zh ? element.dataset.zh : element.dataset.en;
    if (value) element.textContent = value;
  });
};
paintLabels();

const langButton = $("[data-lang-toggle]");
if (langButton) {
  const paintLang = () => {
    const zh = api.lang === "zh";
    langButton.textContent = zh ? "中" : "EN";
    langButton.setAttribute(
      "aria-label",
      zh ? "Switch this page to English" : "切换为中文",
    );
    langButton.title = zh ? "Switch to English" : "Switch to Chinese";
  };
  paintLang();
  langButton.addEventListener("click", () => {
    api.setLang(api.lang === "zh" ? "en" : "zh");
  });
  window.addEventListener("moonsmt:lang", paintLang);
}
window.addEventListener("moonsmt:lang", paintLabels);

/* Guide table of contents: highlight the chapter in view. */
const tocLinks = $$(".toc a[href^='#']");
if (tocLinks.length) {
  const items = tocLinks
    .map((link) => {
      const target = document.getElementById(link.getAttribute("href").slice(1));
      return target ? { link, target, item: link.closest("li") } : null;
    })
    .filter(Boolean);
  const setCurrent = (id) => {
    items.forEach(({ target, item }) => {
      item?.classList.toggle("is-current", target.id === id);
    });
  };
  if ("IntersectionObserver" in window) {
    const observer = new IntersectionObserver(
      (entries) => {
        const visible = entries
          .filter((entry) => entry.isIntersecting)
          .sort((a, b) => a.boundingClientRect.top - b.boundingClientRect.top);
        if (visible.length) setCurrent(visible[0].target.id);
      },
      { rootMargin: "-18% 0px -68% 0px", threshold: 0 },
    );
    items.forEach(({ target }) => observer.observe(target));
  }
  tocLinks.forEach((link) => {
    link.addEventListener("click", () => {
      setCurrent(link.getAttribute("href").slice(1));
    });
  });
}

/* Sections fade up once as they enter the sheet. Without motion or an
   observer every block is simply visible from the start. */
const revealEls = $$("[data-reveal]");
if (revealEls.length) {
  const reduceMotion = window.matchMedia("(prefers-reduced-motion: reduce)").matches;
  if (reduceMotion || !("IntersectionObserver" in window)) {
    revealEls.forEach((el) => el.classList.add("is-in"));
  } else {
    root.classList.add("reveal-ready");
    const revealObserver = new IntersectionObserver(
      (entries) => {
        entries.forEach((entry) => {
          if (!entry.isIntersecting) return;
          entry.target.classList.add("is-in");
          revealObserver.unobserve(entry.target);
        });
      },
      { rootMargin: "0px 0px -7% 0px", threshold: 0.06 },
    );
    revealEls.forEach((el) => revealObserver.observe(el));
  }
}

/* Stage-by-stage trace of one script: tabs switch the displayed sheet. */
const trace = $("[data-trace]");
if (trace) {
  const traceTabs = $$("[data-trace-tab]", trace);
  const tracePanels = new Map(
    $$("[data-trace-panel]", trace).map((panel) => [panel.dataset.tracePanel, panel]),
  );
  const showStage = (id, moveFocus = false) => {
    traceTabs.forEach((tab) => {
      const on = tab.dataset.traceTab === id;
      tab.classList.toggle("is-on", on);
      tab.setAttribute("aria-selected", on ? "true" : "false");
      tab.tabIndex = on ? 0 : -1;
      if (on && moveFocus) tab.focus();
    });
    tracePanels.forEach((panel, key) => {
      if (key === id) {
        panel.hidden = false;
        panel.classList.remove("is-enter");
        void panel.offsetWidth;
        panel.classList.add("is-enter");
      } else {
        panel.hidden = true;
      }
    });
  };
  traceTabs.forEach((tab, index) => {
    tab.addEventListener("click", () => showStage(tab.dataset.traceTab));
    tab.addEventListener("keydown", (event) => {
      let next = null;
      if (event.key === "ArrowRight") next = (index + 1) % traceTabs.length;
      else if (event.key === "ArrowLeft") next = (index - 1 + traceTabs.length) % traceTabs.length;
      else if (event.key === "Home") next = 0;
      else if (event.key === "End") next = traceTabs.length - 1;
      if (next === null) return;
      event.preventDefault();
      showStage(traceTabs[next].dataset.traceTab, true);
    });
  });
  const opening = traceTabs.find((tab) => tab.classList.contains("is-on")) || traceTabs[0];
  if (opening) showStage(opening.dataset.traceTab);
}

/* Non-interactive sheets are not selectable and images do not ghost-drag. */
document.addEventListener("dragstart", (event) => {
  const target = event.target;
  if (
    target instanceof Element &&
    target.closest("img, svg, canvas, picture, a")
  ) {
    event.preventDefault();
  }
});
document.addEventListener("selectstart", (event) => {
  const target = event.target;
  if (
    target instanceof Element &&
    !target.closest("pre, code, input, textarea, .selectable")
  ) {
    event.preventDefault();
  }
});
document.addEventListener("keydown", (event) => {
  if (!(event.ctrlKey || event.metaKey) || event.altKey || event.shiftKey) {
    return;
  }
  if (event.key.toLowerCase() !== "a") return;
  const target = event.target;
  if (
    target instanceof Element &&
    (target.closest("input, textarea") || target.isContentEditable)
  ) {
    return;
  }
  event.preventDefault();
  const pre = target instanceof Element ? target.closest("pre") : null;
  const selection = window.getSelection();
  if (!selection) return;
  selection.removeAllRanges();
  if (pre) {
    const range = document.createRange();
    range.selectNodeContents(pre);
    selection.addRange(range);
  }
});
