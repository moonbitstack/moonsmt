const api = window.__moonsmt;
const $ = (selector, root = document) => root.querySelector(selector);
const $$ = (selector, root = document) => [...root.querySelectorAll(selector)];

/* Page scroll indicator keeps its width; a red pencil thumb appears once the
   reader leaves the top of the sheet. */
const root = document.documentElement;
const markTop = () => root.classList.toggle("at-top", window.scrollY < 8);
window.addEventListener("scroll", markTop, { passive: true });
window.addEventListener("resize", markTop, { passive: true });
markTop();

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
