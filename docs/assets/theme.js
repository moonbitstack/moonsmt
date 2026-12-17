// Resolves the four theme modes before the first paint and detects the
// visitor's first language: system / light / dark / scheduled (07:00-19:00 in
// the selected IANA time zone). Manual choices live in sessionStorage.
(() => {
  const root = document.documentElement;
  const THEME_KEY = "moonsmt-theme";
  const TZ_KEY = "moonsmt-tz";
  const LANG_KEY = "moonsmt-lang";
  const MODES = ["system", "light", "dark", "scheduled"];
  const browserTz =
    (Intl.DateTimeFormat().resolvedOptions().timeZone) || "UTC";
  const preferred = String(
    (navigator.languages && navigator.languages[0]) ||
      navigator.language ||
      "en",
  ).toLowerCase();
  const media = window.matchMedia("(prefers-color-scheme: dark)");

  const readTheme = () => {
    const saved = sessionStorage.getItem(THEME_KEY);
    return MODES.includes(saved) ? saved : "system";
  };
  const readTz = () => sessionStorage.getItem(TZ_KEY) || browserTz;
  const readLang = () => {
    const saved = sessionStorage.getItem(LANG_KEY);
    if (saved === "zh" || saved === "en") return saved;
    return preferred.startsWith("zh") ? "zh" : "en";
  };
  const hourIn = (tz) => {
    try {
      const parts = new Intl.DateTimeFormat("en-GB", {
        timeZone: tz,
        hour: "2-digit",
        hourCycle: "h23",
      }).formatToParts(new Date());
      const hour = parts.find((part) => part.type === "hour");
      return hour ? Number(hour.value) : new Date().getHours();
    } catch {
      return new Date().getHours();
    }
  };
  const resolve = () => {
    const mode = readTheme();
    const tz = readTz();
    let dark;
    if (mode === "light") dark = false;
    else if (mode === "dark") dark = true;
    else if (mode === "scheduled") {
      const hour = hourIn(tz);
      dark = hour < 7 || hour >= 19;
    } else dark = media.matches;
    const lang = readLang();
    root.dataset.theme = dark ? "dark" : "light";
    root.dataset.themeMode = mode;
    root.dataset.tz = tz;
    root.dataset.lang = lang;
    root.lang = lang === "zh" ? "zh-CN" : "en";
  };

  window.__moonsmt = {
    browserTz,
    modes: MODES,
    hourIn,
    resolve,
    get mode() {
      return readTheme();
    },
    get tz() {
      return readTz();
    },
    get lang() {
      return readLang();
    },
    setTheme(next) {
      if (!MODES.includes(next)) return;
      sessionStorage.setItem(THEME_KEY, next);
      resolve();
      window.dispatchEvent(new CustomEvent("moonsmt:theme"));
    },
    setTz(next) {
      if (!next) return;
      sessionStorage.setItem(TZ_KEY, String(next));
      resolve();
      window.dispatchEvent(new CustomEvent("moonsmt:theme"));
    },
    setLang(next) {
      if (next !== "zh" && next !== "en") return;
      sessionStorage.setItem(LANG_KEY, next);
      resolve();
      window.dispatchEvent(new CustomEvent("moonsmt:lang"));
    },
  };

  resolve();
  if (media.addEventListener) {
    media.addEventListener("change", () => {
      resolve();
      window.dispatchEvent(new CustomEvent("moonsmt:theme"));
    });
  } else if (media.addListener) {
    media.addListener(() => {
      resolve();
      window.dispatchEvent(new CustomEvent("moonsmt:theme"));
    });
  }
  window.setInterval(() => {
    if (readTheme() === "scheduled") {
      resolve();
    }
  }, 30000);
})();
