import guide from "../../../docs/.vitepress/theme";
import ReferenceLanguage from "./ReferenceLanguage.vue";
import ReferenceLookup from "./ReferenceLookup.vue";

export default {
  ...guide,
  enhanceApp({ app }) {
    app.component("ReferenceLanguage", ReferenceLanguage);
    app.component("ReferenceLookup", ReferenceLookup);
  },
};
