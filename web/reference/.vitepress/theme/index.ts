import ProjectPreview from "./ProjectPreview.vue";
import guide from "../../../docs/.vitepress/theme";
import ReferenceLanguage from "./ReferenceLanguage.vue";
import ReferenceLookup from "./ReferenceLookup.vue";

export default {
  ...guide,
  enhanceApp({ app }) {
    app.component("ProjectPreview", ProjectPreview);
    app.component("ReferenceLanguage", ReferenceLanguage);
    app.component("ReferenceLookup", ReferenceLookup);
  },
};
