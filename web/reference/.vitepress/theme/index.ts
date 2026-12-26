import guide from "../../../docs/.vitepress/theme";
import ReferenceLookup from "./ReferenceLookup.vue";

export default {
  ...guide,
  enhanceApp({ app }) {
    app.component("ReferenceLookup", ReferenceLookup);
  },
};
