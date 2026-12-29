<script setup>
import { computed, onMounted, shallowRef } from "vue";
import { useData, withBase } from "vitepress";

defineProps({ screenMenu: Boolean });
const { page, lang } = useData();
const ja = lang.value === "ja";
const base = ja ? "/reference/" : "/ja/reference/";
const file = computed(() => page.value.relativePath.replace(/\.md$/, ".html"));
const chapter = computed(() => base + (file.value === "index.html" ? "" : file.value));

const sections = shallowRef({});
onMounted(async () => {
  try {
    const response = await fetch(withBase("/alternate.json"));
    if (response.ok) sections.value = await response.json();
  } catch {
    // The plain link still opens the corresponding chapter.
  }
});

// Hash links and the search box update history without reloading the page.
// Read both at activation time, including when the mobile menu is open.
function follow(event) {
  const link = event.currentTarget;
  const here = new URL(location.href);
  const target = new URL(chapter.value, here);
  if (file.value === "index.html") target.search = here.search;
  const key = file.value + decodeURIComponent(here.hash);
  const pair = sections.value[key];
  if (pair?.includes("#")) target.hash = pair.slice(pair.indexOf("#"));
  link.href = target.href;
}
</script>

<template>
  <a class="language" :class="{ mobile: screenMenu }" :href="chapter" target="_self"
     :lang="ja ? 'en' : 'ja'" :hreflang="ja ? 'en' : 'ja'" @click="follow">
    {{ ja ? "English" : "日本語" }}
  </a>
</template>

<style scoped>
.language { display: flex; align-items: center; padding: 0 12px; font-size: 14px; font-weight: 500; }
.language:hover { color: var(--vp-c-brand-1); }
.mobile { padding: 12px 0; border-bottom: 1px solid var(--vp-c-divider); }
</style>
