<script setup>
import { computed, onMounted, ref, shallowRef, watch } from "vue";
import { useData, withBase } from "vitepress";
import { lookup, prepareIndex } from "../../lookup.mjs";

const ja = useData().lang.value === "ja";
const label = ja ? "目的、記号、宣言名、型で検索" : "Search by task, symbol, name or type";
const samples = [ja ? "部分適用" : "partial application", "..<", "guard", "str.split_once", "list 't -> opt 't", "std::stats"];
const index = shallowRef();
const failed = ref(false);
const query = ref("");
const limit = ref(8);

onMounted(async () => {
  query.value = new URLSearchParams(location.search).get("q") || "";
  try {
    const response = await fetch(withBase("/lookup.json"));
    if (!response.ok) throw new Error(response.status);
    index.value = prepareIndex(await response.json());
  } catch {
    failed.value = true;
  }
});

watch(query, value => {
  limit.value = 8;
  const url = new URL(location.href);
  if (value.trim()) url.searchParams.set("q", value.trim());
  else url.searchParams.delete("q");
  history.replaceState(history.state, "", url);
});

const results = computed(() => {
  if (!index.value || !query.value.trim()) return;
  return lookup(index.value, query.value);
});
</script>

<template>
  <section class="lookup" :aria-label="ja ? 'リファレンス内を検索' : 'Search the reference'">
    <input v-model="query" type="search" :aria-label="label" :placeholder="label" @keydown.esc="query = ''" />
    <div class="samples">
      <button v-for="term in samples"
              :key="term" @click="query = term">{{ term }}</button>
    </div>
    <p v-if="failed" role="alert">{{ ja ? "検索用の索引を読み込めなかった。下の目次から各項目を開ける。" : "The search index could not be loaded. Use the tables below to browse the reference." }}</p>
    <template v-else-if="results">
      <p role="status">
        <template v-if="ja">解説 {{ results.topics.length }} 件　標準ライブラリの宣言 {{ results.declarations.length.toLocaleString("ja-JP") }} 件</template>
        <template v-else>Topics ({{ results.topics.length }}) · Library declarations ({{ results.declarations.length.toLocaleString("en-US") }})</template>
      </p>
      <p v-if="!results.topics.length && !results.declarations.length">{{ ja ? "語を短くするか、別の名前や記号を入力すると検索範囲が広がる。" : "Try a shorter term, another name, or a symbol." }}</p>
      <div v-for="topic in results.topics.slice(0, limit)" :key="topic.link" class="entry">
        <a :href="withBase('/' + topic.link)">{{ topic.heading }}</a>
        <small>{{ topic.title }}</small>
      </div>
      <div v-for="entry in results.declarations.slice(0, limit)" :key="entry.file + ':' + entry.line + ':' + entry.name" class="entry">
        <a :href="'https://github.com/momota1029/yuami/blob/' + index.revision + '/lib/std/' + entry.file + '#L' + entry.line">
          <code>{{ entry.header }}</code>
        </a>
        <small>{{ entry.file }} · {{ ja ? entry.line + "行目" : "line " + entry.line }}<span v-if="entry.owner"> · {{ entry.owner }}</span></small>
        <div v-if="entry.type" class="signature">
          {{ ja ? "推論した型" : "Inferred type" }} <code>{{ entry.type }}</code>
        </div>
        <div v-if="entry.doc" class="doc">{{ entry.doc }}</div>
      </div>
      <button v-if="Math.max(results.topics.length, results.declarations.length) > limit"
              @click="limit += 20">{{ ja ? "続きを表示" : "Show more" }}</button>
    </template>
    <p v-else-if="query.trim()" role="status">{{ ja ? "索引を読み込み中…" : "Loading the index…" }}</p>
  </section>
</template>

<style scoped>
.lookup { margin: 1.5rem 0; font-size: .95rem; overflow-wrap: anywhere; }
input {
  width: 100%; background: var(--vp-c-bg-elv);
  padding: .8rem 1rem; border: 1px solid var(--vp-c-border);
  border-radius: .5rem; font-size: 1rem;
}
input:focus-visible, button:focus-visible { outline: 2px solid var(--vp-c-brand-1); outline-offset: -2px; }
.samples { display: flex; flex-wrap: wrap; gap: .4rem; margin: .75rem 0; }
button {
  border: 1px solid var(--vp-c-divider); border-radius: .4rem;
  padding: .2rem .6rem; background: var(--vp-c-bg-soft); font-size: .88rem;
}
button:hover { border-color: var(--vp-c-brand-1); }
.entry { padding: .75rem 0; border-top: 1px solid var(--vp-c-divider); }
small { display: block; color: var(--vp-c-text-2); }
.signature { margin-top: .35rem; color: var(--vp-c-text-2); font-size: .88rem; }
.signature code { white-space: pre-wrap; color: var(--vp-c-brand-1); }
.doc { white-space: pre-line; margin-top: .25rem; }
</style>
