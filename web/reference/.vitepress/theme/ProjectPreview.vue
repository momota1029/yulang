<script setup>
import { computed } from "vue";
import { useData, withBase } from "vitepress";
import { projects } from "../../projects.mjs";

const props = defineProps({ project: String });
const { page, lang } = useData();
const ja = lang.value === "ja";
const name = computed(() => props.project || page.value.relativePath.replace(/\.md$/, ""));
const file = computed(() => projects[name.value]);
const media = "/reference/previews/";
const output = computed(() => {
  const locale = "-" + lang.value;
  switch (name.value) {
    case "first-document":
      return { path: media + "report" + locale, format: "PDF", label: ja
        ? "夕暮れの灯台と、4、8、6 kmの区間を示す棒グラフ（PDF）"
        : "Open the PDF showing the lighthouse and a bar chart of the 4, 8 and 6 km legs." };
    case "first-chart":
      return { path: media + "rooms" + locale, format: "PDF", label: ja
        ? "3つの部屋の反響時間の平均と、12回の測定値を部屋別に囲んだ散布図（PDF）"
        : "Open the PDF with mean echo delays and a scatter plot of 12 measurements grouped by room." };
    case "first-game":
      return { path: media + "target", format: "PNG", label: ja
        ? "山の上で月が太陽に重なるゲーム画面を拡大"
        : "Enlarge the game frame showing the moon crossing the sun above the mountains." };
    case "sprites":
      return { path: media + "gems", format: "PNG", label: ja
        ? "得点は6。左から2番目のタイルで宝石が光るゲーム画面を拡大"
        : "Enlarge the game frame with six points and a gem on the second tile from the left." };
    case "first-music":
      return { path: media + "chord", format: "WAV", label: ja
        ? "同じ和音をkeys、glassの順に再生" : "One chord on keys, then glass" };
    case "first-video":
      return { path: media + "scene", format: "MP4", label: ja
        ? "蛍が湖の上で8の字を描く無音動画" : "A firefly traces a figure eight over a lake, silent" };
    case "first-sync":
      return { path: media + "echo" + locale, format: "MP4", label: ja
        ? "ベルの音に合わせて波紋が広がる動画" : "A ripple spreads with each bell strike, with sound" };
  }
});
const href = computed(() => output.value.path + "." + output.value.format.toLowerCase());
</script>

<template>
  <figure class="project">
    <a v-if="output.format === 'PDF' || output.format === 'PNG'" :href="href" class="preview" target="_blank" rel="noopener">
      <img :src="output.path + '.png'" :alt="output.label">
    </a>
    <div v-else-if="output.format === 'WAV'" class="preview sound">
      <div class="timbres"><span>keys</span><span>glass</span></div>
      <img :src="output.path + '.png'" alt="">
      <audio controls preload="none" :src="href" :aria-label="output.label"></audio>
    </div>
    <video v-else class="preview" controls playsinline preload="none" :poster="output.path + '.jpg'"
      :src="href" :aria-label="output.label"></video>
    <figcaption>
      <slot />
      <div class="files">
        <a :href="withBase('/examples/' + file)" :download="file">
          {{ ja ? '原稿を保存' : 'Download' }} <span>{{ file }}</span>
        </a>
        <a :href="href" download>{{ ja ? '完成例' : 'Output' }} · {{ output.format }}</a>
      </div>
    </figcaption>
  </figure>
</template>

<style scoped>
:global(.project-grid) {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(min(100%, 272px), 1fr));
  gap: 24px 18px;
  margin: 24px 0;
}
.project {
  display: flex;
  flex-direction: column;
  min-width: 0;
  margin: 0;
  border: 1px solid var(--vp-c-divider);
  border-radius: 14px;
  background: var(--vp-c-bg-elv);
  overflow: hidden;
}
.preview, .preview img { display: block; width: 100%; }
.preview { aspect-ratio: 16/9; background: #101627; }
a.preview:focus-visible { outline: 3px solid var(--vp-c-brand-1); outline-offset: -4px; }
.preview img { height: 100%; object-fit: contain; }
.sound {
  display: flex;
  flex-direction: column;
  justify-content: space-evenly;
  background: linear-gradient(125deg, #112d38, #195968);
  padding: 0 5%;
  container-type: inline-size;
}
.timbres {
  display: grid;
  grid-template-columns: 1fr 1fr;
  color: #fff3d5;
  text-align: center;
  font: 500 clamp(14px, 5cqw, 22px) var(--vp-font-family-mono);
}
.sound img { height: auto; }
audio { width: 100%; height: clamp(36px, 15cqw, 48px); }
figcaption { flex: 1; display: flex; flex-direction: column; padding: 0 16px; }
figcaption :slotted(p) { margin: 12px 0 0; font-size: 15px; line-height: 1.6; }
figcaption :slotted(p:first-child) { font-size: 17px; font-weight: 600; }
figcaption :slotted(p:last-of-type) { margin-bottom: 14px; }
.files {
  margin-top: auto;
  display: flex;
  justify-content: space-between;
  flex-wrap: wrap;
  gap: 0 8px;
  font-size: 13px;
  line-height: 44px;
}
.files a { text-decoration: none; }
.files a:hover { text-decoration: underline; }
.files span { font-family: var(--vp-font-family-mono); }
</style>
