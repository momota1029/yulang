# 2026-12-20 の main と作業・退避ブランチの照合

公開先 `72bed6b390` と手元 `d38223d920` の共通祖先は `21eb3b9794`。
公開先だけに 133 件、手元だけに 58 件あった。両方の履歴を保存し、公開先の実装に
手元だけにあった [TeX 移行の範囲](../design/2026-12-19-yumark-tex.md)と
[返却された LaTeX の試作](2026-12-19-yumark-tex-return/README.md)を加えた。
試作のパッチは資料として保存した。空の文脈行 2 行の空白を取り除き、適用前の基準
`a87e813c05` に旧版と保存版を別々に適用した結果の Git ツリーがともに `b4c8748c5b` になることを確認した。

統合時には同じ基準を別の作業ツリーで開き、パッチの適用前後に
`cargo build --locked -p yu-core --features syntax,pdf --bin yulang` を実行した。
[試作の再現手順](2026-12-19-yumark-tex-return/README.md#再現)のうち、ここでは
両方ともデバッグビルドを使った。`tex_return.py YULANG --check UNPATCHED` で
元の出力を保つ検査 1 件、単独の変更 18 件、一括反映 1 件が通った。
この検査は基準版での書出しと復元を対象とする。現在の処理系には試作を組み込んでいない。

## 照合方法

ローカル 55 本とリモート追跡 3 本の先端を固定した。HEAD の別名、タグ、ブランチに属していない
作業ツリー、未コミットのファイルは対象外。公開先から到達できないコミットは重複を除いて 372 件。
共通の基点 `60af99d27a` 以降の公開先の差分と `git patch-id --stable` で照合した。
一致した 357 件は `git log -U0 --no-renames --binary` でファイル名、モード、追加・削除行も照合した。
コミットの区切り、index 行、ハンク見出しを除き、空白を含めて一致した。
この比較だけでは意味の等価性やその後の変更の有無までは決まらない。

- 手元の main の 58 件のうち 54 件で差分 ID が一致した。名前解決のスタック削減
  `0f6d895648` と `636876af05` はテストの内容が一致し、式のコンパイルの差分は
  移動前後で同じパス解決部分に限られた。残る `e470525dd0`、`ff090fc924`、
  `36394f9bb5` の内容を今回取り込んだ。
- 両方の main にない 314 件中 303 件で差分 ID が一致した。退避 4 本はすべてこの照合で対応した。
- エディタの `e8ca33e3fe^..b379f0f53e` は 5 件の合算が `2b74b75c22` と同じ差分 ID で、
  対象ファイルの内容も一致した。別系列の `0eabd85778`、`c848fdbe88`、
  `d4eba7f8d2`、`7e4e50d3db` は順にこの 5 件の先頭から 4 件と同じ差分 ID だった。
- `5739a4a90c`、`802cf1cf6e` の 2 件による spelling.rs と spelling/draft.rs は
  `58372bea4a` と照合した。相違は `Reveal::compose` の可視性 1 行で、公開先が
  `pub(crate)` に広げているため、そのまま残した。

## そのほかのブランチの内訳

各行は公開先から到達できないコミットを、手元の main から到達できるもの、公開先と個別の差分 ID が一致したもの、
上記の合算やファイル単位で照合したものに分けた。複数行に同じコミットが現れるので列の総和は使わない。
ブランチの参照先は動かしていない。

| ブランチ | 先端 | 手元 main と共有 | 個別一致 | 別途照合 |
| --- | --- | ---: | ---: | ---: |
| `archive/local-pre-annotations-fd7f7be599` | `fd7f7be599` | 0 | 3 | 0 |
| `archive/local-pre-render-b417276601` | `b417276601` | 0 | 12 | 0 |
| `archive/writing-tools-before-sync-72cfa7ab93` | `72cfa7ab93` | 0 | 81 | 0 |
| `archive/yumark-before-replay-75bca98501` | `75bca98501` | 0 | 26 | 0 |
| `work/data-plan` | `d065b01fa9` | 0 | 3 | 0 |
| `work/data-types` | `4cc4d30ab3` | 0 | 9 | 0 |
| `work/yu-journal-browser` | `c92ef407e0` | 0 | 4 | 0 |
| `work/yu-journal-columns` | `b2afd8956f` | 0 | 4 | 0 |
| `work/yu-paper-heading-navigation` | `f898543f71` | 0 | 3 | 0 |
| `work/yu-paper-interaction` | `777ffd23be` | 0 | 0 | 0 |
| `work/yu-tex-check` | `776b50901b` | 10 | 1 | 0 |
| `work/yu-tex-editor` | `7eca8b2bf9` | 20 | 0 | 0 |
| `work/yu-tex-math` | `27a5ea086c` | 8 | 2 | 0 |
| `work/yu-tex-panels` | `4171f53cf3` | 8 | 1 | 0 |
| `work/yumark-app` | `ba374bb4e5` | 0 | 21 | 0 |
| `work/yumark-app-screen` | `2a06be5087` | 0 | 2 | 0 |
| `work/yumark-article-projection-test` | `a0ac175b2e` | 0 | 23 | 5 |
| `work/yumark-beamer` | `8aa6fcd82b` | 25 | 1 | 0 |
| `work/yumark-deck` | `94362dcb0b` | 0 | 0 | 0 |
| `work/yumark-deck-cache` | `6f64648703` | 0 | 1 | 0 |
| `work/yumark-deck-paper` | `b78ccb9d11` | 0 | 3 | 0 |
| `work/yumark-deck-tex` | `a87e813c05` | 0 | 0 | 0 |
| `work/yumark-drag` | `f3d7907119` | 0 | 40 | 0 |
| `work/yumark-editor-main` | `a5ea2f411c` | 0 | 0 | 0 |
| `work/yumark-editor-protocol` | `d4eba7f8d2` | 0 | 20 | 1 |
| `work/yumark-editor-reflow` | `7e4e50d3db` | 0 | 20 | 3 |
| `work/yumark-english-spec` | `8194dce154` | 0 | 13 | 0 |
| `work/yumark-graphics-20261219` | `df1cd3bb9a` | 0 | 15 | 0 |
| `work/yumark-graphics-integrated` | `7eca8b2bf9` | 20 | 0 | 0 |
| `work/yumark-graphics-polish` | `3fda254523` | 0 | 0 | 0 |
| `work/yumark-host` | `6f4ae6f57a` | 34 | 6 | 0 |
| `work/yumark-hyphen` | `633fea8fe5` | 0 | 22 | 5 |
| `work/yumark-hyphen-api` | `ca81d5e8bf` | 0 | 7 | 0 |
| `work/yumark-hyphen-baseline` | `3bb3ea732c` | 0 | 8 | 0 |
| `work/yumark-hyphen-breaks` | `9fcd1e1c1b` | 0 | 8 | 0 |
| `work/yumark-hyphen-check` | `65711af239` | 0 | 1 | 0 |
| `work/yumark-hyphen-words` | `bf0b3c05bb` | 0 | 3 | 0 |
| `work/yumark-journal` | `d537dd2d1a` | 21 | 0 | 0 |
| `work/yumark-label-fixtures` | `ccbe56125d` | 0 | 3 | 0 |
| `work/yumark-motion-fix` | `f94cab449e` | 0 | 2 | 0 |
| `work/yumark-panel-sites` | `4be7d52b23` | 0 | 36 | 0 |
| `work/yumark-place-check` | `4ec8ab6180` | 0 | 35 | 0 |
| `work/yumark-place-open` | `f9c081c989` | 0 | 35 | 0 |
| `work/yumark-placement-main` | `040c559c44` | 41 | 0 | 0 |
| `work/yumark-pptx` | `945397ac9d` | 25 | 1 | 0 |
| `work/yumark-short-example` | `64e485976a` | 0 | 4 | 0 |
| `work/yumark-slide-projection-test` | `d63f4bb79d` | 0 | 21 | 0 |
| `work/yumark-slides` | `d51401f72e` | 25 | 2 | 0 |
| `work/yumark-slides-publish` | `a87e813c05` | 0 | 0 | 0 |
| `work/yumark-spelling` | `802cf1cf6e` | 21 | 0 | 2 |
| `work/yumark-spelling-layout` | `a9664266ec` | 0 | 13 | 0 |
| `work/yumark-spelling-reuse` | `61dfdaffb7` | 0 | 14 | 0 |
| `work/yumark-structure` | `21eb3b9794` | 0 | 0 | 0 |
| `work/yumark-tex-host` | `f61b299629` | 21 | 3 | 0 |
| `origin/work/dots-main` | `4ee1bfcfbd` | 0 | 1 | 0 |
| `origin/work/dots-recovery` | `87791b5305` | 0 | 5 | 0 |
