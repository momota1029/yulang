# YuMark のコンパイル中に生じる小さなメモリ要求（2026-12-27）

旧版 `c059eb0d9b` と変更後 `309dedb2b7` を比較した。対象は
[花とグラフ](../../../examples/yumark_graphics/main.yu)（3,240 バイト）と
[格子路](../../../examples/yumark_paths/main.yu)（3,890 バイト）。両版で同じ標準ライブラリを使った。

コンパイル 1 回のメモリ要求は花とグラフで 117,891 回（8.33%）、格子路で 133,445 回（8.52%）減った。
64 バイト以下ではそれぞれ 11.19%、11.74% 減り、16 バイトの要求は半分以下になった。
累計要求量の減少率は 1% 未満で、生存量のピークの増分はほぼ変わらなかった。

既定設定の再コンパイルの中央値は、追加分も含めると花とグラフで 0.9%、格子路で 1.2% 短縮した。
格子路は初回 6 組で 15.6% 延び、追加の 6 組では 9.0% 短縮した。安定した時間短縮は確認できていない。

PDF 作成全体には遅くなるリスクが残る。既定設定では両原稿で 5 組中 4 組が遅くなった。
同じ組の経過時間の差（変更後から旧版を引いた値）の中央値はそれぞれ +11.992 ms、+10.788 ms だった。
花とグラフでは各版の中央値だけを比較すると 3.6% 短縮になるため、組ごとの結果も見る必要がある。
mimalloc の Transparent Huge Pages（THP）を無効にした比較では両原稿で PDF 作成の中央値が 2.6%、3.4% 短縮した。
両原稿で要求回数が減り、生存量のピークも増えなかったことから変更を採用した。アロケータの設定は維持した。

## 変更箇所と費用

- 制御と効果のグラフで後続の番号を 2 個まで行内に収めた。利用中の `SmallVec` の表現では 1 個と 2 個で行の大きさが同じ。
  二分岐の 2 本目で別の領域を確保せずに済む。3 本以上のときは外部領域に移し、順序と重複を保つ。
- 呼び出し時の可視性を引き継ぐ際、ハンドラとコールバックの制限を別々に共有する。各スタックの引き継ぎは定数時間で、
  共有中に書き換える際に限りそのスタックの長さに比例する複製を行う。条件の初期権限は条件の族ごとに 1 個持つ。
- 文列ごとの参照の寿命を表す `Rc` は、最初の参照セルの作成または遅延呼び出しへの保存時に確保する。
  セルに先立つ保存でも同じ識別子を使い、文列を抜けるときに外側の識別子を復元する。
- 整数リテラルは同じ基数でまず `u64` への変換を試し、成功すれば一時的な桁配列を介さず多倍長整数にする。
  区切り文字や桁あふれなどで失敗した場合は従来の変換で読み直す。桁列の走査が 1 回増える場合がある。
- 型名や列名の検索では不変の構文木から名前を借りる。可変の木や一時的な親に由来する名前には所有する文字列を使う。
  演算子やラベルの綴りは Rowan の green ノードの直下から読み、空白などを除く順序を保つ。
  トークン自体の範囲が要る診断には従来のカーソルを使う。構文木、文法、推論規則は変えていない。

## コンパイル 1 回の割り当て

[総量の集計器](../2026-12-27-inference-storage/count.rs)は Rust のグローバルアロケータへの要求を mimalloc に渡す。
原稿と標準の Prelude を読み込んだ後、`compile_with_math_literals` の呼び出し中だけを集計した。
総量、サイズ別の回数、呼び出し元の調査はそれぞれ原稿と版の組ごとに別のプロセスで 1 回ずつ測定した。

| 原稿 | 項目 | 旧版 | 変更後 | 増減 |
|---|---|---:|---:|---:|
| 花とグラフ | 新規（回） | 1,361,314 | 1,244,024 | -8.62% |
| 花とグラフ | 再確保（回） | 54,527 | 53,926 | -1.10% |
| 花とグラフ | 合計（回） | 1,415,841 | 1,297,950 | -8.33% |
| 花とグラフ | 累計要求量（B） | 250,011,534 | 247,719,998 | -0.92% |
| 花とグラフ | 生存量の最大増分（B） | 51,466,733 | 51,372,205 | -0.18% |
| 花とグラフ | 終了時の増分（B） | 29,223,600 | 29,129,456 | -0.32% |
| 格子路 | 新規（回） | 1,507,835 | 1,375,077 | -8.80% |
| 格子路 | 再確保（回） | 58,888 | 58,201 | -1.17% |
| 格子路 | 合計（回） | 1,566,723 | 1,433,278 | -8.52% |
| 格子路 | 累計要求量（B） | 297,406,914 | 295,075,190 | -0.78% |
| 格子路 | 生存量の最大増分（B） | 64,959,943 | 64,869,823 | -0.14% |
| 格子路 | 終了時の増分（B） | 38,316,991 | 38,227,319 | -0.23% |

新規にはゼロ初期化を含め、成功した要求だけを数えた。累計要求量には再確保のたびに新しいサイズ全体を加える。
生存量は解放で元のサイズを引き、再確保では新旧の差だけを加える。最大増分と終了時の増分は呼び出し直前が基準。
終了時にはコンパイル結果と数式の文字列集合をまだ保持している。
これらは Rust が要求したサイズであり、アロケータの内部領域、物理メモリ使用量（RSS）、実際にコピーされた量は測っていない。

### サイズ別の要求回数

[集計器](sizes.rs)で新規確保と再確保を合わせて数えた。[1 バイト刻みの集計](sizes.csv)では 65 バイト以上を 1 行にまとめた。
総量の測定とは別の実行であり、合計に最大 200 回のずれがある。以下は各区間内の要求回数を比較した値。

| 原稿 | 大きさ | 旧版 | 変更後 | 増減（回） | 増減率 |
|---|---|---:|---:|---:|---:|
| 花とグラフ | 1–8 B | 242,251 | 197,247 | -45,004 | -18.58% |
| 花とグラフ | 9–15 B | 11,840 | 11,708 | -132 | -1.11% |
| 花とグラフ | 16 B | 74,952 | 30,217 | -44,735 | -59.68% |
| 花とグラフ | 17–39 B | 92,868 | 83,142 | -9,726 | -10.47% |
| 花とグラフ | 40 B | 128,965 | 119,282 | -9,683 | -7.51% |
| 花とグラフ | 41–63 B | 51,787 | 47,756 | -4,031 | -7.78% |
| 花とグラフ | 64 B | 444,559 | 440,670 | -3,889 | -0.87% |
| 花とグラフ | 64 B 以下計 | 1,047,222 | 930,022 | -117,200 | -11.19% |
| 花とグラフ | 65 B 以上 | 368,508 | 367,728 | -780 | -0.21% |
| 格子路 | 1–8 B | 286,296 | 226,453 | -59,843 | -20.90% |
| 格子路 | 9–15 B | 13,841 | 13,712 | -129 | -0.93% |
| 格子路 | 16 B | 78,949 | 33,508 | -45,441 | -57.56% |
| 格子路 | 17–39 B | 92,880 | 83,654 | -9,226 | -9.93% |
| 格子路 | 40 B | 147,840 | 138,500 | -9,340 | -6.32% |
| 格子路 | 41–63 B | 52,882 | 47,807 | -5,075 | -9.60% |
| 格子路 | 64 B | 458,693 | 454,977 | -3,716 | -0.81% |
| 格子路 | 64 B 以下計 | 1,131,381 | 998,611 | -132,770 | -11.74% |
| 格子路 | 65 B 以上 | 435,397 | 434,677 | -720 | -0.17% |

### 64 バイトの要求のうち、Rowan のカーソルが占める割合

[追加の計測](cursor.rs)では 64 バイトの要求に限り glibc の `backtrace` で最大 10 フレームを取得した。
スタック上の戻り先の直前が `<rowan::cursor::NodeData>::new` の機械語の範囲に入る要求を 1 回ずつ数えた。
専用の非 PIE バイナリで `nm` から各版のアドレスと長さを取得した。割合の分母も同じ実行で数えた。

| 原稿 | 版 | 64 B（回） | Rowan のフレームあり（回） | 64 B 中の割合 | 全要求中の割合 |
|---|---|---:|---:|---:|---:|
| 花とグラフ | 旧版 | 444,560 | 380,470 | 85.58% | 26.87% |
| 花とグラフ | 変更後 | 440,672 | 377,886 | 85.75% | 29.12% |
| 格子路 | 旧版 | 458,693 | 377,188 | 82.23% | 24.08% |
| 格子路 | 変更後 | 454,979 | 374,752 | 82.37% | 26.15% |

観測できるのは、このサイズでこの関数がスタック上に現れた要求に限られる。
インライン化などで識別できないものや、他のサイズは含めない。要求回数の割合から実行時間の割合は求められない。

### カーソルを作った呼び出し元

変更後について、呼び出し元を記録する別のバイナリで 1 回ずつ調べた。
`NodeData::new` より外側にあるフレームを [addr2line で調べ](sites.py)、
初めて名前が `yu_core::` または `yu_syntax::` で始まる関数に帰属させた（先頭の `<` は除く）。
表は 2 原稿の合計が多い順に 5 件。インライン化された関数を挟む場合があり、すべてを削減できるとは限らない。

| 呼び出し元 | 花とグラフ（回） | 格子路（回） |
|---|---:|---:|
| `single` | 43,474 | 43,511 |
| `rows::source::Source::expr` | 36,491 | 35,295 |
| `bindings::dependencies::walk::Walk::node` | 23,727 | 23,082 |
| `Driver::apply` | 19,466 | 16,092 |
| `Driver::uncached_chain` | 15,536 | 14,630 |

最も多い `script::single` は、直下の子ノードが 1 個であることを検査してその子を返す。
さらに 1 段外の関数を同じ手順で調べると（`--single`）、`Driver::apply` に帰属する要求が
花とグラフで 13,719 回、格子路で 13,974 回あった。子そのものが必要な場合もあるため、
まず関数適用時の引数の読み取りで同じ子を再取得している箇所を調べたい。

## コンパイル時間

ここからは割り当てを集計しないバイナリを使った。[全標本](measurements.jsonl)の `sample` 0 は予熱。
表は本測定の中央値（最小–最大）と、変更後の中央値を旧版の中央値で割った値から 1 を引いた増減率を示す。
最後の列は同じ組の旧版より短かった回数。

[計測器](../2026-12-27-manuscript-compile/paired_compile.py)が版ごとに
[プロセス](../2026-12-27-manuscript-compile/compile.rs)を一つ起動し、原稿と Prelude を保持して交互にコンパイルした。
各巡は予熱 1 組と本測定 3 組。組ごとに新旧の順を入れ替え、2 巡目は原稿の順と最初に実行する版も反転した。
本測定は各版が先に 3 回ずつ、計 6 組（`group` 1、2）。実行、組版と出力の照合は区間外。
CPU 時間は各プロセスの `getrusage` の差分で、親プロセス側の `child_cpu` は使わない。

### 既定の設定

| 原稿 | 区間 | 旧版 ms | 変更後 ms | 増減 | 短縮した組 |
|---|---|---:|---:|---:|
| 花とグラフ | 経過 | 174.437（164.411–241.592） | 172.802（164.965–258.664） | -0.9% | 4/6 |
| 花とグラフ | ユーザー CPU | 172.303（155.724–176.058） | 164.685（157.229–195.447） | -4.4% | 3/6 |
| 花とグラフ | システム CPU | 8.137（0.011–67.227） | 9.848（4.109–87.686） | +21.0% | 3/6 |
| 格子路 | 経過 | 190.682（177.687–312.660） | 220.369（177.705–332.195） | +15.6% | 2/6 |
| 格子路 | ユーザー CPU | 184.159（177.653–192.656） | 186.954（177.475–196.318） | +1.5% | 3/6 |
| 格子路 | システム CPU | 6.071（0.000–119.966） | 33.761（0.190–135.843） | +456.1% | 1/6 |

### コンパイル時のページ設定

PDF 作成の比較後、両版に `MIMALLOC_ALLOW_THP=0` を指定して同じ順で 2 巡を追加した（`group` 3、4）。
設定間では計測の時間帯が異なるため、各設定の中で新旧を比較する。

| 原稿 | 区間 | 旧版 ms | 変更後 ms | 増減 | 短縮した組 |
|---|---|---:|---:|---:|
| 花とグラフ | 経過 | 184.565（166.397–204.612） | 184.364（162.979–204.422） | -0.1% | 3/6 |
| 花とグラフ | ユーザー CPU | 170.675（166.396–193.523） | 167.315（162.942–200.581） | -2.0% | 4/6 |
| 花とグラフ | システム CPU | 5.877（0.000–23.746） | 1.895（0.000–27.864） | -67.7% | 3/6 |
| 格子路 | 経過 | 202.948（180.672–220.782） | 192.734（181.428–214.335） | -5.0% | 3/6 |
| 格子路 | ユーザー CPU | 190.249（180.615–201.045） | 187.193（177.548–196.593） | -1.6% | 4/6 |
| 格子路 | システム CPU | 12.016（0.048–36.022） | 5.818（0.025–20.107） | -51.6% | 3/6 |

## PDF 作成

[前回の計測](../2026-12-27-align-products/README.md)でシステム CPU 時間の変動が大きかったため、
[同じ計測器](../2026-12-27-align-products/pages.py)で THP の設定を分けた。
Linux の設定は `madvise`。既定では `MIMALLOC_ALLOW_THP` を未設定にし、無効の条件では子プロセスだけに `MIMALLOC_ALLOW_THP=0` を指定した。
製品や OS の設定は変更していない。

旧版と変更後の 2 版、既定と無効の 2 設定を組み合わせ、各条件を各順番で 1 回ずつ実行した。
最初の 4 条件を予熱とし、残りは条件ごとに 3 回（`group` 5）。
全体は `math_pdf --timings --flow` の起動から終了まで、コンパイルはその中で報告された区間、システム CPU はプロセス全体の値。

| 原稿 | 区間 | 旧版 ms | 変更後 ms | 増減 | 短縮した組 |
|---|---|---:|---:|---:|
| 花とグラフ | 既定・全体 | 286.032（274.974–308.988） | 314.874（265.034–338.226） | +10.1% | 1/3 |
| 花とグラフ | 既定・コンパイル | 217.881（201.923–266.799） | 219.637（212.235–244.559） | +0.8% | 1/3 |
| 花とグラフ | 既定・システム CPU | 100.158（72.347–107.770） | 113.904（71.864–124.238） | +13.7% | 1/3 |
| 花とグラフ | THP 無効・全体 | 239.427（236.520–255.524） | 233.199（229.695–234.805） | -2.6% | 3/3 |
| 花とグラフ | THP 無効・コンパイル | 197.212（193.419–210.799） | 189.836（188.613–190.115） | -3.7% | 3/3 |
| 花とグラフ | THP 無効・システム CPU | 36.287（11.948–44.549） | 52.029（43.933–75.112） | +43.4% | 0/3 |
| 格子路 | 既定・全体 | 277.275（271.729–288.945） | 289.435（288.063–306.223） | +4.4% | 0/3 |
| 格子路 | 既定・コンパイル | 224.377（219.039–234.424） | 235.812（232.081–250.542） | +5.1% | 0/3 |
| 格子路 | 既定・システム CPU | 55.858（51.660–63.906） | 67.939（63.680–76.379） | +21.6% | 1/3 |
| 格子路 | THP 無効・全体 | 275.226（271.577–298.363） | 265.786（261.868–286.070） | -3.4% | 2/3 |
| 格子路 | THP 無効・コンパイル | 216.903（215.770–242.481） | 210.649（206.574–230.073） | -2.9% | 2/3 |
| 格子路 | THP 無効・システム CPU | 40.229（36.277–47.758） | 24.027（20.020–43.971） | -40.3% | 2/3 |

## 既定設定での追加測定

既定設定では格子路の再コンパイルと両原稿の PDF 作成の中央値が増加し、THP 無効時と増減が逆になった。
この 3 区間で同じ傾向が続くかを確認した。格子路の再コンパイルは順を反転する 2 巡（`group` 6、7）を追加した。
PDF は同じ計測器で既定設定のみを取り出し、各原稿で予熱 1 組、本測定 2 組を交互の順で追加した（`group` 8）。
「全体」は統合後の初回測定と追加測定を合わせた本測定の全標本。

| 区間 | 標本 | 旧版 ms | 変更後 ms | 増減 | 短縮した組 |
|---|---|---:|---:|---:|---:|
| 格子路・再コンパイル | 追加 | 217.259（179.104–278.409） | 197.701（167.138–212.476） | -9.0% | 5/6 |
| 格子路・再コンパイル | 全体 | 205.146（177.687–312.660） | 202.754（167.138–332.195） | -1.2% | 7/12 |
| 花とグラフ・PDF 全体 | 追加 | 250.088（247.791–252.384） | 256.731（249.086–264.376） | +2.7% | 0/2 |
| 花とグラフ・PDF 全体 | 全体 | 274.974（247.791–308.988） | 265.034（249.086–338.226） | -3.6% | 1/5 |
| 格子路・PDF 全体 | 追加 | 277.106（273.917–280.296） | 274.546（254.930–294.162） | -0.9% | 1/2 |
| 格子路・PDF 全体 | 全体 | 277.275（271.729–288.945） | 289.435（254.930–306.223） | +4.4% | 1/5 |

## 検証

- 二分岐の格納と順序、呼び出し側から引き継いだ制限の独立性、整数の基数と 64 ビットの境界、可変・不変の構文木からの名前の取得を検査した。
  単体テスト 187 件、`script_rows` 365 件、他の統合テスト 33 組 887 件、計 1,439 件が通った。同じテストは重複して数えていない。既定で無効な計測 13 件は実行していない。
- [公開型と診断](../2026-12-27-align-products/inspect.rs)を比較し、正常例 3 件の型と実行結果、失敗例 5 件の原因と範囲が一致した。
  花とグラフと格子路で制御命令数（84,064 と 96,879）、警告、数式の文字列集合、公開型、実行時の組版命令を含めた記録も一致した。
  これらの原稿では警告、数式の文字列集合、公開型は空。
- PDF と HTML をバイト単位で照合した。花とグラフは 41,714 バイト と 39,132 バイト、格子路は 86,958 バイト と 135,161 バイトで新旧が一致した。
  描画の検査、ワークスペースと Wasm プレビューのビルド検査、整形、依存グラフの検査も通った。
  PDF の例と Wasm プレビューには、対象外の組版コードで未使用の項目への警告が残る。
  全テスト、実ブラウザ、Lean のビルドと公理監査、他の OS や CPU での検証は行っていない。

## 環境と計測の範囲

- Core i7-12700、WSL2、Linux 6.18.58.1 x86_64、Rust 1.100.1、release、mimalloc、Python 3.14.4。
  `YULANG_CACHE=off`。実時間の比較は論理 CPU 8 に固定した。計測器の各起動前に 4 秒連続で CPU 8 と 9 が各 15% 以下、全体の使用量が 5.2 コア未満になるまで待った。
- 割り当ての集計は論理 CPU 12 を使った。変更箇所の選定には
  [前回の調査](../2026-12-27-inference-storage/README.md)で時間切れとなった `ca2d91739b` の DHAT の部分記録も参照した。
  その記録に含まれる起動や Prelude の読み込みは今回の集計には含めていない。
- ピークや経過時間の悪化を調べるため、許可済みの拡張枠から当初 90 起動、計時合計 600 秒を上限とした。
  最初に `155b6c0306` を基準に比較した後、並行して推論規則の実装と標準ライブラリが変更された。
  戻り値注釈の判定も変更箇所に重なったため、上限を 165 起動に広げ、統合後のコードで同じ比較を 1 度やり直した。
  上表は統合後の値だけを使った。先行計測でも要求回数は 8.29% と 8.51% 減少し、経過時間は原稿や設定によって増減した。
- 比較ごとに計測器を含め 72 起動（総量 4、サイズ別 4、スタック 4、呼び出し元 2、コンパイル 8 × 3、PDF 2 × 17）。
  既定設定の追加 20 起動（コンパイル 2 × 3、PDF 2 × 7）を含め計 164 起動、先行計測 43.210 秒と統合後 41.995 秒の合計 85.205 秒。ビルド、負荷待ち、出力の照合とテストは除く。

## 再現手順

この記録を追加したコミットのルートで、Linux（glibc）、binutils、Bash、Rust、Python 3、TeX Live を使う。
論理 CPU の番号は環境に合わせて選ぶ。実測では先行計測からコンパイル済みの依存ライブラリを複製し、
`yu-core` は別々にビルドした。以下は空のディレクトリから始める手順。

```bash
set -eu -o pipefail
ulimit -s 65536
n=notes/verification/2026-12-27-small-allocations
r=notes/verification/2026-12-27-inference-storage
q=notes/verification/2026-12-27-align-products
v=notes/verification/2026-12-27-manuscript-compile
w=$(mktemp -d)
export YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
mkdir "$w/fonts" "$w/reversed"
for f in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
  ln -s "$(kpsewhich "$f")" "$w/fonts/$f"
done
for version in before after; do
  rev=c059eb0d9b
  if [[ $version == after ]]; then rev=309dedb2b7; fi
  git worktree add --detach "$w/$version" "$rev"
  (cd "$w/$version" && CARGO_TARGET_DIR="$w/target-$version" \
    cargo build -j 4 --locked --release -p yu-core --features syntax,pdf --example math_pdf)
  bin="$w/target-$version/release"
  dep=()
  for d in "$bin"/build/*/*/out; do dep+=(-L "dependency=$d"); done
  for name in yu_core mimalloc libc; do
    file=$(find "$bin/build" -name "lib$name-*.rlib" -print -quit)
    dep+=(--extern "$name=$file")
  done
  rustc --cfg cpu --edition 2024 -C opt-level=3 "$v/compile.rs" "${dep[@]}" -o "$w/driver-$version"
  rustc --edition 2024 -C opt-level=2 "$q/inspect.rs" "${dep[@]}" -o "$w/inspect-$version"
  rustc --edition 2024 -C opt-level=3 "$r/count.rs" "${dep[@]}" -o "$w/count-$version"
  rustc --edition 2024 -C opt-level=3 "$n/sizes.rs" "${dep[@]}" -o "$w/sizes-$version"
  cursor="$w/cursors-$version"
  rustc --edition 2024 -C opt-level=3 --cfg cursors -C relocation-model=static -C link-arg=-no-pie \
    "$n/sizes.rs" "${dep[@]}" -o "$cursor"
  LC_ALL=C readelf -h "$cursor" | grep 'EXEC'
  read -r start size < <(nm -SC "$cursor" | awk '/<rowan::cursor::NodeData>::new$/{print $1,$2}')
  test -n "$size"
  "$w/inspect-$version" > "$w/inspection-$version.txt"
  for task in graphics paths; do
    key="$w/$task-$version"
    src="examples/yumark_$task/main.yu"
    taskset -c 12 "$w/count-$version" "$src" > "$key.alloc"
    taskset -c 12 "$w/sizes-$version" "$src" > "$key.sizes"
    taskset -c 12 "$cursor" "$src" "$start" "$size" > "$key.cursor"
    "$bin/examples/math_pdf" --flow "$src" "$key.pdf"
    "$bin/examples/math_pdf" --html "$src" "$key.html"
    echo "$version" | "$w/driver-$version" "$src" "$key.report" > /dev/null
  done
  if [[ $version == after ]]; then
    cursor="$w/sites-$version"
    rustc --edition 2024 -C opt-level=3 --cfg cursors --cfg sites -C relocation-model=static -C link-arg=-no-pie \
      "$n/sizes.rs" "${dep[@]}" -o "$cursor"
    LC_ALL=C readelf -h "$cursor" | grep 'EXEC'
    read -r start size < <(nm -SC "$cursor" | awk '/<rowan::cursor::NodeData>::new$/{print $1,$2}')
    test -n "$size"
    for task in graphics paths; do
      key="$w/$task-$version"
      src="examples/yumark_$task/main.yu"
      taskset -c 12 "$cursor" "$src" "$start" "$size" > "$key.sites"
      python3 -B "$n/sites.py" "$cursor" "$key.sites"
      python3 -B "$n/sites.py" "$cursor" "$key.sites" --single
    done
  fi
done
cmp "$w/inspection-before.txt" "$w/inspection-after.txt"
for task in graphics paths; do
  for ext in pdf html report; do cmp "$w/$task-before.$ext" "$w/$task-after.$ext"; done
done
for key in driver target; do
  ln -s "$w/$key-before" "$w/reversed/$key-after"
  ln -s "$w/$key-after" "$w/reversed/$key-before"
done
for dir in "$w" "$w/reversed"; do
  tasks="graphics paths"
  if [[ $dir == "$w/reversed" ]]; then tasks="paths graphics"; fi
  for task in $tasks; do taskset -c 8 python3 -B "$v/paired_compile.py" "$task" "$dir"; done
done
for task in graphics paths; do
  taskset -c 8 python3 -B "$q/pages.py" "$task" "$w"
done
for dir in "$w" "$w/reversed"; do
  tasks="graphics paths"
  if [[ $dir == "$w/reversed" ]]; then tasks="paths graphics"; fi
  for task in $tasks; do MIMALLOC_ALLOW_THP=0 taskset -c 8 python3 -B "$v/paired_compile.py" "$task" "$dir"; done
done
for dir in "$w" "$w/reversed"; do
  taskset -c 8 python3 -B "$v/paired_compile.py" paths "$dir"
done
sed -e 's/Path(__file__)\.resolve()\.parents\[3\]/Path.cwd()/' \
    -e 's/^    orders = .*/    orders = ((0, 1), (1, 0), (0, 1))/' \
    "$q/pages.py" > "$w/default.py"
for task in graphics paths; do
  taskset -c 8 python3 -B "$w/default.py" "$task" "$w"
done
```

2、4、7 巡目は `before` と `after` が逆のバイナリを指す。保存時に `build` を元の版名へ戻し、巡を `group` に記録した。

### 回帰テストとビルド検査

```bash
export CARGO_BUILD_JOBS=2 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
cargo test --locked -p yu-core --features syntax,pdf --lib -- script::rows:: script::effects:: \
  integer_literals_match_arbitrary_precision identifier_readers_preserve_names --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_rows -- arithmetic:: joins:: joined_ \
  products:: product_defaults:: fields:: presence:: spreads:: defaults:: structured:: annotations:: \
  inherited:: lists:: equality_impl:: recursive_tags:: manuscript:: --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_blocks --test script_bind --test \
  script_handler_state --test script_operation_callbacks --test script_resumed_hygiene --test \
  script_escape --test script_order --test script_nested_columns --test script_aliases --test \
  script_errors --test junction --test callbacks --test script_shape_diagnostics --test \
  script_partial_annotations --test script_patterns --test script_pairs --test script_ranked_fields --test \
  script_reference_annotations --test script_stored_arrows --test script_apply --test script_lists --test \
  script_list_ports --test script_list_view --test script_poly --test script_weak --test script_casts \
  --test script_choice --test script_handlers --test script_families --test script_modules --test \
  yumark_chapters --test typeset --no-fail-fast -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_rows -- references:: --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_surface -- reference literal integer sigil label operator --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo check --target wasm32-unknown-unknown --locked -p yu-core --features syntax,pdf --example \
  yumark_preview
python3 -B tools/census/yumark_graphics.py "$w/target-after/release/examples/math_pdf"
```
