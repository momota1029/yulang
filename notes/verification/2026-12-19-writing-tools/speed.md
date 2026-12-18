# 執筆用のコンパイルと実行

2026-12-19。論文の組版と文献、PDF、エディターの追加を含む変更全体を、作業開始時の
`ff0fc73e21` と比較した。ひとつの最適化の効果には分離できない。

## 減らす処理と保存条件

- `ba49235806` はメモリ上で閉じた原稿セットだけを対象とする。ファイル名が全て同じで、
  各出現の前置部、読み込みの要求、宣言、機能フラグ、本文の計画が合えば、
  モジュールの探索とリンクを省く。本文と式から得た値、位置、各ファイルの内容は
  今回のものを渡す。読み込み失敗や不一致があれば元の順で探索からやり直す。
  比較はファイル集合と原稿の大きさに依存する。以前の一版の名前と関連する構文木を保持する。
- `d03dcf4377` は VM で平坦なリストを添字で読むときのカーソル探索を省く。
  方眼紙の論文の命令列は 62,295 命令。変更前の診断用ビルドで
  `run_session` の命令取得ごとに数えると Read は 11,464 回、Walk は 3,358 回だった。
  単一要素、葉または完成済みの配列でのみ直接取り出す。
  範囲外の診断は通常の命令が担い、書き込み前に退避と選択肢の記録を共通の経路で行う。
  整数のコピー先が既に無印の整数なら確保済みの領域を再利用する。
- `798b0d0299` は閉じた初期化式から得た固定の下限を一要素の強連結成分でそのまま使う。
  他の関数に要求を送らず、入力にも依存しないとき、引数の上限は全体で転送はない。
  後続の呼出側には同じ署名を渡し、初期化式ごとに制約グラフの二つの頂点を省く。
  核の呼出規則、リストの意味、実行時の効果の順序は変えていない。Rust の最適化と
  核との一致は自動テストで照合した範囲に限る。新しい Lean の証明はない。

## ネイティブ

WSL2 Linux x86-64、Core i7-12700、rustc 1.100.1、release、mimalloc。
[プローブ](../../../tools/census/inference_time/authoring.rs)を両方のライブラリにリンクした。
各版一プロセスで標準環境とフォントの準備後に一組予熱し、各組で先後を交替する。
各回の初回は新規の原稿セッション。計測からプロセス起動とフォントの準備は除く。
実測時の候補は `e9f422c962` に上記三つの実行系変更を適用した状態。
再現にはその後に引数の型表示と LSP を含めた `798b0d0299` を使える。
両版のコンパイル用ディレクトリはこの比較専用とする。

```sh
tmp=$(mktemp -d)
git worktree add --detach "$tmp/base" ff0fc73e21
git worktree add --detach "$tmp/new" 798b0d0299
for side in base new; do
  (cd "$tmp/$side" && CARGO_TARGET_DIR="$tmp/out-$side" cargo build --release --locked -p yu-core --features syntax,pdf --lib)
done
taskset -c 6 python3 -B tools/census/inference_time/authoring.py "$tmp/out-base" "$tmp/out-new"
taskset -c 4 python3 -B tools/census/inference_time/authoring.py --pairs 5 "$tmp/out-base" "$tmp/out-new"
```

[3 組](native-3.txt)で通常例 40 本の差が小さく、数式の初回のばらつきが大きかったため、
[5 組](native-5.txt)でも比較した。単位は ms。下表は後者の中央値（最小–最大）。
通常例の制御語数が一致した。二つの原稿は 51 番目の式または子の章の平方根を編集し、
元に戻した。編集の欄はその二回を合わせた十標本。各版とも編集時だけコードを再利用し、
全版で VM の返り値と組版命令列をバイト単位で比較した。組版命令の解釈と PDF 作成は含まない。

| 入力と処理 | 変更前 | 変更後 |
|---|---:|---:|
| 通常 40 本のコンパイルの和 | 18.505 (15.338–20.247) | 16.603 (14.926–24.491) |
| 100 式の初回コンパイル | 125.081 (122.040–140.229) | 121.373 (116.719–523.158) |
| 100 式の編集時コンパイル | 1.496 (1.368–1.648) | 1.532 (1.405–1.868) |
| 100 式の初回 VM | 25.664 (20.959–28.158) | 22.790 (22.418–30.164) |
| 100 式の編集時 VM | 25.874 (21.286–28.990) | 26.246 (21.715–32.300) |
| 方眼紙の初回コンパイル | 151.351 (135.537–181.093) | 170.779 (154.329–230.349) |
| 方眼紙の編集時コンパイル | 1.656 (1.535–4.709) | 0.369 (0.331–0.604) |
| 方眼紙の初回 VM | 4.950 (4.714–5.933) | 5.108 (4.855–6.556) |
| 方眼紙の編集時 VM | 4.791 (4.332–5.702) | 4.760 (4.445–6.579) |

複数ファイルの編集時コンパイルは 77.7% 短縮した。同じ原稿の初回コンパイルは
5 組とも遅く、中央値で 12.8% 増えた。標準の文献機能を使わない場合にも
その宣言を処理するコストが候補だが、この比較だけでは原因を特定できない。
100 式の初回 VM は両実験で中央値が約 11% 下がったものの範囲は重なる。
他の項目もばらつきが大きく、全体的な高速化は未確認。

## ブラウザ

Chromium 159.0.8154.58、同じ WSL2 で予熱一組と先後を交替した三組。
[記録](browser.json)は一組に各版二編集を含む。基準の HTML は
`1c8e584adb`（`ff0fc73e21` での変更は記録のみ）。候補はプロジェクトの再利用と
リスト読み出しの変更まで。固定初期化式の変更と後から追加した Yumark の色分けは含まない。
各版で npm ci と [書体の準備](../../../web/playground/README.md)を済ませてから生成する。

```sh
CARGO_TARGET_DIR=/tmp/yumark-version sh web/playground/scripts/build-preview.sh --packages
# 各版で生成した yumark-packages.html を new.html と base.html として指定する
CHROMIUM="$(command -v chromium)" taskset -c 0,2,4,6,8,10 node web/playground/scripts/check-preview-packages.mjs new.html base.html --compare-edits
```

ページと原稿位置の一致を確認した。ms の中央値（最小–最大）は次のとおり。

| 編集時の処理 | 変更前 | 変更後 |
|---|---:|---:|
| コンパイル | 3.80 (3.7–9.0) | 1.30 (1.0–2.0) |
| 実行と引数 | 10.30 (8.6–12.3) | 9.95 (8.0–16.1) |
| 組版 | 0.55 (0.4–0.8) | 0.60 (0.6–2.8) |
| 描画まで | 19.25 (16.4–25.1) | 19.60 (13.2–28.1) |
| 経過 | 40.75 (32.7–42.6) | 46.20 (34.2–57.0) |

コンパイルは 65.8% 短縮。表示までの改善は確認できない。PDF と書誌を含むローカル
HTML は 21,539,231 から 22,504,165 バイトに増えた。

### 色分けを追加した版

色分けを組版用 Worker へ移した後の編集に影響があるか、上と同じ比較を
`1af548708f` でも行った。[三組の記録](browser-final.json)では二ページの紙面と原稿位置が
前後で一致した。初回はどちらも事前コンパイル済みで、測定は編集と復元だけを対象にする。
色分けは組版の完了から 180 ms 後に実行する。連続入力時の紙面の待ち時間には含まれず、
色分け自体の所要時間や実行中に次の入力が重なる場合は測っていない。

| 編集時の処理（ms） | 変更前 | 変更後 |
|---|---:|---:|
| コンパイル | 3.40 (3.0–5.6) | 1.05 (0.9–1.2) |
| 実行と引数 | 9.90 (8.0–10.8) | 9.45 (8.3–10.9) |
| 組版 | 0.40 (0.4–1.4) | 0.55 (0.4–0.7) |
| 描画まで | 17.65 (14.9–23.6) | 15.35 (14.4–18.3) |
| 経過 | 41.65 (39.8–54.1) | 41.85 (35.5–45.4) |

編集時のコンパイルは 69.1% 短縮した。描画までの時間にはばらつきがあり、
経過時間の中央値はほぼ同じ。最終の方眼紙の HTML は 22,509,675 バイト。
命令の調査二起動、ブラウザ二起動、ネイティブ四起動で通常枠の計八起動を使用した。
最後の比較は 6.42 秒で、全計測は合計約一分。

## 条件付きのレコード拡張

上の比較後に、書誌レコードの省略可能な項目に着目した。
`reference_record` のように既存のレコードと一項目追加したものを合流させると、
[境界の走査](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/project.rs)
が同じ展開元へ複数の経路で戻る。合流を繰り返すと展開する木は指数的に大きくなり得る。
探索には木の大きさと深さの上限がある。

[展開元の記録](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/project/spreads.rs)
は不変のグラフから一つの型を取り出す間だけ保持する。正の位置で関数を含まない場合、
同じ頂点に記録する展開元・選択肢・閉じた型は同一になる。
成功済みの深さ以下では、その部分木と同じ予算を消費して走査を省く。
関数を含む経路では引数と効果行の観測の順序と重複が必要なため再走査する。
追加の領域は記録した展開元の数に比例する。関数の訪問時にカウンタを一つ進める。
核の型規則、探索上限、実行する命令列は変更しない。

```sh
cargo test --locked -p yu-core --features syntax,pdf --lib 'graph::project::spreads::' -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_rows --test editor --test yumark_chapters -- --test-threads=2
tmp=$(mktemp -d)
sed -n '/^my reference_record(/,/^pub references /{ /^pub references /!p; }' lib/std/yumark/typeset.yu | sed '1s/^my /our /' > "$tmp/record.yu"
cargo run --locked -p yu-core --features syntax,pdf --bin yulang -- check --types-full "$tmp/record.yu"
```

直接走査と比べる三件で、四段と十二段の拡張、深さと残り予算の境界、入れ子の関数の
引数の観測を検査した。十二項目の書誌を単独で検査したときの型表示は変更前後とも
`…` のまま。上限を超えた型を表示できるようにはならない。この変更の時間は未計測。

## 推論グラフの小さい強連結成分

[グラフの分割](../../../crates/yu-core/src/recursive/graph.rs)で、一頂点の成分と
二頂点の相互再帰のために個別の配列を確保していた。各成分の先頭二要素までは
`SmallVec` の内部に置く。二要素以内なら構築時にその成分専用のヒープ領域が要らない。
三要素以降で配列に移し、そのとき先頭の二語をコピーする。成分一覧そのものの領域は必要。
型推論の処理に渡す定義の参照も二つまで同様に保持する。計算量は引き続き頂点数と
辺数の和に比例する。この変更の速度は未計測。

核の [RustCollect](../../../lean/Yulang/RustCollect.lean) と
[RustPublication](../../../lean/Yulang/RustPublication.lean) は頂点の列の順序、
割当ての成功と配列操作の意味を前提とする。生成する Rust の格納型だけを変更した。
`SmallVec` 自体の正しさを Lean で証明したものではない。

```sh
tmp=$(mktemp -d)
(cd lean && LEAN_NUM_THREADS=3 lake build --wfail Yulang.RustPublication Yulang.RustFinish Yulang.MethodReplay &&
  lake env lean --trust=0 --run RunRustGraph.lean)
YULANG_GRAPH_REPORT="$tmp/Replay.lean" cargo test --locked -p yu-core --features syntax,pdf --lib 'recursive::graph::' -- --test-threads=2
(cd lean && lake env lean --trust=0 "$tmp/Replay.lean")
```

生成する四ファイルが一致し、Rust の四件と Lean による再生が成功した。
三頂点の有向グラフ全通りと保留箇所の全組合せ、十万頂点の閉路、成分サイズ
一・二・三を連ねたグラフ、実際のメソッド解決を含む。再生時には順序や安全性判定を
故意に破った六件も拒否する。全ライブラリの公理監査はここでは行っていない。

## 閉じた初期値と VM の単項命令

`b47ef4d3fd` ではリテラルか先行する閉じた初期値を一つ読む文字列化、書式指定、
型注釈について、入力の制約をその場で検査できるときに限り結果の型の範囲を記録する。
数値の拡大命令と注釈で指定された型の範囲は通常の推論と同じに保つ。
リンクの端点、未解決の読み出し、入れ子、不適合な入力は従来の推論を通る。
閉じた初期値には呼び出しがないので、特殊化時の命令走査も省く。
デバッグ時には通常の走査と照合する。外部から読み込む命令列の検証は従来どおり。

[ClosedInitializers](../../../lean/Yulang/ClosedInitializers.lean) で単項の制約を加えた。
入力の範囲が定義域に収まり結果の範囲が決まる場合に、中間の型変数を隠した制約と
結果の下限を使う制約が同値であることを扱う。下の二定理は公理に依存しない。
Rust からこの核への変換や VM の実装はこの定理の対象外。

`b93eb16535` の VM は該当する三命令の列を直接処理する。文字列化と書式指定では
スタックへのコピーを省き、変換前の多倍長整数も借用できる。数値の拡大には所有値が要る。
命令列の長さの判定は定数時間で、文字への変換自体の計算量は変わらない。

```sh
tmp=$(mktemp -d)
cat > "$tmp/ClosedAudit.lean" <<'EOF'
import Yulang.ClosedInitializers
#print axioms Yulang.ClosedInitializers.masks
#print axioms Yulang.ClosedInitializers.replace
EOF
(cd lean && LEAN_NUM_THREADS=3 lake build --wfail Yulang.ClosedInitializers &&
  lake env lean --trust=0 "$tmp/ClosedAudit.lean")
cargo test --locked -p yu-core --features syntax,pdf --lib -- 'recursive::branch::vm::' 'recursive::branch::compile::' 'recursive::branch::infer::' 'syntax::script::document::' --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test recursive --test recursive_case --test union_program --test union_capture --test union_image --test union_numbers --test union_index --test script_order --test script_casts --test script_incremental --test script_surface --test script_text --test script_rows --test editor --test yumark_chapters -- --test-threads=2
git worktree add --detach "$tmp/base" 398c2db2e3
for version in base candidate; do
  (if [ "$version" = base ]; then cd "$tmp/base" || exit 1; fi
   CARGO_TARGET_DIR="$tmp/out-$version" cargo build --release --locked -p yu-core --features syntax,pdf --lib --bin yulang --example math_pdf) || exit 1
done
python3 -B tools/census/authoring_outputs.py "$tmp/out-base/release" "$tmp/out-candidate/release"
git worktree remove "$tmp/base"
```

ライブラリの対象 71 件と結合テスト 1,019 件が成功し、計測用の 1 件は除外した。
[出力の照合](../../../tools/census/authoring_outputs.py)には上記のネイティブ環境と
組版用の書体を使う。通常例 40 本の型表示・出力・実行後の値が一致した。
別行式 100 個の 51 個目と方眼紙の論文の子章で式を変え、編集を取り消した。
二つの原稿の各三状態で PDF のバイト列と原稿位置が一致し、編集で PDF が変わり、
取り消すと最初と一致した。ここで比較したのは出力だけで、この変更の速度は未計測。

## 書誌レコードの構築

`ed1200b2aa` の [reference_record](../../../lib/std/yumark/typeset.yu) は、各列の有無を
添字で調べ、存在する場合は同じ添字で値を再取得していた。さらに、最初の三項目から
順に一度ずつ追加する列にも `{..base,title:v[3]}` のような既定値の指定を使っていた。
[型の仕様 §4.3](../../../spec/04-types.md) では先に書いた項目が優先される。
展開元にその名前があり得ると、[制約の生成](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/product.rs)
は既定値の使用を決めるために追加の要求と検査を作る。

[書誌の読み手](../../../crates/yu-core/src/recursive/branch/vm/primitive/references.rs)
から受け取る一行は、キー、種類、著者、十二項目の順の十五列である。固定長のリストに
パターン照合し、それぞれの名前を束縛してから `{title,..base}` のように追加する。
核では既に評価した値の読み出しと一意な名前のレコード構築になる。同名の項目が
存在しないことと各列の読み出しに効果がないことに依存する。一般の record の式を
並べ替える規則は導入していない。途中の各レコードで項目を省く分岐はそのまま残る。
書誌を使わない原稿でも標準ライブラリの宣言は初回の解析対象になる。時間差は未計測。

[書誌の検査](../../../tools/census/yumark_sources.py)を変更前後で実行した。著者二人と
全列に値を持つ項目、先頭・中間・末尾の列が空文字で他の列が欠けた項目について、
自作書式が受け取った値を HTML で検査した。BibTeX のページ範囲の二つのハイフンは
`biblatex` がダッシュに変換し、TOML の文字列ではそのまま残る。標準書式の表示は同じ。
この関数単独の型表示は引き続き `…` で、射影の上限は変更していない。

```sh
cargo build --locked -p yu-core --features syntax,pdf --example math_pdf
python3 -B tools/census/yumark_sources.py "${CARGO_TARGET_DIR:-target}/debug/examples/math_pdf"
```

## 形の方程式の処理順

`8429a3a058` は[形を合わせる処理](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/shape.rs)
の入力を参照で受け取る。以前は型グラフで未処理の辺を全て複製していた。
合流と演算子の検査でも、条件を満たす辺を新しいキューに集めていた。
この三箇所で元の辺を順に読み、二つの関数の引数や結果などから生じる方程式だけを
キューに入れる。失敗後の診断と後続の値の伝播には元の辺を残す。
リストの要素から新しく作った方程式はすでにキューにあるため、そのまま使う。

[Lean の ShapeQueue.equivalent](../../../lean/Yulang/ShapeQueue.lean) は同一の併合操作を
前提に、任意のステップ数での状態と残りのキュー、または失敗が一致することを扱う。
一つのキューの内容は、常に元の辺の未読部分と生成した方程式の列を連結したものになる。
この性質は Rust の併合操作自体や停止性を保証しない。
併合回数と処理順は同じで、最初の辺の数に比例する作業用の複製が不要になる。
生成する方程式のための領域は引き続き必要。時間とメモリの実測は行っていない。

```sh
tmp=$(mktemp -d)
printf '%s\n' 'import Yulang.ShapeQueue' '#print axioms Yulang.ShapeQueue.equivalent' > "$tmp/QueueAudit.lean"
(cd lean && LEAN_NUM_THREADS=3 lake build --wfail Yulang.ShapeQueue &&
  lake env lean --trust=0 "$tmp/QueueAudit.lean")
cargo test --locked -p yu-core --features syntax,pdf --lib 'syntax::script::rows::shape::' -- --test-threads=2
```

この定理に公理への依存はなかった。Rust の対象四件では初期の辺と子の方程式が逆向きに
同じ二点を結ぶ場合の代表、元の辺と生成した辺のそれぞれでの衝突、閉路を検査した。
「閉じた初期値と VM の単項命令」の結合テストは 1,021 件成功し、計測用一件を除外した。
同じ節のリリース版の比較で基準を `b93eb16535` に置き換え、書誌の変更 `9aebc9240c`
を含むこの版と照合した。通常例 40 本、数式 100 個と方眼紙の論文の各三状態で
型表示・実行結果または PDF・原稿位置が一致した。追加の時間計測は行っていない。

## レコードと組の項目表を共有する

`00130443ca` では、[形の照合](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/shape.rs)
を始めるごとに、レコードの項目名や組の添字から型の頂点番号への表を全件複製していた。
同じグラフでも分岐の合流、演算子、最後の値の照合でそれぞれ形を調べることがある。
メソッドなどの選択のためにグラフを仮に解くときにも複製していた。
標準ライブラリの `reference_record` が扱う条件付きのレコード拡張も対象になる。
この経路が以前の初回コンパイルの遅れをどれだけ説明するかは不明。

`9f994787ab` は [項目表](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/product/ports.rs)
を読み取り中は共有する。型の頂点番号が同じ仮のグラフでも、上限・下限、効果行、
項目の有無は別々に処理する。別の成分で開き直す型のための記録は従来どおり独立して保持する。
[型の仕様 §4.3](../../../spec/04-types.md) の幅の検査や、重複する項目でどちらを優先するかは変わらない。

- 非空の表を初めて持つときに `Rc` 一つ分の確保が増える。空の表には不要。
  表の共有は項目数と名前の長さに依存せず一回の参照カウント更新で済む。
  グラフ全体の複製には項目表の個数や他の辺の数に応じた処理が残る。
- 共有中の表への最初の書き込みでは元の表を複製する。空のレコードと併合するときには
  相手の表をそのまま使う。両方にある項目の方程式は同じ順で一つずつ生成する。
  表の変更が多い場合や、共有されない小さな表では追加の確保や検索の負担が残る。
- [ShapeProducts](../../../lean/Yulang/ShapeProducts.lean) の `disjoint` は、右の名前が一意で
  左にないとき、併合結果が全項目を順に入れた表と一致し、子の方程式が空になることを扱う。
  `covered` は、右の全項目が左にあれば元の表を保ち、対応する方程式の列が得られることを扱う。
  項目と頂点の番号を自然数で表したモデルである。Rust の順序付き表やメモリ管理の正しさ、
  推論全体の健全性までは述べていない。

```sh
tmp=$(mktemp -d)
printf '%s\n' 'import Yulang.ShapeProducts' '#print axioms Yulang.ShapeProducts.disjoint' \
  '#print axioms Yulang.ShapeProducts.covered' > "$tmp/FieldAudit.lean"
(cd lean && LEAN_NUM_THREADS=2 lake build --wfail Yulang.ShapeProducts &&
  lake env lean --trust=0 "$tmp/FieldAudit.lean")
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  'syntax::script::rows::shape::' 'graph::project::spreads::' 'rows::product::ports::' --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  check_weak_displays_mixed_polarities check_sparse_interface --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf \
  --test script_modules --test script_order --test script_casts --test script_incremental \
  --test script_surface --test script_text --test script_rows --test editor \
  --test yumark_chapters --test script_shape_diagnostics --test script_errors --test script_apply \
  -- --test-threads=2
git worktree add --detach "$tmp/base" 00130443ca
git worktree add --detach "$tmp/new" 9f994787ab
for version in base new; do
  (cd "$tmp/$version" && CARGO_TARGET_DIR="$tmp/out-$version" cargo build --locked --release \
    -p yu-core --features syntax,pdf --lib --bin yulang --example math_pdf) || exit 1
done
# 照合用スクリプトには 57d03f8b9c の版を使う。
python3 -B tools/census/authoring_outputs.py "$tmp/out-base/release" "$tmp/out-new/release"
for version in base new; do
  python3 -B tools/census/yumark_sources.py "$tmp/out-$version/release/examples/math_pdf" || exit 1
  git worktree remove "$tmp/$version"
done
```

Lean の二つの補題はいずれも公理への依存がなかった。ライブラリの 9 件と 2 件、
結合テスト 1,048 件が成功し、計測用の `paired_edits` 一件を除外した。
四項目から左右に選ぶ全 256 組で併合結果と方程式の順序、元の表が不変であることを検査した。
仮のグラフで展開元の一項目を消しても、共有していた結果や元のグラフには波及しない。

[リリース版の照合](../../../tools/census/authoring_outputs.py)で、通常の 40 例の型、
出力と実行後の値が一致した。既定値や組の取り違えなど四例で診断の種類と出力全体が一致した。
別行式 100 個、方眼紙の子章、`refs.bib` と `refs.toml` のそれぞれで、初版・編集後・取り消し後の
PDF と原稿位置が一致した。編集時には再利用され、取り消すと最初の結果に戻る。
両版の [書誌検査](../../../tools/census/yumark_sources.py)も成功した。追加の時間計測は行っていない。

[検査手順](README.md)の標準入出力、Neovim、Playground と単一 HTML の操作も成功した。
Chromium で保存した文献の編集前後と復元後の PDF はネイティブ版と一致した。
リンク検査で使う `mutool` が ICC 非対応を警告した。色管理は検証対象に含めていない。
`cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --locked`、
`cargo check --locked -p yu-core --no-default-features` と
`cargo check --locked -p yu-core --features syntax,pdf --lib --tests` も成功した。
全テストの実行と Lean 全体の公理監査は行っていない。

## 項目の共有までの再比較と標準の文献定義の切り分け

2026-12-19。初回コンパイルの増加が続くか、未使用の文献定義だけを変えたときにも
再現するかを調べた。上記と同じネイティブ環境で CPU 4 に固定した。
一方のプロセスが一組分の入力を全て処理した後に他方を動かす。各比較で一組を予熱し、
奇数組は版 1、偶数組は版 0 から始めた。物理的な実行順をそろえて見られるよう、
[プローブの制御](../../../tools/census/inference_time/authoring.py)に 12 組と順序別の集計を加えた。
ユーザー承認の追加上限は 4 起動、3 分。実際は 2 起動ずつで計 4 起動、13.42 秒と
18.94 秒（リンクを含む）。累計 12 起動。下記はこの追加分の再現手順。

```sh
tmp=$(mktemp -d)
git worktree add --detach "$tmp/start" ff0fc73e21
git worktree add --detach "$tmp/shared" 9f994787ab
git worktree add --detach "$tmp/control" 9f994787ab
file=lib/std/yumark/typeset.yu
git show "ff0fc73e21:$file" > "$tmp/control/$file"
git -C "$tmp/control" diff --stat
for version in start shared control; do
  (cd "$tmp/$version" && CARGO_TARGET_DIR="$tmp/out-$version" cargo build --release --locked \
    -p yu-core --features syntax,pdf --lib) || exit 1
done
probe=tools/census/inference_time/authoring.py
timeout 75 taskset -c 4 python3 -B "$probe" --pairs 5 "$tmp/out-start" "$tmp/out-shared"
timeout 87 taskset -c 4 python3 -B "$probe" --pairs 12 "$tmp/out-control" "$tmp/out-shared"
git -C "$tmp/control" show "HEAD:$file" > "$tmp/control/$file"
for version in start shared control; do git worktree remove "$tmp/$version" || exit 1; done
```

[開始時と項目共有までの 5 組](native-shared-5.txt)は変更全体の比較である。
下表は ms の中央値（最小–最大）。編集は 5 回の変更と 5 回の取り消しを合わせた。
各回で通常例の制御語数と原稿の実行結果、組版命令列が一致した。
添付文献から編集位置を返す変更は両版ともに含まない。

| 入力と処理 | 開始時 `ff0fc73e21` | 項目共有まで `9f994787ab` |
|---|---:|---:|
| 通常 40 本のコンパイルの和 | 19.802 (14.651–20.439) | 18.640 (15.116–22.529) |
| 100 式の初回コンパイル | 180.478 (114.983–205.263) | 125.211 (103.640–205.161) |
| 100 式の編集時コンパイル | 1.424 (1.262–1.753) | 1.392 (1.269–1.803) |
| 100 式の初回 VM | 22.607 (21.926–24.552) | 22.885 (21.377–26.549) |
| 100 式の編集時 VM | 22.418 (21.621–23.938) | 21.673 (19.428–24.249) |
| 方眼紙の初回コンパイル | 129.376 (121.795–179.519) | 140.790 (127.201–149.578) |
| 方眼紙の編集時コンパイル | 1.586 (1.378–2.819) | 0.335 (0.288–0.380) |
| 方眼紙の初回 VM | 5.429 (4.640–5.673) | 5.034 (4.905–5.665) |
| 方眼紙の編集時 VM | 4.631 (4.224–6.443) | 4.291 (3.878–5.660) |

方眼紙は編集時の全 10 回で短縮し、中央値で 78.9% 減った。初回は 5 組中 3 組で遅く、
中央値で 8.8% 増えた。VM の差は各版のばらつきの範囲に収まる。
通常 40 本と 100 式の初回はどちらも 5 組全てで先に測った版が速く、候補が先の組が
一つ多い。特に 100 式の中央値の差をそのまま改善率に使えない。

[文献定義だけを切り替えた 12 組](native-catalogue-12.txt)では Rust と他の標準モジュールを
`9f994787ab` にそろえた。対照は `typeset.yu` だけを開始時に戻した検査専用のビルド。
方眼紙はこのモジュールを開くが文献を使わない。100 式は描画定義を原稿内に持つ。
初回の列は各版の中央値（最小–最大）、差の列は各組で現行版から対照を引いた値の中央値。
それぞれの順序が 6 組ずつあり、全て ms。

| 初回コンパイル | 対照（版 0） | 現行（版 1） | 対照が先の差 | 現行が先の差 |
|---|---:|---:|---:|---:|
| 通常 40 本 | 18.029 (14.507–22.265) | 18.271 (14.564–26.213) | +4.753 | −5.519 |
| 100 式 | 132.375 (103.806–209.784) | 151.436 (103.494–211.805) | +75.354 | −48.504 |
| 方眼紙 | 140.121 (122.291–177.295) | 146.177 (124.553–191.862) | +20.359 | −3.973 |

方眼紙は現行が速い組も遅い組も 6 組で、組内差の中央値は +0.843 ms。
通常 40 本と 100 式は 12 組全てで先に測った版が速い。この交替方法では各組の
先頭が直前の組の末尾と同じプロセスになる。同じプロセスの連続使用と組内の順番が
重なっており、文献定義の追加で生じた負担の大きさは確定できない。
今後の切り分けには、先頭が直前と同じ場合と異なる場合を同数含む順序が必要になる。
今回の結果から標準モジュールの公開範囲や型検査の対象は変えていない。

次回用に `--balanced --pairs 4` または `--balanced --pairs 12` を用意した。
予熱を 0 → 1 とし、各組の先頭を 1, 1, 0, 0 の順で繰り返す。
先頭の版が直前の組の末尾と同じかどうかと、どちらの版を先に実行するかの四通りを
同数ずつ含む。後半は常に別の版に続くため、この分け方でも全ての実行条件は一致しない。
この時点では新しい順序での計時は行っていない。

`python3 -B tools/census/inference_time/test_authoring.py` で四通りの回数と
模擬データの編集二回の集計を検査し、上の 5 組と 12 組の記録から交替順の集計結果を再現した。

### 実行順をそろえて既存の標本を再集計する

[順番別の集計](../../../tools/census/inference_time/authoring_slots.py)は保存した標本だけを読む。
上の文献定義の 12 組を、隣り合う 2 組ずつに区切り、先頭どうしと後半どうしを比較した。
例えば 1 組目は版 1 → 版 0、2 組目は版 0 → 版 1。先頭では 1 組目から 2 組目を引き、
後半では逆に 2 組目から 1 組目を引く。いずれも版 1（現行）から版 0（対照）を引いた
差の中央値と範囲を示す。差が負なら現行のほうが速い。各列 6 件、単位は ms。

| 初回コンパイル | 先頭どうし（同じプロセスが連続） | 後半どうし（プロセスが交替） |
|---|---:|---:|
| 通常 40 本 | −0.229 (−2.018～+2.183) | −0.671 (−1.431～+5.848) |
| 100 式 | +1.445 (−12.332～+21.041) | +35.040 (−33.965～+52.576) |
| 方眼紙 | +3.898 (−45.500～+34.249) | +9.474 (−10.628～+50.203) |

通常 40 本は組内の差に比べて中央値の差が小さくなった。方眼紙は先頭で 6 件中 3 件、
後半で 6 件中 5 件が現行のほうが遅かった。文献定義を使わない 100 式でも後半に大きな
ばらつきがある。同じ順番を比べても前後の組の間に生じる環境の変化は取り除けない。
この再集計から文献定義のコストを確定することはできない。

```sh
python3 -B tools/census/inference_time/test_authoring.py
python3 -B tools/census/inference_time/authoring_slots.py notes/verification/2026-12-19-writing-tools/native-catalogue-12.txt
```

交替順の標本数が奇数なら、余った一組を捨てずにエラーを返す。
`--balanced` の記録では 4 組ごとに 1 組目と 3 組目、2 組目と 4 組目を対応させ、
先頭どうしは直前のプロセスが同じ場合と違う場合に分ける。模擬標本でこの対応と、
重複した版や不完全な組を拒否することを確認した。この再集計での追加起動は 0。

### 直前のプロセスと先後をそろえた追加比較

2026-12-19。初回に文献を使わない原稿でも文献定義の処理を減らす必要があるかを判断するため、
上の三つの release ビルドをそのまま使った。プローブは `6ff8971f3a` の版。
[開始時との差](native-balanced-12.txt)と
[文献定義だけを変えた差](native-catalogue-balanced-12.txt)を各一組の予熱と 12 組で測った。
ユーザーが承認した追加 4 起動を使い、CPU 4 に固定して順に 18.850 秒、17.894 秒
（リンク込み）。累計 16 起動。予熱を含む全回で通常例の制御語数、両原稿の各版の
VM の返り値と組版命令列が一致し、編集と取り消しだけが差分コンパイルになった。
この二つの比較は書誌の原稿位置と LSP を追加する前のビルドを使っている。

上の 5 組と 12 組の再現手順でビルドした後、次のコマンドに差し替える。
`--balanced` は測定の先頭を 1, 1, 0, 0 の順に交替し、前節と同じ対応で位置をそろえる。

```sh
probe=tools/census/inference_time/authoring.py
for version in start control; do
  timeout 75 taskset -c 4 python3 -B "$probe" --balanced --pairs 12 \
    "$tmp/out-$version" "$tmp/out-shared" > "$tmp/$version.txt" || exit 1
  python3 -B tools/census/inference_time/authoring_slots.py "$tmp/$version.txt"
done
```

全て ms。版ごとの列は中央値（最小–最大）。差の列は同じ実行位置を対応させ、
版 1 から版 0 を引いた値の中央値。正なら版 1 が遅い。先頭の二列は直前のプロセスが
同じ場合と異なる場合でそれぞれ 3 件、後半は 6 件。編集は変更と取り消しを合わせて
件数が各列で倍になる。各版の中央値の差は、対応する測定の差の中央値とは異なる。

開始時 `ff0fc73e21`（版 0）と項目共有まで `9f994787ab`（版 1）を比較した。

| 入力と処理 | 版 0 | 版 1 | 先頭・連続 | 先頭・交替 | 後半 |
|---|---:|---:|---:|---:|---:|
| 通常 40 本のコンパイルの和 | 17.535 (14.387–24.527) | 18.803 (14.153–21.429) | +1.022 | +0.008 | -0.518 |
| 100 式の初回コンパイル | 159.807 (113.822–227.306) | 148.798 (100.004–202.187) | -9.102 | +3.854 | -43.825 |
| 100 式の編集時コンパイル | 1.452 (1.261–1.571) | 1.412 (1.224–1.604) | +0.011 | -0.036 | -0.011 |
| 100 式の初回 VM | 22.795 (20.368–24.564) | 21.989 (20.600–28.114) | -0.143 | -2.013 | +0.146 |
| 100 式の編集時 VM | 22.351 (20.476–25.858) | 22.013 (19.985–47.250) | +0.324 | -1.539 | +0.540 |
| 方眼紙の初回コンパイル | 137.574 (120.117–157.827) | 159.362 (119.232–211.819) | -7.658 | +10.919 | +40.712 |
| 方眼紙の編集時コンパイル | 1.603 (1.324–1.953) | 0.342 (0.290–0.489) | -1.288 | -1.343 | -1.213 |
| 方眼紙の初回 VM | 5.360 (4.767–6.163) | 5.068 (4.289–5.862) | -0.402 | -0.255 | -0.112 |
| 方眼紙の編集時 VM | 4.873 (3.999–6.408) | 4.494 (3.837–6.032) | -0.659 | -0.734 | +0.162 |

同じ `9f994787ab` で `typeset.yu` だけ開始時に戻した対照（版 0）と戻す前（版 1）を比較した。

| 入力と処理 | 版 0 | 版 1 | 先頭・連続 | 先頭・交替 | 後半 |
|---|---:|---:|---:|---:|---:|
| 通常 40 本のコンパイルの和 | 15.752 (14.390–22.082) | 15.053 (14.392–19.401) | +0.419 | +0.479 | -1.389 |
| 100 式の初回コンパイル | 118.169 (103.016–183.511) | 132.103 (103.468–151.666) | +19.424 | +28.784 | -8.008 |
| 方眼紙の初回コンパイル | 140.377 (116.220–183.699) | 163.490 (129.043–191.443) | +0.026 | +10.715 | +25.121 |
| 方眼紙の編集時コンパイル | 0.338 (0.295–0.399) | 0.351 (0.283–0.408) | -0.010 | +0.019 | -0.001 |

方眼紙の編集時コンパイルは開始時より 78.7% 短く、同じ実行位置でも 24 件全てで短縮した。
初回コンパイルは開始時より 15.8%、文献定義だけの比較でも 16.5% 長い。
同じ位置で比べるとそれぞれ 12 件中 9 件で増加し、特に後半はどちらも 6 件中 5 件で増加した。
初回に未使用の文献定義を処理するコストを調べる根拠になる。ただし文献定義を使わない
100 式でも順番によって差の符号が変わる。初回の増加全てが文献処理で生じたとは言えない。
VM は方眼紙の初回に短縮の傾向があるが、編集時は後半に差が逆転する。
通常例、100 式、VM 全体の一貫した短縮は確認できなかった。

## レコードの同じ項目を伝えるときに頂点番号だけを積む

書誌の読み取りでは、標準定義 `reference_record` の省略可能な項目が増えるたびに
既存の項目を引き継ぐ。これを含むレコードの推論で、`0b0b022787` では
[形の照合](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/shape.rs)と
[項目の有無の検査](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/width.rs)が
次に調べる頂点ごとに同じ項目名を複製していた。

- 各開始点から伝える名前は一定で、形の照合ではその項目の型を表す頂点も一定である。
  次の開始点に移る前に、直前に追加した頂点から順に調べ切る。項目ごとに必要な
  頂点や、同じ項目の型を合わせる方程式の順序は変わらない。
- 引き継ぎ先の表に項目を追加するときは引き続き名前を複製する。探索用に積むたびの
  複製は不要になり、名前の長さにかかわらず頂点番号一つを積む。
  欠落の訪問済み集合も開始点にある項目名を借用する。組の添字には元々文字列の確保はない。
- 調べる辺の数は同じである。形の照合には伝播先がある場合に番号の作業領域が一つ増える。
  幅の検査はレコードの有無を調べた後の領域を再利用する。欠落の開始点のうち、
  先に処理し終えた項目名もその検査が完了するまで保持する。最大メモリの増減は未確認。
- 核の幅と既定値の規則を変更しない。[FieldStack.equivalent](../../../lean/Yulang/FieldStack.lean)
  では、後続が同じラベルを受け取る任意の訪問関数について、任意の有限ステップまでの
  状態と残りの仕事の列、または失敗が一致する。ラベルは項目名、または項目名と型の
  頂点の組とする。訪問関数の正しさや Rust のメモリ操作、推論全体の健全性はこの補題の範囲外。

```sh
tmp=$(mktemp -d)
printf '%s\n' 'import Yulang.FieldStack' '#print axioms Yulang.FieldStack.equivalent' > "$tmp/StackAudit.lean"
(cd lean && LEAN_NUM_THREADS=2 lake build --wfail Yulang.FieldStack &&
  lake env lean --trust=0 "$tmp/StackAudit.lean")
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  'syntax::script::rows::shape::' 'graph::project::spreads::' 'rows::product::ports::' --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  check_weak_displays_mixed_polarities check_sparse_interface --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf \
  --test script_modules --test script_order --test script_casts --test script_incremental \
  --test script_surface --test script_text --test script_rows --test editor --test yumark_chapters \
  --test script_shape_diagnostics --test script_errors --test script_apply -- --test-threads=2
```

単独の Lean ターゲットをビルドし、`FieldStack.equivalent` が公理に依存しないことを
確認した。Rust では 3 項目を分岐と循環のあるレコード間で伝え、途中で一つだけ上書きする
検査を加えた。上のライブラリ検査は計 12 件、結合テストは 1,051 件が成功し、
計測専用の一件は対象外。計測はこの変更前までで累計 16 起動に達した。
この変更自体の速度は未計測である。

出力比較では、デバッグ版の変更前後とも 100 式の前置部の 579 行目で
`25726..25727: Syntax` になった。デバッグ版 LSP で同じ原稿を開くと、
同じ位置に `nesting too deep` が出た。[構文解析の上限](../../../crates/yu-syntax/src/nesting.rs)
はスタックの使用バイト数を使う。上限と原稿を保って、元の比較手順と同じ release 版で
照合する。以下は出力の比較だけを行う。

```sh
tmp=$(mktemp -d)
git worktree add --detach "$tmp/base" 0b0b022787
for version in base candidate; do
  (if [ "$version" = base ]; then cd "$tmp/base" || exit 1; fi
   CARGO_TARGET_DIR="$tmp/out-$version" cargo build --locked --release \
     -p yu-core --features syntax,pdf --bin yulang --example math_pdf) || exit 1
done
python3 -B tools/census/authoring_outputs.py "$tmp/out-base/release" "$tmp/out-candidate/release"
python3 -B tools/census/yumark_sources.py "$tmp/out-candidate/release/examples/math_pdf"
git worktree remove "$tmp/base"
```

release 版の変更前後で通常例 40 本の型表示、出力、実行後の値と、レコードと組の
四つの診断が一致した。100 式の 51 番目、方眼紙の別章、BibTeX と TOML の誌名の
四つの編集で、初回・編集後・取り消し後の PDF と原稿位置がそれぞれ一致した。
書誌の標準書式、自作の読み手と書式、PDF と HTML の更新とエラー後の復元も成功した。
MuPDF は ICC 非対応の警告を出した。色管理は検査していない。

変更後の `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --locked`、
`cargo check --locked -p yu-core --no-default-features`、
`cargo check --locked -p yu-core --features syntax,pdf --lib --tests` が成功した。
[ブラウザでの操作](README.md#playground-と-pdf)とネイティブ版との出力一致を再確認した。
ワークスペース全体のテストと Lean 全体の公理監査は行っていない。

## 同一プロセスで型注釈と数値演算を比較する

2026-12-19。実装は `4068c221d1`、計測用コードは `f171debadb`。
直前の版は `2364c822f2`。前節のレコード推論の変更は直前の版と候補の両方に入っている。

### 一回の呼び出しで省く処理

- [以前の別行式 100 個の調査](../2026-12-18-repeated-annotations/README.md)では
  10,214 回の注釈検査のうち 10,092 回が単独の型名だった。この回数は今回の割り当て削減数を表さない。
  [注釈の照合](../../../crates/yu-core/src/effect/nominal/syntax/script/product.rs)では
  単純な名前を別名と標準定義に照らして解決した後、その文字列を借用して比較する。
  著者の変換関数を実行するときだけ解決後の型名を複製し、結果の名義型を検査する。
  基底型の検索を一回にまとめ、数値を広い型に変換するときは引数の式を移動する。
  単独の名前に対しても透明なレコード別名を先に調べる。呼び出しごとに引数を検査し、結果を保存しない。
- [VM の演算](../../../crates/yu-core/src/recursive/branch/numbers.rs)では
  二つのレジスターまたはリテラルから直接値を作れる場合に、多倍長整数の加減乗算と
  浮動小数点演算の入力を借用する。演算自体が必要とする桁の複製や結果領域の確保は残る。
  除算と有理数演算は従来の所有権を渡す経路を使う。一般のスタック演算と整数専用 VM は変更しない。
- [核の数値計算](../../../lean/Fresh/Number.lean)と
  [型注釈の変換](../../../lean/Fresh/UnionNumber.lean)の `Cast.run` が扱う値と
  [適用規則](../../../lean/Yulang/PartialEvaluation.lean)の引数を変えない。
  Rust の参照やバッファーの所有はこの核の対象外で、両実装の一致の証明はない。
  [VM の検査](../../../crates/yu-core/src/recursive/branch/vm/tests.rs)では
  正負の 1,200 ビット級の整数、ゼロ、有理数、負のゼロ、無限大、NaN、型違いを含む
  12 値の全順序対で、同じ値を二度渡す場合も含め、12 演算の結果と失敗を従来の経路と比較する。

### 再現

別々のプロセスを行き来した測定で先後の影響が大きかったため、
[プローブ](../../../tools/census/inference_time/authoring.rs)に二つのコンパイラをリンクした。
同じ release ビルドの依存ライブラリ、mimalloc、入力データと書体を共有し、各版の標準環境は別々に用意する。
計時区間は従来と同じ。毎回新しい原稿セッションから始め、51 番目の式または別章の式を変更し、取り消す。
各版の予熱 1 回と 12 組を同じ CPU 4 で実行する。先頭の版は 1, 1, 0, 0 を 3 回繰り返す。
各組で通常例の制御語数、両原稿の VM の返り値と組版命令列を全バイト比較し、初回だけが
新規コンパイルであることも検査する。組版と PDF 出力はこの計測に含まない。

二つの比較で `Cargo.lock` と機能構成を固定し、`crates/yu-core/src` と `lib/std` を入れ替える。
開始時の版は書誌用の依存ライブラリを呼び出さない。再現時も一つの一時作業ツリーで
同じ依存ライブラリを再利用する。別の出力先でビルドした二つの依存ライブラリを混ぜると
Rust のクレート識別子が衝突することがある。

```sh
set -e
tmp=$(mktemp -d)
git worktree add --detach "$tmp/compare" 2364c822f2
compile_core() {
  (cd "$tmp/compare" && CARGO_TARGET_DIR="$tmp/build" cargo rustc --release --locked \
    -p yu-core --features syntax,pdf --lib -- -C metadata=compare_"$1")
}
git diff --binary 2364c822f2 4068c221d1 -- crates/yu-core/src > "$tmp/change.patch"
git diff --binary 2364c822f2 ff0fc73e21 -- crates/yu-core/src lib/std > "$tmp/start.patch"
compile_core old
cp "$tmp/build/release/libyu_core.rlib" "$tmp/libyu_core-old.rlib"
for base in old start; do
  if [ "$base" = start ]; then
    git -C "$tmp/compare" apply "$tmp/start.patch"
    compile_core start
    cp "$tmp/build/release/libyu_core.rlib" "$tmp/libyu_core-start.rlib"
    git -C "$tmp/compare" apply -R "$tmp/start.patch"
  fi
  git -C "$tmp/compare" apply "$tmp/change.patch"
  compile_core new
  timeout 56 taskset -c 4 python3 -B tools/census/inference_time/authoring.py \
    --single-process --balanced --pairs 12 "$tmp/libyu_core-$base.rlib" "$tmp/build" > "$tmp/$base.txt"
  python3 -B tools/census/inference_time/authoring_slots.py "$tmp/$base.txt"
  git -C "$tmp/compare" apply -R "$tmp/change.patch"
done
git worktree remove "$tmp/compare"
```

### 結果

単位は ms。中央値の後に最小–最大を示す。初回は各 12 標本、編集時は変更と取り消しを合わせて
各 24 標本。短縮した回数は上の `authoring_slots.py` で同じ先後と先頭直前の版の関係をそろえて比較した。
同じ実行ファイルでもコードとデータの配置やアロケーターの状態は完全には一致しない。

[直前の版との比較](native-borrow-single-12.txt)は型注釈と VM の入力を借用する変更だけを含む。

| 入力と処理 | 比較元 | 候補 | 中央値の変化 | 短縮した回数 |
|---|---:|---:|---:|---:|
| 通常例 40 本のコンパイルの和 | 15.832 (15.068–18.985) | 16.209 (14.629–21.439) | +2.4% | 5/12 |
| 100 式の初回コンパイル | 113.114 (104.624–128.860) | 108.617 (102.808–126.689) | -4.0% | 10/12 |
| 100 式の編集時コンパイル | 1.384 (1.179–3.054) | 1.373 (1.261–1.702) | -0.8% | 14/24 |
| 100 式の初回 VM | 21.598 (20.231–23.862) | 21.250 (19.706–23.031) | -1.6% | 6/12 |
| 100 式の編集時 VM | 21.321 (19.892–24.053) | 21.363 (19.389–25.062) | +0.2% | 12/24 |
| 方眼紙の初回コンパイル | 130.971 (116.511–147.080) | 126.392 (117.879–133.546) | -3.5% | 6/12 |
| 方眼紙の編集時コンパイル | 0.363 (0.299–0.468) | 0.360 (0.285–0.462) | -0.8% | 14/24 |
| 方眼紙の初回 VM | 4.900 (4.462–5.853) | 4.633 (4.271–5.431) | -5.4% | 7/12 |
| 方眼紙の編集時 VM | 4.613 (3.949–6.136) | 4.286 (3.786–5.254) | -7.1% | 18/24 |

100 式の初回コンパイルと方眼紙の編集時 VM では、先頭・連続、先頭・交替、後半の
三つの位置すべてで時間差の中央値が負になった。通常例は後半で +2.811 ms、先頭は
どちらも短縮した。方眼紙の初回コンパイルは短くなった回と長くなった回が半々である。
入力の複製と不要な検索を減らし、これらの照合で一貫した悪化が見られなかったため、
今回の変更を採用した。通常例や 100 式の VM での改善は確認できていない。

[目標開始時との比較](native-start-single-12.txt)は `ff0fc73e21` からの変更全体を含む。

| 入力と処理 | 比較元 | 候補 | 中央値の変化 | 短縮した回数 |
|---|---:|---:|---:|---:|
| 通常例 40 本のコンパイルの和 | 15.439 (14.145–18.919) | 14.979 (14.305–17.255) | -3.0% | 7/12 |
| 100 式の初回コンパイル | 108.769 (101.804–118.825) | 108.288 (99.131–205.563) | -0.4% | 6/12 |
| 100 式の編集時コンパイル | 1.329 (1.238–2.118) | 1.313 (1.256–3.144) | -1.2% | 14/24 |
| 100 式の初回 VM | 21.474 (20.223–23.799) | 20.785 (19.875–24.721) | -3.2% | 8/12 |
| 100 式の編集時 VM | 21.940 (19.863–24.820) | 20.846 (19.861–24.620) | -5.0% | 17/24 |
| 方眼紙の初回コンパイル | 126.712 (118.945–146.012) | 122.578 (117.182–132.857) | -3.3% | 7/12 |
| 方眼紙の編集時コンパイル | 1.489 (1.312–1.706) | 0.328 (0.287–0.429) | -78.0% | 24/24 |
| 方眼紙の初回 VM | 4.717 (4.436–6.537) | 4.384 (4.052–4.910) | -7.1% | 12/12 |
| 方眼紙の編集時 VM | 4.383 (3.999–5.600) | 4.230 (3.920–4.816) | -3.5% | 18/24 |

方眼紙の編集時コンパイルでは、短縮幅は実行位置をそろえた全 24 回で 0.951–1.357 ms。
初回 VM も全 12 回で 0.229–2.019 ms 短縮した。今回の借用だけでこれらの差が生じたとは言えない。
別プロセスで見られた方眼紙の初回コンパイルの増加は再現しなかった。比較の方法と
候補の実装がともに変わっており、差が出た理由は特定できていない。100 式の初回コンパイルは
ほぼ横ばいで、候補側の最大 205.563 ms も含めて集計した。次の調査では
[本体の特殊化](../2026-12-18-compile-phases/README.md)で繰り返す環境の準備と
式の複製を調べる。初回全体を大きく短縮する課題は残っている。

追加計測はユーザーの承認範囲で各 1 起動、リンクを含めて順に 14.76 秒、14.67 秒。
追加の合計は 29.43 秒、累計 18 起動。二つの比較で使用した候補の `libyu_core.rlib`
は再ビルドの前後で同一だった。全回で出力比較と差分再利用の検査が成功した。
上のコマンドで計測を再実行せず、保存済みの標本だけを検査するには次を使う。

```sh
python3 -B tools/census/inference_time/test_authoring.py
for log in notes/verification/2026-12-19-writing-tools/native-*-single-12.txt; do
  python3 -B tools/census/inference_time/authoring_slots.py "$log"
done
```

### 正しさの検査

```sh
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  'recursive::branch::vm::' 'syntax::script::document::' --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_aliases \
  --test union_numbers --test recursive --test union_program -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf \
  --test script_modules --test script_order --test script_casts --test script_incremental \
  --test script_surface --test script_text --test script_rows --test editor --test yumark_chapters \
  --test script_shape_diagnostics --test script_errors --test script_apply -- --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo check --locked -p yu-core --no-default-features
cargo check --locked -p yu-core --features syntax,pdf --lib --tests
```

順にライブラリ 64 件、結合テスト 41 件と 1,051 件が成功し、計測用の `paired_edits`
は除外した。上の書式、依存グラフ、ビルド検査と計測器の 5 件の検査が成功した。
[前節の release 版の比較](#レコードの同じ項目を伝えるときに頂点番号だけを積む)で
比較元を `2364c822f2`、候補を `4068c221d1` にすると、通常例 40 本の型・出力・実行後の値、
四つの診断、100 式・別章・BibTeX・TOML の初回・編集・取り消し時の PDF と原稿位置が一致した。
書誌の標準書式・自作の読み手と書式、PDF・HTML の編集と復元が成功した。
MuPDF の ICC 非対応の警告は残る。

[ブラウザの操作](README.md#playground-と-pdf)で、縦タブ、遅延読み込み、数式の編集、
誤りからの復元、保存した PDF の全ページ・リンク・文字列とネイティブ版との一致を確認した。
[release 版の LSP](README.md#長い前置部と本文の編集)でも 100 式の編集・取り消し、
Neovim での補完・定義移動・色分けを確認した。Wasm の再計時、ワークスペース全体のテスト、
Lean のビルドと公理監査は今回行っていない。

## 関数本体の特殊化で字句環境の名前表を共有する

2026-12-19。比較元は `40df30b1c5`、核のモデルは `885286d7fe`、試作は `0eca81b13e`。
[比較後に共有を取り下げた](#名前表の比較と採否)。

[以前の内訳](../2026-12-18-compile-phases/README.md)で、100 式の原稿には
`apply::finish` を経た関数本体が 132 個あり、合計 5,759 回処理された。
この区間には本体の式の処理も含まれる。各回の入力、選んだ辞書、効果の宛先、発行する命令は
異なり得る。同一の本体や呼出位置を理由に実行結果を再利用することはできない。

### 共有の範囲と費用

[名前解決](../../../spec/03-expressions.md)と
[適用](../../../lean/Yulang/PartialEvaluation.lean)では、新しい束縛が以前の環境を
書き換えないことが必要になる。
[字句環境](../../../crates/yu-core/src/effect/nominal/syntax/script/flow.rs)を
分岐、ブロック、ラムダ、継続のために複製する時点で、従来は表のキーと各値を複製していた。
新しい版は `Rc<Fields>` を複製する。表の共有だけなら名前数によらず定数時間で済む。
書き換え可能な参照が必要で、ほかに表を持つ環境があるときだけ `Rc::make_mut` が表を複製する。
共有していない表はその場で編集できる。空の環境を新規作成するときも `Rc` の確保が一回増える。
分岐後すぐに束縛を増やす処理や短い関数で、確保と参照カウントの負担が上回る可能性がある。

- 既存の標準プレリュードの宣言表とモジュール単位の公開表を同じ方法で共有する。
  新しい永続キャッシュはない。別のプレリュードは従来どおり独立に構築する。
- 引数の束縛、再帰の引数の変換、ハンドラーの捕捉、辞書の設定、`with` の非公開名の復元も
  書き換え可能な表を通す。値が指す実行時の参照、字句環境のほかの成分、型検査と実行の順序は
  変更していない。失敗した分岐を捨てても、共有元の表には変更が残らない。
- [LexicalFrames.equivalent](../../../lean/Yulang/LexicalFrames.lean) は、各フレームから読める
  表が初めに一致し、更新先のセルをほかのフレームが読まないという条件の下で、
  任意の有限回の複製と更新の後も、即座に複製するモデルと全フレームの表が一致することを示す。
  名前の表を一つの値としたモデルであり、Rust の参照カウントや処理系全体との対応は未証明。
  単独のターゲットをビルドし、この定理が公理に依存しないことを確認した。

### 照合手順

```sh
tmp=$(mktemp -d)
printf '%s\n' 'import Yulang.LexicalFrames' '#print axioms Yulang.LexicalFrames.equivalent' > "$tmp/FrameAudit.lean"
(cd lean && LEAN_NUM_THREADS=2 lake build --wfail Yulang.LexicalFrames &&
  lake env lean --trust=0 "$tmp/FrameAudit.lean")
cargo test --locked -p yu-core --features syntax,pdf --lib -- 'syntax::script::' --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf \
  --test script_handlers --test script_handler_state --test script_resumed_hygiene \
  --test script_escape --test script_choice --test script_lazy --test script_poly --test script_tail \
  --test script_stored_arrows --test script_operation_callbacks --test script_patterns \
  --test script_partial_annotations --test script_imports --test script_reexports -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf \
  --test script_modules --test script_order --test script_casts --test script_incremental \
  --test script_surface --test script_text --test script_rows --test editor --test yumark_chapters \
  --test script_shape_diagnostics --test script_errors --test script_apply -- --test-threads=2
```

単体 122 件、結合 195 件と 1,052 件が成功した。計測専用 12 件は対象外。
分岐のどちらからも書き換えられる場合、別のコンパイルで標準の名前表を空にした場合、
二つの分岐で同じ変数名を別の値に束縛して同じ部分適用を呼ぶ場合を追加した。
`cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --locked`、
`cargo check --locked -p yu-core --no-default-features` と
`cargo check --locked -p yu-core --features syntax,pdf --lib --tests` は成功した。

その後、`cargo test --locked -p yu-core --features syntax,pdf --test script_handlers -- two_resumes_shadow`
で[同じ継続を二度呼び出す検査](../../../crates/yu-core/tests/script_handlers.rs)を一件追加した。
標準出力は順に 30 と 70 で、両方の再開結果をまとめた値、元の変数、元の部分適用を並べた組は
`(33073, 1, 3)` となる。変更前後の release 版 CLI でも同じ結果になった。

[release 版の照合手順](#レコードの同じ項目を伝えるときに頂点番号だけを積む)の
比較元を `40df30b1c5`、候補を `0eca81b13e` とした。
`tools/census/authoring_outputs.py` で通常例 40 本の型・出力・実行後の値、四つの診断、
別行式 100 個・別章・BibTeX・TOML の初回・編集・取り消しの PDF と原稿位置が一致した。
`tools/census/yumark_sources.py` では自作の読み手と書式、HTML と PDF の更新と復元を確認した。
MuPDF は ICC 非対応の警告を出した。

[Playground と PDF](README.md#playground-と-pdf)の手順で、縦タブ、26 例、補完と定義への移動、
オフラインでの差分更新、保存・復元と、ネイティブ版との PDF の一致を検査した。
`cargo test --locked -p yulang-lsp` の 2 件と
[リリース版の LSP](README.md#長い前置部と本文の編集)での数式の変更・取り消し、
Neovim での補完・色分け・章や文献の定義への移動が成功した。
ワークスペース全体のテストと Lean 全体の公理監査は行っていない。

### 名前表の比較と採否

**共有版は採用しなかった。** 通常例では短縮する傾向がある一方、実原稿の初回コンパイルで
短縮を確認できなかった。`8322244604` で名前表を比較元と同じ所有方法に戻した。
分岐の両側からの書き換え、部分適用、継続の再開のテストと Lean の比較モデルは残した。

[同一プロセスでの比較](#同一プロセスで型注釈と数値演算を比較する)と同じ入力と手順で
`40df30b1c5` と `0eca81b13e` を比較した。Core i7-12700、WSL2 Linux x86-64、
Rust 1.100.1、release、mimalloc、論理 CPU 4。ビルドを終えてから計測した。
同じマシンの他の作業は止めていない。各版の予熱 1 回と本測定 12 組をユーザー承認の
追加 1 起動で実行した。プローブのリンク込みで 16.579 秒、累計 19 起動。
予熱を含む全回で制御語数、返り値、組版命令列、差分再利用の照合に成功した。
組版と PDF 出力の時間は含まない。

[保存した標本](native-frames-single-12.txt)を再集計した。単位は ms。
各欄は中央値（最小–最大）。初回は各 12 回、編集時は変更と取り消しの計 24 回。
短縮回数は直前の版との関係と組内の位置をそろえて比較した。

| 入力と処理 | 比較元 | 候補 | 中央値の変化 | 短縮した回数 |
|---|---:|---:|---:|---:|
| 通常例 40 本のコンパイルの和 | 17.941 (15.399–44.789) | 16.408 (15.058–21.339) | -8.5% | 8/12 |
| 100 式の初回コンパイル | 120.659 (111.910–136.429) | 121.352 (109.282–138.729) | +0.6% | 5/12 |
| 100 式の編集時コンパイル | 1.523 (1.416–2.473) | 1.578 (1.415–4.077) | +3.7% | 9/24 |
| 100 式の初回 VM | 22.571 (21.025–28.381) | 24.167 (20.499–35.385) | +7.1% | 4/12 |
| 100 式の編集時 VM | 23.893 (21.294–52.824) | 23.539 (20.613–36.315) | -1.5% | 11/24 |
| 方眼紙の初回コンパイル | 135.199 (125.729–164.090) | 147.934 (125.633–207.655) | +9.4% | 4/12 |
| 方眼紙の編集時コンパイル | 0.397 (0.352–1.135) | 0.392 (0.355–0.513) | -1.2% | 13/24 |
| 方眼紙の初回 VM | 5.309 (4.585–7.756) | 5.516 (4.897–6.778) | +3.9% | 4/12 |
| 方眼紙の編集時 VM | 4.995 (4.632–6.720) | 5.367 (4.596–8.155) | +7.5% | 12/24 |

方眼紙の初回コンパイルでは、位置をそろえた時間差の中央値は同じ版に続く先頭で
+12.200 ms、ほかの版に続く先頭で −5.188 ms、後半で +6.601 ms。合計 12 回中
8 回は共有版が遅かった。100 式でも初回コンパイルは横ばいで、編集時の改善も見えない。
VM の命令処理を変えていないのに、実行時間も測定位置で増減した。差のすべてを
名前表に帰属させることはできない。複製を省ける場面があっても、空の表の確保と
書き込みごとの共有判定をすべての環境に加える根拠は得られなかった。

保存した記録のみを調べるには次を実行する。

```sh
python3 -B tools/census/inference_time/authoring_slots.py \
  notes/verification/2026-12-19-writing-tools/native-frames-single-12.txt
```

比較の再現には別の作業ツリーで同じ依存ライブラリを使う。

```sh
set -e
tmp=$(mktemp -d)
git worktree add --detach "$tmp/compare" 40df30b1c5
compile_core() {
  (cd "$tmp/compare" && CARGO_TARGET_DIR="$tmp/build" cargo rustc --release --locked \
    -p yu-core --features syntax,pdf --lib -- -C metadata=compare_"$1")
}
compile_core new
cp "$tmp/build/release/libyu_core.rlib" "$tmp/libyu_core-frames-old.rlib"
git diff --binary 40df30b1c5 0eca81b13e -- crates/yu-core/src > "$tmp/change.patch"
git -C "$tmp/compare" apply "$tmp/change.patch"
compile_core frames
timeout 56 taskset -c 4 python3 -B tools/census/inference_time/authoring.py \
  --single-process --balanced --pairs 12 "$tmp/libyu_core-frames-old.rlib" "$tmp/build" > "$tmp/frames.txt"
python3 -B tools/census/inference_time/authoring_slots.py "$tmp/frames.txt"
git -C "$tmp/compare" apply -R "$tmp/change.patch"
git worktree remove "$tmp/compare"
```

### 初回と編集時に時間がかかる処理

[目標開始時からの記録](native-start-single-12.txt)で、各回のコンパイルと VM の時間を足してから
中央値を求めた。比較は `ff0fc73e21` と `4068c221d1` で、上の共有版を含まない。
追加の起動はない。単位は ms。各欄は中央値（最小–最大）。
VM の割合は候補側の各回について VM 時間をその回の合計で割った値の中央値。
標準環境と文字の準備、組版、PDF 出力、ブラウザの表示は含まない。

| 入力 | 目標開始時 | 候補 | 変化 | 短縮回数 | VM の割合 |
|---|---:|---:|---:|---:|---:|
| 100 式の初回 | 131.711 (122.734–142.373) | 129.099 (119.151–226.471) | −2.0% | 7/12 | 16.1% |
| 100 式の編集時 | 23.273 (21.134–26.194) | 22.149 (21.131–27.755) | −4.8% | 17/24 | 94.0% |
| 方眼紙の初回 | 131.720 (123.711–151.128) | 126.774 (121.763–137.376) | −3.8% | 9/12 | 3.4% |
| 方眼紙の編集時 | 5.869 (5.326–7.307) | 4.564 (4.212–5.219) | −22.2% | 24/24 | 92.7% |

両原稿の初回にはコンパイルの影響が大きい。編集時は同じ二つの区間のうち VM が九割を超える。
方眼紙で見られた差分コンパイルの短縮が、そのままプレビューの短縮率になるとは言えない。
編集時の次の調査対象は、毎回実行している文書の描画から組版命令列の出力までとする。

```sh
PYTHONPATH=tools/census/inference_time python3 -B - <<'PY'
from pathlib import Path
from statistics import median
from authoring_slots import matches
from authoring import stages

path = Path("notes/verification/2026-12-19-writing-tools/native-start-single-12.txt")
groups = matches(path.read_text().splitlines())
indices = dict(stages())
for name in ["100-formulas", "100-formulas-edit", "packages", "packages-edit"]:
    samples = [(a[i]+a[i+1], b[i]+b[i+1], b[i+1]/(b[i]+b[i+1]))
               for g in groups.values() for a, b in g for i in indices[name+"-compile"]]
    old, new, vm = zip(*samples)
    print(name, len(new), sum(b<a for a, b, _ in samples),
          f"{median(new)/median(old)-1:+.1%}", f"{median(vm):.1%}")
    for series in [old, new]:
        print(*(f"{f(series)/1e6:.3f}" for f in [median, min, max]))
PY
```

### 共有を取り下げた版の検査

`8322244604` で [照合手順](#照合手順)の Rust の単体テストを次に広げた。

```sh
cargo test --locked -p yu-core --features syntax,pdf --lib -- --test-threads=2
```

単体 273 件と、同じ手順の二つの結合テスト群で 196 件と 1,053 件が成功した。
計測用 12 件を除外した。書式、依存グラフ、ワークスペース、既定機能なし、テストの
ビルド検査と `python3 -B tools/census/inference_time/test_authoring.py` の 5 件も成功した。
[release 版の照合](#レコードの同じ項目を伝えるときに頂点番号だけを積む)では比較元の
`4068c221d1` と通常例 40 本の型・出力・実行結果、診断、100 式と別章、BibTeX と TOML の
変更・取り消しを含む PDF と原稿位置が一致した。独自形式と表示、HTML と PDF の更新と
復元を検査した。MuPDF は ICC 非対応の警告を出した。

[LSP](README.md#章を新しく保存したときの診断と定義) の単体 2 件と stdio・Neovim の両方での
操作が成功した。[Playground と PDF](README.md#playground-と-pdf) の本番ビルド、通常の 26 例、
セマンティックトークン、縦タブ、PDF 保存、オフラインでの差分更新、下書きの復元、
章への移動が成功し、保存した PDF がネイティブ出力とバイト単位で一致した。
ワークスペース全体のテスト、Lean 全体の公理監査、取り下げ後の新たな計時は行っていない。

## VM で代入に必要な複製だけを行う

2026-12-19。比較元は `6cad4ff46e`、核は `0d9a30f652`、実装は `da4a5a8bc1`。
[直前の集計](#初回と編集時に時間がかかる処理)で、編集後にはコンパイルと VM の合計の
九割以上が VM にある。代入の時間比率はその集計からは分からない。

[スクリプト VM](../../../crates/yu-core/src/recursive/branch/vm.rs) の `Step::Set` は
コピー先の型検査の前に値を複製していた。今は元の値を借りて検査する。
[書き込み前の記録](../../../crates/yu-core/src/recursive/branch/vm/choices.rs) を終えてから、
異なるレジスタ間なら従来どおり値を複製する。自己代入でも退避の記録は行い、値の複製だけを省く。
この判定は位置の比較一回で、値の等値判定は行わない。観測、ホストへの要求や出力の順序は変えない。
`&x = $x` のようなソースでも、読み出しが独立した一時領域を使う場合は自己代入に該当しない。
この変更で異なる位置の間の代入回数は減らない。

`4ceb58f509` では、無印の整数同士なら代入と継続の復元でも `BigInt::clone_from` を使うようにした。
[固定した依存関係](../../../Cargo.lock) の `num-bigint 0.4.8` で `src/big_digit.rs` の
`BigDigits::clone` と `clone_from` を調べた。通常の複製でも絶対値が一桁で収まる数は
値の内部に入る。一桁はこの環境のネイティブで 64 ビット、Wasm32 で 32 ビットである。
一方、以前に大きな整数を持っていたコピー先の配列は、`clone_from` で小さい整数を
代入しても確保したままになり得る。共通の代入と復元への拡張は取り下げた。
既存のリスト読み出しと分岐選択の扱いは変えていない。

### 代入を含む継続の検査

[DeferredRegisters.transfer_exact](../../../lean/Yulang/DeferredRegisters.lean) は保存状態が
`Valid` を満たすとき、一回の代入に続く任意の有限イベント列で、書き込み前に記録する版と
代入元を先に読み出す即時退避版の最終レジスタとログの一致を示す。記録操作が
生きている値を変えないことを使う。Rust の割り当てや所有権、処理系全体との対応は対象外。

```sh
(
  cd lean
  LEAN_NUM_THREADS=4 lake build --wfail Yulang.DeferredRegisters
  printf '%s\n' 'import Yulang.DeferredRegisters' '#print axioms Yulang.DeferredRegisters.transfer_exact' |
    lake env lean --trust=0 --stdin
)
cargo test --locked -p yu-core --features syntax,pdf --lib \
  --test script_choice --test script_handler_state --test script_handlers --test script_resumed_hygiene \
  --test script_operation_callbacks --test script_tail --test script_escape --test script_poly --test script_incremental \
  --test script_apply --test script_modules --test script_text --test yumark_chapters --test script_patterns \
  --test recursive --test union_program --test union_numbers --test script_surface -- --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo check --locked -p yu-core --no-default-features
cargo check --locked -p yu-core --features syntax,pdf --lib --tests
```

Rust の単体 276 件と結合 371 件が成功した。計測用 12 件を除外した。続く五つの検査も成功した。
[四つのスロットのテスト](../../../crates/yu-core/src/recursive/branch/vm/handlers/locals/tests.rs)
では三回の代入全 4,096 通りで、各回の値と退避数、二度の再開時の値を比較した。
選択肢を巻き戻してからの復元も検査した。
[値のテスト](../../../crates/yu-core/src/recursive/branch/vm/tests.rs) では正負の
`2^513`、ゼロ、小さい整数、タグ付きの整数、和文、リストの全 49 通りで両側の値を検査した。

対象の Lean ビルドは成功し、上の補題は `propext` と `Quot.sound` に依存した。

[リリース版の出力照合](#レコードの同じ項目を伝えるときに頂点番号だけを積む)で比較元を
`6cad4ff46e`、候補を `da4a5a8bc1` とした。通常例 40 本の型・出力・実行後の値、
レコードと組の診断、100 式・別章・BibTeX・TOML の変更と取り消しを含む PDF と原稿位置が
一致した。独自の読み手と書式、リンクを含む PDF と HTML の更新と復元も成功した。
MuPDF は ICC 非対応の警告を出した。

[リリース版 LSP](README.md#章を新しく保存したときの診断と定義) を stdio と Neovim で操作し、
章と文献への移動、100 式の原稿の編集と取り消しを確認した。
[Playground と PDF](README.md#playground-と-pdf) の本番ビルド、通常の 26 例、
オフラインでの編集・復元、古い版の保存の抑止、章への移動が成功し、ブラウザで
保存した PDF はネイティブ出力とバイト単位で一致した。

ワークスペース全体のテストと Lean 全体の公理監査は行っていない。

### 自己代入の実測と区切り

**この二つの原稿では自己代入を省く機会はなかった。** 初回、数式を一つ変更した後、
取り消した後の合計で `Step::Set` は 149,256 回。その全てでコピー元と先の位置が異なった。
値が同じでも異なるレジスタへの書き込みは必要である。現行の分岐は残すが、
この変更を執筆時の高速化実績には数えない。

[診断用の差分](vm-transfers.patch)を比較元 `6cad4ff46e` にだけ適用し、
[実行回数](vm-transfers.txt)を 1 起動で集計した。各原稿について初回、変更、取り消しの順に
`cells` と `copies` の 2 行が並ぶ。`copies` の先頭の項目が `self` なら同一位置、
`set` なら異なる位置への代入を示す。末尾の真偽値はタグを含む原子値の一致である。
`choice` は条件分岐を含む 6 命令の形に当たるスカラー評価を、リストの読み出しは
`Read` の実行を数えた。回数から時間の割合は求められない。

| 原稿 | 代入 | うち自己代入 | うちリストの代入 | 条件分岐を含む評価 | リストの読み出し |
|---|---:|---:|---:|---:|---:|
| 100 式の初回と取り消しの各回 | 43,219 | 0 | 29,727 | 104,212 | 89,712 |
| 100 式を変更した回 | 43,219 | 0 | 29,727 | 104,214 | 89,716 |
| 方眼紙の 3 回の各回 | 6,533 | 0 | 3,504 | 13,571 | 11,464 |

時間の比較には集計処理を含まない `6cad4ff46e` と `da4a5a8bc1` を用いた。
Core i7-12700、WSL2 Linux x86-64、Rust 1.100.1、release、mimalloc、論理 CPU 4。
[同一プロセスでの手順](#同一プロセスで型注釈と数値演算を比較する)で各版を 1 回予熱し、
先後をそろえて 12 組を測った。予熱を含め全回で制御語数、返り値、組版命令列と差分再利用の
検査に成功した。組版と PDF 出力は含まない。ユーザーが承認した追加 2 起動の所要時間は
集計が 1.000 秒、比較がリンク込みで 18.907 秒。合計 19.907 秒、累計 21 起動。

[全標本](native-transfer-single-12.txt)から求めた中央値（最小–最大）。単位は ms。
初回は各 12 回、編集時は変更と取り消しを合わせて各 24 回。短縮した回数は、
組の中の位置と先頭直前の版との関係をそろえた比較による。

| 入力と処理 | 比較元 | 候補 | 中央値の変化 | 短縮した回数 |
|---|---:|---:|---:|---:|
| 通常例 40 本のコンパイルの和 | 19.059 (15.637–29.396) | 19.216 (15.700–34.698) | +0.8% | 6/12 |
| 100 式の初回コンパイル | 154.493 (127.284–200.926) | 151.397 (113.284–414.634) | -2.0% | 7/12 |
| 100 式の編集時コンパイル | 1.855 (1.458–5.498) | 1.720 (1.448–5.532) | -7.3% | 15/24 |
| 100 式の初回 VM | 25.850 (22.835–37.377) | 28.773 (21.967–34.436) | +11.3% | 6/12 |
| 100 式の編集時 VM | 26.994 (22.513–49.759) | 26.417 (22.303–44.541) | -2.1% | 13/24 |
| 方眼紙の初回コンパイル | 187.758 (140.248–284.130) | 180.398 (143.885–280.393) | -3.9% | 7/12 |
| 方眼紙の編集時コンパイル | 0.396 (0.349–0.678) | 0.416 (0.364–1.428) | +5.0% | 6/24 |
| 方眼紙の初回 VM | 6.211 (5.164–10.111) | 7.011 (5.042–8.722) | +12.9% | 4/12 |
| 方眼紙の編集時 VM | 6.037 (4.755–10.404) | 5.962 (4.703–10.265) | -1.2% | 8/24 |

100 式の初回 VM では候補が先頭の 6 回全てで短縮し、後半の 6 回全てで延びた。
方眼紙の初回 VM も中央値が上がり、編集時には両原稿でわずかに下がった。
この結果から一貫した改善は確認できず、初回の悪化も否定できない。再開するなら、自己代入の
比較を繰り返すより、条件分岐の評価とリスト読み出しに要する時間の切り分けを優先する。

集計を再現する場合は、上記の再現手順で一時作業ツリーの開始点を `6cad4ff46e` にする。
比較とは別の空のビルド先を使う。以下はリポジトリのルートで実行する。

```sh
v=notes/verification/2026-12-19-writing-tools
git -C "$tmp/compare" apply "$PWD/$v/vm-transfers.patch"
compile_core cellscount
PYTHONPATH=tools/census/inference_time:tools/census python3 -B - "$tmp" <<'PY'
from pathlib import Path
import subprocess, sys
from compile_scripts import compile_probe, inputs
from yumark_article_chapters import fonts

work = Path(sys.argv[1])
probe = work / "census"
compile_probe(work / "build", "authoring.rs", probe, ["yu_core", "mimalloc", "rustybuzz"])
symbols, math, regular, _, bold = fonts()
with (work / "counts.txt").open("w") as counts:
    subprocess.run([probe, work / "out", symbols, math, regular, bold, *inputs()],
                   input="round\n", text=True, stderr=counts, timeout=45, check=True)
PY
git -C "$tmp/compare" apply -R "$PWD/$v/vm-transfers.patch"
```

時間比較は同じ `compile_core` を使い、集計を外した状態で次の 2 版をリンクする。
最後の再集計だけなら保存した標本を引数にして実行できる。

```sh
compile_core cellsbase
cp "$tmp/build/release/libyu_core.rlib" "$tmp/libyu_core-cellsbase.rlib"
git diff 6cad4ff46e da4a5a8bc1 -- crates/yu-core/src > "$tmp/transfer.patch"
git -C "$tmp/compare" apply "$tmp/transfer.patch"
compile_core cellsfinal
timeout 56 taskset -c 4 python3 -B tools/census/inference_time/authoring.py \
  --single-process --balanced --pairs 12 "$tmp/libyu_core-cellsbase.rlib" "$tmp/build" > "$tmp/time.txt"
python3 -B tools/census/inference_time/authoring_slots.py "$tmp/time.txt"
git -C "$tmp/compare" apply -R "$tmp/transfer.patch"
git worktree remove "$tmp/compare"
```
