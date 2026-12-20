# 数式が多い原稿を一文字直したときの再組版

[検査用の和文原稿](../../tools/census/yumark_math_edit.py)は2ページ、24段落、行内式120個、別行式24個。
初回に続けて第13段落に一文字挿入し、同じ段落の次の式で数字を一つ替えた。
原稿の送信から両ページの描画差分を受け取るまでの中央値は、どちらの編集でも約10 ms短くなった。
いずれも変更前後の範囲は一部重なる。

| 区間 | 変更前の中央値（範囲）ms | 変更後の中央値（範囲）ms |
|---|---:|---:|
| 本文編集、引数準備と VM 実行 | 77.44（72.94–78.11） | 58.25（52.19–74.15） |
| 本文編集、差分の受信まで | 83.50（80.25–84.31） | 73.62（58.23–84.59） |
| 数式編集、引数準備と VM 実行 | 76.19（72.06–100.04） | 66.88（51.43–72.22） |
| 数式編集、差分の受信まで | 80.45（75.23–103.44） | 70.10（54.61–75.71） |
| 初回、描画命令の受信まで | 1146.54（531.05–1440.54） | 822.45（561.36–1006.04） |

編集時はコンパイルと改行・改ページがそれぞれ約1 msで、実行が大半を占めた。
初回はコンパイル時間のばらつきが大きく、速度差を判断できない。
受信時間はローカルの JSON の符号化と復号を含む。GUI の描画、ネットワーク、Wasm は測っていない。

## 変更点と検査

[標準ライブラリ](../../lib/std/yumark/typeset.yu)の `math_parts` は、組み立て中の要素を
変数に保ち、その親だけをリストに積む。直後に対応する閉じタグがあれば、その場で子を親に組み込む。
これまで一要素の出入りごとに行っていた22列のリストの生成と分解を、子を持つ要素に絞った。
記号一文字のイタリック体と字形の検索も一度にした。タグ数に比例する走査と、
入れ子の深さに応じて祖先を保持する点は変わらない。

既存の反復と状態更新で表現でき、計算体系や `drawing::store` の要求順序は変えていない。
初回と両編集の描画命令・原稿位置・ページ情報、最終 PDF のバイト列を照合した。
別に行列、注記、可変の括弧、分数、自動折り返しを含む作例も照合し、
[閉じタグの過不足など5件の診断と復帰](../../tools/census/yumark_editor.py)も変更前後で一致した。
一般の原稿に対する等価性は証明していない。

表の測定後、debug ビルドで構文解析のスタック上限に達する箇所が見つかった。
閉じタグの先読み、親の取り出し、分割条件、行列の空欄判定を内部関数に分けた。
分割後は正しさを検査し、速度の再計測は行っていない。
`yumark_session` は書体を使う検査を含めて2件成功。`yumark_chapters` は53件中52件成功。
空列 `[[]]` を渡す `table_columns_report_shape_errors_before_indexing_cells` は、
比較元でも変更後でも実行前に `Branch(Inconsistent)` となった。表の型検査には手を加えていない。

## 再現手順

WSL2、Core i7-12700、rustc 1.100.1。比較元は `5835896ac0`。
両版で次を実行し、`yumark_canvas` をそれぞれ別名で保存する。

```sh
CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=7 cargo build --locked --release \
  -p yu-core --features pdf,syntax --example yumark_canvas --example math_pdf
```

`YUMARK_FONTS` に Latin Modern Math、原ノ味明朝とゴシックを置いたフォルダを指定する。
Python に pypdf を入れ、正しさの検査では TeX Live の `kpsewhich` も使う。

```sh
python3 -B tools/census/yumark_math_edit.py "$before" "$after"
python3 -B tools/census/yumark_editor.py "$after"
python3 -B tools/census/yumark_packages.py target/release/examples/math_pdf
cargo test --locked -p yu-core --features pdf,syntax --test yumark_session -- --include-ignored
cargo test --locked -p yu-core --features pdf,syntax --test yumark_chapters -- --test-threads=3
```

予熱を各版1回、先後を交替して3組。実測では予熱だけ同じ原稿で1ページ目を要求し、
変更前の予熱に `perf record -e task-clock:u -F 4999` を併用した。
予熱を別途済ませたため、計測スクリプトには `--warmed` を付けた。
計8プロセスで約9.4秒。ビルドと正しさの検査は除いた。
