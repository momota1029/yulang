# 実行開始までの時間と生成した制御ステップ

2026-12-21 に `38344aea81` と `8321fe5e8f` を比較した。例22の実行開始までの時間は
中央値で 70.5% 短くなった。主な差は統計プログラムの書き方にある。
同じ旧ソースを両処理系で再コンパイルしたときの差は小さく、観測範囲が重なる。
組版の生成量は 9.2% 減った。記事単独の所要時間は中央値で 3.1% 短くなったが、
3組のうち1組で逆転し、安定した速度差は確認できなかった。

## 測定範囲と結果

同じプロセスで `Prelude::standard()` を一度作り、順に `Prelude::run_entry` を呼んだ。
各ファイルの読み込み後から実行コールバックに入るまでを「開始まで」とした。
構文解析、依存ファイルの読み込み、型と効果の推論、式の展開、コード生成を含む。
「実行」は VM とファイル入出力で、記事ではフォントのロードと PDF の書き出しも含む。
「全体」は `run_entry` が戻るまでで、コンパイル済みコードの解放や実行後に回した検査も含む。
プロセス起動と標準環境の初期化は各行の計時外。数値は ms の中央値（最小〜最大）。
通常コードは各回で14本の時間を合計してから集計した。

| 対象 | 開始まで・旧 | 開始まで・新 | 実行・旧 | 実行・新 | 制御ステップ数 旧 → 新 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 通常コード | 10.03（8.55〜10.74） | 7.75（7.50〜11.63） | 2.54（2.51〜2.57） | 2.53（2.48〜2.66） | 480 → 480 |
| 例21 | 27.62（19.57〜45.58） | 26.83（15.82〜61.24） | 2.23（2.23〜5.34） | 1.31（1.12〜2.03） | 4,736 → 4,736 |
| 例22 | 515.82（464.14〜605.90） | 152.30（133.60〜155.61） | 2.26（2.16〜2.52） | 1.37（1.30〜1.37） | 221,658 → 71,059 |
| 記事 | 145.54（133.57〜185.56） | 156.52（130.93〜192.47） | 21.15（19.93〜23.24） | 27.43（21.83〜31.65） | 47,666 → 43,302 |
| 例22の旧ソースを再コンパイル | 386.83（380.49〜455.84） | 356.11（317.00〜471.08） | 2.34（2.28〜2.48） | 2.18（2.14〜2.20） | 221,658 → 221,658 |

- 標準環境の初期化は 1.133（1.122〜5.562）→ 0.650（0.617〜0.689）。
  通常コードの先頭で `showcase` が初回のライブラリ読み込みを負担する。
  残る13本の開始までの合計は 3.242（3.196〜4.803）→ 3.197（2.976〜3.382）。
  通常コードを繰り返し処理する場合の改善は断定できない。
- 例22の全体は 526.33（472.07〜613.91）→ 155.67（137.04〜159.07）。
  例21と22は既定の学習16行、評価8行。大規模データの処理速度は測っていない。
- 記事の全体は 171.15（156.10〜208.71）→ 186.01（155.51〜225.95）。
  各版の直前に実行した例22の生成量が異なる。順序やメモリ使用量の影響は分離できない。
  記事の制御ステップ数は 9.2% 減った。これは `Script::control_words()` の値で、
  実際に通った命令数やバイト数とは区別する。

## 記事単独の追加比較

例22の直後に測った記事の所要時間が伸びたため、利用者の承認を得て記事だけを
新しいプロセスで測定した。比較したのは `38344aea81` と `b0faa866aa`
（`8321fe5e8f` に計測資料を追加）。両版とも同じ原稿とフォントを使った。
下の再現手順と同じ環境で各版1回予熱し、旧新、新旧、旧新の順に測定した。
追加8プロセスで照合を含めて1.303秒、先の比較と合わせて16プロセス。
表は ms の中央値（最小〜最大）。全体の範囲は先の比較と同じ。

| 区間 | 旧 | 新 | 中央値の変化 |
| --- | ---: | ---: | ---: |
| 標準環境の初期化 | 1.095（1.040〜1.113） | 0.621（0.583〜0.651） | −43.3% |
| 開始まで | 132.369（126.780〜139.005） | 127.721（119.966〜129.833） | −3.5% |
| 実行と PDF 出力 | 18.639（18.565〜21.526） | 19.121（18.578〜21.036） | +2.6% |
| 全体 | 152.722（147.036〜162.341） | 147.975（140.675〜154.006） | −3.1% |

全体の各組の変化は −8.8%、−7.9%、+4.7%。先の測定と増減の向きが変わり、
今回も範囲が重なる。前後のプログラムが差の原因だったかは判断できない。
全8回の返り値、標準出力、PDF は一致し、制御ステップ数は毎回 47,666 → 43,302。
この生成量の削減を理由に組版の変更を維持した。両版の差にはコンパイラ本体と
標準ライブラリの変更も含まれるため、所要時間の変化を組版の変更だけには帰せない。

再現時は下の手順で新しい版に `b0faa866aa` を指定し、フォントを準備した後に
一括測定の代わりに次を実行する。

```bash
(
    cd "$OUT/tree"
    for label in b0 c0 b1 c1 c2 b2 b3 c3; do
        case $label in
            b*) binary=base ;;
            c*) binary=candidate ;;
        esac
        taskset -c 8 timeout 12 "$OUT/$binary" examples/yumark_article/main.yu \
            > "$OUT/$label.txt" 2> "$OUT/$label.log"
        mv "$OUT/article.pdf" "$OUT/$label.pdf"
    done
    for label in c0 b1 c1 c2 b2 b3 c3; do
        cmp "$OUT/b0.pdf" "$OUT/$label.pdf"
        cmp "$OUT/b0.log" "$OUT/$label.log"
    done
)
```

## 何が重かったか

旧版の予熱で、実行開始前だけ約 162 µs 間隔でスタックを採取した。
例22の 10,663 標本中、`Driver::emit_expression` を含むものが約 89%、
`branch::compile` が約 8%。記事の 2,266 標本ではそれぞれ約 48%、12%、
`infer_rows` が約 27%。深さ上限 255、インライン化、採取負荷、呼び出しの入れ子が
あるため、各段階の排他的な時間割合には換算しない。参考にした
[以前の調査](../2026-12-18-compile-phases/README.md)は別の入力と入口を使っている。

- ネイティブ版では標準プレリュードと testing、通常の同梱モジュール33本の
  構文木をビルド時に符号化する。追加の木は計 60,756 バイト。
  CLI は 22,767,224 → 22,832,920 バイト。独自プレリュードと Wasm はソースから解析する。
  復元と表層構文への変換は木の大きさに比例する。利用者の値や推論結果の共有範囲は広げない。
- 関数と分岐の専用環境を最外ブロックに渡し、束縛数に比例する二度目の複製を省いた。
  呼び出し元の環境とブロック結果の表現選択を維持する。解決済みの核、型付け規則、
  VM 命令の意味には変更がない。Rust と核の対応について新たな証明は行っていない。
- 例22では欠損判定の後で数値変換と行処理を共用し、指数部の有無を判定してから
  仮数を一度だけ読む。プロファイル区間の上下限は負、正の順に同一のループで求める。
  `Driver::finish` の前後でステップ数を調べると、30ステップ以上を生成した
  `mantissa` の展開は 1,000 回から 150 回に減った。実行時に各行の検査を省く変更はない。
- Yumark の `map` は先頭と残りにコールバックを展開する。数式行とセルの型が既知の箇所では、
  空の型付きリストから順に構築する。段落の先頭を残すか決めてから位置情報を一度付ける。
  数式行の検証順と描画順を維持した。

## 再現手順

Linux x86_64、WSL2 6.18.58.1、Core i7-12700 の論理 CPU 8、rustc 1.100.1、
release、`syntax,pdf`、CLI と同じアロケータ。各版を1回予熱し、旧新、新旧、旧新の3組を測った。
合計8プロセス。旧版予熱の `run_entry` 合計は約3.51秒、残る7プロセスはまとめて約7秒。
起動を含む旧版予熱は45秒の制限内に終了し、計測の合計は1分未満。
調査時の旧版予熱だけは末尾の再コンパイルを含まず、前述の標本採取を行った。
以下は採取用コードを外した時間比較の手順。ビルドは計時外。

[probe.rs](probe.rs) はファイル名、入口のバイト数、開始までの ns、実行の ns、
制御ステップ数、全体の ns を順に出力する。通常コードは計 3,869 バイト、
例21は 7,440、例22は 30,690 → 30,709、記事の入口は 804。
[link.sh](link.sh) はリリースビルドにこの計測用の入口をリンクする。

```bash
set -euo pipefail
export OUT="$(mktemp -d)"
cp notes/verification/2026-12-21-compile-time/{probe.rs,link.sh} "$OUT/"
git worktree add --detach "$OUT/tree" 38344aea81
export CARGO_TARGET_DIR="$OUT/target"
bash "$OUT/link.sh" base
git -C "$OUT/tree" switch --detach 8321fe5e8f
bash "$OUT/link.sh" candidate
export YUMARK_FONTS="$OUT/fonts"
mkdir "$YUMARK_FONTS"
for font in HaranoAjiGothic-Medium HaranoAjiMincho-Regular latinmodern-math \
  lmmono10-regular lmroman10-{bold,bolditalic,italic,regular} \
  lmroman{7,8}-regular lmromancaps10-regular; do
    ln -s "$(kpsewhich "$font.otf")" "$YUMARK_FONTS/$font.otf"
done
(
    cd "$OUT/tree"
    git show 38344aea81:examples/22_variable_fit.yu > examples/22_before.yu
    run_batch() {
        local fit=examples/22_variable_fit.yu
        if [[ $1 == base ]]; then fit=examples/22_before.yu; fi
        taskset -c 8 timeout 45 "$OUT/$1" examples/showcase.yu examples/0*.yu \
            examples/1[0-3]*.yu examples/21_streaming_fit.yu "$fit" \
            examples/yumark_article/main.yu examples/22_before.yu \
            > "$OUT/$2.txt" 2> "$OUT/$2.log"
        mv "$OUT/article.pdf" "$OUT/$2.pdf"
    }
    run_batch base warmbase
    run_batch candidate warmnew
    run_batch base b1
    run_batch candidate c1
    run_batch candidate c2
    run_batch base b2
    run_batch base b3
    run_batch candidate c3
    rm examples/22_before.yu
)
for label in b1 c1 c2 b2 b3 c3; do
    cmp "$OUT/b1.pdf" "$OUT/$label.pdf"
    cmp "$OUT/b1.log" <(sed 's|examples/22_variable_fit.yu |examples/22_before.yu |' "$OUT/$label.log")
done
git worktree remove "$OUT/tree"
```

## 動作の照合

- 17本で `yulang check --types-full`、実行結果と標準出力が一致した。
  記事 PDF の SHA-256 は両版とも `438dc9b3a229024f78a6fdffcb22262fda1cd296a6875263e77705271f2f381d`。
  [複数行の数式](equations.yu) も `yulang run -o` の PDF をバイト単位で照合した。
- 例22の `--reread`、`--report`、`--firth`、`--profile`、`--profile --reread`、
  `--drop-missing --report` も旧版と同じ出力になった。`tools/script-time/fields.py`
  の整数・小数各 8,192 行は新旧の読み取り関数で期待値に一致し、`phases.py` の
  計測区間を挿入したソースもコンパイルできた。
- デバッグ版の CLI では従来の例22が `bounds[j]` で構文診断になった。
  深い式を局所関数や中間変数に分け、変更後の例22と記事はデバッグ版でも通った。
- 下記で重複を除いて223件成功。失敗1件は
  `yumark_chapters::mark::packages::table_columns_report_shape_errors_before_indexing_cells`。
  `my data = [[]]` で実行前に `128..148: Branch(Inconsistent)` となる。
  同じソースで旧版 CLI でも再現した。期待値は変更していない。
  増分計測の ignored テスト、Lean、全ワークスペースのテスト、ブラウザ比較は未実施。

```bash
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace -j 4
cargo check --locked -p yu-playground --target wasm32-unknown-unknown -j 4
cargo test --locked -j 4 -p yu-core --features syntax,pdf --lib syntax::prelude::packed
cargo test --locked -j 4 --release -p yu-core --features syntax,pdf \
  --test script_blocks --test script_apply --test script_poly --test script_tail \
  --test script_operation_callbacks --test script_text --test script_file_chunks \
  --test script_float_rows --test script_incremental --test yumark_chapters \
  --test yumark_session --no-fail-fast -- --test-threads=2
cargo test --locked -j 4 --release -p yu-core --features syntax,pdf \
  --test yumark_session -- --ignored --test-threads=1
```
