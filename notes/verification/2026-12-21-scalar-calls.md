# 単引数関数の特殊化と初期化コードの共有

2026-12-21 に `af2bab967b` と `9ada17f49d` を比較した。
前者は `2a353783fe` に[前回の高速化](2026-12-21-compile-time/README.md)を載せた版。
今回は処理系だけを変更し、入力と標準ライブラリを両版でそろえた。
例22の実行開始までの時間は中央値で 18.9% 短くなった。VM 実行時間の差は小さい。
同じ関数を多数の場所で呼ぶときの再展開と初期化コードの生成が、開始までの時間に影響する。
この比較から型推論単独のコストは分からない。

## 共有できる条件と費用

[呼び出しの処理](../../crates/yu-core/src/effect/nominal/syntax/script/scalar_calls.rs)は
コンパイルごとに空の表から始める。モジュール直下に定義した非再帰関数のうち、
単一の名前にスカラーのスロットを渡し、効果行が空で弱い名前やエラーの持ち上げがないものを調べる。
引数の束縛と変換を済ませ、関数本体の構文ノード、引数の型、呼び出し側の数値演算の選択を照合する。
初回より深いコンパイル位置では展開の深さ制限を改めて検査する。

- 初回は引数に専用の場所を与える。関数外の変数と最初の引数が同じスロットでも区別できる。
  本体と戻り値を通常どおり検査してから、読み書きの範囲と全分岐先を調べる。
  4ステップ未満の本体、外部の読み書き、リスト、ハンドラー、後方分岐などは共有しない。
  不採用の初回にも引数のコピーが1個残る。失敗は同じキーで記録する。
- 採用時は連続した初期化を分岐先で区切り、`EvalRange` にまとめた制御列を保存する。
  再利用時には引数を `Set` で入れ替え、制御列の分岐先を移して、同じ初期化コードを実行する。
  文字列の分割などの組み込み処理は引数と結果のすべてが私有スカラーのときに限る。
  結果は初回を含め呼び出しごとに新しい場所に退避する。VM の呼び出し深さは増えない。
  `Set` は絶対位置を参照するため、これを含むときは増分組版のページ再配置を使わない。
- 初回の検査と記録は生成した式と制御列の大きさに応じた線形の処理。
  再利用時は数値演算の選択の比較、圧縮後の制御列の複製、入出力の転送が残る。
  多数の異なる関数を各1回呼ぶ場合や増分組版の編集速度は未測定。

核との対応は [JumpControl](../../lean/Yulang/JumpControl.lean) の
`eval`、`copy`、`test`、`jump` を使い、範囲は順に並ぶ `eval` として読む。
中間の私有値を外部から読ませず、範囲途中への分岐も作らない。
Rust の共有変換の同値性や組み込み処理までをこの定理で証明したとは扱わない。
今回 Lean の変更や検証は行っていない。

## 計測

[前回と同じプローブ](2026-12-21-compile-time/probe.rs)を使った。
時間は各3回の中央値（最小〜最大）、単位は ms。
「開始まで」はソースを読み終えてから実行コールバックまでで、
構文解析、モジュール読み込み、型と効果の推論、特殊化、コード生成、検査を含む。
「実行」は VM と入出力で、記事ではフォント読み込みと PDF 出力も含む。
標準環境の初期化はプロセスごとに1回、各行の計時外。
通常コードは `showcase` と例01〜13を各回で合計した。バイト数は入口のソース。
例21と22は学習16行、評価8行の既定 CSV に固定した。

| 入力（バイト） | 開始まで・旧 | 開始まで・新 | 実行・旧 | 実行・新 | 制御ステップ数 旧 → 新 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 記事（804） | 149.014（145.518〜149.960） | 142.523（141.542〜143.650） | 21.114（20.921〜25.144） | 20.739（19.478〜20.931） | 43,302 → 43,403 |
| 通常14本（3,869） | 5.853（5.642〜5.885） | 5.445（4.934〜5.477） | 2.738（2.637〜2.795） | 2.785（2.736〜2.825） | 480 → 480 |
| 256か所の呼び出し（4,511） | 11.261（10.196〜11.488） | 3.018（2.679〜3.185） | 0.625（0.623〜0.684） | 0.530（0.508〜0.546） | 5,888 → 2,320 |
| 例21（7,440） | 16.770（15.935〜18.223） | 15.225（13.159〜15.303） | 1.169（1.124〜1.348） | 1.142（1.056〜1.239） | 4,736 → 4,659 |
| 例22（30,709） | 127.044（126.328〜128.086） | 103.057（85.218〜104.208） | 1.246（1.221〜1.352） | 1.253（1.096〜1.285） | 71,059 → 63,832 |

- 例22で後処理を含む `run_entry` 全体は 130.212（129.458〜131.307）→
  106.325（87.911〜107.208）。大規模データの実行速度への効果は不明。
- 256か所の合成例は同じ関数の展開回数の影響を見るために作った。開始までの短縮は 73.2%。
  通常14本では 7.0%、記事では 4.4%、例21では 9.2% の短縮にとどまる。
  いずれも3組で同方向だが、10%未満の差はこの測定回数では保留とする。
- `Script::control_words()` は制御列の長さを数える。初期化コードのバイト数や実際の命令実行回数は含まない。
  記事は転送などを含めて101ステップ増加。通常14本は増減なし。
- 全8回の返り値・標準出力と PDF はそれぞれバイト一致。
  PDF の SHA-256 は `438dc9b3a229024f78a6fdffcb22262fda1cd296a6875263e77705271f2f381d`。

## 再現手順

WSL2 Linux 6.18.58.1 x86_64、Core i7-12700 の論理 CPU 8、rustc 1.100.1、
release ビルド。前回の [link.sh](2026-12-21-compile-time/link.sh) を使い、
同じ一時ビルド先で各版のバイナリを順に作った。
各版1回予熱し、旧新・新旧・旧新の3組を計測した。照合を含めて8プロセス、2.566秒。

```bash
set -euo pipefail
export OUT="$(mktemp -d)"
export CARGO_TARGET_DIR="$OUT/target" YUMARK_FONTS="$OUT/fonts"
cp notes/verification/2026-12-21-compile-time/{probe.rs,link.sh} "$OUT/"
git worktree add --detach "$OUT/tree" af2bab967b
bash "$OUT/link.sh" base
git -C "$OUT/tree" switch --detach 9ada17f49d
bash "$OUT/link.sh" candidate
mkdir "$YUMARK_FONTS"
for font in HaranoAjiGothic-Medium HaranoAjiMincho-Regular latinmodern-math \
    lmmono10-regular lmroman10-{bold,bolditalic,italic,regular} \
    lmroman{7,8}-regular lmromancaps10-regular; do
    ln -s "$(kpsewhich "$font.otf")" "$YUMARK_FONTS/$font.otf"
done
python3 - <<'PY'
from pathlib import Path
import os
out=Path(os.environ['OUT'])
model='''my curve (x: float) =
    my square a = a*a
    my step r = (square r + x)/(r + 1.0)
    my a = step 1.5
    my b = step a
    my c = step b
    my d = step c
    if x > 5.0: d else: d+1.0
'''
(out/'curve.yu').write_text(model+''.join(f'curve ({i%100}.0+0.5)\n' for i in range(256)))
PY
cd "$OUT/tree"
TIMEFORMAT='%3R'
time for label in b0 c0 b1 c1 c2 b2 b3 c3; do
    binary=base
    if [[ $label == c* ]]; then binary=candidate; fi
    taskset -c 8 timeout 45 "$OUT/$binary" examples/yumark_article/main.yu \
        examples/showcase.yu examples/0*.yu examples/1[0-3]*.yu "$OUT/curve.yu" \
        examples/21_streaming_fit.yu examples/22_variable_fit.yu \
        >"$OUT/$label.txt" 2>"$OUT/$label.log"
    mv "$OUT/article.pdf" "$OUT/$label.pdf"
    cmp "$OUT/b0.log" "$OUT/$label.log"
    cmp "$OUT/b0.pdf" "$OUT/$label.pdf"
done
```

## 回帰検査

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace -j 4`、
  `cargo check --locked -p yu-playground --target wasm32-unknown-unknown -j 4` が通った。
- `cargo test --locked -j 4 -p yu-core --features syntax,pdf --lib -- --test-threads=2`
  で489件成功、17件除外。新規6件は分岐、深さ1での両 VM、数値の型、外部変数、
  出力と後続呼び出しの中断を検査する。
- release の統合テストは `script_{blocks,apply,poly,tail,operation_callbacks,handlers,handler_state,text,file_chunks,float_rows,incremental}`、
  `yumark_chapters`、`yumark_session` の13本で276件成功、1件失敗、2件除外。
  フォントを使う `yumark_session` の除外1件を別途実行して成功。
  失敗した `table_columns_report_shape_errors_before_indexing_cells` は
  [既存のテスト](../../crates/yu-core/tests/yumark_chapters/packages.rs)の
  `[[]]` で両版の CLI が同じ `128..148: Branch(Inconsistent)` を返した。未修正。
- 18入力すべてで `yulang check --types-full` の出力を照合した。
  例21は CSV パス明示、例22は `--profile --reread`、`--report`、
  `--group-split examples/fit-groups.csv --drop-missing` に `--cluster` または
  `--report` を付けた場合についても `--print-roots` で両版の標準出力と標準エラーが一致した。
