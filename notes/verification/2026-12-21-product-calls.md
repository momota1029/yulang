# 複数引数・レコードの呼び出しと型推論中の走査

2026-12-21。比較元 `e727580926` は `7772c7b7eb` に[単引数の共有までの変更](2026-12-21-scalar-calls.md)を載せた版。
比較先は `5ee100eedd`。標準ライブラリと入力ソースは両版で共通とした。

## 実装と境界

- [呼び出し](../../crates/yu-core/src/effect/nominal/syntax/script/scalar_calls.rs)では
  全引数を評価して束縛した後、各段階の効果行を調べる。
  非再帰のモジュール関数で、スカラーのスロットまたはその平坦なレコードを単純な名前に束縛し、
  本体が閉じたスカラー計算になる場合が対象。部分適用中には共有しない。
  入力スロットは同じ値を渡しても別々に用意し、呼び出しごとに戻り値を退避する。
  入れ子のレコード、リスト、参照、未解決の関数、外部の読み書きには従来の展開を使う。
- [入力の配置](../../crates/yu-core/src/effect/nominal/syntax/script/scalar_calls/inputs.rs)は
  初回に仮引数名とフィールド名を整列し、次回から名前で読む。レコードの所有者、全キーと型を照合する。
  数値型の選択に渡す組は仮引数側のポート番号順にする。この番号は写像の一意なキーであり、
  対応関係を保ったままハッシュ表の列挙順の影響を除ける。選択の異なる呼び出しは共有しない。
  グループの配置は本体と数値選択の有無ごとに最大1種類。
  ソートは対象数を n として O(n log n)、照合と入力転送は入力数に応じた処理を要する。
  初回の入力コピーは不採用でも残る。再利用時に入出力の転送を含めて制御ステップが減る場合に限り
  複数引数とレコードの配置を保存する。
- [型構造の閉路検査](../../crates/yu-core/src/effect/nominal/syntax/script/rows/shape.rs)では
  入次数の集計時に構造を持つ代表だけを集め、取り出した代表の個数を数える。
  構造がない頂点は子を持たず閉路に入らない。重複する子の辺は出現ごとに数える。
  時間と領域は引き続き頂点数と辺数に対して線形。構造を持つ代表のリストが必要になる。
  また、展開で増えたポートの最初の供給元も配列で管理し、内部番号の表に既存の高速ハッシュを使う。
  推論とコード生成で共通の引数読み取りは2項までインラインに置く。
- 核との対応は [ShapeQueue](../../lean/Yulang/ShapeQueue.lean) の等式の処理順と
  [JumpControl](../../lean/Yulang/JumpControl.lean) の `copy`、`eval`、分岐を維持する。
  名前による照合は引数評価後に行い、範囲は連続した `eval` として読む。
  今回 Lean の変更・検証は行っていない。これらの定理は Rust の変換全体の同値性を保証しない。

## 比較結果

release ビルドで、各版3回の中央値（最小〜最大）を ms で示す。バイト数は入口のソース。
[前回のプローブ](2026-12-21-compile-time/probe.rs)の「開始まで」には、入口の読み取り後の解析、
モジュール読み込み、型・効果推論、特殊化、コード生成、検査を含む。標準環境はプロセスごとに一度用意し、計時外。
「実行」には VM と入出力を含み、記事ではフォントのロードと PDF 出力も行う。
通常コードは `showcase` と例01〜13を毎回合計した。例21・22は学習16行、評価8行の既定 CSV。
制御ステップは `Script::control_words()` の値。初期化式のバイト数や動的な実行命令数とは別に数える。

| 対象（バイト） | 開始まで・旧 | 開始まで・新 | 実行・旧 | 実行・新 | 制御ステップ数 旧 → 新 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 記事（804） | 133.975（124.980〜142.108） | 128.976（124.721〜132.855） | 22.294（19.760〜28.361） | 20.509（18.729〜21.681） | 43,403 → 43,425 |
| 通常14本（3,869） | 4.747（4.296〜5.466） | 4.715（4.703〜5.356） | 2.514（2.386〜3.845） | 2.696（2.467〜2.720） | 480 → 480 |
| 2引数（6,787） | 7.233（7.047〜7.243） | 4.635（4.040〜4.801） | 0.383（0.378〜0.395） | 0.461（0.362〜0.739） | 4,608 → 3,081 |
| 分岐を含むレコード（8,077） | 6.098（6.074〜6.447） | 6.426（6.057〜6.984） | 0.395（0.357〜0.439） | 0.397（0.392〜0.415） | 4,608 → 4,608 |
| 例21（7,440） | 13.127（12.763〜13.151） | 14.043（13.429〜15.589） | 1.005（1.002〜1.134） | 1.019（1.015〜1.251） | 4,659 → 4,662 |
| 例22（30,709） | 84.935（83.538〜85.048） | 91.597（88.252〜113.309） | 1.217（1.154〜1.251） | 1.281（1.082〜1.485） | 63,832 → 63,840 |
| 分岐なしのレコード（8,059） | 8.894（8.150〜9.032） | 5.676（5.495〜6.668） | 0.381（0.357〜0.381） | 0.396（0.353〜0.535） | 3,584 → 1,802 |

- 呼び出しを256か所書いた合成例で、開始までの中央値は2引数で35.9%、分岐なしのレコードで36.2%短縮。
  後処理を含む `run_entry` 全体もそれぞれ 7.774 → 5.372 ms、9.474 → 6.262 ms。
  2引数の VM 実行は中央値で20.4%伸びたが、1組では逆転し、範囲が重なる。
  分岐を含むレコードの例では関数の推論結果が未確定で共有できず、開始までは5.4%増加した。
- 記事の開始までは3組とも短く、中央値で3.7%短縮。通常14本の差は0.7%。
  例21・22は3組とも遅く、中央値でそれぞれ7.0%、7.8%増加した。
  10%未満の差はこの回数では保留とし、統計例では遅くなる可能性を残す。
  型推論単独の時間差や、大規模 CSV の実行速度は測っていない。
- 初回の試作では短い関数も転送込みの長さを比較せずに共有し、引数列に従来の `Vec` を使った。
  記事の開始までは 135.319（134.798〜137.565）→ 140.071（137.673〜141.288）、
  制御ステップは 43,403 → 44,204。再計測版では増分が801から22に減った。
  実行環境の揺れがあり、試作と再計測の各回で比較元を測り直した。
- 最終比較の8回すべてで返り値・標準出力・PDF はバイト一致。
  PDF の SHA-256 は `438dc9b3a229024f78a6fdffcb22262fda1cd296a6875263e77705271f2f381d`。

## どこで共有されたか

計時とは別の検査用ビルドで、`scalar_call` の再利用、入力配置を構築できずに戻る箇所、
`Start::finish` へ到達した箇所を数えた。検査用の出力は製品コードに残していない。
2引数と分岐なしレコードの各256か所中255か所、記事では複数のスロットを持つ23か所で共有した。
記事では入力の配置を作れずに戻った呼び出しが406か所あった。
例21・22では複数スロットの初回展開がそれぞれ2・3か所、入力の配置を作れずに戻った呼び出しが1・25か所。
複数スロットの再利用は両方ともゼロ。従来の単一スロットの再利用は54・188か所。
この件数だけでは統計例で時間が伸びた原因を特定できない。

型推論の調査では試作の比較元の予熱中に約145 µs間隔でスタックを採取した。
冒頭の1,150標本のうち `infer_rows` を含む394標本中、`align_products` が105標本に現れた。
呼び出しの入れ子、採取負荷、スタック深さの上限があるため排他的な時間には換算しない。
記事を検査したとき、閉路検査1,569回で全頂点は延べ193,642個、構造を持つ代表は52,572個だった。

## 再現手順

Core i7-12700、WSL2 Linux 6.18.58.1 x86_64、rustc 1.100.1、論理 CPU 8。
各組で同じ入力を同じ順序で処理した。試作8プロセスが2.596秒、利用者の承認を得た
再計測8プロセスが2.457秒。合計16プロセス、照合を含め5.053秒。
試作の比較元の予熱のみ、最後の分岐なしレコードを含まない。
以下は最終比較の手順。各版1回予熱してから旧新、新旧、旧新の3組を測定した。

```bash
set -euo pipefail
export OUT="$(mktemp -d)"
export CARGO_TARGET_DIR="$OUT/target" YUMARK_FONTS="$OUT/fonts"
cp notes/verification/2026-12-21-compile-time/{probe.rs,link.sh} "$OUT/"
git worktree add --detach "$OUT/tree" e727580926
bash "$OUT/link.sh" base
git -C "$OUT/tree" switch --detach 5ee100eedd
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
common='''    my a = x*x+y
    my b = a*a+x
    my c = b*b-y
    my d = if x > y: c+y else: c-x
    d*x+d*y
'''
calls=''.join(f'curve ({i%10}.0+0.5) ({i%7}.0+1.5)\n' for i in range(256))
(out/'many.yu').write_text('my curve (x: float) (y: float) =\n'+common+calls)
calls=''.join(f'curve {{x: {i%10}.0+0.5, y: {i%7}.0+1.5}}\n' for i in range(256))
(out/'record.yu').write_text('my curve r =\n    my x = r.x\n    my y = r.y\n'+common+calls)
(out/'flat.yu').write_text((out/'record.yu').read_text().replace('if x > y: c+y else: c-x','c+y-x'))
PY
cd "$OUT/tree"
TIMEFORMAT='%3R'
time for label in b0 c0 b1 c1 c2 b2 b3 c3; do
    binary=base
    if [[ $label == c* ]]; then binary=candidate; fi
    taskset -c 8 timeout 40 "$OUT/$binary" examples/yumark_article/main.yu \
        examples/showcase.yu examples/0*.yu examples/1[0-3]*.yu \
        "$OUT/many.yu" "$OUT/record.yu" examples/21_streaming_fit.yu \
        examples/22_variable_fit.yu "$OUT/flat.yu" >"$OUT/$label.txt" 2>"$OUT/$label.log"
    mv "$OUT/article.pdf" "$OUT/$label.pdf"
    cmp "$OUT/b0.log" "$OUT/$label.log"
    cmp "$OUT/b0.pdf" "$OUT/$label.pdf"
done
```

## 回帰検査

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace -j 4`、
  `cargo check --locked -p yu-playground --target wasm32-unknown-unknown -j 4` が通った。
- `cargo test --locked -j 4 -p yu-core --features syntax,pdf --lib -- --test-threads=2`
  で494件成功、17件除外。[新規5件](../../crates/yu-core/src/effect/nominal/syntax/script/scalar_calls/tests.rs)は
  部分適用と引数の交換、フィールド順、数値型の選択、配置の不一致、短い関数の除外を確認した。
- release 統合テストは `script_{rows,patterns,blocks,apply,poly,tail,operation_callbacks,handlers,handler_state,text,file_chunks,float_rows,incremental}`、
  `yumark_chapters`、`yumark_session` の15本。1,140件成功、1件失敗、2件除外。
  除外分からフォントを使う `yumark_session` の1件を別途実行して成功。
  `table_columns_report_shape_errors_before_indexing_cells` の `[[]]` で
  両版の CLI が同じ `128..148: Branch(Inconsistent)` を返す既存の失敗は未修正。
- 上の20入力の `check --types-full`、深さ1での引数とレコードの6例、
  例21の CSV パス明示、例22の `--profile --reread`、`--report`、
  `--group-split examples/fit-groups.csv --drop-missing` に `--cluster` または
  `--report` を付けた場合で、両版の標準出力と標準エラーが一致した。
