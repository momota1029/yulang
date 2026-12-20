# 整数列の構築と加算ループ

2026-12-20。[表データの計画](../plan/2026-12-20-data.md) の数値列の検証。
基準は `8747270b1c`。Lean の核 `0b16cf35f0`、列の表現 `d4c0d01e5b`、
加算ループ `21e2168d9c`、比較器 `49474d89fc`、標準のループ制御を含む場合の判定
`b04ff58413` の順に加えた。
[§3](../../spec/03-expressions.md) の任意精度整数と binary64、
[§4b](../../spec/04b-arrays.md) の公開型は変えない。

## 対象

```yulang
my column = [..(0..<1000000)]
my by_fold = column.fold 0 (\s x -> s + x)
my $by_loop = 0
for x in column:
    &by_loop = $by_loop + x
```

- [列](../../crates/yu-core/src/recursive/branch/vm/lists/integers.rs) は両端が
  `i64` に収まる範囲の展開で整数を直接並べる。100 万要素の値の本体は 8,000,000 バイト。
  型検査後の整数リテラル列や、連結列を配列にまとめる際にも全要素が入る場合に使う。
  空列・単要素や、短い列の再利用などでは従来の表現も使う。切り出しは元の領域を共有し、
  連結はその場で両辺をコピーしない。借用した汎用値のスライスを要求する利用箇所では
  初回の変換と保持が必要になる。整数の行列積もこの変換を利用する。
- [添字更新](../../crates/yu-core/src/recursive/branch/vm/lists/replace.rs) は、
  [前回](2026-12-20-file-groups.md) と同じ中央分割を使う。範囲を確かめるために整数列全体を
  汎用値へ変換する必要はない。更新した値が収まらないときは末端の最大 16 要素を汎用値で持てる。
  偏った連結木を整形するときは部分木の要素数に比例した処理が残る。
- [特殊化の判定](../../crates/yu-core/src/recursive/branch/vm/sum.rs) は VM 命令の検査後に行う。
  命令列を一度走査し、列の走査ごとに一定個数の命令と型を調べる。対象は列の要素を
  同じ型の累積値の右に足し、添字を 1 増やすループ。列と累積値の型、読み書きの位置、
  分岐先、外部出力がないことを確認する。減算や条件付きの加算、効果を呼ぶ処理、
  ループからの途中終了、範囲を直接回すループや再配置されたコードは従来の経路に残る。
  [標準の for](../../lib/std/control/flow.yu) で各要素に handler が付く場合は、
  初期引数も値の受け渡しもなく、加算直後に同じ所有者の `Yield` と `Finish` で正常に抜け、
  その先で添字を増やす形だけを追加で認める。加算部分に `Perform` を含む余地はなく、
  操作の節に入ることはない。
- [総和](../../crates/yu-core/src/recursive/branch/vm/lists/sum.rs) は先頭から始まり、
  終端が列長 − 1 と一致するときに、その直前までを葉の順に足す。最後の 1 要素は元の命令で
  処理するので、一時変数と終了判定がそのまま残る。空列と単要素は通常通り。
  計算が成功してから既存の書込み記録を通じて累積値と添字を更新する。
  整数はあふれた加算から、または汎用値の葉に当たった時点で任意精度のまま続ける。
  `float` は加算の順序を保ち、NaN を標準の値にそろえる。
  固定幅の列では構築と走査はともに要素数に比例する。任意精度の加算では桁数も費用に影響する。

## 核と照合範囲

[ColumnSum](../../lean/Yulang/ColumnSum.lean) の `pack_eq` は、任意の整数列の変換が
成功したときの復元を示す。`replace_eq` は任意の 64 ビット整数列と添字、置換値について、
置換と復元が交換できることを示す。`add_eq` と `sum_eq` は、任意の初期状態からの
あふれ検査つき加算と整数列の左畳み込みが任意精度の加算と一致することを示す。
`chunks_eq` は任意の純粋な更新関数で、分割しても結合順序を変えない。
最後の 1 要素を通常実行する分割もこの場合に含まれる。
公理依存は `replace_eq` が `propext`、他の 4 定理は `propext` と `Quot.sound`。

Rust の命令選択、参照共有、継続、浮動小数点命令との対応や資源量は定理の範囲外。
[スクリプトの検査](../../crates/yu-core/src/effect/nominal/syntax/script/word_tests.rs) は、
生成された特殊化の個数を確認し、同じプログラムを元のループに戻して出力と値を比較する。
[配列の検査](../../crates/yu-core/tests/script_arrays.rs) は大きい整数の書込み、以前の値、
範囲外の添字に対する異常終了も確認する。

## 測り方

列の構築と走査はどちらも線形だが、任意精度整数の割当と各要素の VM 命令を省く効果は
漸近計算量からは分からない。連続配置と加算の特殊化を維持するか、ファイル処理には
どの程度効果があるかを同じ入力の前後比較で判断する。

[比較器](../../tools/script-time/lines.py) の `--columns` は、まず
[前回と同じファイル](2026-12-20-file-groups.md) を 3 回読む。
入力はヘッダーなしの ASCII、整数 2 列、100 万行、8,779,000 バイト。
`read_chunk` の最終位置、行数 1,000,001 と文字数 8,779,000、
[例 16](../../examples/16_grouped_file.yu) の抽出後の件数 500,000 と和 3,749,750,000、
キー 0〜999 それぞれの件数 500 と和 3,500,000 + 500 × キーを照合する。
その後、別に [0 から 999,999 までの整数列](../../tools/script-time/column-timing.yu) を一度構築し、
同じ列を `fold`、`for` の順に足してどちらも 499,999,500,000 になることを検査する。
区間は Yulang の時計、起動から終了までは Python の単調時計、ピーク RSS は Linux の
`wait4` で測る。ピーク RSS と全体時間は追加の列の処理も含むため、前回の `--groups` と直接比較しない。

WSL2 Linux、Core i7-12700 の論理 CPU 8、rustc 1.100.1、release。
実測時は同じ出力先を順に使い、実行ファイルを退避してビルド成果物を片付けた。
次の手順では別の出力先で再現できる。

```sh
set -eu
d=$(mktemp -d)
cleanup_columns() {
    for rev in base new; do
        if [ -d "$d/$rev-target" ]; then
            cargo clean --target-dir "$d/$rev-target"
        fi
        if [ -e "$d/$rev/.git" ]; then
            git worktree remove "$d/$rev"
        fi
    done
    rmdir "$d"
}
trap cleanup_columns EXIT
git worktree add --detach "$d/base" 8747270b1c
git worktree add --detach "$d/new" b04ff58413
for rev in base new; do
    (cd "$d/$rev" && CARGO_TARGET_DIR="$d/$rev-target" CARGO_BUILD_JOBS=3 \
        cargo build --locked --release -p yu-core --features syntax --bin yulang)
done
timeout 560 python3 -B "$d/new/tools/script-time/lines.py" \
    "$d/base-target/release/yulang" "$d/new-target/release/yulang" --cpu 8 --columns
```

## 初回の比較と追加検査の理由

初回は変更後を `49474d89fc` とし、各 1 回の予熱後に先に走る側を交替して 3 組、
計 8 起動、17.412 秒。表は中央値と最小値から最大値。

| 区間 | 基準 | 初回の変更後 |
| --- | ---: | ---: |
| 分割読込み (ms) | 2.107 (2.056–2.549) | 2.273 (2.175–2.373) |
| 行数・文字数の集計 (秒) | 0.375 (0.367–0.380) | 0.375 (0.371–0.393) |
| 1,000 グループの集計と出力 (秒) | 1.528 (1.507–1.532) | 1.421 (1.418–1.427) |
| 整数列の構築 (ms) | 65.003 (48.115–561.737) | 1.569 (0.931–3.083) |
| `fold` の総和 (ms) | 94.708 (93.561–94.954) | 0.518 (0.417–0.797) |
| `for` の総和 (ms) | 162.747 (162.402–164.764) | 161.319 (155.933–166.663) |
| 全体 (秒) | 2.224 (2.224–2.751) | 1.981 (1.979–1.987) |
| ピーク RSS (KiB) | 99,832 (99,236–100,888) | 30,824 (30,796–30,940) |

単独の例では特殊化された `for` がファイル処理と同居すると改善しなかった。
ファイルの読込みを含むプログラムでは標準のループ制御が入り、同じ加算の前後に
handler の命令が追加される。これを 10 要素に縮めた回帰テストで、特殊化されたループが
2 個中 1 個だけになることを確認した。追加判定後は 2 個とも選ばれ、元の命令での実行と一致した。
この違いが同じ 100 万要素でも解消したかを調べるため、持ち主の承認を得てさらに 8 起動を割り当てた。

## 追加判定後の比較

変更後は `b04ff58413`、基準は同じ実行ファイル。各 1 回の予熱後に実行順を交替して
3 組、計 8 起動、17.186 秒。2 回の比較で合計 16 起動、34.598 秒。全回で検算が通った。
表は中央値と最小値から最大値。

| 区間 | 基準 | 変更後 |
| --- | ---: | ---: |
| 分割読込み (ms) | 2.587 (2.208–2.904) | 2.883 (2.685–3.156) |
| 行数・文字数の集計 (秒) | 0.365 (0.364–0.404) | 0.390 (0.387–0.433) |
| 1,000 グループの集計と出力 (秒) | 1.726 (1.550–1.729) | 1.446 (1.417–1.520) |
| 整数列の構築 (ms) | 42.209 (37.789–46.050) | 1.653 (0.966–2.564) |
| `fold` の総和 (ms) | 98.761 (90.579–120.366) | 0.542 (0.524–0.610) |
| `for` の総和 (ms) | 195.712 (165.215–216.766) | 0.528 (0.495–0.620) |
| 全体 (秒) | 2.492 (2.227–2.495) | 1.854 (1.826–1.976) |
| ピーク RSS (KiB) | 102,412 (102,264–103,012) | 30,892 (30,860–31,012) |

この入力では構築済み列の加算が `fold` と `for` のどちらでも 1 ms を下回った。
列の構築は約 25.5 倍、全体は約 1.34 倍の処理速度で、ピーク RSS は約 70% 減った。
グループ集計は数値変換、条件分岐、添字更新も含み、この加算ループには該当しない。
その区間の中央値は約 16% 短縮したが、初回の比較では短縮は約 7% で、
列の表現とほかの変更の寄与は分離していない。分割読込みと行数・文字数集計は
中央値が増え、いずれも範囲が重なった。この 3 組だけでは安定した差か判断できない。

固定入力を繰り返し、毎回 `for` は `fold` の直後に同じメモリを読む。
両者の優劣や未測定の規模、一般の CSV、浮動小数点の速度、他言語との差はこの結果から決められない。
メモリの値はプロセス全体のピークで、累積割当量は未測定。

## 検証コマンド

Rust は単体 50 件、統合 30 対象 1,293 件。追加修正後はデバッグ情報と増分ビルドを無効にした。
Lean は既定のビルド 2,605 ジョブ、全体の公理監査と
[CI の実行例](../../.github/workflows/lean.yml) 24 件。以後の修正は Rust のループ判定とテストに限り、
Lean の定義は変えていない。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
cargo check --locked -p yu-core --no-default-features
cargo test --locked -p yu-core --features syntax --lib -- word_tests:: arrays:: \
    recursive::branch::vm::lists:: script::centers:: script::rows::library:: script::host::chunk:: --test-threads=3
cargo test --locked -p yu-core --features syntax --no-fail-fast \
    --test script_arrays --test script_file_chunks --test script_lists --test script_list_ports \
    --test script_list_view --test script_text --test script_file_at --test script_file \
    --test script_ambient --test script_weak --test script_rows --test script_surface \
    --test script_casts --test script_imports --test script_modules --test script_layout \
    --test script_handlers --test script_aliases --test script_apply --test union_numbers \
    --test script_resumed_hygiene --test script_reference_annotations --test index_library \
    --test union_index --test list_builder --test list_program --test script_queue \
    --test script_choice --test script_handler_state --test script_order -- --test-threads=3
(cd lean && lake build --wfail && lake env lean --trust=0 Audit.lean)
```
