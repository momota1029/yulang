# ループ内の列の配置を調べるときの宣言検査

2026-12-30。比較元は `17be96f8668890d8a54d8e1ffdcee13094abdbf9`、変更後はこの記録を加えた版。
[適用条件](../../design/2026-12-22-library-checkpoints.md)に従い、同一コンパイルの
初期化前に検査した宣言群を、配置を集める隔離された検査で一度だけ使う。

## 測定単位

- `inspect` は `Prelude::standard()` をプロセス内で一度作り、各入力の `inspect_at` 全体を測る。読み込み、型・警告・命令語数の比較は計時に含めない。
- `prepare` は CLI と同じ `RunInput::standard` の作成から、`execute` が実行対象を渡すまでを測る。選ばれた実行経路と標準出力を照合する。実行時間とコマンドの起動は含めない。
- 予測には既存の宣言走査を使う。入口に `list any` の可変束縛と `for` があるときだけ記録を試す。直接の宣言検査は変わらない。保存・照合・復元は関数群とその検査結果、待ち先、呼び先の規模に応じた追加費用がかかる。照合を通れば、配置収集のための同じ関数群の再推論 1 回が不要になる。予測だけが当たって収集しない場合には記録の費用が残る。
- 実行条件は Linux / WSL、Intel Core i7-12700、CPU 2、rustc 1.100.1、release、`syntax,pdf`、mimalloc、`YUAMI_CACHE=off`。ほかのビルドと同居。入力ごとに予熱 1 組と測定 3 組。順番を反転して交互に実行した。少数試行のため小さな差の判定には使わない。

## 結果

時間は ms で中央値（最小〜最大）。最後の列は各組の変化率の最小〜最大。
`mixed` は `use std::bioc::missing::*` と `list any` の添字書き換え、
`run` は同じ入力に結果の表示を加えたもの。`missing` は読み込みと `say 1`、
`scalar` は読み込みと整数の集計。`run` だけが `prepare`。

| 入力 | バイト | 変更前 | 変更後 | 組ごとの変化率 |
|---|---:|---:|---:|---:|
| mixed | 135 | 390.37 (372.36–406.67) | 276.87 (276.74–288.84) | −29.11〜−25.65% |
| run | 143 | 463.78 (376.89–464.54) | 304.16 (272.43–311.61) | −41.35〜−17.32% |
| missing | 32 | 213.52 (198.51–223.48) | 219.14 (206.41–220.59) | −1.94〜+3.98% |
| scalar | 76 | 178.33 (167.98–246.63) | 186.97 (186.25–189.81) | −23.04〜+10.88% |
| pcatools | 1,264 | 436.43 (420.89–460.95) | 430.50 (410.89–456.23) | −2.38〜−1.02% |
| paper | 7,889 | 555.57 (554.66–760.65) | 493.84 (485.64–662.63) | −36.16〜+19.27% |

[生データ](samples.csv)の第 0 組は予熱。2 プロセス、壁時間 18.79 秒。
プロセス全体の `VmHWM` は変更前 149,320 KiB、変更後 146,180 KiB。
入力ごとのピークやメモリ使用量の改善は判定できない。
全組で比較した観測は一致した。`mixed` と `run` の短縮は全組で確認できた。
ほかの 4 入力に対する大幅な改善や悪化は確認できなかった。
この計測は編集間での再利用や別プロセスでの初回起動を対象にしない。

## 再現

Linux とこの版の Cargo の成果物配置を使う。リポジトリのルートで実行する。
`compare.py` は [組版の入力生成器](../2026-12-30-typesetting-costs/pages.py) と
[pcatools.yu](../../../examples/bioc/pcatools.yu) を参照する。

```bash
set -eu
v=notes/verification/2026-12-30-layout-headers
d=$(mktemp -d "$HOME/.cache/yu-layout.XXXXXXXX")
export CARGO_TARGET_DIR="$d/release" CARGO_BUILD_JOBS=5
git worktree add --detach "$d/base" 17be96f8668890d8a54d8e1ffdcee13094abdbf9
(cd "$d/base" && cargo build --locked --release -p yu-core --lib --features syntax,pdf)
cp "$CARGO_TARGET_DIR/release/libyu_core.rlib" "$d/libbaseline.rlib"
bash "$v/link.sh" "$CARGO_TARGET_DIR" "$d/libbaseline.rlib" "$d/base-probe"
cargo build --locked --release -p yu-core --lib --features syntax,pdf
cp "$CARGO_TARGET_DIR/release/libyu_core.rlib" "$d/libcandidate.rlib"
bash "$v/link.sh" "$CARGO_TARGET_DIR" "$d/libcandidate.rlib" "$d/new-probe"
(ulimit -v 4800000; timeout 130 python3 -B "$v/compare.py" 2 "$d/base-probe" "$d/new-probe" > "$d/samples.csv")
python3 -B "$v/compare.py" "$d/samples.csv"
git worktree remove "$d/base"
```

記録からの再集計には `python3 -B "$v/compare.py" "$v/samples.csv"` だけを使う。
