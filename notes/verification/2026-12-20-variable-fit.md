# 1 億行のグループ集計と、列数を指定しない逐次 QR 分解

2026-12-20。[計画](../plan/2026-12-20-data.md)の二つの課題を別々に調べた。
整数 2 列の集計で 1 億行の入力を使い、重回帰と二値分類で説明変数の数を変えた。
すべて合成した検算用データである。実データの解析、1 億行での学習、他言語との比較は未実施。

## 1 億行でのメモリ

[例 16](../../examples/16_grouped_file.yu) を `4a0393b492` の release 版で実行した。
入力行は 0 始まりの i について `i % 1000,i % 10000` を十進表記して LF で終える。
右の値が 5,000 以上の行を選び、左のキーごとの件数と合計を求める。
グループ数 1,000 と行長の分布を固定し、入力行数を 100 倍にした。

| 行数 | 入力バイト数 | 抽出行数 | 値の合計 | ピーク RSS (KiB) | 経過秒 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1,000,000 | 8,779,000 | 500,000 | 3,749,750,000 | 15,856 | 2.79 |
| 100,000,000 | 877,900,000 | 50,000,000 | 374,975,000,000 | 15,844 | 278.65 |

1 億行ではキー g の件数が 50,000、合計が 350,000,000 + 50,000g となる。
両方のサイズで全キーと総計を検査した。プロセスのピーク RSS は計画の 256 MiB 以内。
出力を含め 1 回の走査で済む。キー数が行数とともに増える集計、長大な 1 行、
OS のファイルキャッシュ、全件のソートのメモリはこの結果からは分からない。

## 列数を変えられる学習

[例 22](../../examples/22_variable_fit.yu) は既存の構文、リスト、内積と
[ファイルの左畳み込み](../../spec/08-errors-std.md)で動く。新しい言語仕様や公開 API はない。
先頭の訓練行から切片を含む列数 p を決め、各行の末尾 2 列を目的変数とラベルに使う。
形式、数値の範囲、近似関数、反復上限は[例 21](2026-12-20-streaming-fit.md)と共通。
二つのモデルに共通の初回には p × (p+2)、以降は p × (p+1) の状態を更新し、
左の p 列の上三角と右端の応答から後退代入で係数を求める。消去済みの対角より左の値は
解を求めるときに使わない。モデルの状態は O(p²)。入力のブロックと最長行の領域も必要になる。

説明変数が疎な場合の再読を減らすため、初回に次の二つの値を集計する。
切片を含む行を x、係数の更新量を Δ とする。

- 各列の絶対値の最大値 Mⱼ から、予測子の変化の絶対値を Σⱼ Mⱼ |Δⱼ| で抑える。
- 行ごとの絶対値の和の最大値 L から、同じ変化を L maxⱼ |Δⱼ| で抑える。

小さいほうの上界で更新幅と停止を判定する。上界が 4 を超える場合には比例縮小し、
縮小前の上界が 10⁻⁹ 未満で反復を終える。切片と 1 列だけが非ゼロの 32 説明変数・
192 行の例で、列ごとの上界だけを使った試作の 9 回から 5 回の訓練走査に減った。
この例は下の符号付き単位ベクトルの検算を 32 列に広げたもの。データによって反復回数は変わる。

## 同じスクリプトで VM を比較する

[ループの認識](../../crates/yu-core/src/recursive/branch/vm/sum/rotation.rs)は、
同じ行番号で二つの値を読み、`c*x + s*y` と `c*y - s*x` を独立な二列に追加する
命令列に限る。型、係数の参照、演算順、出力先と一時変数を照合する。
実行時に先頭からの全域走査、両入力の長さと空の出力を検査し、
[二つの連続列](../../crates/yu-core/src/recursive/branch/vm/lists/floats.rs)を作る。
乗算と加減算の丸めを分け、NaN を通常のスカラー演算と同じ表現で保存する。
列長の不一致や初期値がある場合には書込み前に元の命令列へ戻す。
元の配列や既存の共有先は更新しない。連結された入力は連続列への変換を要する。

[比較器](../../tools/script-time/compare.py)の `--fit` で、符号付きの 16 次元単位ベクトルを
各 3 回使った 96 行を作る。連続値は切片 2.5、係数 1 から 16 の線形予測値。
陽性オッズは 2 または 1/2 とし、係数が切片 0、以降 ln 2 と −ln 2 の交互になるよう選ぶ。
訓練にはこの 96 行を 16 回反復し、評価には逆順の 96 行を使う。同じ行が含まれるため
予測の汎化性能を測る用途には使えない。5 回の訓練、1 回の評価で RMSE は丸め誤差の範囲で 0、
平均対数損失は ln 3 − (2/3) ln 2、真陰性・偽陽性・偽陰性・真陽性は (32,16,16,32)。
各版で全実行の出力を照合し、版間のバイト単位の一致と既知解との絶対誤差 10⁻⁹ 未満を確認した。

| VM | 学習と評価の中央値 (秒) | 3 組の最小〜最大 (秒) |
| --- | ---: | ---: |
| 変更前 `4a0393b492` | 3.312 | 3.098〜3.333 |
| 変更後 `79c75a7442` | 0.760 | 0.597〜0.858 |

中央値の比は 4.35 倍。この入力では変動幅を超えた。両版とも共通の例 22 を
事前コンパイルした。[実行側](../../tools/script-time/fit.rs)が計測するのは、
ファイル読込み・数値変換・両モデルの学習・評価・結果の文字列生成を含む 1 回の実行。
初回のコンパイル、結果の照合とプロセス間通信は計測外。予熱 1 組と、先行側を交替した 3 組。
2 列専用の例 21 や他処理系との速度比は測っていない。

## 訓練行数を 100 倍にした場合

上と同じ 16 列で訓練ファイルだけを大きくし、変更後の CLI で測った。
評価はいずれも 96 行。5 回の走査と係数、損失、件数を再検査した。

| 訓練行数 | 訓練ファイル (バイト) | ピーク RSS (KiB) | 経過秒 | 係数・誤差指標の最大絶対誤差 |
| ---: | ---: | ---: | ---: | ---: |
| 1,536 | 60,432 | 35,740 | 0.53 | 1.78 × 10⁻¹⁴ 未満 |
| 153,600 | 6,043,200 | 35,744 | 61.65 | 1.37 × 10⁻¹³ 未満 |

大きいほうでは訓練 768,000 行分、30,216,000 バイトの内容を処理し、評価でさらに
3,777 バイトを読む。これは論理的な入力の総量で、記憶装置からの物理読込み量とは異なる。
訓練行数 n、走査回数 k で、回転の成分対の数は n p ((p+2) + (k−1)(p+1))。
今回の大きい入力で 237,619,200 対に達する。疎な入力でも全成分を回転しており、
毎回の十進変換も残る。次は読込みと変換、行の取り出し、回転本体の時間を分け、
ブロックごとの数値列の再利用を検討する。各内訳の所要時間は未測定。

## 再現手順

Core i7-12700、WSL2 Linux 6.18.58.1、rustc 1.100.1、release、論理 CPU 8 に固定。
CLI での RSS 検査は 2 種類の仕事を各 2 サイズで 1 回ずつ、専用の予熱なし。
時間は起動とスクリプトのコンパイルを含む。ビルドなどが並行していたため、
単発の経過秒は規模の参考値とする。CLI 4 起動と比較器 1 起動（実行側 2 プロセス）、
計測時間は CLI 合計 343.62 秒、比較器 16.457 秒。入力生成とビルドは除く。

変更前後で別々の `CARGO_TARGET_DIR` に次をビルドする。
以下の `old` と `new` は各ターゲットディレクトリのパスとする。
比較器は変更後のリポジトリのルートから起動する。

```sh
cargo build --locked --release -p yu-core --features syntax --lib --bin yulang
timeout 160 python3 -B tools/script-time/compare.py "$old/release" "$new/release" --fit --cpu 8
```

次は二種類の RSS 検査を再現するスクリプト。最大約 878 MB の一時ファイルを作る。
CPU 番号と制限時間は環境に合わせる。

```sh
python3 -B - "$old/release/yulang" "$new/release/yulang" <<'PY'
import ast
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, "tools/script-time")
from compare import fit_files

def timed(seconds, command):
    prefix = ["/usr/bin/time", "-f", "wall=%e peak_KiB=%M", "timeout", str(seconds),
              "taskset", "-c", "8"]
    return subprocess.check_output(prefix + command, text=True).splitlines()

with TemporaryDirectory() as tmp:
    groups = Path(tmp) / "groups.csv"
    block = "".join(f"{i%1000},{i}\n" for i in range(10000)).encode()
    for n, seconds in [(1000000, 20), (100000000, 365)]:
        repeat = n // 10000
        with groups.open("wb") as out:
            for _ in range(repeat):
                out.write(block)
        assert groups.stat().st_size == repeat * 87790
        lines = timed(seconds, [sys.argv[1], "run", "examples/16_grouped_file.yu", "--", groups])
        rows = [ast.literal_eval(line) for line in lines]
        assert rows[:-1] == [(i, 5*repeat, (35000+5*i)*repeat) for i in range(1000)]
        assert rows[-1] == (n//2, 37497500*repeat)
        groups.unlink()
    train, test = fit_files(Path(tmp))
    block = train.read_bytes()
    for factor, seconds in [(1, 20), (100, 195)]:
        train.write_bytes(block * factor)
        lines = timed(seconds, [sys.argv[2], "run", "examples/22_variable_fit.yu", "--", train, test])
        assert lines[2:4] == ["logistic passes 5", "test rows 96"]
        assert lines[6] == "TN FP FN TP (32, 16, 16, 32)"
        print(*lines, sep="\n")
PY
```

## 検証した範囲

- [RowRotation](../../lean/Yulang/RowRotation.lean) の `emit_eq` は任意の純粋な対値関数で、
  二列への順次追加が各成分を写した列の連結と一致することを示す。公理依存は `propext`。
  `mix_eq` は任意長の行の内積の線形性、`residual_eq` は正規化した回転で二行の
  残差平方和が保たれることを可換環上で示す。依存は `propext`、`Classical.choice`、
  `Quot.sound`。VM の認識、丸め誤差、後退代入、収束の正しさはこの証明の対象外。
- [VM の差分検査](../../crates/yu-core/src/effect/nominal/syntax/script/word_tests/rotation.rs)は、
  通常の命令に戻して両列、出力、添字エラーを照合した。係数や副作用の違い、
  空でない初期状態も検査した。スカラー演算とのビット比較は NaN、無限大、符号付きゼロ、
  非正規化数を含む。[実行例の検査](../../crates/yu-core/tests/script_file_chunks/streaming_fit.rs)
  は切片のみ、説明変数 1・2・3・12 列、訓練と評価の列数違い、ランク不足、反復上限を含む。
  debug のコンパイル中に入れ子のコールバックを展開するため、例 21・22 のテストは
  8 MiB のスレッドスタックでコンパイルと実行を行う。コンパイラ自体のスタック使用量は未改善。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace` 成功。
  Rust は `-p yu-core --features syntax` で release の `script_file_chunks`、`script_file_at`、
  `script_file`、`script_arrays`、`script_text`、`script_lists`、`union_numbers`、`script_order`、
  `script_handlers`、`script_choice` の 183 件成功。スタック確保後に `script_file_chunks`
  13 件を debug と release で再検査した。debug の `--lib -- word_tests:: vm::lists::` は
  75 件成功、別の速度計測用 1 件は既定の無視指定。Rust の全テストは未実施。
- Lean は `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と
  [CI 指定](../../.github/workflows/lean.yml)の実行例 24 本が成功。
