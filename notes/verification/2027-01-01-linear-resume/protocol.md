# 再開時の所有権と実行時間の照合

## 再現

この記録を含むリポジトリのルートで未使用の出力先と、使用可能な論理 CPU 番号を指定する。
Linux x86-64、Git、Rust、Python 3、GNU time、taskset を使用する。

```bash
bash notes/verification/2027-01-01-linear-resume/replay.sh /tmp/yuami-resume 2 0
```

[スクリプト](replay.sh)は基準 b6087b862a と、その上に公開版 66d1bc432f までの
2 コミットの cps 以下の差分を当てたツリーで syntax,pdf と syntax,pdf,jit の release を作る。
公開前に Yumark の変更 a68dacb08f を取り込んだため、計測時のソースをこの手順で復元する。
依存物の既存のビルドを再利用した本測定と、
クリーンビルドによる再現でバイナリの配置は変わりうる。
出力先の下に作る作業用ディレクトリは終了時に削除する。

- [入力の生成](inputs.py)で作る 14 本は、0 以上 4,096 未満の整数を順に処理して合計する。
  期待値は各式から求める。identity は入力をそのまま返す再開、suffix は要求の後に
  加算が残る例、prefix は節と再開後の式が外側の変数を使う例、computed は応答の計算、
  deep は深さ 8 の再帰、detached は呼び出しの結果が直ちに区切りを出る例。
  after は再開結果に加算、double は同じ継続を 2 回使い、escaped は関数に渡して 2 回使う。
  nested は同じ操作を扱う外側のハンドラ、forward は条件に合わない操作の転送、
  stop は継続に名前を付けて一度も呼ばない節。reinstall は既存の直接転送、
  pure は効果なしの対照である。
- [集計用の実行](probe.rs)ではレジスタ実行を確認し、通常実行と観測の両方を期待値と照合する。
  保存・復元の値は観測経路のカウンタで、専用の数値計算にまとまる通常実行とは経路が異なりうる。
  変更前には浅い直接再開のカウンタがないので 0 としている。
- [比較](compare.sh)では[以前の 163 本](../2027-01-01-unified-vm/protocol.md)にも
  同じ 14 本を加える。深さの上限を 0、1、2、8、65,536 に設定する。
  [照合対象](compare.rs)は通常実行の出力とエラー、観測の出力とエラー、
  成功時の要求・再開・転送の回数と、選ばれた操作、表、設置番号の列。
  [検査](summarize.py)は 4 構成の記録全体のバイト列を比較する。
  大きい反復列は集計と深さごとの SHA-256 だけを残す。
  163 本について [CLI での期待値の照合](../2027-01-01-unified-vm/check.py)も行う。
- [計時](timing.sh)は[通常実行ドライバ](../2026-12-30-map-and-text/driver.rs)に
  [同じ release ライブラリをリンク](drivers.sh)して使う。実行用キャッシュを無効にし、
  ソースの読み込みとコンパイルを除き、VM の準備、初回に発生する特殊化と出力先への
  書き込みを含める。試行ごとに VM を作り直す。CLI としての起動時間は含めない。
  14 本に加えて[日常例 16 本](../2026-12-30-ssa/daily.csv)を別に測る。
- [計測と集計](measure.py)は[共通の手順](../2026-12-31-recursive-code/measure.py)で行う。
  各セッションで 2 版のプロセスを同じ CPU に固定し、4 回ごとに順番を交替する。
  16 回予熱後、16 回ずつの計測を 6 組。各組の中央値の中央値をそのセッションの値とし、
  3 セッションの中央値の比を速度比とする。最小・最大は各セッション内の比の範囲。
  初回は最初の予熱の 1 回目を別に記録する。CSV の base と jit はそれぞれ変更前後、
  JIT の有無はディレクトリ名の plain と jit で区別する。CSV は ns、集計の時間は ms。

## 個別の検査

```bash
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
cargo test --locked -j5 -p yu-core --features syntax,pdf,jit --lib -- machine::evidence::shallow compile::consume::tests --test-threads=2
(cd lean && lake env lean --trust=0 -DwarningAsError=true ../notes/verification/2027-01-01-linear-resume/Shallow.lean)
bash notes/verification/2027-01-01-linear-resume/play.sh
```

[Wasm の検査](play.sh)には wasm32-unknown-unknown、wasm-bindgen 0.2.130 と Node を使う。
[既存の検査](../2026-12-31-dense-requests/wasm.sh)に続けて 14 本を実行する。
レジスタ実行を直接呼ぶ入口で 2 回、Playground の公開入口で run と rerun を調べる。
その他の検査には[置換時の手順](../2027-01-01-unified-vm/protocol.md#テスト)を使う。

日常例の再検査では、同じ実行ファイルと入力を使い、CPU 2 は JIT 有効版から、
CPU 0 は通常版から計測した。各入力につき測定回数は同じである。
[入力ごとの集計](results.py)の direct は identity、suffix、computed、prefix、
deep、detached、after の 7 本。linear は 14 本の全体、daily は 16 本の対照である。
各集合は入力別の速度比の幾何平均を示す。再現スクリプトも日常例の再検査を含む。
