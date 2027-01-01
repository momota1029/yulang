# 本体を開いた回数と、その内側での仕事

リポジトリのルートから実行する。D はこのファイルのあるディレクトリ。
一行目の実行例では集計だけ、二行目では各入力の集計と合計を出す。
両方必要なら二行目だけでよい。

```bash
bash "$D/survey.sh" > survey.csv
bash "$D/survey.sh" --inputs > survey-with-inputs.csv
```

`survey.sh` は e5ad35f2df71b94c9604437ce6fc08b3c32be10b を専用の一時ディレクトリに
展開する。計測の追加は `python3 -B "$D/survey_trace.py" "$archive"` に相当する。
作業ツリーには適用できない。開発用の native ビルドを使い、Prelude を一度作成して
同一プロセスで 43 入力を指定順に一度ずつ `check_at(text, Some(&path), false)` で検査する。
先頭 30 入力はアーカイブ内のファイル、残りは同じ版の
`notes/verification/2026-12-31-main-inference/programs.py` が生成する。
終了時に計測用ソース、ビルド先、生ログを削除する。生ログを別途保存済みなら次で再集計できる。

```bash
python3 -B "$D/survey_read.py" --reference --inputs "$log"
```

`--reference` は入力数と C、I、P、U1、U0 の区分別合計を照合する。
各イベントはその時点で最も内側の `solve_component` にだけ帰属させる。
同じ入力内の `fs[0].body` の構文ノードを代表とし、開始順で最初に U1 を返す
試行を first、以降 U1 を返すものを repeat とする。外側が成功しなかった場合も
内側が成功した分は独立に数える。構文が同じでも環境、要求、具体化は異なり得る。
repeat の全件を省略できるとはいえない。

| 区分 | C | I | P |
| --- | ---: | ---: | ---: |
| first | 8316 | 18717 | 405690 |
| repeat | 409 | 710 | 20128 |
| no_export | 3579 | 5205 | 114397 |
| global | 0 | 1981 | 27700 |

- C は `solve_component` への進入数。複数定義の成分も一度に数える。I は
  `Scheme::open_target`、P は `Graph::port` の呼出回数。
- U1 は `Component::Exported`、U0 は `LocalLayouts` を返す経路を表す。
  no_export は U0 の 152 件と末尾の U に到達しなかった 3427 件の和。
  後者の全てが未公開の依存先による停止とは限らない。global は入力の検査中に
  成分の外で発生した仕事。最適化で成分を開かなかった場合もここに含む。
- G は非空のグループ、F は `Schedule::defer`、H は先頭の要求で構築を省いた箇所。
  H の直前に F も数える。B は `solve_body`、D はその内部の `decision_probe`、
  N は `Graph::snapshot`、S は `Graph::solve`、K は `check_bounds`。
  Kprobe は K のうち `decision_only` のもの。末尾 size は各時点のポート数の和。
  呼出回数とポート数から実時間、コピー量、割当バイト数は決まらない。
