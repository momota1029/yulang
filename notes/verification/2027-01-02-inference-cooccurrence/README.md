# 共起する引数がある型を何回開くか

2027-01-02。基準は `e53c651d37d3ebb39eaecb4bfb91368079ce7074`。
[実験メモ](../../plan/2027-01-02-inference.md)の最初の調査。
推論器を変更せず、展開したソースにだけ観測点を加えた。所要時間は測っていない。

## 固定 43 入力

| 観測点 | 全件 | 複数の名前を含む結果あり | 正の出現位置が一致 | うち付帯条件を通過 | 平坦な形での候補 |
|---|---:|---:|---:|---:|---:|
| 定義の確定 `publish` | 5,017 | 1,008 | 287 | 7 | 0 |
| 具体化 `open` | 20,183 | 2,287 | 496 | 28 | 0 |
| 直接代入 `symbolic` | 275 | 0 | 0 | 0 | 0 |

**次は [stationarity](../../../examples/stats/stationarity.yu) の 5 個を追う。**
付帯条件を通った 28 回のうち、この入力が 17 回、`regression` が 5 回、`pcatools` が 3 回。
28 回すべてに `dispatch` があり、`demands` は空だった。
[引数を記録する処理](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/representations.rs#L533-L547)
では、通常の引数があるだけでも `dispatch` が生じ得る。
個々の引数の表現を保ったまま内部の辺を共有できるかを確認したい。

再調査では `reproduce.sh` の集計直前に以下を挿むと、対象を一時ログから取り出せる。
第 3 列はその実行内だけの ID。ID ごとの回数は多い順に 8、4、2、2、1 回だった。
同じ条件で [observe](probe.rs) に型と引数位置の出力を足すときは、集計用ログと分ける。

```sh
awk '/^CASE / { active = ($2 == "stationarity") }
     active && $1 == "Y" && $2 == "open" && $7 && $8 { print }' "$P/new.log"
```

具体化で増えたポートは延べ 147,232 個。出現位置が一致した 496 回で 5,488 個、
さらに付帯条件を通った 28 回で 388 個だった。どれも具体化全体の増分で、
実際に何個を省けるかは未検証。特に生成例 `algebra` と `branches` では
それぞれ 128 定義で位置が一致し、該当する具体化は各 1 回だった。
逆に `records` と `choices` ではそれぞれ 1 個のスキームが 128 回ずつ開かれた。
この 256 回は付帯条件の段階で外れる。

## [計数表](counts.csv)の読み方

- `publish` は [通常の成分解決](../../../crates/yu-core/src/effect/nominal/syntax/script/rows.rs#L2434-L2446)
  でプレビューを除き、定義に推論結果を初めて設定できた回数。
  `open` は `Scheme::open_target` の完了回数。復元されたスキームや再試行なども含み得る。
  `symbolic` は [Call::record](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/source/symbolic.rs#L544-L562)
  まで進んだ呼び出し。三つの母集団は異なる。
- `events` は回数。`schemes` と末尾が `_schemes` の列は、各入力・観測点の中で
  `Scheme.program` ごとに一度だけ数える。`total43` では入力ごとの数を足す。
  入力をまたいで再利用されたものも入力ごとに数える。同じ型の構造でも別のキャッシュなら別扱い。
- `ports` と末尾が `_ports` の列は `open_target` 前後の `Graph::next_port()` の差の和。
  入れ子があれば重複し得る。他の観測点の 0 は未計測を表す。
  直接代入でもリテラルや結果にはポートを作り得る。
- [構造の調査](probe.rs)では、異なる名前が二つ以上ある `Ty::Output` を一つでも含むと
  `multiple`。矢印の引数で極性を反転し、各名前について正の `Output` に現れる位置を集める。
  負の上限なし `Input` に出て、正の出現位置の集合が空でなく完全に一致する名前の組が
  一つでもあれば `shared` に 1 を足す。上限付きまたは正の `Input`、負の `Output`、
  リスト本体の ID にも現れる名前は除く。積や入れ子の関数も辿るが、`Packed` の中は見ない。
  生の型の位置を見ており、算術の派生結果、行、役割、別の義務はこの照合に含めない。
- `shared_guard` はそのうち、[直接代入の入口](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/source/symbolic.rs#L36-L65)
  の付帯条件だけを通るもの。算術、比較、要素の要求、捕捉、弱変数などを除く。
  この段階では矢印の形や効果を検査しない。`_dispatch` と `_demand` はそれぞれ
  `dispatch` がある回数と、`demands` が空でない回数。
- 別に、引数がすべて `Input` で末尾が `Output` の関数を `flat` とし、
  その結果に含まれる名前がすべて引数に由来し二種類以上なら `joined` とした。
  具体化の 6,392 回が `flat`、うち 23 回が `joined`。
  次の順で最初に該当した列に数える。

| 列 | 条件 | 具体化の回数 |
|---|---|---:|
| `metadata` | 付帯条件を通らないか、要素の要求が空の `All` 以外 | 21 |
| `layout` | [Relation](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/matched.rs#L59-L149) を作れないか、純粋で独立した位置引数への代入条件を満たさない | 0 |
| `lower` | 結果の下限が `never` 以外 | 0 |
| `caps` | 結果に寄与する上限なしの引数が二種類未満 | 2 |
| `candidate` | 残ったもの | 0 |

`shared` も `candidate` も、型全体に対する [Lean の mergeCheck](../../../lean/Yulang/TypeSimplification.lean#L436-L441)
を実行した結果ではない。安全に併合できることや、ほかの形で簡約の余地がないことは主張しない。

## 再現

リポジトリのルートで次を実行する。

```sh
bash notes/verification/2027-01-02-inference-cooccurrence/reproduce.sh
```

[スクリプト](reproduce.sh)は固定した版を一時ディレクトリに展開し、
[入力一覧](../2027-01-01-inference-cold/paths.sh)の 43 件に以下の対照 4 件を加える。
[一つの標準環境](main.rs)で順に `check_at` を呼び、[計数の追加](instrument.py)前後で
全 47 件の成功と戻り値のデバッグ表示の一致を検査する。[集計](count.py)は対照例を検査し、
固定集合だけの合計を出す。保存した CSV と照合し、一時ビルドを削除する。
観測用には毎回型を辿り、位置を記録する木構造とログを作る。この版の時間を性能比較には使わない。

| 対照 | 確かめること |
|---|---|
| [choose](choose.yu) | 平坦な候補 1 定義。2 回の呼び出しは直接代入を通る |
| [identity](identity.yu) | 結果の名前は一つだけ |
| [together](together.yu) | 組の両位置で同じ二引数が合流する |
| [apart](apart.yu) | 一方の引数が別の位置にも単独で出るので、合流はあっても位置が一致しない |

この比較は公開型、実行時の値、失敗時の診断、並列時の順序を検証していない。
