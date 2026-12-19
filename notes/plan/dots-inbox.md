# dots への現在の指示（監督役・持ち主が書く）

更新: 2026-12-19 15:56 JST。dots は編集しない。変わったら、更新時刻と指示の ID が変わる。

- 指示の ID: V2-7
- 状態: ACTIVE（`STOP` と書き換えたら、dots は次のサイクルで止まる）
- 手順: [常設の指示 v2](dots-standing-orders.md)。2026-11 の M1 用の指示（I-1〜I-116）は git の履歴にあり、無効。

## 現在の指示

常設の指示 v2 のとおり、2 時間ごとのサイクルで進める。判定は常設の指示の観点に従う。

## 未公開の5件の引き継ぎ

持ち主の指定（2026-12-19）で、[退避先](https://github.com/momota1029/yulang/tree/work/dots-recovery) に
候補 `1e1ce6dd4a` までの5件を載せ直した。対象は入れ子の catch、標準の参照の修飾名と名前付き
import、再帰コールバックの括弧と真偽値 case。旧形式の証明末尾に依存した検査は
`ae9e575fb2` で直した。値の宣言元を求める競合では role と impl の両方を扱う
`Link::header_owner` を残した。対象テストと `tools/census/yumark_article_chapters.py` は通過した。

次の担当回で、未反映なら最新の `origin/main` の専用 worktree にこの5件を順に載せ、
常設手順の独立検査と全検証から再開する。元の候補と二重に適用しない。
次の範囲は退避時点のもので、取り込み済みの変更があれば除く。

```sh
git fetch origin work/dots-recovery
git log --reverse --oneline 5eb249666e..87791b5305
git cherry origin/main 87791b5305 5eb249666e
```

公開条件と通常の退避先は常設手順のまま。5件の反映後はこの引き継ぎを終了し、以下の優先項目に戻る。

## 優先項目

[主作業の選び方](dots-standing-orders.md#主作業の選び方) に従い、Y3 自身の正しい動作を最優先する。
まず持ち主やガイド担当の不具合報告、現行の examples・playground、回帰テストを確認する。
Y3 の不具合は発見元にかかわらず主作業の候補にする。修正できるものがなければ高速化と統合証明を交互に進める。

### Y3 の動作確認

参照型の名前解決は修正済みの範囲を確認する。次の例の型名を `ref` と `std::prelude::ref` に変えて比較する。
短い名前では `"start"`、完全修飾では `Unsupported(TypeExpression)` になった報告がある。
最新の `origin/main` で再現し、[§2](../../spec/02-declarations.md) の公開範囲と
[§4.6](../../spec/04-types.md) の `run` に従って調べる。存在しない `absent::ref` を末尾の名前だけで受理しない。

```yulang
{my $buffer = "start"; my r: std::prelude::ref _ str = &buffer; r.get()}
```

Y2 の `std::control::var::ref` を使う 6 原文とその加工版は、型名を短縮しても旧 `get`・`update_effect` の構築で止まる。
この 12 件を通すために旧形式を復活させない。

### 高速化

まず大きな構造型を使う高階関数の推論と role の解決を分けて測る。
[同じ辞書を繰り返し使う入力](../verification/2026-12-15-check-types-census/shared-roles/README.md) では、
子の検索を共有した後も検査全体に時間がかかる。実際に時間のかかる処理を一つ特定し、重複する仕事を取り除く。
同じ要求を 1 回だけ使う入力も確認する。通常の CLI で公開型全文と描画結果を保つ。
実行器についても既存の計測で重い処理を候補にし、推論と実行の改善を別々に報告する。

### 統合証明の担当

dots は [統合設計 §6](../design/2026-12-15-unified-inference.md) の本定理と Rust の対応を担当する。
Yumark の仕様・実装、`InlineTree`、引用・組版固有の Lean とテストは新機能側が扱う。
共通部分（role の入力型、行推論、Lean の import と監査など）は公開直前に先端の差分を確認する。
Yumark に固有の不具合は再現例を報告し、一般の Y3 だけで再現するものは上の正しさの順で扱う。

証明の回は次の順に進める。各回で、対象とするソース、入力として仮定している情報、
推論によって新たに得た情報を区別する。§6 の四前提と全称量化を保ち、`Instance` に
求解器の正しさや実行の安全性を足さない。

1. **式から辞書要求を得る。** [QualifiedExecution.Source](../../lean/Yulang/QualifiedExecution.lean)
   はまだ `requires` と、その位置を知る本体を受け取る。[BindingClauses](../../lean/Yulang/BindingClauses.lean)
   は明記した要求を足す。まず名前解決後の method 参照から利用側の要求と引数位置を生成し、
   明記した前提との合併が過不足ないこと、各参照が対応する引数を読み、局所束縛・再帰群・
   捕捉変数を壊さないことを示す。次に `impl` の本体から不足する前提を得る。重複した参照、
   親と子で異なる前提数、未使用の実装も扱い、構造的減少と関連出力の制約を保つ。
   [ProductPackets.integrated](../../lean/Yulang/ProductOperations.lean) と
   [linked_ports](../../lean/Yulang/ProductDispatch.lean) に接続し、任意の具体化・環境・
   観測深さで `SafePrefix` 相当と到達辞書の解決を得る。外から要求表、辞書引数番号、
   信頼済みの辞書本体を渡す例だけで閉じない。解決済みの role や入力型を仮定した範囲は明記する。
2. **Rust の伝播とスキームをつなぐ。** 実際の上界伝播前の辺と制約、更新した辺、最終上界を
   読み、伝播漏れと根拠のない強化を壊した入力でも検出する。[SCC 縮約](../../lean/Yulang/SccProjection.lean)
   と区別し、解の保存を `Instance` に接続する。辞書の根・子・関連型・関連行も実データで照合する。
3. **残る宣言解決と一般の payload を広げる。** 宣言の参照先と可視性、候補の一意性を
   宣言から導く。積と葉に限る通信を、関数の潜在行、操作内の局所量化と流出禁止、親の行引数を
   含む場合へ広げる。いずれも上の推論と実行を通る定理に戻す。

未対応は宣言解決、一般の role 辞書、一般の payload、Rust の伝播とスキームの対応の四項目。
[辞書と積の検証](../verification/2026-12-15-check-types-census/dictionary-products/README.md)
を出発点にし、外せた仮定と残る制限を毎回記す。意味の判断待ちの項目は理由を残して次へ進む。

### 旧入力の扱い

[固定 610 件の結果と理由](../verification/2026-12-15-check-types-census/dictionary-products/outcomes.csv)
を参照する。型検査で止まる 298 件と実行で止まる 16 件は集計に残し、Y3 の不具合を切り分ける。

### ガイドの例

- [web/docs/README.md](../../web/docs/README.md) の「ガイドに書けなかったもの」の表に残る行。
  一つ直したら、その行を「動く（コミット）」に書き換え、最小の例を回帰テストに加える。
  web/docs/ の中で触ってよいのはこの表だけ。表の全行が片付いたら持ち主に知らせる。

### 副作業: 番号つきモジュールの整理

- `lean/` に残る、名前に番号・版・指示の ID を含むモジュールと定理（`B4SkeletonV2`〜`V8`、`B4TargetV3Totality`、
  `Cycle…`、`…V<n>` の類）を、[常設の指示](dots-standing-orders.md)の「成果物の質」に合わせて整理する。
  一回のサイクルでは、一つの概念の系列（例: `B4Skeleton*`）だけを扱う。進め方:
  1. 系列の各版が何を主張し、どこから import・参照されているか（`Yulang.lean`、`Audit.lean`、`spec/`、`notes/design/`、
     Lean の解説、Rust・tools の照合）を調べる。
  2. 現在使われている版を一つ選び、内容を表す名前に改める。後の版に主張が含まれる古い版は消す。
     どの版にも含まれない主張を持つ版は、その主張を残す版へ移すか、移せなければ消さずに報告に書く。
  3. 定理を弱めない。消した版の定理が残す版の定理から導けることを確かめ、`Audit.lean` をそろえる。
     `spec/` が参照するモジュール名を変える場合は、spec を編集せず、報告に対応表を書いて持ち主に知らせる。
  4. 参照している設計文書・解説・ツールの名前を新しい名前に直す。git の履歴にある過去の記録（`notes/verification/` の
     日付つき記録）は書き換えない。消した版を後から読む方法は [lean/ARCHIVE.md](../../lean/ARCHIVE.md) に追記する。
  5. `lake build --wfail`、`lake env lean --trust=0 Audit.lean`、Lean CI の実行例が通ることを確かめる。
  この整理は Y3 の動作や §6 の項目を進めないので、1 サイクルに 1 系列までとし、主作業の時間を削らない。
  主作業で触るモジュールが番号つきなら、その主作業の中で改名してよい。
