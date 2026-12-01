# Yulang dots cycle 503: 独立なソース衝突の反例と安全な範囲

## 結論

凍結した `SourceSupply` は、現在量化している元の状態と ledger 全体に対しては成り立たない。
`fixed_source_supply_does_not_hold_for_the_unlinked_native_and_ordinary_center503` を Lean で証明した。
これは既存の相対定理 `G06Goal` を反証したわけではない。
G06 は C500 の証明で、既存の独立な証明書・モデル前提を保った状態で閉じている。
I-102 の供給命題を無条件に使うことと、新しい G07 には進んでいない。

## 反例と原因

- 実際の元の候補は arity 0 の宣言済み名 9。元の argument の lower/center/upper は全て 0。
  法的に読める native endpoint は名 9、同じ座標の ordinary center には source 由来の String 行がある。
- この一つの `FullProblem` と一つの ledger で `DeepHead` と `KnownClash502` が同時に成立する。
  同じ roster cell が `rigidMatch` と `rigidMismatch` の両方を許す。
  String の ordinary 割当と名 9 の native syntax を持つ実際の旧 `Fits` も構成した。
- 新しい G06 の構造判定器は、元の root-cycle の優先と空の local token を保った上で、
  この反例の正の衝突を受け取る。構造判定が正確でも、その衝突はモデル上の拒否を正当化しない。
  実製品の frontend がこの状態を生成するとは確認していない。
- 同じ座標であることと、native の判定が参照する意味論上の頭が同じ ordinary 変数に属することは別だった。
  `FitsFull` の後から加わる等式で旧 `Fits` の要求を代用していない。

## 独立に成立した部分と、狭い修復

- G05 の有限の roster は元の index・ordinal・宣言を保持し、正確な局所分類器を既存の receipt 形式へ移せる。
  一般の分類器のモデル妥当性や一意の verdict は主張していない。
- G06 の出所検索は、書かれた木と実際の式で同じ動作列をたどる。ordinary 等式の chase の
  自己ループや循環に対し、式の有限な組上の worklist が長さ上限なしで正確。
  別々の動作列が存在しても同じ衝突とはしない。実際の scalar release 例では旧モデルの証拠がある。
- 背景の backed 行は、全ての旧 `Fits` で正確に *found* tag を与えることを証明した。
  同じ変数に *expected* tag を与える独立な意味論の接続があれば、二つの異なる tag は矛盾する。
- 非 application の元の root と、構造動作なしの物理的な名前の chase に限れば、
  上の接続を仮定せずに構成できる。native 側は形で除き、各 raw equation と ordinary center の既存の
  意味論を合成する。実際の record 候補と String center で、正の衝突・実在する旧モデル・
  全旧モデルでの refutation を検証した。これは守備範囲を区切った証明で、一般の導入ではない。

次の検証対象は、混在する実際の出現を旧モデルで独立に結べる元の証拠があるか、
または ordinary と native の範囲を分けるのが正しいか。凍結した命題・旧 dispatcher・raw K2 は変更なし。

## 公開対象の検証

- 中間 A `b2faaa24b2800026f05f14366eded6f60a21365b`、B `b55bdb852ca67ad77b7ee07feb122ecc6049305d`、C `b1fec9fa08b0e0ff1f4f960b73585fb8b4d4ea72`。新規11モジュールと独立監査8本を公式 Lean 4.35.0（`--trust=0 -DwarningAsError=true`）で厳格に検証し、GitHub から読み戻したソースが検証済みのものとバイト単位で一致することを確認。54宣言は標準三公理のみ。A/B の公開後再リプレイは成功。C の全件再リプレイは時間切れで、集約の合格は数えていない。
- 全体 Lake、監督用 verifier、CI は対象外。
- 差分25パスは新規成果22、umbrella の import 追記、心拍、本報告。旧ソースの削除なし。公開先は `work/dots-main` のみ。
