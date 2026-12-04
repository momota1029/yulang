# C628 / I-122 第1周: 一意な関連型投影と二つの単純な default

**結果：新しい固定命題を Lean で両方向とも証明した。** 実原本では、型と method の両方を省略すると role の default、両方を明示すると同名の明示 member が採用される。候補選出は変わらない。

## 土台と固定

- 指示で許された地上切断を選択。C594 の単一 where と I-120 の実 release を用い、投影の `list` 構築と、その元の holder・span・書込みを独立に追う。親の結果は名指し enum 単体ではなく、その singleton list を次の plain list head が使う。**I-121 の直接再帰、正の K2、二通りの K2 の読みの一致を含まない。** I-121 以前の凍結命題は変更せず、今回の結果を I-121 との統合とは数えない。I-121 の独立監査は integration `c7e3bd05ad30acf695c89f21f95d4934668d196f` で、この凍結断片の範囲に限り通過を確認した。
- [固定前の各実行 guard と元の欄の照合](../design/i122-c628-premise-inventory.md)。`ScopedCanonicalProjectionDefaultsI122` を `f4c966b3d4ac16c44dc8f9885fbc6dc3014bb9ad` で固定（blob `27910c2760c3a56095cda6a058ad89fe1ae68e2c`）。呼出し側の入力は原本の UTF-8 と実呼出しの位置だけ。展開済み等式、選んだ候補、default 採用印、予約や証明書を受け取らない。
- `type out = list 'a::item` と一つの `where 'a: Container`。where の普通の入力は書かれた `'a` だけ。生成変数は名前つき出力の等式と親 RHS でだけ読み、名前なしの入力やこの一段の Paterson/出現数に足さない。一般の糖衣・型推論・停止の定理ではない。持ち主が二つある構文の選択はしていない。

## 両方向と実際の書込み

- `scoped_projection_defaults_forward`：独立な元の規則を満たす任意の正準原本・呼出しから、正確な報告・配線を作って checker が受理する。
- `scoped_projection_defaults_reverse`：受理された報告から、原本の字句、普通の入力による全候補、選出された実 source、holder と member の一致、明示・default の元欄を復元し、決定性で全 wire を照合する。集約は `scoped_canonical_projection_defaults_holds628`。
- 子の関連型は一意な元を持つ閉じた enum。この断片の型の default・明示型と method の文字列本体・署名を個別に確認し、明示欄があればその名前を優先する。不一致を default で覆い隠さない。候補の tape は普通の head と method 名だけから作り、同じ head で出力だけが違う場合は選出されない。
- 投影の `where` は ordinal 0、親 impl は行9、role holder は行4。名前つき出力を生成番地113へ実際に書いてから**その番地を読み**、list 値を release 番地70へ書く。issuer 11/9、完了印・phase 1 grant は生産する。後続は前状態に無かった番地に普通の等式で読み直す。片向きの bound では alias にしない。default 版の projection span は [390,403)、明示版は [441,454) で、どちらも実 RHS `list 'a::item` の UTF-8 に一致する。

## 原本と対照

- [default 原本](verification/c628/default.yu) 556バイトと[明示版](verification/c628/explicit.yu) 608バイトの全前提をそれぞれ Lean で満たし、`frozen_target_holds_on_both_original_files` により固定定理自体を適用した。実ファイル再生では default の型 `rose` と本体 `"既定"` は role 行4、明示の `amber` と `"明示"` は impl 行8 から取得。同じ親・子・後続候補が選ばれる。
- [未宣言の関連型](verification/c628/undeclared-projection.yu) と [明示の本体の型違い](verification/c628/mismatched-explicit-body.yu) は、正準に読めるが元の前提を満たす証人がない。そのうえ、**全ての報告・配線が拒否される**ことをそれぞれ `undeclared_projection_refuses_every_report` と `mismatched_explicit_body_refuses_every_report` で証明した。
- [実行対照](verification/c628/Runtime628.lean) では、元ファイル4件のバイト一致、role/impl の実元位置、holder/予約 span の改変、書込み span/番地の改変、明示があるのに default で上書きする偽報告、旧 grant、片向き bound、入力が同じで出力の異なる二候補を含む25検査を行った。各改変は該当の照合で拒否された。

## 検証・範囲

- コード先端 `baa25e28060081320398e270d99c05f635b4f17b`、三つの集約への追記 `c3db76e97cecc9f045e6e165ce31bd41b6b14972`。公式 Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`、`-j 1 --trust=0 -DwarningAsError=true`。公開した Lean・監査・検証用原本・再生コード23件を取得し直して、別の出力で焦点16モジュール、32件の公理確認、25実行検査を再実行した。前段の検証済み依存だけを読み取り専用で利用。[厳格再検証ログ](verification/c628/readback-replay.txt)。新しい公理・`sorry`・`native_decide` なし。公理は `propext`、`Classical.choice`、`Quot.sound` の範囲。
- Rust parser、Yulang2、全体 `lake build` / `verify-lean.sh` は未実行。一般の default 本体、修飾や複数 holder の投影、出力循環、再帰・K2 との合成、複数 release・安定化・一般の入力、I-122 の独立監査は対象外。使用量枠は不明。

I-122 §10 に従い、次の指示を待つ。

開始 2026-12-04T08:34:43.153614+00:00、完了心拍 2026-12-04T08:50:59.059Z（16.27 分）。
