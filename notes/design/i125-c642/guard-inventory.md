# C642 / I-125: method 段の固定前在庫（完成・固定ではない）

I-128 で C640 の受領と待ちの解除を確認。新しい I-125 の top-level Prop は、別ノートの二つの意味が決まるまで固定していない。この表は今ある実行区画、次の元側・実行側の義務、今回検証した補助境界を分ける。

| 項目 | 実行側で調べるもの | 元側の独立な関係と現状 |
| --- | --- | --- |
| 全バイトと出現 | UTF-8、終端改行、空行区切り、本体と引数の token、元の呼出し行、全体の再 emission。旧側は `decodeTrial`、`check635` の report/wire 一致。 | 旧 `CanonicalMulti` の後で偏りを直さず、追加構文は新しい元ファイル関係と再 emission が必要。呼出し側は bytes と出現だけ。異なる call、切貼り report は失敗。 |
| producer の保持 | `validGroundSeparation`、一度だけの binding 箇所、`checkRecUse`、投影の出現、`produce`、`read`、`fresh`。 | I-127 の `RawAuthored635` に残る唯一の written producer head と名前付き ground 前置き。変更しない（I-128 §4）。consumer の候補・帰り・投影経路は前提に戻さない。 |
| receiver と通常引数 | `inputsOf` の二位置、実際の手前の再帰呼出し、元の型注釈、元タグ、field head、byte span と physical ID の一致。 | `WrittenShape` と入力の出典。新しい名目 receiver／関数 field の出所はソースから導く。後の適合モデルや候補存否で選ばない、未知 receiver の頭を一つ作らない。 |
| 構造 field | 型の `lookup`、同名 field の同一性・出現、著者の arg と field の呼出し型。 | §10.14.1 は既知構造の `StructuralBase.Ty.lookup` を実装済み。I-125 では元の宣言・literal の名前と実 field の証拠を導く必要。偽の field・別型・owner/span の借用は拒否。record の重複は §4 の規則を守り、companion 宣言の重複と同一視しない。 |
| `with:` の method | 名目の持ち主、companion の定義箇所、`our` /`my`、method 名、receiver/引数の形、明示本体、戻り、同名宣言。 | §02.1/2.2/2.5 と §04 の具体記述。既存 `MethodResolution.known` はこの lookup を入力にしているので、その引数を原本由来の証拠で覆う必要。同一 companion の重複検査は宣言検査。field と with の同名衝突の扱いを新しく決めない。 |
| 上段と下段の順 | 上段が空なら role へ。上段の候補を得た経路では role goal、K2 走査、role 辞書の配線を呼び出さない。 | §05/§06/I-125 §2。上段の型不一致を理由に role へ逃がさないため、発見と本体・応用型検査を分ける。上段由来の配線には元の field/member の箇所、持ち主、引数 span を残す。effect 段は範囲外。 |
| role の宣言と impl | `getRole2` の名前・出現、arity=2、method の名前、二つの head、`matchingSeat` の miss を含む二位置の visit、宣言にある `where` の arity・Paterson・参照、body/default/名付き output。 | in-scope の通常形を `MultiHeadWritten`、`WrittenVisit`、`RawWhereWritten`、`WrittenDecls635` で記述。今回 `role_seat_exact642` が `WrittenRoleSeat` と実 tape の role row・decl row 付き普通の二位置照合を両方向に結ぶ。役割間の候補をこれと同一視しない。 |
| role 段の空・非空と曖昧 | 同じ role の重複を identity で除き、複数の別 role をどう数えるか。eligible、未到達、候補名だけを別に保持。 | 問い1。既知 receiver の名だけの role と実 impl が当たった role は bytes から分けられる。確定前にどちらを選択述語にするか仮定しない。 |
| K2 と戻り | あくまで一つの goal 内では root、eligible な非変数位置の帰り、保存した where return が選出・曖昧より先。二位置とも不一致なし。 | 既存 `paired_k2_before_election_exact632` と `PairInspectsCycle`／`PairWhereReaches`。今回の混在例の「root 帰りなし、Visit のみ帰る」を実バイト確認。`role_head_return_exact642` は実 tape と独立な `PairInspectsCycle` が**同じ role row と宣言行**に属することを両方向に結ぶ（where return の新しい個別定理ではない）。role 間の曖昧と比較する順は問い2。fresh 主要グラフの生の位置と等しい部分を商にした位置の一致は別義務、I-125 全域では未証明。 |
| 投影と default | metadata guard と有効本体の来歴、既存の二位置を保った supplier への投影。空や偽の帰り・holder を発明しない。出力で候補を絞らない。 | 旧 `repairedFinal633` の支援範囲と `RawProjectionPhase`。新しい上段の branch は role producer の前置きを消さず、**その呼出し**には role による新しい投影を作らない。 |
| §10.23 と物理アンカー | 当該 role packet だけに、旧修正版の exact check、actual/decl span、role row、uniform 8-slot bijection と model equality。 | `written_and_physical_i127_holds640` が保つ未変更の結論。別 role の tape、差し替え owner、別ファイルの receipt は復元元と一致しない。上段を旧 B の仮の成功 packet に翻訳しない。 |

**次の固定**: 上段の source reader と role 候補選択の根拠が揃ったら、最初に exact byte ingress と全 guard の対応を書き、単一の新しい固定 Prop を別名で公開する。今回の `role_seat_exact642` と4個の観測補題は非固定の準備。実験の古い pooled election を仕様、あるいは「決め済み候補」を caller の前提として使わない。固定を行う周から I-125 の期限を数える。
