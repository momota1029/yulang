# dots cycle 534: G20 の二つの元端点を、三段の実 nominal head まで追う

## 結論と範囲

C443 G20 の **別々の元端点を読む既存の unary nominal 部分**を進めた。C440 の任意長の使用中 prefix ですでに示された比較を再証明したとは数えない。最新 spec §6.5 は cast の節なので、C443 の旧参照を根拠に cast と名付き端点を同一視せず、現行の宣言モード読みと C440 の既存規則だけを使った。既存の型検査器や raw 判定の規則は変更していない。

- `G20NativeEndpointGoal534`：任意の同一 State、元の要求と宣言、物理端点の読みに対して、固定の outer invariant、既存の有限 used prefix と現行モード表、一致する二つの元の native syntax、四つの正確な ordinary 行番号を仮定する。入力にした元端点の意味がすべての適合モデルで保持され、そのモデル上で既存の型つき比較が成立する。中心の native syntax を作らない。
- 左右の端点を一つの元 slot に潰さず、要求番号、宣言番号、元の上下 origin 番号、発行元を照合する。四つの `a≤b, a≤d, c≤b, c≤d` はそれぞれ指定した元の行を照合する。単独窓二つが適合しても、片方ずつの交差条件を落とすと比較が成立しない実モデルがある。逆に四つの交差があっても、二つの下端が同じ exact 値束縛を共有するとは限らない。
- `old_raw_unary_visits_are_exactly_the_certified_stems`：実 shape 行と raw で競合する全子の独立な照合が揃えば、任意有限長の unary nominal 観測はその元の stem だけを訪れる。末尾の変数は観測しない。全 stem で既存の exact escape が通れば、旧 pattern K2 は起きない。これは外側の K2 を消す規則ではない。宣言の unused は inherited に入っても unused のままで、対応する payload の比較義務を生まない。

## 実例と対照

- コンパイル済みの宣言表で外側 invariant 21、中段 covariant 20、内側 contravariant 42 を読み、元の両端点 slot 1 / 2 に別々に保存するよう実例を作った。期待パターンは三段。内側の左右は (31,32) と (33,34) で、四つの原行を照合する。最後の正確な共通束縛が必要とする対応端点の等価性は、比較だけから出したことにせず、元の制約に別途入れた。
- 普通の raw 行で下側 1→11→12、上側 2→21→22 の三段を実際に訪れる。両経路の六つの実 stem に旧 exact escape を与え、同じ State に適合モデルがあり中心 3 の native syntax がないことを確認した。別の raw 列や中心を後から選んだ証明ではない。
- この実例の可視候補が本当にただ一つで、既存の完全な元候補テープが未確定候補を持たないことを確認。そのテープから、元の宣言を選び、元の binder を読む旧 source trace を導いた。where 子、追加要求、書込みのない実例に限る。正しい固定結果は受理され、左右の入替、どちらかの交差の欠落、曖昧さへのすり替え、出現元番号の偽造は通らない。失敗した証拠を候補の不適合や K2 診断には転用しない。

## 残り

任意の宣言集合で新しい証拠（多引数・row 引数・合成 pattern・任意の実 raw visit・G10 signed gate）を自動生成する主張ではない。旧候補一つの実 report と、一般に十分な条件を仮定する読み取り・比較定理を区別した。旧 C440 の入口も変更していない。次は G21 の実 kind 位置（row と値が混在する元引数）に進む候補。X14 の Float source、X17 の function simplifier、全片の solver 完全性・停止性は未主張。質問なし。使用量の枠は不明。

## 検証と公開

- 開始 2026-11-30T09:31:55.344Z。integration ae2aa3d64d3acc662ac07ba802a46395e0327e5c、開始時 work/dots-main c3ce8946929b88dabe6fa9879145fd2144b9fb5f、standing 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-106 inbox 2a9987042f07809d3b73e4388cfa4b2bd36c24b4。
- 開始と10分ごとの確認: 0 分 ca99a0e51221c05952bec27facd5b1e9c12dfc51 / 10 分 3da084386e52525216503a8229226d87fd39db30 / 20 分 42044cc0e20fbf506113659a97bffa8495dadfbc / 30 分 572e4189816ba54a7e9221a21560c6e00ab6a608 / 40 分 897119ba9ac78095ea2440aeeaeed21e70312829 / 50 分 059bbb4f42296a6eca5f0738dc3de7a890f11d24。
- 保護 98 blob を読み戻して不変を確認。追加対象と既存の import 追記・心拍以外の差分なし。開始枝に直接依存 5 件が存在することも確認。
- Lean 4.35.0。GitHub から読み戻した新規 10 モジュール、専用監査 6 本を、同一バイト列から別出力先に依存順で再コンパイル。厳格な集約と focused lake build --wfail は終了 0（7 jobs）。40 公理照会は標準公理のみ。
- 旧 C440 の実入口と深さの二本を元の blob のまま再監査し、全 2 本が終了 0。13 照会。Cycle440I74NestedInvariantEndToEnd ac1c2b5ce72b0fbe455e42fd31bd36018c7fc072 (8) / Cycle440I74NestedInvariantDepth afc229992dbe3174029993f9ee0af98b5534d045 (5)。

### 中間公開

- crossing-semantics: 572370d81af1bb5184c4922c04ac97c46bb97ce1
- raw-visits-and-unused: b8483b5f4706b250584f9d0124f8bb2852066f6e
- original-endpoint-and-row-tapes: d683f7098b0110f8c11ac194b3a54a92ea912462
- three-native-stems: cecd7dc0e4089fd8cd647196dc7f11564822f15d
- two-actual-raw-paths: c9b9974b29677a2db7a87b095d9c7f7a94d125f4
- original-signed-scoped-report: f913b86f349a50018fffb39fed67e1d37d7a00f7

### 追加ファイル

- lean/Yulang/GeneralDeclarativeI65I74G20CrossingSeparation534.lean
- lean/Audit/Cycle534G20CrossingSeparation.lean
- notes/design/dots-cycle-534-g20-two-original-endpoints.md
- lean/Yulang/GeneralDeclarativeI65I74G20RawUnaryVisits534.lean
- lean/Yulang/GeneralDeclarativeI65I74G20UnusedParameter534.lean
- lean/Audit/Cycle534G20ModeAndRawVisits.lean
- lean/Yulang/GeneralDeclarativeI65I74G20EndpointTape534.lean
- lean/Yulang/GeneralDeclarativeI65I74G20ExactCrossingRows534.lean
- lean/Yulang/GeneralDeclarativeI65I74G20NativeReadGoal534.lean
- lean/Audit/Cycle534G20EndpointTape.lean
- lean/Yulang/GeneralDeclarativeI65I74G20ActualThree534.lean
- lean/Audit/Cycle534G20ActualThree.lean
- lean/Yulang/GeneralDeclarativeI65I74G20ActualRawThree534.lean
- lean/Audit/Cycle534G20ActualRawThree.lean
- lean/Yulang/GeneralDeclarativeI65I74G20ActualCandidate534.lean
- lean/Yulang/GeneralDeclarativeI65I74G20ActualReport534.lean
- lean/Audit/Cycle534G20ActualSelectedReport.lean
