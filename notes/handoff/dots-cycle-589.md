# C589 | 元 File の受理を、lower や checker に依存しない参照条件で完全に特徴づけた

I-111 案1 の固定 C570 は C588 で閉じている。この周では固定命題・旧 checker・
実行意味を変えず、監督側が元の source arm を照合できる定理と例を追加した。

## 結果

- **`original_file_gate_iff_written_file_reference`**: 任意の元 located File、
  statement ordinal、source report と wire について、既存 `checkOriginalFile588`
  が true なのと、元構文だけから書ける `WrittenFileReference` が成立するのは同値。
  右辺には lower、FullProblem、Packet、typed stage、checker、maker が出ない。
  元の SyntaxScope、実 CallAt、独立 Selects、BodyExact/ReadsMarks と、元順序の
  root/where-child 候補、元 raw 行の全番号、空 steps が必要。Scope や実呼出しは
  最初から caller に仮定しない。旧 A、旧 B の命題を書き換えていない。
- 独立な元 registry が役割・head・literal where・出力なしを定め、全 row を元順で
  一意に定める。そのため仮の独立 SourceContext を使う中間関係も、実 lower を
  仮定しなくてよい。元の roleName ごとの全候補順、問題上の role ID ごとの全候補順、
  そして実 wire の root/child ordinals を相互に照合した。
- **本当に追加が必要な条件は二つ**。旧 ReadsProblem は rawAddresses が範囲内である
  ことしか見ず、steps を読まない。元 seed では、raw 列だけ空にした wire と
  step 一つだけ足した wire がどちらも旧独立読取を満たすのにゲートは false。
  一方 receiver=0 は実 lower の旧 ReadsProblem から従う。先頭の receiver 左辺は
  4q+2、名前付き item は 4q+3、再帰 RHS は 4i+1 で、receiver の位置は一つ。
  元 raw equation 列と実 lower の列は長さだけでなく順序込みで一致する。
- 一つの元 File について正の受理 pair は全欄が一意。呼出し ordinal も一意だが、
  これは元の高々一呼出しの Scope の範囲内。旧 legacy/legacy は実 lower の
  FullProblem に `check_full_flat` を行う場合と同値、混合タグは常に false。
- 外から組み立てた低水準 Packet では、元 seed の物理 root occurrence を [] に
  変えても source arm 単体が true になる例がある。その Packet は SamePacket
  ではなく、public File lower から出ない。したがって裸の Packet を認証に使わない。
  これは旧 A の反例でも、File gate がその Packet を受け取るという主張でもない。

## 本物の例

- 元 `[seed::one].show_pack ()` と `[loop 0].keep ()` の両方で、元本文・元 span・
  元 root/child 候補と raw ordinal を手で読んだ証明書が参照条件をすべて満たすと
  Lean で示した。その証明書に実際の converse を適用して public gate の true を得た。
  seed は親 slot 2 / source 6、子 slot 0 / source 3、raw [0,1,2]。Keep は親 slot
  3 / source 8、子なし、raw [0,1]。先に gate を通して逆算した証明書ではない。
- seed の不選出石候補の文字列本文だけ "stone"→"rocks" とした別 File は、同じ pair を
  正当に受け入れる。選出された子本文だけ "seed"→"αβ"（文字数は違うが同じ UTF-8 4 バイト） とすると、新しい報告と同じ
  wire は true、元報告は false。両編集とも元 Scope 内に保つ。証明書は選出本文を
  結び付けるが、File 全体のバイト列に対する署名とは違う。
- 実行対照では元二例の true、裸 Packet の特定の true、raw 全省略・逆順・重複・
  余分 step・receiver/mark/occurrence/File 変更の 11 個の false、lower の五つの
  成否一致、および独立に手で読んだ二例と上記本文編集の 4 true/3 false を得た。

## 範囲

C570 案1 の空出力、一段 literal where、明示文字列の小文法。旧の正則求解→K2 の
順序は維持し、片方向 RHS に逆辺を作らず invariant/unused、未決定の K2 経路も変更
しない。Scope 外の Rust 全構文、任意の Rust 型付け、body の型付け、全 K2 診断、
一般の associated outputs、C561 の動的 trace、G20/G21 や signed の段は対象外。
現 integration の yu-syntax、spec §6 と §10 は C572/前周の pin と一致。
Rust パーサ/Yulang2/全体 Lake は今回再実行せず、full 検証の監督側合格は主張しない。


## 検証・公開

- Lean 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc。新規証明16、専用監査2を lean -j 1 --trust=0 -DwarningAsError=true で検査。51公理照会は propext / Classical.choice / Quot.sound のみ。穴・新規公理・native_decide なし。
- 公開基点 6a2d7c417898e9906599bbc002b730b9622be50e の正確な基底4,801 blobs、manifest 47ddb8be5dce0eb744feda878f90ea307ffff5d1333887c397c737decb374821。固定C570・S1/2/3・両 maker・実 File入口を含む上流14も別ルートで厳格に再コンパイル exit 0。公開分を取り直した両段の全18再生 exit 0、監査出力バイト一致。最初の再生は exit137、直列化して再生完了。論証を弱めていない。
- 監査 SHA-256 3260bb0756556dcc37fa41b1fd84bc1193d92789e683ceac209327c2bd1991bd と ad3c04eb23ab8fb1db70cfb24a4f7587e19a0e4af56d089adddce29840b7b13a。Rust、全体 Lake、監督側 verify-lean は未実行。
- C570 aa4f48d98a6b8bb03ccfb81e0ad5bca35bc3e5fc と C587 003b0281d8c2a14c64365550154facc566696756 は同一。統合 a42bcfac02c175e584ae0e18a448b766361a4755、最新 ACTIVE I-114 inbox 047f8bc41fc5cf813c5ddaa91494555e3b44cef9。中間 1f6ec906c8f02158f8f956fa8caff2fea614159a と 280cbde30a736778261a533dbd1f9ae6f64a203b。work/dots-main のみ。既存 Lean は集約 import16行の追加のみ。
- 開始 2026-12-02T17:26:50.209Z、封緘 2026-12-02T18:16:50.758Z（50.01分）。使用量枠は不明。両心拍と報告を含め24件。

- lean/Audit/Cycle589I111ExactFileReference.lean 5268935daa9a2e86e09de052897a75682f312f8b
- lean/Audit/Cycle589I111WrittenReference.lean 5e0013f0a5438f21cc5b5a76398d9cb79fbc05d2
- lean/Yulang.lean c87742db04157217a6ab051d68afd628b3862ea0
- lean/Yulang/GeneralDeclarativeI65I74SurfaceExactAcceptanceExamples589.lean e2772b72f1a239ad0dd309b71d083326d4d6c559
- lean/Yulang/GeneralDeclarativeI65I74SurfaceExactFileAcceptance589.lean 47ae1abc78651c29f1eb56fc13227418f2e7b8f7
- lean/Yulang/GeneralDeclarativeI65I74SurfaceFileIngress589.lean e516e2bd1be2213266dd589d13fba31a8c9bc5a9
- lean/Yulang/GeneralDeclarativeI65I74SurfaceIndependentMarks589.lean 8d4d3ff7a16c2710311b1e0f2c848f6e34167a1c
- lean/Yulang/GeneralDeclarativeI65I74SurfaceIndependentReport589.lean 0ffbb3c23e29b99d3a69cde60603b125727adb31
- lean/Yulang/GeneralDeclarativeI65I74SurfaceIndependentWire589.lean eac768fba1bee8e60e969a0f47f1f59ec20d183d
- lean/Yulang/GeneralDeclarativeI65I74SurfacePacketBoundary589.lean de076811e2f732e93affc2d1d91a9a406e64b48f
- lean/Yulang/GeneralDeclarativeI65I74SurfaceReceiverRow589.lean 4ad3aca260287cbbc254353026a1e050ec25aa0f
- lean/Yulang/GeneralDeclarativeI65I74SurfaceReferenceRegistry589.lean 88406534a990f00d869bd683e51ee5a9816b9267
- lean/Yulang/GeneralDeclarativeI65I74SurfaceReferenceTransport589.lean 68c283ff9e53bf4a1904c2d99cf3fab89078ce6a
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSingleCallBoundary589.lean bb754a5c14a842f7553bb43af53df3be9b6cdb9a
- lean/Yulang/GeneralDeclarativeI65I74SurfaceWrittenChild589.lean f35f9caac9784f29b9e0a3e374ac49b3791e424d
- lean/Yulang/GeneralDeclarativeI65I74SurfaceWrittenFileReference589.lean 986240c20b283ff61171354bd4fedc6c4f3b774c
- lean/Yulang/GeneralDeclarativeI65I74SurfaceWrittenLiteralBoundary589.lean d50ff8daf0af4225ea1f19f465192f0b9bcd60be
- lean/Yulang/GeneralDeclarativeI65I74SurfaceWrittenReferenceActual589.lean b79901358d7a183a6714cc1d52480c3c1b15eea2
- lean/Yulang/GeneralDeclarativeI65I74SurfaceWrittenRoster589.lean 4eb7db8ae02b7d3625ec7d135e29a549f6b2fbf6
- notes/design/dots-cycle-589-independent-file-acceptance.md 3b7e1357ff364e6438ae7c3cfbcd57ba54e09e9b
- notes/design/dots-cycle-589-written-reference.md 145ef579a7b53346f2772eb24118f605d07661ef
