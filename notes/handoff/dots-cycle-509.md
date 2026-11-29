# dots cycle 509: G07 の反例と、元の出力を書き込んだ後の意味

予定開始 2026-11-29 08:30 UTC。起動の到着は約 08:35 UTC。封印時刻 2026-11-29T09:20:00.002Z（予定開始から 50 分）。統合元 581cd039ab71f3b115d881c661076596a314e5c6、C508 作業先端 65a59ec18f818a97e08066bda32dcfd424773cd4。I-103、元の C443 G07 行、C508 の固定目標を再読した。固定 G07Goal の blob d634582d5954faf69236e14b1df1ea2c2b2734c2 は変更しない。SourceSupply507、以前の G04～G06、raw K2、既定解決の切替なし。

## 固定した目標を反証した

- **反例**: `frozen_G07Goal_is_false_without_original_target_retention509 : ¬ G07Goal`。独立の元の tape、実際に成立した record 残部と where 子、書込み順まで含む正しい selected 報告を一個作った。親の型付き atlas が関連型を int として元の target 89 に書く一方、未保持の同じ FullState では target 89 が str のモデルも本当に適合する。別の辞書イベントを選び直してもその元 atlas は int しか読ませない。親の実 arity は二つで、別の単一引数 endpoint leaf にも置き換えられない。既証明の SourceSupply507 を適用すると、元の completeness が受理を強制し、元の all-fit soundness はこのモデルで偽になる。単なる checker の未実装や、構文不受理ではない。
- 親の二番目の variant 引数で、すべての捕捉について本物の構造的 descent を証明した。別に、尾のみに出る binder をもつ単一 record の一般保守的検査では旧 GeneralNode を作れないことも証明した。この後者は C415 の減算特例に必要な別の証明入口であり、Yulang の不一致判定ではない。

## 二つの境界を分けて検証した

- **適用後に意味を読む案**: `after_the_original_ordered_writes_the_same_report_has_all_fit_meaning509`。任意の正しい元 selected 報告の元の木から、その同じ request・frame・ordinal・B6 RHS の保持行を親子順で得る。符号化すると報告の writes と厳密に同じ。元の ordinary・source ledger・実 where・raw 判定を変えずに追記した状態の全 FitsFull で、同じ報告に意味がある。全ての入力について適用後のモデル存在は主張しない。上の反例の twin では int のモデルが実際に残り、str のモデルだけは該当 target で不適合になる。
- **同じ状態での検査案**: 既存の保持行と報告の完全な write データ（元 occurrence、宣言と出力の ordinal、target、元 body、各 capture の三座標を含む型付き RHS）を比較する。まず任意の型付き RHS、値／行の引数、引数列に対し符号化から actual の意味が厳密に再現できることを証明。現状態に実在する一致行だけで元の same-fit 辞書を示した。元の候補表から子を期待される実需給と順序で読み、元の選択 frame の捕捉で値と where を照合する。元の合計 3 本の Nat 字列で読める。`exact_three_nat_lists_suffice_for_every_catalogued_retained_report509` と `accepted_flat_retained_reports_are_sound_in_the_same_state509` はこの独立な表と保持がある範囲の完全性と健全性。一般の元イベント表そのものを発見したとはしない。旧 flat の結果、跨ぎの false、raw K2 の優先はそのまま。
- **実データの回帰**: 証拠のない旧状態では同状態用の検査は通らず、元の一行を入れた twin では字列も報告も変更せず通る。誤った output target・occurrence・ordinal、欠けた子・過剰な子・別 demand、書込みの削除／追加、余った visit データ、値と選択の違う証拠、raw 優先を照合した。

- **適用前の proposal を実行できる**: `old_nat_fields_can_exactly_propose_unretained_original_writes509` は、実イベント表を所与とした元の報告から、適用前に正しい順序付き行を提案することと、独立した元判断との iff。元の状態は更新しない。`a_successful_flat_proposal_means_the_same_report_in_every_postwrite_fit509` と `a_prewrite_proposal_can_be_replayed_as_the_same_report_after_its_writes509` は、それを実際に適用した後なら意味と再生が得られることを示す。元の str モデルの健全性を誤って結論しない。提案は不正 target・子の省略を通さない。
- **出力は別に読める**: `original_ordered_outputs_all_read_back_from_that_frame509` は任意の実 frame、検証済み宣言、元 atlas の各出力について、body lookup・元 request/ordinal・元 slot での原 RHS の代入から元の出力列を読み直せると証明する。候補と frame が検証されていれば、個別の event output は先に与えなくてよい。実親の int と実子の空出力をその方式で組み立て、三つの Nat 列の提案を通した。表の元の候補スキャンと frame の生成は依然として別。

## 仕様との照合・次

C443 の G07 行と旧 C415 の閉じた残部、spec/06-roles.md §6.3 を照合。Yulang2 の work/dots-audit x-oracle X3/X4 はこの元の record-head／open-tail の型構文の完全な実機比較を提供しない。今回 Rust や新しい runtime テストは行っていない。仕様や既定の解決は変えていない。

質問は [G07 の selected はどの時点で意味づけるか](../questions/2026-11-29-c509-g07-target-epoch.md) の一件。元の命題が偽なので、まず報告には元の write を残し、全モデルの意味はその行を適用した後に読む方式を勧める。同一状態に意味を求めるなら、元の target retention を独立に要求する。未対応を言語の拒否としない。次は (1) 実 source の役割・候補スキャンと、正真正銘の selected frame の産出を現在の guarded catalogue に連結する、(2) 実状態の反映境界を選んだ後に独立した entry を統合する、(3) 固定の保守的 proof interface と C415 の減算後の下降を整理する。いずれも C508 の命題を書き換えるのでなく、意味の選択を明示した別の定理を使う。

## 検証と公開

- 反例: `9ed2fec3b2850eb572c540fa5e270133df1ce2d3`
- 適用後の保持と twin: `af232e1389f4ffa50e2551204e261a52dcb588ae`
- 既存の保持行の照合: `28bf43e968310be1b1cd76e311fad6501d36735d`
- 実 frame と ordered where 木の再生: `dc584bf25574ba5a7be62f778601f1576d22a43c`
- 三つの Nat 列: `53c1e8f6823a95179cfffbbd601faf826015e795`
- 適用前の書込み提案: `95422897b9963e52f7a0c0272fd9f3feed11a007`
- 元の frame から出力を再読: `8694a98a70188e213f6e74451e5babcbc88925a9`
- 新規 32 production モジュール、7 独立監査、7 設計、1 質問。傘の import 32 行は追記のみ。削除なし、既存 Lean の宣言変更なし。公開ファイルと読み戻した GitHub blob は全 49 パスで一致（報告追加前）。
- Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc) で新規対象の局所ビルドと独立監査を `--trust=0 -DwarningAsError=true` で実行し、103 宣言は標準 3 公理のみ。他の Audit を import するものはない。
- 7 公開区分すべての Lean/Audit を、GitHub と SHA が一致するバイトから同条件で再実行。全て終了 0。
- 全新規 import の集約確認は終了 0。focused `lake build --wfail` は 7 監査対象・8 jobs・終了 0。
- 全体の Lake / verify-lean.sh、Rust、CI は実行していない。使用量は不明。work/dots-main にのみ非 force・expected head で公開した。旧統合先へは書いていない。
