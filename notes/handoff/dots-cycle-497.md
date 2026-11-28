# cycle 497: open-record の元 where を候補列と実座標から直接検査

今回閉じた G の行: なし。I-100 のもと、G06 の一引数・literal Int field・同じ role への単一 where の範囲。道具: ChatGPT（作業モデル名不明）、Lean 4.35.0、Lake、GitHub。Yulang 作業の委譲なし。C496 の完了報告、仕様 §4.3、§6.3、§10.25–28 を照合。G04Entry、G05、G07 の一般 closed residual は変更なし。

## 達成したこと

- 任意の元 FullProblem で、元 declaration の可視 index／著者 ordinal、実 Int 名、tail binder、clause ID を候補の実 head と唯一の clause から正確に回収する。元の一引数の lower・center・upper の各 slot の実 origin から同ラベルの全組を探し、ordinary 行と本物の bounds を検査する。物理位置が異なれば同内容でも残す。存在しない原点・行・捕捉は作らない。
- 真の raw 根 K2 は未使用行も含む元グラフから最初に判定し、表の付着の不正や個別候補の保留では隠れない。以後、独立に渡された表の物理付着に相対し、三位置の可読／保留と実中心の陽性型不一致を別に読む。陽性型不一致は実際の可視式・alias と正しく整形した型 head を要求し、型引数数が誤った raw タグだけでは通らない。候補範囲外や証拠不足を不一致とはしない。
- source と可視 alias を共通で準備する一覧は、任意の問題と表で基準の一覧と順序・重複まで等しい。指定された外部の一件は、実 origin 三位置（または一つの実中心と backing 式）と実 roster index を直接読み、元 clause、発生位置、上下中央名、状態を照合できる。全候補列や origin の全三つ組は走査しない。任意の入力・表・報告で一覧版と direct 版の Bool が等しい。速度や一般 solver の完成は主張しない。
- 受理した可読／保留は同じ実候補の head と元 authored frame を保ち、任意の適合モデルで三位置と where capture の意味を示す。陽性不一致は他ではなくその宣言だけの head を全適合モデルで排除する。同じ候補の可読／保留と陽性不一致は適合モデルがあれば共存しない。報告の物理 index が同じなら適合仮定なしに同じ wire。物理位置が違っても適合モデルがあれば、同じ候補の論理的 where 座標と状態は同じ。
- 同一 raw State に付着した二表について、usable rows が同じ集合なら表現、順、重複にかかわらず direct wire の Bool は同じ。根拠が増えたとき、陽性不一致は同じ証拠で残る。適合 state の可読は維持され、保留は同じ報告か同じ場所の可読にのみ変わる。可読化には実下端の新しい constructor 行か実 alias が要る。release authority 自体は作らない。
- 旧 C414 の OpenVerified から実可視 index 0 と元 ordinal・実 origin を回収し、独立の Int 根拠があれば旧 pending と新 direct delayed が両方成立。ready に偽装できない。元根 K2 は従来どおり書込みなし拒否。

## 主な宣言と対照

- decode_original_tail_exact497、original_where_span_reader_is_exact497、original_span_indexed_read_is_exact497: 元候補・元物理三位置の完全かつ正確な読み取り。
- original_inventory_checked_cell_has_two_exact_receipt_families497、factored_original_where_inventory_is_exact_for_every_packet497、exact_original_where_wire_iff_independent_meaning497、direct_original_where_check_iff_independent_meaning497、direct_and_exhaustive_original_where_checkers_agree_on_every_packet497: 全入力での独立な意味、一覧、指定位置の一致。
- accepted_direct_availability_retains_its_source_frame_and_every_fitting_model497、accepted_direct_typed_mismatch_refutes_its_own_authored_head497、actual_direct_local_read_and_mismatch_cannot_share_a_fitting_cell497、two_accepted_availability_wires_at_one_fitting_cell_have_the_same_where_state497: 同じ state／候補の意味・排他性。
- the_same_visible_rows_accept_the_same_exact_original_wires497、availability_wire_transport_never_changes_the_original_digest497、legacy_x4_produces_a_direct_delayed_wire_at_the_actual_index497: 表の可視性変化と旧 X4。
- 実可視 0/2、元 ordinal 1/3、clause 66/71、子の元発生 [61,89,0]、下端・中心・上端 [2,5,8]。実 owner 77 の release だけが同じ場所の保留を可読にする。実 pair／str の陽性、誤 arity の陰性、raw K2 対不正な表、実 X4 の可視 0／元 ordinal 1／元 origin 1 を対照。適合する同内容の八物理三つ組は一つの入力へ戻り、不適合の異なる native payload は両方を物理証拠として保持してもどちらも選ばない。

## 残り

任意の open head、複数 where、全候補からの選出、辞書と実 child 発行は未完。一般の型商／inline K2 や G07 の残余も範囲外。先に独立選出済みの親を要求する selected_native_root_runs_exact_where_body と OriginalWhereBinder395.child_position の既存入口を確認し、今回の元 frame から必要な authority／捕捉を分ける。可読は発行許可ではなく、子が実際に要求されたときのその子自身の K2 は別。新しい仕様決定・質問ノート・Yulang2 実機再実行なし。

## 検証と公開

- authority dc51fb0613f5df358f1ff4cc86a39dff22981a8b、standing 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-100 5dbffec4b4d8b9b6664230cb5f7773b9b9d71301。作業開始時の前周 fce623b3df4738fb940a56168d01f6c81457137e。変更先は `work/dots-main` のみ。
- 新規 59 ファイル（Lean production 補助 26〔独立 Audit 用共通 fixture 1本を含む〕、専用 Audit 20、設計 13）、別途この報告を追加。umbrella は import の追記のみ、心拍以外の過去資料・凍結 Audit.lean／README.md・spec・旧実装は維持。
- Lean 4.35.0 `--trust=0 -DwarningAsError=true` で A–L 各終了 0。公開の固定 commit から同一 Git blob を取得して再実行し、ローカルとログの SHA-256 が一致。専用監査 122 件（無公理 3、他は Lean 標準のみ）、新 Audit の `Yulang.*` 以外の import 0、旧 Audit への推移依存 0、禁止構成 0。
  - 公開 a403c11ac1e84f362fdbab379ba7ee8edc73c285。
    - A：監査 20、strict 293ad4f97b840d5ef846fa8ad2f293d1b90698a96ae58b89bc0b5976537a4ffa。
    - B：監査 11、strict 9508fafc47847bef1bb16fa34987aafc5bee5b3c2ea62aae030ec0eb3933478a。
    - C：監査 14、strict 7fe078e6215fe89818b26b18fa895ceab45becaa8acd92cfc5f1f945b02426d5。
    - D：監査 18、strict ec92ad13c87d88b8bb729bbe734ab840ae9d8d470d6d4c6782ae48a284bdd7e5。
  - 公開 ef6f60d55ef07ad0360a515d4b535dd3c05601b8。
    - E：監査 10、strict 06c26716b58e71798b808bb388fbc89e964d224a3ae6d96fa5f0b36e121e8a6b。
    - F：監査 9、strict 9b28469cf734faca0420293680c9c7a6c3af7785ed862109c6b3d8eb8215ed32。
    - G：監査 11、strict 7489910e86f07e631d1686198430d119df77f92ca917313fe143dec42c7b1ef9。
    - H：監査 12、strict 5ef8600468c5f55e6538528fcda6abf9721a8b9cb587ddd7d80810a2dbb34862。
  - 公開 5031d0c109da103551e6f9e3a5a64f62655b1fff。
    - I：監査 4、strict ba7d15059a6c3a38c6103a2f1e56ff385da17bade00eae71faf980cb886028dc。
    - J：監査 5、strict b49b18bc99e408847eb5bf53227c26307e7ed25731c24e48838c617b579e9968。
    - K：監査 5、strict ba3308a8bdc71dea87945fd1901ea908ba4f241e3cfd42cc2adbbd15dcd60e1f。
    - L：監査 3、strict ef5c68fb6c975037b6cfd9ccb72d696d4f3efb2316c6f3954e0e862d66cb732f。
- 固定取得版の小規模 Lake 監査ターゲット 20 本を単独で `lake build --wfail <Audit module>`、各終了 0（各 2 jobs）。初期の並列起動でキャッシュ読取りに失敗した分を単独対象で再検査。新規モジュール集合だけの集約 import 厳格監査 6 件、SHA-256 37c00f64bf64e89f7eb80bee54a17e6262937e0da24466f3a5a951af36ebb757。
- 実行 smoke 9 ケースはすべて true（一覧版との対照 5、指定位置のみで元 origin を 8〜64 組にした 4）、ローカルと固定取得版で一致、SHA-256 d14e914bd308f38a3fff90b3d0ee848a3cb7ed56d6982f89167cd198dcf3395c。旧 C414／C492／C494–496 独立・回帰 9 ファイル、名前付き 58 件、同じ strict で終了 0、SHA-256 a19d0afd688fd7f9d4d321cb5b6b6d7cc7e8c1f5ea38b599ee64ef0b890be834。
- 直接・間接のソース依存 4609 件 Git blob 一致、missing / unknown 0、SHA-256 ec8fa0ec0cfa43a76dcd836ef5b6878157ad99267039e4e97fd3f99f2e008504。全体の lake build と tools/verify-lean.sh は監督役に残した（未実行）。
- 削除明細: 0 ファイル・0 宣言。authority Lean 10,732 ソースの exact reverse census で、I-100 の18候補すべてに production と専用 Audit の直接 import が残る（SHA-256 9b00fe1973e5c52299cde530ecb236189261c73aae2744400d8d7685b42d47e1）。
- 検証完了後に作業環境が切断され、確定済みの公開・検証データを用いて報告を作り直した。検証結果の再実行・追加は主張しない。
- 開始 2026-11-28T20:35:02.974Z、canonical report の生成 2026-11-28T21:26:12.189Z、経過 51 分。使用量の枠は不明。
