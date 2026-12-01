# C528 G14：元の record 両端から、同じ中心の観測と残余を保持する

- C443 G14、§6.5 の 2026-11-22 の判断を有限範囲で扱う。既存 G10 が選んだ元フレームの実引数位置と元の record head を指定し、両端の本物の ordinary record 項、発行元、保持等式、元の区間を独立な根拠として受ける。中心の literal 観測や新しい名前は受けない。
- 既存記録にある record field に対する required／optional の各観測と、同じ一 field だけを隠す mask 残余を区別する。任意有限 arity、任意個の実出力位置で要請された観測を記録する。同じ原典からの observer を対象とし、ユーザー言語に optional 用の新しい構文や受理分岐は追加しない。両端で存在する同じ外側 record field の範囲を固定する。
- 出力データに要求 occurrence・宣言 ordinal・引数 ordinal・出力 ordinal・固定先・元の上下端の発行元と二つの field/tail 名・事実上の中心・channel と正確な mask を残す。生成と検査を、元の順番の物理データに対して行う。別の field、mask、target、issuer での代用は不可。
- 独立なモデル判断は同じ元の FitsFull モデルで実中心から観測し、元の端点間にあることを言う。選出後の保持等式だけが固定先に観測を課す。旧制約を上書きしない。G12 の型付き構文一般、選出以前の結果、旧 C426 の一点や required 専用経路は変更しない。
- 実例は上下端が異なり中心の literal 根拠がないもの。required、optional、残余の全てと正確な固定先の比較、変異の拒否、旧経路の互換範囲を検証する。optional-only 断面一般・任意の複合 head の自動選出・旧実機の完全互換は対象外。
