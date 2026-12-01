# I-109 段 3（固定周）: 元の source ledger の生産

状態: 固定する命題の設計。既存の意味規則は変更しない。

元の FullProblem と、元 root か実 where の要求を固定する。focus は要求だけを変え、旧 raw snapshot と retained state を変えない。その要求の有限ステージとして、dispatch 前に記録された (1) authored equation と元の raw ordinal、(2) 実出力行と元の issuer/宣言/出力 ordinal および old owner key、(3) その同じ issuer に対する独立完了印と実 native grant、(4) 元 frame の open-where 位置、(5) authored read の元の選択列を使う。旧原票が真の入力であることは上流の境界であり、等しい raw 行から著者や完了・grant を逆算しない。

ledger、Table、PriorPhase、TypedInput、受理済み wire、完成した dispatcher report を入力にしない。普通行の出所は元の AuthoredOutput393 の書込み、native 行の出所は同じ現行 snapshot の元 origin と route。完了印には C405 の具体的な元選出演繹を要求し、以前の producer の元 frame に結びつける。ただの Bool・行の配置・同じ target は完了ではない。実行前段で既に記録された承認と出所は利用するが、現在の native grant の有無から別の ordinary owner を推定しない。where の候補を再選出せず、記録した frame と座標を既存の読取り器に渡す。

出力は一つの focused ledger と、その ledger と実入力イベントに結びつく prior。raw ordinal が消える既存 Table の傍らでは、元の二重 ordinal の read と native の完全な association を prior に保持する。候補・where は報告を使わず元 frame の位置を復元する。既存 Table の各座席は元 tape の同じ座席に対応する。Table の行値だけから raw ordinal や issuer を推定し直さない。既存 SourceAuthority507、SourceCertificates507、SourceModelSound507 と I-103 の guard をその一つの ledger で要求する。正の衝突を出さないことから、新しい保留・選択・拒否を作らない。

対象は上流がこの有限原票を保持し、完了印を既存の C405 の実 source rule で裏づけられる断片のみ。任意の旧状態から原票、未記録の選出、producer の完了、静的情報から grant を再構成する命題ではない。G07 の別欄、G08 の全カタログ、G03b の相変化を含めない。固定周は宣言の型検査まで、証明も公理化もしない。
