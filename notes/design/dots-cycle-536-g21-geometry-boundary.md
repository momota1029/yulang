# C536: 元入力を読み出せても、旧 signed 幾何には移せない

型付き source の供給と、帰り道の有無を判定できる観測グラフの供給を別にする。既存 C456 の shape コンパイラには旧 centered translator に無い unary covariant 分岐があるため、C535 の centered non-overlap を流用して signed 入口の未読を結論しない。ホストが本当に呼ぶ C456 を、宣言モードと arity で調べる。

C471 の `readDescription`、`readTermAt`、`graphOf` はそれぞれ別。前者が mixed の親を記述できない場合、旧実 hop は独立な `ReadStep.exactQuery` を満たせない。ローカル投影のコードをそのまま旧 planner の site に渡しても、旧 planner が成功したときに得る空の proper-key 列を safe と見なさない。実 raw 観測も同じ未対応の nominal なら旧 graph は unresolved。I-93 の対応には、元の raw/inline 位置・mode・全実 children に対応する別の有限観測グラフが要る。

新しい typed view は、宣言の元の各 ordinal の kind と、上下の両 endpoint から読んだ tagged argument だけを列にする。これは型 model が等しいから新しい raw 点を作る規則ではない。binder や unused の型・行を equality graph から消す提案でもない。proper visit として見る位置と、型の等しさを計算する全 children の区別を保つ。

次の一手: (i) 現存の raw row・inline path への観測関係を物理位置付きで作る、(ii) graph node ごとの constructor と順序付き children の忠実性を立て、旧 I-93 quotient 証明を適用する、(iii) その後に同一 roster の signed 回帰で検査する。既存候補優先や default-to-none は変更しない。無根拠な補完を採用すると意味論を変えるため、ここでは実装しない。
