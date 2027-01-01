# 定義ごとの型の構成と計算量

リポジトリのルートから次を実行する。時間計測は含まない。基準 b634615622 の一時アーカイブで
[既存の観測](../../2027-01-01-inference-strategy/SURVEY.md)に構造の分類を加える。
[観測結果](report.txt)は 43 入力を一つのプロセスで検査した集計である。

```bash
D=notes/verification/2027-01-01-direct-signatures/profile
bash "$D/run.sh" > census.txt
```

- C は solve_component の試行、success はスキームを公開する試行、Q はその中の定義数。
  入れ子の処理は最も内側の成分に帰属させ、外側が失敗しても内側の成功は数える。
  型の分類は単独の定義を対象とし、複数定義は mutual に数える。
- P は値ポート発行、R は行の発行、I はスキームの具体化、B は solve_body、S は solve、
  K は check_bounds、N は snapshot、Y は旧 symbolic_body の採用。Ksize は検査時のポート数の和。
- first と repeat は入力内で先頭メンバーの構文ノードを識別する。node-first と node-repeat は
  43 本で実際の構文ノードの組を、root-first と root-repeat は根の全文と各メンバーの範囲を使う。
  同じ構文を読んでも環境、選択、要求が同じとは限らない。
- scalar は一つ以上の入力が全て Ty::Input で戻り値が Ty::Output のもの。
  row_free は全ての行が opening_program::plain、pure はさらに名前付き入力を除く。
  clean は具体化を妨げる Scheme の 21 項目を除く。診断と数値表現の配送は含み得る。
  fixed は全入力に上限があり戻り値に入力変数を含まない場合。layout は Relation の置換条件。
- structure は List、Product、Enum、Packed のいずれかを含むもの。structure.clean.first_order は
  clean に加えて行、名前付き入力、入れ子の関数、Union、Packed、Top を制限する。
  list_product はさらに Enum を除く。分類は重複する。該当なしの行は省略する。
- bare は非局所、引数の数が一致、各引数が単純な名前、再帰・明示署名・戻り注釈・受け手・
  節・局所ループ・キャスト・エディタの選択なし。relaxed は引数の単純な名前という条件を外す。
  解いた後の分類だけで元の判定を安全に省略できるとは言えない。
