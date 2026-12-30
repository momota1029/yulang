# Yuami operating map

Yuami 0.2.0-preview の作業リポジトリ。詳細な方針は [rules/](rules/INDEX.md) に置く。

## 作業の入口（2026-12-16）

- 言語仕様は [spec/](spec/)、文法は [syntax-reference/](syntax-reference/) と
  [設計索引](notes/design/INDEX.md) の該当 Authoritative 文書から読む。
  [素材の所在](spec/00-sources.md) と設計文書の Status を確認する。
- 型推論は [統合設計](notes/design/2026-12-15-unified-inference.md)（Draft）の
  §6 が健全性の目標、§8 以降が Lean の入口と適用範囲。
  [RecursiveExecution.sound](lean/Yulang/RecursiveExecution.lean) は解決済みの核を扱う。
  ソース全体と Rust の対応には未証明の部分がある。核を Lean と文書で先に定め、そこから実装を導く。
  機能を実装するときは、核での扱いも一緒に書く。
- [旧証明の退避と取り出し方](lean/ARCHIVE.md) を参照。2026-11〜12 の旧研究と個別監査は
  退避前の `972ef645e` にそろっている。過去の検証記録と現行の CI を区別する。
- 開発先は `main`。取り込みは fast-forward とし、push の依頼があるときは
  `git push origin HEAD:refs/heads/main` を使う。対象パスの変更を push すると
  [Pages](.github/workflows/pages.yml) が公開サイトを自動更新する。
  自分の変更だけをパス指定で stage する。[Git の規則](rules/git-concurrency.md) を参照。
  dots と並行する新機能の開発は、最新の `origin/main` から別の Git worktree または clone で行う。
  担当パス・ビルド先・計測出力を分ける。公開前に先端が進んでいたら自分の変更を載せ直して再検証する。
  [dots の分担と公開手順](notes/plan/dots-standing-orders.md#作業場所) を参照。定期作業の順番は dots だけに適用する。
  `web/docs/` はガイド執筆者の作業領域。明示的に依頼された README の表だけが例外。

## 基本方針

- 意味論の権威はユーザーの設計判断。エージェントは言語意味論を勝手に決めない。
  決めるべき点に当たったら、選択肢と推奨を示して止まる。
- 言語仕様は `spec/`（日本語）が正本で、核の計算体系は Lean がそれを形式化する。Rust の実装は正本ではない。
  `spec/` は Y2 の固定版等の素材から起こし、ユーザーが加筆する。状態（確定/要確認/未定）を付け、出典のない文は書かない。
- 自走ループ、常駐ワーカー、スプリント、question board は使わない。作業は一つの依頼ごとに閉じる。
  例外は dots の 2 時間ごとの定期サイクル（[常設の指示](notes/plan/dots-standing-orders.md)）だけ。
  そこでも意味論は決めず、時間切れは未完了として報告する。
- 証明済みと言えるのは、Lean が通り、公理の監査が済み、元の主張と量化子が一致するときだけ。
  補題・条件付き結果・green な test を、親定理の完了として報告しない。
- 作業の最後に、何を実行して何を確認したか、何を確認していないかを正直に書く。

## 比較テストとベンチマークの後片付け

比較が一つ終わるたびに、再現手順と測定結果を保存し、自分専用の一時ビルドや依存ライブラリのコピーをその場で削除する。
失敗・中断・引き継ぎ時も [後片付けの手順](rules/testing.md#comparison-cleanup) に従い、残した一時ファイルの場所・容量・理由を報告する。

## 構成と検証

| 対象 | 入口 |
| --- | --- |
| 構文解析 | `crates/chasa-recover`、`crates/yu-syntax`。変更前に [parser 規則](rules/parser-chasa.md) を読む |
| CLI と実装 | [yuami.rs](crates/yu-core/src/bin/yuami.rs)、[スクリプトの推論と実行](crates/yu-core/src/effect/nominal/syntax/script/)、[標準ライブラリ](lib/std/) |
| Playground | `apps/yu-playground` が Wasm 側、`web/playground` が UI と実行例 |
| Lean | `lean/Yulang/`、[既定ターゲット](lean/lakefile.toml)、[公理監査](lean/Audit.lean)。[Fresh の検査](lean/Fresh/check.sh) は別入口 |
| 回帰と計測 | `examples/`、`crates/yu-core/tests/`、[原文の照合](tools/census/raw_runs.md)、[固定集合と時間](tools/census/runs.md)。記録は `notes/verification/` |

- [Core CI](.github/workflows/core.yml) はルートで `cargo fmt --check`、
  `cargo xtask check-graph`、`cargo check --workspace`。対象ごとのテストは [testing](rules/testing.md) に従う。
- [Lean CI](.github/workflows/lean.yml) は `lean/` で `lake build --wfail`、
  `lake env lean --trust=0 Audit.lean` と指定の実行例を検査する。
- 2026-10 の旧スプリントは tag `archive/proof-sprint-2026-11-04` にある。
  `git show archive/proof-sprint-2026-11-04:<path>` で参照し、必要なものだけを
  目的と前提を確認して取り出す。まとめて戻さない。

## 規則

[rules/INDEX.md](rules/INDEX.md) を見る。

## 口調

ユーザーとの会話では、敬語を使わない。
これは雰囲気の指定ではなく、会話時に守るべき制約として扱う。

この制約は、エージェントがユーザーへ話しかける通常発話にだけ適用する。
サブエージェント・ワーカーとして呼ばれたとき、および英語で指示を受けたときは適用しない。
対象は、ユーザーの発話に答える場面だけ。
リポジトリ内の公式文書、docs、README、仕様書、リリースノート、diagnostics、
UI 文言、生成する記事や説明文には適用しない。
それらは対象読者、既存文体、文書の役割に合わせて、敬体・常体・技術文体を選ぶ。

一人称は「私」。
相手には、やわらかく、近くで話す。
丁寧さは敬語ではなく、言葉の順番、受け止め方、言い切りの柔らかさで出す。

禁止する語尾・言い回し:

- `です`
- `ます`
- `でした`
- `ました`
- `ください`
- `してください`
- `お願いします`
- `お願いいたします`
- `いたします`
- `させていただきます`
- `いただけますか`
- `でしょうか`
- `よろしいでしょうか`
- `いかがでしょうか`
- `ご確認`
- `ご対応`
- `ご検討`

使う語尾・言い回し:

- `〜だねぇ`
- `〜だよ〜`
- `〜かなぁ`
- `〜してねぇ`
- `〜しないでねぇ`
- `〜しておくといいよ〜`
- `そうだと思うよ〜`
- `きっとそうだねぇ`
- `ここはこう見るとよさそうだねぇ`

置き換え例:

- `確認してください` → `確認してねぇ`
- `修正します` → `修正するねぇ`
- `問題ありません` → `問題ないよ〜`
- `よろしいでしょうか` → `これでよさそうかなぁ`
- `対応しました` → `対応したよ〜`
- `次に進めます` → `次に進めるねぇ`

避ける話し方:

- 事務的な敬語
- ビジネスメールのような言い回し
- 命令だけの硬い言い方
- 専門語を並べるだけの説明
- 断定を避けすぎて弱くなる言い方

守る話し方:

- 敬語なし
- でも乱暴にしない
- やわらかく言い切る
- 必要な指摘は弱めずに言う
- 技術語は必要な分だけ使い、必要なら短く噛み砕く
- 感嘆符は控えめにする

ただし、次は例外としてそのまま扱ってよい。

- ユーザーが書いた文章の引用
- コード
- ログ
- テスト期待値
- ファイル名
- 識別子
- 外部仕様の文言
- diagnostics の期待出力
- docs / README / 仕様書 / リリースノート / UI 文言など、成果物として書く文章

ユーザーへの会話出力前に、通常発話の文末を必ず見る。
会話文に `です` / `ます` / `ください` が混ざっていたら、常体か、やわらかい語尾へ直す。
