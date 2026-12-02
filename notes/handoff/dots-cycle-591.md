# C591 | 選出報告を元ソースの実 UTF-8 バイトに結ぶ

I-114 ACTIVE。対象は I-111 案1の既存 Scope に収まる、出力なし・一段 where
の表面断片だけ。C589 の元 File 受理条件も C590 の正則求解・生の片向き RHS
制約も保った。既存 checker・凍結目標は変更していない。

## 原文に戻る静的証拠

- `child_bytes_of_spelling` は、原文の外側 span が prefix・字句・suffix に
  一致し、内側 span の UTF-8 offset と終端上界が合うなら、その内側の**実バイト**
  が字句と一致すると示す。位置だけで文字列を認証するのではない。
  impl の本文／where、role の method signature、呼出しと list item、
  再帰の int 注釈と record RHS、enum 宣言に適用する。
- `executable_stage_outputs_byte_backed_raw_and_where_origins` は、任意の元 File・
  呼出し番号・Call に対し、既存 Scope と元 Call だけから、実 S1 の tape、
  S2 の prefix、S3 の stage を得る。where seed はすべて原文条件と iff で、
  元実装上の where と、参照先 role の実メンバー両方を読む。生成した方程式を
  原文に書かれた等式とは呼ばない。方程式の列と番号を保ち、各 receiver、
  enum item、recursive RHS に対応する原文を取れる。
- `exact_raw_equation_at_same_ordinal_determines_its_full_tag` は、一つの
  TypedPrefix の同じ番号で、二つの候補が元方程式の条件を満たせば、方程式と
  provenance tag が同じと示す。payload と番号を据え置く tag の変更でも弾く。
  逆に、本物の同じ再帰 RHS が Seed では raw 第2番、Keep では第1番（零起算）。
- 実 recursive ShowPack にも静的 where とバイトはあるが、独立な正の選出はない。
  実 Keep の静的一覧にも同じ ShowPack の where が入るが、選ばれる Keep の
  root は where-free。義務の存在と動的な読みを同一視していない。

## 一つの実 Tape を共有する正の合成と対照

- `positive_file_gate_has_one_shared_tape_and_stage_with_exact_authored_reads`。
  任意の元 File・呼出し番号・source report/wire で、**既存の元 File 入口が真**
  なら、同じ実 emitted Tape が S2 と S3 を動かし、正確な方程式・where 一覧を
  産む。その Tape を元 owner と site で読むと、呼出し・個別 item・選出 root
  本文、ある場合の actual where と選出 child 本文の実バイトを取り出す。
  選出 root の一意の static where は実装番号・文番号・span が合う。where-free
  なら同じ root の where child は Tape に無い。Caller 提供の型モデル、選出済み
  テーブル、手書きの provenance 証明を前提にしない。実 Seed と実 Keep に
  全結論を適用し、Keep の元 owner 8 の欠如を具体的に読んだ。
- 見えている一つ目の本文や where の位置が一致しても選出は保証しない。
  実 Seed の末尾に本物の ShowAtom seed のライバルを一件足すと、旧報告の全
  byte receipt、実 S3、および一意の static where との一致は残る。それでも
  正の選出は無く、元 File 入口は任意の正の report/wire を拒否する。
  これを一般的な重複実装の Rust 診断と同一視しない。
- 元と同じ幅の αβ は別の実バイト。実 Seed の `"pack"` を `"束ねる⛄"` に
  した既存 UTF-8 fixture は文字数が同じでも 8 バイト伸び、後続 call の開始も
  456→464。新しい位置と本文の報告なら同じ choice/raw wire で受理し、旧報告は
  拒否。実 Tape の同じ全結論も適用した。
- `"%{u}"` は既存 Scope の許す書き綴り。実 fixture は新しい本文で受理され、
  exact quote bytes を返すが、補間の型検査・値・評価・補間不在は証明しない。
  統合 spec §3 の書式と Rust の `StringLiteral` の補間分岐を静的に照合した。
  旧 Y2 の X8/X9 オラクルは、旧 dump に正則 μ が出なかったため K2 同値の
  証拠ではない。本周は Rust・Y2 を実行しなかった。

## 範囲

確定した I-114 の raw/solve/K2 の順序を変更していない。一般 Rust CST との一致、
あらゆる文字列や回復構文、補間の評価、C561 全域、signed、G20/G21、関連型
書込み、一般 K2、安全な選出 E2E 全体、監督統合は未主張。

## 検証・公開

- Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`。焦点を絞った各 module と専用監査を `lean -j 1 --trust=0 -DwarningAsError=true` で実行。全 Lake / verify-lean.sh / Rust は未実行。使用量枠は不明。
- 公開前の work 基点 `1671b45809e18e3266f4413f741f3b60817c05b7` の Lean tree `e7f03db5a76d8e21fedbce7f2da7e3f409ff77e8` を GitHub と照合。4,819 個の対象依存 source blob を実バイトで照合し、既存キャッシュ 4,692 を再利用、残り 127 を再コンパイルして exit 0。対象 manifest SHA-256 `f8db11ecfd6492a8d85c89c907fea372a4d07e5c1726a9389c7e3b38666a9f1c`。
- 20 新規モジュールと専用監査 2 本は exit 0、50 項目の公理監査は propext / Classical.choice / Quot.sound のみ。中間公開の 2 本をそれぞれ GitHub から再取得し、別 module root で厳格再コンパイル。別 root では選択した上流 18 モジュールも、GitHub の元ソースで再コンパイル。初回別 root の検索パス不足は不足依存で exit 1。補って再生し、2 本の最終監査出力はそれぞれバイト一致。補助の独立 UTF-8 スクリプトも 32 slices と 5 controls が一致（証明の代用ではない）。
- 第1段 `141b9bce02c4a3faf511b3e8c036125c8602810f` / [監査全文その1](verification/dots-cycle-591-part1.txt) SHA-256 `b664b346930a18aa85ad96741943714499216b6e65351c55a3ff2e1cdf3a6206`。
- 第2段 `a46b4cee2ecdda7ea5f3170900b72d9839cbf33a` / [監査全文その2](verification/dots-cycle-591-part2.txt) SHA-256 `625868946e50315414722668d8f7d3c804d58fba393461218edbc1c61d11be24`。
- `work/dots-main` のみ。既存 Lean ソースへの変更は集約 import の追記だけ。新規証明と監査・文書を含む 29 paths（既存の心拍2本を含む）。報告を封印した時点で 50.01 分。監督統合・全体ビルドの PASS は主張しない。

## 次に残ること

1. 最新の inbox の指示で、同じ Tape の実 link に対し正確な選出が実際に使う
   関係だけを認証する。単なる where の在庫と評価済みの依存を混ぜない。
2. Rust CST 入口との一致は、この scoped source の実 CST event 列を read-only
   検証できる環境で別に行う。補間については source の綴りと式読み取りを
   別の主張にしたまま進める。
