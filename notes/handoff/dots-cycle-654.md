# C654 — I-134 固定前：元の選出・辞書・共変行の証拠を接続

開始 2026-12-05 17:32:44 UTC。研究作業の終了記録: 2026-12-05T18:17:50.878Z（開始から約45分）。統合枝固定
`1258475ea30ce155b49846f96b4a588a854902c7` の standing orders・inbox と、
発効根拠の C650 独立監査を確認。C651 の I-136 修理はそのまま。
I-134 の外側の命題を**固定していない**ため、固定後の期限の周として数えない。

## 今回の元ファイルからの判断

- 読み込み済みの行 head を全て静的に読む。非公開 `impl` の不足・余分な
  member は、呼び出しが元の位置に書かれている限り、producer や候補が成立
  しなくても、宣言順・元バイト窓つきで診断に出る。内部 helper は member
  に数えない。可視性は後段の元の全候補テープだけに適用する。
- 型グラフを元の producer から回収し、row 引数を合成した普通の値にせず、
  候補なし・保持・曖昧・K2 を区別。その後だけ、閉じた単項 `where` の
  結果と、本体が文字列 / 単一の閉じた nominal を返す辞書を復元する。
  `closed_where_inspection_name_controls_readiness` は、元の閉じた子が
  見つかったときだけ、型名不一致と限定辞書化なしを両方向に対応させる。
  `checked_original_elections_same_inputs` は、独立に受理された二つの型付き
  結果について、receiver と全可視 head の unnamed inputs が同じなら、
  named output・辞書の有無にかかわらず判定が同じことを示す。
- `original_release_tokens_total` と `original_release_tokens_unique`：
  任意の `PreludeOriginWritten` について、左右の子の名目型名と UTF-8
  本文の計4窓が元ファイルに一意に存在。型と本文の出典は独立に明示
  `impl` または `role` の既定で、保持の後に出る宣言も元の位置で読む。
  `observe_original_exact` / `checked_observation_exact` は、元ファイル群
  ・パス・出現だけから得る拡張報告と独立な書面関係の両方向。
  `observation_erases_to_original` は、証跡の追加が旧 C654 判定を変えないこと。
- `generated_row_edges_have_original_direction_and_bytes`：任意の元 ingress
  と任意の端点対について、生成された辺に入ることは、六つの方向規則の
  いずれかと元ファイル付きの二端点窓に一致。`no_reverse_covariance` で
  共変の逆向きの辺が無いと確認し、source/argument、head/binder の同一性
  の往復とは区別した。行制約は第2位置のままで、値の等式にはしない。
- `checked_original_value_witnesses`：文字列と名目型辞書のどちらでも、
  第1位置の入力と要求 head の**両方**の元位置を持つ比較と二つの同一性を
  独立な順序関係と照合する。古い整数索引だけの辺では区別できない別
  ファイルの要求端点も、追加した証跡では拒否する。
  `checked_physical_original_models` と `checked_interpreted_original_models`
  は、この原本結果、任意の物理端点割当とそのコンパクト割当、任意の
  行割当について、元の値・行の全モデルと生成問題の全モデルを両方向に結ぶ。
  解釈つき版の追加前提は元の receiver/head 位置への意味割当であり、
  原本の受理条件ではない。

## 照合・未達

[guard 対応表](../design/i134-c654/guard-inventory.md) に、静的、producer、
位置・kind・極性、可視性、K2、辞書と実配線の条件を記載。
`SmallStatic.lean` は実ファイルの非公開静的故障、`SmallRow.lean` は実ファイルの
共変行スライスを、カーネル計算でそれぞれ独立な書面関係に当てた。
別の短い完全型付きの bundle は実行対照で保持・辞書・実配線を確認。
元の完全型付き bundle の評価を丸ごと閉じるカーネル証明は、制限時間内に
終わったものに数えていない。全面の上段 dispatch、生成される named
where/projection の遅延、任意の辞書、I-136 の子 role と可視性語なしの
子 impl はこの報告の範囲外。Rust、言語全体の健全性、外側 I-134 の決着は
主張しない。設計上の新しい選択はせず、質問ノートも新設していない。

## 検証・公開

- 新規焦点モジュール20件。追加または追記した原本・監査・対照・説明は
  合計54ファイル（ソース本体の差分53と独立の字句対照1、重複更新を除く）。
  旧定理、`spec/`、統合枝、`main` は変更しない。
- 公開ソース: `5bfabe821dfd7657eb516f608a53d433db8715a0` →
  `5ae6f30c38326640192e8952ab23f5fe9df35c00` →
  `3d577d4c404e6edf955d5b81cead79e72c470617`、追加の字句対照
  `a39da30ee6bf630ec6e4686624dbf0f22c4ba7ad`。
  公開 blob を取得し元内容と照合。公式 Lean 4.35.0
  （`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`）を
  `-j 1 --trust=0 -DwarningAsError=true` で実行。
  `notes/design/i134-c654/replay.sh` の出力と終了コードは下に記録。
- `tools/verify-lean.sh --no-build` は、公開する差分と同じファイルの
  別のクリーンなローカルチェックアウトで終了0。
  `verify-lean: PASS (diff checks only, NO build)`。全 Lake build・全公理
  ゲートは実行していない。
- 旧 C645 の元 fixture 20対照（上段優先、衝突、遅い既定、旧制限を含む）も
  厳格な standalone で終了0。旧の範囲での再生であり、共変行を入れた
  上段の証明には数えない。`UpperFrontSlice.lean` を別の前段として置き、
  構造 field / 名目 companion の receiver と実 row 変数を同時に区切る
  終端行の二対照を通した。旧二つの入口がどちらもこの混合形式を読まない
  例で、実引数を別の普通の値へ置き換えず、元バイトのまま抽出できることを
  任意の成功した字句結果について証明。上段の優先順の統合ではない。
  この追補も公開 blob から再生した。使用量の残枠は不明。

最終の公開 blob からの focused replay、終了 0:

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134StaticRows654
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134Static654
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134WhereRoster654
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134WhereInput654
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134Decision654
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134WhereLeaf654
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134Literal654
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134Dictionary654
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134FaultOrder654
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134Anchors654
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134NominalType654
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134Nominal654
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134NominalDict654
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134Boundary654
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134ReleaseOrigins654
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134PhysicalFlow654
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134Observer654
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134PhysicalValue654
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134GroundDefer654
PASS strict module Yulang/GeneralDeclarativeI65I74SurfaceA2I134Noninterference654
PASS 102 axiom checks (standard only)
PASS StaticRuntime: 10 controls
PASS WhereRuntime: 9 controls
PASS DictionaryRuntime: 9 controls
PASS NominalRuntime: 5 controls
PASS ReleaseRuntime: 7 controls
PASS ObserverRuntime: 11 controls
PASS ValueRuntime: 7 controls
PASS ClosedRuntime: 4 controls
PASS c653: 33 controls
PASS c652: 36 controls
PASS c651: 15 controls
PASS c650-supervisor: 54 controls
PASS c649-supervisor: 61 controls
PASS c640: 12 controls
PASS c650-Runtime: 87 controls
PASS c650-Compatibility: 19 controls
PASS c650-Matrix: 84 bundles
```

上段字句の追補（公開 blob の standalone）、終了 0:

```text
'C654UpperFrontSlice.framed_terminal_keeps_original_arg' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS both original upper envelopes with row-bound suffix
```

既存の C645 standalone 対照、終了 0:

```text
PASS upper-field-wins: original type/body and read receipt; role preempted
PASS upper-field-skips-role-root-k2: original type/body and read receipt; role preempted
PASS upper-companion-wins: original type/body and read receipt; role preempted
PASS companion-field-and-method-share-name: old companion winner reproduced; new ambiguity has no consumer wire; swapped declaration sites/old winner rejected
PASS upper-field-wins-late-default-holder: type 800..805 -> 797..802; body 865..876 -> 862..873; forged wire and receipt rejected
PASS upper-companion-wins-late-default-holder: type 877..882 -> 880..885; body 942..953 -> 945..956; forged wire and receipt rejected
PASS one-impl-two-role-names: role result some (Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Result.kept 13); altered claims rejected
PASS one-role-k2-other-role-safe: role result some (Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Result.rejectedK2); altered claims rejected
PASS same-role-k2-reordered: role result some (Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Result.rejectedK2); altered claims rejected
PASS two-roles-both-safe: role result some (Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Result.ambiguous); altered claims rejected
PASS two-roles-both-safe-reordered: role result some (Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Result.ambiguous); altered claims rejected
PASS role-no-applicable-impl: role result none; altered claims rejected
PASS upper-unrelated-visible-impl: outside the retained source fragment
PASS companion-requested-member-missing: outside the retained source fragment
PASS upper-alien-owner: outside the retained source fragment
PASS upper-private-companion: outside the retained source fragment
PASS upper-wrong-constructor-tag: outside the retained source fragment
PASS upper-duplicate-nominal-owner: outside the retained source fragment
PASS old-field-not-callable: outside the retained source fragment
PASS scope guards isolated: unrelated binary impl passes its declaration check; extended missing member cannot fall back to legacy parsing
```


## 次に最初に残す仕事

1. 元ファイルから upper field / companion と衝突を読む入口を、実 row
   引数をそのまま残して C645 の優先順と組み合わせる。
2. 未解決の named where 出力について、頭が確定しないまま選出に混ぜず、
   既定の遅延と、確定後の投影だけを別に表現する。
3. より小さい分割証明で完全型付き正例への独立なカーネル適用を閉じ、
   対象 guard の表を終えてから外側の候補を固定する。
