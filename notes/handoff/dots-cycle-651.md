# C651 | I-136: 静的診断を元の呼び出し位置に結び直す

仕様・独立監査の固定は integration/m1-final `1258475ea30ce155b49846f96b4a588a854902c7`。
[C650 の独立監査 §7](https://github.com/momota1029/yulang/blob/1258475ea30ce155b49846f96b4a588a854902c7/notes/design/supervisor-audit-2026-12-05-c650/README.md#L87-L105)。
C651 固定 `8521230f6296733770d30adaf7de20fc1c801b97`、両方向 `f19454bcf109779f121eec81f177289cb3281e6c`、
原本への無仮定適用まで含む公開ソース `e6bdab26ea1c7767eaadc4b89bbf67018ae19705`。
[guard と延期一覧](../design/i136-c651/README.md)。

## 結果

- 入力は元ファイルの UTF-8 バイト列とパス、それに occurrence のパス・ordinal だけ。診断側は同じ元ファイルの末尾の半開バイト窓に、この断片の method 呼び出しが本当に書かれている場合だけ旧 C650 の非空診断を返す。候補の存在・選出・K2・配線成功は入力にも新しい条件にも加えていない。
- 別名の固定命題 `ScopedDiagnosticOccurrenceI136651` を `scoped_diagnostic_occurrence_holds651` で証明した。任意の入力について、書かれた静的範囲で、無故障の従来の著者関係、または元の呼び出しと静的故障の組から、原本に対応する受理済み結果を得る。逆に**任意**の受理済み出力は同じ原本の結果に戻り、診断なら呼び出しの書かれた元窓も得る。可視環境・診断・出力は呼び出し側から与えない。`input_only_iff651` は射影や roster を存在量化の内側に置く。
- `check651_resolved_iff` で正常側の報告・配線・元位置が旧版と同じ。`replace_unloaded_occurrence_equal651` は、読み込み外の既存パスのバイトを固定パス一覧のまま置換すると、従来の原本読込範囲の下で、新しい診断を含む実行結果全体が同じことを示す。
- `CleanSourceWritten651` の説明を訂正した。第1項は許可された非公開子 impl を含めた全読み込み済み静的ビュー、第2項だけが可視な射影を読む。C650 の固定文言・命題・証明は修正せず残した。

## 実ファイルと対照

- 監督役の `entry.yu`、`winner.yu`、`1-my-extra.yu` をバイト単位で同一に使用。元呼び出しは `entry.yu` の ordinal 21、バイト [1145,1202)。診断の余分な名前は `spare.yu` の block 1、[131,136) の `wrong`。役割の宣言、impl の役割名、正しい署名の元窓も一致。
- 分割したカーネル証明では、原本24ブロック、読み込み、可視・静的射影、9 role と7 impl、32の名前窓、実呼び出しを別々に確認。長い impl に限り、標準の文字包含とリスト所属の等式を使って `cbv` の証明項を作った。`audit_original_static_written651` と `audit_occurrence_written651` を元の fixture から**追加の scan 仮定なし**で得て、`audit_exact_application651` で固定定理を適用し、元の指定診断を受理することを証明。
- 末尾一行だけを `my answer = true` に替えると、旧 `b14bd0375b5e862d35ba4d0ad26191a961ab1553` は同じ元診断 packet を受理する。新入口は出力を返さず、その packet の再提出も拒否する。原本バイトを保った ordinal +1/−1 と別ファイル指定も拒否。実在するが選出できない呼び出しでは診断が残る。旧 frozen theorem の結論は呼び出しの実在を主張していないため、旧命題の反証ではない。

## 検証と範囲

- [公開版 focused replay](../design/i136-c651/replay.sh) を固定 `e6bdab26ea1c7767eaadc4b89bbf67018ae19705` から別の作業木へ読み戻して実行。Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)、`-j 1 --trust=0 -DwarningAsError=true`。新しい Yulang 4モジュール＋Audit 7モジュール、主定理・原本を含む15宣言は標準公理 `propext`・`Classical.choice`・`Quot.sound` のみ。[出力全文](../design/i136-c651/evidence/focused-replay.txt)。
- 新15対照、監督役の C650 54対照、旧 C650 の87 runtime・19互換・84原本束を再生。C651 10、C650 28、C648 47の凍結対象を SHA で比較して変更なし。公開ソース上の `tools/verify-lean.sh --no-build` は **差分検査のみ** PASS。[出力全文](../design/i136-c651/evidence/diff-gate.txt)。
- 原本全体を一つの計算で判定する最初の試行は時間・メモリで停止したため、成功数に含めない。公開版は構成要素の証明を合成したもの。全 Lake、Rust、Yulang2 実機、C651 独立監査は未実施。子 module に書かれた role と、可視性の語がない子 impl は旧 packer で外れるため延期。全言語のファイルレベル診断の変更ではない。
- `work/dots-main` だけに成果を反映。main・統合枝・spec・inbox は変更していない。質問ノートなし。使用量の枠は不明。所要 公開版の再検証まで32分36秒、公開ファイル 心拍を除く28件。

I-134 は C650 の監督役監査が統合枝に入ったので発効済み。I-136 の独立監査を待たず、次は共変な行位置の元構文・kind・包含方向を洗い出してから、別名の命題を固定する。C651 では I-134 の作業周の計数は始めていない。
