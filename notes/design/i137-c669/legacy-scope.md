# I-137 C669：旧引数の4種、束縛名、受け手を元バイトに戻す

旧 [parseArg の4分岐](https://github.com/momota1029/yulang/blob/e6bdab26ea1c7767eaadc4b89bbf67018ae19705/lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I124MultiSource631.lean#L5-L39)（blob `d0e7b3601f56ceeb2c3ebfd0dd4461935142c6c8`）は
`Enum::tag`、`callee name`、`[callee name]`、`{field: callee name}`。
旧 [readCallLine](https://github.com/momota1029/yulang/blob/e6bdab26ea1c7767eaadc4b89bbf67018ae19705/lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I125UpperBytes643.lean#L95-L105)
は各区切りの最初の綴りで分割する。
C669 は先に元のマスクと三範囲を計算し、受け手・引数の原本スライスを
個別に構文モデルで照合する。C651 の凍結版を変更・再ビルドしていない。

`preserve_canonical_noncontextual_legacy_arguments` は、印刷された4種の
形で全名がこの ASCII モデルの通常名（この断片で予約形とした if/case/catch/else
ではない）なら、別名の引数 reader が同じ枝を返すことを任意の名前に対して示す。
旧 parser の全入力に対する同値ではない。リスト形は一つの二語適用のみ。
広い ASCII 空白の変種を許すが、多値 list/複数 field/一般式/Unicode 識別子は
全体の保証範囲に含めない。固定 field 名の .if と引数内の if else は別物。

`full_call_exact` は元の my 束縛名、明示した限定受け手、fixed method 名、
バイトから切った限定引数の関係。名目 receiver は一つの record field、lambda
receiver は一 binder と終端引用のみ。広い語法を確定したわけではなく、
`check_full_call_exact` は同じ元 path/bytes の供給された recovery 既知の
根・三範囲を要求する。構文の出現に候補選出や配線は不要。

旧 `ScopedDiagnosticOccurrenceI136651` は孤立した正準行の関係なので、
監査の二つの実バイト反例は実構文を要求する強い主張を退けるが、旧命題
そのものの矛盾を示さない。C651 旧出力と提出の実際の再生は独立監査の記録を
用い、今回は新規の Rust 実行、元 proof tree の full build、実際の診断入口への
配線、または I-137 最終命題の固定を行わなかった。
