# C593 | 分割したリンク証拠を元の呼出しに結び直す

開始時の指示は I-114。I-111 案1の既存の Lean 断片だけを対象にした。
C592 の正確なリンク照合を使い、複数の部分記録を同じ File の同じ呼出しへ
重ねられる条件を、新しい局所証明として明示した。

## 分割と合成

- `original_key_remembers_both_the_file_and_call`: 任意の File と call index の二組で
  札が等しいことは、元テキストと文表を含む File と呼出し番号が等しいことと同値。
  同じテキストでも文表が違えば合成しない。外部 CST の正確さや作成者を保証する札ではない。
- `join_is_associative` / `joined_groups_iff_both_read_back_at_declared_split`:
  任意の三片で、結合の括り順は結果を変えない。任意の二片を札が合って結合でき、
  左片の群数が期待する境界と一致するなら、結合を検査できることと各片をその区間で
  検査できることは同値。境界なしでは空の左片に両群を右へ移した反例がある。
- `saved_row_matches_verified_fiber` / `checked_overlapping_groups_cannot_disagree`:
  任意の検査済み記録の行は、その owner / site の順序付きリンク列と一致。
  重なる行は同じ順序を持ち、全行を平坦化して別の分割にすり替えられない。
- `a_verified_original_piece_refers_to_written_links`: 任意の既存 ExactTape と別の Tape が
  同じ札・住所で同じ片の検査を通せば、覆われたターゲットは元の独立な
  `OriginalLink` と同値。空のリンク列も保持する。覆っていない住所には広げない。

## 一段 where の実例

- `actual_positive_replay_can_use_separately_verified_groups`:
  実 File の正の再現、左右の検査、候補側の合成検査、選出の全住所の被覆があると、
  選出のリンク証拠を候補側で読める。空の住所群では call の method を覆えない。
  実 Seed へ適用し、call と本体側の3住所、where と子実装側の4住所に分けた。
- Seed と Keep は実 where の2行が同じ [2] / [6] でも末尾の呼出しの文面が違うため、
  札ごとに合成を拒否。対照では Seed の札だけ合わせたまま binder を自身 6 から
  method の 5 に差し替えると構造上は結合できるが、再検査は false。
  札や結合だけを信頼せず、要求した順序のリンクも照合する。

## 実 Keep と実ルーター

- 実 Keep の選出が読む二片から外れる別実装の where を除くと、二片の再検査と
  選出証拠は保たれるが、原本を丸ごと照合する C592 の検査は false。
- 任意の既存 `ProbeLinkReceipt` で、呼出し側の receiver/self 群と親の where
  role/binder 群を両 Tape が照合すれば同じ実 where の証拠を移せる。
  実 recursive ShowPack の既存ルーターが到達した singleton K2 で適用。
  実装表序数 2・物理 43→36。実 binder を一つ除いてもルーターの成功した K2 出力は同一だが、
  今回の局所二片検査でも false。ルーターが外部の Tape を受け付ける新しい入口は作っていない。

## バイトとリンクを同じ原本に照合する

- 「元 owner × link site」と「元 owner × token site」を混同せず、別の住所群で保存・照合。
  任意の実 File の正の再現に、二つの Tape の両照合と、それぞれに必要な住所の被覆があるなら、
  候補側へリンク証拠と既存のバイト読み証拠をともに移せる。片方の照合から他方は作らない。
- 実 Seed の call/receiver と本体/where/子本体（2＋3 の token 住所）で正例を作った。
  実親の右辺の byte child を除くと、選出用リンク群だけでなく全リンク欄の照合も true のまま。
  選出リンク証拠は保つが、実バイト読みは成立しなくなり、二種類の検査は false。
  逆に、実 Seed の where binder のリンクだけを除くと、元バイト読みは保たれるが、
  同じ二種類の検査は false。どちらの証拠も他方を含意しない実対照。

## 境界と次の候補

この成果は記録と元参照を結ぶ補助定理。新しい推論の健全性・完全性・主要型性の定理ではない。
§§6.1–6.3 と §10.21、および旧 Y2 の X1・X8・X9 と ROLE-MORE の監査資料を照合した。
X1 は宣言を読めた証拠。X8/X9 の旧 dump に今回の正則 μ は無く、旧 Y2 と K2 の
同値は主張しない。新しい Y2 実機・Rust parser は未実行。今回も K2 の選択、
signed、G20/G21、C561、spec、固定 goal、既存 solver と入口を変更していない。
このサイクル終盤に I-115 を確認。統合差分は指示書だけで、対象コードとの競合はない。
すでに検証した今回分の照合・反映だけを終え、案1の補強をここで止める。次周は
案2の関連型出力一欄の断片を固定する。

## 検証・反映

- 公式 Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc)、厳格な `lean -j 1 --trust=0 -DwarningAsError=true`。基点 `551ba2bb52658c4661cd9c3d623eb8ce1149ef88`、Lean tree `2f04d99a36301dc5135cb54c0d37ccefd314a414`。復旧した選択閉包 4,848 blobs を GitHub と照合、4,692 再利用＋156 再ビルド。閉包 SHA-256 `061f85babb8cdff5db6be5b2175e002b654aaff02924b6f70f39004b2402fb78`。並列時の2処理は signal 9、直列復旧後 exit 0。
- 新規8モジュールを焦点検証。監査 25＋14 件、標準公理のみ。GitHub 上の8モジュール・専用監査を再取得し、C592 の選択的依存8モジュールも再コンパイルした別の root で厳格に再検証。両監査出力はバイト一致。今回の実3本は独立した短い byte-span 読取でも、11 owner、同一 where と違う末尾呼出しを確認。独立の有限表モデルで 230 件の行変形も照合した（Lean または parser の試験ではない）。
- 中間 A `bfd43770945c3abd98e87c0e182091485ad8452e` [監査](verification/dots-cycle-593-part-a.txt) `acc2f9409572b43b8492c12acc8877bee785cf201e98f4a8ae9d013131771b26`、B `8dbaa52a6d3c357a8f727b23f1c8dbde88225e86` [監査](verification/dots-cycle-593-part-b.txt) `0bce29c7812105b386b342234835babed820f6b8c1ccb29183b92c7a6987bd58`。作業枝のみ17 paths、既存 Lean は集約 import 追記のみ。所要 50.01 分、使用量の枠は不明。全 Lake・verify-lean.sh・Rust parser は未実行。
