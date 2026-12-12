# dots-main C778 の発行形と Stage B の照合

> **2026-12-12 追記**　末尾の「任意の深さの和・交差と全域判定」で、判定前候補の両発行経路について非空性判定を閉じた。以下の局所変換の制限と接続案は、それ以前の検証記録である。

**そのままの置換はできない。** 固定 2,818 件のうち、公開推論に成功した 1,094 件だけを見ても、返却スキーム 344 件が `EmittedShape` を外れる。たとえば 286 番では、2 回使う仮引数の交差が呼び出し行に残る。スキームにはインスタンスがあるが、`decideScheme` は形の検査で `false` を返す。

一方、**左辺の和を開き、必要時に先頭の部分型行に新しい変数を一つ挟むと、固定パネルでは発行 2,620 件すべてで公開判定と一致した。** 変換がインスタンスを保つことは任意のスキームで Lean により証明した。変換後の形の保証にはパネル外の反例があるため、現状の接続案は未判定を返せる部分判定器である。

## 何を数えたか

入力単位は [I-150 の固定 JSON](#再現手順) の 1 行（環境と式の組）である。添字と制約行番号は 0 始まり。公開判定には全件で `(Impl.infer env term).isOk` を用いた。以下のファイル位置は、特記しない限り C778 の `goal/Goal/` からの相対位置である。

- **判定前候補**は `notes/handoff/i150-corpus/Replay.lean:159–162` の `choosePacket` に合わせた。まず `Lexical.generate`、失敗時に `MixedMono.lexicalEmission` の結果を取り、未回収の要求が空のときだけスキームにする。後者は `MixedMonoRoutes.lean:1818–1840` の `lexicalEmission_original` で元の `emit` と一致する。公開の成否によらず、この順で調べた。
- **返却スキーム**は `Impl.infer` の `.ok s` の `s` そのもの。`inferFast`、字句環境での発行、部分式の結果の合成など複数の経路がある（`Impl.lean:56–60,174–180,367–400`、`AliasRoutes.lean:59–73`）。判定前候補は診断用の選択であり、実際に試したすべての中間スキームを記録するものではない。
- **Replay 方式**は同ファイル 169–172 行の `checkRow` に従い、成功時は返却スキーム、拒否時は判定前候補を使う。1,054 件の成功ではパラメータ数・順序付き全行・本体の構文表示が一致し、40 件（各群 32・4・4）では異なった。番号の付け替えも差に含む。一致時は判定結果を共用した。発行なし 198 件はいずれも公開拒否で、`decideScheme` の比較から除いた。

[Lower.lean:139–166](../stageB/Lower.lean#L139) の `decide (StageB.EmittedShape s)` と [Flatten.lean:257–264](../stageB/Flatten.lean#L257) の `StageB.decideScheme s` を直接実行した。形の制約は `s.bounds` にだけ掛かる。通常行は両辺とも和・交差を含めず、`(M → B) <: param z` に限り、入力の最外の交差を開いて各要素と `B` を検査する。形が外れると探索に入る前に `false` になる。

## 固定パネルの集計

| mode | 入力 | 公開成功 | 発行なし | 候補あり | 形 ○ | 形 × | 形 × かつ公開成功 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 0 | 280 | 50 | 0 | 280 | 280 | 0 | 0 |
| 1 | 1,638 | 670 | 126 | 1,512 | 1,134 | 378 | 220 |
| 2 | 900 | 374 | 72 | 828 | 612 | 216 | 124 |
| 計 | 2,818 | 1,094 | 198 | 2,620 | 2,026 | 594 | 344 |

形の成否は判定前候補と Replay 方式の間で変わらなかった。候補がない 198 件はすべて `mode ≠ 0` かつ `k % 13 = 9` の組で、`notes/handoff/dots-cycle-778.md:50–56` の報告と一致する。

次の列は公開判定と Stage B の順。成功は `true`、拒否は `false` に対応する。「形 ×」の一致は形の検査が返す `false` をそのまま数えた。

| 比較対象 | 件数 | 両方成功 | 両方拒否 | 成功 / 拒否 | 拒否 / 成功 | 一致 | 不一致 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 判定前候補、形 ○ | 2,026 | 750 | 1,276 | 0 | 0 | 2,026 | 0 |
| 判定前候補、形 × | 594 | 0 | 250 | 344 | 0 | 250 | 344 |
| 判定前候補、全体 | 2,620 | 750 | 1,526 | 344 | 0 | 2,276 | 344 |
| Replay 方式、全体 | 2,620 | 750 | 1,526 | 344 | 0 | 2,276 | 344 |
| 返却スキームのみ | 1,094 | 750 | 0 | 344 | 0 | 750 | 344 |
| 局所変換後、判定前候補 | 2,620 | 1,094 | 1,526 | 0 | 0 | 2,620 | 0 |
| 局所変換後、Replay 方式 | 2,620 | 1,094 | 1,526 | 0 | 0 | 2,620 | 0 |

元の形が通った 2,026 件はそのまま使った。残る 594 件は、和の分割だけで 396 件（成功 206・拒否 190）、さらに中間変数を挟んで 198 件（成功 138・拒否 60）が形を満たした。変換後はどちらの集計でも形違反 0 件。返却スキームだけでも変換後は全 1,094 件が `true` だった。発行なしを別途拒否とする集計なら、変換前は 2,474 / 2,818 件、変換後は 2,818 / 2,818 件の一致となる。

## 反例

| `k % 13` | 崩れる位置 | 形 × | うち公開成功 | うち公開拒否 |
|---|---|---:|---:|---:|
| 6 | 呼び出す関数の入力に交差 | 198 | 138 | 60 |
| 8 | 呼び出す関数の最外に和 | 198 | 8 | 190 |
| 10 | 引数の受理行の左辺に和 | 198 | 198 | 0 |
| 計 | | 594 | 344 | 250 |

以下は出現順の最初の 4 件と、候補と返却の違いが見える最初の形違反。式の `v0` 等は環境中の位置、`x0` 等はスキームのパラメータを表す。環境は `Replay.lean:22–41` の `clusterEnv i j k` で特定できる。すべて生の `decideScheme` は `false`。

```text
286  (mode,i,j,k) = (1,0,0,6)    公開成功・不一致
(λf. {0: f true, 13: f true}) v2
#0  ((x4 ∩ x7) → {0:x3, 13:x6}) <: (x0 → x1)

288  (1,0,0,8)    公開拒否・一致
(case unit of _ ⇒ v0 | _ ⇒ v1.0) true
#0  ((int → never) ∪ (x3 ∪ never)) <: (x0 → x1)

290  (1,0,0,10)   公開成功・不一致
λf. f (case unit of _ ⇒ unit | _ ⇒ true)
#1  (unit ∪ (bool ∪ never)) accepts x0

299  (1,0,0,19)   公開成功・不一致
(λf. {0: f 17, 26: f true}) v2
#0  ((x4 ∩ x7) → {0:x3, 26:x6}) <: (x0 → x1)

600  (1,1,3,8)    公開成功・不一致
(case unit of _ ⇒ v0 | _ ⇒ v1.0) true
候補 #0  ((bool → {0:int, 1:(int → never)}) ∪ (x3 ∪ never)) <: (x0 → x1)
返却 #0  ((bool → {0:int, 1:(int → never)}) ∪ (x1 ∪ never)) <: (x3 → x4)
```

288 番の一致は、形違反そのものが拒否の根拠になることを意味しない。一方、286・290・299・600 番は実際の返却スキームにも違反がある。`Impl.implemented_returns_are_sound`（`Impl.lean:625`、`Spec.lean:387–391`）から、各返却スキームには少なくとも一つインスタンスがある。

## なぜ発行形を外れるか

1. `Lexical.meet`（`Lexical.lean:33–46`）は同じ引数の要求が複数あると `.inter` を作る。λ はこれを矢印の入力に直接埋めて本体として返す（143–145 行）。この段階では本体にしか現れなくても、`Lexical.call` は `fn.body <: (param input → param output)` を作る（112–115、151–163 行）。右辺が矢印なので Stage B の λ 行に該当しない。引数なら `.accepts` に、射影ならレコードへの部分型行に、レコード内なら欄の奥にも持ち込まれる。
2. `MixedMono.emitArms` は末尾の `never` から `unionArms` で枝の本体を畳む（`MixedMono.lean:303–312,413–437`）。その結果が関数位置または引数位置に来ると、同じ `call` と受理行に和が残る（369–383 行）。署名の注釈が和・交差を持たなくても、発行器自身が両方を作る。
3. 公開の合成経路にも `ClosedCase.join` の和、`Apply.packet` の引数と入力の受理行、`BoundedCall.packet` の呼び出し行がある（`ClosedCaseJoin.lean:21`、`Apply.lean:40–48`、`BoundedCall.lean:26–32`）。変数の振り直しだけでは内部の和・交差は消えない。

## 判定にだけ使う局所変換

[Probe.lean](Probe.lean) の `repair` は、まず既存の `ProducerBranchBounds.proposalView`（`ProducerBranchBounds.lean:10–16,58–77`）で左辺の最外の和を開く。部分型行と受理行のどちらも、各枝を**同じ代入で全て**満たすことを要求する。`same_instances s t` は任意のスキームと閉型に対して使える。288・290 番の `never` の枝も残す。

まだ形が合わず先頭が部分型行なら、`bridgeFirst` が新しいパラメータを 1 個足す。286 番なら次の 2 行になる。

```text
((x4 ∩ x7) → {0:x3, 13:x6}) <: z
z <: (x0 → x1)
```

1 行目は Stage B の λ 行になり、2 行目は単純な部分型行になる。元の代入を拡張するときは、`z` の producer に代入後の左辺、demand に全観測を満たす `never` を置く。旧変数は `Fin.castSucc` で埋め込み、`Fin.last` と重ならない。逆向きは部分型の推移律で中間点を消す。追加した変数は返却する型に現れない。いずれの変換も構文上の操作で深さ探索は要らない。和の枝の数だけ右辺を参照する行は増える。

[Audit.lean](Audit.lean) で以下を Lean で検査した。

```lean
repair_iff (s : Scheme) (t : MonoTy) :
  (repair s).2.Instance t ↔ s.Instance t

checkedDecision_exact (s : Scheme) (b : Bool)
    (ans : checkedDecision s = some b) :
  b = true ↔ ∃ t, s.Instance t
```

`checkedDecision` はまず元の形を検査し、必要時だけ変換して再検査する。両方で外れたら `none`。上の定理は `some b` が得られた場合に限る。`#print axioms` では `checkedDecision` と `StageB.decideScheme` は `propext, Quot.sound`、上の 2 定理と `StageB.decideScheme_iff`、`Impl.implemented_returns_are_sound` はそれらと `Classical.choice` のみだった。

### 固定パネル外で残る例

空環境の `λg. g {0: λx. {0:x, 1:x}}` では、引数レコードの欄の中の矢印に交差が残る。行の形は `{0: ((d₁ ∩ d₂) → …)} accepts param i` である。`Audit.lean` 末尾の 2 つの `#guard` で、`Lexical.generate` と公開の `.ok` の双方でこの行を持ち、変換前後とも形が外れることを実行確認した。外側の和の分割と先頭の部分型行の分割だけでは一般には足りない。

## 接続するなら

- `LexicalWitness.inspect`（`LexicalWitness.lean:1979–1986`）は `ConstraintLanguage.checkWrittenOutputGraph` の `some b` を `.inl b` として確定し、`none` から `legacyInspect`（1920–1926 行）へ進む。まずこの境界で未判定のスキームに `checkedDecision` を試し、`some b` なら `.inl b` として扱える。成功時には元のスキームを返す。`none` を拒否に変えてはいけない。既存の未判定時の等式や経路依存の証明（例 `priority_preserves_result`）は新しい分岐に合わせて直す必要がある。
- 深さ候補 `[2,3,4,1]`（`FiniteGraphPacket.lean:8223–8244`）を完全に外すには、そこへ到達し得る全経路で判定を確定できる根拠が要る。たとえば発行時に λ と分岐結果に新しいスロットを割り当て、外側のレコードや適用には変数だけを渡す。または判定時に行の内部まで取り出し、出現位置の極と単調性を確かめて存在同値を示す。いずれも対象全体での形の保証が別途要る。
- `decideScheme_iff` の右辺は発行済みスキームの非空性である。未発行、経路の選択、宣言的型付けとの対応、返却結果の主性は別の課題として残る。`Goal/Main.lean:11` の `Complete`・`Principal` を含む主張はこの計測では閉じていない。公開実装の変更も行っていない。

## 再現手順

- 測定した `origin/work/dots-main` は `0829348cef867747503a34097e61e6c4ffbae374`（C778）。
- 重ねた `origin/integration/m1-final` は `3369a51c7491a59c5274e6fe7bfe96ba1ae326f3`。下記 5 ファイルはすでに同じ Git blob だったので、再配置は不要だった。
- `goal/Goal/Spec.lean` と `stageB/Goal/Spec.lean` はともに SHA-256 `f0aa18598f61ffa80e0d92878eb6a5911d54c4a0e212e102c526f17b9bd13a67`。
- `notes/handoff/i150-corpus/inputs.json` は SHA-256 `e628858f4233091739051e03427c2dfcaef2473b1542386335aca7b396cbdf38`。復号は C778 の `Replay.lean:198–347` から移した。全行の `(mode,i,j,k)` と順序を [measure.py](measure.py) で検査する。
- Lean 4.35.0。既存の `stageB/.lake` に依存しない。[build.sh](build.sh) で Stage B の `Flatten` までの依存をソースからビルドし、`LEAN_PATH` の最初に dots-main 側を置いて単一の `Goal.Spec` とリンクする。出力先は作業用 `goal/.lake` 内。定理の検査には `--trust=0 -DwarningAsError=true`、計測には `leanc -O2` を使った。

```bash
clone=/home/momota1029/yulang-c633-audit-2026-12-05/integration
scratch=/tmp/audit-c741
git -C "$clone" fetch origin work/dots-main integration/m1-final
git -C "$scratch" checkout --detach 0829348cef867747503a34097e61e6c4ffbae374
base=3369a51c7491a59c5274e6fe7bfe96ba1ae326f3
for f in goal/Goal/{Spec,Main,Smoke}.lean goal/{lakefile.toml,lean-toolchain}; do
  test "$(git -C "$scratch" rev-parse "$base:$f")" = "$(git -C "$scratch" hash-object "$scratch/$f")" || exit 1
done
sha256sum "$scratch/goal/Goal/Spec.lean" "$scratch/notes/handoff/i150-corpus/inputs.json"
```

次は `/tmp/audit-c741/goal` で実行する。`build.sh check` はリンクを省いて Lean の検査まで行う。

```bash
p=/home/momota1029/yulang/notes/design/astra-fresh-plan-2026-12-12/dotprobe
lake build Goal.Impl Goal.FiniteTypeSyntax
bash "$p/build.sh"
python3 "$p/measure.py" 14
.lake/build/dotprobe/probe ../notes/handoff/i150-corpus/inputs.json 286 291
```

最後のコマンドは半開区間 `[286,291)` の個別確認用。末尾に `shape` を加えると形と公開判定だけを検査する。集計時は 26 件ずつ 109 区間に分け、全区間の終了と全添字を検査した。14 並列で実時間 11 分 12.823 秒（両方式・再判定・診断を含む）。診断行 `ROW` には式の JSON と違反行を出し、形が通った判定不一致では全行を出す。

全件計測の開始後に、証明から参照するため `bridgeFirst` と `repair` の公開範囲と説明を変更した。計算部分は同一。再ビルド後に区間 `[286,291)` の判定を再確認し、全 2,818 件の `shape` 出力も計測時と SHA-256 が一致した（`b7664f103248dcecede99020f11fd5e180849cb3e5c451cda1fc09512a3c2a06`）。全件の判定を再度走らせてはいない。

## 追記 2026-12-12 — 任意の深さの和・交差と全域判定

**上の判定前候補については、深さの打ち切りを使わず、発行されたスキームの非空性を判定できる。** [Exact.lean](Exact.lean) が判定定理、[Emission.lean](Emission.lean) が C778 の両発行経路での前提を与える。前節までの `repair`・`checkedDecision` は比較用に残した。今回の計測で呼んだ `totalDecision` はどちらも経由しない。

### 判定の範囲

[Normalize.lean](Normalize.lean) の `eligible s = true` は、すべての `subtype x y` で **右辺の開型 `y` が `StageB.simple`** であることだけを要求する。隠れる重複欄も検査する。変数を閉じた後の単純性は要求しない。左辺、`accepts` の両辺、本体には `Ty` の極の制約以外に仮定はない。Spec 自体は部分型の右辺にも和や交差を許す。

```lean
normalize_shape (s : Scheme) :
  StageB.EmittedShape (normalize s)

normalize_instances (s : Scheme) (e : eligible s = true) :
  (∃ t, (normalize s).Instance t) ↔ ∃ t, s.Instance t

totalDecision (s : Scheme) : Bool := StageB.decideScheme (normalize s)

totalDecision_iff (s : Scheme) (e : eligible s = true) :
  totalDecision s = true ↔ ∃ t, s.Instance t

totalDecision_reject (s : Scheme) (b : totalDecision s = false) :
  ¬ ∃ t, s.Instance t
```

名前空間は `DotProbe`。変換と真偽計算は全 `Scheme` で停止する。前提がなくても `normalize_forward` が元の非空性から変換後の非空性を示す。従って `false` は常に確定する。逆方向の証明で代入を作り直すため、同じ閉型 `t` ごとの同値や返却型の主性は主張しない。

### 変換と証明

すでに発行形なら恒等変換にする。それ以外では全行の両辺をたどり、和と交差の出現を列挙する。元の `n` 個の番号を保ち、リストの添字に `n` を加えて補助変数を割り当てる。同じ構文の節点は最初の添字を参照するので、一部の番号は未使用になり得る。本体は旧番号の埋め込みだけを行う。出現ごとに補助行は 2 本。以下で `A′`, `B′` は子の変換結果、`p(q)` と `d(q)` は同じ番号の生産極と要求極を表す。

| 元の部分式 | 置換先 | 補助行 |
|---|---|---|
| 生産極 `A ∪ B` | `p(q)` | `A′ <: p(q)`, `B′ <: p(q)` |
| 要求極 `A ∩ B` | `d(q)` | `p(q) accepts A′`, `p(q) accepts B′` |

矢印自体は残す。このため、レコード内の `((d₁ ∩ d₂) → B)` は `(d(q) → B′)` となる。要求極の矢印の入力にある生産極の和にも同じ規則が使える。変換を行った場合には λ 行の例外さえ使わず、補助行を含む両辺が単純になる。

1. [Sound.lean](Sound.lean) の `forget` は任意の幅で `pair_forget`, `sub_forget`, `accept_forget` を使い、同じ代入から木の不等式を得る。`solve` は単純な全行を覆う幅を選ぶ。`covers` と `restored` で範囲と閉型の単純性を確認し、`eval_subst` と `plain_G` で全行を一つの代入の全表包含 `Gstar` に戻す。受理行についてもこの強い証人を選べる。任意の代入で空表の受理から全表の包含を推論してはいない。
2. [Forward.lean](Forward.lean) では補助変数の両極に、元の代入での上限木または下限木を各極へ埋め戻した型を置く。`N_embed` で対条件を満たし、`join_le`, `le_meet` が両枝の不等式を与える。各部分式の木が変わらず、全補助行も成立することを同時に示す。変換後の単純性から `solve` を適用する。
3. [Backward.lean](Backward.lean) では変換後の解をいったん `forget` と `solve` に通し、旧番号へ制限する。生産極では元から変換後、要求極では変換後から元へ `Gstar` が成り立つ。和の観測は両枝の連言。交差の観測は選言なので、対条件 `d(q) ≤ p(q)` と二つの補助行を合成して `G_inter` を使う。矢印は `G_arrow` で入力だけ向きを反転し空表で比較する。これは `Probe.holdsAt` の深さ 0 では引数検査がなく、深さ `k+1` では期待入力を空表の深さ `k` で読むことに対応する。出力と欄は同じ向きで、欄は先頭一致を保つ。最後に `accepts` は空表への特殊化で戻せる。`subtype` では右辺も生産極なので、単純性による代入後の等式 `unchanged` を使ってから `G_sub` を適用する。

### 制限を外した場合の反例

[Exact.lean](Exact.lean) の次の 2 定理はともに `totalDecision s = true ∧ ¬ ∃ t, s.Instance t` を証明する。いずれも元のパラメータ数は 0、本体は `unit`、行は 1 本である。

| 定理 | 元の行 | 変換で許してしまう解 |
|---|---|---|
| `right_union` | `any <: (int ∪ bool)` | 補助変数の両極を `any` にする。元の行は `int → bool` のキャストを許す表で `bool` の観測に失敗する（`StageB.union_counterexample`）。 |
| `right_domain` | `(int → unit) <: ((bool ∩ any) → unit)` | 両極を `never` にする。元の右辺が受理する要求 `bool → unit` に対し、左辺は空表・深さ 1 の `call bool trivial` に失敗する。 |

この規則で保証が残らないのは、部分型右辺に和・交差を含み、かつ変換後が非空の場合の肯定判定である。各反例はこの置換での偽陽性を示す。条件を外れた個々の行が必ず誤るとも、別の変換でも決定できないとも示していない。

### 発行側の前提

[Emission.lean](Emission.lean) で次を環境・式の制限なしに証明した。

```lean
lexical_eligible (h : Lexical.generate env e = some s) :
  eligible s = true

mixed_eligible (h : (MixedMono.lexicalEmission env e).result = some p) :
  eligible ⟨MixedMono.bodyWidth env e, p.bounds, p.body⟩ = true
```

呼び出しは変数間の矢印、射影は一欄が変数のレコード、列挙型の検査は名目型を部分型の右辺にする。λ の交差と case の和は本体に入り、それが後で左辺に来てもよい。混合発行では `lexicalEmission_original` で元の発行に戻し、空から始めるフレーム列に `.bounded` が現れないことを帰納法で使った。値 let が加えるのは署名か捕捉定数で、枝の束縛は単相のフレームである。`.bounded` を外部から含められる一般の `MixedMono.emit` にはこの証明を適用していない。

### 再計測

同じ C778、同じ固定 JSON を使用した。全 109 区間の完走、添字・キーの一致、重複の有無、公開結果と発行経路の組、各判定の `eligible` と変換後の形を [measure.py](measure.py) の `total` モードで検査した。表は判定前候補についての集計で、Replay 方式の集計も各欄が同じになった。

| mode | 入力 | 発行なし | 発行あり | うち形を変換 | 両方成功 | 両方拒否 | 不一致 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 0 | 280 | 0 | 280 | 0 | 50 | 230 | 0 |
| 1 | 1,638 | 126 | 1,512 | 378 | 670 | 842 | 0 |
| 2 | 900 | 72 | 828 | 216 | 374 | 454 | 0 |
| 計 | 2,818 | 198 | 2,620 | 594 | 1,094 | 1,526 | 0 |

- 返却スキームだけでも 1,094 件全て `true`。候補と表示が同じ 1,054 件では判定を共有し、異なる 40 件では別に実行した。実測 2,660 回全てで前提違反 0、変換後の形違反 0。発行のない 198 件は全て公開拒否であり、`totalDecision` に渡すスキームがない。ここを別途拒否と数える場合に限り、入力全体で 2,818 / 2,818 の一致になる。
- 14 並列で実時間 **779.258 秒**（12 分 59.258 秒）。公開推論、候補の生成、復号、形の再検査、集計を含む。`IO.monoNanosNow` で囲んだ `totalDecision` 2,660 回の経過時間の合計は 10,229.666 秒、最大は **68.098 秒**。合計には並列実行の重なりがある。旧計測と診断量・実行条件が異なり、打ち切り方式単独との速度比は測っていない。
- パネル外の空環境の `λg. g {0: λx. {0:x, 1:x}}` は公開成功。候補と返却の表示は一致した。従来の `repair` でも形を外れることを [Audit.lean](Audit.lean) の既存の検査で確認した。今回は `eligible = true`、形は `false → true`、判定は **`true`**。判定部分は初回 60.252 ms、再確認時 93.328 ms、最終リンク後 49.063 ms（各 1 回）。最終リンク後にはパネルの 286 番も再度実行し、形と判定の一致を確認した。

### 再現と監査

前節のハッシュ・配置を使い、`/tmp/audit-c741/goal` のビルド済み `Goal.Impl` と `Goal.FiniteTypeSyntax` を使用した。次の手順で再現できる。

```bash
p=/home/momota1029/yulang/notes/design/astra-fresh-plan-2026-12-12/dotprobe
bash "$p/build.sh"
python3 "$p/measure.py" 14 total
.lake/build/dotprobe/probe nested
export LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/build/dotprobe"
for mod in Normalize Sound Forward Backward Exact; do leanchecker "$mod"; done
```

計測は `Normalize` と `Probe` を厳格検査し、Stage B と Goal の生成済み C とともに `leanc -O2` でリンクして開始した。計測中に証明専用モジュールを追加し、最後に `bash "$p/build.sh" check` で Stage B の依存から再検査した。実行部分は計測開始後に変更していない。`--trust=0 -DwarningAsError=true` と上記 5 モジュールの `leanchecker` は終了コード 0。両方の `Goal/Spec.lean` の SHA-256 は `f0aa18598f61ffa80e0d92878eb6a5911d54c4a0e212e102c526f17b9bd13a67`。

| `#print axioms` の対象（`DotProbe`） | 依存 |
|---|---|
| `eligible` | `propext` |
| `normalize`, `totalDecision`, `normalize_shape` | `propext, Quot.sound` |
| `normalize_forward`, `normalize_instances`, `totalDecision_reject`, `totalDecision_iff` | `propext, Classical.choice, Quot.sound` |
| `right_union`, `right_domain`, `lexical_eligible`, `mixed_eligible` | `propext, Classical.choice, Quot.sound` |

`native_decide` は使っていない。これらの宣言に `sorryAx` はなく、計算経路には `Classical.choice` もない。`lean_doc_check` は当ディレクトリの 8 ファイルを検査未完了とした。説明欠落と報告された `DotProbe.Lift.Name` と `DotProbe.badDomain` の説明は両方とも `Lean.findDocString?` で取得できた。

### 打ち切り判定の置換について

**判定前候補の二つの入口では非空性判定を置き換えられる。** 成功時に返すのは元のスキームでよい。一般の `LexicalWitness.inspect` に接続するなら `eligible` を検査し、成立時には真偽を確定できる。条件外でも拒否は確定できるが、肯定は別の根拠が得られるまで未判定として扱う必要がある。全呼び出し元の前提、未発行時の扱い、経路依存の証明、宣言的型付けに対する完全性・主性、実用的な時間上限は未検証である。公開実装全体から深さ候補を削除できるという結論には至っていない。公開実装も Stage B も変更していない。
