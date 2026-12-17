import Yulang.WindowByteImport

/-!
# Observational equivalence of the array machine

The comparison preserves each exact budget, then each legal exchange
at each suspended state. Raw dialogue equivalence additionally quantifies
over ill-typed interactions and both kinds of terminal failure.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical

open Image (Word)
open InfiniteOperationalCorrespondence (CoreType CoreComp)
open InfiniteRowHygiene (Included emptyRow)
open OperationPackets (Interface)
open StructuralBase (Subtype)

variable {n : Nat} {Key : Type} [DecidableEq Key]
variable (R : Runtime n Key) (api : Interface n Key Word)
variable {s : State n Key} {t : Windows.State n Key Word}

theorem drive_image (m : Nat) (vs : s.Valid) (same : s.read = t.read) :
    (drive R m s).read = (Image.drive R.table.tree m t).read := by
  have eq := drive_eq R m (t := Bytecode.putState t) vs (by rwa [Bytecode.putState_eq])
  rwa [Bytecode.drive_eq,Bytecode.putState_eq] at eq

theorem drive_exact (m : Nat) (vs : s.Valid) :
    Shows (Image.machine R.table.tree.lib) s.read (drive R m s).read := by
  rw [drive_image R m vs (Windows.start_eq _).symm]
  simpa only [Windows.start_eq] using Image.drive_exact R.table.tree m (Windows.start s.read)

theorem terminal_iff (vs : s.Valid) {h : Head n Key Word} (fin : Terminal h) :
    Shows (Image.machine R.table.tree.lib) s.read h ↔ ∃ m, (drive R m s).read = h := by
  simpa only [drive_image R _ vs (Windows.start_eq _).symm,Windows.start_eq] using
    Image.terminal_iff R.table.tree (Windows.start s.read) fin

omit [DecidableEq Key] in
/-- Compare the results of one exchange in either direction. -/
theorem feed_image {p : Pulse n Key} {q : Windows.Pulse n Key Word}
    {f : Feed n Key} {g : Windows.Feed n Key Word}
    (same : p.read = q.read) (input : decode f = Windows.decode g) :
    (feed R p f).map State.read = (Image.feed R.table.tree q g).map Windows.State.read := by
  rw [feed_eq,Image.feed_eq,same,input]

def Dialogue : Transcript n Key Word → State n Key → Head n Key Word → Prop
  | [], s, z => Terminal z ∧ ∃ m, (drive R m s).read = z
  | (h,i) :: rest, s, z => Terminal h ∧ ∃ m f t,
      (drive R m s).read = h ∧ FeedValid f ∧ decode f = i ∧ feed R (drive R m s) f = some t ∧
      Dialogue rest t z

theorem dialogue_iff (log : Transcript n Key Word) (z : Head n Key Word) (vs : s.Valid) :
    Dialogue R log s z ↔ Reference (Image.machine R.table.tree.lib) log s.read z := by
  induction log generalizing s with
  | nil =>
    rw [Dialogue,Reference]
    exact and_congr_right fun fin => (terminal_iff R vs fin).symm
  | cons hi rest ih =>
    obtain ⟨h,i⟩ := hi
    rw [Dialogue,Reference]
    constructor
    · rintro ⟨fin,m,f,t,head,vf,input,action,path⟩
      have vt := feed_valid R (drive_spec R m _ vs).1 vf action
      refine ⟨fin,(terminal_iff R vs fin).mpr ⟨m,head⟩,t.read,?_,(ih vt).mp path⟩
      rw [← head,← input,← feed_eq,action]; rfl
    · rintro ⟨fin,path,x,action,tail⟩
      obtain ⟨m,head⟩ := (terminal_iff R vs fin).mp path
      have eq := feed_eq R (drive R m s) (send i)
      rw [decode_send,head,action] at eq
      obtain ⟨t,hit,rfl⟩ := Option.map_eq_some_iff.mp eq
      have vt := feed_valid R (drive_spec R m _ vs).1 (send_valid i) hit
      exact ⟨fin,m,send i,t,head,send_valid i,decode_send i,hit,(ih vt).mpr tail⟩

/-- Erasure of both exchange directions. This predicate uses the
original interface types and is independent of all storage decisions. -/
inductive Allowed (c : CoreComp n Key) :
    Head n Key Word → Windows.Input n Key Word → CoreComp n Key → Prop where
  | answer : Has (Image.machine R.table.tree.lib) api (api.output occ.key) v →
      Allowed c (.request occ packet k) (.answer v) c
  | result : Subtype Included c.1 (.arrow a l b r) →
      Typed (Image.machine R.table.tree.lib) api (a,l) x → Allowed c (.done v) (.callResult x) (b,r)
  | payload : Subtype Included (api.input occ.key) (.arrow a l b r) →
      Typed (Image.machine R.table.tree.lib) api (a,l) x →
      Allowed c (.request occ packet k) (.callPayload x) (b,r)
  | resume : Typed (Image.machine R.table.tree.lib) api (api.output occ.key, emptyRow) x →
      Allowed c (.request occ packet k) (.callResume x) c

theorem allowed_iff {q : Windows.Pulse n Key Word} {g : Windows.Feed n Key Word}
    {c d : CoreComp n Key} :
    Allowed R api c q.read (Windows.decode g) d ↔ Image.Legal R.table.tree api c q g d := by
  constructor
  · intro a
    cases q <;> cases g <;> simp only [Windows.Pulse.read,Windows.decode] at a <;>
      cases a <;> constructor <;> assumption
  · intro a
    cases a <;> simp only [Windows.Pulse.read,Windows.decode] <;> constructor <;> assumption

def Observed (c : CoreComp n Key) (h : Pulse n Key) : Prop :=
  h ≠ .error ∧
  (∀ a, h = .abort a → (∃ text, a = .str text) ∧ ∀ f, feed R h f = none) ∧
  (∀ v, h = .done v → Has (Image.machine R.table.tree.lib) api c.1 v.read) ∧
  ∀ m d k, h = .request m d k →
    c.2 m ∧ Has (Image.machine R.table.tree.lib) api (api.input m.key) d.read ∧
    Has (Image.machine R.table.tree.lib) api
      (.arrow (api.output m.key) emptyRow c.1 c.2) (Item.resume k).read

theorem observed_iff {p : Pulse n Key} {q : Windows.Pulse n Key Word}
    (c : CoreComp n Key) (same : p.read = q.read) :
    Observed R api c p ↔ Certified.Observed R.table.tree api c q := by
  cases p <;> cases q <;> simp only [Pulse.read,Windows.Pulse.read] at same <;>
    try contradiction
  all_goals try simp only [Head.done.injEq,Head.request.injEq,Head.abort.injEq,Head.step.injEq] at same
  all_goals first | obtain ⟨rfl,x,y⟩ := same | skip
  all_goals simp [Observed,Certified.Observed,feed,Image.feed,Item.read,Windows.Item.read,
    Windows.saved_eq, *]

/-- Array safety includes the validity of *all* reachable descriptors.
A feed may be any valid representation. Via `send_valid` this quantifies
over all original packets, including higher-order and multi-shot ones. -/
def Prefix : Nat → CoreComp n Key → State n Key → Prop
  | 0, _, s => s.Valid
  | depth+1, c, s => s.Valid ∧ ∀ extra,
    let h := drive R extra s
    h.Valid ∧ Observed R api c h ∧
    (∀ u, h = .step u → Prefix depth c u) ∧
    ∀ f d, FeedValid f → Allowed R api c h.read (decode f) d →
      ∃ u, feed R h f = some u ∧ Prefix depth d u

omit [DecidableEq Key] in
private theorem next_iff (A : State n Key → Prop) (B : Windows.State n Key Word → Prop)
    {p : Pulse n Key} {q : Windows.Pulse n Key Word}
    (valid : p.Valid) (same : p.read = q.read)
    (ih : ∀ {u v}, State.Valid u → u.read = Windows.State.read v → (A u ↔ B v)) :
    (∀ u, p = .step u → A u) ↔ (∀ v, q = .step v → B v) := by
  cases p <;> cases q <;> simp only [Pulse.read,Windows.Pulse.read] at same <;>
    try contradiction
  all_goals simp
  exact ih valid (Head.step.inj same)

theorem prefix_iff (depth : Nat) (c : CoreComp n Key) (vs : s.Valid) (same : s.read = t.read) :
    Prefix R api depth c s ↔ Certified.Prefix R.table.tree api depth c t := by
  induction depth generalizing s t c with
  | zero => exact iff_true_intro vs
  | succ depth ih =>
    rw [Prefix,Certified.Prefix,and_iff_right vs]
    apply forall_congr'
    intro extra
    have eq := drive_image R extra vs same
    have valid := (drive_spec R extra s vs).1
    generalize drive R extra s = p at eq valid ⊢
    generalize Image.drive R.table.tree extra t = q at eq ⊢
    rw [and_iff_right valid]
    refine and_congr (observed_iff R api c eq)
      (and_congr (next_iff _ _ valid eq (fun h link => ih c h link)) ?_)
    constructor
    · intro respond g d legal
      have req := (allowed_iff R api).mpr legal
      rw [← eq,← decode_send (Windows.decode g)] at req
      obtain ⟨u,hit,ok⟩ := respond _ d (send_valid _) req
      have link := feed_image R eq (decode_send (Windows.decode g))
      rw [hit,Option.map_some] at link
      obtain ⟨v,back,read⟩ := Option.map_eq_some_iff.mp link.symm
      exact ⟨v,back,(ih d (feed_valid R valid (send_valid _) hit) read.symm).mp ok⟩
    · intro respond f d vf legal
      rw [eq,← Windows.decode_translate (decode f)] at legal
      obtain ⟨v,hit,ok⟩ := respond _ d ((allowed_iff R api).mp legal)
      have link := feed_image R eq (Windows.decode_translate (decode f)).symm
      rw [hit,Option.map_some] at link
      obtain ⟨u,back,read⟩ := Option.map_eq_some_iff.mp link
      exact ⟨u,back,(ih d (feed_valid R valid vf back) read).mpr ok⟩

def SafePrefix (depth : Nat) (result : Option (State n Key))
    (a : CoreType n Key) (row : RecursiveRows.SetRow n Key) :=
  ∃ s, result = some s ∧ Prefix R api depth (a,row) s

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical
