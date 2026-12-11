import Goal.SubtypeWitness
import Goal.Lexical
import Goal.SharedFields
import Goal.GraphFreeDemand
import Std.Data.TreeMap.Raw.Lemmas
import Std.Data.TreeMap.Raw.WF

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.JoinCallableProposal

open Lexical

namespace AssignmentTable

/-- All slots mentioned by one authored row, in either polarity. Only
these witnesses may be overwritten by one step. -/
def rowKeys {n : Nat} : Bound (Fin n) → List Nat
  | .subtype p q => GraphFreeDemand.keys p ++ GraphFreeDemand.keys q
  | .accepts p q => GraphFreeDemand.keys p ++ GraphFreeDemand.keys q

def SameAt {n : Nat} (a b : Assignment n) (i : Fin n) : Prop :=
  ∀ p, a p i = b p i

def Outside {n : Nat} (f : Assignment n → Bound (Fin n) → Assignment n) : Prop :=
  ∀ a b (i : Fin n), i.val ∉ rowKeys b → SameAt (f a b) a i

/-- Use the raw purely executable tree with well-formedness proved
separately. Storing the proof-carrying standard wrapper here would
introduce a transitive choice dependency into public inference. -/
abbrev Table := Std.TreeMap.Raw Nat (MonoTy × Demand) compare

def read {n : Nat} (m : Table) : Assignment n :=
  fun p i => match m[i.val]? with
  | none => .any
  | some v => match p with | .producer => v.1 | .demand => v.2

/-- Commit the updated views only at names from the authored row.
Every lookup in `next` reads the prior table; inserting a field cannot
make another field of this same row read the partially updated table. -/
private def patch {n : Nat} (next : Assignment n) (ks : List Nat) (m : Table) : Table :=
  ks.foldl (fun t k =>
    if h : k < n then t.insert k (next .producer ⟨k,h⟩,next .demand ⟨k,h⟩) else t) m

private theorem patch_wf {n : Nat} (next : Assignment n) (ks : List Nat) (m : Table)
    (well : m.WF) : (patch next ks m).WF := by
  induction ks generalizing m with
  | nil => exact well
  | cons k ks ih =>
    change (patch next ks (if h : k<n then m.insert k (next .producer ⟨k,h⟩,next .demand ⟨k,h⟩) else m)).WF
    apply ih
    split
    · exact Std.TreeMap.Raw.WF.insert well
    · exact well

private theorem lookup_patch {n : Nat} (next : Assignment n) (ks : List Nat) (m : Table)
    (well : m.WF) (i : Fin n) :
    (patch next ks m)[i.val]? =
      if i.val ∈ ks then some (next .producer i,next .demand i) else m[i.val]? := by
  induction ks generalizing m with
  | nil => simp [patch]
  | cons k ks ih =>
    change (patch next ks (if h : k<n then m.insert k (next .producer ⟨k,h⟩,next .demand ⟨k,h⟩) else m))[i.val]? = _
    have keep : (if h : k<n then m.insert k (next .producer ⟨k,h⟩,next .demand ⟨k,h⟩) else m).WF := by
      split
      · exact Std.TreeMap.Raw.WF.insert well
      · exact well
    rw [ih _ keep]
    by_cases mTail : i.val ∈ ks
    · simp [mTail]
    · by_cases same : k = i.val
      · subst k
        simp [mTail,i.isLt,Std.TreeMap.Raw.getElem?_insert_self well]
      · have reverse : i.val ≠ k := Ne.symm same
        simp only [List.mem_cons,mTail,or_false,reverse,ite_false]
        split
        · simp [Std.TreeMap.Raw.getElem?_insert well,same]
        · rfl

def pass {n : Nat} (m : Table) (f : Assignment n → Bound (Fin n) → Assignment n)
    (bs : List (Bound (Fin n))) : Table :=
  bs.foldl (fun m b => patch (f (read m) b) (rowKeys b) m) m

theorem pass_wf {n : Nat} (m : Table) (f : Assignment n → Bound (Fin n) → Assignment n)
    (bs : List (Bound (Fin n))) (well : m.WF) : (pass m f bs).WF := by
  induction bs generalizing m with
  | nil => exact well
  | cons b bs ih => exact ih _ (patch_wf _ _ _ well)

/-- Row-local materialization is pointwise exact, including outside
the written support. A missing key denotes the untouched all-top value. -/
theorem read_pass {n : Nat} (m : Table) (f : Assignment n → Bound (Fin n) → Assignment n)
    (out : Outside f) (bs : List (Bound (Fin n))) (well : m.WF) :
    read (n := n) (pass m f bs) = bs.foldl f (read m) := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih =>
    let next := f (read m) b
    have cut : read (patch next (rowKeys b) m) = next := by
      funext p i
      unfold read
      rw [lookup_patch _ _ _ well]
      by_cases used : i.val ∈ rowKeys b
      · cases p <;> simp [used]
      · have stays := out (read m) b i used p
        simp only [used,ite_false]
        exact stays.symm
    change read (pass (patch next (rowKeys b) m) f bs) = bs.foldl f next
    rw [ih _ (patch_wf _ _ _ well),cut]

end AssignmentTable

/-- Count the callable arms of a written producer join. The empty join
(built out of bottom leaves) does not itself identify a callable input.
A parameter or any other non-callable written leaf defers this proposal. -/
def arrowLeaves {α : Type} : Ty α .producer → Option Nat
  | .never => some 0
  | .arrow _ _ => some 1
  | .union l r => do
    let a ← arrowLeaves l
    let b ← arrowLeaves r
    some (a+b)
  | _ => none

def joinedArgumentKey {n : Nat} : Bound (Fin n) → Option (Fin n)
  | .accepts p@(.union _ _) (.param k) =>
    if (arrowLeaves p).any (fun n => 2 ≤ n) then some k else none
  | _ => none

private def install {n : Nat} (a : Assignment n) (key : Fin n)
    (value : MonoTy) : Assignment n :=
  fun p i => if i.val = key.val then
    match p with
    | .producer => value
    | .demand => PolarView.demandView value
  else a p i

private theorem install_at_other_key {n : Nat} (a : Assignment n) (key i : Fin n)
    (ty : MonoTy) (outside : i.val ≠ key.val) (p : Polarity) :
    install a key ty p i = a p i := by
  simp [install,outside]

private theorem joined_argument_key_is_demand {n : Nat} (source : Ty (Fin n) .producer)
    (demand : Ty (Fin n) .demand) (key : Fin n)
    (found : joinedArgumentKey (.accepts source demand) = some key) : demand = .param key := by
  cases source <;> cases demand <;> try simp [joinedArgumentKey] at found
  case union.param a b k => exact congrArg Ty.param found.2

private theorem install_compatible {n : Nat} (a : Assignment n) (key : Fin n)
    (value : MonoTy) (good : Intro.Compatible a) :
    Intro.Compatible (install a key value) := by
  intro i c depth q seen
  by_cases here : i.val = key.val
  · simp only [install, here, ite_true] at seen ⊢
    exact PolarView.demandView_guarantees _ _ _ _ seen
  · simp only [install, here, ite_false] at seen ⊢
    exact good _ _ _ _ seen

/-- Seed one common callable view before any identity relay. The simple
arrow is a guess, not an assertion that every joined function accepts it. -/
def seed {n : Nat} (a : Assignment n) (b : Bound (Fin n)) : Assignment n :=
  match joinedArgumentKey b with
  | none => a
  | some i => install a i (.arrow .any .any)

theorem seed_outside {n : Nat} :
    AssignmentTable.Outside (n := n) seed := by
  intro a b i outside
  cases b with
  | subtype l r => intro p; rfl
  | accepts source demand =>
    cases found : joinedArgumentKey (.accepts source demand) with
    | none => intro p; simp [seed,found]
    | some key =>
      have form := joined_argument_key_is_demand source demand key found
      have clear : i.val ≠ key.val := by
        simp [AssignmentTable.rowKeys,form,GraphFreeDemand.keys] at outside
        exact outside.2
      intro p
      simpa only [seed,found] using install_at_other_key a key i (.arrow .any .any) clear p

private theorem seed_compatible {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (good : Intro.Compatible a) : Intro.Compatible (seed a b) := by
  unfold seed
  split
  · exact good
  · exact install_compatible _ _ _ good

/-- The shared formal slot has both polarities in the written identity
edge. Replay the same callable at the formal and result endpoints;
never change the actual producer/demand constraints or returned scheme. -/
def replay {n : Nat} (a : Assignment n) : Bound (Fin n) → Assignment n
  | .subtype (.arrow (.param formal) (.param result)) (.arrow (.param input) (.param output)) =>
    if formal.val = result.val then
      match a .producer input with
      | f@(.arrow _ _) | f@(.record _) => install (install a formal f) output f
      | _ => a
    else a
  | _ => a

theorem replay_outside {n : Nat} :
    AssignmentTable.Outside (n := n) replay := by
  intro a b i outside
  unfold replay
  split
  · rename_i formal result input output
    have abs : i.val ≠ formal.val ∧ i.val ≠ output.val := by
      simp [AssignmentTable.rowKeys,GraphFreeDemand.keys] at outside
      exact ⟨outside.1,outside.2.2.2⟩
    split
    · split <;> intro p <;> first | rfl | simp only [install_at_other_key _ _ _ _ abs.2 p, install_at_other_key _ _ _ _ abs.1 p]
    · intro p; rfl
  · intro p; rfl

private theorem replay_compatible {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (good : Intro.Compatible a) : Intro.Compatible (replay a b) := by
  unfold replay
  split
  · split
    · split <;> first | exact install_compatible _ _ _ (install_compatible _ _ _ good) | exact good
    · exact good
  · exact good

private theorem fold_compatible {n : Nat} (f : Assignment n → Bound (Fin n) → Assignment n)
    (step : ∀ a b, Intro.Compatible a → Intro.Compatible (f a b))
    (bounds : List (Bound (Fin n))) (a : Assignment n) (good : Intro.Compatible a) :
    Intro.Compatible (bounds.foldl f a) := by
  induction bounds generalizing a with
  | nil => exact good
  | cons b bs ih => exact ih _ (step _ _ good)

def propose (s : Scheme) (initial : Assignment s.parameters) : Assignment s.parameters :=
  s.bounds.foldl replay (s.bounds.foldl seed initial)

theorem propose_compatible (s : Scheme) (initial : Assignment s.parameters)
    (good : Intro.Compatible initial) : Intro.Compatible (propose s initial) :=
  fold_compatible replay replay_compatible _ _ (fold_compatible seed seed_compatible _ _ good)

/-- A second candidate keeps the common domain discovered from the
actual callable branches. Its result view is top only for this witness;
every original bound and the original result scheme are retained. -/
def seedCommon {n : Nat} (a : Assignment n) (b : Bound (Fin n)) : Assignment n :=
  match b,joinedArgumentKey b with
  | .accepts actual _,some i =>
    match ArrowUnion.prepare (actual.subst a) with
    | .arrow d _ => install a i (.arrow d .any)
    | _ => a
  | _,_ => a

theorem seed_common_outside {n : Nat} :
    AssignmentTable.Outside (n := n) seedCommon := by
  intro a b i outside
  cases b with
  | subtype l r => intro p; rfl
  | accepts source demand =>
    cases found : joinedArgumentKey (.accepts source demand) with
    | none => intro p; simp [seedCommon,found]
    | some key =>
      have form := joined_argument_key_is_demand source demand key found
      have clear : i.val ≠ key.val := by
        simp [AssignmentTable.rowKeys,form,GraphFreeDemand.keys] at outside
        exact outside.2
      unfold seedCommon
      simp only [found]
      cases ArrowUnion.prepare (source.subst a) <;> intro p <;>
        first | rfl | exact install_at_other_key _ _ _ _ clear _

private theorem seed_common_compatible {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (valid : Intro.Compatible a) : Intro.Compatible (seedCommon a b) := by
  unfold seedCommon
  split
  · split
    · exact install_compatible _ _ _ valid
    · exact valid
  · exact valid

def proposeCommon (s : Scheme) (initial : Assignment s.parameters) : Assignment s.parameters :=
  s.bounds.foldl replay (s.bounds.foldl seedCommon initial)

theorem propose_common_compatible (s : Scheme) (initial : Assignment s.parameters)
    (valid : Intro.Compatible initial) : Intro.Compatible (proposeCommon s initial) :=
  fold_compatible replay replay_compatible _ _
    (fold_compatible seedCommon seed_common_compatible _ _ valid)

def recordLeaves {α : Type} : Ty α .producer → Option Nat
  | .never => some 0
  | .record _ => some 1
  | .union l r => do
      let a ← recordLeaves l
      let b ← recordLeaves r
      some (a+b)
  | _ => none

def joinedRecordKey {n : Nat} : Bound (Fin n) → Option (Fin n)
  | .accepts p@(.union _ _) (.param k) =>
    if (recordLeaves p).any (fun n => 2 ≤ n) then some k else none
  | _ => none

/-- The first normalization exposes the common record. That operation can
leave new joins in the payloads; the second exposes callable fields for
the existing application replay. This is only a candidate assignment. -/
def seedRecord {n : Nat} (a : Assignment n) (b : Bound (Fin n)) : Assignment n :=
  match b,joinedRecordKey b with
  | .accepts source _,some key =>
    match ArrowUnion.prepare (ArrowUnion.prepare (source.subst a)) with
    | record@(.record _) => install a key record
    | _ => a
  | _,_ => a

private theorem joined_record_key_is_demand {n : Nat} (source : Ty (Fin n) .producer)
    (demand : Ty (Fin n) .demand) (key : Fin n)
    (found : joinedRecordKey (.accepts source demand) = some key) : demand = .param key := by
  cases source <;> cases demand <;> try simp [joinedRecordKey] at found
  case union.param a b k => exact congrArg Ty.param found.2

theorem seed_record_outside {n : Nat} :
    AssignmentTable.Outside (n := n) seedRecord := by
  intro a b i outside
  cases b with
  | subtype l r => intro p; rfl
  | accepts source demand =>
    cases found : joinedRecordKey (.accepts source demand) with
    | none => intro p; simp [seedRecord,found]
    | some key =>
      have form := joined_record_key_is_demand source demand key found
      have clear : i.val ≠ key.val := by
        simp [AssignmentTable.rowKeys,form,GraphFreeDemand.keys] at outside
        exact outside.2
      unfold seedRecord
      simp only [found]
      cases ArrowUnion.prepare (ArrowUnion.prepare (source.subst a)) <;> intro p <;>
        first | rfl | exact install_at_other_key _ _ _ _ clear _

private theorem seed_record_compatible {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (valid : Intro.Compatible a) : Intro.Compatible (seedRecord a b) := by
  unfold seedRecord
  split
  · split
    · exact install_compatible _ _ _ valid
    · exact valid
  · exact valid

def proposeRecord (s : Scheme) (initial : Assignment s.parameters) : Assignment s.parameters :=
  s.bounds.foldl replay (s.bounds.foldl seedRecord initial)

theorem propose_record_compatible (s : Scheme) (initial : Assignment s.parameters)
    (valid : Intro.Compatible initial) : Intro.Compatible (proposeRecord s initial) :=
  fold_compatible replay replay_compatible _ _
    (fold_compatible seedRecord seed_record_compatible _ _ valid)

/-- Propagate first-visible fields of the concrete incoming record
through a written formal demand. This only installs coherent candidates:
omitted fields and conflicts are still checked in the original packet. -/
def learnFormal {n : Nat} : Nat → Assignment n → Ty (Fin n) .demand → MonoTy → Assignment n
  | 0,a,_,_ => a
  | fuel+1,a,need,actual =>
    match need,ArrowUnion.prepare actual with
    | .param i,t => install a i t
    | .inter l r,t => learnFormal fuel (learnFormal fuel a l t) r t
    | .record requirement,.record fields =>
      (SharedRecordCertificate.fieldLabels requirement).foldl (fun before label =>
        match SharedRecordCertificate.readField requirement label, CastExtension.fieldAt fields label with
        | some wants,some supplied => learnFormal fuel before wants supplied
        | _,_ => before) a
    | _,_ => a

private theorem learn_compatible {n : Nat} (fuel : Nat) (a : Assignment n)
    (need : Ty (Fin n) .demand) (actual : MonoTy) (good : Intro.Compatible a) :
    Intro.Compatible (learnFormal fuel a need actual) := by
  induction fuel generalizing a need actual with
  | zero => exact good
  | succ fuel ih =>
    unfold learnFormal
    split
    · exact install_compatible _ _ _ good
    · exact ih _ _ _ (ih _ _ _ good)
    · rename_i requirement fields _
      have step (before : Assignment n) (label : Nat) (ok : Intro.Compatible before) :
          Intro.Compatible (match SharedRecordCertificate.readField requirement label,
              CastExtension.fieldAt fields label with
            | some wants,some supplied => learnFormal fuel before wants supplied
            | _,_ => before) := by
        split
        · exact ih _ _ _ ok
        · exact ok
      generalize SharedRecordCertificate.fieldLabels requirement = labels
      induction labels generalizing a with
      | nil => exact good
      | cons label tail iterate => exact iterate _ (step _ _ good)
    · exact good

private theorem read_field_node_lt {α : Type} {p : Polarity} (fs : RecordTy α p)
    (label : Nat) (payload : Ty α p) (h : SharedRecordCertificate.readField fs label = some payload) :
    GroundCheck.nodeCount payload < GroundCheck.fieldCount fs := by
  revert label payload
  apply RecordTy.rec
    (motive_1 := fun _ _ => True)
    (motive_2 := fun _ r => ∀ k payload, SharedRecordCertificate.readField r k = some payload →
      GroundCheck.nodeCount payload < GroundCheck.fieldCount r)
    (t := fs)
  all_goals try (intros; exact True.intro)
  case nil => intro _ l t h; simp [SharedRecordCertificate.readField] at h
  case cons =>
    intro mode key head tail _ ih label payload h
    simp only [SharedRecordCertificate.readField] at h
    by_cases same : key = label
    · have eq : head = payload := by simpa [same] using h
      subst payload
      simp only [GroundCheck.fieldCount]
      omega
    · have small := ih label payload (by simpa [same] using h)
      simp only [GroundCheck.fieldCount]
      omega

private theorem count_pos {α : Type} {p : Polarity} (t : Ty α p) :
    0 < GroundCheck.nodeCount t := by
  cases t <;> simp [GroundCheck.nodeCount] <;> omega

private theorem read_field_keys {n : Nat} {p : Polarity} (fs : RecordTy (Fin n) p)
    (label : Nat) (payload : Ty (Fin n) p) (h : SharedRecordCertificate.readField fs label = some payload)
    {k : Nat} (used : k ∈ GraphFreeDemand.keys payload) :
    k ∈ GraphFreeDemand.rowKeys fs := by
  revert label payload
  apply RecordTy.rec
    (motive_1 := fun _ _ => True)
    (motive_2 := fun _ r => ∀ l t, SharedRecordCertificate.readField r l = some t →
      k ∈ GraphFreeDemand.keys t → k ∈ GraphFreeDemand.rowKeys r)
    (t := fs)
  all_goals try (intros; exact True.intro)
  case nil => intro _ _ _ h; simp [SharedRecordCertificate.readField] at h
  case cons =>
    intro _ key head tail _ ih label payload h hit
    by_cases same : key = label
    · have eq : head = payload := by simpa [SharedRecordCertificate.readField,same] using h
      subst payload
      exact List.mem_append_left _ hit
    · exact List.mem_append_right _ (ih label payload (by simpa [SharedRecordCertificate.readField,same] using h) hit)

private theorem learn_formal_outside {n : Nat} (fuel : Nat) (a : Assignment n)
    (d : Ty (Fin n) .demand) (actual : MonoTy) (i : Fin n)
    (outside : i.val ∉ GraphFreeDemand.keys d) :
    AssignmentTable.SameAt (learnFormal fuel a d actual) a i := by
  induction fuel generalizing a d actual with
  | zero => intro p; rfl
  | succ fuel ih =>
    unfold learnFormal
    split
    · intro p
      exact install_at_other_key _ _ _ _ (by simpa [GraphFreeDemand.keys] using outside) _
    · rename_i l r
      have avoid : i.val ∉ GraphFreeDemand.keys l ∧ i.val ∉ GraphFreeDemand.keys r := by
        simpa [GraphFreeDemand.keys] using outside
      intro p
      exact (ih _ _ _ avoid.2 p).trans (ih _ _ _ avoid.1 p)
    · rename_i needed supplied _
      have avoid : i.val ∉ GraphFreeDemand.rowKeys needed := outside
      let f : Assignment n → Nat → Assignment n := fun model label =>
        match SharedRecordCertificate.readField needed label, CastExtension.fieldAt supplied label with
        | some ask,some got => learnFormal fuel model ask got
        | _,_ => model
      have step (model : Assignment n) (label : Nat) :
          AssignmentTable.SameAt (f model label) model i := by
        unfold f
        split
        · rename_i ask got found _
          exact ih _ _ _ (fun used => avoid (read_field_keys needed label ask found used))
        · intro p; rfl
      change AssignmentTable.SameAt ((SharedRecordCertificate.fieldLabels needed).foldl f a) a i
      generalize SharedRecordCertificate.fieldLabels needed = labels
      induction labels generalizing a with
      | nil => intro p; rfl
      | cons l ls ihls => intro p; exact (ihls _ p).trans (step _ l p)
    · intro p; rfl

/-- For the record-formal candidate, the current authored demand supplies a
sufficient budget. Every recursive call reads a proper subexpression of it.
The normalizer for the accompanying producer need not be idempotent. -/
theorem learn_formal_budget_stable {n : Nat} (f g : Nat) (a : Assignment n)
    (need : Ty (Fin n) .demand) (actual : MonoTy)
    (suffF : GroundCheck.nodeCount need ≤ f)
    (suffG : GroundCheck.nodeCount need ≤ g) :
    learnFormal f a need actual = learnFormal g a need actual := by
  induction f generalizing g a need actual with
  | zero => have h := count_pos need; omega
  | succ f ih =>
    cases g with
    | zero => have h := count_pos need; omega
    | succ g =>
      simp only [learnFormal]
      generalize ArrowUnion.prepare actual = ready
      cases need <;> try rfl
      case inter left right =>
        change learnFormal f (learnFormal f a left ready) right ready =
          learnFormal g (learnFormal g a left ready) right ready
        simp only [GroundCheck.nodeCount] at suffF suffG
        have l := ih g a left ready (by omega) (by omega)
        rw [l]
        apply ih g <;> omega
      case record needed =>
        cases ready <;> try rfl
        case record offered =>
          change (SharedRecordCertificate.fieldLabels needed).foldl _ a = (SharedRecordCertificate.fieldLabels needed).foldl _ a
          apply congrArg (fun step => (SharedRecordCertificate.fieldLabels needed).foldl step a)
          funext before label
          cases has : SharedRecordCertificate.readField needed label with
          | none => rfl
          | some ask =>
            cases offer : CastExtension.fieldAt offered label with
            | none => rfl
            | some got =>
              have fewer := read_field_node_lt needed label ask has
              simp only [GroundCheck.nodeCount] at suffF suffG
              exact ih g before ask got (by omega) (by omega)

def relayFormalRecord {n : Nat} (a : Assignment n) : Bound (Fin n) → Assignment n
  | .subtype (.arrow input result) (.arrow (.param slot) (.param out)) =>
    match a .producer slot with
    | supplied@(.record _) =>
      let aligned := learnFormal (GroundCheck.nodeCount input) a input supplied
      install aligned out (result.subst aligned)
    | _ => a
  | _ => a

theorem relay_formal_record_outside {n : Nat} :
    AssignmentTable.Outside (n := n) relayFormalRecord := by
  intro a b i outside
  unfold relayFormalRecord
  split
  · rename_i input result slot out
    have avoid : i.val ∉ GraphFreeDemand.keys input ∧ i.val ≠ out.val := by
      simp [AssignmentTable.rowKeys,GraphFreeDemand.keys] at outside
      exact ⟨outside.1,outside.2.2.2⟩
    split
    · intro p
      rw [install_at_other_key _ _ _ _ avoid.2,learn_formal_outside _ _ _ _ _ avoid.1]
    · intro p; rfl
  · intro p; rfl

theorem relay_formal_record_compatible {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (valid : Intro.Compatible a) : Intro.Compatible (relayFormalRecord a b) := by
  unfold relayFormalRecord
  split
  · split
    · exact install_compatible _ _ _ (learn_compatible _ _ _ _ valid)
    · exact valid
  · exact valid

/-- The two record proposals have work only on authored joined records.
Packet width and row count are not evidence against trying them. -/
def eligibleRecord (s : Scheme) : Bool :=
  s.bounds.any (fun bound => (joinedRecordKey bound).isSome)

/-- The shape test is about the written union, not packet dimensions. -/
def eligible (s : Scheme) : Bool :=
    s.bounds.any (fun edge => (joinedArgumentKey edge).isSome)

end Yulang.Goal.JoinCallableProposal
