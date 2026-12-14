import Fresh.ScriptCollectorCheck
import Fresh.ConditionOptional

/-! §3.6, §5.9. Connect the filtered graph of a unary guard to
    the signed occurrences in the operational junction semantics.
    The value slice runs from the caller's Boolean to the guard.
    There is no independent effect source in the body. -/
namespace Fresh.Effect.ScriptRows.Guard
open CollectorCheck Yulang.JunctionEffects Yulang.SignatureRequests
open Fresh.Condition.Optional (Arm)
variable {n : Nat} {A : Type} {ext : Yulang.SignatureRequests.Signature Key}

structure Ops where
  disj : Key
  conj : Key
  finish : Key

def Ops.keys (s : Ops) := [s.disj,s.conj,s.finish]

def Ops.decode (s : Ops) (k : Key) : Operation Key :=
  if k = s.disj then .disjoin else if k = s.conj then .conjoin
  else if k = s.finish then .finish else .external k

variable (r : Report) (s : Ops)

def check := r.check && decide s.keys.Nodup &&
  Report.agrees r.removed (s.keys.filter r.mask.allows)

def encode (x : Mark n) : Yulang.Directed.Occurrence (n+1) (Operation Key) :=
  ⟨s.decode x.key,(admit r.mask x).weight⟩

theorem capture (x : Mark n) :
    Yulang.Directed.Capturable Yulang.JunctionEffects.handled (encode r s x) ↔
      ∃ k ∈ s.keys.filter r.mask.allows, x = raw k := by
  have member (k : Key) : s.decode k ∈ Yulang.JunctionEffects.handled ↔ k ∈ s.keys := by
    unfold Ops.decode
    split
    · next a => simp [a,Ops.keys,Yulang.JunctionEffects.handled]
    split
    · next b => simp [b,Ops.keys,Yulang.JunctionEffects.handled]
    split <;> simp_all [Ops.keys,Yulang.JunctionEffects.handled]
  change (s.decode x.key ∈ Yulang.JunctionEffects.handled ∧ ∀ i, (admit r.mask x).weight i = 0) ↔ _
  rw [member]
  constructor
  · rintro ⟨m,w⟩
    obtain ⟨eq,allowed⟩ := (admit_raw r.mask x x.key).mp (Mark.ext rfl w)
    exact ⟨x.key,List.mem_filter.mpr ⟨m,allowed⟩,eq⟩
  · rintro ⟨k,m,h⟩
    obtain ⟨ok,allowed⟩ := List.mem_filter.mp m
    have eq := (admit_raw r.mask x k).mpr ⟨h,allowed⟩
    rw [eq,h]
    exact ⟨ok,fun _ => rfl⟩

def test (xs : List (Mark n)) : Condition.Effects (n+1) Key := xs.map (encode r s)

theorem passes (ok : check r s = true) (xs : List (Mark n)) (y) :
    y ∈ Yulang.Directed.residual Yulang.JunctionEffects.handled (test r s xs) ↔
      ∃ x, r.forced (fun z => z ∈ xs) x ∧ encode r s x = y := by
  simp only [check,Bool.and_eq_true,Report.agrees_iff] at ok
  rw [r.rows_exact ok.1.1]
  simp only [Yulang.Directed.residual,List.mem_filter,Bool.not_eq_true',
    decide_eq_false_iff_not,test,List.mem_map,Report.printed,ok.2]
  constructor
  · rintro ⟨⟨x,m,rfl⟩,miss⟩
    exact ⟨x,⟨m,fun k mem e => miss ((capture r s x).mpr ⟨k,List.mem_filter.mpr mem,e⟩)⟩,rfl⟩
  · rintro ⟨x,⟨m,miss⟩,rfl⟩
    refine ⟨⟨x,m,rfl⟩,?_⟩
    intro hit
    obtain ⟨k,mem,e⟩ := (capture r s x).mp hit
    exact miss k (List.mem_filter.mp mem) e

def contract (xs : List (Mark n)) (P : A → Prop) : Arm (n+1) Key A :=
  ⟨test r s xs,[],P⟩

/-- The inferred bound is necessary and sufficient across all implementations
    of the guard and the pure branch. The input need not be closed or raw. -/
theorem principal (ok : check r s = true) (xs : List (Mark n)) (P : A → Prop)
    (payload : ∀ k, Nonempty ((Yulang.JunctionEffects.signature ext).Payload k))
    {x : Condition.Expr (n+1) ext (Option A)} (witness : Condition.Optional.Program [contract r s xs P] x)
    (out : Condition.Effects (n+1) Key) (Q : Option A → Prop) :
    ((∀ m, r.forced (fun z => z ∈ xs) m → encode r s m ∈ out) ∧
      Q none ∧ ∀ a, P a → Q (some a)) ↔
      ∀ y : Condition.Expr (n+1) ext (Option A), Condition.Optional.Program [contract r s xs P] y → Condition.Optional.Fits out Q y := by
  rw [← Condition.Optional.principal payload witness]
  simp only [Condition.Optional.row,contract,List.append_nil]
  apply and_congr
  · constructor
    · intro h y m
      obtain ⟨v,b,rfl⟩ := (passes r s ok xs y).mp m
      exact h v b
    · exact fun h v b => h ((passes r s ok xs _).mpr ⟨v,b,rfl⟩)
  · simp [Option.forall,Condition.Optional.result]

def inputs : List (Mark n) := s.keys.map raw

def permitted := s.keys.all r.mask.allows

theorem local_bound (ok : check r s = true) (yes : permitted r s = true)
    {t : Condition.Stack.Code (n+1) ext} (closed : Condition.Stack.Local t) :
    Tree.BoundedBy (test r s (inputs s)) t := by
  have seen (k : Key) (m : k ∈ s.keys) :
      Yulang.Directed.raw (n := n+1) (s.decode k) ∈ test r s (inputs s) := by
    have h := (admit_raw r.mask (raw (n := n) k) k).mpr
      ⟨rfl,List.all_eq_true.mp yes k m⟩
    refine List.mem_map.mpr ⟨raw k,List.mem_map.mpr ⟨k,m,rfl⟩,?_⟩
    rw [encode,h]
    rfl
  have disj := seen s.disj (by simp [Ops.keys])
  have conj := seen s.conj (by simp [Ops.keys])
  have ret := seen s.finish (by simp [Ops.keys])
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Ops.keys,List.nodup_cons,
    List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
  simp [Ops.decode,Ne.symm ok.1.2.1.1,Ne.symm ok.1.2.1.2,Ne.symm ok.1.2.2.1] at disj conj ret
  induction closed with
  | ret => trivial
  | finish => exact ⟨ret,fun i => nomatch i⟩
  | disjoin _ _ ih => exact ⟨disj,ih⟩
  | conjoin _ _ ih => exact ⟨conj,ih⟩

def choices (ext : Yulang.SignatureRequests.Signature Key) (all : Bool) (bs : List Bool) :
    Condition.Stack.Code n ext :=
  if all then (chooseAll ext bs).map id else (chooseAny ext bs).map id

theorem execute (ok : check r s = true) (yes : permitted r s = true)
    (all : Bool) (bs : List Bool) (v : A) :
    let t := choices (n := n+1) ext all bs
    let b := if all then bs.all id else bs.any id
    Condition.Stack.Path (.eval t []) (.done b) ∧
      Condition.Optional.step (test r s (inputs s)) t (.pure v) (.pure none) =
        .pure (if b then some v else none) := by
  intro t b
  have closed : Condition.Stack.Local t := by
    cases all
    · exact Condition.Stack.any_local bs (fun x => .pure x) (fun _ => .ret _)
    · exact Condition.Stack.all_local bs (fun x => .pure x) (fun _ => .ret _)
  have typed := local_bound r s ok yes closed
  have path : Condition.Stack.Path (.eval t []) (.done b) := by
    apply (Condition.Stack.equivalence closed typed b).mpr
    rw [Condition.correct typed]
    cases all
    · exact run_any ext bs id
    · exact run_all ext bs id
  refine ⟨path,?_⟩
  rw [Condition.Optional.taken typed path]
  cases b <;> rfl

end Fresh.Effect.ScriptRows.Guard
