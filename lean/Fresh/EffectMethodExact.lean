import Fresh.EffectMethodSelect

/-! The result depends only on membership. In particular two different
    acts with the same target declaration still give different candidates. -/
namespace Fresh.Effect.Dot.Site
open Yulang.Methods
variable (s : Site) (ps : List Nat)

def Answers (has : Nat → Prop) : Selection Target → Prop
  | .missing => ∀ t, ¬ s.Eligible has t
  | .unique t => s.Eligible has t ∧ ∀ u, s.Eligible has u → u = t
  | .ambiguous => ∃ a b, s.Eligible has a ∧ s.Eligible has b ∧ a ≠ b

theorem resolve_exact {has : Nat → Prop} (mem : ∀ p, p ∈ ps ↔ has p) (v) :
    s.resolve ps = v ↔ s.Answers has v := by
  have h (t) : t ∈ s.choices ps ↔ s.Eligible has t := by
    rw [choices_exact,show (· ∈ ps) = has from funext fun p => propext (mem p)]
  cases v with
  | missing => simp only [resolve,select_missing_iff,h,Answers]
  | unique => simp only [resolve,select_unique_iff,Unique,h,Answers]
  | ambiguous =>
    simp only [resolve,select_ambiguous_iff,Ambiguous,h,Answers]
    exact ⟨fun ⟨a,ha,b,hb,e⟩ => ⟨a,b,ha,hb,e⟩,fun ⟨a,b,ha,hb,e⟩ => ⟨a,ha,b,hb,e⟩⟩

theorem congr {qs : List Nat} (same : ∀ p, p ∈ ps ↔ p ∈ qs) :
    s.resolve ps = s.resolve qs := by
  rw [resolve_exact s ps same,← resolve_exact s qs (fun _ => Iff.rfl)]

theorem row_exact (x : Groups n) (z v) :
    s.resolve (parents x z) = v ↔
      s.Answers (fun p => ∃ op, x.Has (origin z.zone ⟨p,op⟩)) v :=
  s.resolve_exact _ (parents_exact x z) v

def inferred (e : Source [] a) : Option (Selection Target) :=
  e.lower.map fun plan => s.resolve (parents plan.rows (home _))

theorem inferred_exact (e : Source [] a) (v) :
    s.inferred e = some v ↔ ∃ plan, e.lower = some plan ∧
      s.Answers (fun p => ∃ op, plan.rows.Has (raw ⟨p,op⟩)) v := by
  unfold inferred
  rw [Option.map_eq_some_iff]
  apply exists_congr
  intro p
  apply and_congr_right'
  exact s.row_exact p.rows (home _) v

def known (facts : List Block.Fact) (i : Nat) :=
  (Block.read facts i).filterMap fun
    | .known p => some p
    | .tail _ => none

theorem known_exact (facts i p) :
    p ∈ known facts i ↔ (i,Block.Head.known p) ∈ facts := by
  rw [known,List.mem_filterMap,← Block.read_exact]
  constructor
  · rintro ⟨h,m,e⟩
    cases h <;> cases e
    exact m
  · intro h; exact ⟨_,h,rfl⟩

/-- Query only concrete parents forced by a recursive row block.
    Later substitutions for its symbolic tails cannot pick a new target. -/
theorem finish_exact {ds ps facts} (ok : Block.finish ds = some (ps,facts)) (i v) :
    s.resolve (known facts i) = v ↔
      s.Answers (fun p => Block.Forced (Block.observe ps) (i,.known p)) v := by
  apply s.resolve_exact
  intro p
  rw [known_exact,((Block.finish_exact ..).mp ok).2.2,Block.snapshot_exact]

theorem reordered {ds es : List Block.Member} (same : ∀ d, d ∈ ds ↔ d ∈ es) (i) :
    s.resolve (known (Block.snapshot ds) i) = s.resolve (known (Block.snapshot es) i) := by
  apply s.congr
  intro p
  rw [known_exact,known_exact,Block.snapshot_exact,Block.snapshot_exact,Block.forced_congr same]

end Fresh.Effect.Dot.Site
