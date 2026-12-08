import Goal.SharedFields
import Goal.Records
import Goal.Lexical

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphDemandStructure

open SharedRecordCertificate

def missing {α : Type} : Bound α := .accepts .any (.record .nil)

private theorem missing_is_false {α : Type}
    (a : (p : Polarity) → α → Ty Empty p) : ¬ Apply.Holds a (missing : Bound α) := by
  intro yes
  exact yes 0 .records True.intro

def fieldCheck {α : Type} (source : RecordTy α .producer)
    (target : RecordTy α .demand) (label : Nat) : Bound α :=
  match readField target label with
  | none => .accepts .never .any
  | some need =>
    match readField source label with
    | none => missing
    | some value => .accepts value need

def recordChecks {α : Type} (source : RecordTy α .producer) (target : RecordTy α .demand) : List (Bound α) :=
  (fieldLabels target).map (fieldCheck source target)

theorem record_exact {α : Type} (source : RecordTy α .producer)
    (target : RecordTy α .demand) (a : (p : Polarity) → α → Ty Empty p) :
    Apply.Holds a (.accepts (.record source) (.record target)) ↔
      ∀ b ∈ recordChecks source target, Apply.Holds a b := by
  change Accepts CastTable.empty (.record (source.subst a)) (.record (target.subst a)) ↔ _
  rw [RecordOrder.record_acceptance]
  constructor
  · intro respects b seen
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp seen
    cases wanted : readField target l with
    | none =>
      rw [fieldCheck,wanted]
      exact FunctionOrder.acceptsAny _ _
    | some need =>
      have hasNeed : CastExtension.fieldAt (target.subst a) l = some (need.subst a) := by
        simp only [read_walks_with_subst,wanted,Option.map_some]
      obtain ⟨give,found,available⟩ := respects l _ hasNeed
      cases present : readField source l with
      | none => simp only [read_walks_with_subst,present,Option.map_none] at found; contradiction
      | some value =>
        simp only [read_walks_with_subst,present,Option.map_some,Option.some.injEq] at found
        rw [fieldCheck,wanted,present]
        simpa only [Apply.Holds,found] using available
  · intro all l need required
    cases wanted : readField target l with
    | none => simp only [read_walks_with_subst,wanted,Option.map_none] at required; contradiction
    | some field =>
      simp only [read_walks_with_subst,wanted,Option.map_some,Option.some.injEq] at required
      subst need
      have inList : fieldCheck source target l ∈ recordChecks source target :=
        List.mem_map.mpr ⟨l,read_label target l field wanted,rfl⟩
      have got := all _ inList
      cases present : readField source l with
      | none =>
        rw [fieldCheck,wanted,present] at got
        exact False.elim (missing_is_false a got)
      | some value =>
        rw [fieldCheck,wanted,present] at got
        exact ⟨value.subst a,by simp [read_walks_with_subst,present],got⟩

/-- The frozen demand checker uses the empty cast table on both domain
checks. The argument probe itself isolates the necessary domain test;
a bottom argument isolates the output. -/
theorem arrow_acceptance (input : Demand) (value argument : MonoTy) (output : Demand) :
    Accepts CastTable.empty (.arrow input value) (.arrow argument output) ↔
      Accepts CastTable.empty argument input ∧ Accepts CastTable.empty value output := by
  constructor
  · intro h
    refine ⟨?_,FunctionOrder.arrow_output _ _ _ _ _ h⟩
    intro k q tested
    exact (h (k+1) (.call argument .trivial)
      ⟨fun _ observed => observed,CastExtension.triv CastTable.empty (k+1) output⟩).1 q tested
  · rintro ⟨d,r⟩
    exact FunctionOrder.arrow_accepts_intro _ _ _ _ _ d r

def step {n : Nat} : Bound (Fin n) → Option (List (Bound (Fin n)))
  | .accepts src (.inter l r) => some [.accepts src l,.accepts src r]
  | .accepts (.arrow input result) (.arrow argument output) =>
    some [.accepts argument input,.accepts result output]
  | .accepts (.record source) (.record target) => some (recordChecks source target)
  | _ => none

theorem step_exact {n : Nat} (b : Bound (Fin n)) (rows : List (Bound (Fin n)))
    (expanded : step b = some rows) (a : Lexical.Assignment n) :
    Apply.Holds a b ↔ ∀ c ∈ rows, Apply.Holds a c := by
  unfold step at expanded
  split at expanded
  · cases expanded
    simpa only [Apply.Holds,Ty.subst,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
      forall_eq] using Order.accepts_inter_iff _ _ _ _
  · rename_i input result argument output
    cases expanded
    have h := arrow_acceptance (input.subst a) (result.subst a) (argument.subst a) (output.subst a)
    refine h.trans ?_
    constructor
    · rintro ⟨d,r⟩ b seen
      rcases List.mem_cons.mp seen with rfl | tail
      · exact d
      · have eq := List.mem_singleton.mp tail
        subst b
        exact r
    · intro all
      exact ⟨all (.accepts argument input) (by simp),all (.accepts result output) (by simp)⟩
  · cases expanded
    exact record_exact _ _ a
  · contradiction

#print axioms record_exact
#print axioms arrow_acceptance
#print axioms step_exact

end Yulang.Goal.GraphDemandStructure
