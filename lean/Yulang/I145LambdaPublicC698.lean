import Yulang.I145LexicalLambdaVisitC698

/-! A closed one-binder readback connects the actual row-normalized
ledger and Surface.check to all source models.  Leaving the binder slot
unrestricted means arbitrary computations, not only pure values. -/
namespace Yulang.I145.C698.Relation

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Emitter.FiniteAdapter (Ready)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I144.C693.GenericFamily (semantics fromFamily)

def Absent (k : Name n) (ls : List (Need n)) : Prop := ∀ g ∈ ls, k ∉ g.names

theorem collect_pass_absent (k : Name n) (a b : Bounds n) (g : Need n)
    (no : Absent k a.pass) (ran : collect k a g = some b) :
    Absent k b.pass := by
  unfold collect at ran
  split at ran
  · cases ran
    exact no
  · split at ran
    · rename_i absent
      cases ran
      intro x mem
      exact (List.mem_append.mp mem).elim (no x) (fun h => by
        obtain rfl := List.mem_singleton.mp h
        simpa using absent)
    · split at ran
      · split at ran
        · cases ran
          exact no
        · cases ran
      · split at ran
        · cases ran
          exact no
        · cases ran
      · cases ran

theorem fold_pass_absent (g : List (Need n)) (k : Name n) (a b : Bounds n)
    (no : Absent k a.pass) (ran : g.foldlM (collect k) a = some b) :
    Absent k b.pass := by
  induction g generalizing a with
  | nil =>
    obtain rfl := Option.some.inj ran.symm
    exact no
  | cons x xs ih =>
    cases got : collect k a x with
    | none => simp [List.foldlM_cons,got] at ran
    | some q =>
      simp only [List.foldlM_cons,got] at ran
      exact ih q (collect_pass_absent k a q x no got) ran

theorem lambda_pass_absent (k : Name n) (inner closure : Step n)
    (made : makeLambda k inner = some closure) :
    Absent k closure.needs := by
  cases h : inner.needs.foldlM (collect k) {} with
  | none => simp [makeLambda,h] at made
  | some b =>
    simp [makeLambda,h] at made
    subst closure
    exact fold_pass_absent _ _ _ b (fun _ impossible => by cases impossible) h

theorem absent_allNeeds (γ : Name n → Computation) (k : Name n) (a : Computation)
    (goals : List (Need n)) (no : Absent k goals) :
    AllNeeds (changed γ k a) goals ↔ AllNeeds γ goals := by
  exact forall_congr' (fun g => forall_congr' (fun mem => unchangedNeed γ k a g (no g mem)))

theorem only_allocated (v : Fin n → Common.Ty) (a : Computation) :
    FiniteAdapter.semantics 1 1 (fixedCap v) (fun _ => a) =
      changed (decode v (fun _ => (.bottom,Common.rowEmpty))) (localName 0) a := by
  rw [decoder_agrees,← decoded_slot_update]
  congr 1
  funext i
  cases i <;> simp [valuationOf,updateSlot,fixedCap]

theorem instantiated_lambda_ledger (table : Table n) (body : Resolved 1) (inGrammar : DataPlus body)
    (q inner : Step n) (last : Nat)
    (saw : visit table [.mono (.var (localName 0))] body 1 = some (inner,last))
    (made : makeLambda (localName 0) inner = some q) (vis : Existing inner.code.ty)
    (v : Fin n → Common.Ty) (out : Computation) :
    last = 1 ∧
    (CommonEffectRecursiveSource.Typing (semantics (fromFamily table) v) [] (.lam body.embed) out ↔
      ∃ locals : Fin last → Computation,
        Lower (FiniteAdapter.semantics 1 last (fixedCap v) locals) q out) := by
  let slots : Nat → Computation := fun _ => (.bottom,Common.rowEmpty)
  let γ := decode v slots
  have info := lexically_opened_body (v := v) (slots := slots) inGrammar
    (fun _ => env_empty _ _) saw
  have same : last = 1 := info.1
  subst last
  refine ⟨rfl,(ordinary_quantified_lambda_at info.2 made vis out).trans ?_⟩
  have absent := lambda_pass_absent (localName 0) inner q made
  constructor
  · rintro ⟨ok,x,result⟩
    refine ⟨fun _ => x,?_⟩
    rw [only_allocated]
    exact ⟨(absent_allNeeds γ _ x _ absent).mpr ok,result⟩
  · rintro ⟨xs,yes⟩
    have sameVal : xs = fun _ => xs 0 := funext (fun i => congrArg xs (Subsingleton.elim i 0))
    rw [sameVal,only_allocated] at yes
    exact ⟨(absent_allNeeds γ _ (xs 0) _ absent).mp yes.1,xs 0,yes.2⟩

theorem checked_lexical_lambda (table : Table n) (body : Resolved 1) (inGrammar : DataPlus body)
    (inner : Step n) (saw : visit table [.mono (.var (localName 0))] body 1 = some (inner,1))
    (vis : Existing inner.code.ty)
    (z : {d : Ready n // FiniteAdapter.visible d = true})
    (ran : FiniteAdapter.checkedPreview table (.lam body) = some z)
    (v : Fin n → Common.Ty) (out : Computation) :
    CommonEffectRecursiveSource.Typing (semantics (fromFamily table) v) [] (.lam body.embed) out ↔
      ∃ f : Fin z.val.cutoff → Computation, z.val.Up 1 (fixedCap v) f out := by
  obtain ⟨old,r,compare⟩ := FiniteAdapter.complete_checked_ledger table (.lam body) z ran (fixedCap v) out
  obtain ⟨used,read,made⟩ := actual_lambda_parts table [] body 0 _ _
    (FiniteAdapter.actual_visited_ledger table (.lam body) old r).1
  have same : (used,old.limit) = (inner,1) := by
    apply Option.some.inj
    exact read.symm.trans saw
  obtain ⟨rfl,equal⟩ := Prod.mk.inj same
  exact (instantiated_lambda_ledger table body inGrammar old.before used old.limit read made vis v out).2.trans
    compare.symm

end Yulang.I145.C698.Relation
