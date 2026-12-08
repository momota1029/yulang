import Yulang.I145DataExecutedC698

/-! Lexical scope and value-let are separate from emitted readiness.
A saved zero-width interval leaves surrounding captures unchanged, but
its internal typing obligations are still checked even at zero uses. -/
namespace Yulang.I145.C698.Relation

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (SemanticSignature BindingTyping)
open Yulang.I145.C697.Emitter
open Yulang.I143.C679.LetEta (comp_refl)

theorem row_rename_identity (r : RowTerm α) : r.rename id = r := by
  induction r <;> simp_all [RowTerm.rename]

theorem ty_rename_identity (t : TyTerm α) : t.rename id = t := by
  induction t <;> simp_all [TyTerm.rename,row_rename_identity]

theorem code_rename_identity (c : CompTerm α) : c.rename id = c := by
  cases c
  simp [CompTerm.rename,ty_rename_identity,row_rename_identity]

theorem move_empty_interval (start next : Nat) : move (n := n) start start next = id := by
  funext x
  cases x with
  | operation d => rfl
  | parameter a =>
    cases a with
    | center j => rfl
    | localSlot i =>
      unfold move
      have contra : ¬ (start ≤ i ∧ i < start) := by omega
      simp only [Bool.and_eq_true,decide_eq_true_eq,contra,ite_false,id,localName]

theorem reuse_without_allocation (a : Step n) (plain : a.frame = none) (first next : Nat) :
    use (.poly a first first) next = (a.purify,next) := by
  have same : a.rename id = a := by
    cases a with
    | mk code goals frame =>
      change frame = none at plain
      subst frame
      have goalsId : List.map (Need.rename id) goals = goals := by
        suffices Need.rename (id : Name n → Name n) = id by rw [this,List.map_id]

        funext k
        cases k <;> simp [Need.rename,ty_rename_identity,row_rename_identity]
      simp [Step.rename,code_rename_identity,goalsId]
  simp only [use,move_empty_interval,same,Nat.sub_self,Nat.add_zero]

def SlotExact (S : List SemanticSignature) (γ : Name n → Computation) (saved : Saved n)
    (binding : CommonEffectRecursiveSource.Binding s) : Prop :=
  ∀ next, (use saved next).1.frame = none ∧ (use saved next).2 = next ∧
    ∀ out, BindingTyping S binding out ↔ Lower γ (use saved next).1 out

def EnvExact (S : List SemanticSignature) (γ : Name n → Computation)
    (env : List (Saved n)) (Γ : List (CommonEffectRecursiveSource.Binding s)) : Prop :=
  ∀ (k : Nat) (x : Saved n), env[k]? = some x →
    ∃ b, Γ[k]? = some b ∧ SlotExact S γ x b

theorem env_empty (S : List SemanticSignature) (γ : Name n → Computation) :
    EnvExact S γ [] ([] : List (CommonEffectRecursiveSource.Binding s)) := by
  intro k x lookup
  simp at lookup

theorem env_cons {S : List SemanticSignature} {γ : Name n → Computation} {x : Saved n}
    {b : CommonEffectRecursiveSource.Binding s} {env Γ}
    (head : SlotExact S γ x b) (rest : EnvExact S γ env Γ) :
    EnvExact S γ (x::env) (b::Γ) := by
  intro k z found
  cases k with
  | zero =>
    have eq : x = z := Option.some.inj found
    subst z
    exact ⟨b,rfl,head⟩
  | succ k =>
    obtain ⟨u,hit,same⟩ := rest k z found
    exact ⟨u,hit,same⟩

theorem mono_slot (S : List SemanticSignature) (γ : Name n → Computation) (code : Code n) :
    SlotExact S γ (.mono code) (.mono (code.eval Common.model γ) : CommonEffectRecursiveSource.Binding s) := by
  intro next
  refine ⟨rfl,rfl,fun out => (CommonEffectRecursiveSource.BindingTyping.mono_iff _ _ _).trans ?_⟩
  exact ⟨fun h => ⟨fun _ no => (by cases no),h⟩,And.right⟩

theorem exact_pure_floor {S : List SemanticSignature} {Γ : List (CommonEffectRecursiveSource.Binding s)}
    {γ : Name n → Computation} {a : Step n} {rhs : CommonEffectRecursiveSource.Expr s}
    (typed : ExactAt S Γ rhs γ a) (can : Yulang.I144.C690.LetComposition.CanPurify S Γ rhs)
    (needed : AllNeeds γ a.needs) :
    Common.rowLe (a.code.row.eval Common.model γ) Common.rowEmpty := by
  have rhsAtOwn := (typed _).mpr ⟨needed,comp_refl _⟩
  exact ((typed _).mp (can _ rhsAtOwn)).2.2

theorem pure_slot {S : List SemanticSignature} {Γ : List (CommonEffectRecursiveSource.Binding s)}
    {γ : Name n → Computation} {a : Step n} {rhs : CommonEffectRecursiveSource.Expr s}
    (first : Nat) (plain : a.frame = none) (typed : ExactAt S Γ rhs γ a)
    (can : Yulang.I144.C690.LetComposition.CanPurify S Γ rhs) :
    SlotExact S γ (.poly a first first) (.poly rhs Γ) := by
  intro next
  rw [reuse_without_allocation a plain]
  refine ⟨plain,rfl,fun out => (CommonEffectRecursiveSource.BindingTyping.poly_iff _ _ _ _).trans ?_⟩
  rw [typed]
  constructor
  · rintro ⟨⟨needs,above⟩,row⟩
    exact ⟨needs,above.1,row⟩
  · rintro ⟨needs,above⟩
    exact ⟨⟨needs,above.1,exact_pure_floor typed can needs⟩,above.2⟩

theorem lookup_slot {S : List SemanticSignature} {Γ : List (CommonEffectRecursiveSource.Binding s)}
    {γ : Name n → Computation} {b : CommonEffectRecursiveSource.Binding s} {saved : Saved n}
    (k i : Nat) (atIndex : Γ[k]? = some b) (consistency : SlotExact S γ saved b) :
    ExactAt S Γ (.var k) γ (use saved i).1 := by
  intro out
  rw [CommonEffectRecursiveSource.Typing.var_iff]
  exact ⟨fun ⟨_,hit,good⟩ => (consistency i).2.2 out |>.mp (Option.some.inj (hit.symm.trans atIndex) ▸ good),
    fun h => ⟨b,atIndex,((consistency i).2.2 out).mpr h⟩⟩

theorem filter_cheap_exact (γ : Name n → Computation) (goals : List (Need n)) :
    AllNeeds γ (goals.filter (!·.trivial)) ↔ AllNeeds γ goals := by
  constructor
  · intro h g mem
    cases trivialCheck : g.trivial
    · exact h g (List.mem_filter.mpr ⟨mem,by simp [trivialCheck]⟩)
    · exact cheap_guard_sound _ _ trivialCheck
  · intro h g mem
    exact h g (List.mem_filter.mp mem).1

theorem pure_let_at {S : List SemanticSignature} {Γ : List (CommonEffectRecursiveSource.Binding s)}
    {γ : Name n → Computation} {a b : Step n} {rhs body : CommonEffectRecursiveSource.Expr s}
    (value : rhs.isValue = true) (can : Yulang.I144.C690.LetComposition.CanPurify S Γ rhs)
    (A : ExactAt S Γ rhs γ a) (B : ExactAt S (.poly rhs Γ :: Γ) body γ b) :
    ExactAt S Γ (.letE rhs body) γ {b with needs := a.needs.filter (!·.trivial) ++ b.needs} := by
  intro out
  rw [Yulang.I144.C691.ValueLet.pureable_value_has_only_one_semantic_branch _ _ _ _ value can]
  change _ ↔ AllNeeds γ (a.needs.filter (!·.trivial) ++ b.needs) ∧
    Comp.le Common.model (b.code.eval Common.model γ) out
  rw [all_append,filter_cheap_exact,B]
  constructor
  · rintro ⟨⟨_,v⟩,u,h⟩
    exact ⟨⟨((A _).mp v).1,u⟩,h⟩
  · rintro ⟨⟨ok,runs⟩,under⟩
    exact ⟨⟨(a.code.eval Common.model γ).1,(A _).mpr ⟨ok,Common.subtype_refl _,exact_pure_floor A can ok⟩⟩,
      runs,under⟩

end Yulang.I145.C698.Relation
