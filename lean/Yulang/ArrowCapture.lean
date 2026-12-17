import Yulang.ArrowLink

/-!
A dictionary sees an ordered projection of the client's outer context.
An inherited slot has a scheme over the enclosing computation variables.
A local slot may also depend on the caller's nominal substitution. It is
available to the client but cannot be captured by a reusable method.
Both the symbolic and operational projections use the same indices.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Capture

open InfiniteOperationalCorrespondence (CoreComp CoreBinding Model)
open OperationPackets (Interface Protocol Related)
open RecursiveEffects (Scheme)
open RecursiveExecution (Ctx)
open DictionaryParameters (Decls Assignment)
open QualifiedJudgment (Bindings Agrees)
open Link (Jobs Inputs)

variable {n : Nat} {Key Atom α : Type}

abbrev Slot (n : Nat) (Key α : Type) :=
  Scheme Key (Fin n) α ⊕ Scheme Key (Fin n) (Nat ⊕ α)

def context (slots : List (Slot n Key α)) : Ctx n Key (Nat ⊕ α) :=
  slots.map fun
    | .inl scheme => scheme.rename (Option.map Sum.inr)
    | .inr scheme => scheme

/-- Duplicates and permutations are intentional. An invalid position
or a caller-local slot prevents publication. -/
def select (slots : List (Slot n Key α)) : List Nat → Option (Ctx n Key α)
  | [] => some []
  | i :: is => do
    let some (.inl scheme) := slots[i]? | none
    return scheme :: (← select slots is)

inductive Picks (slots : List (Slot n Key α)) : List Nat → Ctx n Key α → Prop where
  | nil : Picks slots [] []
  | cons : slots[i]? = some (.inl scheme) → Picks slots is ctx →
      Picks slots (i :: is) (scheme :: ctx)

variable {slots : List (Slot n Key α)} {is : List Nat} {ctx : Ctx n Key α}

theorem select_iff : select slots is = some ctx ↔ Picks slots is ctx := by
  constructor
  · induction is generalizing ctx with
    | nil => intro h; cases Option.some.inj h; exact .nil
    | cons i is ih =>
      intro h
      rw [select] at h
      split at h
      · rename_i scheme hit
        obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp h
        cases Option.some.inj eq
        exact .cons hit (ih tail)
      · contradiction
  · intro h
    induction h with
    | nil => rfl
    | cons head _ tail => simp [select,head,tail]

/-- Static context agreement is by lookup. A missing binding has no
instances, so its projection must likewise have no instances. -/
private def absent : CoreBinding n Key := .poly (.var 0) []

def bindings (bs : Bindings n Key) (indices : List Nat) : Bindings n Key :=
  indices.map fun i => bs[i]?.getD absent

def jobs (env : Jobs n Key Atom) (indices : List Nat) : Jobs n Key Atom :=
  indices.map fun i => env[i]?.getD .stuck

variable {M : Machine n Key Atom} {api : Interface n Key Atom}
    {p : Protocol Key Atom α} {δ : Decls n Key Atom} {σ : Assignment n Key α}
    {bs : Bindings n Key} {env : Jobs n Key Atom}

private theorem unbound {c : CoreComp n Key} :
    ¬ OperationPackets.Binding api absent c := by
  intro h
  cases h with
  | poly typed _ =>
    cases typed with
    | var found _ => contradiction

theorem Picks.related (rule : Picks slots is ctx)
    (given : Agrees δ σ p σ.nominal (context slots) bs) :
    Related (p.eval σ.outer) σ.outer ctx (bindings bs is) := by
  induction rule with
  | nil => exact RecursiveEffects.EnvRel.nil _ _ _ _
  | @cons i s _ _ hit _ ih =>
    apply ih.cons
    intro c
    have atSlot := given i c
    simp only [RecursiveEffects.SchemeLookup,context,List.getElem?_map,hit,Option.map_some,
      RecursiveEffects.Formula.holds_rename] at atSlot
    have eq :
        Inference.extend (m := Model n Key) (DictionaryParameters.assign δ σ σ.nominal ∘ Sum.inr) c ∘
          Option.map (Sum.inr (α := Nat)) = Inference.extend σ.outer c := by
      funext v
      cases v <;> rfl
    rw [eq] at atSlot
    rw [atSlot]
    cases h : bs[i]? with
    | none =>
      simp only [RecursiveEffects.BindingLookup,h,reduceCtorEq,false_and,exists_false,Option.getD_none]
      exact iff_of_false id unbound
    | some b => simp [RecursiveEffects.BindingLookup,h]

variable [DecidableEq Key]

theorem inputs (given : Inputs M api bs env) (indices : List Nat) :
    Inputs M api (bindings bs indices) (jobs env indices) := by
  intro k
  induction indices with
  | nil => intro i _ h; simp [bindings] at h
  | cons i is ih =>
    apply ih.cons
    intro c typed
    dsimp only at typed
    cases h : bs[i]? with
    | none => rw [h] at typed; exact (unbound typed).elim
    | some b => rw [h] at typed; exact given k i b h c typed

end Yulang.UnifiedInference.ArrowPackets.Capture
