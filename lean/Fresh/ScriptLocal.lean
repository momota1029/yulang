import Fresh.UnionInterval
import Fresh.ScriptListExchange

/-! §5.1. At an operation arm the caller chooses the local type. A
    literal or another arm's abstract type cannot flow to the reply.
    The payload cannot reach an observation or escape the arm. -/
namespace Fresh.Effect.ScriptRows.Local
open Components Interval.UnionFlow

/-- One rigid port per local parameter of each arm. The incoming and
    outgoing tests have opposite directions, even for an echo. -/
structure Scope where
  rigid : Nat
  sources : List Nat
  sinks : List Nat

namespace Scope
variable (s : Scope) (g : Components.Graph) {α : Type}

def check :=
  let before := reach (reverse g) [s.rigid]
  let after := reach g [s.rigid]
  s.sources.all (fun i => decide (i ∉ before)) &&
  s.sinks.all (fun j => decide (j ∉ after))

def Isolated :=
  (∀ i ∈ s.sources, ¬Components.Path g i s.rigid) ∧ (∀ j ∈ s.sinks, ¬Components.Path g s.rigid j)

theorem paths : s.check g = true ↔ s.Isolated g := by
  simp [check,Isolated,List.all_eq_true,Interval.UnionFlow.path,reversed]

/-- The graph is solvable for every interpretation of the local type
    and of all unrelated producers. Public consumers may depend on
    any combination of those other producers. -/
def Solution (localTy : α → Prop) (other port : Nat → α → Prop) :=
  (∀ i j, (i,j) ∈ g → ∀ x, port i x → port j x) ∧
  (∀ x, port s.rigid x ↔ localTy x) ∧
  (∀ i ∈ s.sources, ∀ x, other i x → port i x) ∧
  (∀ j ∈ s.sinks, ∀ x, port j x → ∃ i ∈ s.sources, other i x)

def least (localTy : α → Prop) (other : Nat → α → Prop) (j : Nat) (x : α) :=
  (Components.Path g s.rigid j ∧ localTy x) ∨ ∃ i ∈ s.sources, Components.Path g i j ∧ other i x

theorem solve (ok : s.check g = true) (localTy : α → Prop) (other : Nat → α → Prop) :
    s.Solution g localTy other (s.least g localTy other) := by
  obtain ⟨noGuess,noEscape⟩ := (s.paths g).mp ok
  constructor
  · rintro i j e x (⟨p,h⟩|⟨k,m,p,h⟩)
    · exact .inl ⟨p.next e,h⟩
    · exact .inr ⟨k,m,p.next e,h⟩
  refine ⟨fun x => ⟨?_,fun h => .inl ⟨.refl,h⟩⟩,
    fun i m x h => .inr ⟨i,m,.refl,h⟩,?_⟩
  · rintro (h|⟨i,m,p,_⟩)
    · exact h.2
    · exact False.elim (noGuess i m p)
  · rintro j m x (⟨p,_⟩|⟨i,mi,_,h⟩)
    · exact False.elim (noEscape j m p)
    · exact ⟨i,mi,h⟩

theorem minimal {localTy : α → Prop} {other port : Nat → α → Prop}
    (ok : s.Solution g localTy other port) (j : Nat) (x : α) :
    s.least g localTy other j x → port j x := by
  have pass {i j} (p : Components.Path g i j) : port i x → port j x := by
    induction p with
    | refl => exact id
    | next _ e ih => exact fun h => ok.1 _ _ e x (ih h)
  rintro (⟨p,h⟩|⟨i,m,p,h⟩)
  · exact pass p ((ok.2.1 x).mpr h)
  · exact pass p (ok.2.2.1 i m x h)

theorem universal : s.check g = true ↔
    ∀ (A : Type) (localTy : A → Prop) (other : Nat → A → Prop),
      ∃ port, s.Solution g localTy other port := by
  refine ⟨fun h _ t v => ⟨_,s.solve g h t v⟩,?_⟩
  intro all
  apply (s.paths g).mpr
  constructor
  · intro i m p
    obtain ⟨_,h⟩ := all Unit (fun _ => False) (fun _ _ => True)
    exact (h.2.1 ()).mp (s.minimal g h _ () (.inr ⟨i,m,p,trivial⟩))
  · intro j m p
    obtain ⟨_,h⟩ := all Unit (fun _ => True) (fun _ _ => False)
    obtain ⟨_,_,bad⟩ := h.2.2.2 j m () (s.minimal g h _ () (.inl ⟨p,trivial⟩))
    exact bad

/-- A value that is used as a reply, including through an alias or
    a cycle, is in the caller's type for every solution. -/
theorem reply {localTy : α → Prop} {other port : Nat → α → Prop}
    (ok : s.Solution g localTy other port) {i} (path : Components.Path g i s.rigid) :
    ∀ x, port i x → localTy x := by
  have pass {j} (p : Components.Path g i j) (x) : port i x → port j x := by
    induction p with
    | refl => exact id
    | next _ e ih => exact fun h => ok.1 _ _ e x (ih h)
  exact fun x h => (ok.2.1 x).mp (pass path x h)

/-- All the arms share one graph. Give the rigid ports and any common
    external producers independent types. Every arm must count each
    other such producer as a possible source. Additional arm-specific
    probes can be present without becoming actual producers. -/
theorem simultaneous (scopes : List Scope) (roots : List Nat)
    (checked : ∀ t ∈ scopes, t.check g = true)
    (listed : ∀ t ∈ scopes, t.rigid ∈ roots)
    (foreign : ∀ t ∈ scopes, ∀ i ∈ roots, i ≠ t.rigid → i ∈ t.sources)
    (types : Nat → α → Prop) :
    ∃ port, ∀ t ∈ scopes,
      t.Solution g (types t.rigid) (fun i x => i ∈ roots ∧ types i x) port ∧
      ∀ j x, port j x → ∀ other,
        t.Solution g (types t.rigid) (fun i y => i ∈ roots ∧ types i y) other → other j x := by
  let port := fun j x => ∃ i ∈ roots, Components.Path g i j ∧ types i x
  refine ⟨port,fun t m => ?_⟩
  have eq : port = t.least g (types t.rigid) (fun i x => i ∈ roots ∧ types i x) := by
    funext j x
    apply propext
    constructor
    · rintro ⟨i,mem,path,val⟩
      by_cases e : i = t.rigid
      · subst i
        exact .inl ⟨path,val⟩
      · exact .inr ⟨i,foreign t m i mem e,path,mem,val⟩
    · rintro (⟨path,val⟩|⟨i,_,path,mem,val⟩)
      · exact ⟨_,listed t m,path,val⟩
      · exact ⟨i,mem,path,val⟩
  rw [eq]
  exact ⟨t.solve g (checked t m) _ _,fun j x h _ ok => t.minimal g ok j x h⟩

end Scope

open CollectorCheck
variable {n : Nat} {A C : Type}

/-- The erased machine receives a unit packet. Each resumption uses
    the value frozen at that particular send, never a different shot's. -/
def freeze : Exchange.Tree n A A C → Exchange.Tree n Unit Unit C
  | .ret xs => .ret xs
  | .ask o xs k => .ask o [] fun _ => freeze (k xs)

def shots (bs : List Bool) : List (Exchange.Step A A) :=
  bs.map fun b => .resume b id

private theorem prepend (xs : List C) (t : Exchange.Tree n A A C) :
    freeze (Exchange.Tree.append.prepend xs t) = Exchange.Tree.append.prepend xs (freeze t) := by
  induction t with
  | ret => rfl
  | ask o ys k ih => simp only [Exchange.Tree.append.prepend,freeze,ih]

private theorem append (t u : Exchange.Tree n A A C) :
    freeze (t.append u) = (freeze t).append (freeze u) := by
  induction t with
  | ret xs => exact prepend xs u
  | ask o ys k ih => simp only [Exchange.Tree.append,freeze,ih]

private theorem eval (bs : List Bool) (xs : List A)
    (k again : List A → Exchange.Tree n A A C) :
    freeze (Exchange.eval xs k again (shots bs)) =
      Exchange.eval [] (fun _ => freeze (k xs)) (fun _ => freeze (again xs)) (shots bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [shots,List.map_cons,Exchange.eval,append,ite_true,
      Bool.false_eq_true,ite_false,id_eq] at * <;> rw [ih]

theorem erase (target : Pair) (bs : List Bool) (p : Permission) (t : Exchange.Tree n A A C) :
    freeze (Exchange.run target (shots bs) p t) =
      Exchange.run target (shots bs) p (freeze t) := by
  induction t with
  | ret => rfl
  | ask o xs k ih =>
    rw [Exchange.run,freeze,Exchange.run]
    split
    · rw [eval,ih]
    · rw [freeze,ih]

theorem freeze_safe {input : Row n} {P : C → Prop} (t : Exchange.Tree n A A C)
    (ht : t.Fits input P) : (freeze t).Fits input P := by
  induction t with
  | ret => exact ht
  | ask o xs k ih => exact ⟨ht.1,fun _ => ih xs (ht.2 xs)⟩

/-- The local constraint check is independent of the actual payload
    and of the action row. For bare and reinstalled echoes there are
    no arm-local sends, so the open row bound is exact on every input. -/
theorem inference (s : Scope) (g : Components.Graph) (target : Pair)
    (bs : List Bool) (r : StateRows.Report)
    (ok : Exchange.check target (shots (A := A) bs) r = true)
    (input output : Row n) (P Q : C → Prop) :
    (s.check g = true ∧ (∀ x, P x → Q x) ∧ ∀ o, r.forced r.result input o → output o) ↔
    (∀ (B : Type) (ty : B → Prop) (other : Nat → B → Prop),
      ∃ port, s.Solution g ty other port) ∧
    Exchange.Covers target (shots (A := A) bs) r input output P Q ∧
    ∀ t : Exchange.Tree n A A C, t.Fits input P →
      (Exchange.run target (shots bs) r.mask (freeze t)).Fits output Q := by
  have reach : Exchange.Reachable target (shots (A := A) bs) input := by
    intro present
    apply False.elim ∘ present
    simp [shots,List.filterMap_map,Function.comp_def,Exchange.sends]
  rw [s.universal g,← Exchange.principal _ _ _ ok _ _ _ _ reach]
  refine ⟨fun h => ⟨h.1,h.2,?_⟩,fun h => ⟨h.1,h.2.1⟩⟩
  intro t ht
  rw [← erase]
  exact freeze_safe _ (h.2 t ht)

end Fresh.Effect.ScriptRows.Local
