import Std

/-!
# Selection from stable positive evidence

The lower-bound observation of a range cannot become a lone scalar
companion, even if other lower bounds arrive. A list keeps its
constructor in every compatible extension. A constraint may make an
extension impossible. No observation here promises success of the
selection or of solving the graph with the methods installed.

The transaction theorem assumes completeness of the preliminary probe
on the admitted graphs with a solution. This is stronger than soundness
and is not claimed for all Rust graphs.
-/
namespace Yulang.UnifiedInference.SuppliedMethods

inductive Receiver where
  | sequence
  | atomic (range : Bool) (single : Option Nat)
  | nominal (owner : Nat)
  | field
  | top

inductive Seed where
  | sequence
  | range
  | empty

def Extends : Seed → Receiver → Prop
  | .sequence, .sequence => True
  | .range, .atomic true _ => True
  | .empty, .atomic false none => True
  | _, _ => False

variable {S M G V R : Type}

/-- The table includes the checked method of the list or its selected
default. At a range the ordinary fold or its default has priority. -/
structure Table (M : Type) where
  sequence : M
  fallback : M
  scalar : Nat → M
  other : Receiver → M

def Table.resolve (t : Table M) : Receiver → M
  | .sequence => t.sequence
  | .atomic false (some b) => t.scalar b
  | .atomic .. => t.fallback
  | r => t.other r

def Table.direct (t : Table M) : Seed → M
  | .sequence => t.sequence
  | .range | .empty => t.fallback

theorem stable (t : Table M) (s : Seed) (r : Receiver) (h : Extends s r) :
    t.resolve r = t.direct s := by
  cases s <;> cases r <;> simp [Extends] at h
  · rfl
  · rename_i range atom
    cases range <;> simp at h
    rfl
  · rename_i range atom
    cases range <;> cases atom <;> simp at h
    rfl

variable (table : S → Table M) (seed : S → Seed) (add : G → S → M → G)

def install (sites : List S) (g : G) (choose : S → M) :=
  sites.foldl (fun cur x => add cur x (choose x)) g

theorem wave (sites : List S) (g : G) (read : S → Receiver)
    (ok : ∀ x ∈ sites, Extends (seed x) (read x)) :
    install add sites g (fun x => (table x).resolve (read x)) =
    install add sites g (fun x => (table x).direct (seed x)) := by
  induction sites generalizing g with
  | nil => rfl
  | cons x xs ih =>
    simp only [install, List.foldl_cons]
    rw [stable (table x) _ _ (ok x (by simp))]
    exact ih _ (fun y h => ok y (by simp [h]))

variable (sites : List S) (g : G) (probe : G → Option (S → Receiver))
    (finish : G → Option R) (abort : R)

def ordinary : R :=
  match probe g with
  | some read =>
    (finish (install add sites g (fun x => (table x).resolve (read x)))).getD abort
  | none => abort

def attempt : R :=
  match finish (install add sites g (fun x => (table x).direct (seed x))) with
  | some r => r
  | none => ordinary table add sites g probe finish abort

/-- A successful final solve yields a model of the original constraints
by forgetting the obligations introduced by the selected methods. No
completeness requirement for a failed attempt or its diagnostic. -/
theorem exact (model : G → V → Prop)
    (forget : ∀ (choose : S → M) v, model (install add sites g choose) v → model g v)
    (sound : ∀ u r, finish u = some r → ∃ v, model u v)
    (complete : ∀ v, model g v → ∃ read, probe g = some read)
    (extendsSeed : ∀ read, probe g = some read → ∀ x ∈ sites, Extends (seed x) (read x)) :
    attempt table seed add sites g probe finish abort =
    ordinary table add sites g probe finish abort := by
  unfold attempt
  split
  · next r success =>
    obtain ⟨v, valid⟩ := sound _ _ success
    obtain ⟨read, found⟩ := complete _ (forget _ v valid)
    unfold ordinary
    rw [found]
    simp only [wave table seed add sites g read (extendsSeed read found), success,
      Option.getD_some]
  · rfl

end Yulang.UnifiedInference.SuppliedMethods
