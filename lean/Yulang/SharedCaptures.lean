import Yulang.PrivateStructuralCut
import Yulang.LocalPrefix

/-!
# Sharing formal inputs of a local binding

LocalPrefix fixes the actual argument ports across openings. Here the
*formal* ports may be shared or eliminated as well. A site must admit
lowering those formals with all its other witnesses fixed. Actuals are
evaluated in the current external assignment, not frozen across solves.
-/
namespace Yulang.SharedCaptures

open PrivateStructuralCut (Laws)

universe u v w z
variable {A : Type u} {I : Type v} {J : Type w} {E : Type z}
  {r : A → A → Prop} {L : I → A}

def Le (r : A → A → Prop) (f g : I → A) := ∀ i, r (f i) (g i)

def Down (r : A → A → Prop) (R : J → (I → A) → Prop) :=
  ∀ j f g, Le r f g → R j g → R j f

/-- A common least admissible vector. A coordinate can have multiple
producers, provided its least upper bound is available. -/
def Least (r : A → A → Prop) (P : (I → A) → Prop) (L : I → A) :=
  P L ∧ ∀ h, P h → Le r L h

theorem supplied (law : Laws r) (L : I → A) : Least r (Le r L) L :=
  ⟨fun _ => law.refl _, fun _ le => le⟩

theorem family (law : Laws r) (sources : I → A → Prop)
    (lub : ∀ i y, r (L i) y ↔ ∀ x, sources i x → r x y) :
    Least r (fun h => ∀ i x, sources i x → r x (h i)) L :=
  ⟨fun i => (lub i _).mp (law.refl _), fun _ ok i => (lub i _).mpr (ok i)⟩

variable {P : (I → A) → Prop} {R : J → (I → A) → Prop}

theorem substitute (least : Least r P L) (down : Down r R) :
    (∀ j, ∃ h, P h ∧ R j h) ↔ ∀ j, R j L :=
  ⟨fun ok j => let ⟨h, sat, use⟩ := ok j; down j L h (least.2 h sat) use,
    fun ok j => ⟨L, least.1, ok j⟩⟩

theorem share (least : Least r P L) (down : Down r R) :
    (∀ j, ∃ h, P h ∧ R j h) ↔ ∃ h, P h ∧ ∀ j, R j h :=
  ⟨fun ok => ⟨L, least.1, (substitute least down).mp ok⟩,
    fun ⟨h, sat, ok⟩ j => ⟨h, sat, ok j⟩⟩

/-- Fresh witnesses z j stay separate. Any observations relating them
are preserved because substitution works for each fixed z. -/
theorem observed (least : Least r P L) (use : J → E → (I → A) → Prop)
    (down : ∀ j e f g, Le r f g → use j e g → use j e f)
    (observe : (J → E) → Prop) :
    (∃ z, observe z ∧ ∀ j, ∃ h, P h ∧ use j (z j) h) ↔
      ∃ z, observe z ∧ ∀ j, use j (z j) L :=
  exists_congr fun z => and_congr_right fun _ =>
    substitute (R := fun j => use j (z j)) least (fun j => down j (z j))

/-- Exact criterion for varying supplies, uniformly over downward tests.
The common vector must be equivalent to each supply in both directions. -/
theorem universal_iff (law : Laws r) (a : J → I → A) :
    (∀ Q : J → (I → A) → Prop, Down r Q →
      ((∀ j, ∃ h, Le r (a j) h ∧ Q j h) ↔ ∃ h, ∀ j, Le r (a j) h ∧ Q j h)) ↔
    ∃ L, ∀ j, Le r (a j) L ∧ Le r L (a j) := by
  constructor
  · intro all
    exact (all (fun j h => Le r h (a j))
      (fun _ _ _ fg ga i => law.trans (fg i) (ga i))).mp
      (fun j => ⟨a j, fun _ => law.refl _, fun _ => law.refl _⟩)
  · rintro ⟨l, eq⟩ Q down
    constructor
    · intro ok
      refine ⟨l, fun j => ?_⟩
      obtain ⟨h, le, use⟩ := ok j
      exact ⟨(eq j).1, down j l h (fun i => law.trans ((eq j).2 i) (le i)) use⟩
    · exact fun ⟨h, ok⟩ j => ⟨h, ok j⟩

/-- Exact-value observations defeat sharing even with the same supply. -/
theorem not_down :
    (∀ j : Bool, ∃ h : Nat, 0 ≤ h ∧ h = j.toNat) ∧
      ¬ ∃ h : Nat, 0 ≤ h ∧ ∀ j : Bool, h = j.toNat := by
  refine ⟨fun j => ⟨j.toNat, Nat.zero_le _, rfl⟩, ?_⟩
  rintro ⟨_, _, ok⟩
  exact Nat.zero_ne_one ((ok false).symm.trans (ok true))

/-- Each upper test is downward closed. Different inputs can still
force disjoint feasible intervals at the two sites. -/
theorem different_supplies :
    (∀ j : Bool, ∃ h : Nat, j.toNat ≤ h ∧ h ≤ j.toNat) ∧
      ¬ ∃ h : Nat, ∀ j : Bool, j.toNat ≤ h ∧ h ≤ j.toNat := by
  refine ⟨fun j => ⟨j.toNat, Nat.le_refl _, Nat.le_refl _⟩, ?_⟩
  rintro ⟨_, ok⟩
  exact Nat.not_succ_le_zero _ (Nat.le_trans (ok true).1 (ok false).2)

section Products
open SignedStructural
variable {d : Nat} {K : Type}
local notation "T" => Ty d K

def pack (is : List I) (h : I → T) (rest : T) : T :=
  is.foldr (fun i t => .pair (h i) t) rest

theorem pack_iff (is : List I) (h cap : I → T) (x y : T) :
    Subtype (pack is h x) (pack is cap y) ↔
      (∀ i ∈ is, Subtype (h i) (cap i)) ∧ Subtype x y := by
  induction is with
  | nil => simp [pack]
  | cons i is ih =>
    simp only [pack, List.foldr_cons, StructuralDecisions.pair_forced,
      List.forall_mem_cons, and_assoc] at ih ⊢
    rw [ih]

/-- A common target for each positive capture column needs one check
per column, even when tails depend on fresh witnesses. This requires
at least one site. An unused binding contributes no demands. -/
theorem columns_iff [Nonempty J] (is : List I) (L cap : I → T)
    (rest upper : J → E → T) (use : J → E → (I → T) → Prop)
    (down : ∀ j e f g, Le Subtype f g → use j e g → use j e f)
    (observe : (J → E) → Prop) :
    (∃ z, observe z ∧ ∀ j, ∃ h, Le Subtype L h ∧ use j (z j) h ∧
      Subtype (pack is h (rest j (z j))) (pack is cap (upper j (z j)))) ↔
    (∀ i ∈ is, Subtype (L i) (cap i)) ∧
      ∃ z, observe z ∧ ∀ j, use j (z j) L ∧ Subtype (rest j (z j)) (upper j (z j)) := by
  simp only [pack_iff]
  constructor
  · rintro ⟨z, obs, ok⟩
    obtain ⟨j⟩ := ‹Nonempty J›
    obtain ⟨_, le, _, heads, _⟩ := ok j
    refine ⟨fun i mem => .trans (le i) (heads i mem), z, obs, fun s => ?_⟩
    obtain ⟨h, lb, test, _, last⟩ := ok s
    exact ⟨down s _ _ h lb test, last⟩
  · rintro ⟨heads, z, obs, ok⟩
    exact ⟨z, obs, fun j => ⟨L, fun _ => .refl _, (ok j).1, heads, (ok j).2⟩⟩

end Products

section Prefix
open SignedStructural SpineProjection LocalPrefix
variable {ι : Type u} {κ : Type v} {Arg : Type w} {k d : Nat} {K : Type}
local notation "M" => model d K
local notation "T" => Ty d K
local notation "F" => Directed.Row d K

/-- Fix all other witnesses for each use, including row assignments.
The embedding v must realize both the shared actuals and a freely
chosen formal vector. The downward test includes all residual uses,
in particular the application of the remaining ordinary arguments. -/
theorem local_iff (p : J → Spine ι κ k) (port : Arg → ι) (now : J → κ)
    (args : Fin k → Arg) (tail : List Arg) (e : J → Fin k → F) (r : J → κ → F)
    (R : J → (ι → T) → (κ → F) → Prop)
    (ordinary : J → (ι → T) → (κ → F) → ι → List Arg → Prop)
    (v : J → (Fin k → T) → ι → T) (L : Fin k → T)
    (actual : ∀ j h i, v j h (port (args i)) = L i)
    (formal : ∀ j h i, v j h ((p j).input i) = h i)
    (down : Down Subtype (fun j h => R j (v j h) (r j) ∧
      ordinary j (v j h) (r j) (p j).result tail)) :
    (∀ j, ∃ h u, restrict u = v j h ∧ Expanded (p j) M (e j) (R j) (r j) u ∧
      Consume (p j) port (now j) u (r j) (ordinary j (restrict u) (r j))
        (start (p j) k (Nat.le_refl k)) (ordered args ++ tail)) ↔
    ∀ j, R j (v j L) (r j) ∧ (∀ i, RowLe (r j ((p j).latent i)) (r j (now j))) ∧
      ordinary j (v j L) (r j) (p j).result tail := by
  refine forall_congr' fun j => ?_
  simp only [consume_iff, actual, formal, forall_and]
  constructor
  · rintro ⟨h, ok, ⟨edges, rows⟩, rest⟩
    have test := down j L h edges ⟨ok, rest⟩
    exact ⟨test.1, rows, test.2⟩
  · rintro ⟨ok, rows, rest⟩
    exact ⟨L, ok, ⟨fun _ => .refl _, rows⟩, rest⟩

end Prefix

end Yulang.SharedCaptures
