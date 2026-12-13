import Fresh.EffectRole
import Fresh.RoleDemand

/-! Same-input prerequisites in unary ground method chains (§6.3).
    A method still comes from the selected role. The other obligations
    concern availability of implementations, not their named outputs. -/
namespace Fresh.Effect.Branch.Method.Mixed
open Fresh.Components (Graph)
open Fresh.RoleDemand (Entails entails_iff)
open Fresh.Interval.UnionFlow (reach path)
open Yulang.Methods (Unique)
variable {n : Nat} (w : Catalog n) (g : Graph)

namespace Catalog

def Ready (r a : Nat) :=
  ∀ s, Entails g r s → ∃ k, Unique (w.visible s a) k

def completeAt (r a : Nat) : Bool :=
  (reach g [r]).all fun s => (single (w.visible s a)).isSome

theorem completeAt_exact (r a) : w.completeAt g r a = true ↔ w.Ready g r a := by
  simp [Ready,completeAt,List.all_eq_true,path,entails_iff,Option.isSome_iff_exists,single_exact]

def requiring : Catalog n :=
  {w with visible := fun r a => if w.completeAt g r a then w.visible r a else []}

theorem unique_iff (r a k) :
    Unique ((w.requiring g).visible r a) k ↔ Unique (w.visible r a) k ∧ w.Ready g r a := by
  rw [← completeAt_exact]
  simp only [requiring]
  split <;> simp [Unique, *]

def Supports (d : Domain) (r : Nat) :=
  ∀ a, Unique (d.map w.head) a → w.Ready g r a

theorem find_iff (d r name i) :
    (w.requiring g).find d r name = some i ↔ w.Matches d r name i ∧ w.Supports g d r := by
  rw [find_exact]
  simp only [Matches,unique_iff]
  constructor
  · rintro ⟨a,k,u,⟨v,ready⟩,eq,body⟩
    refine ⟨⟨a,k,u,v,eq,body⟩,fun b h => ?_⟩
    rw [u.2 b h.1]
    exact ready
  · rintro ⟨⟨a,k,u,v,eq,body⟩,ready⟩
    exact ⟨a,k,u,⟨v,ready a u⟩,eq,body⟩

end Catalog

def Available (c : Scope n) (s : Summary n) :=
  ∀ r m, c.resolve s = .unique (.role r m) → w.Supports g s.vals r

theorem pick_iff (c : Scope n) (s k) :
    pick c (w.requiring g) s = some k ↔ pick c w s = some k ∧ Available w g c s := by
  unfold pick Available
  cases c.resolve s with
  | unique t =>
    cases t <;> cases k <;> simp [Catalog.find_iff] <;> simp [Catalog.find_exact]
  | _ => simp

namespace Chain

/-- Check obligations only at roles actually selected by a source prefix. -/
def Supported : Chain n → Prop
  | .start _ => True
  | .dot e c => Supported e ∧ ∀ q, lower w e = some q → Available w g c q.summary
  | .explicit e _ => Supported e

theorem lower_iff (e p) :
    lower (w.requiring g) e = some p ↔ lower w e = some p ∧ Supported w g e := by
  induction e generalizing p with
  | start x => simp [lower,Supported]
  | explicit e h ih =>
    simp only [lower,Option.bind_eq_bind,Option.bind_eq_some_iff,ih,Supported]
    constructor
    · rintro ⟨q,⟨pre,ok⟩,rest⟩
      exact ⟨⟨q,pre,rest⟩,ok⟩
    · rintro ⟨⟨q,pre,rest⟩,ok⟩
      exact ⟨q,⟨pre,ok⟩,rest⟩
  | dot e c ih =>
    simp only [lower,Option.bind_eq_bind,Option.bind_eq_some_iff,ih,pick_iff,Supported]
    constructor
    · rintro ⟨q,⟨pre,ok⟩,k,⟨hit,ready⟩,rest⟩
      refine ⟨⟨q,pre,k,hit,?_⟩,ok,?_⟩
      · cases k <;> exact rest
      · intro q' pre'
        cases Option.some.inj (pre.symm.trans pre')
        exact ready
    · rintro ⟨⟨q,pre,k,hit,rest⟩,ok,ready⟩
      refine ⟨q,⟨pre,ok⟩,k,⟨hit,ready q pre⟩,?_⟩
      cases k <;> exact rest

theorem compile_iff (e fuel a) :
    compile (w.requiring g) e fuel = some a ↔ compile w e fuel = some a ∧ Supported w g e := by
  unfold compile
  split
  · rename_i fail
    split
    · simp
    · rename_i ok
      have bad := fun h => ((lower_iff w g ..).mpr ⟨ok,h⟩).symm.trans fail
      simp [show ¬ Supported w g e from fun h => by cases bad h]
  · rename_i p ok
    obtain ⟨pre,ready⟩ := (lower_iff w g ..).mp ok
    simp only [ready,and_true]
    split <;> split
    all_goals
      rename_i eq
      have same := pre.symm.trans eq
      first
      | cases Option.some.inj same; simp [*]
      | cases same

/-- Reordering, redundant edges and even different presentations with
    identical consequences leave failures and generated actions unchanged. -/
theorem compile_congr {h : Graph} (same : ∀ r s, Entails g r s ↔ Entails h r s)
    (e fuel) : compile (w.requiring g) e fuel = compile (w.requiring h) e fuel := by
  have eq : w.completeAt g = w.completeAt h := by
    funext r a
    apply Bool.eq_iff_iff.mpr
    simp only [Catalog.completeAt_exact,Catalog.Ready,same]
  unfold Catalog.requiring
  rw [eq]

end Chain
end Fresh.Effect.Branch.Method.Mixed
