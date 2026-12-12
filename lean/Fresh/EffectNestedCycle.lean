import Fresh.EffectNestedLater

/-! A one-arm case that has a regular solution and no solution by
    finite trees, even allowing finite unions and intersections. -/
namespace Fresh.Effect.Branch.Regular.Nested
open Yulang

theorem finite_iff {n k : Nat} (v : Ref k → Structural.Ground n) (x y : Ref k) :
    order (RegularValueTypes.treeGraph (Events n)) v x y ↔ Structural.Subtype (v x) (v y) :=
  RegularValueTypes.finite_conservative _ _

theorem one_output {n k : Nat} (t : String) (s : Env (Ref k)) (i x) :
    (out k (Open.one (n := n) t (.var 0) (.var i))).read s x ↔ s i (.tag t x) := by
  change Form.read s (.plus (.strip t (.visible (.var i) (.var i))) .zero) x ↔ _
  exact ⟨fun h => h.elim (fun b => b.1) False.elim,fun h => .inl ⟨h,_,h,rfl⟩⟩

namespace Cycle

def nodes : Nodes 1 2 := Fin.cases .var (fun _ => .arrow 2 [] 0 [])
def input : Batch 2 :=
  {output := .var 0, rows := [(0,.tagged "id" (.atom 3))], base := [(2,3)]}
def plan := Open.one (n := 1) "id" (.var 0) (.var 0)
def loop := analyze nodes input [] plan 2

theorem recursive {S : Type} {s} {m : Graph 1 S} {v} (h : loop.Models s m v) :
    let x := m (v 2)
    let f : Layer 1 S := .arrow (v 2) [] (v 0) []
    RegularValueTypes.Subtype m Structural.rowLe x f ∧
      RegularValueTypes.Subtype m Structural.rowLe f x := by
  obtain ⟨r,b,_,_,receives⟩ := (analyze_models nodes input [] plan 2 s m v).mp h
  have fn := r 3 (by intro eq; cases eq)
  have lo : order m v 3 2 := receives (.int 3) ((one_output (n := 1) "id" s 0 _).mpr
    (b.1 _ _ (.head _) _ ⟨_,rfl,rfl⟩))
  have hi : order m v 2 3 := b.2.1 _ (.head _)
  exact ⟨RegularValueTypes.subtype_trans hi fn.1,RegularValueTypes.subtype_trans fn.2 lo⟩

/-- A monotone observation of finite trees. Contravariance allows
    negation when crossing an arrow input. -/
def test : Structural.Ground 1 → Prop
  | .top => True
  | .union l r => test l ∨ test r
  | .inter l r => test l ∧ test r
  | .arrow a _ _ _ => ¬ test a
  | _ => False

theorem preserved {a b : Structural.Ground 1} (h : Structural.Subtype a b) :
    test a → test b := by
  induction h with
  | refl => exact id
  | trans _ _ f g => exact fun x => g (f x)
  | bottom | pair | variant => exact False.elim
  | top => exact fun _ => trivial
  | unionLeft => exact Or.inl
  | unionRight => exact Or.inr
  | unionElim _ _ f g => exact fun x => Or.elim x f g
  | interLeft => exact And.left
  | interRight => exact And.right
  | interIntro _ _ f g => exact fun x => ⟨f x,g x⟩
  | arrow _ _ _ _ f _ => exact fun x y => x (f y)
  | record shape _ _ _ _ => cases shape <;> exact False.elim

theorem no_tree (s) (v : Ref 2 → Structural.Ground 1) :
    ¬ loop.Models s (RegularValueTypes.treeGraph (Events 1)) v := by
  intro h
  obtain ⟨l,r⟩ := recursive h
  let f : Structural.Ground 1 := .arrow (v 2) [] (v 0) []
  have up : test (v 2) → ¬ test (v 2) :=
    preserved ((RegularValueTypes.finite_conservative (v 2) f).mp l)
  have down : (¬ test (v 2)) → test (v 2) :=
    preserved ((RegularValueTypes.finite_conservative f (v 2)).mp r)
  have no : ¬ test (v 2) := fun t => up t t
  exact no (down no)

theorem inferred : ∃ a, loop.infer = some a := by
  have yes : loop.infer.isSome = true := by decide +kernel
  exact Option.isSome_iff_exists.mp yes

theorem separation :
    (∃ (S : Type) (m : Graph 1 S) (v : Ref 2 → S) (s : Env (Ref 2)), loop.Models s m v) ∧
    ¬ ∃ s v, loop.Models s (RegularValueTypes.treeGraph (Events 1)) v :=
  ⟨loop.feasible.mp inferred,fun ⟨s,v,h⟩ => no_tree s v h⟩

end Cycle
end Fresh.Effect.Branch.Regular.Nested
