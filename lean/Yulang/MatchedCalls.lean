import Yulang.MatchedPaths

/-!
# Composing a caller with a shared internal graph

Two different frames can enter the same internal vertex. Each traversal
must leave through the very frame that admitted it. Internal edges may
already summarize calls made inside the definition.
-/
namespace Yulang.MatchedCalls

open PathBounds MatchedPaths

universe u v w l h
variable {V : Type u} {D : Type v} {C : Type w}
  (ordinary : V → V → Prop) (internal : D → D → Prop)
  (enter : C → V → D → Prop) (leave : C → D → V → Prop)

private def separated (caller : V → V → Prop) (body : D → D → Prop) :
    V ⊕ D → V ⊕ D → Prop :=
  Sum.elim (fun x => Sum.elim (caller x) (fun _ => False))
    (fun i => Sum.elim (fun _ => False) (body i))

def system : System (V ⊕ D) C where
  flow := separated ordinary internal
  enter c := Sum.elim (fun x => Sum.elim (fun _ => False) (enter c x)) (fun _ _ => False)
  leave c := Sum.elim (fun _ _ => False) (fun j => Sum.elim (leave c j) (fun _ => False))

def composed (x y : V) : Prop :=
  ordinary x y ∨ ∃ c i j, enter c x i ∧ Path internal i j ∧ leave c j y

private def parts : V ⊕ D → V ⊕ D → Prop :=
  separated (Path (composed ordinary internal enter leave)) (Path internal)

private theorem append {A : Type u} {e : A → A → Prop} {x y z : A}
    (p : Path e x y) (q : Path e y z) : Path e x z := by
  induction q with
  | nil => exact p
  | snoc _ hop ih => exact .snoc ih hop

private theorem closed :
    ClosedUnder (system ordinary internal enter leave) (parts ordinary internal enter leave) where
  refl x := by cases x <;> exact Path.nil
  flow := by
    intro x y edge
    cases x <;> cases y <;> try exact False.elim edge
    · exact Path.snoc .nil (.inl edge)
    · exact Path.snoc .nil edge
  seq := by
    intro x y z p q
    cases x <;> cases y <;> cases z <;>
      first | exact False.elim p | exact False.elim q | exact append p q
  call := by
    intro c x i j y start inside stop
    cases x <;> cases i <;> try exact False.elim start
    cases j <;> cases y <;> try exact False.elim stop
    exact Path.snoc .nil (.inr ⟨c, _, _, start, inside, stop⟩)

private theorem derive {x y : V} (p : Path (composed ordinary internal enter leave) x y) :
    Summary (system ordinary internal enter leave) (.inl x) (.inl y) := by
  induction p with
  | nil => exact .refl
  | snoc _ edge ih =>
    apply Summary.seq ih
    rcases edge with direct | ⟨c, i, j, start, inside, stop⟩
    · exact .flow direct
    · refine Summary.call (c := c) (a := .inr i) (b := .inr j)
        (by exact start) ?_ (by exact stop)
      clear stop
      induction inside with
      | nil => exact .refl
      | snoc _ hop prev => exact .seq prev (.flow hop)

theorem path_iff (x y : V) :
    Path (Step (system ordinary internal enter leave)) ([], .inl x) ([], .inl y) ↔
      Path (composed ordinary internal enter leave) x y := by
  exact (MatchedPaths.exact_iff _ _ _).symm.trans
    ⟨least _ (closed ordinary internal enter leave), derive ordinary internal enter leave⟩

def Root (mark : V → Prop) (p : List C × (V ⊕ D)) : Prop :=
  ∃ x, p = ([], .inl x) ∧ mark x

/-- Bounds at caller vertices, including labels exposed by an internal
summary, can be checked entirely on the composed relation. -/
theorem compatible_iff {L : Type l} {U : Type h}
    (supply : L → V → Prop) (demand : V → U → Prop) (ok : L → U → Prop) :
    Compatible (Step (system ordinary internal enter leave))
      (fun a => Root (supply a)) (fun p b => Root (fun y => demand y b) p) ok ↔
      Compatible (composed ordinary internal enter leave) supply demand ok := by
  constructor
  · intro good a x y b start path stop
    exact good a _ _ b ⟨x, rfl, start⟩
      ((path_iff ordinary internal enter leave x y).mpr path) ⟨y, rfl, stop⟩
  · rintro good a p q b ⟨x, rfl, start⟩ path ⟨y, rfl, stop⟩
    exact good a x y b start ((path_iff ordinary internal enter leave x y).mp path) stop

end Yulang.MatchedCalls
