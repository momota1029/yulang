import Fresh.EffectShallowDraft

/-! An open arm produces type constraints and a row transformer.
    Neither step requires a concrete resumption. -/
namespace Fresh.Effect.Shallow
open Interval Payload
open Twice (Outer)

structure ArmScheme where
  table : Constraints
  body : ArmPlan

namespace ArmScheme
variable {n : Nat} (s : ArmScheme)

def rows (site : Layout s.body.sites n) (z : Place n)
    (f : Abstract n EndoShape) (k : Abstract n (K .atom)) :=
  outgoing s.body site z f k

theorem bounds (site : Layout s.body.sites n) (z : Place n)
    {f : Abstract n EndoShape} {k : Abstract n (K .atom)}
    {u : Val n EndoShape} {g : Val n (K .atom)} (fn : Models EndoShape f u)
    (next : Models (K .atom) k g) :
    (s.body.lower.reference site z.zone
      ((Env.empty.put (a := EndoShape) (.ret u)).put (a := K .atom) (.ret g))).Fits
      (s.rows site z f k).Has (fun _ => True) := by
  have empty : Related (Facts.empty (n := n)) Env.empty := by intro _ i; cases i
  exact s.body.sound site z ((empty.value fn).value next)

end ArmScheme

namespace Draft
variable (b : Draft)

def infer (i : Inputs) (o : Outer) (v : Center.Declarations) : Option ArmScheme :=
  (b.generate i o).bind fun cs =>
    (Center.infer v (cs ++ i.base)).bind fun table =>
      b.body.lower.map fun p => ⟨table,p⟩

def Typing (i : Inputs) (o : Outer) (v ρ) :=
  b.Uniform i o v ρ ∧ Center.Satisfies v i.base ρ

theorem found (i o v out) :
    b.infer i o v = some out ↔ b.body.lower = some out.body ∧
      ∃ cs, b.generate i o = some cs ∧ Center.infer v (cs ++ i.base) = some out.table := by
  cases out
  simp only [infer,Option.bind_eq_some_iff,Option.map_eq_some_iff,ArmScheme.mk.injEq]
  constructor
  · rintro ⟨cs,g,_,yes,_,low,rfl,rfl⟩
    exact ⟨low,cs,g,yes⟩
  · rintro ⟨low,cs,g,yes⟩
    exact ⟨cs,g,_,yes,_,low,rfl,rfl⟩

theorem principal (i o v ρ) :
    (∃ out, b.infer i o v = some out ∧ Center.Admits v out.table ρ) ↔ b.Typing i o v ρ := by
  constructor
  · rintro ⟨out,ok,adm⟩
    obtain ⟨_,cs,g,yes⟩ := (b.found ..).mp ok
    obtain ⟨sat,base⟩ := List.forall_mem_append.mp ((Center.table_exact yes ρ).mp adm)
    exact ⟨(b.generate_exact ..).mp ⟨cs,g,sat⟩,base⟩
  · rintro ⟨uniform,base⟩
    obtain ⟨cs,g,sat⟩ := (b.generate_exact ..).mpr uniform
    obtain ⟨_,_,_,p,h,_⟩ := uniform
    obtain ⟨table,yes,adm⟩ := (Center.principal v (cs ++ i.base) ρ).mpr
      (List.forall_mem_append.mpr ⟨sat,base⟩)
    have low : b.body.lower = some p.core := by erw [← Source.analyze_core,h]; rfl
    exact ⟨⟨table,p.core⟩,(b.found ..).mpr ⟨low,cs,g,yes⟩,adm⟩

theorem alternatives {i o v out} (ok : b.infer i o v = some out) (extra) :
    (∃ ρ, Center.extend v out.table extra = some ρ) ↔
      ∃ ρ, b.Typing i o v ρ ∧ Center.Satisfies v extra ρ := by
  obtain ⟨_,_,_,yes⟩ := (b.found ..).mp ok
  rw [Center.extend_exact yes]
  apply exists_congr
  intro ρ
  have eq : b.Typing i o v ρ ↔ Center.Admits v out.table ρ := by
    rw [← b.principal,ok]
    simp
  rw [eq,Center.table_exact yes]
  exact List.forall_mem_append

theorem rejected (i o v) : b.infer i o v = none ↔ ¬ ∃ ρ, b.Typing i o v ρ := by
  constructor
  · rintro no ⟨ρ,ty⟩
    obtain ⟨_,yes,_⟩ := (b.principal ..).mpr ty
    rw [no] at yes
    contradiction
  · intro no
    cases ok : b.infer i o v with
    | none => rfl
    | some out =>
      obtain ⟨_,cs,_,yes⟩ := (b.found ..).mp ok
      obtain ⟨ρ,sat⟩ := (Center.infer_exact v (cs ++ i.base)).mp ⟨_,yes⟩
      exact False.elim (no ⟨ρ,(b.principal ..).mp ⟨out,ok,(Center.table_exact yes ρ).mpr sat⟩⟩)

end Draft
end Fresh.Effect.Shallow
