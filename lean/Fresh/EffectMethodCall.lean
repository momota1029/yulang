import Fresh.EffectMethodExact

/-! Lower an effect method to the same application as an explicit path.
    The receiver plan is shared by selection and application. A missing
    or ill-shaped target does not permit trying a lower tier. -/
namespace Fresh.Effect.Dot.Site
open Yulang.Methods

abbrev Body := (r : Shape) × Source [] r

def declaration : Selection Target → Option Nat
  | .unique (.effect _ d) => some d
  | _ => none

theorem declaration_exact (v d) :
    declaration v = some d ↔ ∃ p, v = .unique (.effect p d) := by
  cases v with
  | unique t => cases t <;> simp [declaration]
  | _ => simp [declaration]

variable {a b : Shape} (s : Site) (bodies : Nat → Option Body) (e : Source [] a)

def call (b : Shape) : Option (Plan [] b) := do
  let q ← e.lower
  let d ← declaration (s.resolve (parents q.rows (home _)))
  let body ← bodies d
  Source.apply? b (← body.2.lower) q

theorem call_exact (out : Plan [] b) :
    s.call bodies e b = some out ↔
      ∃ q p d, ∃ body : Body, e.lower = some q ∧
        s.Answers (fun j => ∃ op, q.rows.Has (raw ⟨j,op⟩)) (.unique (.effect p d)) ∧
        bodies d = some body ∧ (Source.app (b := b) body.2 e).lower = some out := by
  simp only [call,Option.bind_eq_bind,Option.bind_eq_some_iff,declaration_exact]
  constructor
  · rintro ⟨q,h,d,⟨p,m⟩,f,body,t,u,v⟩
    exact ⟨q,p,d,f,h,(s.row_exact q.rows (home _) _).mp m,body,
      by rw [Source.lower,u,h]; exact v⟩
  · rintro ⟨q,p,d,f,h,m,body,v⟩
    rw [Source.lower,h] at v
    exact ⟨q,h,d,⟨p,(s.row_exact q.rows (home _) _).mpr m⟩,f,body,
      Option.bind_eq_some_iff.mp v⟩

theorem execution {out : Plan [] b} (ok : s.call bodies e b = some out) :
    ∃ d, ∃ body : Body, bodies d = some body ∧
      (Source.app (b := b) body.2 e).Well ∧
      (Source.app (b := b) body.2 e).lower = some out ∧
      out.execute.Fits (denotes out.rows.events) (Models b out.summary.2) := by
  obtain ⟨_,_,d,f,_,_,h,r⟩ := (s.call_exact bodies e out).mp ok
  exact ⟨d,f,h,(Source.lower_exact _).mp (by rw [r]; rfl),r,out.concrete⟩

end Fresh.Effect.Dot.Site
