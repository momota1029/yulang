import Fresh.EffectOpenFields

/-! Solve coverage backwards. Unhandled alternatives must be absent
    from the input. A variable under whole-tag subtraction therefore
    receives an upper bound on its tags, independent of their payloads. -/
namespace Fresh.Effect.Branch.Open

structure Limit where
  input : Ty
  patterns : List Pat
  deriving Repr, DecidableEq

namespace Limit

def covers (ps : List Pat) (x : Point) := ps.any fun p => (p.pick x).isSome

def accepts (θ : Values) (l : Limit) :=
  (l.input.read θ).all (covers l.patterns)

def collect (ps : List Pat) : Ty → List Limit
  | .fixed [] => []
  | .miss p d => collect (p :: ps) d
  | .plus x y => collect ps x ++ collect ps y
  | d => [⟨d,ps⟩]

theorem match_cons (p ps x) :
    covers (p :: ps) x = true ↔ ((p.pick x).isNone = true → covers ps x = true) := by
  simp only [covers,List.any_cons]
  cases p.pick x <;> simp

theorem collect_exact (d : Ty) (θ ps) :
    (collect ps d).all (accepts θ) = true ↔ (d.read θ).all (covers ps) = true := by
  induction d generalizing ps with
  | plus l r u v => simp [collect,Ty.read,List.all_append,u,v]
  | miss p d ih =>
    simp only [collect,ih,Ty.read,List.all_eq_true,match_cons,List.mem_filter]
    exact ⟨fun h x m => h x m.1 m.2,fun h x m e => h x ⟨m,e⟩⟩
  | fixed xs => cases xs <;> simp [collect,accepts,Ty.read]
  | _ => simp [collect,accepts]

def infer (d : Ty) := collect [] d.reduce

theorem infer_exact (d : Ty) (θ) :
    (infer d).all (accepts θ) = true ↔ d.read θ = [] := by
  rw [infer,collect_exact,Ty.read_reduce]
  cases d.read θ <;> simp [covers]

theorem single (i t) :
    infer (.miss (.tag t .bind) (.var i)) = [⟨.var i,[.tag t .bind]⟩] := rfl

theorem tag_only (d : Ty) (t θ) :
    accepts θ ⟨d,[.tag t .bind]⟩ = true ↔ ∀ p ∈ d.read θ, tag p = some t := by
  rw [accepts,List.all_eq_true]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  cases p with
  | tag u x => by_cases e : t = u <;> simp [covers,Pat.pick,tag,e,eq_comm]
  | _ => simp [covers,Pat.pick,tag]

def forArms {n} (d : Ty) (as : Cases n) := infer ((Split.start d).after as).pending

theorem coverage {n} (d : Ty) (as : Cases n) (θ) :
    (forArms d as).all (accepts θ) = true ↔ Cases.Covered (d.read θ) as := by
  rw [forArms,infer_exact,Split.covered]

theorem catchAll (d : Ty) : infer (.miss .bind d) = [] := by
  simp [infer,Ty.reduce,Ty.exclude,collect]

end Limit
end Fresh.Effect.Branch.Open
