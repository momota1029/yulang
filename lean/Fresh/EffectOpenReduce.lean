import Fresh.EffectOpenGrowth

/-! Rewrite the payload of a binding while type variables are still
    symbolic. The internal order of alternatives is preserved here. -/
namespace Fresh.Effect.Branch.Open

deriving instance DecidableEq for Pat
deriving instance DecidableEq for Ty

namespace Ty

def union (x y : Ty) :=
  if x = .fixed [] then y else if y = .fixed [] then x else Ty.plus x y

theorem read_union (θ x y) : (union x y).read θ = x.read θ ++ y.read θ := by
  unfold union
  split <;> try split
  all_goals simp_all [read]

def project (t : String) : Ty → Ty
  | .tagged u x => if t = u then x else .fixed []
  | .plus l r => union (project t l) (project t r)
  | .fixed xs => .fixed ((Pat.tag t .bind).bindings xs)
  | d => d.slot t

theorem read_project (t d θ) : (project t d).read θ = (slot d t).read θ := by
  induction d with
  | plus l r u v => simp [project,read_union,u,v,slot,read,Pat.bindings]
  | tagged u x =>
    by_cases e : t = u
    · subst u; simp [project,read,slot,Pat.bindings,List.filterMap_map,Function.comp_def,Pat.pick]
    · simp [project,read,slot,Pat.bindings,List.filterMap_map,Function.comp_def,Pat.pick,e]
  | _ => rfl

def omitTag (t : String) : Ty → Ty
  | .tagged u x => if t = u then .fixed [] else .tagged u x
  | .plus l r => union (omitTag t l) (omitTag t r)
  | .fixed xs => .fixed (xs.filter fun p => ((Pat.tag t .bind).pick p).isNone)
  | d => .miss (.tag t .bind) d

theorem reject_all (xs : Domain) (p : Point → Bool) (no : ∀ x, p x = false) :
    xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.filter_cons,no,Bool.false_eq_true,ite_false,ih]

theorem read_omitTag (t d θ) : (omitTag t d).read θ = (miss (.tag t .bind) d).read θ := by
  induction d with
  | plus l r u v => simp only [omitTag,read_union,u,v,read,List.filter_append]
  | tagged u x =>
    rw [omitTag]
    split
    · subst u
      rw [read,read,read,List.filter_map]
      rw [reject_all _ _ (fun p => by simp [Pat.pick])]; rfl
    · rename_i ne
      rw [read,read,read,List.filter_map]
      exact congrArg (List.map (Data.tag u)) (List.filter_eq_self.mpr
        (fun p _ => by simp only [Function.comp_apply,Pat.pick,ne,ite_false,Option.isNone_none])).symm
  | _ => rfl

def select (d : Ty) : Pat → Ty
  | .bind => d
  | .tag t .bind => project t d
  | p => .bound p d

def exclude (d : Ty) : Pat → Ty
  | .bind => .fixed []
  | .tag t .bind => omitTag t d
  | p => .miss p d

theorem read_select (d p θ) : (select d p).read θ = (bound p d).read θ := by
  cases p with
  | bind => simp [select,read,Pat.bindings,Pat.pick]
  | tag t q => cases q <;> first | exact read_project .. | rfl
  | _ => rfl

theorem read_exclude (d p θ) : (exclude d p).read θ = (miss p d).read θ := by
  cases p with
  | bind =>
    rw [exclude,read,read]
    exact (reject_all _ _ fun _ => rfl).symm
  | tag t q => cases q <;> first | exact read_omitTag .. | rfl
  | _ => rfl

def live (a b : Ty) :=
  if a = b then a else if b = .fixed [] then .fixed [] else visible a b

theorem read_live (a b θ) : (live a b).read θ = (visible a b).read θ := by
  unfold live
  split
  · subst b
    symm
    apply List.filter_eq_self.mpr
    exact fun x m => List.any_eq_true.mpr ⟨x,m,decide_eq_true rfl⟩
  · split
    · subst b
      rw [read,read,read,Scope.visible]
      exact (reject_all _ _ fun _ => rfl).symm
    · rfl

def reduce : Ty → Ty
  | .plus l r => union l.reduce r.reduce
  | .tagged t x => .tagged t x.reduce
  | .bound p x => x.reduce.select p
  | .miss p x => x.reduce.exclude p
  | .visible a b => live a.reduce b.reduce
  | x => x

theorem read_reduce (d : Ty) (θ) : d.reduce.read θ = d.read θ := by
  induction d <;> simp only [reduce,read_union,read_select,read_exclude,read_live,read, *]

end Ty
end Fresh.Effect.Branch.Open
