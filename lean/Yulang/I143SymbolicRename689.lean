import Yulang.I143AliasResume689

/-! Reindex bound and free family slots without changing the authored
numeric declaration positions. Injective renaming preserves actual
outcomes in both directions; a substitution may legitimately identify
two names and cannot in general reflect a previously deferred result. -/
namespace Yulang.I143.C689.SymbolicRename
open Yulang.I143.C687
open Yulang.I143.C688
open SymbolicEntry (Input Outcome infer Evidence)
open SymbolicResidual (Alias)
open Common (Ty)

def input (f : Fin n → Fin m) (i : Input n) : Input m :=
  ⟨i.table.map (SymbolicCenter.rename f),i.ast⟩

def alternative (f : Fin n → Fin m) (a : SymbolicEntry.Alternative n) : SymbolicEntry.Alternative m :=
  ⟨SymbolicCenter.rename f a.active,a.sites,a.original⟩

def obligation (f : Fin n → Fin m) (r : Alias n) : Alias m :=
  ⟨r.sites,SymbolicCenter.rename f r.request,SymbolicCenter.rename f r.handler⟩

def outcome (f : Fin n → Fin m) : Outcome n → Outcome m
  | .symbolic a => .symbolic (alternative f a)
  | .deferred i => .deferred (input f i)

theorem ref_injective (f : Fin n → Fin m) (hf : Function.Injective f) :
    Function.Injective (SymbolicCenter.rename f) := by
  intro x y eq
  have d := congrArg SymbolicCenter.Ref.declaration eq
  have a := hf (congrArg SymbolicCenter.Ref.center eq)
  cases x; cases y
  congr

theorem return_preserved (f : Fin n → Fin m) (i : Input n) (a : SymbolicEntry.Alternative n)
    (ret : infer i = .symbolic a) : infer (input f i) = .symbolic (alternative f a) := by
  obtain ⟨code,original,req,hd⟩ := (SymbolicEntry.returned_exact i a).mp ret
  apply (SymbolicEntry.returned_exact _ _).mpr
  exact ⟨code,original,by simp [input,alternative,req],by simp [input,alternative,hd]⟩

theorem return_reflected (f : Fin n → Fin m) (hf : Function.Injective f)
    (i : Input n) (a : SymbolicEntry.Alternative m)
    (ret : infer (input f i) = .symbolic a) :
    ∃ old, infer i = .symbolic old ∧ alternative f old = a := by
  obtain ⟨code,original,req,hd⟩ := (SymbolicEntry.returned_exact _ _).mp ret
  simp only [input,List.getElem?_map] at req hd
  obtain ⟨x,hx,eqx⟩ := Option.map_eq_some_iff.mp req
  obtain ⟨y,hy,eqy⟩ := Option.map_eq_some_iff.mp hd
  have eq := ref_injective f hf (eqx.trans eqy.symm)
  subst y
  refine ⟨⟨x,a.sites,i.ast⟩,(SymbolicEntry.returned_exact _ _).mpr ⟨code,rfl,hx,hy⟩,?_⟩
  cases a
  simp_all [alternative,input]

theorem infer_natural (f : Fin n → Fin m) (hf : Function.Injective f) (i : Input n) :
    infer (input f i) = outcome f (infer i) := by
  cases found : infer i with
  | symbolic a =>
    exact return_preserved f i a found
  | deferred j =>
    have jEq := SymbolicEntry.unchanged_on_defer _ _ found
    subst j
    cases new : infer (input f i) with
    | symbolic a =>
      obtain ⟨old,hr,_⟩ := return_reflected f hf i a new
      rw [found] at hr
      contradiction
    | deferred j =>
      have eq := SymbolicEntry.unchanged_on_defer _ _ new
      exact congrArg Outcome.deferred eq

theorem residual_preserved (f : Fin n → Fin m) (i : Input n) (r : Alias n)
    (inspect : SymbolicResidual.inspect i = some r) :
    SymbolicResidual.inspect (input f i) = some (obligation f r) := by
  obtain ⟨code,req,hd⟩ := (SymbolicResidual.inspect_exact _ _).mp inspect
  apply (SymbolicResidual.inspect_exact _ _).mpr
  exact ⟨code,by simp [input,obligation,req],by simp [input,obligation,hd]⟩

theorem residual_pullback (f : Fin n → Fin m) (r : Alias n) (v : Fin m → Ty) :
    (obligation f r).Holds v ↔ r.Holds (v ∘ f) :=
  SymbolicCenter.rename_matches f _ _ v

theorem valuation_pullback (f : Fin n → Fin m) (a : SymbolicEntry.Alternative n) (v : Fin m → Ty) :
    (alternative f a).scheme v = a.scheme (v ∘ f) := rfl

end Yulang.I143.C689.SymbolicRename
