import Yulang.GeneralDeclarativeI65I74SurfaceA2S3Catalogue600

/-! Constructor and role catalogues have no entries below the genuine
source namespace, except the fixed builtin list constructor. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
open SurfaceA2Goal594
open SurfaceA1Goal570 (key listKey labelKey)
open GeneralDeclarationPatterns (Constructor)

theorem constructor_catalogue_iff_written_enum_or_builtin_list {f : File}
    {n : Nat} {c : Constructor} :
    constructors f n = some c ↔
      (n = listKey ∧ c = ⟨[.type],listKey⟩) ∨
      ∃ i name tag, n = key i ∧ atStmt f i = some (.enum name tag) ∧ c = ⟨[],key i⟩ := by
  constructor
  · intro h
    by_cases isList : n = listKey
    · subst n
      exact Or.inl ⟨rfl,Option.some.inj (h.symm.trans (source_list_has_one_argument_constructor f))⟩
    · unfold constructors at h
      simp only [isList,ite_false] at h
      split at h
      · rename_i isOrd
        cases atS : atStmt f (n-16) with
        | none => simp [atS] at h
        | some st =>
          cases st with
          | enum name tag =>
            have eqc : (⟨[],n⟩ : Constructor) = c := by simpa [atS] using h
            exact Or.inr ⟨n-16,name,tag,isOrd.symm,atS,eqc.symm.trans (congrArg (fun k => (⟨[],k⟩ : Constructor)) isOrd.symm)⟩
          | role | impl | recursive | call => simp [atS] at h
      · simp at h
  · rintro (⟨rfl,rfl⟩ | ⟨i,name,tag,rfl,atS,rfl⟩)
    · exact source_list_has_one_argument_constructor f
    · exact source_enum_has_zero_argument_constructor (show EnumAt f name i from ⟨tag,atS⟩)

def OriginalRoleKey (f : File) (n : Nat) : Prop :=
  ∃ i r, n = key i ∧ atStmt f i = some (.role r)

theorem role_arity_one_iff_named_at_written_source_key {f : File} {n : Nat} :
    (roleCatalogue f n).arity = 1 ↔ OriginalRoleKey f n := by
  constructor
  · intro arity
    unfold roleCatalogue at arity
    by_cases good : key (n-16) = n
    · cases loc : atStmt f (n-16) with
      | none => simp [good,loc] at arity
      | some st =>
        cases st with
        | role r => exact ⟨n-16,r,good.symm,loc⟩
        | enum | impl | recursive | call => simp [good,loc] at arity
    · simp [good] at arity
  · rintro ⟨i,r,rfl,loc⟩
    exact (source_role_has_arity_one_and_only_its_written_output
      (show RoleAt f r.name i r from ⟨loc,rfl⟩)).1

theorem unknown_role_key_has_no_arity_or_output {f : File} {n : Nat}
    (notWritten : ¬ OriginalRoleKey f n) :
    (roleCatalogue f n).arity = 0 ∧ ∀ field, (roleCatalogue f n).assoc field = none := by
  by_cases good : key (n-16) = n
  · cases loc : atStmt f (n-16) with
    | none =>
      constructor
      · simp [roleCatalogue,good,loc]
      · intro field
        simp [roleCatalogue,good,loc] <;> rfl
    | some st =>
      cases st with
      | role r => exact False.elim (notWritten ⟨n-16,r,good.symm,loc⟩)
      | enum | impl | recursive | call =>
        constructor
        · simp [roleCatalogue,good,loc]
        · intro field
          simp [roleCatalogue,good,loc] <;> rfl
  · constructor
    · simp [roleCatalogue,good]
    · intro field
      simp [roleCatalogue,good] <;> rfl


theorem every_output_signature_is_written_and_has_no_default {f : File}
    {n field : Nat} {body : Option Yulang.Roles.Term} :
    (roleCatalogue f n).assoc field = some body ↔
      ∃ i r name, n = key i ∧ atStmt f i = some (.role r) ∧
        r.out = some name ∧ field = labelKey name ∧ body = none := by
  constructor
  · intro got
    have known : OriginalRoleKey f n := by
      by_cases ok : OriginalRoleKey f n
      · exact ok
      · have no := (unknown_role_key_has_no_arity_or_output ok).2 field
        rw [no] at got
        contradiction
    obtain ⟨i,r,rfl,loc⟩ := known
    have laws := (source_role_has_arity_one_and_only_its_written_output
      (show RoleAt f r.name i r from ⟨loc,rfl⟩)).2 field
    rw [laws] at got
    split at got
    · rename_i matching
      obtain ⟨name,rout,id⟩ := Option.map_eq_some_iff.mp matching
      exact ⟨i,r,name,rfl,loc,rout,id.symm,(Option.some.inj got).symm⟩
    · contradiction
  · rintro ⟨i,r,name,rfl,loc,rout,rfl,rfl⟩
    have laws := (source_role_has_arity_one_and_only_its_written_output
      (show RoleAt f r.name i r from ⟨loc,rfl⟩)).2 (labelKey name)
    simp [laws,rout]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
