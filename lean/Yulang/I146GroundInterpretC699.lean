import Yulang.I146GroundScopeWalkC699

/-! Semantic meaning of lexical ground codes, including independently
changing precisely one operation-local value in a handler arm. -/
namespace Yulang.I146.C699.Local.GroundScope

open Core.PresenceGeneration (Comp CompTerm TyTerm)
open CommonEffectRecursiveSource (Binding SemanticSignature)
open CommonEffectRequestGeneration (Computation Declaration Declarations localEnv)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Value)
open Yulang.I146.C698.Shared.Assembly.Ground (Code R)
open Yulang.I146.C698.Shared.Assembly.Ground
open Yulang.I145.C696.Readback (codeSlots code_eval_agrees)
open Yulang.I145.C697.Emitter (eqTy_sound eqRow_sound join_empty_left join_empty_right join_idem)
open Yulang.I145.C697.Clamp (VE)
open Yulang.I146.C699.Local (plug plug_at plug_name_else localKey)
open Common (rowEmpty rowJoin)
open CommonSignedRows (commonAlgebra)
open CommonEffectDeclarationInterpretation (interpret interpretAll lookup_interpretAll)

def valCode (s : Nat) (γ : Port n → Computation) (c : Code n) : Computation :=
  c.eval Common.model (decode s γ)

def arity (s : Nat) (γ : Port n → Computation) (xs : List (Code n)) : List (Binding s) :=
  xs.map (fun c => .mono (valCode s γ c))

def signatures : Declarations Empty → List SemanticSignature := interpretAll Empty.elim

theorem signature_at (table : Declarations Empty) (i : Nat) (d : Declaration Empty)
    (hit : table[i]? = some d) : (signatures table)[i]? = some (interpret Empty.elim d) := by
  simp [signatures,lookup_interpretAll, hit]

theorem ground_row_join (s : Nat) (γ : Port n → Computation) (x y : R n) :
    (joined x y).eval Common.model (decode s γ) =
      rowJoin (x.eval Common.model (decode s γ)) (y.eval Common.model (decode s γ)) := by
  unfold joined
  split
  · rename_i e
    obtain rfl := eqRow_sound x y e
    exact (join_idem _).symm
  · split
    · exact (join_empty_left _).symm
    · exact (join_empty_right _).symm
    · rfl

theorem merged_value (s : Nat) (γ : Port n → Computation) (x y : Value n) :
    VE ((merged x y).eval Common.model (decode s γ))
      (.union (x.eval Common.model (decode s γ)) (y.eval Common.model (decode s γ))) := by
  unfold merged
  split
  · rename_i test
    obtain rfl := eqTy_sound x y test
    exact ⟨(Yulang.CommonEffectUniversalArms.union_le_iff _ _ _).mp
       (Common.subtype_refl _) |>.1,
      (Yulang.CommonEffectUniversalArms.union_le_iff _ _ _).mpr
        ⟨Common.subtype_refl _,Common.subtype_refl _⟩⟩
  · exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩

theorem raw_rows_eval (s : Nat) (γ : Port n → Computation) (ks : List Nat) :
    (rows ks).eval Common.model (decode s γ) = RowInference.keysRow (commonAlgebra s) ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change rowJoin ((commonAlgebra s).head k) ((rows ks).eval Common.model (decode s γ)) =
      rowJoin ((commonAlgebra s).head k) (RowInference.keysRow (commonAlgebra s) ks)
    rw [ih]

theorem ground_changed_unused (s : Nat) (γ : Port n → Computation) (j : Nat) (x : Computation)
    (c : Code n) (free : localKey j ∉ codeSlots c) :
    valCode s (plug γ j x) c = valCode s γ c :=
  code_eval_agrees c _ _ (fun k mem => plug_name_else s γ j x k (fun eq => by apply free; unfold localKey; rwa [← eq]))

theorem earlier_codes_do_not_change (s : Nat) (γ : Port n → Computation) (j : Nat) (x : Computation)
    (c : Code n) (earlier : CV j c) :
    valCode s (plug γ j x) c = valCode s γ c := by
  apply ground_changed_unused
  intro mem
  rcases List.mem_append.mp mem with l|r
  · exact Nat.lt_irrefl j (earlier.1 _ l)
  · exact Nat.lt_irrefl j (earlier.2 _ r)

theorem earlier_context_unchanged (s : Nat) (γ : Port n → Computation) (j : Nat) (x : Computation)
    (env : List (Code n)) (earlier : Env j env) :
    arity s (plug γ j x) env = arity s γ env := by
  unfold arity
  apply List.map_congr_left
  intro k m
  rw [earlier_codes_do_not_change s γ j x k (earlier k m)]

theorem closed_signature_type_eval (s : Nat) (γ : Port n → Computation) (d : Declaration Empty)
    (zero : d.locals = 0) (x : TyTerm (Empty ⊕ Fin d.locals)) (locals : Fin d.locals → Common.Ty) :
    (liftType zero x).eval Common.model (decode s γ) =
      x.eval Common.model (localEnv Empty.elim locals) := by
  unfold liftType
  rw [TyTerm.eval_rename]
  congr 1
  funext k
  cases k with
  | inl no => exact no.elim
  | inr i => exact Fin.elim0 (zero ▸ i)

end Yulang.I146.C699.Local.GroundScope
