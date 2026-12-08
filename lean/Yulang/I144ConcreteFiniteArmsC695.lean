import Yulang.I144ReifiedFiniteCoverC695

namespace Yulang.I144.C695.Concrete
open C694 (Output RowCode Shape Closed eval SourceCert Search bindings armEnv arm_env_exact onReturn residual lookupSchema)
open C693.GroundSchema (schema declaration)
open C693.GenericFamily (semantics lookup)
open C690.HandlerComposition (operation returns)
open C694.FiniteCover (frame handler_common_target)
open CommonEffectRecursiveSource (Typing)
open CommonEffectRequestGeneration (Declaration Declarations Permission Computation)
open CommonEffectOutputWeakening (typing_weaken)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)

def joinRows : List Output → RowCode
  | [] => .empty
  | x::xs => x.row.join (joinRows xs)

theorem each_row_below (os : List Output) (o : Output) (mem : o ∈ os) :
    Common.rowLe o.row.model (joinRows os).model := by
  induction os with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact fun i h => Or.inl h
    · exact fun i h => Or.inr (ih rest i h)

def upper (o : Output) : Closed :=
  (quote o.value).map Subtype.val |>.getD .top

theorem upper_sound (o : Output) : Common.Subtype o.value.model (eval (upper o)) := by
  unfold upper
  cases h : quote o.value with
  | none => exact CommonEffectTypeNormalisation.subtype_top _
  | some p =>
    change Common.Subtype o.value.model (eval p.val)
    rw [p.property]
    exact Common.subtype_refl _

def joinTypes : List Output → Closed
  | [] => .bottom
  | x::xs => .union (upper x) (joinTypes xs)

theorem each_type_below (os : List Output) (o : Output) (mem : o ∈ os) :
    Common.Subtype o.value.model (eval (joinTypes os)) := by
  induction os with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact Common.subtype_trans (upper_sound o) (fun _ => CommonFinite.producerLe_union_left _ _)
    · exact Common.subtype_trans (ih rest) (fun _ => CommonFinite.producerLe_union_right _ _)

variable {ds : Declarations Empty} {env : List Output} {a b c : Resolved s}

structure ArmBatch (ds : Declarations Empty) (env : List Output)
    (d : Declaration Empty) (input : Output) (arm : Resolved s)
    (samples : List (Fin d.locals → Closed)) where
  seen : List Output
  typed : ∀ l ∈ samples, ∃ q ∈ seen,
    Typing (semantics (schema ds) Fin.elim0)
      (operation (bindings env) ((declaration d).interpret Fin.elim0) (evaluate l) input.model)
      arm.embed q.model

def collect (d : Declaration Empty) (input : Output) (arm : Resolved s)
    (check : ∀ l, Search (SourceCert (schema ds) (armEnv env input d l) arm)) :
    (xs : List (Fin d.locals → Closed)) → Search (ArmBatch ds env d input arm xs)
  | [] => pure ⟨[],by intro l h; cases h⟩
  | l::ls => do
    let front ← check l
    let rest ← collect d input arm check ls
    return ⟨front.val :: rest.seen,fun k hit => by
      rcases List.mem_cons.mp hit with rfl | restHit
      · exact ⟨front.val,List.mem_cons_self,arm_env_exact env input d k ▸ front.property⟩
      · obtain ⟨q,hq,ok⟩ := rest.typed k restHit
        exact ⟨q,List.mem_cons_of_mem _ hq,ok⟩⟩

def assemble (perm : Permission) (op : Nat) (d : Declaration Empty)
    (hit : ds[op]? = some d) (allowed : perm.allows d.key = true)
    (input : SourceCert (schema ds) env a)
    (ret : SourceCert (schema ds) (onReturn env input.val) b)
    (cover : Reified (schema ds) (declaration d) c)
    (arms : ArmBatch ds env d input.val c cover.samples) :
    SourceCert (schema ds) env (.handler perm op a b c) :=
  let sig := (declaration d).interpret Fin.elim0
  let all := ret.val :: arms.seen
  let answer : Output :=
    ⟨.code (joinTypes all),(residual d input.val).join (joinRows all)⟩
  ⟨answer,by
    have frameT : Comp.le Common.model (frame sig input.val.model ret.val.model) answer.model := by
      refine ⟨each_type_below all ret.val List.mem_cons_self,fun j h => ?_⟩
      exact h.elim Or.inl (fun r => Or.inr (each_row_below all ret.val List.mem_cons_self j r))
    have armAll := (cover.models (bindings env) input.val.model answer.model).mp (by
      intro l mem
      obtain ⟨v,haveV,typed⟩ := arms.typed l mem
      have present : v ∈ all := List.mem_cons_of_mem _ haveV
      exact typing_weaken typed answer.model
        ⟨each_type_below all v present,fun j h => Or.inr (each_row_below all v present j h)⟩)
    exact (handler_common_target _ _ perm op a.embed b.embed c.embed sig answer.model
      (lookup Fin.elim0 op (declaration d) (lookupSchema d hit)) allowed).mpr
      ⟨input.val.model,ret.val.model,input.property,ret.property,frameT,armAll⟩⟩

end Yulang.I144.C695.Concrete
