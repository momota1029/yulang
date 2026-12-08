import Yulang.I144ActualGapC690

/-! Independent composition of exact symbolic source types. Each
semantic result is compared by value subtyping and row weakening. -/
namespace Yulang.I144.C690.FamilySemantics
open Common (Ty Row rowEmpty rowJoin)
open CommonEffectRecursiveSource (Typing SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C689
open Yulang.I143.C688
open Yulang.I143.C687
open Yulang.I143.C679.LetEta (pure comp_refl)
open Inference (Base)

def Typed (table : List (SymbolicCenter.Ref n)) (t : Resolved 1)
    (v : Fin n → Ty) (out : Computation) : Prop :=
  Typing (SymbolicTyping.semantics table v) [] t.embed out

def Exact (table : List (SymbolicCenter.Ref n)) (t : Resolved 1)
    (read : (Fin n → Ty) → Computation) : Prop :=
  ∀ v out, Typed table t v out ↔ Comp.le Common.model (read v) out

theorem legacy_exact (i : SymbolicEntry.Input n) (p : OuterSymbolic.Export n)
    (ret : OuterSymbolic.infer (s := 1) (.family i) = .symbolic p) :
    Exact i.table i.ast (fun v => (p.template.interpret v).numeric) := by
  intro v out
  have checked := ((OuterSymbolic.return_exact i p).mp ret).1
  obtain ⟨source,_,request,handler⟩ := (SymbolicEntry.returned_exact i p.evidence).mp checked
  have shape : SymbolicTyping.TypingAt i v out ↔ Typed i.table i.ast v out := by
    constructor
    · rintro ⟨_,_,_,_,_,_,_,typed⟩
      exact typed
    · intro typed
      exact ⟨p.evidence.sites,p.evidence.active,p.evidence.active,source,request,handler,
        SymbolicCenter.reflexive _ _,typed⟩
  exact shape.symm.trans (OuterSymbolic.source_scheme_exact i p ret v out)

theorem literal (table : List (SymbolicCenter.Ref n)) (b : Base) :
    Exact table (.lit b) (fun _ => pure (.base b)) := by
  intro v out
  constructor
  · intro typed
    cases typed with
    | lit h => exact h
  · exact Typing.lit

theorem empty_record (table : List (SymbolicCenter.Ref n)) :
    Exact table .emptyRecord (fun _ => pure Common.model.exactEmpty) := by
  intro v out
  constructor
  · intro typed
    cases typed with
    | emptyRecord h => exact h
  · exact Typing.emptyRecord

def productComp (x y : Computation) : Computation :=
  (Common.pair x.1 y.1,rowJoin x.2 y.2)

def unionComp (x y : Computation) : Computation :=
  (.union x.1 y.1,rowJoin x.2 y.2)

theorem le_trans (x y z : Computation) (a : Comp.le Common.model x y)
    (b : Comp.le Common.model y z) : Comp.le Common.model x z :=
  ⟨Common.subtype_trans a.1 b.1,fun k hx => b.2 k (a.2 k hx)⟩

theorem pair (table : List (SymbolicCenter.Ref n)) (a b : Resolved 1)
    (x y : (Fin n → Ty) → Computation) (left : Exact table a x) (right : Exact table b y) :
    Exact table (.pair a b) (fun v => productComp (x v) (y v)) := by
  intro v out
  constructor
  · intro typed
    change Typing (SymbolicTyping.semantics table v) [] (.pair a.embed b.embed) out at typed
    cases typed with
    | pair la rb finish =>
      have al := (left v _).mp la
      have br := (right v _).mp rb
      apply le_trans _ _ _ _ finish
      exact ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨al.1,br.1⟩,
        fun p seen => seen.elim (fun h => .inl (al.2 p h)) (fun h => .inr (br.2 p h))⟩
  · intro above
    exact .pair ((left v _).mpr (comp_refl _)) ((right v _).mpr (comp_refl _)) above

theorem variant (table : List (SymbolicCenter.Ref n)) (label : Nat) (a : Resolved 1)
    (x : (Fin n → Ty) → Computation) (child : Exact table a x) :
    Exact table (.variant label a) (fun v => (Common.variant label (x v).1,(x v).2)) := by
  intro v out
  constructor
  · intro typed
    change Typing (SymbolicTyping.semantics table v) [] (.variant label a.embed) out at typed
    cases typed with
    | variant h finish =>
      have sub := (child v _).mp h
      apply le_trans _ _ _ _ finish
      exact ⟨(Common.common_variant_iff _ _ _).mpr sub.1,sub.2⟩
  · intro above
    exact .variant ((child v _).mpr (comp_refl _)) above

theorem pure_branch (table : List (SymbolicCenter.Ref n)) (a b : Resolved 1)
    (x y : (Fin n → Ty) → Computation) (left : Exact table a x) (right : Exact table b y) :
    Exact table (.branch (.lit .bool) a b) (fun v => unionComp (x v) (y v)) := by
  intro v out
  constructor
  · intro typed
    change Typing (SymbolicTyping.semantics table v) [] (.branch (.lit .bool) a.embed b.embed) out at typed
    cases typed with
    | branch guard la rb finish =>
      have al := (left v _).mp la
      have br := (right v _).mp rb
      apply le_trans _ _ _ _ finish
      exact ⟨Common.common_union_mono al.1 br.1,fun p h => Or.inr
        (h.elim (fun h => .inl (al.2 p h)) (fun h => .inr (br.2 p h)))⟩
  · intro above
    refine .branch (eg := rowEmpty) (.lit (comp_refl _)) ((left v _).mpr (comp_refl _))
      ((right v _).mpr (comp_refl _)) ?_
    exact ⟨above.1,fun p h => h.elim False.elim (above.2 p)⟩

end Yulang.I144.C690.FamilySemantics
