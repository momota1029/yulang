import Yulang.I144GroundPreparedC691
import Yulang.CommonRecordTargetProfiles

/-! A separate closed-family constructor layer. The frozen interface and F
are not edited. The finite code retains a Boolean-guard obligation and
projects fields through the common required-field theorem, not ad-hoc rules
for source fixtures. -/
namespace Yulang.I144.C691.Composed
open Common (Ty rowEmpty)
open CommonEffectRecursiveSource (Typing)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (comp_refl)
open C690.FamilySemantics (Typed productComp le_trans)
open CommonPayloadProjection (fieldType ProfileBelow)

inductive Code (n : Nat) where
  | existing : C690.ResidualComposition.IR n → Code n
  | pair : Code n → Code n → Code n
  | variant : Nat → Code n → Code n
  | branch : Code n → Code n → Code n → Code n
  | record : Nat → Code n → Code n → Code n
  | field : Nat → Code n → Code n

def Code.read (v : Fin n → Ty) : Code n → Computation
  | .existing p => p.read v
  | .pair p q => productComp (p.read v) (q.read v)
  | .variant tag p => (Common.variant tag (p.read v).1,(p.read v).2)
  | .branch g p q => (Common.model.union (p.read v).1 (q.read v).1,
      Common.model.join (g.read v).2 (Common.model.join (p.read v).2 (q.read v).2))
  | .record tag p q => (Common.model.record tag (p.read v).1 (q.read v).1,
      Common.model.join (p.read v).2 (q.read v).2)
  | .field tag p => (Option.getD (fieldType [] tag (p.read v).1) .bottom,(p.read v).2)

def Code.Holds (v : Fin n → Ty) : Code n → Prop
  | .existing p => p.holds v
  | .pair p q => p.Holds v ∧ q.Holds v
  | .variant _ p => p.Holds v
  | .branch g p q => (g.Holds v ∧ Common.Subtype (g.read v).1 (.base .bool)) ∧ (p.Holds v ∧ q.Holds v)
  | .record _ p q => p.Holds v ∧ q.Holds v ∧ Common.Subtype (q.read v).1 Common.emptyRecord
  | .field tag p => p.Holds v ∧ ∃ value, fieldType [] tag (p.read v).1 = some value

structure Packet (table : List (SymbolicCenter.Ref n)) (e : Resolved 1) where
  code : Code n
  exact : ∀ v out, Typed table e v out ↔ code.Holds v ∧ Comp.le Common.model (code.read v) out

def fromExisting (p : C690.ResidualComposition.Packet table e) : Packet table e :=
  ⟨.existing p.ir,p.exact⟩

variable {table : List (SymbolicCenter.Ref n)} {a b c : Resolved 1}

def pair (p : Packet table a) (q : Packet table b) : Packet table (.pair a b) :=
  ⟨.pair p.code q.code,by
    intro v out
    constructor
    · intro typed
      change Typing _ [] (.pair a.embed b.embed) out at typed
      cases typed with
      | pair first second wider =>
        obtain ⟨l,ll⟩ := (p.exact v _).mp first
        obtain ⟨r,rr⟩ := (q.exact v _).mp second
        refine ⟨⟨l,r⟩,le_trans _ _ _ ?_ wider⟩
        exact ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨ll.1,rr.1⟩,
          fun k h => h.elim (fun e => .inl (ll.2 k e)) (fun e => .inr (rr.2 k e))⟩
    · rintro ⟨⟨l,r⟩,wider⟩
      exact .pair ((p.exact v _).mpr ⟨l,comp_refl _⟩) ((q.exact v _).mpr ⟨r,comp_refl _⟩) wider⟩

def variant (tag : Nat) (p : Packet table a) : Packet table (.variant tag a) :=
  ⟨.variant tag p.code,by
    intro v out
    constructor
    · intro typed
      change Typing _ [] (.variant tag a.embed) out at typed
      cases typed with
      | variant first wider =>
        obtain ⟨l,ll⟩ := (p.exact v _).mp first
        refine ⟨l,le_trans _ _ _ ?_ wider⟩
        exact ⟨(Common.common_variant_iff _ _ _).mpr ll.1,ll.2⟩
    · rintro ⟨l,wider⟩
      exact .variant ((p.exact v _).mpr ⟨l,comp_refl _⟩) wider⟩

def branch (g : Packet table a) (p : Packet table b) (q : Packet table c) :
    Packet table (.branch a b c) :=
  ⟨.branch g.code p.code q.code,by
    intro v out
    constructor
    · intro typed
      change Typing _ [] (.branch a.embed b.embed c.embed) out at typed
      cases typed with
      | branch first second third wider =>
        obtain ⟨x,xx⟩ := (g.exact v _).mp first
        obtain ⟨l,ll⟩ := (p.exact v _).mp second
        obtain ⟨r,rr⟩ := (q.exact v _).mp third
        refine ⟨⟨⟨x,xx.1⟩,l,r⟩,le_trans _ _ _ ?_ wider⟩
        exact ⟨Common.common_union_mono ll.1 rr.1,fun k h => h.elim (fun e => .inl (xx.2 k e))
          (fun e => .inr (e.elim (fun x => .inl (ll.2 k x)) (fun x => .inr (rr.2 k x))))⟩
    · rintro ⟨⟨⟨x,isBool⟩,l,r⟩,wider⟩
      exact .branch ((g.exact v (.base .bool,(g.code.read v).2)).mpr ⟨x,isBool,fun _ h => h⟩)
        ((p.exact v _).mpr ⟨l,comp_refl _⟩) ((q.exact v _).mpr ⟨r,comp_refl _⟩) wider⟩

def record (tag : Nat) (p : Packet table a) (q : Packet table b) : Packet table (.record tag a b) :=
  ⟨.record tag p.code q.code,by
    intro v out
    constructor
    · intro typed
      change Typing _ [] (.record tag a.embed b.embed) out at typed
      cases typed with
      | record first rest width wider =>
        obtain ⟨l,ll⟩ := (p.exact v _).mp first
        obtain ⟨r,rr⟩ := (q.exact v _).mp rest
        refine ⟨⟨l,r,Common.subtype_trans rr.1 width⟩,le_trans _ _ _ ?_ wider⟩
        exact ⟨Common.common_record_mono _ ll.1 rr.1,fun k h => h.elim (fun e => .inl (ll.2 k e))
          (fun e => .inr (rr.2 k e))⟩
    · rintro ⟨⟨l,r,width⟩,wider⟩
      exact .record ((p.exact v _).mpr ⟨l,comp_refl _⟩) ((q.exact v _).mpr ⟨r,comp_refl _⟩) width wider⟩

open CommonRecordTargetProfiles (subtype_required_iff)

def field (tag : Nat) (p : Packet table a) : Packet table (.field tag a) :=
  ⟨.field tag p.code,by
    intro v out
    constructor
    · intro typed
      change Typing _ [] (.field tag a.embed) out at typed
      cases typed with
      | field offered wider =>
        rename_i witness er
        obtain ⟨holds,interval⟩ := (p.exact v _).mp offered
        have needed := (subtype_required_iff _ _ tag).mp interval.1
        cases h : fieldType [] tag (p.code.read v).1 with
        | none => rw [h] at needed; contradiction
        | some payload =>
          have pay : Common.Subtype payload witness := by rw [h] at needed; exact needed
          refine ⟨⟨holds,payload,h⟩,?_⟩
          change Comp.le Common.model
            ((fieldType [] tag (p.code.read v).1).getD .bottom,(p.code.read v).2) out
          rw [h]
          exact le_trans (payload,(p.code.read v).2) (witness,er) out ⟨pay,interval.2⟩ wider
    · rintro ⟨⟨holds,payload,projected⟩,wider⟩
      have needed := (subtype_required_iff (p.code.read v).1 payload tag).mpr (by
        rw [projected]
        exact Common.subtype_refl _)
      have typed := (p.exact v (Common.required tag payload,(p.code.read v).2)).mpr
        ⟨holds,needed,fun _ h => h⟩
      refine .field typed ?_
      change Comp.le Common.model
        ((fieldType [] tag (p.code.read v).1).getD .bottom,(p.code.read v).2) out at wider
      rw [projected] at wider
      exact wider⟩

def compile (table : List (SymbolicCenter.Ref n)) : (e : Resolved 1) → Option (Packet table e)
  | .pair a b => do return pair (← compile table a) (← compile table b)
  | .variant tag a => do return variant tag (← compile table a)
  | .branch g a b => do return branch (← compile table g) (← compile table a) (← compile table b)
  | .record tag a b => do return record tag (← compile table a) (← compile table b)
  | .field tag a => do return field tag (← compile table a)
  | e => (C690.ResidualComposition.compile table e).map fromExisting

end Yulang.I144.C691.Composed
