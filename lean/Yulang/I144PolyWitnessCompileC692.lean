import Yulang.I144PolyWitnessProofC692

namespace Yulang.I144.C692.PolyWitness
open C691
open C691.GeneralizedCapture (closure)
open C690.FamilySemantics (le_trans)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (comp_refl)
open CommonPayloadProjection (fieldType)
open CommonRecordTargetProfiles (subtype_required_iff)

variable {table : List (SymbolicCenter.Ref n)} {rhs a b c : Resolved 1} {mask : Fin k → Bool}
variable {q : OpenBody.Packet table (m+1) rhs}

def pair (aP : Packet q mask a) (bP : Packet q mask b) : Packet q mask (.pair a b) :=
  ⟨.pair aP.code bP.code,Bool.and_eq_true_iff.mpr ⟨aP.scope_ok,bP.scope_ok⟩,by
    intro v cap env out
    constructor
    · intro typing
      change Typing _ _ (.pair a.embed b.embed) out at typing
      obtain ⟨x,y,l,r,wider⟩ := (Typing.pair_iff _ _ _ _ _).mp typing
      obtain ⟨i,ok,il⟩ := (aP.exact v cap env x).mp l
      obtain ⟨j,ok',jl⟩ := (bP.exact v cap env y).mp r
      refine ⟨(i,j),⟨ok,ok'⟩,le_trans _ _ _ ?_ wider⟩
      exact ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨il.1,jl.1⟩,
        fun k h => h.elim (fun e => .inl (il.2 k e)) (fun e => .inr (jl.2 k e))⟩
    · rintro ⟨⟨i,j⟩,⟨ok,ok'⟩,above⟩
      exact .pair ((aP.exact v cap env _).mpr ⟨i,ok,comp_refl _⟩)
        ((bP.exact v cap env _).mpr ⟨j,ok',comp_refl _⟩) above⟩

def variant (l : Nat) (p : Packet q mask a) : Packet q mask (.variant l a) :=
  ⟨.variant l p.code,p.scope_ok,by
    intro v cap env out
    constructor
    · intro h
      change Typing _ _ (.variant l a.embed) out at h
      obtain ⟨x,hit,wide⟩ := (Typing.variant_iff _ _ _ _ _).mp h
      obtain ⟨w,valid,below⟩ := (p.exact v cap env x).mp hit
      refine ⟨w,valid,le_trans _ _ _ ?_ wide⟩
      exact ⟨(Common.common_variant_iff _ _ _).mpr below.1,below.2⟩
    · rintro ⟨w,valid,above⟩
      exact .variant ((p.exact v cap env _).mpr ⟨w,valid,comp_refl _⟩) above⟩

def branch (guard : Packet q mask a) (left : Packet q mask b) (right : Packet q mask c) :
    Packet q mask (.branch a b c) :=
  ⟨.branch guard.code left.code right.code,Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨guard.scope_ok,left.scope_ok⟩,right.scope_ok⟩,by
    intro v cap env out
    constructor
    · intro h
      change Typing _ _ (.branch a.embed b.embed c.embed) out at h
      obtain ⟨_,x,y,g,l,r,wider⟩ := (Typing.branch_iff _ _ _ _ _ _).mp h
      obtain ⟨pg,go,gs⟩ := (guard.exact v cap env _).mp g
      obtain ⟨pl,lo,ls⟩ := (left.exact v cap env x).mp l
      obtain ⟨pr,ro,rs⟩ := (right.exact v cap env y).mp r
      refine ⟨(pg,pl,pr),⟨⟨go,gs.1⟩,lo,ro⟩,le_trans _ _ _ ?_ wider⟩
      exact ⟨Common.common_union_mono ls.1 rs.1,fun k h => h.elim
        (fun p => .inl (gs.2 k p)) (fun p => .inr (p.elim (fun x => .inl (ls.2 k x)) (fun y => .inr (rs.2 k y))))⟩
    · rintro ⟨⟨pg,pl,pr⟩,⟨⟨go,kind⟩,lo,ro⟩,above⟩
      exact .branch ((guard.exact v cap env (.base .bool,(guard.code.read q.code v cap env pg).2)).mpr
          ⟨pg,go,kind,Common.rowLe_refl _⟩)
        ((left.exact v cap env _).mpr ⟨pl,lo,comp_refl _⟩)
        ((right.exact v cap env _).mpr ⟨pr,ro,comp_refl _⟩) above⟩

def record (l : Nat) (aP : Packet q mask a) (bP : Packet q mask b) : Packet q mask (.record l a b) :=
  ⟨.record l aP.code bP.code,Bool.and_eq_true_iff.mpr ⟨aP.scope_ok,bP.scope_ok⟩,by
    intro v cap env out
    constructor
    · intro h
      change Typing _ _ (.record l a.embed b.embed) out at h
      obtain ⟨x,y,g,k,width,wider⟩ := (Typing.record_iff _ _ _ _ _ _).mp h
      obtain ⟨p,ready,xs⟩ := (aP.exact v cap env x).mp g
      obtain ⟨w,valid,ys⟩ := (bP.exact v cap env y).mp k
      refine ⟨(p,w),⟨ready,valid,Common.subtype_trans ys.1 width⟩,le_trans _ _ _ ?_ wider⟩
      exact ⟨Common.common_record_mono l xs.1 ys.1,fun k ev => ev.elim
        (fun h => .inl (xs.2 k h)) (fun h => .inr (ys.2 k h))⟩
    · rintro ⟨⟨p,w⟩,⟨ready,valid,width⟩,above⟩
      exact .record ((aP.exact v cap env _).mpr ⟨p,ready,comp_refl _⟩)
        ((bP.exact v cap env _).mpr ⟨w,valid,comp_refl _⟩) width above⟩

def field (tag : Nat) (p : Packet q mask a) : Packet q mask (.field tag a) :=
  ⟨.field tag p.code,p.scope_ok,by
    intro v cap env out
    constructor
    · intro typed
      change Typing _ _ (.field tag a.embed) out at typed
      obtain ⟨witness,er,offer,wider⟩ := (Typing.field_iff _ _ _ _ _).mp typed
      obtain ⟨arg,ready,interval⟩ := (p.exact v cap env _).mp offer
      have needed := (subtype_required_iff _ _ tag).mp interval.1
      let recv := p.code.read q.code v cap env arg
      cases h : fieldType [] tag recv.1 with
      | none =>
        change CommonPayloadProjection.ProfileBelow (fieldType [] tag recv.1) witness at needed
        rw [h] at needed; contradiction
      | some payload =>
        change CommonPayloadProjection.ProfileBelow (fieldType [] tag recv.1) witness at needed
        rw [h] at needed
        refine ⟨arg,⟨ready,payload,h⟩,?_⟩
        change Comp.le Common.model ((fieldType [] tag recv.1).getD .bottom,recv.2) out
        rw [h]
        exact le_trans (payload,recv.2) (witness,er) out ⟨needed,interval.2⟩ wider
    · rintro ⟨arg,⟨ready,payload,projected⟩,wider⟩
      let recv := p.code.read q.code v cap env arg
      have needed := (subtype_required_iff recv.1 payload tag).mpr (by
        change CommonPayloadProjection.ProfileBelow (fieldType [] tag recv.1) payload
        rw [projected]
        exact Common.subtype_refl _)
      have typed := (p.exact v cap env (Common.required tag payload,recv.2)).mpr
        ⟨arg,ready,needed,Common.rowLe_refl _⟩
      refine .field typed ?_
      change Comp.le Common.model ((fieldType [] tag recv.1).getD .bottom,recv.2) out at wider
      rw [projected] at wider
      exact wider⟩

def prefer (q : OpenBody.Packet table (m+1) rhs) (mask : Fin k → Bool) (t : Resolved 1)
    (next : Unit → Option (Packet q mask t)) : Option (Packet q mask t) :=
  ((PolyBody.compile q mask t).map known).orElse next

/-- First reuse the proved least path. A missing least computation does
not itself reject; the applicable constructor may keep local witnesses. -/
def compile (q : OpenBody.Packet table (m+1) rhs) :
    {k : Nat} → (mask : Fin k → Bool) → (term : Resolved 1) → Option (Packet q mask term)
  | k, mask, .var j => prefer q mask (.var j) fun _ =>
    if bound : j < k then
      if general : mask ⟨j,bound⟩ = true then some (value ⟨j,bound⟩ general) else none
    else none
  | _, mask, .lam a => prefer q mask (.lam a) fun _ =>
    (compile q (monoPush mask) a).map lambdaPacket
  | k, mask, .app (.var j) a => prefer q mask (.app (.var j) a) fun _ =>
    if bound : j < k then
      if general : mask ⟨j,bound⟩ = true then
        (compile q mask a).map (polyCall ⟨j,bound⟩ general)
      else do return applyPacket (← compile q mask (.var j)) (← compile q mask a)
    else none
  | _, mask, .app f a => prefer q mask (.app f a) fun _ =>
    do return applyPacket (← compile q mask f) (← compile q mask a)
  | _, mask, .letE a b => prefer q mask (.letE a b) fun _ =>
    if ordinary : a.embed.isValue = false then do
      let p ← compile q mask a
      let q' ← compile q (monoPush mask) b
      return computed p q' ordinary
    else none
  | _, mask, .pair a b => prefer q mask (.pair a b) fun _ =>
    do return pair (← compile q mask a) (← compile q mask b)
  | _, mask, .variant label a => prefer q mask (.variant label a) fun _ =>
    (compile q mask a).map (variant label)
  | _, mask, .branch g a b => prefer q mask (.branch g a b) fun _ =>
    do return branch (← compile q mask g) (← compile q mask a) (← compile q mask b)
  | _, mask, .record label a b => prefer q mask (.record label a b) fun _ =>
    do return record label (← compile q mask a) (← compile q mask b)
  | _, mask, .field label a => prefer q mask (.field label a) fun _ =>
    (compile q mask a).map (field label)
  | _, mask, t => (PolyBody.compile q mask t).map known
termination_by structural _ _ term => term

end Yulang.I144.C692.PolyWitness
