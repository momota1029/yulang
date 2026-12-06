import ArgEnvelope669

namespace Dots.I137.C669
open Dots.I137.C666 Dots.I137.C667.Mask Dots.I137.C668

def originalSlice (raw : Bytes) (w : Range) : Bytes :=
  (raw.drop w.lo).take (w.hi - w.lo)

structure ArgPacket where
  physical : FieldPacket
  argument : TinyArgument
  deriving DecidableEq, Repr

def argumentSite (raw : Bytes) : Option ArgPacket := do
  let p ← fixedSourcePlan raw
  let a ← readArgument (originalSlice raw p.proposal.spans.argument)
  return ⟨p,a⟩

def SiteWritten (raw : Bytes) (out : ArgPacket) : Prop :=
  FixedSourceWritten raw out.physical ∧
  ∃ inside, originalSlice raw out.physical.proposal.spans.argument = 40::(inside++[41]) ∧
    InnerWritten inside out.argument

theorem site_exact (raw : Bytes) (out : ArgPacket) :
    argumentSite raw = some out ↔ SiteWritten raw out := by
  constructor
  · intro h
    unfold argumentSite at h
    obtain ⟨physical,p,tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨arg,a,k⟩ := Option.bind_eq_some_iff.mp tail
    cases k
    exact ⟨(fixed_source_plan_exact _ _).mp p,(argument_exact _ _).mp a⟩
  · rintro ⟨p,a⟩
    cases out with
    | mk physical arg =>
      have front := (fixed_source_plan_exact _ _).mpr p
      have body := (argument_exact _ _).mpr a
      simp [argumentSite,front,body]

theorem argument_is_inside_original (raw : Bytes) (out : ArgPacket)
    (h : argumentSite raw = some out) :
    let a := out.physical.proposal.spans.argument
    a.lo < a.hi ∧ a.hi < raw.length ∧ (originalSlice raw a).length = a.hi-a.lo ∧
    raw[a.lo]? = some 40 := by
  obtain ⟨written,arg⟩ := (site_exact _ _).mp h
  obtain ⟨_,win,_,_,_,physical⟩ := written
  have geometry := (fixed_field_physical_source _ _ _ _ _ _ physical).1
  have positive := geometry.2.2.2.2.2.1
  have last := geometry.2.2.2.2.2.2
  obtain ⟨pre,line,source,_,end'⟩ :=
    (TerminalWindow.window_has_exact_raw_line raw _ _).mp win
  have wire : out.physical.window.hi+1 = raw.length := by
    rw [source.1,end']
    simp [Nat.add_assoc]
  let a := out.physical.proposal.spans.argument
  have bounds : a.hi-a.lo ≤ raw.length-a.lo := by simp [a]; omega
  have len : (originalSlice raw a).length = a.hi-a.lo := by
    simp [originalSlice,List.length_take,Nat.min_eq_left bounds]
  obtain ⟨s,slice,_⟩ := arg
  have pos : 0 < a.hi-a.lo := by change a.lo < a.hi at positive; omega
  have first : (originalSlice raw a)[0]? = some 40 := by simp [show originalSlice raw a = _ from slice]
  have match' : (originalSlice raw a)[0]? = raw[a.lo]? := by
    simp [originalSlice,List.getElem?_drop,pos,Nat.add_zero]
  exact ⟨positive,by change out.physical.proposal.spans.argument.hi < raw.length; omega,len,match'.symm.trans first⟩

/-- Extra source-side filter for a narrow argument fragment; a supplied
actual same-parse observation remains mandatory. The filter alone does
not infer that the bytes would parse under a particular operator table. -/
def checkArgSite (path : String) (raw : Bytes)
    (snap : OriginalWindowGuard.Observation) : Option ArgPacket := do
  let out ← argumentSite raw
  let t ← OriginalWindowGuard.inspectOriginal path raw snap
  if out.physical.proposal.spans = view t then some out else none

theorem checked_arg_site_exact (path : String) (raw : Bytes)
    (snap : OriginalWindowGuard.Observation) (out : ArgPacket) :
    checkArgSite path raw snap = some out ↔ SiteWritten raw out ∧
      ∃ t, OriginalWindowGuard.OriginalWritten path raw snap t ∧
        out.physical.proposal.spans = view t := by
  constructor
  · intro h
    unfold checkArgSite at h
    obtain ⟨p,src,remaining⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,obs,tail⟩ := Option.bind_eq_some_iff.mp remaining
    split at tail
    · rename_i same
      have eq := Option.some.inj tail
      subst p
      exact ⟨(site_exact _ _).mp src,t,(OriginalWindowGuard.inspect_original_exact _ _ _ _).mp obs,same⟩
    · contradiction
  · rintro ⟨src,t,obs,eq⟩
    have a := (site_exact _ _).mpr src
    have b := (OriginalWindowGuard.inspect_original_exact _ _ _ _).mpr obs
    simp [checkArgSite,a,b,eq]

theorem narrowed_agreement_preserves_old_guard (path : String) (raw : Bytes)
    (snap : OriginalWindowGuard.Observation) (out : ArgPacket)
    (h : checkArgSite path raw snap = some out) :
    alignFixedSource path raw snap = some out.physical := by
  obtain ⟨⟨src,_⟩,tree⟩ := (checked_arg_site_exact _ _ _ _).mp h
  exact (align_fixed_source_exact _ _ _ _).mpr ⟨src,tree⟩

theorem ambiguous_or_malformed_cannot_use_external_tree (path : String) (raw : Bytes)
    (snap : OriginalWindowGuard.Observation) (noLocal : argumentSite raw = none) :
    checkArgSite path raw snap = none := by
  simp [checkArgSite,noLocal]

#print axioms site_exact
#print axioms argument_is_inside_original
#print axioms checked_arg_site_exact
#print axioms narrowed_agreement_preserves_old_guard
#print axioms ambiguous_or_malformed_cannot_use_external_tree

end Dots.I137.C669
