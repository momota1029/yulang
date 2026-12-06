import OpaqueTape668

namespace Dots.I137.C668
open Dots.I137.C666 Dots.I137.C667.Mask

def assemble (raw : List UInt8) (win : Range) (zones : List Range) :
    Option PhysicalPlan := do
  let op ← onlyNat (openers raw win zones)
  let m ← onlyNat (scopedCandidates raw [41,46] win zones)
  let spans ← guardedAt raw win op m zones
  return ⟨win,zones,op,m,spans⟩

def Assembly (raw : List UInt8) (win : Range) (zs : List Range) (p : PhysicalPlan) : Prop :=
  p.window = win ∧ p.zones = zs ∧
  openers raw win zs = [p.opener] ∧ scopedCandidates raw [41,46] win zs = [p.mark] ∧
  guardedAt raw win p.opener p.mark zs = some p.spans

theorem assemble_exact (raw : List UInt8) (win : Range) (zs : List Range) (p : PhysicalPlan) :
    assemble raw win zs = some p ↔ Assembly raw win zs p := by
  constructor
  · intro h
    unfold assemble at h
    cases eo : onlyNat (openers raw win zs) with
    | none => simp [eo] at h
    | some op =>
      cases em : onlyNat (scopedCandidates raw [41,46] win zs) with
      | none => simp [eo,em] at h
      | some m =>
        cases sh : guardedAt raw win op m zs with
        | none => simp [eo,em,sh] at h
        | some s =>
          have same : PhysicalPlan.mk win zs op m s = p := by simpa [eo,em,sh] using h
          subst p
          exact ⟨rfl,rfl,(only_nat_iff _ _).mp eo,(only_nat_iff _ _).mp em,sh⟩
  · rintro ⟨hw,hz,o,m,s⟩
    cases p with
    | mk w z op mark spans =>
      simp only at hw hz
      subst w
      subst z
      have o' := (only_nat_iff _ _).mpr o
      have m' := (only_nat_iff _ _).mpr m
      simp [assemble,o',m',s]

def tapePlan (raw : List UInt8) : Option PhysicalPlan := do
  if !terminalMy raw then none else
  let (lo,hi) ← TerminalWindow.window raw
  let zs ← maskTape raw
  assemble raw ⟨lo,hi⟩ (zs.map Zone.range)

def TapePlanWritten (raw : List UInt8) (p : PhysicalPlan) : Prop :=
  terminalMy raw = true ∧ TerminalWindow.window raw = some (p.window.lo,p.window.hi) ∧
  ∃ zones, TapeWritten raw zones ∧ Assembly raw p.window (zones.map Zone.range) p

theorem tape_plan_exact (raw : List UInt8) (p : PhysicalPlan) :
    tapePlan raw = some p ↔ TapePlanWritten raw p := by
  constructor
  · intro h
    unfold tapePlan at h
    by_cases root : terminalMy raw = true
    · cases e : TerminalWindow.window raw with
      | none => simp [root,e] at h
      | some pair =>
        obtain ⟨lo,hi⟩ := pair
        cases z : maskTape raw with
        | none => simp [root,e,z] at h
        | some zs =>
          have a : assemble raw ⟨lo,hi⟩ (zs.map Zone.range) = some p := by simpa [root,e,z] using h
          have w := (assemble_exact _ _ _ _).mp a
          have win := w.1
          unfold TapePlanWritten
          rw [win]
          exact ⟨root,e,zs,(mask_tape_exact _ _).mp z,w⟩
    · have no : terminalMy raw = false := Bool.eq_false_iff.mpr root
      simp [no] at h
  · rintro ⟨root,win,zs,trace,eq⟩
    have z := (mask_tape_exact _ _).mpr trace
    have a := (assemble_exact _ _ _ _).mpr eq
    cases w : p.window with
    | mk lo hi =>
      have ww : TerminalWindow.window raw = some (lo,hi) := by simpa [w] using win
      rw [w] at a
      simp [tapePlan,root,ww,z,a]

theorem tape_plan_avoids_every_opaque_zone (raw : List UInt8) (p : PhysicalPlan)
    (h : tapePlan raw = some p) :
    ∃ zs, maskTape raw = some zs ∧
      IntendedWindow p.window p.spans ∧
      ∀ z ∈ zs, disjoint z.range ⟨p.mark,p.mark+2⟩ := by
  obtain ⟨_,_,zs,z,_,_,_,_,plan⟩ := (tape_plan_exact _ _).mp h
  have sorted := guarded_preserves_physical_order _ _ _ _ _ _ plan
  have clear := (clear_candidates_exact _ _ _ _).mp
      (guarded_reports_only_clear_delimiter _ _ _ _ _ _ plan)
  refine ⟨zs,(mask_tape_exact _ _).mpr z,sorted,?_⟩
  intro b mem
  have a : b.range ∈ zs.map Zone.range := List.mem_map.mpr ⟨b,mem,rfl⟩
  exact clear.2 _ a

def alignTape (path : String) (raw : List UInt8) (snapshot : OriginalWindowGuard.Observation) :
    Option PhysicalPlan := do
  let p ← tapePlan raw
  let t ← OriginalWindowGuard.inspectOriginal path raw snapshot
  if p.spans = view t then some p else none

theorem align_tape_exact (path : String) (raw : List UInt8) (s : OriginalWindowGuard.Observation)
    (p : PhysicalPlan) :
    alignTape path raw s = some p ↔ TapePlanWritten raw p ∧
      ∃ t, OriginalWindowGuard.OriginalWritten path raw s t ∧ p.spans = view t := by
  constructor
  · intro h
    unfold alignTape at h
    cases a : tapePlan raw with
    | none => simp [a] at h
    | some x =>
      cases b : OriginalWindowGuard.inspectOriginal path raw s with
      | none => simp [a,b] at h
      | some t =>
        by_cases e : x.spans = view t
        · have same : x = p := by simpa [a,b,e] using h
          subst x
          exact ⟨(tape_plan_exact _ _).mp a,t,(OriginalWindowGuard.inspect_original_exact _ _ _ _).mp b,e⟩
        · simp [a,b,e] at h
  · rintro ⟨a,t,b,e⟩
    have ap := (tape_plan_exact _ _).mpr a
    have bp := (OriginalWindowGuard.inspect_original_exact _ _ _ _).mpr b
    simp [alignTape,ap,bp,e]

theorem tape_alignment_has_scoped_agreement (path : String) (raw : List UInt8)
    (snap : OriginalWindowGuard.Observation) (p : PhysicalPlan)
    (h : alignTape path raw snap = some p) :
    scopedAgreement path raw p.window p.opener p.mark p.zones snap = some p.spans := by
  obtain ⟨⟨_,wi,z,src,_,zr,_,_,sh⟩,t,cst,eq⟩ := (align_tape_exact _ _ _ _).mp h
  exact (scoped_agreement_exact _ _ _ _ _ _ _ _).mpr
    ⟨src.1,wi,by rw [zr]; exact sh,t,cst,eq⟩

theorem tape_alignment_no_unknown_as_empty (path : String) (raw : List UInt8)
    (snap : OriginalWindowGuard.Observation) (unknown : snap.recovery = none) :
    alignTape path raw snap = none := by
  cases e : alignTape path raw snap with
  | none => rfl
  | some p =>
    have a := tape_alignment_has_scoped_agreement _ _ _ _ e
    have c := (scoped_agreement_exact _ _ _ _ _ _ _ _).mp a
    have known := agreement_needs_known_recovery _ _ _ _ _ _ _ _
      ((check_agreement_exact _ _ _ _ _ _ _ _).mpr c.2)
    simp [unknown] at known

#print axioms assemble_exact
#print axioms tape_plan_exact
#print axioms tape_plan_avoids_every_opaque_zone
#print axioms align_tape_exact
#print axioms tape_alignment_has_scoped_agreement
#print axioms tape_alignment_no_unknown_as_empty

end Dots.I137.C668
