import Yulang.GeneralDeclarativeI65I74SurfaceEnumPositiveWire588
import Yulang.GeneralDeclarativeI65I74SurfaceRecursivePositiveWire586

/-! A common packet producer does not require a positive selection.
Both source report makers attach to its very same physical problem. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Runner588

open NominalWhere579.Snapshot581.EnumRoster586
open RecursivePrincipal582.RootRouting584
open RawHandoff578 (atWrittenRoot withWrittenRoot old_source_context_after_unique_written_root)

def lowerAuthoredFile588 (f : File) (q : Nat) : Option Packet := do
  if !decide (SyntaxScope f) then none else
  let t ← Emit574.emit f q
  let p ← Lower576.lower t
  let st ← Lower578.lower t
  let prob ← withWrittenRoot p st
  pure ⟨prob,f,q⟩

theorem independent_selection_has_one_written_method588
    {f : File} {c : Call} {sel : Election} (chosen : Selects f c sel) :
    ∃ root name, RootRole f c root name := by
  unfold Selects at chosen
  cases roles : methodRoles f c with
  | nil => simp [roles] at chosen
  | cons a as =>
    cases as with
    | nil => exact ⟨a.1,a.2,by simpa only [RootRole,Prod.eta] using roles⟩
    | cons b bs => simp [roles] at chosen

private theorem actual_prefix_of_emitted_tape
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix}
    (sc : SyntaxScope f) (ca : CallAt f q c) (em : Emit574.emit f q = some t)
    (lp : Lower576.lower t = some p) : ExactPrefix f q c t p := by
  have eq : t = Emit574.emittedTape f q := Option.some.inj em.symm
  have ht := eq.symm ▸ Emit574.executable_tape_has_every_original_field sc ca
  obtain ⟨p',_,lp',ep,_,_⟩ := Lower578.exact_lower_of_source sc ca ht
  have same := Option.some.inj (lp'.symm.trans lp)
  exact same ▸ ep

private theorem pack_from_same_stage
    {f : File} {q root : Nat} {c : Call} {t : Tape} {rn : String}
    {p : TypedPrefix} {st : Stage} {packet : Packet}
    (sc : SyntaxScope f) (ca : CallAt f q c) (rt : RootRole f c root rn)
    (em : Emit574.emit f q = some t) (lp : Lower576.lower t = some p)
    (ls : Lower578.lower t = some st) (es : ExactStage f q c p st)
    (prob : packet.problem = atWrittenRoot p st root) (orig : SamePacket f q c packet) :
    lowerAuthoredFile588 f q = some packet := by
  have ep := actual_prefix_of_emitted_tape sc ca em lp
  have old := (old_source_context_after_unique_written_root ep es rt).1
  have packetEq : packet = ⟨atWrittenRoot p st root,f,q⟩ := by
    obtain ⟨of,oq,_⟩ := orig
    cases packet with
    | mk p0 f0 q0 =>
      change p0 = atWrittenRoot p st root at prob
      change f0 = f at of
      change q0 = q at oq
      subst p0
      subst f0
      subst q0
      rfl
  simp [lowerAuthoredFile588,sc,em,lp,ls,old,packetEq]

theorem enum_packet_is_the_common_lowered_packet
    {f : File} {q root : Nat} {c : Call} {rn : String} {packet : Packet} {r : SelectedReport} {w : SurfaceWire}
    (sc : SyntaxScope f) (ca : CallAt f q c) (rt : RootRole f c root rn)
    (wire : ExactEnumPositiveWire587 f q c root packet r w) :
    lowerAuthoredFile588 f q = some packet := by
  obtain ⟨t,p,st,_,_,em,lp,ls,es,_,_,prob,same,_⟩ := wire
  exact pack_from_same_stage sc ca rt em lp ls es prob same

theorem recursive_packet_is_the_common_lowered_packet
    {f : File} {q root : Nat} {c : Call} {rn : String} {packet : Packet} {r : SelectedReport} {w : SurfaceWire}
    (sc : SyntaxScope f) (ca : CallAt f q c) (rt : RootRole f c root rn)
    (wire : ExactRecursivePositiveWire f q c root packet r w) :
    lowerAuthoredFile588 f q = some packet := by
  obtain ⟨t,p,st,_,_,em,lp,ls,es,_,_,prob,same,_⟩ := wire
  exact pack_from_same_stage sc ca rt em lp ls es prob same

theorem common_lowered_packet_has_original_root_and_context
    {f : File} {q : Nat} {c : Call} {out : Packet}
    (sc : SyntaxScope f) (ca : CallAt f q c)
    (got : lowerAuthoredFile588 f q = some out) :
    (∃ root rn, RootRole f c root rn) ∧ SamePacket f q c out := by
  let t := Emit574.emittedTape f q
  have em : Emit574.emit f q = some t := rfl
  have ht := Emit574.executable_tape_has_every_original_field sc ca
  obtain ⟨p,st,lp,ep,ls,es⟩ := Lower578.exact_lower_of_source sc ca ht
  change Lower576.lower t = some p at lp
  change Lower578.lower t = some st at ls
  cases r : p.call.rootRole with
  | none => simp [lowerAuthoredFile588,sc,em,lp,ls,withWrittenRoot,r] at got
  | some xy =>
    obtain ⟨root,rn⟩ := xy
    have rt := (ep.exactOccurrence.uniqueRootRole root rn).mp r
    have ⟨make,cx⟩ := old_source_context_after_unique_written_root ep es rt
    have got' : lowerAuthoredFile588 f q = some ⟨atWrittenRoot p st root,f,q⟩ := by
      simp [lowerAuthoredFile588,sc,em,lp,ls,make]
    have eq := Option.some.inj (got.symm.trans got')
    subst out
    exact ⟨⟨root,rn,rt⟩,rfl,rfl,cx⟩

end Runner588
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
