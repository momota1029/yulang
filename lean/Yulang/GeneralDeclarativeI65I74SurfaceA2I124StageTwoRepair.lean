import Yulang.GeneralDeclarativeI65I74SurfaceA2I124TrialFileIngress632
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124ProjectedHolder632

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

/-- Approved local correction: the named where equality must denote one
written associated declaration. Other metadata and source sites remain
those of the original frozen checker. -/
def meta2WithUniqueMembersI124 (f : Source2) (s : Seat2) : Option I122.BodyEvidence := do
  let .impl d ← f.rows[s.owner]? | none
  let r ← roleAt2 f s.roleRow
  let o ← getBody f.shadow s.owner s.roleRow r.declaration
    ⟨d.role,.listVar "shadow",d.wheres.map aWhereShadow,d.outputs,d.body⟩
  if !(d.wheres.all (validateWhereUnique632 f d)) || !(decide (d.heads.flatMap Pat.vars).Nodup) ||
      !validConsumerOutputs f d r then none else
    return {o with origin := {o.origin with site := asOldBodySite f s.owner r d o.text o.origin.isDefault s.roleRow}}

/-- Approved local correction at a reached projection: existence of the
associated label is insufficient. The old owner, ordinal and cyclic
return conditions are retained unchanged. -/
def reserveReachedWithUniqueMemberI124 (f : Source2) (p : ProjectionAt) (seats : List Seat2) :
    Option Reserved2 := do
  let s ← seats.find? (fun s => s.owner == p.owner && eligible s.visits)
  let .impl d ← f.rows[s.owner]? | none
  let (w,k,ri) ← unique (d.wheres.zipIdx.filterMap fun (w,k) => do
    let (_,ri) ← readUniqueProjectedHolder632 f p d k
    some (w,k,ri))
  if !s.whereReturns.any (fun ret => ret.ordinal == k) then none else
    some ⟨p.owner,k,p.outputOrdinal,p.output,ri,p.member,w.args,8*f.size+p.owner,
      rhsSite2 f p.owner d p.outputOrdinal p.output (.project p.binder p.member),
      whereSite2 f p.owner d k w⟩

/-- The separately fixed semantic replay. The ordinary scanner and early
K2 result are computed before checking the repaired declaration metadata. -/
def runMultiStageTwoRepairI124 (f : Source2) (q : Nat) : Option (NewReport × MultiWire) := do
  if q != f.consumerRow || !validGroundSeparation f then none else
    let use ← unique ([0,1].filterMap (writtenUse f))
    if !I121.checkRecUse (recView f.shadow) then none else
      let p ← projectionAt f.shadow
      let b ← produce f.shadow p
      let a ← read f.shadow b
      let oldG ← fresh f.shadow a
      let a := {a with grant := {a.grant with useSite := use}}
      let g := {oldG with fieldSite := f.fieldSite,recCallSite := f.recCallSite}
      let xs ← inputsOf f g
      let ts := (List.range f.rows.length).filterMap (matchingSeat f xs)
      let o ← inspectResult xs ts
      -- Declaration arity checks are kept separate from the early position test.
      if !validMultiArities f then none else
        let md ← ts.mapM (meta2WithUniqueMembersI124 f)
        let reserve ← if p.owner == b.base.root then
            if b.projection.isSome && ts.all (fun s =>
              match f.rows[s.owner]? with
              | some (.impl d) => !eligible s.visits || d.wheres.isEmpty
              | _ => false) then some none else none
          else if o == .rejectedK2 then (reserveReachedWithUniqueMemberI124 f p ts).map some else none
        return (⟨f.producerRow,q,b.base.root,o⟩,
          ⟨b,a,g,xs,ts,md,reserve,inequalities (positionEqualities f)⟩)

def checkMultiStageTwoRepairI124 (bytes : ByteArray) (q : Nat)
    (c : NewReport) (w : MultiWire) : Bool :=
  decide ((decodeTrial bytes >>= fun f => runMultiStageTwoRepairI124 f q) = some (c,w))

/-- Separately fixed I-124 stage-2 proposition after the two approved
repairs. Neither direction adds a parser, holder, cycle, or success
receipt as source evidence. This definition is not a proof. -/
def ScopedTwoOrdinaryStructuralInputsRepairedI124 : Prop :=
  ∀ bytes q,
    (∀ f, CanonicalMulti bytes q f →
      ∀ p x left right, RawMulti f p x left right →
        ∃ c w, MultiReportWritten f x left right c ∧ MultiPositionsWritten f left right w ∧
          checkMultiStageTwoRepairI124 bytes q c w = true) ∧
    (∀ c w, checkMultiStageTwoRepairI124 bytes q c w = true →
      ∃ f p x left right, CanonicalMulti bytes q f ∧ RawMulti f p x left right ∧
        MultiReportWritten f x left right c ∧ MultiPositionsWritten f left right w)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
