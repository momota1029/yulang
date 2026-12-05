import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Shadow652

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652

def certifySlice (fs : List OriginalFile) (site : FileSite) (text : String) : Option FileSite := do
  let f ← unique (fs.filter (·.path == site.path))
  if checkToken f site text then some site else none

theorem certified_slice_in_original (fs : List OriginalFile) (trial site : FileSite)
    (text : String) (checked : certifySlice fs trial text = some site) :
    site = trial ∧ WindowInOriginal fs text.toUTF8 site := by
  cases selected : unique (fs.filter (·.path == trial.path)) with
  | none => simp [certifySlice,selected] at checked
  | some f =>
    simp only [certifySlice,selected,bind,Option.bind] at checked
    split at checked
    · rename_i tested
      cases Option.some.inj checked
      obtain ⟨_,nonempty,bounded,bytes⟩ := (check_token_exact _ _ _).mp tested
      exact ⟨rfl,f,(unique_exact _ _).mp selected,nonempty,bounded,bytes⟩
    · contradiction

private def blocksAt (p : SameShapeProbe) (s : FileSite) : Option (Block × ShadowBlock) := do
  let (_,bs) ← unique (p.blockMap.filter (fun (path,_) => path == s.path))
  let f ← unique (p.files.filter (·.path == s.path))
  let rs ← readOriginalBlocks f
  let generated ← rs[s.row]?
  let b ← bs[s.row]?
  if generated.text = b.text then some (generated,b) else none

private def mapRow (fs : List OriginalFile) (p : SameShapeProbe) (s : FileSite) : Option FileSite := do
  let (generated,b) ← blocksAt p s
  if s == generated.origin then certifySlice fs b.actual.origin b.actual.text else none

private def mapInner (fs : List OriginalFile) (p : SameShapeProbe) (s : FileSite) :
    Option FileSite := do
  let (generated,b) ← blocksAt p s
  if s.lo < generated.origin.lo || s.hi > generated.origin.hi || s.lo ≥ s.hi then none else
    let lo := s.lo - generated.origin.lo
    let hi := s.hi - generated.origin.lo
    let offsets ←
      if b.copied then some (lo,hi)
      else do
        let (first,tail) ← splitFirst b.text "\n"
        let (orig,origTail) ← splitFirst b.actual.text "\n"
        let next := first.utf8ByteSize + 1
        if tail == origTail && decide (next ≤ lo) then
          let shift := orig.utf8ByteSize + 1
          some (shift+(lo-next),shift+(hi-next))
        else do
          let h ← readRowHead orig
          let stable := h.visibility.text ++ "impl " ++ h.role ++ " " ++ h.first.emit ++ " "
          if first.startsWith stable && orig.startsWith stable && decide (hi ≤ stable.utf8ByteSize) then
            some (lo,hi)
          else none
    let i := b.actual.origin.lo + offsets.1
    let j := b.actual.origin.lo + offsets.2
    if j > b.actual.origin.hi then none else
      let bytes := generated.text.toUTF8.extract lo hi
      let t ← String.fromUTF8? bytes
      if t.toUTF8 == bytes then
        certifySlice fs {b.actual.origin with lo := i, hi := j} t
      else none

private def mapCallPart (fs : List OriginalFile) (p : SameShapeProbe) (t : ScopedRoleTrace)
    (s : FileSite) : Option FileSite := do
  let a := p.input.argument
  let oldPrefix := a.call.prefix
  let lo := s.lo - t.call.lo
  let hi := s.hi - t.call.lo
  if s.path = t.call.path ∧ s.row = t.call.row ∧ t.call.lo ≤ s.lo ∧ s.lo < s.hi ∧
      hi ≤ oldPrefix.utf8ByteSize then
    let text ← String.fromUTF8? (oldPrefix.toUTF8.extract lo hi)
    certifySlice fs {a.callSite with lo := a.callSite.lo + lo, hi := a.callSite.lo + hi} text
  else none

private def mapSeat (fs : List OriginalFile) (p : SameShapeProbe) (s : SeatOrigin) :
    Option SeatOrigin := do
  pure ⟨← mapRow fs p s.implementation, ← mapRow fs p s.declaration,
    ← mapInner fs p s.body, ← s.whereUses.mapM (mapInner fs p)⟩

private def mapLeaf (fs : List OriginalFile) (p : SameShapeProbe) (l : LeafOrigin) :
    Option LeafOrigin := do
  pure ⟨← mapRow fs p l.implementation, ← mapRow fs p l.holder,
    ← mapInner fs p l.ty, ← mapInner fs p l.body⟩

/-- Prototype remapping of every C648 role trace site to real source text.
It is a byte reattachment, not a claim that the old synthetic wire is an
original row wire. A remap with a failed original slice check returns none. -/
def reattachRoleTrace (fs : List OriginalFile) (p : SameShapeProbe) (t : ScopedRoleTrace) :
    Option ScopedRoleTrace := do
  let a := p.input.argument
  let [first,_] := t.arguments | none
  let call ← certifySlice fs a.callSite a.call.text
  let argument ← certifySlice fs a.argumentSite a.call.argument
  let visible ← t.visibleImpls.mapM (mapRow fs p)
  let bindings ← t.bindings.mapM fun (name,site) => do pure (name,← mapRow fs p site)
  let seats ← t.seats.mapM (mapSeat fs p)
  let selected ← t.selected.mapM (mapRow fs p)
  let producer ← mapRow fs p t.producer
  pure ⟨call,visible,bindings,seats,selected,producer,← mapLeaf fs p t.left,
    ← mapLeaf fs p t.right,← mapCallPart fs p t t.argumentRead,
    [← mapCallPart fs p t first,argument]⟩

open I133

private def reattachName (fs : List OriginalFile) (p : SameShapeProbe) (n : NameWindow) :
    Option NameWindow := do
  let s ← mapInner fs p n.site
  let site ← certifySlice fs s n.name
  return ⟨n.name,site⟩

/-- Remap recorded role/impl/signature/method tokens, independently
attesting each token in its original file. Projected diagnosis is still
only a scoped prototype, not a complete source checker. -/
def reattachStaticFault (fs : List OriginalFile) (p : SameShapeProbe) (d : MethodFault) :
    Option MethodFault := do
  let a := p.input.argument
  let _ ← certifySlice fs a.callSite a.call.text
  return ⟨d.kind,← reattachName fs p d.role,← reattachName fs p d.implementation,
    ← reattachName fs p d.signature,← reattachName fs p d.method⟩


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
