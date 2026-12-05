import Yulang.GeneralDeclarativeI65I74SurfaceA2I133Goal650
import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Forward649

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open I125Upper643

/-- Every resolved packet is exactly a C649 packet, and a checked empty
static scan is necessary and sufficient to open that old dispatch route. -/
theorem check650_resolved_iff (files : List OriginalFile) (q : OriginalOccurrence) (out : Pilot648) :
    checkPilot650 files q (.resolved out) = true ↔
      readMethodFaults files q = some [] ∧ checkPilot648 files q out = true := by
  cases h : readMethodFaults files q with
  | none => simp [checkPilot650,runPilot650,h]
  | some ds =>
    cases ds with
    | nil => simp [checkPilot650,runPilot650,h,checkPilot648,Option.map_eq_some_iff]
    | cons d ds => simp [checkPilot650,runPilot650,h]

/-- A diagnostic packet is exact, nonempty and precedes dispatch. -/
theorem check650_diagnostic_iff (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List MethodFault) :
    checkPilot650 files q (.staticRejected ds) = true ↔
      ds ≠ [] ∧ readMethodFaults files q = some ds := by
  cases h : readMethodFaults files q with
  | none => simp [checkPilot650,runPilot650,h]
  | some found =>
    cases found with
    | nil =>
      simp [checkPilot650,runPilot650,h,Option.map_eq_some_iff]
    | cons d rest =>
      simp [checkPilot650,runPilot650,h]
      intro e
      exact e ▸ List.cons_ne_nil d rest

private theorem static_unique {files : List OriginalFile} {q : OriginalOccurrence}
    {p p' : PackedEntry} {s s' : LoadedMethods}
    (h : StaticWritten files q p s) (j : StaticWritten files q p' s') :
    p = p' ∧ s = s' := by
  have e := Option.some.inj (((lexical_pack_exact files q p).mpr h.1).symm.trans
    ((lexical_pack_exact files q p').mpr j.1))
  subst p'
  exact ⟨rfl,Option.some.inj (((read_loaded_methods_exact p s).mpr h.2.1).symm.trans
    ((read_loaded_methods_exact p s').mpr j.2.1))⟩

theorem result_implies_authored_domain {files : List OriginalFile} {q : OriginalOccurrence}
    {p : PackedEntry} {s : LoadedMethods} (h : StaticWritten files q p s)
    {o : Pilot650} (w : ResultWritten650 files q o) :
    CleanSourceWritten p ∨ ∃ d, MethodFaultWritten s d := by
  cases o with
  | staticRejected ds =>
    obtain ⟨p',s',j,ne,mem,_⟩ := w
    obtain ⟨rfl,rfl⟩ := static_unique h j
    cases ds with
    | nil => contradiction
    | cons d ds => exact Or.inr ⟨d,(mem d).mp (by simp)⟩
  | resolved old =>
    obtain ⟨p',s',src,_,_,j,_,hs,hsrc,_,_⟩ := w
    obtain ⟨rfl,_⟩ := static_unique h j
    exact Or.inl ⟨hs,src,hsrc⟩

private theorem oldProjection_same {files : List OriginalFile} {q : OriginalOccurrence}
    {p p' : PackedEntry} (h : LexicalPackWritten files q p)
    (h' : EntryProjectionWritten files q p') : p = p' := by
  obtain ⟨e,hr,pk,_⟩ := h'
  exact Option.some.inj (((lexical_pack_exact files q p).mpr h).symm.trans
    ((lexical_pack_exact files q p').mpr ⟨e,hr,pk⟩))

/-- Every checked result, including any proposed diagnostic packet, comes
from the same static original-file roster. -/
theorem check650_reverse (files : List OriginalFile) (q : OriginalOccurrence) (out : Pilot650)
    (checked : checkPilot650 files q out = true) : ResultWritten650 files q out := by
  cases out with
  | resolved out =>
    obtain ⟨empty, old⟩ := (check650_resolved_iff files q out).mp checked
    obtain ⟨p,s,hs,mem⟩ := static_read_reverse files q [] empty
    obtain ⟨p',src,r,w,hp,hsrc,hans,htrace⟩ :=
      (scoped_known_direct_visibility_holds649 files q).2 out old
    have same := oldProjection_same hs.1 hp
    subst p'
    exact ⟨p,s,src,r,w,hs,fun d hm => List.not_mem_nil ((mem d).mpr hm),
      hp.choose_spec.2.2,hsrc,hans,htrace⟩
  | staticRejected ds =>
    obtain ⟨ne,scan⟩ := (check650_diagnostic_iff files q ds).mp checked
    obtain ⟨p,s,hs,mem⟩ := static_read_reverse files q ds scan
    exact ⟨p,s,hs,ne,mem,fun d h =>
      fault_windows_from_roster files s d hs.2.2.1 ((mem d).mp h)⟩

/-- Full two-way extension of the C649 theorem for the bounded lexical
fragment, including exact static error packets before role selection. -/
theorem scoped_loaded_method_static_holds650 : ScopedLoadedMethodStaticI133650 := by
  intro files q
  refine ⟨?_,check650_reverse files q⟩
  intro p s hs
  constructor
  · intro domain
    obtain ⟨ds,hd,mem⟩ := static_read_forward files q p s hs
    cases ds with
    | nil =>
      have noFault (d : MethodFault) : ¬ MethodFaultWritten s d :=
        fun h => by simpa using (mem d).mpr h
      have clean : CleanSourceWritten p := by
        rcases domain with hc | ⟨d,hd⟩
        · exact hc
        · exact False.elim (noFault d hd)
      obtain ⟨oldStatic,src,srcWritten⟩ := clean
      obtain ⟨e,he,hpack⟩ := hs.1
      have ep : EntryProjectionWritten files q p := ⟨e,he,hpack,oldStatic⟩
      obtain ⟨r,w,out,aw,tr,ck⟩ :=
        (scoped_known_direct_visibility_holds649 files q).1 p src ep srcWritten
      exact ⟨.resolved out,⟨p,s,src,r,w,hs,noFault,oldStatic,srcWritten,aw,tr⟩,
        (check650_resolved_iff files q out).mpr ⟨hd,ck⟩⟩
    | cons d ds =>
      exact ⟨.staticRejected (d :: ds),⟨p,s,hs,by simp,mem,fun e he =>
        fault_windows_from_roster files s e hs.2.2.1 ((mem e).mp he)⟩,
        (check650_diagnostic_iff files q (d :: ds)).mpr ⟨List.cons_ne_nil _ _,hd⟩⟩
  · rintro ⟨o,h,_⟩
    exact result_implies_authored_domain hs h

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
