import StaticOrigin670

namespace Dots.I137.C670
open Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask Dots.I137.C669

def visiblePayload (names : List String) (f : OriginalPayload) : OriginalPayload :=
  if f.file ∈ names then f else ⟨f.file,[]⟩

/-- Do not remove names. Loader ambiguity and alternative-layout checks
can depend on the complete ordered path list, including duplicates. -/
def exposeBytes (names : List String) (files : List OriginalPayload) : List OriginalPayload :=
  files.map (visiblePayload names)

def patchBytes (file : String) (replacement : Bytes) (files : List OriginalPayload) :
    List OriginalPayload :=
  files.map (fun f => if f.file = file then {f with bytes := replacement} else f)

theorem expose_preserves_all_path_positions (names : List String) (files : List OriginalPayload) :
    (exposeBytes names files).map OriginalPayload.file = files.map OriginalPayload.file := by
  simp only [exposeBytes,List.map_map]
  apply List.map_congr_left
  intro f _
  by_cases h : f.file ∈ names <;> simp [visiblePayload,h]

theorem patch_unloaded_then_expose (names : List String) (files : List OriginalPayload)
    (file : String) (other : file ∉ names) (replacement : Bytes) :
    exposeBytes names (patchBytes file replacement files) = exposeBytes names files := by
  simp only [exposeBytes,patchBytes,List.map_map]
  apply List.map_congr_left
  intro f _
  by_cases h : f.file = file
  · simp [visiblePayload,h,other]
  · simp [h]

theorem exposed_original_exact (names : List String) (files : List OriginalPayload)
    (file : String) (present : file ∈ names) :
    uniqueOriginal (exposeBytes names files) file = uniqueOriginal files file := by
  have e : matching (exposeBytes names files) file = matching files file := by
    induction files with
    | nil => rfl
    | cons x xs ih =>
      simp only [matching,exposeBytes,List.map_cons,List.filter_cons] at ih ⊢
      by_cases hx : x.file = file
      · simp [visiblePayload,hx,present,ih]
      · by_cases hm : x.file ∈ names <;> simp [visiblePayload,hm,hx,ih]
  simp [uniqueOriginal,e]

theorem hidden_file_cannot_witness_a_nonempty_origin (names : List String) (files : List OriginalPayload)
    (t : TokenOrigin) (outside : t.file ∉ names) :
    ¬ TokenWritten (exposeBytes names files) t := by
  rintro ⟨raw,uniq,positive,bound,_⟩
  have m : (⟨t.file,raw⟩ : OriginalPayload) ∈ matching (exposeBytes names files) t.file := by
    rw [uniq]
    simp
  have visible := (List.mem_filter.mp m).1
  obtain ⟨origin,_,image⟩ := List.mem_map.mp visible
  have hfile : origin.file = t.file := by
    have en := congrArg OriginalPayload.file image
    by_cases h : origin.file ∈ names <;> simpa [visiblePayload,h] using en
  have bytes : raw = [] := by
    have en := congrArg OriginalPayload.bytes image
    simpa [visiblePayload,hfile,outside] using en.symm
  simp [bytes] at bound
  omega

def scopedRun (names : List String) (port : FrontEnd Product) (old : StaticEngine Success Fault)
    (files : List OriginalPayload) (q : OccurrenceQuery) : Option (Reply Success Fault) :=
  if q.file ∈ names then runOriginal port old (exposeBytes names files) q else none

def scopedCheck [DecidableEq Success] [DecidableEq Fault] (names : List String)
    (port : FrontEnd Product) (old : StaticEngine Success Fault) (files : List OriginalPayload)
    (q : OccurrenceQuery) (out : Reply Success Fault) : Bool :=
  decide (scopedRun names port old files q = some out)

theorem same_after_unread_replacement [DecidableEq Success] [DecidableEq Fault]
    (names : List String) (port : FrontEnd Product) (old : StaticEngine Success Fault)
    (files : List OriginalPayload) (q : OccurrenceQuery) (out : Reply Success Fault)
    (file : String) (notLoaded : file ∉ names) (newBytes : Bytes) :
    scopedRun names port old (patchBytes file newBytes files) q = scopedRun names port old files q ∧
    scopedCheck names port old (patchBytes file newBytes files) q out = scopedCheck names port old files q out := by
  simp [scopedCheck,scopedRun,patch_unloaded_then_expose _ _ _ notLoaded]

inductive AgreeVisible (names : List String) :
    List OriginalPayload → List OriginalPayload → Prop
  | nil : AgreeVisible names [] []
  | cons {a b xs ys} :
      a.file = b.file → (a.file ∈ names → a.bytes = b.bytes) →
      AgreeVisible names xs ys → AgreeVisible names (a::xs) (b::ys)

theorem exposed_inputs_equal_exactly_when_agree_visible (names : List String)
    (xs ys : List OriginalPayload) :
    exposeBytes names xs = exposeBytes names ys ↔ AgreeVisible names xs ys := by
  constructor
  · intro e
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => exact .nil
      | cons z zs => simp [exposeBytes] at e
    | cons x xs ih =>
      cases ys with
      | nil => simp [exposeBytes] at e
      | cons y ys =>
        have h : visiblePayload names x :: exposeBytes names xs =
            visiblePayload names y :: exposeBytes names ys := e
        have ⟨xy,tail⟩ := List.cons.inj h
        have files : x.file = y.file := by
          have p := congrArg OriginalPayload.file xy
          by_cases hx : x.file ∈ names <;> by_cases hy : y.file ∈ names <;>
            simpa [visiblePayload,hx,hy] using p
        refine .cons files (fun load => ?_) (ih _ tail)
        have hy := files ▸ load
        simpa [visiblePayload,load,hy] using congrArg OriginalPayload.bytes xy
  · intro e
    induction e with
    | nil => rfl
    | @cons x y xs ys path bytes more ih =>
      change visiblePayload names x :: exposeBytes names xs =
        visiblePayload names y :: exposeBytes names ys
      by_cases hx : x.file ∈ names
      · have hy := path ▸ hx
        have both : x = y := by
          cases x; cases y; simp_all
        simp [both,ih]
      · have hy : y.file ∉ names := fun e => hx (path.symm ▸ e)
        simp [visiblePayload,hy,path,ih]

theorem all_unread_bytes_can_change_at_once [DecidableEq Success] [DecidableEq Fault]
    (names : List String) (port : FrontEnd Product) (old : StaticEngine Success Fault)
    (files other : List OriginalPayload) (q : OccurrenceQuery) (out : Reply Success Fault)
    (same : AgreeVisible names files other) :
    scopedRun names port old files q = scopedRun names port old other q ∧
      scopedCheck names port old files q out = scopedCheck names port old other q out := by
  simp [scopedCheck,scopedRun,(exposed_inputs_equal_exactly_when_agree_visible _ _ _).mpr same]

theorem origins_of_any_scoped_diagnostic_are_loaded [DecidableEq Success]
    (names : List String) (port : FrontEnd Product) (old : StaticEngine Success UnexpectedName)
    (files : List OriginalPayload) (q : OccurrenceQuery) (fs : List UnexpectedName)
    (got : scopedCheck names port (verifyOldOrigins old) files q (.diagnostic fs) = true) :
    q.file ∈ names ∧ ∀ f ∈ fs, ∀ t ∈ references f, t.file ∈ names := by
  by_cases yes : q.file ∈ names
  · refine ⟨yes,?_⟩
    have a : checkOriginal port (verifyOldOrigins old) (exposeBytes names files) q (.diagnostic fs) = true := by
      simpa only [scopedCheck,scopedRun,ite_eq_left yes,checkOriginal] using got
    have origins := (checked_diagnostic_has_old_exact_origins_and_new_occurrence _ _ _ _ _).mp a
    intro f m t r
    exact Classical.byContradiction (fun h =>
      hidden_file_cannot_witness_a_nonempty_origin names files t h (origins.2.1 f m t r))
  · simp [scopedCheck,scopedRun,yes] at got

#print axioms expose_preserves_all_path_positions
#print axioms patch_unloaded_then_expose
#print axioms exposed_original_exact
#print axioms hidden_file_cannot_witness_a_nonempty_origin
#print axioms same_after_unread_replacement
#print axioms exposed_inputs_equal_exactly_when_agree_visible
#print axioms all_unread_bytes_can_change_at_once
#print axioms origins_of_any_scoped_diagnostic_are_loaded
end Dots.I137.C670
