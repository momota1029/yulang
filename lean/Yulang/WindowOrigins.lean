import Yulang.WindowDispatch

/-!
# Deriving activation paths from VM operands before search

The send site supplies the full caller and handler lists, their offered
permissions, the lexical guards, and the candidate installation slots.
The crossing inputs include closure histories and shallow window records.
No measured hidden list, chosen clause, or list of visited windows is an
operand of `origin`, `move`, or `routes`.

An account holds a list of protection causes per owner, including
multiplicity. It also carries the lexical restrictions and a test for
release at a particular activation, independent of measured choices.
The construction starts at a VM send, after static visibility has been
compiled. It does not reconstruct source scopes from instruction offsets.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Windows.Origins

open CallbackDenial (Grant GrantSource allows grantSelection installed)
open RequestCrossing (Intervening)
open Bridge (Site)

abbrev Offer := Nat × Grant
abbrev Candidate := Nat × Nat × Grant
abbrev Slot := Nat × Nat × Nat

structure Source where
  parent : Nat
  active : List Nat
  callers : List Nat
  offers : List Offer
  guards : List Offer
  slots : List Candidate

def Source.accepts (s : Source) (i : Nat) : Bool :=
  s.offers.any (fun p => p.1 == i && allows s.parent p.2)

def Source.denied (s : Source) : List Nat :=
  (s.active ++ s.callers).filter (fun i => !s.accepts i)

def Source.scopes (s : Source) : List Nat :=
  s.guards.filterMap (fun p => if allows s.parent p.2 then none else some p.1)

def Source.selected (s : Source) : List Slot :=
  s.slots.filterMap (fun p =>
    if allows s.parent p.2.2 then some (p.1, p.2.1, s.parent) else none)

theorem accepts_iff (s : Source) (i : Nat) :
    s.accepts i = true ↔ ∃ g, (i,g) ∈ s.offers ∧ allows s.parent g = true := by
  simp [Source.accepts, List.any_eq_true]
  exact ⟨fun ⟨_,g,mem,rfl,ok⟩ => ⟨g,mem,ok⟩, fun ⟨g,mem,ok⟩ => ⟨i,g,mem,rfl,ok⟩⟩

theorem scopes_iff (s : Source) (i : Nat) :
    i ∈ s.scopes ↔ ∃ g, (i,g) ∈ s.guards ∧ allows s.parent g = false := by
  simp [Source.scopes, List.mem_filterMap]
  exact ⟨fun ⟨_,g,mem,ok,rfl⟩ => ⟨g,mem,ok⟩, fun ⟨g,mem,ok⟩ => ⟨i,g,mem,ok,rfl⟩⟩

theorem selected_iff (s : Source) (i slot p : Nat) :
    (i,slot,p) ∈ s.selected ↔
    p = s.parent ∧ ∃ g, (i,slot,g) ∈ s.slots ∧ allows s.parent g = true := by
  simp [Source.selected, List.mem_filterMap]
  constructor
  · rintro ⟨_,_,g,mem,ok,rfl,rfl,rfl⟩
    exact ⟨rfl,g,mem,ok⟩
  · rintro ⟨rfl,g,mem,ok⟩
    exact ⟨i,slot,g,mem,ok,rfl,rfl,rfl⟩

structure Account where
  causes : Nat → List Nat
  guards : List Nat
  eligible : Nat → CallbackDenial.Window → Bool

def origin (s : Source) (links : List GrantSource) : Account where
  causes i := if i ∈ s.active ++ s.callers ∧ s.accepts i = false then [i] else []
  guards := s.scopes
  eligible i w := links.any (fun p => p.1 == i &&
    installed (grantSelection s.parent p.2.1 p.2.2) w)

def Account.opens (s : Account) (i : Nat) (w : Option CallbackDenial.Window) :=
  w.any (s.eligible i)

def Account.covers (s : Account) (positions : List Nat) :=
  s.guards.isEmpty || positions.any (fun i => s.guards.contains i)

def inheritAt (s : Account) (owner : Nat) (i : Nat) : RequestCrossing.Boundary → List Nat
  | .plain => s.causes i
  | .resume sites =>
    if sites.any (fun p => p.1 == i && s.covers p.2) then s.causes owner
    else if i ∈ sites.map Prod.fst then [] else s.causes i
  | .invoke sites w _ =>
    if i ∈ sites then
      if s.opens owner w then [] else s.causes owner
    else s.causes i

def move (op : Nat) (s : Account) (f : RequestCrossing.Frame) : Account :=
  match f.mode with
  | .active _ | .idle => s
  | .shallow extra bd =>
    { causes := fun i =>
        let base := inheritAt s f.owner i bd
        if (op,i) ∈ extra then f.owner :: base else base
      guards := match bd with
        | .invoke _ _ scopes => s.guards ++ (scopes.lookup op).getD []
        | _ => s.guards
      eligible := fun i w => s.eligible i w || match bd with
        | .invoke _ current _ =>
            !(s.causes f.owner).isEmpty && i == f.owner && s.opens f.owner current
        | _ => false }

structure Agrees (s : Account) (v : MeasuredRequest.View) : Prop where
  causes : ∀ i, s.causes i ≠ [] ↔ v.hidden i
  guards : ∀ i, i ∈ s.guards ↔ v.guards i
  eligible : ∀ i w, s.eligible i w = true ↔ v.release i w

theorem initial (s : Source) (links : List GrantSource) :
    Agrees (origin s links) (MeasuredRequest.init s.denied s.scopes
      (MeasuredRequest.fromLinks s.parent links)) := by
  constructor
  · intro i
    simp [origin, MeasuredRequest.init, Source.denied]
    exact or_and_right
  · intro i
    rfl
  · intro i w
    simp [origin, List.any_eq_true, MeasuredRequest.init, MeasuredRequest.fromLinks,
      CallbackDenial.installed_iff]
    exact ⟨fun ⟨_,x,g,mem,rfl,ok⟩ => ⟨x,g,mem,ok⟩, fun ⟨x,g,mem,ok⟩ => ⟨i,x,g,mem,rfl,ok⟩⟩

variable {account : Account} {v : MeasuredRequest.View}

theorem Agrees.opens (h : Agrees account v) (owner : Nat) (w : Option CallbackDenial.Window) :
    account.opens owner w = true ↔ MeasuredRequest.Opens v owner w := by
  cases w <;> simp [Account.opens, MeasuredRequest.Opens, h.eligible]

theorem Agrees.covers (h : Agrees account v) (scopes : List Nat) :
    account.covers scopes = true ↔ MeasuredRequest.Blocks v scopes := by
  have empty : account.guards = [] ↔ ∀ i, ¬v.guards i := by
    simp only [← h.guards]
    cases account.guards with
    | nil => simp
    | cons i _ => exact iff_of_false (by simp) (fun bad => bad i (.head _))
  simp [Account.covers, MeasuredRequest.Blocks, List.any_eq_true, empty, h.guards]

theorem Agrees.targets (h : Agrees account v) (i : Nat) (sites : List Intervening) :
    sites.any (fun p => p.1 == i && account.covers p.2) = true ↔
      ∃ scopes, (i,scopes) ∈ sites ∧ MeasuredRequest.Blocks v scopes := by
  simp [List.any_eq_true, h.covers]
  exact ⟨fun ⟨_,g,mem,rfl,ok⟩ => ⟨g,mem,ok⟩, fun ⟨g,mem,ok⟩ => ⟨i,g,mem,rfl,ok⟩⟩

theorem Agrees.move (h : Agrees account v) (op : Nat) (f : RequestCrossing.Frame) :
    Agrees (Origins.move op account f) (MeasuredRequest.step op v f) := by
  obtain ⟨owner,mode⟩ := f
  cases mode with
  | idle | active => exact h
  | shallow extra bd =>
    cases bd with
    | plain =>
      refine ⟨fun i => ?_, h.guards, ?_⟩
      · by_cases hs : (op,i) ∈ extra <;>
          simp [Origins.move, inheritAt, MeasuredRequest.step, hs, h.causes]
      · simp [Origins.move, MeasuredRequest.step, h.eligible]
    | resume sites =>
      refine ⟨fun i => ?_, h.guards, ?_⟩
      · by_cases hs : (op,i) ∈ extra
        · simp [Origins.move, MeasuredRequest.step, hs]
        by_cases inside : i ∈ sites.map Prod.fst
        · simp [Origins.move, MeasuredRequest.step, hs, inheritAt, inside,
            h.targets, h.causes, -List.mem_map]
          exact ⟨fun ⟨x,h₁,h₂,h₃⟩ => ⟨h₃,x,h₁,h₂⟩, fun ⟨h₃,x,h₁,h₂⟩ => ⟨x,h₁,h₂,h₃⟩⟩
        · have never : ¬∃ g, (i,g) ∈ sites ∧ MeasuredRequest.Blocks v g :=
            fun ⟨g,mem,_⟩ => inside (List.mem_map.mpr ⟨(i,g),mem,rfl⟩)
          simp [Origins.move, MeasuredRequest.step, hs, inheritAt, inside,
            h.targets, never, h.causes, -List.mem_map]
      · simp [Origins.move, MeasuredRequest.step, h.eligible]
    | invoke sites w ps =>
      constructor
      · intro i
        by_cases hs : (op,i) ∈ extra
        · simp [Origins.move, MeasuredRequest.step, hs]
        by_cases inside : i ∈ sites
        · simp [Origins.move, MeasuredRequest.step, hs, inheritAt, inside,
            h.opens, h.causes, and_comm]
        · simp [Origins.move, MeasuredRequest.step, hs, inheritAt, inside, h.causes]
      · simp [Origins.move, MeasuredRequest.step, h.guards]
      · simp [Origins.move, MeasuredRequest.step, h.opens, h.eligible, h.causes, and_assoc]

theorem Agrees.after (h : Agrees account v) (op : Nat) (fs : List RequestCrossing.Frame) :
    Agrees (fs.foldl (Origins.move op) account) (MeasuredRequest.walk op v fs) := by
  induction fs generalizing v account with
  | nil => exact h
  | cons f _ ih => exact ih (h.move op f)

structure Route where
  owner : Nat
  handles : Bool
  causes : List Nat

def Route.project (r : Route) : Site :=
  if r.handles then .present r.causes.isEmpty else .absent

/-- Keep all candidates, including positions outside the visited prefix.
Only the head of a retry starts at a nonzero cursor. -/
def routes (op : Nat) : Nat → Account → List RequestCrossing.Frame → List Route
  | _, _, [] => []
  | cursor, s, f :: fs =>
    let rest := routes op 0 (move op s f) fs
    match f.mode with
    | .active cs =>
      ⟨f.owner, (cs.zipIdx.drop cursor).any (fun c => c.1.1 == op), s.causes f.owner⟩ :: rest
    | _ => rest

theorem project {state : RequestCrossing.State}
    (acc : Agrees account v) (machine : MeasuredRequest.Agrees state v)
    (op cursor : Nat) (fs : List RequestCrossing.Frame) :
    (routes op cursor account fs).map Route.project = Bridge.masked op cursor state fs := by
  induction fs generalizing cursor account v state with
  | nil => rfl
  | cons f fs ih =>
    specialize ih (acc.move op f) (machine.step op f) 0
    obtain ⟨owner, mode⟩ := f
    cases mode with
    | idle | shallow => exact ih
    | active cs =>
      simp only [routes, Bridge.masked, List.map_cons, ih]
      have eq : (account.causes owner).isEmpty = !state.hidden.contains owner := by
        apply Bool.eq_iff_iff.mpr
        simp [machine.hidden, ← acc.causes]
      simp only [Route.project, Bridge.actualSite, RequestCrossing.advance, eq]

def derive (s : Source) (links : List GrantSource) (prior : List RequestCrossing.Frame)
    (op cursor : Nat) (fs : List RequestCrossing.Frame) :=
  routes op cursor (prior.foldl (move op) (origin s links)) fs

def start (s : Source) (links : List GrantSource) : RequestCrossing.State :=
  ⟨s.denied, s.scopes,
    CallbackDenial.request s.parent (links.map (CallbackDenial.projectSource s.parent))⟩

theorem start_exact (s : Source) (links : List GrantSource) :
    MeasuredRequest.Agrees (start s links) (MeasuredRequest.init s.denied s.scopes
      (MeasuredRequest.fromLinks s.parent links)) := by
  refine ⟨fun _ => .rfl, fun _ => .rfl, fun i w => ?_⟩
  rw [start]
  dsimp only
  rw [CallbackDenial.eligible_iff]
  constructor
  · rintro ⟨x,ys,_,chosen,eq,yes⟩
    obtain ⟨⟨j,root,h⟩,mem,found⟩ := List.mem_map.mp chosen
    simp [CallbackDenial.projectSource] at found
    obtain ⟨rfl,rfl,rfl⟩ := found
    cases eq
    rw [CallbackDenial.project_exact] at yes
    exact ⟨_,_,mem,yes⟩
  · rintro ⟨root,h,mem,yes⟩
    rw [← CallbackDenial.project_exact] at yes
    exact ⟨_,_,w,List.mem_map.mpr ⟨(i,root,h),mem,rfl⟩,rfl,yes⟩

/-- Full equality of the operation and visibility tests for *all*
candidate positions. This holds before supplying any measured masks,
probe results, selected window or answer. -/
theorem projection (s : Source) (links : List GrantSource)
    (prior : List RequestCrossing.Frame) (op cursor : Nat) (fs : List RequestCrossing.Frame) :
    (derive s links prior op cursor fs).map Route.project =
      Bridge.masked op cursor (prior.foldl (RequestCrossing.advance op) (start s links)) fs :=
  project ((initial s links).after op prior) ((start_exact s links).walk op prior) _ _ _

end Yulang.UnifiedInference.SequentialExecution.Windows.Origins
