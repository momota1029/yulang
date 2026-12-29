import Yulang.ColumnApplications

/-!
§3c.1. A callback receives the captured value of a binding. Looking
through that binding can reach parameters which are absent from its
closure. Stop just the incoming paths at the supplied ports. Other
paths to the original providers, even in a cyclic graph, still count.
-/
namespace Yulang.ColumnCaptures

open SequenceSources ColumnOrigins ColumnApplications

variable {α : Type}

def before (edges : List Edge) (stops : List Nat) : List Edge :=
  edges.filter fun e => !stops.contains e.1

def cut (q : Query) (stops : List Nat) : Query :=
  { q with
    edges := before q.edges stops
    inputs := q.inputs ++ stops.map fun p => (p,p) }

variable {edges : List Edge} {stops : List Nat} {root p : Nat}

theorem edge_iff {x y : Nat} :
    (x,y) ∈ before edges stops ↔ (x,y) ∈ edges ∧ x ∉ stops := by
  simp [before]

theorem forget (h : Reached (before edges stops) [root] p) :
    Reached edges [root] p := by
  induction h with
  | start h => exact .start h
  | step _ e ih => exact .step ih (edge_iff.mp e).1

theorem extend {x : Nat} (firstPath : Reached edges [root] x)
    (lastPath : Reached edges [x] p) : Reached edges [root] p := by
  induction lastPath with
  | start h => simpa [List.mem_singleton.mp h] using firstPath
  | step _ e ih => exact .step ih e

/-- Each original path survives up to its first capture. No assumption
of acyclicity, unique predecessors or distinct capture sites. -/
theorem paths_iff :
    Reached edges [root] p ↔
      Reached (before edges stops) [root] p ∨
      ∃ x ∈ stops, Reached (before edges stops) [root] x ∧ Reached edges [x] p := by
  constructor
  · intro path
    induction path with
    | start h => exact .inl (.start h)
    | @step x y _ e ih =>
      rcases ih with seen | ⟨z,hz,first,rest⟩
      · by_cases h : x ∈ stops
        · exact .inr ⟨x,h,seen,.step (.start List.mem_cons_self) e⟩
        · exact .inl (.step seen (edge_iff.mpr ⟨e,h⟩))
      · exact .inr ⟨z,hz,first,.step rest e⟩
  · rintro (seen | ⟨_,_,first,rest⟩)
    · exact forget seen
    · exact extend (forget first) rest

def AtPort (q : Query) (fixed env : Nat → Option α) (p : Nat) (v : Option α) : Prop :=
  (p ∈ q.fixed ∧ fixed p = v) ∨ ∃ i, (p,i) ∈ q.inputs ∧ env i = v

/-- Include missing observations as values. Dropping them would
mistake a single known supplier for agreement by all suppliers. -/
def Offers (q : Query) (fixed env : Nat → Option α) (v : Option α) : Prop :=
  ∃ p, Reached q.edges [q.root] p ∧ AtPort q fixed env p v

variable {q : Query} {fixed env : Nat → Option α} {v : Option α}

theorem offers_iff :
    Offers (cut q stops) fixed env v ↔
      (∃ p, Reached (before q.edges stops) [q.root] p ∧ AtPort q fixed env p v) ∨
      ∃ p ∈ stops, Reached (before q.edges stops) [q.root] p ∧ env p = v := by
  constructor
  · rintro ⟨p,h,base | ⟨i,hi,hv⟩⟩
    · exact .inl ⟨p,h,.inl base⟩
    rcases List.mem_append.mp hi with orig | added
    · exact .inl ⟨p,h,.inr ⟨i,orig,hv⟩⟩
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp added
    cases eq
    exact .inr ⟨_,hx,h,hv⟩
  · rintro (⟨p,h,base | ⟨i,hi,hv⟩⟩ | ⟨p,hp,h,hv⟩)
    · exact ⟨p,h,.inl base⟩
    · exact ⟨p,h,.inr ⟨i,List.mem_append.mpr (.inl hi),hv⟩⟩
    · exact ⟨p,h,.inr ⟨p,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨p,hp,rfl⟩)),hv⟩⟩

/-- A sufficient condition for replacing upstream layout inference by
an observation of the capture. The captured layout must be supplied
and agree with all contributors to the binding, including unknowns. -/
def Represents (q : Query) (stops : List Nat) (fixed env : Nat → Option α) : Prop :=
  ∀ x ∈ stops, ∀ w, Offers {q with root := x} fixed env w ↔ env x = w

theorem preserves (h : Represents q stops fixed env) :
    Offers (cut q stops) fixed env v ↔ Offers q fixed env v := by
  rw [offers_iff]
  constructor
  · rintro (⟨p,seen,atP⟩ | ⟨x,hx,seen,eq⟩)
    · exact ⟨p,forget seen,atP⟩
    · obtain ⟨p,rest,atP⟩ := (h x hx v).mpr eq
      exact ⟨p,extend (forget seen) rest,atP⟩
  · rintro ⟨p,path,atP⟩
    rcases (paths_iff (stops := stops)).mp path with seen | ⟨x,hx,first,rest⟩
    · exact .inl ⟨p,seen,atP⟩
    · exact .inr ⟨x,hx,first,(h x hx v).mp ⟨p,rest,atP⟩⟩

theorem uniform_iff (a : α) :
    Uniform q fixed env a ↔ ∀ w, Offers q fixed env w ↔ w = some a := by
  constructor
  · rintro ⟨has,pins,vars⟩ w
    constructor
    · rintro ⟨p,h,⟨hp,rfl⟩ | ⟨i,hi,rfl⟩⟩
      · exact pins p ⟨hp,h⟩
      · exact vars i ⟨p,hi,h⟩
    · rintro rfl
      rcases has with ⟨p,hp⟩ | ⟨i,hi⟩
      · exact ⟨p,hp.2,.inl ⟨hp.1,pins p hp⟩⟩
      · obtain ⟨p,h,r⟩ := hi
        exact ⟨p,r,.inr ⟨i,h,vars i ⟨p,h,r⟩⟩⟩
  · intro all
    refine ⟨?_,fun p hp => (all _).mp ⟨p,hp.2,.inl ⟨hp.1,rfl⟩⟩,?_⟩
    · obtain ⟨p,r,⟨hp,_⟩ | ⟨i,hi,_⟩⟩ := (all _).mpr rfl
      · exact .inl ⟨p,hp,r⟩
      · exact .inr ⟨i,p,hi,r⟩
    · rintro i ⟨p,hi,r⟩
      exact (all _).mp ⟨p,r,.inr ⟨i,hi,rfl⟩⟩

theorem checked_iff [DecidableEq α] {ids : List Nat} {rigid : Bool}
    {base : Option α} {picked : Option Nat}
    (ok : check (cut q stops) ids rigid picked = true)
    (pin : Summary (cut q stops) fixed base)
    (same : Represents q stops fixed env) (a : α) :
    specialize ids rigid base env = some a ↔ Uniform q fixed env a := by
  rw [ColumnApplications.checked_iff ok pin, uniform_iff, uniform_iff]
  exact forall_congr' fun _ => iff_congr (preserves same) Iff.rfl

-- The direct path to input 2 survives. Input 3 is only reached via
-- the capture at 1, despite a cycle through that port.
example : check (cut ⟨[(0,1),(0,2),(1,3),(3,1)],0,[(2,2),(3,3)],[]⟩ [1])
    [1,2] false none = true := by decide +kernel

end Yulang.ColumnCaptures
