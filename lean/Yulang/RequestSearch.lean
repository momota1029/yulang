import Yulang.RequestCrossing

/-!
Replay a whole VM search, from the first delimiter to the chosen clause
or exhaustion. The input uses the original list of window heads in order,
including the unvisited suffix. A failed payload or guard starts a *new*
search at the next clause in the same active frame. Clause bodies, host
effects and construction of the windows are outside this check.
-/
namespace Yulang.RequestSearch

open RequestCrossing (Clause State Frame Mode advance)

abbrev Choice := Nat × Nat × Nat
abbrev Visit := Nat × State
abbrev Answer := List Visit × Option Choice

def hit (op start : Nat) (s : State) (f : Frame) : Option Choice :=
  match f.mode with
  | .active clauses =>
    if s.hidden.contains f.owner then none
    else
      let entries := clauses.zipIdx.drop start
      (entries.find? fun a => a.1.1 == op).map fun ((_, address), index) =>
        (f.owner, index, address)
  | _ => none

def First (op start : Nat) (s : State) (f : Frame) (choice : Choice) : Prop :=
  ∃ cs, f.mode = .active cs ∧ f.owner ∉ s.hidden ∧
    choice.1 = f.owner ∧ ∃ earlier later,
    cs.zipIdx.drop start = earlier ++ ((op,choice.2.2),choice.2.1) :: later ∧
    ∀ e ∈ earlier, e.1.1 ≠ op

def Accepts (op start : Nat) (s : State) (f : Frame) : Prop :=
  ∃ cs, f.mode = .active cs ∧ f.owner ∉ s.hidden ∧
    ∃ a ∈ cs.zipIdx.drop start, a.1.1 = op

variable {op start : Nat} {s : State} {f : Frame} {frames : List Frame} {answer : Answer}

theorem first_iff (choice : Choice) :
    hit op start s f = some choice ↔ First op start s f choice := by
  obtain ⟨id,mode⟩ := f
  cases mode with
  | idle | shallow => simp [hit,First]
  | active cs =>
    by_cases mask : id ∈ s.hidden
    · simp [hit, First, mask]
    obtain ⟨owner,index,pc⟩ := choice
    simp only [hit, First, Mode.active.injEq, exists_eq_left', List.contains_iff_mem, mask,
      not_false_eq_true, true_and, ite_false, Option.map_eq_some_iff,
      List.find?_eq_some_iff_append, beq_iff_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨a,p⟩,j⟩, ⟨eq,pre,post,split,none⟩, own, eq', eq''⟩
      change a = op at eq
      change j = index at eq'
      change p = pc at eq''
      subst a j p
      exact ⟨own.symm, pre,post,split, by simpa using none⟩
    · rintro ⟨own,pre,post,split,none⟩
      exact ⟨((op,pc),index), ⟨rfl,pre,post,split,by simpa using none⟩,own.symm,rfl,rfl⟩

theorem miss_iff : hit op start s f = none ↔ ¬Accepts op start s f := by
  obtain ⟨id,mode⟩ := f
  cases mode with
  | idle | shallow => simp [hit, Accepts]
  | active cs =>
    by_cases mask : id ∈ s.hidden <;> simp [hit, Accepts, mask, List.find?_eq_none]
    constructor
    · exact fun h x y mem => h op x y mem rfl
    · rintro h a x y mem rfl
      exact h x y mem

def search (op : Nat) : Nat → State → List Frame → Answer
  | _, _, [] => ([], none)
  | start, current, f :: fs =>
    let u := advance op current f
    let rest := match hit op start u f with
      | some choice => ([],some choice)
      | none => search op 0 u fs
    ((f.owner,u) :: rest.1, rest.2)

inductive Select (op : Nat) : Nat → State → List Frame → Answer → Prop
  | endOfStack (start : Nat) (s : State) : Select op start s [] ([],none)
  | found {start s f fs c} (ok : First op start (advance op s f) f c) :
      Select op start s (f :: fs) ([(f.owner,advance op s f)],some c)
  | skip {start s f fs path choice} (no : ¬Accepts op start (advance op s f) f)
      (rest : Select op 0 (advance op s f) fs (path,choice)) :
      Select op start s (f :: fs) ((f.owner,advance op s f) :: path,choice)

theorem search_iff : search op start s frames = answer ↔ Select op start s frames answer := by
  constructor
  · rintro rfl
    induction frames generalizing start s with
    | nil => exact .endOfStack _ _
    | cons f fs ih =>
      rw [search]
      cases found : hit op start (advance op s f) f with
      | some c => exact .found ((first_iff c).mp found)
      | none => exact .skip (miss_iff.mp found) ih
  · intro ok
    induction ok with
    | endOfStack => rfl
    | found good => simp [search, (first_iff _).mpr good]
    | skip no _ ih => simp [search, miss_iff.mpr no, ih]

/-- Initial protection is checked once. A forwarded search must begin at
the active frame whose preceding clause handled this operation. -/
def ready (op : Nat) (initial guards : List Nat) (s : State) : Nat → List Frame → Bool
  | 0, _ => s.hidden == initial && s.guards == guards
  | k+1, ⟨id,.active cs⟩ :: _ =>
    !s.hidden.contains id && cs[k]?.any (fun c => c.1 == op)
  | _, _ => false

def check (op : Nat) (initial guards : List Nat) (s : State) (start : Nat)
    (frames : List Frame) (actual : Answer) : Bool :=
  ready op initial guards s start frames && decide (search op start s frames = actual)

variable {initial guards : List Nat}

theorem check_iff :
    check op initial guards s start frames answer = true ↔
      ready op initial guards s start frames = true ∧ Select op start s frames answer := by
  simp [check, search_iff]

theorem initial_mask (h : check op initial guards s 0 frames answer = true) :
    s.hidden = initial ∧ s.guards = guards ∧ Select op 0 s frames answer := by
  simpa [check_iff, ready, and_assoc] using h

theorem retry {k : Nat} (h : check op initial guards s (k+1) frames answer = true) :
    (∃ id cs rest pc, frames = ⟨id,.active cs⟩ :: rest ∧ id ∉ s.hidden ∧ cs[k]? = some (op,pc)) ∧
      Select op (k+1) s frames answer := by
  obtain ⟨ok, select⟩ := check_iff.mp h
  refine ⟨?_, select⟩
  cases frames with
  | nil => contradiction
  | cons f rest =>
    obtain ⟨id,mode⟩ := f
    cases mode with
    | idle | shallow => contradiction
    | active cs =>
      simp only [ready, Bool.and_eq_true_iff, Option.any_eq_true, beq_iff_eq] at ok
      obtain ⟨clear, ⟨⟨o,pc⟩, e, eq⟩⟩ := ok
      change o = op at eq
      exact ⟨id, cs, rest, pc, rfl, by simpa using clear, by simpa [← eq] using e⟩

end Yulang.RequestSearch
