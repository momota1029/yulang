import Fresh.ScriptSequence

/-! Minimality against all unit-returning actions, beyond minimality among
    graph models. An unused clause can have statically checked effects that
    no input can reach. We isolate this case in the availability premise. -/
namespace Fresh.Effect.ScriptRows.Sequence
open CollectorCheck StateRows

variable {n : Nat} {q : Row n}

private theorem split_bind (t u : Trace n Unit) (h : safe q (t.bind fun _ => u)) :
    safe q t ∧ safe q u := by
  induction t with
  | ret => exact ⟨True.intro,h⟩
  | ask o x k ih =>
    exact ⟨⟨h.1,fun i => (ih i (h.2 i)).1⟩,(ih 0 (h.2 0)).2⟩

private theorem inspect (k again : Nat → Trace n Unit) (body : List Instr)
    (h : safe q (eval k again body)) :
    (Instr.resume false ∈ body → safe q (k 0)) ∧
    (∀ p x, Instr.send p x ∈ body → q (raw (key p))) := by
  induction body with
  | nil => simp
  | cons i xs ih =>
    cases i with
    | send p x =>
      have tail := ih (h.2 0)
      refine ⟨fun m => tail.1 (List.mem_cons.mp m |>.resolve_left (by simp)),?_⟩
      intro op v m
      rcases List.mem_cons.mp m with eq | mem
      · cases eq; exact h.1
      · exact tail.2 _ _ mem
    | resume b =>
      rw [eval] at h
      obtain ⟨first,last⟩ := split_bind _ _ h
      have tail := ih last
      refine ⟨?_,fun p x m => tail.2 p x ((List.mem_cons.mp m).resolve_left (by simp))⟩
      intro m
      rcases List.mem_cons.mp m with eq | mem
      · cases eq; exact first
      · exact tail.1 mem

private theorem pull (t : Trace (n+1) Unit) (h : safe q (Collect.moveMarks release t)) :
    safe (fun o => q (release o)) t := by
  induction t with
  | ret => exact True.intro
  | ask o x k ih => exact ⟨h.1,fun a => ih a (h.2 a)⟩

variable (c : Clause) (r : StateRows.Report)

def tight :=
  (!r.mask.allows (key c.target) || decide (key c.target ∈ r.excluded.map key) ||
    decide (Instr.resume false ∈ c.body)) &&
  r.emitted.all fun p => c.body.any fun i =>
    match i with
    | .send op _ => decide (op = p)
    | _ => false

def Covers (input output : Row n) :=
  ∀ t, safe input t → safe output (interpret c r.mask t)

def Available (input : Row n) :=
  r.emitted ≠ [] → r.mask.allows (key c.target) = true ∧ input (raw (key c.target))

private theorem hit {input output : Row n} (all : Covers c r input output)
    (allowed : r.mask.allows (key c.target) = true) (trigger : input (raw (key c.target)))
    (suffix : Trace n Unit) (hs : safe input suffix) :
    let t := Collect.moveMarks (admit r.mask) suffix
    safe (fun o => output (release o))
      (eval (fun _ => t) (fun _ => handle c t) c.body) := by
  have h := all (.ask (raw (key c.target)) 0 fun _ => suffix) ⟨trigger,fun _ => hs⟩
  rw [interpret,Collect.moveMarks,handle,ite_eq_left ((admit_raw ..).mpr ⟨rfl,allowed⟩)] at h
  exact pull _ h

theorem least (graph : r.check = true) (sharp : tight c r = true)
    {input output : Row n} (reach : Available c r input)
    (all : Covers c r input output) (x : Mark n) (mem : r.forced r.result input x) :
    output x := by
  rw [r.exact graph] at mem
  simp only [tight,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at sharp
  rcases mem with ⟨inside,keep⟩ | ⟨op,emitted,rfl⟩
  · by_cases catches : admit r.mask x = raw (key c.target)
    · obtain ⟨eq,allowed⟩ := (admit_raw ..).mp catches
      have bare := sharp.1.resolve_left (by
        rintro (no|gone)
        · simp [allowed] at no
        · exact keep _ gone eq)
      have h := hit c r all allowed (eq ▸ inside) (.ask x 0 fun _ => .ret ())
        ⟨inside,fun _ => True.intro⟩
      have delivered : output (release (admit r.mask x)) := ((inspect _ _ _ h).1 bare).1
      rwa [release_admit] at delivered
    · have h := all (.ask x 0 fun _ => .ret ()) ⟨inside,fun _ => True.intro⟩
      rw [interpret,Collect.moveMarks,handle,ite_eq_right catches,Collect.moveMarks,Collect.moveMarks,release_admit] at h
      exact h.1
  · obtain ⟨p,mem,rfl⟩ := List.mem_map.mp emitted
    obtain ⟨allowed,trigger⟩ := reach (List.ne_nil_of_mem mem)
    obtain ⟨i,inside,h⟩ := sharp.2 p mem
    cases i with
    | resume => contradiction
    | send op x =>
      have eq : op = p := of_decide_eq_true h
      subst op
      exact (inspect _ _ _ (hit c r all allowed trigger (.ret ()) True.intro)).2 p x inside

theorem principal (graph : r.check = true) (ok : valid c r = true) (sharp : tight c r = true)
    (input : Row n) (reach : Available c r input) (output : Row n) :
    Covers c r input output ↔ ∀ x, r.forced r.result input x → output x := by
  refine ⟨least c r graph sharp reach,fun inc t ht => ?_⟩
  have h := (program c).execution r graph (checked c r ok) input 0 (fun _ => ()) t ht
  rw [(correspondence c r graph ok input t ht (key c.target) 0 (fun _ => ())).1] at h
  exact h.mono inc (fun _ => id)

end Fresh.Effect.ScriptRows.Sequence
