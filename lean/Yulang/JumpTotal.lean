import Yulang.JumpExecution

/-!
# Totality and actual dispatch counts

A bounded-depth computation on forward bodies always ends, possibly
with an abort, timeout, or invalid-operand fault. No uniform body-size
bound or acyclicity of the call graph is required. The comparison below
is between the *first* terminal states. It charges neither the initial
construction of the tape, nor individual probe accesses, arithmetic
costs or memory allocation.
-/
namespace Yulang.Jump.VM
open Fresh.Interval.UnionFlow (Outcome Value)
open Fresh.WordMachine (pack)

private theorem advances {a : Body} (ok : a.Good) {p : Nat} (hp : p < a.size) :
    (a.raw p).Ready (fun d => p < d ∧ d < a.size) (p+1) := by
  have e := Array.getElem?_eq_getElem hp
  have seq (ne : a.code[p]? ≠ some .ret) : p < p+1 ∧ p+1 < a.size :=
    ⟨Nat.lt_succ_self _,ok.last p hp ne⟩
  have branch {d} (h : Edge a.code p d) : p < d ∧ d < a.size :=
    ⟨(ok.ok p d h).1,by simpa [Body.code] using (ok.ok p d h).2⟩
  rw [Body.raw,e,Option.getD_some]
  cases he : a[p] with
  | ret => trivial
  | jump d => exact branch (d := d) (.inl (by simp [Body.code,e,he,Instr.control]))
  | test d => exact ⟨seq (by simp [Body.code,e,he,Instr.control]),
      branch (d := d) (.inr (by simp [Body.code,e,he,Instr.control]))⟩
  | _ => exact seq (by simp [Body.code,e,he,Instr.control])

variable {g : Image}

def Ends (g : Image) (x : Status Value) : Prop :=
  ∃ n out, steps (original g) n x = .done out

private theorem done (g : Image) (out : Outcome) : Ends g (.done out) := ⟨0,_,rfl⟩

/-- A return into any saved caller may supply any stack. This is
an induction motive, discharged below for every in-range stack of
return addresses. -/
private def Rest (g : Image) : List Frame → Prop
  | [] => True
  | f :: fs => ∀ vs, Ends g (.live ⟨f,vs,fs⟩)

private theorem advance {x : Status Value} (h : Ends g (original g x)) : Ends g x := by
  obtain ⟨n,out,e⟩ := h
  exact ⟨n+1,out,e⟩

private theorem terminates (ok : g.good) (f : Frame) (vs : Array Value) (fs : List Frame)
    (pc : f.pc < (g.body f.body).size) (rest : Rest g fs) :
    Ends g (.live ⟨f,vs,fs⟩) := by
  apply advance
  have hm := execute_ready g.cells vs f.base (f.pc+1) _
    (advances (ok f.body) pc)
  rw [original]
  change Ends g (finish plain g.resolve ⟨f,vs,fs⟩
    (execute plain g.cells vs f.base (f.pc+1) ((g.body f.body).raw f.pc)))
  generalize execute plain g.cells vs f.base (f.pc+1) ((g.body f.body).raw f.pc) = m at hm ⊢
  cases m with
  | fail => exact done ..
  | leave v =>
    cases fs with
    | nil => exact done ..
    | cons => exact rest _
  | go p xs =>
    obtain ⟨lt,bound⟩ := hm
    exact terminates ok {f with pc := p} xs fs bound rest
  | enter p slot omitCaller =>
    obtain ⟨lt,bound⟩ := hm
    have saved : Rest g ({f with pc := p} :: fs) :=
      fun xs => terminates ok {f with pc := p} xs fs bound rest
    rw [finish]
    simp only
    split; · exact done ..
    split; · exact done ..
    split; · exact done ..
    cases omitCaller
    · exact terminates ok _ _ _ (ok _).first saved
    · exact terminates ok _ _ _ (ok _).first rest
termination_by (f.budget,(g.body f.body).size - f.pc)
decreasing_by all_goals simp_wf; all_goals first | omega | left; omega

theorem original_total (ok : g.good) (f : Frame) (vs : Array Value) (fs : List Frame)
    (pc : f.pc < (g.body f.body).size)
    (saved : ∀ b ∈ fs, b.pc < (g.body b.body).size) : Ends g (.live ⟨f,vs,fs⟩) := by
  refine terminates ok f vs fs pc ?_
  clear pc
  induction fs with
  | nil => trivial
  | cons x xs ih =>
    exact fun s => terminates ok _ s _ (saved _ (by simp)) (ih fun b h => saved b (by simp [h]))

variable {α : Type}

def Dispatches (f : Status α → Status α) (x : Status α) (n : Nat) (out : Outcome) : Prop :=
  steps f n x = .done out ∧ ∀ m result, steps f m x = .done result → n ≤ m

private theorem first_dispatches {f : Status α → Status α} (fixed : ∀ o, f (.done o) = .done o)
    {x : Status α} {n : Nat} {out : Outcome} (h : steps f n x = .done out) :
    ∃ k, Dispatches f x k out := by
  induction n with
  | zero => exact ⟨0,h,by intros; omega⟩
  | succ n ih =>
    by_cases prev : steps f n x = .done out
    · exact ih prev
    refine ⟨n+1,h,?_⟩
    intro m result e
    by_cases le : m ≤ n
    · have he := stable f fixed e le
      have eq : result = out := by
        have he' := stable f fixed e (Nat.le_succ_of_le le)
        rw [h] at he'
        exact (Status.done.inj he').symm
      exact False.elim (prev (eq ▸ he))
    · omega

/-- Both machines terminate with the same outcome. The first terminal
dispatch in one bounds the other in both directions, even on faults.
This result applies to every reachable group boundary and, more
generally, arbitrary operands and suspended caller states with aligned
PCs. A malformed stack is modeled by a stuck outcome. -/
theorem comparison (ok : g.good) {s : State Value} (hs : s.Ready g.labels) :
    ∃ out n m,
      Dispatches (original g) (.live s) n out ∧
      Dispatches (prepared g.prepare) (.live (s.translate g.ρ)) m out ∧
      m ≤ n ∧ n ≤ 3*m := by
  obtain ⟨_,out,h⟩ := original_total ok s.top s.stack s.saved hs.1.1
    (fun b hb => (hs.2 b hb).1)
  obtain ⟨n,p⟩ := first_dispatches (f := original g) (fun _ => rfl) h
  have fwd := original_to_prepared (x := .live s) ok hs p.1
  obtain ⟨m,q⟩ := first_dispatches (f := prepared g.prepare) (fun _ => rfl) fwd
  exact ⟨out,n,m,p,q,q.2 n out fwd,p.2 _ out (prepared_to_original (x := .live s) ok hs q.1)⟩

/-- The usual fresh-entry case. The argument, budget and body are
quantified independently of the machine's shape conditions. -/
theorem total (ok : g.good) (i budget : Nat) (v : Value) :
    ∃ out n m,
      Dispatches (original g) (start i budget v) n out ∧
      Dispatches (prepared g.prepare) (start i budget (pack v)) m out ∧
      m ≤ n ∧ n ≤ 3*m := by
  have h := comparison ok (s := ⟨⟨i,0,0,budget⟩,#[v],[]⟩) ⟨(ok i).start.1,by simp⟩
  simpa [start,State.translate,Frame.rename,Image.ρ,(ok i).start.2] using h

end Yulang.Jump.VM
