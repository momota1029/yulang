import Fresh.LogicMachine

/-! Any finite semantic frontier will expose an observation on the
    actual segmented VM with sufficiently large budgets. -/
namespace Fresh.Effect.Logic
open Branch.Machine Mono.Native.Arm
variable {n : Nat}

theorem run_more {b d} {q : Seg.Config n} {c}
    (hit : Seg.run b q = some c) (le : b ≤ d) : Seg.run d q = some c := by
  induction b generalizing d q with
  | zero => contradiction
  | succ b ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [Seg.run] at hit ⊢
      cases eq : Seg.tick q <;> rw [eq] at hit
      · exact hit
      · exact ih hit (Nat.le_of_succ_le_succ le)

variable (s : Search n) (f : Decide n)

theorem turn_more {a q b c d e} (hit : turn f a q b c = some e)
    (l : b ≤ d) (r : c ≤ d) : turn f a q d d = some e := by
  obtain ⟨ctrl,h,out⟩ := Option.bind_eq_some_iff.mp hit
  rw [turn,run_more h l,Option.bind_some]
  generalize expose a ctrl = event at out ⊢
  cases event with
  | done => exact out
  | request o x seg flag =>
    cases flag with
    | false => exact out
    | true =>
      rw [react] at out ⊢
      generalize f o (x != 0) = val at out ⊢
      cases val with
      | none => exact out
      | some v =>
        cases v with
        | timeout | stuck => exact out
        | ok =>
          obtain ⟨_,eq,rfl⟩ := Option.map_eq_some_iff.mp out
          simp only [run_more eq r,Option.map_some]

def Ready (q : Queue n) (r : Tasks n Result) :=
  ∃ b, ∀ d l, b ≤ d → pending s r ≤ l → ∃ e, execute s f d d l q = some e

private theorem both {a b d : Nat} (h : a+b ≤ d) : a ≤ d ∧ b ≤ d := by constructor <;> omega
private theorem drop_one {a l : Nat} (h : 1+a ≤ l+1) : a ≤ l := by omega
private theorem impossible {a : Nat} (h : 1+a ≤ 0) : False := by omega

theorem eventually {q r} (ok : Aligned f q r) : Ready s f q r := by
  induction r using msplit.induct s generalizing q
  case case1 => cases ok; exact ⟨0,fun d l _ _ => ⟨_,by cases l <;> rfl⟩⟩
  all_goals
    cases ok
    rename_i job q m rest
    obtain ⟨u,model,eq⟩ := m
    obtain ⟨⟨b,c,e,h⟩,obs⟩ := interaction f model job.active
    have rel := obs b c e h
    rw [← eq] at rel
  case case2.cons eqx =>
    rw [eqx] at rel
    cases rel
    refine ⟨b+c,fun d l le steps => ?_⟩
    simp only [pending,eqx,size] at steps
    cases l with
    | zero => exact (impossible steps).elim
    | succ l => rw [execute,turn_more f h (both le).1 (both le).2]; exact ⟨_,rfl⟩
  case case3.cons eqx ih =>
    rw [eqx] at rel
    cases rel with
    | @request _ _ seg active _ next =>
      obtain ⟨b',more⟩ := ih (.cons (t := .resume seg active 0) (next 0)
        (.cons (t := .resume seg active 1) (next 1) rest))
      refine ⟨b+c+b',fun d l le steps => ?_⟩
      obtain ⟨le,extra⟩ := both le
      simp only [pending,eqx,size,ite_true,Nat.add_assoc] at steps
      cases l with
      | zero => exact (impossible steps).elim
      | succ l =>
        rw [execute,turn_more f h (both le).1 (both le).2]
        simp only [ite_true]
        exact more d l extra (drop_one steps)
  case case4.cons eqx miss ih =>
    rw [eqx] at rel
    cases rel
    obtain ⟨b',more⟩ := ih rest
    refine ⟨b+c+b',fun d l le steps => ?_⟩
    obtain ⟨le,extra⟩ := both le
    simp only [pending,eqx,size,miss,ite_false] at steps
    cases l with
    | zero => exact (impossible steps).elim
    | succ l =>
      rw [execute,turn_more f h (both le).1 (both le).2]
      simp only [miss,ite_false,ite_true]
      exact more d l extra (drop_one steps)
  case case5.cons eqx miss other =>
    rw [eqx] at rel
    cases rel
    refine ⟨b+c,fun d l le steps => ?_⟩
    simp only [pending,eqx,size,miss,ite_false] at steps
    cases l with
    | zero => exact (impossible steps).elim
    | succ l =>
      rw [execute,turn_more f h (both le).1 (both le).2]
      simp only [miss,other,ite_false]
      exact ⟨_,rfl⟩

open Fresh.Mono.Native Branch.Regular.Nested.Args.Source

theorem from_source {src : Arm.Source n} {p} (hit : src.compile = some p) (depth) :
    ∃ plan, Typed src.defs (routes src.rules) plan p.group.witness ∧
      let f := loaded p.rules p.group.image.load depth
      let action := view (original src.rules src.defs plan depth) true (src.body.run {})
      let tasks := [fun _ : Unit => action]
      Bounded p.summary action ∧ Ready s f [.start p.action] tasks ∧
        ∀ b c l e, execute s f b c l [.start p.action] = some e →
          Matches f e (msplit s tasks) := by
  simp only [Arm.Source.compile,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,⟨sum,code⟩,action,batch,built,eq⟩ := hit
  cases eq
  obtain ⟨plan,ty,image⟩ := generated built
  obtain ⟨safe,model⟩ := Seg.compile_safe action
  obtain ⟨same,clear⟩ := selection ty depth
  let f := original src.rules src.defs plan depth
  have a : Aligned f [.start code] [fun _ => view f true (src.body.run {})] :=
    .cons ⟨_,model,rfl⟩ .nil
  refine ⟨plan,ty,?_⟩
  simp only [image,same]
  exact ⟨bounded safe clear _, eventually s f a,fun b c l _ => execute_exact s f b c l a⟩

end Fresh.Effect.Logic
