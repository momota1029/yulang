import Fresh.NominalCompile

/-! At most one VM invocation per test on the selected path, then
    at most three for producing a closure, evaluating its argument,
    and entering its body. Suspension preserves the remaining mode. -/
namespace Fresh.Effect.Branch.Nominal
open Machine
variable {n : Nat}

def Program.depth : Program n → Nat
  | .branch _ a b => max a.depth b.depth + 1
  | _ => 0

def Mode.limit : Mode n → Nat
  | .test a b => max a.depth b.depth + 4
  | .data _ | .arg _ => 2
  | .make _ _ => 3
  | .finish => 1

def Step.limit : Step n → Nat
  | .work m _ => m.limit
  | _ => 0

theorem initial_cost (p : Program n) : (start p).limit ≤ p.depth + 3 := by
  cases p with
  | null d => cases d <;> simp [start,Step.limit,Program.depth,Mode.limit]
  | _ => simp [start,Step.limit,Program.depth,Mode.limit]

theorem finish_lt (m : Mode n) (v : Option Value) : (finish m v).limit < m.limit := by
  cases m with
  | test a b =>
    have l := initial_cost a
    have r := initial_cost b
    cases v with
    | none => simp [finish,Step.limit,Mode.limit]
    | some v =>
      cases v with
      | bit b => cases b <;> simp only [finish,Mode.limit,ite_true,Bool.false_eq_true,ite_false] <;> omega
      | _ => simp [finish,Step.limit,Mode.limit]
  | data d => cases d <;> cases v <;> simp [finish,Step.limit,Mode.limit]
  | arg => cases v <;> simp [finish,Step.limit,Mode.limit]
  | _ => simp [finish,Step.limit,Mode.limit]

theorem decreases (m : Mode n) (u) : (advance m u).limit < m.limit := by
  cases m with
  | make p d =>
    rw [advance]
    cases p.dispatch u <;> cases d <;> simp [created,Step.limit,Mode.limit]
  | _ =>
    cases u <;> first | exact finish_lt _ _ | simp [advance,finish,Step.limit,Mode.limit]

def drive (d : Nat) : Nat → Step n → Option (Step n)
  | _,.done v => some (.done v)
  | _,.ask o x m r => some (.ask o x m r)
  | 0,.work _ _ => none
  | i+1,.work m q => do drive d i (advance m (← Seg.run d q))

def observe (d : Nat) (q : Step n) := drive d q.limit q

inductive Agrees : Step n → Run n → Prop where
  | done {v} : Agrees (.done v) (.ret v)
  | ask {o x m r k} : (∀ i, Runs (resume m r i) (k i)) → Agrees (.ask o x m r) (.ask o x k)

theorem Runs.finite {q : Step n} {t} (h : Runs q t) :
    ∃ b e, (∀ d i, b ≤ d → q.limit ≤ i → drive d i q = some e) ∧ Agrees e t := by
  induction h with
  | done => exact ⟨0,_,fun _ i _ _ => by cases i <;> rfl,.done⟩
  | ask next => exact ⟨0,_,fun _ i _ _ => by cases i <;> rfl,.ask next⟩
  | @work m q u b t hit _ ih =>
    obtain ⟨l,e,obs,ok⟩ := ih
    refine ⟨max b l,e,?_,ok⟩
    intro d i le lim
    have small := decreases m u
    change m.limit ≤ i at lim
    cases i with
    | zero => exact False.elim ((Nat.not_le_of_gt small) (Nat.le_trans lim (Nat.zero_le _)))
    | succ i =>
      rw [drive,Logic.run_more hit (Nat.le_trans (Nat.le_max_left ..) le)]
      exact obs d i (Nat.le_trans (Nat.le_max_right ..) le) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le small lim))

theorem Runs.observe_exact {q : Step n} {t} (h : Runs q t) {d i e}
    (hit : drive d i q = some e) : Agrees e t := by
  induction h generalizing i with
  | done => cases i <;> cases hit <;> exact .done
  | ask next => cases i <;> cases hit <;> exact .ask next
  | @work m q u b t old _ ih =>
    cases i with
    | zero => contradiction
    | succ i =>
      obtain ⟨v,h,out⟩ := Option.bind_eq_some_iff.mp hit
      have eq := (Logic.run_more old (Nat.le_max_left b d)).symm.trans
        (Logic.run_more h (Nat.le_max_right b d))
      cases Option.some.inj eq
      exact ih out

theorem compiled_pure {x : Source n} {s p} (ok : x.compile = some (s,p)) (row : s.row = []) :
    ∃ b v, (∀ d, b ≤ d → observe d (start p) = some (.done (some v))) ∧
      x.run = .ret (some v) ∧ point v ∈ s.vals := by
  obtain ⟨safe,runs⟩ := correct ok
  obtain ⟨v,eq,mem⟩ := safe.closed row
  rw [eq] at runs
  obtain ⟨b,e,hit,ok⟩ := runs.finite
  cases ok
  exact ⟨b,v,fun d le => hit d _ le (Nat.le_refl _),eq,mem⟩

end Fresh.Effect.Branch.Nominal
