import Fresh.ScriptRowEquations
import Fresh.ScriptRecursiveMember

/-! §6.3. Follow the field and child named by each checked delegation.
    A row equation may use a different child as representative.
    Inputs are checked integer members and finite receiver products. -/
namespace Fresh.Effect.ScriptRows.Prerequisites.RowEq.Dispatch
open Fresh.Interval
open Where (Goal Registry Dictionary)
open RecursiveMember (Member)

inductive Body where
  | delegate (child field : Nat) (keyField : Option Nat)
  | localCode (member : Member)

inductive Receiver where
  | scalar (field : Int)
  | record (fields : List Receiver)

abbrev Bodies := Nat → Option Body
structure Target where
  member : Member
  field : Int
  key : Option Int

-- An unchanged key is supplied by the caller. The innermost replacement
-- wins even if an outer delegation also reads its key from a field.
def Target.pass (t : Target) (k : Option Int) : Target :=
  { t with key := t.key.or k }

def keyAt (fields : List Receiver) : Option Nat → Option (Option Int)
  | none => some none
  | some j =>
    match fields[j]? with
    | some (.scalar k) => some (some k)
    | _ => none

theorem inner_key (m : Member) (x k arg : Int) (outer : Option Int) :
    ((Target.mk m x (some k)).pass outer).key.getD arg = k := rfl

inductive Selects (code : Bodies) : Dictionary → Receiver → Target → Prop where
  | localCode {i ys ds m x} : code i = some (.localCode m) →
      Selects code (.node i ys ds) (.scalar x) ⟨m,x,none⟩
  | delegate {i ys ds j k p e fs f a t} : code i = some (.delegate j k p) →
      ds[j]? = some e → fs[k]? = some f → keyAt fs p = some a → Selects code e f t →
      Selects code (.node i ys ds) (.record fs) (t.pass a)

def select (code : Bodies) : Nat → Dictionary → Receiver → Option Target
  | 0, _, _ => none
  | fuel+1, .node i _ ds, recv =>
    match code i, recv with
    | some (.localCode m), .scalar x => some ⟨m,x,none⟩
    | some (.delegate j k p), .record fs => do
        let e ← ds[j]?
        let f ← fs[k]?
        let a ← keyAt fs p
        let t ← select code fuel e f
        return t.pass a
    | _, _ => none

variable {r : Registry} {s : Slots} {cs : Constraints} {g : Goal} {d : Dictionary}
  {code : Bodies} {u : Receiver} {t : Target} {fuel n : Nat} {ops : List Key}

theorem select_exact (ok : r.Valid) (der : r.Derives g d) (enough : g.mass < fuel) :
    select code fuel d u = some t ↔ Selects code d u t := by
  induction fuel generalizing g d u t with
  | zero => contradiction
  | succ fuel ih =>
    cases d with
    | node i ys ds =>
      rw [select.eq_def]
      dsimp only
      constructor
      · intro h
        split at h
        · cases h
          exact .localCode (by assumption)
        · rename_i j k p fs leg
          simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
          obtain ⟨e,atJ,f,atK,a,atP,t,step,rfl⟩ := h
          obtain ⟨b,lt,sub⟩ := descend ok der atJ
          exact .delegate leg atJ atK atP ((ih sub (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ enough))).mp step)
        · contradiction
      · intro h
        cases h with
        | localCode leg => rw [leg]
        | delegate leg atJ atK atP call =>
          obtain ⟨b,lt,sub⟩ := descend ok der atJ
          have step := (ih sub (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ enough))).mpr call
          simp only [leg,bind,atJ,atK,atP,step,Option.bind_some,Option.pure_def]

def resolve (r : Registry) (s : Slots) (cs : Constraints) (code : Bodies)
    (g : Goal) (u : Receiver) : Option (List Key × Target) := do
  let d ← r.resolve g
  guard (check s cs (g.mass+1) d)
  guard (d.answer 0 = some (.atom .int))
  let row ← project s (g.mass+1) d 0
  let target ← select code (g.mass+1) d u
  guard (same target.member.declared row && RecursiveMember.valid [target.member])
  return (row,target)

def Warranted (r : Registry) (s : Slots) (cs : Constraints) (code : Bodies)
    (g : Goal) (u : Receiver) (ops : List Key) (t : Target) :=
  r.Valid ∧ ∃ d, r.Derives g d ∧ Coherent s cs d ∧ d.answer 0 = some (.atom .int) ∧
    Reads s d 0 ops ∧ Selects code d u t ∧ Same t.member.declared ops ∧ RecursiveMember.valid [t.member]

private theorem checked {p : Prop} [Decidable p] {x : Unit} :
    (guard p : Option Unit) = some x ↔ p := by
  cases x
  by_cases h : p <;> simp [guard,h]

theorem exact :
    resolve r s cs code g u = some (ops,t) ↔ Warranted r s cs code g u ops t := by
  unfold resolve Warranted
  simp only [bind,Option.bind_eq_some_iff,Registry.resolve_exact,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,checked,Bool.and_eq_true,same_exact]
  constructor
  · rintro ⟨e,⟨ok,der⟩,⟨⟩,h1,⟨⟩,h2,_,row,_,target,⟨⟩,yes,rfl,rfl⟩
    refine ⟨ok,e,der,(check_exact ok der (Nat.lt_succ_self _)).mp ?_,?_,
      (project_exact ok der (Nat.lt_succ_self _)).mp row,
      (select_exact ok der (Nat.lt_succ_self _)).mp target,?_⟩
    all_goals assumption
  · rintro ⟨ok,e,der,valid,val,row,sel,sameRow,safe⟩
    refine ⟨e,⟨ok,der⟩,(),?_,(),?_,_,(project_exact ok der (Nat.lt_succ_self _)).mpr row,
      _,(select_exact ok der (Nat.lt_succ_self _)).mpr sel,(),?_,rfl,rfl⟩
    · exact (check_exact ok der (Nat.lt_succ_self _)).mpr valid
    · exact val
    · exact ⟨sameRow,safe⟩

/-- Neither resumption reinstalls the arm. Its two suffixes therefore
    have the original row, including a possible second matching key. -/
theorem replay_bound (op : Key) (a b : Nat) (row : Row n) (x : Trace n (Option Int))
    (h : x.Fits row (fun _ => True)) :
    (RecursiveMember.replay op a b x).Fits row (fun _ => True) := by
  induction x with
  | ret => trivial
  | ask o p next ih =>
    by_cases hit : o = raw op
    · subst o
      simp only [RecursiveMember.replay,Trace.handle,ite_true,and_self]
      refine ((h.2 a).bind (b := row) (Q := fun _ => True) ?_).mono
        (fun _ z => z.elim id id) (fun _ => id)
      intro i _
      exact ((h.2 b).bind (f := fun j => .ret (do return (← i) + (← j))) (b := row) (Q := fun _ => True) (fun _ _ => trivial)).mono
        (fun _ z => z.elim id id) (fun _ => id)
    · simp only [RecursiveMember.replay,Trace.handle,hit,false_and,ite_false]
      exact ⟨h.1, fun i => ih i (h.2 i)⟩

def run (t : Target) (arg : Int) (depth : Nat) : Trace n (Option Int) :=
  MethodRecursion.run (RecursiveMember.program [t.member]) depth 0 (t.field,t.key.getD arg)

theorem sound (found : resolve r s cs code g u = some (ops,t))
    (arg : Int) (depth : Nat) (op : Key) (a b : Nat) :
    query r s cs g 0 0 = some (.atom .int,ops) ∧
    (RecursiveMember.replay op a b (run t arg depth (n := n))).Fits
      (MethodBody.offers ops) (fun _ => True) := by
  obtain ⟨ok,e,der,rows,val,row,_,eq,valid⟩ := exact.mp found
  refine ⟨query_exact.mpr ⟨ok,e,der,rows,val,row⟩, replay_bound op a b _ _ ?_⟩
  have h := RecursiveMember.safe [t.member] valid depth (n := n) 0 (t.field,t.key.getD arg) rfl
  simp only [RecursiveMember.contract,List.getElem?_cons_zero,Option.map_some,
    Option.getD_some,offers eq] at h
  exact h.mono (fun _ => id) (fun _ _ => trivial)

/-- An observed value requires resolution, successful row checking and
    a return, with no outstanding request or unfinished call. -/
def observe (r : Registry) (s : Slots) (cs : Constraints) (code : Bodies)
    (g : Goal) (u : Receiver) (arg : Int) (depth : Nat) (op : Key) (a b : Nat) :
    Option (List Key × Int) := do
  let (ops,target) ← resolve r s cs code g u
  match RecursiveMember.replay op a b (run target arg depth (n := 0)) with
  | .ret (some result) => some (ops,result)
  | _ => none

theorem observed {arg z : Int} {depth a b : Nat} {op : Key}
    (ok : observe r s cs code g u arg depth op a b = some (ops,z)) :
    query r s cs g 0 0 = some (.atom .int,ops) ∧ ∃ t, Warranted r s cs code g u ops t ∧
      RecursiveMember.replay op a b (run t arg depth (n := 0)) = .ret (some z) ∧
      ∀ (w limit x y : Nat) (i : Int) (label : Key),
        (RecursiveMember.replay label x y (run t i limit (n := w))).Fits
          (MethodBody.offers ops) (fun _ => True) := by
  unfold observe at ok
  obtain ⟨⟨xs,t⟩,found,obs⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at obs
  split at obs
  · rename_i result ret
    cases obs
    exact ⟨(sound found arg depth op a b (n := 0)).1,t,exact.mp found,ret,fun _ limit x y i label => (sound found i limit label x y).2⟩
  · contradiction

end Fresh.Effect.ScriptRows.Prerequisites.RowEq.Dispatch
