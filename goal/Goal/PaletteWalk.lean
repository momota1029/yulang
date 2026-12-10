import Goal.Intro

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.PaletteWalk

abbrev Pool (α : Type) (n : Nat) := Fin n → List α
abbrev Assignment (α : Type) (n : Nat) := Fin n → α

def permitted {α : Type} {n : Nat} (pool : Pool α n) (answer : Assignment α n) : Prop :=
  ∀ j, answer j ∈ pool j

/-- A short-circuit depth-first walk over the exact product of the
per-slot lists, without materializing the product. -/
def run {α : Type} : (n : Nat) → Pool α n → (Assignment α n → Bool) → Bool
  | 0, _, check => check Fin.elim0
  | n+1, pool, check =>
    (pool 0).any (fun v => run n (fun j => pool j.succ)
      (fun tail => check (Fin.cases v tail)))

theorem exact {α : Type} (n : Nat) (pool : Pool α n) (check : Assignment α n → Bool) :
    run n pool check = true ↔ ∃ answer, permitted pool answer ∧ check answer = true := by
  induction n with
  | zero =>
    constructor
    · intro good
      exact ⟨Fin.elim0,fun i => i.elim0,good⟩
    · rintro ⟨answer,okay,checked⟩
      have same : answer = Fin.elim0 := funext (fun i => i.elim0)
      simpa [run,same] using checked
  | succ n ih =>
    constructor
    · intro good
      obtain ⟨v,member,hit⟩ := List.any_eq_true.mp good
      obtain ⟨tail,policy,verified⟩ := (ih (fun j => pool j.succ) _).mp hit
      refine ⟨Fin.cases v tail,?_,verified⟩
      intro j
      exact Fin.cases (by simpa using member) (fun k => by simpa using policy k) j
    · rintro ⟨answer,policy,verified⟩
      apply List.any_eq_true.mpr
      refine ⟨answer 0,policy 0,?_⟩
      apply (ih (fun j => pool j.succ) _).mpr
      refine ⟨(fun j => answer j.succ),fun j => policy j.succ,?_⟩
      have reconstruct : Fin.cases (answer 0) (fun j => answer j.succ) = answer := by
        funext j
        exact Fin.cases rfl (fun k => rfl) j
      simpa only [reconstruct] using verified

def factorCount {α : Type} : (n : Nat) → Pool α n → Nat
  | 0,_ => 1
  | n+1,pool => (pool 0).length * factorCount n (fun j => pool j.succ)

/-- The guard bounds the number of leaves, not terms' solver depth.
Above it the caller must not interpret false as unsatisfiability. -/
def bounded {α : Type} {n : Nat} (cap : Nat) (pool : Pool α n)
    (check : Assignment α n → Bool) : Bool :=
  factorCount n pool ≤ cap && run n pool check

theorem bounded_exact {α : Type} {n : Nat} (cap : Nat) (pool : Pool α n)
    (check : Assignment α n → Bool) :
    bounded cap pool check = true ↔ factorCount n pool ≤ cap ∧
      ∃ answer, permitted pool answer ∧ check answer = true := by
  simp [bounded,exact]

/-- A finite check explicitly names every slot it reads. The same check
can be performed before all the other slots have been assigned. -/
structure ScopedCheck (α : Type) (n : Nat) where
  slots : List (Fin n)
  test : Assignment α n → Bool
/-- Kept out of the executable record: the proof is not part of any
function computing the inference result. -/
def ScopedCheck.Respects {α : Type} {n : Nat} (c : ScopedCheck α n) : Prop :=
  ∀ x y, (∀ i ∈ c.slots, x i = y i) → c.test x = c.test y

private def ready {α : Type} {n : Nat}
    (rest : List (Fin n)) (c : ScopedCheck α n) : Bool :=
  c.slots.all (fun i => !(rest.any (fun j => i.val == j.val)))

private theorem ready_respects {α : Type} {n : Nat}
    {rest : List (Fin n)} {c : ScopedCheck α n} (valid : c.Respects)
    (isReady : ready rest c = true)
    {x y : Assignment α n} (agrees : ∀ i, i ∉ rest → x i = y i) : c.test x = c.test y :=
  valid x y fun i used =>
    agrees i fun contrary => by
      have found : rest.any (fun j => i.val == j.val) = true :=
        List.any_eq_true.mpr ⟨i,contrary,by simp⟩
      have pass := List.all_eq_true.mp isReady i used
      simp [found] at pass

private inductive Plan (α : Type) (n : Nat) where
  | done : List (ScopedCheck α n) → Plan α n
  | assign : Fin n → List (ScopedCheck α n) → Plan α n → Plan α n

private def schedule {α : Type} {n : Nat} :
    List (Fin n) → List (ScopedCheck α n) → Plan α n
  | [], cs => .done cs
  | i::rest, cs => .assign i (cs.filter (ready rest))
      (schedule rest (cs.filter (fun c => !ready rest c)))

private def setAt {α : Type} {n : Nat} (a : Assignment α n) (i : Fin n) (x : α) :
    Assignment α n :=
  fun j => if j.val == i.val then x else a j

private def evalPlan {α : Type} {n : Nat} (pool : Pool α n) :
    Plan α n → Assignment α n → Bool
  | .done cs, a => cs.all (fun c => c.test a)
  | .assign i cs rest, a =>
    (pool i).any fun x =>
      let placed := setAt a i x
      cs.all (fun c => c.test placed) && evalPlan pool rest placed

private theorem eval_schedule_exact {α : Type} {n : Nat} (pool : Pool α n)
    (order : List (Fin n)) (unique : order.Nodup)
    (cs : List (ScopedCheck α n)) (valid : ∀ c ∈ cs, c.Respects)
    (a : Assignment α n) :
    evalPlan pool (schedule order cs) a = true ↔
      ∃ b : Assignment α n, (∀ i, i ∉ order → a i = b i) ∧
        (∀ i ∈ order, b i ∈ pool i) ∧ (∀ c ∈ cs, c.test b = true) := by
  induction order generalizing cs a with
  | nil =>
    change cs.all (fun c => c.test a) = true ↔ _
    constructor
    · intro yes
      exact ⟨a,fun _ _ => rfl,by simp,List.all_eq_true.mp yes⟩
    · rintro ⟨b,fixed,_,passes⟩
      have eq : a = b := funext (fun i => fixed i (by simp))
      rw [eq]
      exact List.all_eq_true.mpr passes
  | cons i rest ih =>
    have h := List.nodup_cons.mp unique
    change (pool i).any (fun x =>
      (cs.filter (ready rest)).all (fun c => c.test (setAt a i x)) &&
      evalPlan pool (schedule rest (cs.filter (fun c => !ready rest c))) (setAt a i x)) =
      true ↔ _
    have restValid : ∀ c ∈ cs.filter (fun c => !ready rest c), ScopedCheck.Respects c :=
      fun c occurrence => valid c (List.mem_filter.mp occurrence).1
    simp only [List.any_eq_true, Bool.and_eq_true, List.all_eq_true, ih h.2 _ restValid]
    constructor
    · rintro ⟨x,member,now,b,agree,inside,thenChecks⟩
      refine ⟨b,?_,?_,?_⟩
      · intro j outside
        have noI : j ≠ i := fun eq => outside (List.mem_cons.mpr (.inl eq))
        have noRest : j ∉ rest := fun has => outside (List.mem_cons.mpr (.inr has))
        have neq : j.val ≠ i.val := fun eq => noI (Fin.ext eq)
        simpa [setAt,neq] using agree j noRest
      · intro j used
        rcases List.mem_cons.mp used with same | later
        · subst j
          have eq : x = b i := by simpa [setAt] using agree i h.1
          exact eq ▸ member
        · exact inside j later
      · intro c used
        cases isReady : ready rest c with
        | true =>
          rw [← ready_respects (valid c used) isReady agree]
          exact now c (List.mem_filter.mpr ⟨used,isReady⟩)
        | false =>
          exact thenChecks c (List.mem_filter.mpr ⟨used,by simp [isReady]⟩)
    · rintro ⟨b,agree,inside,checks⟩
      have fixed : ∀ j, j ∉ rest → setAt a i (b i) j = b j := by
        intro j outside
        by_cases same : j = i
        · subst j; simp [setAt]
        · have neq : j.val ≠ i.val := fun eq => same (Fin.ext eq)
          simp [setAt,neq,agree j (by simp [same,outside])]
      refine ⟨b i,inside i (by simp),?_,b,fixed,?_,?_⟩
      · intro c used
        obtain ⟨member,isReady⟩ := List.mem_filter.mp used
        rw [ready_respects (valid c member) isReady fixed]
        exact checks c member
      · exact fun j hj => inside j (List.mem_cons_of_mem _ hj)
      · exact fun c used => checks c (List.mem_filter.mp used).1

private def runOrder {α : Type} {n : Nat} (pool : Pool α n)
    (cs : List (ScopedCheck α n)) (seed : Assignment α n) (order : List (Fin n)) : Bool :=
  (cs.filter (ready order)).all (fun c => c.test seed) &&
    evalPlan pool (schedule order (cs.filter (fun c => !ready order c))) seed

private theorem order_exact {α : Type} {n : Nat} (pool : Pool α n)
    (cs : List (ScopedCheck α n)) (seed : Assignment α n) (order : List (Fin n))
    (unique : order.Nodup) (valid : ∀ c ∈ cs, c.Respects) :
    runOrder pool cs seed order = true ↔
      ∃ a : Assignment α n, (∀ i, i ∉ order → seed i = a i) ∧
        (∀ i ∈ order, a i ∈ pool i) ∧ (∀ c ∈ cs, c.test a = true) := by
  unfold runOrder
  rw [Bool.and_eq_true_iff,eval_schedule_exact _ _ unique _
    (fun c used => valid c (List.mem_filter.mp used).1)]
  constructor
  · rintro ⟨initial,a,agrees,policy,passes⟩
    refine ⟨a,agrees,policy,?_⟩
    intro c member
    cases h : ready order c with
    | true =>
      rw [← ready_respects (valid c member) h agrees]
      exact List.all_eq_true.mp initial c (List.mem_filter.mpr ⟨member,h⟩)
    | false =>
      exact passes c (List.mem_filter.mpr ⟨member,by simp [h]⟩)
  · rintro ⟨a,agrees,policy,passes⟩
    refine ⟨List.all_eq_true.mpr ?_,a,agrees,policy,?_⟩
    · intro c used
      obtain ⟨member,h⟩ := List.mem_filter.mp used
      rw [ready_respects (valid c member) h agrees]
      exact passes c member
    · exact fun c used => passes c (List.mem_filter.mp used).1

/-- Compile bound checks into their earliest safe point in the walk.
There is no numerical budget: each layer branches only over the
written list for that slot. -/
def runScoped {α : Type} {n : Nat} (pool : Pool α n)
    (cs : List (ScopedCheck α n)) (seed : Assignment α n) : Bool :=
  runOrder pool cs seed (List.finRange n)

theorem scoped_exact {α : Type} {n : Nat} (pool : Pool α n)
    (cs : List (ScopedCheck α n)) (seed : Assignment α n) (valid : ∀ c ∈ cs, c.Respects) :
    runScoped pool cs seed = true ↔
      ∃ a : Assignment α n, permitted pool a ∧ (∀ c ∈ cs, c.test a = true) := by
  rw [runScoped,order_exact _ _ _ _ (List.nodup_finRange n) valid]
  constructor
  · rintro ⟨a,_,choose,valid⟩
    exact ⟨a,fun i => choose i (List.mem_finRange i),valid⟩
  · rintro ⟨a,choose,valid⟩
    exact ⟨a,fun i empty => False.elim (empty (List.mem_finRange i)),fun i _ => choose i,valid⟩
theorem scoped_same_as_product {α : Type} {n : Nat} (pool : Pool α n)
    (cs : List (ScopedCheck α n)) (seed : Assignment α n) (valid : ∀ c ∈ cs, c.Respects) :
    runScoped pool cs seed = run n pool (fun a => cs.all (fun c => c.test a)) := by
  apply Bool.eq_iff_iff.mpr
  rw [scoped_exact _ _ _ valid,exact]
  simp only [List.all_eq_true]

private def activeSlots {α : Type} {n : Nat} (cs : List (ScopedCheck α n)) : List (Fin n) :=
  let used := cs.flatMap ScopedCheck.slots
  (List.finRange n).filter (fun j => used.any (fun i => i.val == j.val))

/-- When there is a known allowed value in each slot, unmentioned slots
may keep it. No component enumerates unrelated choices. -/
def runActive {α : Type} {n : Nat} (pool : Pool α n)
    (cs : List (ScopedCheck α n)) (seed : Assignment α n) : Bool :=
  runOrder pool cs seed (activeSlots cs)

theorem active_exact {α : Type} {n : Nat} (pool : Pool α n)
    (cs : List (ScopedCheck α n)) (seed : Assignment α n)
    (allowed : permitted pool seed) (valid : ∀ c ∈ cs, c.Respects) :
    runActive pool cs seed = true ↔
      ∃ a : Assignment α n, permitted pool a ∧ (∀ c ∈ cs, c.test a = true) := by
  have unique : (activeSlots cs).Nodup := (List.nodup_finRange n).filter _
  rw [runActive,order_exact _ _ _ _ unique valid]
  constructor
  · rintro ⟨a,agrees,choose,passes⟩
    refine ⟨a,?_ ,passes⟩
    intro i
    by_cases live : i ∈ activeSlots cs
    · exact choose i live
    · exact agrees i live ▸ allowed i
  · rintro ⟨a,choose,passes⟩
    let b : Assignment α n := fun i => if i ∈ activeSlots cs then a i else seed i
    refine ⟨b,?_,?_,?_⟩
    · intro i outside
      simp [b,outside]
    · intro i used
      simpa [b,used] using choose i
    · intro c used
      have same : c.test b = c.test a := valid c used b a (fun i needed => by
        have live : i ∈ activeSlots cs :=
          List.mem_filter.mpr ⟨List.mem_finRange i,
            List.any_eq_true.mpr ⟨i,List.mem_flatMap.mpr ⟨c,used,needed⟩,by simp⟩⟩
        simp [b,live])
      exact same.trans (passes c used)

end Yulang.Goal.PaletteWalk
