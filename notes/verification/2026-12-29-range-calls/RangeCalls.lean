import Std

/- A numeric caller reads a local cell once. The inner pure worker
   and the checked final operation may decline without publishing any
   part of the reduction. The operational correspondence of those
   single calls and the compiler's source checks are premises. -/
namespace RangeCalls

structure Machine where
  cell : Int
  serial : Nat

abbrev Worker := Int → Nat → Option (Int × Nat)
abbrev Update := Int → Int → Option Int

def run (call : Worker) (op : Update) :
    List Int → Int → Nat → Option (Int × Nat)
  | [], acc, fuel => some (acc, fuel)
  | i :: is, acc, fuel => do
    let (answer, left) ← call i fuel
    let next ← op acc answer
    run call op is next left

def publish (call : Worker) (op : Update) (items : List Int) (fuel : Nat) (m : Machine) :=
  (run call op items m.cell fuel).map (fun r => Machine.mk r.1 (m.serial + items.length))

def original (f : Int → Int) (combine : Int → Int → Int) :
    List Int → Machine → Machine
  | [], m => m
  | i :: is, m => original f combine is ⟨combine m.cell (f i), m.serial + 1⟩

theorem advance (call : Worker) (op : Update) (f : Int → Int) (combine : Int → Int → Int)
    (pureCall : ∀ i n a k, call i n = some (a,k) → a = f i ∧ k < n)
    (pureOp : ∀ x y z, op x y = some z → z = combine x y)
    (items : List Int) (m : Machine) (fuel answerBudget : Nat) (a : Int)
    (ok : run call op items m.cell fuel = some (a,answerBudget)) :
    original f combine items m = ⟨a, m.serial + items.length⟩ ∧
      answerBudget + items.length ≤ fuel := by
  induction items generalizing m fuel with
  | nil =>
    simp [run] at ok
    rcases ok with ⟨rfl,rfl⟩
    simp [original]
  | cons i is ih =>
    cases h : call i fuel with
    | none => simp [run,h] at ok
    | some pair =>
      rcases pair with ⟨v,left⟩
      obtain ⟨rfl,lt⟩ := pureCall _ _ _ _ h
      cases g : op m.cell (f i) with
      | none => simp [run,h,g] at ok
      | some next =>
        obtain rfl := pureOp _ _ _ g
        simp [run,h,g] at ok
        obtain ⟨state,bound⟩ := ih ⟨combine m.cell (f i), m.serial + 1⟩ left ok
        rw [original, state]
        simp only [List.length_cons]
        constructor
        · congr 1
          omega
        · omega

theorem entire (call : Worker) (op : Update) (f : Int → Int) (combine : Int → Int → Int)
    (pureCall : ∀ i n a k, call i n = some (a,k) → a = f i ∧ k < n)
    (pureOp : ∀ x y z, op x y = some z → z = combine x y)
    (items : List Int) (fuel : Nat) (m : Machine) :
    (publish call op items fuel m).getD (original f combine items m) =
      original f combine items m := by
  unfold publish
  cases h : run call op items m.cell fuel with
  | none => rfl
  | some result =>
    rcases result with ⟨v,k⟩
    rw [(advance call op f combine pureCall pureOp items m fuel k v h).1]
    rfl

#print axioms advance
#print axioms entire
end RangeCalls
