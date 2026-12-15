import Fresh.ScriptMethodRecursion

/-! Executable checks for resolved integer members (§6.2–3). The receiver
    contains one integer. Operations take unit and have natural replies.
    A member may return a sibling's result or continue after the call. -/
namespace Fresh.Effect.ScriptRows.RecursiveMember
open MethodRecursion

abbrev Input := Int × Int

inductive Expr where
  | field
  | arg
  | lit (x : Int)
  | add (a b : Expr)
  | sub (a b : Expr)
  | ifZero (test yes no : Expr)
  | send (op : Key)
  | member (j : Nat) (key : Expr)

structure Member where
  declared : List Key
  body : Expr

abbrev Table := List Member
variable {n : Nat}

def Expr.check (p : Table) (allowed : List Key) : Expr → Bool
  | .field | .arg | .lit _ => true
  | .add a b | .sub a b => a.check p allowed && b.check p allowed
  | .ifZero t a b => t.check p allowed && a.check p allowed && b.check p allowed
  | .send op => decide (op ∈ allowed)
  | .member j key => key.check p allowed && match p[j]? with
    | none => false
    | some m => m.declared.all fun k => decide (k ∈ allowed)

def valid (p : Table) := p.all fun m => m.body.check p m.declared

abbrev Cont (n : Nat) := Option (Int → Code n Input Int)

def finish (k : Cont n) (x : Int) : Code n Input Int :=
  match k with
  | none => .ret x
  | some f => f x

def Expr.lower (i : Input) (k : Cont n) : Expr → Code n Input Int
  | .field => finish k i.1
  | .arg => finish k i.2
  | .lit x => finish k x
  | .send op => .send (raw op) 0 (fun x => finish k x)
  | .member j key => key.lower i (some fun x => match k with
    | none => .jump j (i.1,x)
    | some f => .call j (i.1,x) f)
  | .ifZero t a b => t.lower i (some fun x => if x = 0 then a.lower i k else b.lower i k)
  | .add a b => a.lower i (some fun x => b.lower i (some fun y => finish k (x+y)))
  | .sub a b => a.lower i (some fun x => b.lower i (some fun y => finish k (x-y)))

def contract (p : Table) (j : Nat) : Contract n Input Int :=
  ⟨fun _ => p[j]?.isSome, fun _ => True,
    MethodBody.offers ((p[j]?.map Member.declared).getD [])⟩

def program (p : Table) (j : Nat) (i : Input) : Code n Input Int :=
  match p[j]? with
  | some m => m.body.lower i none
  | none => .ret 0

theorem lower_checked (p : Table) (j : Nat) (m : Member) (atJ : p[j]? = some m)
    (e : Expr) (i : Input) (k : Cont n) (ok : e.check p m.declared = true)
    (next : ∀ z, checks (contract p) (contract p j) (finish k z)) :
    checks (contract p) (contract p j) (e.lower i k) := by
  induction e generalizing k with
  | field | arg | lit => exact next _
  | send op =>
    refine ⟨⟨op,?_,rfl⟩,fun x => next x⟩
    simpa [contract,atJ] using (of_decide_eq_true ok : op ∈ m.declared)
  | add a b ia ib | sub a b ia ib =>
    rw [Expr.check,Bool.and_eq_true] at ok
    rw [Expr.lower]
    apply ia _ ok.1
    intro x
    apply ib _ ok.2
    exact fun _ => next _
  | ifZero t a b it ia ib =>
    simp only [Expr.check,Bool.and_eq_true] at ok
    rw [Expr.lower]
    apply it _ ok.1.1
    intro x
    simp only [finish]
    split
    · exact ia _ ok.1.2 next
    · exact ib _ ok.2 next
  | member l key ih =>
    rw [Expr.check,Bool.and_eq_true] at ok
    rw [Expr.lower]
    apply ih _ ok.1
    intro x
    cases h : p[l]? with
    | none => simp [h] at ok
    | some d =>
      have allows : ∀ k ∈ d.declared, k ∈ m.declared := by
        simpa [h,List.all_eq_true] using ok.2
      have sub : Index.Report.Sub (contract p l (n := n)).row (contract p j).row := by
        simp only [contract,h,atJ,Option.map_some,Option.getD_some]
        rintro _ ⟨z,hz,rfl⟩
        exact ⟨z,allows z hz,rfl⟩
      have input : (contract p l (n := n)).input (i.1,x) := by simp [contract,h]
      cases k with
      | none => exact ⟨input,sub,fun _ => id⟩
      | some f => exact ⟨input,sub,fun b _ => next b⟩

theorem checked (p : Table) (ok : valid p = true) :
    Checked (contract p (n := n)) (program p) := by
  intro j i live
  cases h : p[j]? with
  | none => simp [contract,h] at live
  | some m =>
    have mem : m ∈ p := List.mem_of_getElem? h
    simp only [program,h]
    exact lower_checked p j m h _ i none (List.all_eq_true.mp ok m mem) (fun _ => True.intro)

theorem safe (p : Table) (ok : valid p = true) (depth : Nat) :
    Conforms (contract p (n := n)) (run (program p) depth) :=
  MethodRecursion.sound (checked p ok) depth

/-- The call at zero sends one request. Every unfinished caller adds
    its own argument after the reply. -/
def sum (get : Key) : Table :=
  [⟨[get], .ifZero (.sub .arg (.lit 0)) (.send get)
    (.add (.member 0 (.sub .arg (.lit 1))) .arg)⟩]

def triangular : Nat → Int
  | 0 => 0
  | m+1 => triangular m + (m+1 : Nat)

theorem sum_trace (get : Key) (r : Int) (m fuel : Nat) (enough : m < fuel) :
    run (program (sum get)) fuel 0 (r,m) =
      (Trace.ask (raw get) 0 (fun x => .ret (some ((x : Int) + triangular m))) :
        Trace n (Option Int)) := by
  induction m generalizing fuel with
  | zero =>
    cases fuel with
    | zero => contradiction
    | succ f => simp [run,program,sum,Expr.lower,finish,execute,triangular]
  | succ m ih =>
    cases fuel with
    | zero => contradiction
    | succ f =>
      have smaller := ih f (Nat.lt_of_succ_lt_succ enough)
      rw [run]
      simp only [program,sum,List.getElem?_cons_zero,Expr.lower,finish,Int.sub_zero,
        Int.natCast_succ,Int.add_sub_cancel]
      have nz : (m.succ : Int) ≠ 0 := fun h => Nat.succ_ne_zero m (Int.ofNat.inj h)
      simp only [← Int.natCast_succ,nz,↓reduceIte]
      unfold sum at smaller
      rw [execute,smaller]
      simp [Trace.bind,execute,triangular,Int.add_assoc]

/-- A shallow arm invokes the same suffix twice. Do not reinstall the
    arm in either copy. None propagates an incomplete observation. -/
def replay (get : Key) (a b : Nat) (t : Trace n (Option Int)) :=
  t.handle (raw get) (fun _ => true) .ret fun _ k =>
    (k a).bind fun x => (k b).bind fun y => .ret (do return (← x) + (← y))

theorem sum_replay (get : Key) (r : Int) (m fuel a b : Nat) (enough : m < fuel) :
    replay get a b (run (program (sum get)) fuel 0 (r,m) (n := n)) =
      .ret (some (((a : Int) + triangular m) + (b + triangular m))) := by
  rw [sum_trace get r m fuel enough]
  simp [replay,Trace.handle,Trace.bind]

/-- The same call across a boundary that hides get. This inner arm
    forwards the request and still receives the result on resumption. -/
theorem sum_forward (get : Key) (r : Int) (m fuel a b : Nat) (enough : m < fuel)
    (site : Fin n) (mask : Permission) (hidden : mask.allows get = false) :
    let q := enter root site mask
    replay get a b ((run (program (sum get)) fuel 0 (r,m)).map root q id) =
      .ask (move root q (raw get)) 0 (fun x => .ret (some ((x : Int) + triangular m))) := by
  have miss : move root (enter root site mask) (raw get) ≠ raw get :=
    denied _ _ _ _ hidden rfl _
  rw [sum_trace get r m fuel enough]
  simp [replay,Trace.map,Trace.handle,miss]

end Fresh.Effect.ScriptRows.RecursiveMember
