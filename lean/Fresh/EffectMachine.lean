import Fresh.EffectCasePrincipal

/-! First-order instructions for resolved cases and shallow handlers.
    Marks are concrete. No permission, zone function or host-language
    continuation is present in the output. A saved stack is innermost last. -/
namespace Fresh.Effect.Branch.Machine

mutual
  inductive Instr (n : Nat) where
    | lit (v : Value)
    | read (i : Nat)
    | seq (x y : Instr n)
    | tag (name : String) (x : Instr n)
    | zero (x : Instr n)
    | send (o : Mark n) (x : Nat)
    | resume (slot reply : Nat)
    | resumeVar (slot index : Nat)
    | cases (x : Instr n) (arms : Table n)
    | install (x : Instr n) (ops values : Table n)

  inductive Table (n : Nat) where
    | nil
    | cons (target : Option (Mark n)) (pat : Pat) (body : Instr n)
        (guard : Option (Instr n)) (rest : Table n)
end

structure Scope (α : Type) where
  vars : List Value := []
  saved : List (List α) := []

def Scope.put (s : Scope α) (v : Value) := {s with vars := v :: s.vars}
def Scope.push (s : Scope α) (k : List α) := {s with saved := k :: s.saved}

inductive Subject (n : Nat) (α : Type) where
  | value (v : Value)
  | request (o : Mark n) (x : Nat) (forward : List α)

inductive Frame (n : Nat) where
  | seq (body : Instr n) (s : Scope (Frame n))
  | tag (name : String)
  | zero
  | cases (arms : Table n) (s : Scope (Frame n))
  | handler (ops values : Table n) (s : Scope (Frame n))
  | check (body : Instr n) (v : Value) (rest : Table n)
      (subj : Subject n (Frame n)) (s : Scope (Frame n))

abbrev Stack (n : Nat) := List (Frame n)
abbrev Locals (n : Nat) := Scope (Frame n)
abbrev Input (n : Nat) := Subject n (Frame n)

inductive Cmd (n : Nat) where
  | eval (code : Instr n) (s : Locals n)
  | ret (v : Option Value)
  | ask (o : Mark n) (x : Nat) (rev : Stack n)
  | scan (arms : Table n) (subj : Input n) (s : Locals n)

abbrev State (n : Nat) := Cmd n × Stack n
variable {n : Nat}

def more (q : State n) (tail : Stack n) : State n := (q.1,q.2 ++ tail)

def reply (rev : Stack n) (i : Nat) : State n :=
  (.ret (some (.int i)),rev.reverse)

def enterCode (s : Locals n) : Instr n → State n
  | .lit v => (.ret (some v),[])
  | .read i => (.ret s.vars[i]?,[])
  | .seq x y => (.eval x s,[.seq y s])
  | .tag k x => (.eval x s,[.tag k])
  | .zero x => (.eval x s,[.zero])
  | .send o x => (.ask o x [],[])
  | .resume j v => match s.saved[j]? with
    | none => (.ret none,[])
    | some r => reply r v
  | .resumeVar j i => match s.vars[i]?, s.saved[j]? with
    | some (.int v), some r => reply r v
    | _, _ => (.ret none,[])
  | .cases x a => (.eval x s,[.cases a s])
  | .install x a b => (.eval x s,[.handler a b s])

def returning (v : Option Value) : Frame n → State n
  | .seq b s => match v with
    | some x => (.eval b (s.put x),[])
    | none => (.ret none,[])
  | .tag k => (.ret (v.map (.tag k)),[])
  | .zero => match v with
    | some (.int i) => (.ret (some (.bit (i == 0))),[])
    | _ => (.ret none,[])
  | .cases arms s => match v with
    | some x => (.scan arms (.value x) s,[])
    | none => (.ret none,[])
  | .handler _ vals s => match v, vals with
    | none, _ => (.ret none,[])
    | _, .nil => (.ret v,[])
    | some x, _ => (.scan vals (.value x) s,[])
  | .check body x tail subj s => match v with
    | some (.bit true) => (.eval body (s.put x),[])
    | some (.bit false) => (.scan tail subj s,[])
    | _ => (.ret none,[])

/-- The arm gets the segment strictly inside the delimiter. A miss
    saves that same segment plus the skipped delimiter, even when
    the miss comes from a guard that has itself suspended. -/
def raising (o : Mark n) (x : Nat) (rev : Stack n) (f : Frame n) : State n :=
  match f with
  | .handler ops _ s => (.scan ops (.request o x (f :: rev)) (s.push rev),[])
  | _ => (.ask o x (f :: rev),[])

def Subject.key : Subject n α → Option (Mark n)
  | .request o .. => some o
  | .value _ => none

def Subject.data : Subject n α → Value
  | .request _ x _ => payload x
  | .value v => v

def scan (subj : Input n) (s : Locals n) : Table n → State n
  | .nil => match subj with
    | .value _ => (.ret none,[])
    | .request o x rev => (.ask o x rev,[])
  | .cons key p b g tail =>
    let retry : State n := (.scan tail subj s,[])
    if subj.key = key then
      match p.pick subj.data with
      | none => retry
      | some v => match g with
        | none => (.eval b (s.put v),[])
        | some test => (.eval test (s.put v),[.check b v tail subj s])
    else retry

def step : State n → Option (State n)
  | (.eval code s,ks) => some (more (enterCode s code) ks)
  | (.scan rows x s,ks) => some (more (scan x s rows) ks)
  | (.ret v,f :: ks) => some (more (returning v f) ks)
  | (.ask o x rev,f :: ks) => some (more (raising o x rev f) ks)
  | _ => none

def run : Nat → State n → Option (Cmd n)
  | 0, _ => none
  | fuel+1, q => match step q with
    | none => some q.1
    | some q' => run fuel q'

end Fresh.Effect.Branch.Machine
