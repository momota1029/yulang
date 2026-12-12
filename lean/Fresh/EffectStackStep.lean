import Fresh.EffectStackState

/-! Executable segmented machine. Only a descriptor moves into a
    saved continuation. A guard stores the original request, including
    the skipped delimiter, separately from the handler's own resumption. -/
namespace Fresh.Effect.Branch.Machine.Seg
variable {n : Nat}
abbrev Active (n : Nat) := Deck (Layer n)

def resume (d : Active n) (r : Segment n) (i : Nat) : Config n :=
  (.ret (some (.int i)),d.restore r)

def beginCode (d : Active n) (s : Local n) : Instr n → Config n
  | .lit v => (.ret (some v),d)
  | .read i => (.ret s.vars[i]?,d)
  | .seq x y => (.eval x s,d.push (.seq y s))
  | .tag k x => (.eval x s,d.push (.tag k))
  | .zero x => (.eval x s,d.push .zero)
  | .send o x => (.ask o x [],d)
  | .resume j v => match s.slots[j]? with
    | none => (.ret none,d)
    | some r => resume d r v
  | .resumeVar j i => match s.vars[i]?, s.slots[j]? with
    | some (.int v), some r => resume d r v
    | _, _ => (.ret none,d)
  | .cases x a => (.eval x s,d.push (.cases a s))
  | .install x a b => (.eval x s,d.push (.handler a b s))

def returned (v : Option Value) : Layer n → Control n
  | .seq b s => match v with
    | some x => .eval b (s.put x)
    | none => .ret none
  | .tag k => .ret (v.map (.tag k))
  | .zero => match v with
    | some (.int i) => .ret (some (.bit (i == 0)))
    | _ => .ret none
  | .cases arms s => match v with
    | some x => .scan arms (.value x) s
    | none => .ret none
  | .handler _ vals s => match v, vals with
    | none, _ => .ret none
    | _, .nil => .ret v
    | some x, _ => .scan vals (.value x) s
  | .check body x tail subj s => match v with
    | some (.bit true) => .eval body (s.put x)
    | some (.bit false) => .scan tail subj s
    | _ => .ret none

def raised (o : Mark n) (x : Nat) (r : Segment n) (w : Window (Layer n)) :
    Layer n → Control n
  | .handler ops _ s => .scan ops (.request o x (w :: r)) (s.push r)
  | _ => .ask o x (w :: r)

def Packet.key : Packet n α → Option (Mark n)
  | .request o .. => some o
  | .value _ => none

def Packet.data : Packet n α → Value
  | .request _ x _ => payload x
  | .value v => v

def inspect (d : Active n) (subj : Event n) (s : Local n) : Table n → Config n
  | .nil => match subj with
    | .value _ => (.ret none,d)
    | .request o x r => (.ask o x r,d)
  | .cons key p b g tail =>
    let retry : Config n := (.scan tail subj s,d)
    if subj.key = key then
      match p.pick subj.data with
      | none => retry
      | some v => match g with
        | none => (.eval b (s.put v),d)
        | some test => (.eval test (s.put v),d.push (.check b v tail subj s))
    else retry

def tick : Config n → Option (Config n)
  | (.eval code s,d) => some (beginCode d s code)
  | (.scan rows x s,d) => some (inspect d x s rows)
  | (.ret v,d) => d.pop.map fun (f,t) => (returned v f,t)
  | (.ask o x r,d) => d.take.map fun (f,w,t) => (raised o x r w f,t)

def start (p : Instr n) : Config n := (.eval p {},{})

def run : Nat → Config n → Option (Control n)
  | 0, _ => none
  | fuel+1, q => match tick q with
    | none => some q.1
    | some q' => run fuel q'

end Fresh.Effect.Branch.Machine.Seg
