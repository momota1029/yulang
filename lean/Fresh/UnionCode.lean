import Fresh.UnionSafe

/-! Structured stack code. Branches share the continuation. A block
    ending in stop never executes it. No solver or centers at runtime. -/
namespace Fresh.Interval.UnionFlow

theorem never_join {α} (a : Ty α) : join never a = a := by funext k; simp [join,never]
theorem never_str : join never (atom .str) = atom .str := never_join _
theorem str_never : join (atom .str) never = atom .str := join_never _
theorem never_never : join (never (α := Base)) never = never := never_join _

inductive Code where
  | ret
  | push (v : Value) (k : Code)
  | action (p : Option Payload) (k : Code)
  | load (i : Nat) (k : Code)
  | save (i : Nat) (body k : Code)
  | call (i : Nat) (k : Code)
  | op (op : Op) (k : Code)
  | test (yes no k : Code)
  | index (r : ListSpan) (k : Code)
  | cast (c : Cast) (k : Code)
  | display (k : Code)
  | stop
  deriving Repr

def emit : Expr → Code → Code
  | .lit _ v,k => .push v k
  | .action _ x,k => .action x.emit k
  | .read x,k => .load x k
  | .bind x a b,k => emit a (.save x (emit b .ret) k)
  | .call _ i a,k => emit a (.call i k)
  | .binary _ op a b,k => emit a (emit b (.op op k))
  | .branch _ c a b,k => emit c (.test (emit a .ret) (emit b .ret) k)
  | .index _ r a,k => emit a (.index r k)
  | .display _ a,k => emit a (.display k)
  | .ascribe _ ks a,k => emit a (.cast (castTo ks) k)
  | .cover _ _ a,k => emit a k
  | .abort _ a,_ => emit a .stop

def exec (f : Runner) (s : Store) : Code → List Value → Outcome
  | .ret,[v] => .ok v
  | .push v k,vs => exec f s k (v::vs)
  | .action p k,vs => ((p.map Payload.execute).getD .stuck).bind fun v => exec f s k (v::vs)
  | .load i k,vs => exec f s k (s i::vs)
  | .save i b k,v::vs => (exec f (put s i v) b []).bind fun w => exec f s k (w::vs)
  | .call i k,v::vs => (f i v).bind fun w => exec f s k (w::vs)
  | .op op k,w::v::vs => (binary op v w).bind fun u => exec f s k (u::vs)
  | .test a b k,v::vs => (choose v (fun _ => exec f s a []) (fun _ => exec f s b [])).bind
      fun w => exec f s k (w::vs)
  | .index r k,v::vs => (r.read s v).bind fun w => exec f s k (w::vs)
  | .cast c k,v::vs => exec f s k (c.run v::vs)
  | .display k,v::vs => exec f s k (.text (showValue v)::vs)
  | .stop,v::_ => stop v
  | _,_ => .stuck

theorem bind_assoc (x : Outcome) f g : (x.bind f).bind g = x.bind (fun v => (f v).bind g) := by
  cases x <;> rfl

theorem bind_ok (x : Outcome) : x.bind Outcome.ok = x := by cases x <;> rfl

theorem stop_no_return (v k) : (stop v).bind k = stop v := by cases v <;> rfl

theorem emitted (f s e k vs) :
    exec f s (emit e k) vs = (eval f s e).bind fun w => exec f s k (w::vs) := by
  induction e generalizing s k vs with
  | lit | read => rfl
  | action _ x =>
    simp only [emit,exec,eval,Action.eval,show Payload.execute = Payload.reference from
      funext Payload.execution]
  | call _ _ _ ih => rw [emit,ih,eval,bind_assoc]; rfl
  | binary _ _ _ _ ia ib => simp only [emit,ia,ib,eval,bind_assoc]; rfl
  | bind _ _ _ ia ib =>
    simp only [emit,ia,exec,ib,eval,bind_assoc,bind_ok]
  | branch _ _ _ _ ic ia ib =>
    simp only [emit,ic,exec,ia,ib,eval,bind_assoc,bind_ok]
  | cover _ _ _ ih => exact ih ..
  | ascribe _ _ _ ih | index _ _ _ ih | display _ _ ih => rw [emit,ih,eval,bind_assoc]; rfl
  | abort _ _ ih => simp only [emit,ih,eval,bind_assoc,exec,stop_no_return]

def drive (code : Nat → Code) : Nat → Runner
  | 0 => fun _ _ => .timeout
  | n+1 => fun i v => exec (drive code n) (fun _ => v) (code i) []

def lower (d : Defs) := fun i => emit (d i).body .ret

theorem execute (d n) : drive (lower d) n = run d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i v
    rw [drive,ih,run]
    dsimp only [lower]
    rw [emitted]
    exact bind_ok _

structure Program where
  code : Nat → Code
  returns : Base → Bool

def compile (d gs i a) := (output d gs i a).map (Program.mk (lower d))

theorem compiled (d gs i a) : (∃ p, compile d gs i a = some p) ↔
    Typable d (read empty) gs ∧ ∃ r, interface d (read empty) gs i (atom a) r := by
  rw [← complete,compile]
  simp only [Option.map_eq_some_iff]
  exact ⟨fun ⟨_,t,h,_⟩ => ⟨t,h⟩,fun ⟨t,h⟩ => ⟨_,t,h,rfl⟩⟩

theorem correct {d gs i a p} (h : compile d gs i a = some p) (n) (v : Value)
    (arg : v.kind = a) :
    drive p.code n i v = run d n i v ∧ (drive p.code n i v).Safe (fun k => p.returns k) := by
  obtain ⟨ty,ok,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [execute]
  exact ⟨rfl,safe ok n v arg⟩

end Fresh.Interval.UnionFlow
