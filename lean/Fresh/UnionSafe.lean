import Fresh.UnionGroup
import Fresh.UnionIndex

/-! A fatal message terminates the whole computation. It is neither
    an ordinary string result nor a request with a resumption. -/
namespace Fresh.Interval.UnionFlow

theorem next_safe {x : Outcome} {a b} {k : Value → Outcome}
    (h : x.Safe a) (step : ∀ v, a v.kind → (k v).Safe b) : (x.bind k).Safe b := by
  cases x with
  | ok v => exact step v h
  | _ => exact h

theorem widen {x : Outcome} {a b} (h : x.Safe a) (sub : Sub a b) : x.Safe b := by
  cases x with
  | ok v => exact sub v.kind h
  | _ => exact h

def binary : Op → Value → Value → Outcome
  | .add,.num i,.num j => .ok (.num (i+j))
  | .sub,.num i,.num j => .ok (.num (i-j))
  | .mul,.num i,.num j => .ok (.num (i*j))
  | .div,.num i,.num j => ratResult (Number.divide i j)
  | .rational op,a,b =>
    match (Cast.mk false true).run a,(Cast.mk false true).run b with
    | .rat x,.rat y => ratOp op x y
    | _,_ => .stuck
  | .real op,a,b =>
    match (Cast.mk true false).run a,(Cast.mk true false).run b with
    | .float x,.float y => floatOp op x y
    | _,_ => .stuck
  | .eq,.num i,.num j => .ok (.bit (decide (i = j)))
  | .less,.num i,.num j => .ok (.bit (decide (i < j)))
  | .greater,.num i,.num j => .ok (.bit (decide (j < i)))
  | .append,.text i,.text j => .ok (.text (i ++ j))
  | _,_,_ => .stuck

def showValue : Value → String
  | .num n => toString n
  | .bit b => toString b
  | .text t => t
  | .rat q => toString q.num ++ "/" ++ toString q.den
  | .float f => Number.showFloat f

def stop : Value → Outcome
  | .text t => .abort t
  | _ => .stuck

def choose (v : Value) (yes no : Unit → Outcome) : Outcome :=
  match v with
  | .bit true => yes ()
  | .bit false => no ()
  | _ => .stuck

abbrev Store := Nat → Value
abbrev Runner := Nat → Value → Outcome

def put (s : Store) (x : Nat) (v : Value) : Store := fun y => if y = x then v else s y

def eval (f : Runner) (s : Store) : Expr → Outcome
  | .lit _ v => .ok v
  | .action _ x => x.eval
  | .read x => .ok (s x)
  | .bind x a b => (eval f s a).bind fun v => eval f (put s x v) b
  | .call _ i a => (eval f s a).bind (f i)
  | .binary _ op a b => (eval f s a).bind fun v => (eval f s b).bind (binary op v)
  | .branch _ c a b => (eval f s c).bind fun v =>
    choose v (fun _ => eval f s a) (fun _ => eval f s b)
  | .index _ r a => (eval f s a).bind (r.read s)
  | .display _ a => (eval f s a).bind fun v => .ok (.text (showValue v))
  | .ascribe _ ks a => (eval f s a).bind fun v => .ok ((castTo ks).run v)
  | .cover _ _ a => eval f s a
  | .abort _ a => (eval f s a).bind stop

def run (d : Defs) : Nat → Runner
  | 0 => fun _ _ => .timeout
  | depth+1 => fun i v => eval (run d depth) (fun _ => v) (d i).body

def Implements (f : Runner) (r : Accept) :=
  ∀ i a b, r i a b → ∀ v : Value, a v.kind → (f i v).Safe b

theorem binary_safe {a b : Value} {op : Op} {t : Ty Base}
    (ha : a.kind.below op.input) (hb : b.kind.below op.input) (m : t op.output) :
    (binary op a b).Safe t := by
  have rs (o x y) (h : t (Op.rational o).output) : (ratOp o x y).Safe t := by
    cases o <;> first | exact h | exact rat_safe _ h
  have fs (o x y) (h : t (Op.real o).output) : (floatOp o x y).Safe t := by
    cases o <;> exact h
  cases op with
  | rational o =>
    cases a <;> cases b <;> first | contradiction | apply rs o _ _ m
  | real o =>
    cases a <;> cases b <;> first | contradiction | apply fs o _ _ m
  | _ => cases a <;> cases b <;> first | exact m | contradiction | exact rat_safe _ m

theorem eval_safe {f r} (impl : Implements f r) {t ns e} (ty : Typed r t ns e)
    {s : Store} (env : ∀ i ∈ ns, t i (s i).kind) :
    (eval f s e).Safe (t e.slot) := by
  induction e generalizing ns s with
  | lit => exact ty
  | action => exact widen (Action.safe ty) fun _ h => h.2
  | read i => exact env i ty
  | bind i a b ia ib =>
    obtain ⟨u,bound,w⟩ := ty
    exact next_safe (ia u env) fun v h => ib w (by
      intro j m
      by_cases eq : j = i
      · subst j; simpa [put] using bound v.kind h
      · simpa [put,eq] using env j ((List.mem_cons.mp m).resolve_left eq))
  | call x i a ih =>
    obtain ⟨u,c⟩ := ty
    exact next_safe (ih u env) (impl _ _ _ c)
  | binary x op a b ia ib =>
    obtain ⟨u,v,l,r,m⟩ := ty
    exact next_safe (ia u env) fun a ha => next_safe (ib v env) fun b hb =>
      binary_safe (l _ ha) (r _ hb) m
  | branch x c a b ic ia ib =>
    obtain ⟨u,v,l,r,bound⟩ := ty
    apply next_safe (ic u env)
    intro w h
    have yes := widen (ia l env) ((join_eq ..).mp bound).1
    have no := widen (ib r env) ((join_eq ..).mp bound).2
    have eq := v _ h
    cases w with
    | bit k => cases k <;> assumption
    | _ => contradiction
  | index x r a ih =>
    obtain ⟨u,idx,slots⟩ := ty
    exact next_safe (ih u env) fun v hv => ListSpan.safe
      (fun j m => (slots j m).2 _ (env j (slots j m).1)) (idx _ hv)
  | display x a ih => exact next_safe (ih ty.1 env) fun _ _ => ty.2
  | ascribe _ ks _ ih =>
    apply next_safe (ih ty.1 env)
    intro v hit
    change t _ ((castTo ks).run v).kind
    rw [Cast.kind]
    exact ty.2.2 _ ((cast_exact ..).mp (ty.2.1 _ hit))
  | cover _ _ _ ih => exact widen (ih ty.1 env) ty.2.1
  | abort x a ih =>
    apply next_safe (ih ty.1 env)
    intro w h
    have eq := ty.2.1 _ h
    cases w <;> first | trivial | contradiction

theorem preserves (d ids prev) (base : ∀ n, Implements (run d n) prev)
    (n) : Implements (run d n) (extend d ids prev) := by
  induction n with
  | zero => intro _ _ _ _ _ _; trivial
  | succ n ih =>
    intro i a b accepted v arg
    rw [extend] at accepted
    split at accepted
    next m =>
      obtain ⟨s,ok,input,output⟩ := accepted
      have calls : Implements (run d n) (localUse d ids prev s) := by
        intro j u w h
        rw [localUse] at h
        split at h
        next mem => exact ih j u w (by rw [extend,ite_eq_left mem]; exact ⟨s,ok,h⟩)
        exact base n j u w h
      rw [run]
      exact widen (eval_safe calls (ok _ m) (by simpa using input _ arg)) output
    exact base _ _ _ _ accepted v arg

theorem implements (d prev gs) (old : ∀ n, Implements (run d n) prev) :
    ∀ n, Implements (run d n) (interface d prev gs) := by
  induction gs generalizing prev with
  | nil => exact old
  | cons ids rest ih => exact ih _ (preserves _ _ _ old)

theorem safe {d gs i a out} (h : output d gs i a = some out) (depth) (v : Value)
    (arg : v.kind = a) : (run d depth i v).Safe (fun k => out k = true) := by
  have initial (n) : Implements (run d n) (read empty) := by simp [Implements,read,empty]
  have ok := (result d gs i a (fun k => out k = true)).mp ⟨out,h,fun _ => id⟩
  exact implements d _ gs initial depth i _ _ ok.2 v arg

theorem never_returns {d gs i a} (h : output d gs i a = some (fun _ => false)) (depth)
    (v : Value) (arg : v.kind = a) :
    run d depth i v = .timeout ∨ ∃ msg, run d depth i v = .abort msg := by
  have post := safe h depth v arg
  cases e : run d depth i v <;> simp [e,Outcome.Safe] at post ⊢

end Fresh.Interval.UnionFlow
