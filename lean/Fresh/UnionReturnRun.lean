import Fresh.UnionReturnInfer

/-! Strict evaluation. A bound value retains its constructor; looking
    it up, including from multiple case sites, cannot replay its producer. -/
namespace Fresh.Interval.UnionFlow.Returns

inductive Datum where
  | scalar (v : Value)
  | tagged (owner tag : Nat) (v : Value)
  deriving Repr, DecidableEq

inductive Result where
  | ok (v : Datum)
  | abort (message : String)
  | timeout
  | stuck
  deriving Repr, DecidableEq

def Result.bind (x : Result) (k : Datum → Result) :=
  match x with
  | .ok v => k v
  | other => other

def Result.unbox : Result → Outcome
  | .ok (.scalar v) => .ok v
  | .ok (.tagged ..) | .stuck => .stuck
  | .timeout => .timeout
  | .abort msg => .abort msg

def next (x : Outcome) (k : Value → Result) : Result :=
  match x with
  | .ok v => k v
  | .stuck => .stuck
  | .timeout => .timeout
  | .abort msg => .abort msg

def Matches (ds : Catalog) (k : Kind) (r : Row) : Datum → Prop
  | .scalar v => k = .scalar ∧ r 0 v.kind
  | .tagged o tag v => k = .named o ∧ ∃ j, (ds o).field tag = some j ∧ r j v.kind

def Result.Safe (ds : Catalog) (k : Kind) (r : Row) : Result → Prop
  | .ok v => Matches ds k r v
  | .timeout | .abort _ => True
  | .stuck => False

theorem next_ok {x : Outcome} {t ds k r f} (ok : x.Safe t)
    (h : ∀ v : Value, t v.kind → (f v : Result).Safe ds k r) :
    (next x f).Safe ds k r := by cases x <;> first | exact h _ ok | exact ok

theorem bind_ok {x : Result} {ds k r l u f} (ok : x.Safe ds k r)
    (h : ∀ v, Matches ds k r v → (f v : Result).Safe ds l u) :
    (x.bind f).Safe ds l u := by cases x <;> first | exact h _ ok | exact ok

theorem wider {x : Result} {ds k r l u} (ok : x.Safe ds k r)
    (eq : k = l) (h : ∀ j ∈ ports ds l, Sub (r j) (u j)) : x.Safe ds l u := by
  subst l
  cases x with
  | ok v =>
    cases v with
    | scalar v => exact ⟨ok.1,h 0 (zero_mem ..) _ ok.2⟩
    | tagged o tag v =>
      obtain ⟨e,j,field,m⟩ := ok
      exact ⟨e,j,field,h j (e.symm ▸ field_mem field) _ m⟩
  | _ => exact ok

abbrev Memory := Place → Datum
abbrev Exec := Nat → Value → Result

def scalarsOf (f : Exec) : Runner := fun i v => (f i v).unbox

def projectStore (s : Memory) : Store := fun i =>
  match s (.scalar i) with
  | .scalar v => v
  | _ => .bit false

def store (s : Memory) (x : Place) (v : Datum) : Memory := fun y => if y = x then v else s y

def dispatch (f : Exec) (o : Nat) (fs : Array Nat) : Datum → Result
  | .tagged l t v => if l = o then
    match fs[t]? with
    | some i => f i v
    | none => .stuck
    else .stuck
  | _ => .stuck

def test (a b : Unit → Result) : Value → Result
  | .bit true => a ()
  | .bit false => b ()
  | _ => .stuck

def die : Value → Result
  | .text msg => .abort msg
  | _ => .stuck

def expr (f : Exec) (s : Memory) := eval (scalarsOf f) (projectStore s)

def evaluate (f : Exec) (s : Memory) : Term → Result
  | .scalar e => next (expr f s e) fun v => .ok (.scalar v)
  | .read x => .ok (s x)
  | .bind a b => (evaluate f s a).bind fun v => evaluate f (store s a.place v) b
  | .make _ o k none => .ok (.tagged o k (.bit false))
  | .make _ o k (some e) => next (expr f s e) fun v => .ok (.tagged o k v)
  | .branch _ c a b => next (expr f s c) (test (fun _ => evaluate f s a) (fun _ => evaluate f s b))
  | .jump _ i e => next (expr f s e) (f i)
  | .cases _ o fs a _ => (evaluate f s a).bind (dispatch f o fs)
  | .absurd _ a => evaluate f s a
  | .abort _ e => next (expr f s e) die

def run (d : Defs) : Nat → Exec
  | 0 => fun _ _ => .timeout
  | n+1 => fun i v => evaluate (run d n) (fun _ => .scalar v) (d i).body

def Implements (ds : Catalog) (f : Exec) (r : Rel) :=
  ∀ i k a u, r i k a u → ∀ v : Value, a v.kind → (f i v).Safe ds k u

def Scoped (ds : Catalog) (t : Env Base) (ns : List Place) (s : Memory) :=
  ∀ x ∈ ns, Matches ds x.kind (x.row t) (s x)

theorem expr_ok {ds f r} (impl : Implements ds f r) {t ns s} (env : Scoped ds t ns s)
    {e} (ty : Typed (scalars r) t (names ns) e) : (expr f s e).Safe (t e.slot) := by
  apply eval_safe (r := scalars r) _ ty
  · intro i mem
    obtain ⟨⟨k,j⟩,m,h⟩ := List.mem_filterMap.mp mem
    cases k <;> simp at h
    subst i
    have ok := env _ m
    simp only [projectStore,Place.scalar]
    cases eq : s ⟨.scalar,j⟩ <;> simp [eq,Matches,Place.row,Place.atPort] at ok
    exact ok
  · intro i a b h v m
    have ok := impl i .scalar a (fun _ => b) h v m
    unfold scalarsOf
    generalize f i v = x at *
    cases x with
    | ok w => cases w <;> simp [Result.Safe,Matches] at ok <;> exact ok
    | _ => exact ok

theorem never_ok {x : Result} {ds r} (ok : x.Safe ds .scalar r)
    (empty : r 0 = never) (k u) : x.Safe ds k u := by
  cases x with
  | ok v =>
    cases v with
    | scalar => exact False.elim (by have h := ok.2; rw [empty] at h; exact h)
    | tagged => exact False.elim (by cases ok.1)
  | _ => exact ok

theorem dispatch_ok {ds f r} (impl : Implements ds f r) {t z}
    (ty : Site.Check z ds r t) {v} (ok : Matches ds z.input.kind (z.input.row t) v) :
    (dispatch f z.owner z.arms v).Safe ds z.out.kind (z.out.row t) := by
  rw [ty.1] at ok
  cases v with
  | scalar => simp [Matches] at ok
  | tagged o tag w =>
    obtain ⟨eq,j,m,a⟩ := ok
    cases eq
    have lt : tag < (ds z.owner).fields.size := by
      have h := (Option.filter_eq_some_iff.mp m).1
      obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp h
      exact lt
    obtain ⟨l,i,field,arm,_,call⟩ := ty.2.2 tag lt
    rw [m] at field
    cases field
    simp only [dispatch,↓reduceIte,arm]
    split at call
    · exact never_ok (impl i .scalar _ (fun _ => never) call w a) rfl _ _
    · exact impl _ _ _ _ call w a

theorem evaluate_ok {ds f r} (impl : Implements ds f r) {t ns e}
    (ty : Term.Check ds r t ns e) {s} (env : Scoped ds t ns s) :
    (evaluate f s e).Safe ds e.place.kind (e.place.row t) := by
  induction e generalizing ns s with
  | scalar e => exact next_ok (expr_ok impl env ty) fun v m => ⟨rfl,m⟩
  | read => exact env _ ty
  | bind a b ia ib =>
    apply bind_ok (ia ty.1 env)
    intro v ok
    apply ib ty.2
    intro y m
    unfold store
    split
    next eq => subst y; exact ok
    next ne => exact env _ ((List.mem_cons.mp m).resolve_left ne)
  | make x o k a =>
    cases a with
    | none => exact ⟨rfl,0,ty.1,ty.2⟩
    | some e =>
      obtain ⟨typed,j,field,_,sub⟩ := ty
      exact next_ok (expr_ok impl env typed) fun v m => ⟨rfl,j,field,sub _ m⟩
  | branch x c a b ia ib =>
    obtain ⟨ct,sub,at',bt,⟨ae,as⟩,be,bs⟩ := ty
    apply next_ok (expr_ok impl env ct)
    intro v m
    have eq := sub _ m
    cases v with
    | bit u => cases u
               · exact wider (ib bt env) be bs
               · exact wider (ia at' env) ae as
    | _ => contradiction
  | jump => exact next_ok (expr_ok impl env ty.1) (impl _ _ _ _ ty.2)
  | absurd _ a ia =>
    have h := ia ty.1 env
    rw [ty.2.1] at h
    exact never_ok h ty.2.2 _ _
  | cases _ _ _ _ _ ia => exact bind_ok (ia ty.1 env) fun _ h => dispatch_ok impl ty.2 h
  | abort =>
    apply next_ok (expr_ok impl env ty.1)
    intro v m
    have eq := ty.2 _ m
    cases v <;> first | trivial | contradiction

theorem preserves (ds d ids prev) (base : ∀ n, Implements ds (run d n) prev)
    (n) : Implements ds (run d n) (extend ds d ids prev) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _; trivial
  | succ n ih =>
    intro i k a r accepted v arg
    rw [extend] at accepted
    split at accepted
    next m =>
      obtain ⟨s,ok,eq,input,output⟩ := accepted
      have calls : Implements ds (run d n) (localUse ds d ids prev s) := by
        intro j l u w h
        rw [localUse] at h
        split at h
        next mem => exact ih j l u w (by rw [extend,ite_eq_left mem]; exact ⟨s,ok,h⟩)
        exact base n j l u w h
      rw [run]
      apply wider (evaluate_ok calls (ok.1 _ m) _) eq output
      intro x hx
      cases List.mem_singleton.mp hx
      exact ⟨rfl,input _ arg⟩
    exact base _ _ _ _ _ accepted v arg

theorem implements (ds d prev gs) (old : ∀ n, Implements ds (run d n) prev) :
    ∀ n, Implements ds (run d n) (interface ds d prev gs) := by
  induction gs generalizing prev with
  | nil => exact old
  | cons ids rest ih => exact ih _ (preserves _ _ _ _ old)

end Fresh.Interval.UnionFlow.Returns
