import Fresh.UnionSpecialize

/-! Check the chosen address on every actual call. The invariant retains
    both the source assignment and the narrower result of specialization.
    In particular no address is used after a non-returning argument. -/
namespace Fresh.Interval.UnionFlow.Specialize

def Match (x y : Outcome) (t : Ty Base) := y = x ∧ x.Safe t

theorem Match.step {x y f g t u} (m : Match x y t)
    (k : ∀ v : Value, t v.kind → Match (f v) (g v) u) :
    Match (x.bind f) (y.bind g) u := by
  obtain ⟨rfl,h⟩ := m
  cases y with
  | ok v => exact k v h
  | timeout | abort => exact ⟨rfl,trivial⟩
  | stuck => contradiction

theorem Match.sub {x y t u} (m : Match x y t) (h : Sub t u) : Match x y u :=
  ⟨m.1,widen m.2 h⟩

def Both (u : Mask) (t : Ty Base) : Ty Base := fun k => den u k ∧ t k

def Fits (l : Locals) (t : Env Base) (ns : List Nat) (s : Store) :=
  ∀ j ∈ ns, Both (lookup l j) (t j) (s j).kind

theorem Fits.write {l t ns s} (h : Fits l t ns s) {i u} {v : Value}
    (valid : Both u (t i) v.kind) : Fits (l.write i u) t (i::ns) (put s i v) := by
  intro j mem
  by_cases eq : j = i
  · subst j; simpa [lookup,put] using valid
  · simpa [lookup,put,eq] using h j ((List.mem_cons.mp mem).resolve_left eq)

def Route (b : Bank) (src dst : Runner) (i : Nat) :=
  ∀ q, b i = some q → ∀ (v : Value) out, enter q v.kind = some out →
    Match (src i v) (dst (key i v.kind) v) (den out)

def Routes (b : Bank) (src dst : Runner) := ∀ i, Route b src dst i

def invoke (dst : Runner) : Runner := fun op v => dst (resolve op v.kind) v

theorem call_at {b src dst i} (routes : Route b src dst i)
    {u a t} (ok : read b i a t) (v : Value) (input : Both u a v.kind) :
    Match (src i v) (invoke dst (pick i u) v) (Both (apply b i u) t) := by
  obtain ⟨q,hit,hi,lo,copy⟩ := ok
  unfold invoke
  rw [selected input.1]
  have bound := hi _ input.2
  have actual := routes q hit v _ (by rw [enter,ite_eq_left bound])
  apply actual.sub
  intro k h
  simp only [den,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [Both,den,apply,hit,frozen,Bool.or_eq_true,Bool.and_eq_true]
  rcases h with h|⟨h,rfl⟩
  · exact ⟨.inl h,lo _ h⟩
  · exact ⟨.inr ⟨h,input.1⟩,copy h _ input.2⟩

theorem call {b src dst} (routes : Routes b src dst)
    {i u a t} (ok : read b i a t) (v : Value) (input : Both u a v.kind) :
    Match (src i v) (invoke dst (pick i u) v) (Both (apply b i u) t) := by
  exact call_at (routes i) ok v input

theorem simulation_at {b src dst}
    {use : Accept} (available : ∀ i a r, use i a r → read b i a r)
    {t ns e} (ty : Typed use t ns e)
    (routes : ∀ i ∈ e.targets, Route b src dst i) {l s} (env : Fits l t ns s) :
    Match (eval src s e) (eval (invoke dst) s (plan b l e).body)
      (Both (plan b l e).out (t e.slot)) := by
  induction e generalizing ns s l with
  | lit => exact ⟨rfl,by simp [Outcome.Safe,eval,Both,den,plan,singleton]; exact ty⟩
  | action => exact ⟨rfl,Action.safe ty⟩
  | read i => exact ⟨rfl,env i ty⟩
  | bind i a c ia ic =>
    obtain ⟨h,bound,body⟩ := ty
    obtain ⟨ra,rc⟩ := List.forall_mem_append.mp routes
    apply (ia h ra env).step
    intro v hit
    exact ic body rc (env.write ⟨hit.1,bound _ hit.2⟩)
  | call x i a ih =>
    exact (ih ty.1 (fun _ m => routes _ (.tail _ m)) env).step
      (call_at (routes i (.head _)) (available _ _ _ ty.2))
  | binary x op a c ia ic =>
    obtain ⟨ha,hc,left,right,m⟩ := ty
    obtain ⟨ra,rc⟩ := List.forall_mem_append.mp routes
    apply (ia ha ra env).step
    intro v lv
    apply (ic hc rc env).step
    intro w rw
    exact ⟨rfl,binary_safe (left _ lv.2) (right _ rw.2) ⟨decide_eq_true rfl,m⟩⟩
  | branch x test yes no it iy ino =>
    obtain ⟨hc,cond,hy,hn,sub⟩ := ty
    obtain ⟨ry,rn⟩ := List.forall_mem_append.mp routes
    obtain ⟨rt,ry⟩ := List.forall_mem_append.mp ry
    apply (it hc rt env).step
    intro v hit
    have bool := cond _ hit.2
    cases v with
    | bit flag =>
      cases flag
      · apply (ino hn rn env).sub
        intro k h
        exact ⟨by simpa only [plan,frozen,den,Bool.or_eq_true] using
          (Or.inr h.1 : den (plan b l yes).out k ∨ den (plan b l no).out k),sub _ (.inr h.2)⟩
      · apply (iy hy ry env).sub
        intro k h
        exact ⟨by simpa only [plan,frozen,den,Bool.or_eq_true] using
          (Or.inl h.1 : den (plan b l yes).out k ∨ den (plan b l no).out k),sub _ (.inl h.2)⟩
    | _ => contradiction
  | index x r a ih =>
    apply (ih ty.1 routes env).step
    intro v hit
    refine ⟨rfl,ListSpan.safe ?_ (ty.2.1 _ hit.2)⟩
    intro j m
    have e := env j (ty.2.2 j m).1
    exact ⟨(elements_exact ..).mpr ⟨j,m,e.1⟩,(ty.2.2 j m).2 _ e.2⟩
  | display x a ih =>
    apply (ih ty.1 routes env).step
    exact fun v _ => ⟨rfl,decide_eq_true rfl,ty.2⟩
  | ascribe x ks a ih =>
    apply (ih ty.1 routes env).step
    intro v hit
    refine ⟨rfl,?_⟩
    change Both (converted (castTo ks) (plan b l a).out) (t x) ((castTo ks).run v).kind
    rw [Cast.kind]
    exact ⟨(converted_iff ..).mpr ⟨v.kind,hit.1,rfl⟩,ty.2.2 _ ((cast_exact ..).mp (ty.2.1 _ hit.2))⟩
  | cover _ _ _ ih =>
    exact (ih ty.1 (List.forall_mem_append.mp routes).2 env).sub (fun k h => ⟨h.1,ty.2.1 k h.2⟩)
  | abort x a ih =>
    apply (ih ty.1 routes env).step
    intro v hit
    have str := ty.2.1 _ hit.2
    cases v with
    | text => exact ⟨rfl,trivial⟩
    | _ => contradiction

theorem simulation {b src dst} (routes : Routes b src dst)
    {use : Accept} (available : ∀ i a r, use i a r → read b i a r)
    {t ns e} (ty : Typed use t ns e) {l s} (env : Fits l t ns s) :
    Match (eval src s e) (eval (invoke dst) s (plan b l e).body)
      (Both (plan b l e).out (t e.slot)) := by
  exact simulation_at available ty (fun i _ => routes i) env

end Fresh.Interval.UnionFlow.Specialize
