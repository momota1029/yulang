import Fresh.BodySolver

/-!
Declarative let polymorphism for a whole group of unary functions.
Each external occurrence has its own derivation. A recursive call only
reads the signature shared by the component currently being checked.
-/
namespace Fresh.BodySource

open Deferred Fresh.Union RecBlock

structure Program where
  registry : Registry
  group : Group

namespace Program

def block (p : Program) : Block := ⟨p.registry,p.group,[]⟩

abbrev Bindings := Nat → Signature → Prop

def Use (Γ : Bindings) (i : Nat) (a t : Ty) :=
  ∃ s, Γ i s ∧ Below a s.arg.ty ∧ Below s.out.ty t

def BodyOK (p : Program) (Γ : Bindings) (x : Input) : Body → Ty → Prop
  | .value e, t => (∃ o, Flow.evaluate Fin.elim0 (.leaf x) e = .nominal o (.leaf x)) ∧ Below x.ty t
  | .call i, t => Use Γ i x.ty t
  | .select i k, t => ∃ o m u, Pick p.registry p.group i k o m ∧
      Use Γ i x.ty u ∧ Use Γ m u t
  | .branch a b, t => p.BodyOK Γ x a t ∧ p.BodyOK Γ x b t

def Visible (p : Program) (root : Nat) (σ : Assumptions) (outer : Bindings) : Bindings :=
  fun i s => (p.block.Inside root i ∧ s = σ i) ∨ (¬ p.block.Inside root i ∧ outer i s)

def Checks (p : Program) (root : Nat) (σ : Assumptions) (outer : Bindings) :=
  ∀ i b, (i,b) ∈ p.group → p.block.Inside root i →
    p.BodyOK (p.Visible root σ outer) (σ i).arg b (σ i).out.ty

/-- Height counts crossings between components. No bound is supplied
    by the user, and a recursive edge does not consume height. -/
def At (p : Program) : Nat → Bindings
  | 0 => fun _ _ => False
  | n+1 => fun root s => p.block.Declared root ∧
      ∃ σ, σ root = s ∧ p.Checks root σ (p.At n)

def Instance (p : Program) : Bindings := fun i s => ∃ n, p.At n i s

def Offers (p : Program) (i : Nat) (t : Ty) :=
  ∃ s, p.Instance i s ∧ Below s.ty t

def Direct (p : Program) (gs : List Goal) :=
  ValidGroup p.registry p.group ∧
  (∀ i, p.block.Declared i → ∃ s, p.Instance i s) ∧
  ∀ q ∈ gs, p.Offers q.1 q.2

def Closed (p : Program) :=
  ValidGroup p.registry p.group ∧
    ∀ i b, (i,b) ∈ p.group → ∀ j, Ref p.registry p.group b j → p.block.Declared j

def HasHead (p : Program) (i : Nat) := ∃ o, Head p.registry p.group i o

variable {p : Program} {Γ Δ : Bindings} {x : Input} {b : Body} {t : Ty} {n i : Nat}
  {s : Signature}

theorem At.declared (h : p.At n i s) : p.block.Declared i := by
  cases n
  · exact False.elim h
  · exact h.1

private theorem method_id {j k o m a l}
    (pick : Pick p.registry p.group j k o m) (head : Head p.registry p.group j a)
    (mem : l ∈ p.registry.methods a k) : l = m := by
  have e := pick.2.2.1 a head l mem
  subst a
  exact pick.2.1.2 _ mem

theorem BodyOK.refs (h : p.BodyOK Γ x b t) (j) (r : Ref p.registry p.group b j) :
    ∃ s, Γ j s := by
  induction b with
  | value => exact False.elim r
  | call i =>
    obtain ⟨s,hs,_⟩ := h
    exact (show j = i from r).symm ▸ ⟨s,hs⟩
  | select i k =>
    obtain ⟨o,m,u,pick,⟨s,hs,_⟩,a,ha,_⟩ := h
    rcases r with rfl | ⟨o',pick'⟩
    · exact ⟨s,hs⟩
    · have e := method_id (p := p) pick pick'.1 pick'.2.1.1
      exact e.symm ▸ ⟨a,ha⟩
  | branch _ _ ia ib => exact Or.elim r (ia h.1) (ib h.2)

theorem Direct.closed {gs} (d : p.Direct gs) : p.Closed := by
  refine ⟨d.1,?_⟩
  intro i b mem j ref
  have dec : p.block.Declared i := ⟨b,mem⟩
  obtain ⟨s,n,atI⟩ := d.2.1 i dec
  cases n with
  | zero => exact False.elim atI
  | succ n =>
    obtain ⟨_,σ,_,ok⟩ := atI
    obtain ⟨_,(⟨inside,_⟩ | ⟨_,out⟩)⟩ :=
      (ok i b mem ⟨dec,.refl,.refl⟩).refs j ref
    · exact inside.1
    · exact At.declared out

private theorem Use.replace {i a} (h : Use Γ i a t)
    (f : ∀ s, Γ i s → ∃ z, Δ i z ∧ Below z.ty s.ty) : Use Δ i a t := by
  obtain ⟨s,mem,arg,out⟩ := h
  obtain ⟨z,hz,sub⟩ := f s mem
  obtain ⟨dom,cod⟩ := (arrow_order _ _ _ _).mp sub
  exact ⟨z,hz,fun d hd => arg d (dom d hd),fun d hd => cod d (out d hd)⟩

theorem BodyOK.map (h : p.BodyOK Γ x b t)
    (f : ∀ j, Ref p.registry p.group b j → ∀ s, Γ j s → ∃ z, Δ j z ∧ Below z.ty s.ty) :
    p.BodyOK Δ x b t := by
  induction b with
  | value => exact h
  | call i => exact Use.replace h (f i rfl)
  | select i k =>
    obtain ⟨o,m,u,pick,recv,method⟩ := h
    exact ⟨o,m,u,pick,recv.replace (f i (.inl rfl)),method.replace (f m (.inr ⟨o,pick⟩))⟩
  | branch a b ia ib =>
    exact ⟨ia h.1 (fun j r => f j (.inl r)),ib h.2 (fun j r => f j (.inr r))⟩

private theorem BodyOK.leaf {src} (h : p.BodyOK Γ x b t) (mem : Contains b src) :
    match src with
    | .seed _ => Below x.ty t
    | .copy j => Use Γ j x.ty t
    | .dot j k => ∃ o m u, Pick p.registry p.group j k o m ∧ Use Γ j x.ty u ∧ Use Γ m u t := by
  induction b with
  | branch a b ia ib => cases src <;> exact Or.elim mem (ia h.1) (ib h.2)
  | value e => cases mem; exact h.2
  | call j => cases mem; exact h
  | select j k => cases mem; exact h

private theorem Use.pass {j a} (h : Use Γ j a t)
    (le : ∀ z, Γ j z → Below z.arg.ty z.out.ty) : Below a t := by
  obtain ⟨z,hz,arg,out⟩ := h
  exact fun d hd => arg d (le z hz d (out d hd))

/-- Follow an actual finite derivation of a nominal result. Its payload
    originates at the argument, even through a chain of selected methods. -/
theorem Instance.payload (h : p.Instance i s) (has : p.HasHead i) :
    Below s.arg.ty s.out.ty := by
  obtain ⟨n,h⟩ := h
  induction n generalizing i s with
  | zero => exact False.elim h
  | succ n outer =>
    obtain ⟨dec,σ,rfl,ok⟩ := h
    let Γ := p.Visible i σ (p.At n)
    have lift {j o} (head : Head p.registry p.group j o)
        (internal : p.block.Inside i j → Below (σ j).arg.ty (σ j).out.ty) :
        ∀ z, Γ j z → Below z.arg.ty z.out.ty := by
      rintro z (⟨inside,rfl⟩ | ⟨_,use⟩)
      · exact internal inside
      · exact outer ⟨o,head⟩ use
    have payload {j o} (head : Head p.registry p.group j o) :
        p.block.Inside i j → Below (σ j).arg.ty (σ j).out.ty := by
      induction head with
      | value site _ =>
        obtain ⟨b,mem,leaf⟩ := site
        exact fun inside => (ok _ b mem inside).leaf leaf
      | call site hd ih =>
        obtain ⟨b,mem,leaf⟩ := site
        intro inside
        exact Use.pass ((ok _ b mem inside).leaf leaf) (lift hd ih)
      | dot site hd mem out receiver method =>
        obtain ⟨b,hb,leaf⟩ := site
        intro inside
        obtain ⟨o,m,u,pick,r,f⟩ := (ok _ b hb inside).leaf leaf
        have e := method_id (p := p) pick hd mem
        subst m
        exact fun d q => r.pass (lift hd receiver) d (f.pass (lift out method) d q)
    obtain ⟨o,head⟩ := has
    exact payload head ⟨dec,.refl,.refl⟩

end Program
end Fresh.BodySource
