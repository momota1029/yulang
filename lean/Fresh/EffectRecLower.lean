import Fresh.EffectRecPattern

/-! Interpret the existing open expressions over arbitrary languages
    of finite values. The list-based interpreter is the finite instance. -/
namespace Fresh.Effect.Branch.Regular
variable {A : Type}

def pointForm (intTy : A) : Point → Form A
  | .int _ => .atom intTy
  | .bit b => .bit b
  | .tag t x => .tagged t (pointForm intTy x)

def literal (intTy : A) : Domain → Form A
  | [] => .zero
  | x :: xs => .plus (pointForm intTy x) (literal intTy xs)

def lower (intTy : A) : Open.Ty → Form A
  | .fixed d => literal intTy d
  | .var i => .var i
  | .plus l r => .plus (lower intTy l) (lower intTy r)
  | .tagged t x => .tagged t (lower intTy x)
  | .bound p x => (lower intTy x).bind p
  | .miss p x => (lower intTy x).miss p
  | .visible x y => .visible (lower intTy x) (lower intTy y)

def finite (θ : Open.Values) : Env Unit := fun i p => p ∈ θ i

theorem point_exact (s : Env Unit) (x p) : (pointForm () x).read s p ↔ p = x := by
  induction x generalizing p with
  | int | bit => rfl
  | tag t x ih => simp [pointForm,Form.read,ih]

theorem literal_exact (s : Env Unit) (xs p) : (literal () xs).read s p ↔ p ∈ xs := by
  induction xs with
  | nil => simp [literal,Form.read]
  | cons x xs ih => rw [literal,Form.read,point_exact,ih,List.mem_cons]

theorem label_point (x : Point) : label x = tag x := by cases x <;> rfl

theorem lower_exact (θ : Open.Values) (d p) :
    (lower () d).read (finite θ) p ↔ p ∈ d.read θ := by
  induction d generalizing p with
  | fixed => exact literal_exact ..
  | var => rfl
  | plus l r a b => rw [lower,Form.read,a,b,Open.Ty.read,List.mem_append]
  | tagged t x ih =>
    rw [lower,Form.read,Open.Ty.read,List.mem_map]
    simp only [ih,eq_comm,and_comm]
  | bound pat x ih =>
    rw [lower,Form.bind_exact,Open.Ty.read,Pat.bindings,List.mem_filterMap]
    simp only [ih]
  | miss pat x ih =>
    rw [lower,Form.miss_exact,ih,Open.Ty.read,List.mem_filter,Option.isNone_iff_eq_none]
  | visible x y a b =>
    rw [lower,Form.read,a,Open.Ty.read,Scope.visible_exact]
    simp only [b,label_point]

def constraints (intTy : A) (cs : List (Nat × Open.Ty)) : Bounds A :=
  cs.map fun c => (c.1,lower intTy c.2)

theorem constraints_exact (cs θ) :
    Satisfies (constraints () cs) (finite θ) ↔
      ∀ i d, (i,d) ∈ cs → Open.Ty.read θ d ⊆ θ i := by
  constructor
  · intro s i d mem p m
    exact s i (lower () d) (List.mem_map.mpr ⟨_,mem,rfl⟩) p ((lower_exact ..).mpr m)
  · intro s i d mem p m
    obtain ⟨⟨j,e⟩,b,eq⟩ := List.mem_map.mp mem
    cases eq
    exact s j e b ((lower_exact ..).mp m)

end Fresh.Effect.Branch.Regular
