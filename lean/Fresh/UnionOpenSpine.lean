import Fresh.UnionOpenList

/-! [] introduces a fresh element center. Each cons checks an element
    and passes the invariant argument of its tail through unchanged.
    There is no source variable for the spine of a literal. -/
namespace Fresh.Interval.UnionFlow.OpenFlow.Builder

variable {α : Type}

def Element.fits (x y : Ty α) : Element α → Prop
  | .input _ => Sub x y
  | .fixed _ a => y a

/-- Typing the empty tail and each individual construction. The caller
    assigns the fresh name i once, at nil. The two adjacent list types
    must have equal actual parameters. -/
inductive Spine (i : Nat) (s : Env α) (x : Ty α) : List (Element α) → Ty α → Prop where
  | nil : Spine i s x [] (s i)
  | cons {a es tail y} : Spine i s x es tail → Element.fits x y a →
      Variance.Rel tail y .invariant → Spine i s x (a::es) y

theorem spine_exact (es : List (Element α)) (i s x y) :
    Spine i s x es y ↔ y = s i ∧ Provides es x y := by
  induction es generalizing y with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨rfl,by simp [Provides]⟩
    · rintro ⟨rfl,_⟩; exact .nil
  | cons e es ih =>
    have step : Provides (e::es) x y ↔ Element.fits x y e ∧ Provides es x y := by
      cases e <;> simp [Provides,Element.fits]
    rw [step]
    constructor
    · intro h
      cases h with
      | @cons _ _ tail _ rest v inv =>
        have eq : tail = y := inv
        subst tail
        exact ⟨(ih _).mp rest |>.1,v,(ih _).mp rest |>.2⟩
    · rintro ⟨a,b,c⟩
      exact .cons ((ih _).mpr ⟨a,c⟩) b (show y = y from rfl)

def nil (i : Nat) : Weak α := ⟨i,[]⟩
def cons (a : α) (tail : Weak α) : Weak α := ⟨tail.center,a::tail.lo⟩

def literal (i : Nat) : List α → Weak α
  | [] => nil i
  | a::as => cons a (literal i as)

theorem literal_eq (i : Nat) (xs : List α) : literal i xs = ⟨i,xs⟩ := by
  induction xs <;> simp [literal,nil,cons, *]

theorem literal_typed (i : Nat) (vs : List (Nat × α)) (s : Env α) :
    (literal i (vs.map Prod.snd)).interval.Holds s ↔
      Spine i s never (vs.map fun v => .fixed v.1 v.2) (s i) := by
  simp only [spine_exact,literal_eq,Weak.interval,Interval.Holds,Provides,List.forall_mem_map]
  simp [allowed]

theorem computed (es : List (Element α)) (i xs ds s) :
    (bind es xs i).use ds s ↔
      ∃ y, Spine i s (fun a => a ∈ xs) es y ∧ ∀ d ∈ ds, d y := by
  simp only [spine_exact]
  constructor
  · rintro ⟨h,m⟩
    exact ⟨_,⟨rfl,(apply_exact ..).mp h.1⟩,m⟩
  · rintro ⟨_,⟨rfl,h⟩,m⟩
    exact ⟨⟨(apply_exact ..).mpr h,fun _ _ => rfl⟩,m⟩

theorem function (es : List (Element α)) (used : (summarize es).copies = true)
    (i x y) :
    (∃ s, Spine i s x es y) ↔
      ∃ a, Sub x a ∧ y = join a (fun t => t ∈ (summarize es).fixed) := by
  rw [← generalized es used]
  exact ⟨fun ⟨_,h⟩ => ((spine_exact ..).mp h).2,
    fun h => ⟨fun _ => y,(spine_exact ..).mpr ⟨rfl,h⟩⟩⟩

end Fresh.Interval.UnionFlow.OpenFlow.Builder
