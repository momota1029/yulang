import Fresh.EffectShared

/-! A state parameter has a single named center across put and get.
    The interval may be formed while the endpoint types are unknown. -/
namespace Fresh.Effect
open Interval
open Named (Term eval)

namespace Parameter

def put (a : Term) : Parameter := ⟨[a],[]⟩
def get (a : Term) : Parameter := ⟨[],[a]⟩

/-- The same variable occurs in both endpoints of the displayed interval.
    Empty bounds contribute never on the left and any on the right. -/
def endpoints (a : Parameter) (b : Nat) : Parameter :=
  ⟨a.lower ++ [.var b],.var b :: a.upper⟩

/-- A write can be stored at the center and a read at the center can
    resume all the corresponding continuations. -/
def Stores (a : Parameter) (b : Nat) (v : Center.Declarations) (ρ : Substitution) :=
  (∀ x, a.Receives v ρ x → Center.Le v x (ρ b)) ∧ a.Resumes v ρ (ρ b)

theorem stores_exact (a : Parameter) (b v ρ) :
    Center.Holds v ρ b a.lower a.upper ↔ a.Stores b v ρ := by
  rw [Stores,receive_upper]
  exact Iff.rfl

/-- Expanding the common variable in the interval gives exactly the
    same comparisons, including all cross-comparisons. -/
theorem endpoints_exact (a : Parameter) (b v ρ) :
    (a.endpoints b).Forward v ρ ↔ a.Stores b v ρ := by
  rw [← forward_exact,← stores_exact]
  simp only [Center.Satisfies,forwarding,endpoints,List.forall_mem_flatMap,
    List.forall_mem_map,List.forall_mem_cons,List.forall_mem_append,
    List.not_mem_nil,false_implies,implies_true,and_true,Center.Meaning,eval,Center.Holds]
  constructor
  · exact fun h => ⟨h.1.1,fun t m => (h.2 t m).2⟩
  · rintro ⟨lo,hi⟩
    exact ⟨⟨lo,Center.refl _ _⟩,fun t m =>
      ⟨fun u l => Center.trans (lo u l) (hi t m),hi t m⟩⟩

theorem put_exact (a b v ρ) :
    (put a).Stores b v ρ ↔ Center.Le v (eval ρ a) (ρ b) := by
  simp [← stores_exact,Center.Holds,put]

theorem get_exact (a b v ρ) :
    (get a).Stores b v ρ ↔ Center.Le v (ρ b) (eval ρ a) := by
  simp [← stores_exact,Center.Holds,get]

theorem merge_stores (x y : Parameter) (b v ρ) :
    (x.merge y).Stores b v ρ ↔ x.Stores b v ρ ∧ y.Stores b v ρ := by
  simp only [← stores_exact,merge,Center.merge_exact]

theorem state_interval (a c b v ρ) :
    ((put a).merge (get c)).Stores b v ρ ↔
      Center.Le v (eval ρ a) (ρ b) ∧ Center.Le v (ρ b) (eval ρ c) := by
  rw [merge_stores,put_exact,get_exact]

theorem same_endpoint (a b v ρ) :
    ((put a).merge (get a)).Stores b v ρ ↔ ρ b = eval ρ a := by
  rw [← stores_exact]
  exact Center.point v ρ b a

theorem stored_forward {a : Parameter} {b v ρ} (h : a.Stores b v ρ) :
    a.Forward v ρ :=
  fun x write _ read => Center.trans (h.1 x write) (h.2 _ read)

end Parameter

namespace Groups
variable {n : Nat}

/-- The selected operation set shares the parent, argument index,
    signed position and center. Row merge keeps all four fixed. -/
theorem shared_center (x y : Groups n) (sig p i pos ops b v ρ) :
    ((x.merge y).parameter sig p i pos ops).Stores b v ρ ↔
      (x.parameter sig p i pos ops).Stores b v ρ ∧
      (y.parameter sig p i pos ops).Stores b v ρ := by
  rw [parameter_merge,Parameter.merge_stores]

end Groups
end Fresh.Effect
