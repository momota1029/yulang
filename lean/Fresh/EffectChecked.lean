import Fresh.EffectResidual

/-! Demand synthesis for an ordinary pipe, and connecting the common
    solution of the value inequalities with the inserted function. -/
namespace Fresh.Effect
variable {n : Nat} {P Q : Type}

def demandFor (body incoming : Events n) : Demand n := ⟨incoming,body ++ incoming⟩

theorem least_output (body incoming out : Events n) :
    (Offer.mk none body).check ⟨incoming,out⟩ = true ↔
      Below (demandFor body incoming).meaning.outgoing (denotes out) := by
  rw [Offer.check_exact]
  change Accepts (.omitted _) _ ↔ _
  rw [omitted_exact]
  simp only [demandFor,Demand.meaning,denotes,Below,List.mem_append]
  constructor
  · exact fun ⟨l,r⟩ o m => m.elim (l o) (r o)
  · exact fun h => ⟨fun o m => h o (.inl m),fun o m => h o (.inr m)⟩

theorem pipe_inferred (body incoming : Events n) (arg : Trace n P) (f : P → Trace n Q) :
    (Offer.mk none body).pipe (demandFor body incoming) arg f = some (arg.bind f) := by
  have ok := (least_output body incoming (body ++ incoming)).mpr (fun _ => id)
  exact ((Offer.mk none body).pass_exact _ (fun g => g arg) f _).mpr
    ⟨(Offer.check_exact _ _).mp ok,rfl⟩

namespace Site
variable {v : Interval.Center.Declarations} {base : Interval.Center.System}
    {sites : List (Use n)} {ρ : Interval.Named.Env} {s : Use n}

theorem solved_insert (solved : solve v base sites = some ρ) (mem : s ∈ sites)
    {a : P → Prop} {b : Q → Prop} (f : s.source.Fn P Q) (valid : s.source.Valid a b f) :
    ∃ g, s.source.insert s.expected f = some g ∧
      g = s.source.lower f ∧ Handles a b s.expected.meaning g := by
  have accept := ((solve_sound solved).2 s mem).1
  have step := (s.source.insert_exact s.expected f _).mpr ⟨accept,rfl⟩
  exact ⟨_,step,rfl,s.source.sound _ f valid step⟩

/-- Simultaneous solutions require executable adapters for every site.
    The witnesses in the semantics range over all strict functions. -/
def Admissible (s : Use n) :=
  match s.source.input with
  | none => ∀ f : Nat → Trace n Nat,
      Strict _ _ (fun _ => True) (fun _ => True) (denotes s.source.body) f →
        Handles (fun _ => True) (fun _ => True) s.expected.meaning (force f)
  | some incoming => Arrow.Sub ⟨denotes incoming,denotes s.source.body⟩ s.expected.meaning

theorem admissible_exact (s : Use n) :
    Accepts s.source.meaning s.expected.meaning ↔ Admissible s := by
  unfold Admissible Offer.meaning
  cases s.source.input with
  | none => exact universal_cast _ _
  | some => exact action_exact _ _

theorem semantic_exact (v base) (sites : List (Use n)) :
    (∃ ρ, solve v base sites = some ρ) ↔
      (∃ ρ, Interval.Center.Satisfies v (base ++ bounds sites) ρ) ∧
      ∀ s ∈ sites, Admissible s := by
  simp only [solve_exact,← compile_exact,allowed,List.all_eq_true,Offer.check_exact,
    admissible_exact]
  constructor
  · rintro ⟨ρ,h,c⟩; exact ⟨⟨ρ,c⟩,h⟩
  · rintro ⟨⟨ρ,c⟩,h⟩; exact ⟨ρ,h,c⟩

end Site
end Fresh.Effect
