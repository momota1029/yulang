import Fresh.Extrude
import Fresh.Compress

namespace Fresh.Extrude

/-- Two aligned Input trees. Each leaf pairs a local slot with an outer
    slot. The same local slot can occur on either side of an arrow. -/
inductive Shape where
  | leaf (slot outer : Nat)
  | field (name : String) (body : Shape)
  | arr (arg result : Shape)

namespace Shape

def ports : Shape → Bool → List Port
  | .leaf i o, pos => [⟨⟨i,pos⟩,o⟩]
  | .field _ b, pos => b.ports pos
  | .arr a b, pos => a.ports (!pos) ++ b.ports pos

def fill (inside : Bool) (s : Nat → Input) : Shape → Input
  | .leaf i o => s (if inside then i else o)
  | .field k b => .field k (b.fill inside s)
  | .arr a b => .arr (a.fill inside s) (b.fill inside s)

def assign (s : Nat → Input) : Assignment := fun i => (s i).ty

private theorem input_signed (pos : Bool) (a b : Input) :
    Signed pos a.ty b.ty ↔ if pos then Small.Sub a b else Small.Sub b a := Iff.rfl

theorem ports_exact (t : Shape) (pos : Bool) (s env : Nat → Input) :
    Signed pos (t.fill true s).ty (t.fill false env).ty ↔
    ∀ p ∈ t.ports pos, Signed p.key.pos (assign s p.key.slot) (assign env p.outer) := by
  induction t generalizing pos with
  | leaf => simp [ports, fill, assign]
  | field k b ih =>
    rw [ports, ← ih]
    cases pos <;> simp [fill, input_signed, Small.sub_field]
  | arr a b ia ib =>
    rw [ports, List.forall_mem_append, ← ia, ← ib]
    cases pos <;> simp [fill, input_signed, Small.sub_arr]

/-- Include the defining assignment even for a binding with no uses.
    The proxy values range over Ty only after decomposing the comparison. -/
theorem project_exact (t : Shape) (pos : Bool) (g : Components.Graph)
    (env rhs : Nat → Input) (uses : List (Nat → Input)) :
    (∀ s ∈ rhs :: uses, LocalBounds ⟨g,t.ports pos⟩ (assign s) ∧
      Signed pos (t.fill true s).ty (t.fill false env).ty) ↔
    ∃ q, Shared ⟨g,t.ports pos⟩ (extrude ⟨g,t.ports pos⟩) (assign env)
      ((rhs :: uses).map assign) q := by
  rw [← extrude_exact]
  simp only [Direct, List.forall_mem_map, ports_exact]

end Shape

/-- Both int → int and any → any fit int → any. If α in α → α
    has just one proxy, every instantiation is forced to equal it
    up to mutual subtyping. -/
theorem polarity_matters :
    let t := Shape.arr (.leaf 0 0) (.leaf 0 1)
    let b : Problem := ⟨[], t.ports true⟩
    let env : Assignment := fun i => if i = 0 then .atom .int else .top
    let ss : List Assignment := [fun _ => .atom .int, fun _ => .top]
    (∃ q, Shared b (extrude b) env ss q) ∧
    ¬ ∃ q, Shared b (extrude b) env ss q ∧ q ⟨0,true⟩ = q ⟨0,false⟩ := by
  intro t b env ss
  constructor
  · apply (extrude_exact _ _ _).mp
    have top (x : Ty) : Below x .top := by
      intro d hd
      cases d <;> simp_all [accepts, any_ok]
    simp [Direct, LocalBounds, b, t, Shape.ports, ss, env, Signed, Below.refl, top]
  · rintro ⟨q, ⟨bridge, _⟩, same⟩
    have pos : Below .top (q ⟨0,true⟩) :=
      (bridge (fun _ => .top) (by simp [ss])).2 ⟨0,true⟩
        ((keys_exact _ _).mpr (.port ⟨⟨0,true⟩,1⟩ (by simp [b, t, Shape.ports])))
    have neg : Below (q ⟨0,false⟩) (.atom .int) :=
      (bridge (fun _ => .atom .int) (by simp [ss])).2 ⟨0,false⟩
        ((keys_exact _ _).mpr (.port ⟨⟨0,false⟩,0⟩ (by simp [b, t, Shape.ports])))
    rw [same] at pos
    have h := pos (.atom .int) (neg _ (by simp [accepts]))
    simp [accepts] at h

end Fresh.Extrude
