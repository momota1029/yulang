import Fresh.UnionInstanceExact
import Fresh.UnionInstanceSize
import Fresh.UnionFatal

/-! One compilation for all clients. The finite image contains only
    concrete-input code, return tags and addresses. The full bank is
    used once to generate it, including recursive dependencies. -/
namespace Fresh.Interval.UnionFlow.Specialize

def measuredCompile (m : Module) : Option Image × Nat :=
  if m.deps.closed then
    let (b,cost) := measure m.defs empty m.groups
    (b.map (build m),cost)
  else (none,0)

theorem propagation (m : Module) :
    (measuredCompile m).1 = compile m ∧ (measuredCompile m).2 ≤ budget m.defs m.groups := by
  unfold measuredCompile compile analyze
  split
  · exact ⟨congrArg (Option.map (build m)) (measured ..).1,(measured ..).2⟩
  · exact ⟨rfl,Nat.zero_le _⟩

structure Verified (m : Module) (file : Option Image) : Prop where
  allInputs : ∀ i a, (∃ image e, file = some image ∧ (load image).read (key i a) = some e) ↔
    ∃ r, m.Supports i a r
  size : ∀ image, file = some image →
    (image.map Prod.fst).Nodup ∧ image.length ≤ atoms.length * m.names.length ∧
      count image ≤ (atoms.length * 3) * volume m.defs m.names + atoms.length * m.names.length
  result : ∀ image, file = some image → ∀ i a e, (load image).read (key i a) = some e →
    ∀ r, m.Supports i a r ↔ ∀ k ∈ e.returns, r k
  execution : ∀ image, file = some image → ∀ i a e, (load image).read (key i a) = some e →
    ∀ n (v : Value), v.kind = a →
      drive (load image) n (key i a) v = run m.defs n i v ∧
      (drive (load image) n (key i a) v).Safe (fun k => k ∈ e.returns)

theorem verified (m : Module) : Verified m (compile m) where
  allInputs := complete m
  size := fun _ h => finite h
  result := fun _ h _ _ _ hit => principal h hit
  execution := fun _ h _ _ _ hit => compiled h hit

theorem measured_verified (m : Module) :
    Verified m (measuredCompile m).1 ∧ (measuredCompile m).2 ≤ budget m.defs m.groups := by
  rw [(propagation m).1]
  exact ⟨verified m,(propagation m).2⟩

/-- A successful empty return mask is different from a missing entry.
    Fatal runs keep their original message through a shallow handler. -/
theorem never_handled {m file i a e} (ok : compile m = some file)
    (hit : (load file).read (key i a) = some e) (empty : e.returns = [])
    (depth : Nat) (v : Value) (arg : v.kind = a) {n : Nat} {β γ : Type}
    (k : Value → Effect.Fatal.Run n β) (o : Effect.Mark n) (test : Nat → Bool)
    (normal : β → Effect.Fatal.Run n γ)
    (arm : Nat → (Nat → Effect.Fatal.Run n β) → Effect.Fatal.Run n γ) :
    let x := drive (load file) depth (key i a) v
    x = .timeout ∨ ∃ msg, run m.defs depth i v = .abort msg ∧
      (observe x).map (fun t => Effect.Fatal.handle o test normal arm (Effect.Fatal.bind t k)) =
        some (Effect.Fatal.stop msg) := by
  have has := (principal ok hit never).mpr (by simp [empty])
  obtain ⟨p,built,bound⟩ := (m.exact_result ..).mp has
  have none (a) : p.returns a = false := Bool.eq_false_iff.mpr (bound a)
  have trace := Module.never_handled built depth v arg none k o test normal arm
  rw [((m.verified i a).execute p built depth v arg).1] at trace
  rw [(compiled ok hit depth v arg).1]
  exact trace

end Fresh.Interval.UnionFlow.Specialize
