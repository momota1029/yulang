import Fresh.NativeReplay

/-! Type inference, closure of the scalar group, and interaction at the
    same resolved input. The arm's use of k keeps the original row. -/
namespace Fresh.Mono.Native.Arm
open Fresh.Effect Branch.Machine
open Branch.Regular.Nested.Args.Source
open Link Link.Rec Fresh.Interval
variable {n : Nat}

structure Source (n : Nat) where
  defs : Definitions
  body : Branch.Term n
  allow : Permission
  rules : Rules n

structure Image (n : Nat) where
  group : Batch
  action : Branch.Machine.Instr n
  rules : Rules n
  summary : Branch.Summary n

def Source.compile (s : Source n) : Option (Image n) := do
  guard (s.rules.all fun a => s.allow.allows a.mark.key)
  let (u,b) ← Branch.Machine.compile s.body
  let p ← Native.build s.defs (routes s.rules)
  return ⟨p,b,s.rules,u⟩

def Source.Admits (s : Source n) (u : Branch.Summary n) :=
  (∀ a ∈ s.rules, s.allow.allows a.mark.key = true) ∧
    s.body.Admits {} u ∧ ∃ ρ plan, Typed s.defs (routes s.rules) plan ρ

theorem complete (s : Source n) (u) :
    (∃ p, s.compile = some p ∧ p.summary.check u) ↔ s.Admits u := by
  rw [Source.Admits,← Branch.Machine.compile_exact,← Native.complete]
  simp only [Source.compile,guard,List.all_eq_true]
  split
  next allowed =>
    rw [and_iff_right allowed]
    cases Branch.Machine.compile s.body with
    | none => simp
    | some pair =>
      obtain ⟨a,b⟩ := pair
      cases Native.build s.defs (routes s.rules) <;> simp
  next denied =>
    apply iff_of_false _ (fun h => denied h.1)
    rintro ⟨_,bad,_⟩
    cases bad

def Image.turn (p : Image n) (depth) :=
  Arm.turn (loaded p.rules p.group.image.load depth)

theorem compiled {s : Source n} {p} (ok : s.compile = some p) (depth) :
    ∃ plan, Typed s.defs (routes s.rules) plan p.group.witness ∧
      let f := original s.rules s.defs plan depth
      Bounded p.summary (view f true (s.body.run {})) ∧
      Seg.Models (Seg.start p.action) (s.body.run {}) ∧
      ∀ a q t, Seg.Models q t →
        (∃ b d e, p.turn depth a q b d = some e) ∧
        ∀ b d e, p.turn depth a q b d = some e → Agrees f e (view f a t) := by
  simp only [Source.compile,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,⟨sum,code⟩,action,batch,built,eq⟩ := ok
  cases eq
  obtain ⟨plan,ty,image⟩ := generated built
  obtain ⟨safe,model⟩ := Seg.compile_safe action
  obtain ⟨same,clear⟩ := selection ty depth
  refine ⟨plan,ty,bounded safe clear _,model,?_⟩
  intro a q t src
  simp only [Image.turn,image,same]
  exact interaction _ src a

end Fresh.Mono.Native.Arm
