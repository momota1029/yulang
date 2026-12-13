import Fresh.ScalarCallsCost

/-! Save the entire finite client alongside its group. Reconstruct
    entry shapes from the image without the original source group,
    solved intervals or a choice of method plan. -/
namespace Fresh.Mono.Calls
open Fresh.Effect.Branch.Regular.Nested.Args
open Source
open Link Link.Rec Fresh.Interval Defaults

structure File where
  captured : List (Nat × Value)
  body : Uses []
  image : Mono.Image
  output : Scalar

def emit (ds xs b) :=
  (compile ds (fields xs) b).map fun p => File.mk xs (lower b) p.program.image p.output

def signature : Entry → Nat × Link.Signature
  | .intInt i => (i,⟨.int,.int⟩)
  | .intBool i => (i,⟨.int,.bool⟩)
  | .boolInt i => (i,⟨.bool,.int⟩)
  | .boolBool i => (i,⟨.bool,.bool⟩)

theorem recover {b r c} (h : Mono.lower (fs := []) b r = some c) :
    c.entries.map signature = r := by
  rw [entries_exact h,List.map_map]
  suffices eq : (signature ∘ fun d : Nat × Link.Signature => specialize d.1 d.2) = id by
    rw [eq,List.map_id]
  funext d
  obtain ⟨_,⟨a,b⟩⟩ := d
  cases a <;> cases b <;> rfl

structure Loaded where
  captured : Store
  body : Client []
  code : Dense

def Loaded.run (m : Loaded) (depth : Nat) :=
  Mono.execute (fun i => m.code.run i depth) 0 m.captured m.body

def File.load (m : File) : Option Loaded :=
  let r := m.image.entries.map signature
  let s := fields m.captured
  if Local.run (Local.initial s) m.body r = some m.output then
    (Mono.lower m.body r).map fun c => ⟨s,c,m.image.load⟩
  else none

theorem valid (m : File) : m.load.isSome = true ↔
    Local.run (Local.initial (fields m.captured)) m.body
      (m.image.entries.map signature) = some m.output := by
  unfold File.load
  dsimp only
  split
  next eq =>
    obtain ⟨_,ok⟩ := lowers (Local.route _ _ _ eq)
    simp [ok,eq]
  next bad => simp [bad]

theorem complete_file (ds xs b) :
    (∃ file, emit ds xs b = some file) ↔ ∃ ρ v, Typed ds (fields xs) b ρ v := by
  rw [← complete,emit]
  cases compile ds (fields xs) b <;> simp

theorem load_emitted {ds xs b file} (out : emit ds xs b = some file) :
    file.image.Linked ∧ ∃ m, file.load = some m ∧
      (∀ depth, (m.run depth).Safe file.output.Accepts) ∧
      ∀ plan, Scc.Online.Resolves ds.group [] ds.group.dots plan →
        ∀ depth, m.run depth = run (ds.implementation plan depth) (fields xs) b := by
  obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp out
  obtain ⟨capt,r,_,_,check,code⟩ := selected h
  have fastOut := h
  rw [compile,Compact.compile_eq] at fastOut
  have top : Mono.compile (scalarModule ds (fields xs) (lower b)) = some p.program := by
    rw [← fast_program,fastOut]; rfl
  refine ⟨linked top,⟨p.captured,p.body,p.program.image.load⟩,?_,fast_safe fastOut,
    fun _ res d => (execute h res d).1⟩
  have route : p.program.image.entries.map signature = r := recover code
  simp only [File.load,route,check,↓reduceIte,code,Option.map_some,capt]

end Fresh.Mono.Calls
