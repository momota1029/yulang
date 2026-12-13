import Fresh.WeakCompile

/-! Each list is built once at its construction site, before looking up
    the result. Later failures therefore still terminate the program.
    Runtime knows only ground operands and the emitted instructions. -/
namespace Fresh.Weak
open Yulang.LiteralCasts
open Fresh.Interval.UnionFlow.OpenFlow.Boundary (Ground)

structure Machine (V : Type) where
  load : Nat → Element → V
  convert : Ground → Ground → V → Except String V

variable {V X Y : Type}

def sequence (act : X → Except String Y) : List X → Except String (List Y)
  | [] => .ok []
  | x::xs =>
    match act x with
    | .error msg => .error msg
    | .ok v => match sequence act xs with
      | .error msg => .error msg
      | .ok vs => .ok (v::vs)

theorem sequence_map {Z : Type} (f : Y → Except String Z) (g : X → Y) (xs) :
    sequence f (xs.map g) = sequence (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,sequence,ih]

def select (i : Nat) : Except String (List (List V)) → Except String (Option (List V))
  | .error msg => .error msg
  | .ok rows => .ok rows[i]?

namespace Machine
variable (m : Machine V)

def execute (site : Nat) : Instruction → Except String V
  | .keep e => .ok (m.load site e)
  | .boundary e t => m.convert e.source t (m.load site e)

def run (p : Plan) := sequence (m.execute p.construction) p.instructions

def eval (e : Nat → Option Ground) (job : Nat × Build) :=
  let b := job.2
  sequence (fun a => match e job.1 with
    | none => .ok (m.load b.site a)
    | some t => m.convert a.source t (m.load b.site a)) b.literal.elements

def source (b : Bundle Build Ground) (e : Nat → Option Ground) :=
  select b.result (sequence (m.eval e) b.jobs)

def drive (code : Image) := select code.result (sequence m.run code.code)

variable {n : Nat} {fit : Yulang.Casts.Compatibility} {reg : Yulang.CastGraph.Registry n}

theorem executes {e job p} (h : Checks fit reg e job p) :
    m.run p = m.eval e job := by
  unfold Checks at h
  generalize eq : e job.1 = t at h
  cases h <;> simp only [run,eval,eq,DeferredLiteral.fallbackPlan,DeferredLiteral.targetPlan,
    sequence_map] <;> rfl

theorem same_code {e jobs code} (h : Each (Checks fit reg e) jobs code) :
    sequence m.run code = sequence (m.eval e) jobs := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [sequence,m.executes h,ih]

end Machine

def SameSite (b : Build) (p : Plan) :=
  p.construction = b.site ∧ p.instructions.map Instruction.original = b.literal.elements

theorem preserves {n} {fit : Yulang.Casts.Compatibility} {reg : Yulang.CastGraph.Registry n}
    {e job p} (h : Checks fit reg e job p) : SameSite job.2 p := by
  unfold Checks at h
  generalize e job.1 = t at h
  cases h with
  | fallback => exact ⟨rfl,fallback_retains_original_sites _⟩
  | target => exact ⟨rfl,target_retains_original_sites ..⟩

def words (image : Image) :=
  (image.code.map fun p => 1 + p.instructions.length).sum

def space (jobs : List (Nat × Build)) :=
  (jobs.map fun j => 1 + j.2.body.length).sum

theorem size {n} {fit : Yulang.Casts.Compatibility} {reg : Yulang.CastGraph.Registry n}
    {e jobs code} (h : Each (Checks fit reg e) jobs code) :
    code.length = jobs.length ∧ (code.map fun p => 1 + p.instructions.length).sum = space jobs ∧
    Each (fun j p => SameSite j.2 p) jobs code := by
  induction h with
  | nil => exact ⟨rfl,rfl,.nil⟩
  | cons h _ ih =>
    have sites := preserves h
    have len := congrArg List.length sites.2
    simp only [Build.literal,List.length_map] at len
    exact ⟨congrArg Nat.succ ih.1,by rw [List.map_cons,List.sum_cons,len,ih.2.1]; rfl,
      .cons sites ih.2.2⟩

end Fresh.Weak
