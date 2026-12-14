import Fresh.ScriptReplay

/-! §3c.1, §5.3. A fold which replaces the accumulator with a reply.
    The first handler resumes with each of its values. The outer handler
    reinstalls on every resumption. The empty input keeps the seed. -/
namespace Fresh.ScriptSuffix.Multiplicity.Replay.LastReply
open Yulang.Directed Yulang.SignatureRequests Yulang.JunctionEffects

def channel (α : Type) : Signature Unit where
  Payload _ := Unit
  Response _ := α

variable {α β : Type}

def callback (early : Bool) (_ : α) :
    Code 1 (channel α) (β → Code 1 (channel α) α) :=
  if early then
    .request (raw (.external ())) () (fun a => .pure fun _ => .pure a)
  else
    .pure fun _ => .request (raw (.external ())) () .pure

def observe (first later : List α) : Code 1 (channel α) α → List α
  | .pure a => [a]
  | .request ⟨.external _,_⟩ _ k =>
    first.flatMap fun a => observe later later (k a)
  | .request _ _ _ => []

def run (early : Bool) (first later : List α) (seed : α) (xs : List β) :=
  observe first later (fold (callback early) seed xs)

theorem more (early : Bool) (first later : List α) (seed : α) (b : β) (xs : List β) :
    run early first later seed (b :: xs) =
      first.flatMap fun a => run early later later a xs := by
  cases early <;> rfl

theorem origin (early : Bool) (first later : List α) (seed : α) (xs : List β) (a : α)
    (m : a ∈ run early first later seed xs) :
    a = seed ∨ a ∈ first ∨ a ∈ later := by
  induction xs generalizing seed first with
  | nil => exact .inl (List.mem_singleton.mp m)
  | cons b xs ih =>
    rw [more] at m
    obtain ⟨x,mx,h⟩ := List.mem_flatMap.mp m
    right
    rcases ih later x h with rfl | ma | ma
    · exact .inl mx
    · exact .inr ma
    · exact .inr ma

/-- Exact image over *all* lists, including zero, one and two items.
    Lists of shots can be empty except that the first handler has to
    resume at least once for the last class to be reachable. -/
theorem projected (p : Graph) (steps : List (Nat × Nat)) (ok : check p steps = true)
    (i : Nat) (repeats : Possible p i 2)
    (early initial inner outer : Bool) (base : initial = true)
    (one : inner = true ↔ 1 ≤ solved p steps i)
    (two : outer = true ↔ 2 ≤ solved p steps i)
    (first later : List α) (live : first ≠ []) (seed a : α) (item : β) :
    ((initial = true ∧ a = seed) ∨ Client.Published inner outer first later a) ↔
      ∃ xs : List β, a ∈ run early first later seed xs := by
  have high := (Multiplicity.exact p steps ok i 2 (by decide)).mpr repeats
  constructor
  · rintro (⟨_,rfl⟩ | ⟨_,m⟩ | ⟨_,m⟩)
    · exact ⟨[],List.mem_singleton_self _⟩
    · refine ⟨[item],?_⟩
      rw [more]
      exact List.mem_flatMap.mpr ⟨a,m,List.mem_singleton_self _⟩
    · obtain ⟨x,mx⟩ := List.exists_mem_of_ne_nil first live
      refine ⟨[item,item],?_⟩
      rw [more]
      refine List.mem_flatMap.mpr ⟨x,mx,?_⟩
      rw [more]
      exact List.mem_flatMap.mpr ⟨a,m,List.mem_singleton_self _⟩
  · rintro ⟨xs,h⟩
    rcases origin early first later seed xs a h with eq | m | m
    · exact .inl ⟨base,eq⟩
    · exact .inr (.inl ⟨one.mpr (by omega),m⟩)
    · exact .inr (.inr ⟨two.mpr high,m⟩)

end Fresh.ScriptSuffix.Multiplicity.Replay.LastReply
