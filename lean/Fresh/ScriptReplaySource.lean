import Fresh.ScriptReplay

/-! Control projection of a test with discarded replies. The observation
    of a read records its answer. Other instructions neither consume nor
    produce an answer of the external operation. -/
namespace Fresh.ScriptSuffix.Multiplicity.Replay.Block
open Yulang.Directed Yulang.SignatureRequests Yulang.JunctionEffects

inductive Step where
  | ask | offer (stop : Bool) | finish (v : Bool) | skip

def external : Signature Unit where
  Payload _ := Unit
  Response _ := Nat

def stage : Step → Stage
  | .ask => ⟨1,false⟩
  | .offer _ => ⟨0,true⟩
  | _ => ⟨0,false⟩

def cost (o : Mark 1 Unit) : Nat :=
  match o.key with
  | .external _ => 1
  | _ => 0

def perform : Step → Code 1 external Unit
  | .ask => .request (raw (.external ())) () (fun _ => .pure ())
  | .offer true => .request (raw .disjoin) () (fun _ => .pure ())
  | .offer false => .request (raw .conjoin) () (fun _ => .pure ())
  | .finish v => .request (raw .finish) v (fun x => nomatch x)
  | .skip => .pure ()

def lower (answer : Bool) : List Step → Code 1 external Bool
  | [] => .pure answer
  | x :: xs => (perform x).bind fun _ => lower answer xs

theorem typed (answer : Bool) (xs : List Step) :
    Source cost (xs.map stage) (lower answer xs) := by
  induction xs with
  | nil => exact .done _
  | cons x xs ih =>
    apply Source.seq (perform x) (fun _ => lower answer xs)
    · right
      cases x with
      | ask => exact ⟨by decide, fun _ => trivial⟩
      | offer b => cases b <;> exact ⟨by decide, fun _ => trivial⟩
      | finish v => exact ⟨Nat.le_refl 0, fun x => nomatch x⟩
      | skip => trivial
    · intro no
      cases x with
      | ask => exact ⟨fun h => False.elim (by simp [Capturable,handled,raw] at h),fun _ => trivial⟩
      | offer => contradiction
      | finish => exact ⟨fun _ => rfl,fun x => nomatch x⟩
      | skip => trivial
    · exact fun _ => ih

def observe (first later : Nat) : Code 1 external Bool → Option (List Nat × Bool)
  | .pure b => some ([],b)
  | .request ⟨.external _,_⟩ _ k =>
    (observe later later (k first)).map fun (ys,b) => (first :: ys,b)
  | .request _ _ _ => none

def execute (first later : Nat) (answer : Bool) (xs : List Step) :=
  observe first later (run external (lower answer xs))

theorem verified (p : Graph) (updates : List (Nat × Nat)) (i : Nat)
    (answer : Bool) (xs : List Step)
    (ok : check p updates = true)
    (covers : min 2 (charge false (xs.map stage)) ≤ solved p updates i) :
    Fits cost (run external (lower answer xs)) (solved p updates i) :=
  (checked cost p updates i _ ok covers (typed answer xs)).1

theorem observed (t : Code 1 external Bool) (a b n : Nat) (ys : List Nat) (v : Bool)
    (fits : Fits cost t n) (h : observe a b t = some (ys,v)) :
    ys = replies a b ys.length ∧ min 2 ys.length ≤ n := by
  induction t generalizing a n ys with
  | pure x =>
    simp [observe] at h
    simp [h.1,replies]
  | request o p k ih =>
    obtain ⟨op,w⟩ := o
    cases op <;> try contradiction
    case external u =>
      simp only [observe,Option.map_eq_some_iff,Prod.exists,Prod.mk.injEq] at h
      obtain ⟨zs,y,h,rfl,rfl⟩ := h
      have smaller : Fits cost (k a) (if 2 ≤ n then 2 else n-1) := by
        split
        · exact .inl (by decide)
        exact .inr ((fits.resolve_left (by omega)).2 a)
      obtain ⟨r,l⟩ := ih a b _ zs smaller h
      simp only [List.length_cons,replies]
      constructor
      · have same (m : Nat) : replies b b m = List.replicate m b := by
          cases m <;> simp [replies,List.replicate_succ]
        exact congrArg (List.cons a) (r.trans (same _))
      · have one : 1 ≤ n := by
          by_cases high : 2 ≤ n
          · omega
          exact (fits.resolve_left high).1
        split at l <;> omega

theorem accepted (p : Graph) (updates : List (Nat × Nat)) (i : Nat)
    (answer : Bool) (xs : List Step) (ok : check p updates = true)
    (covers : min 2 (charge false (xs.map stage)) ≤ solved p updates i)
    (first later : Nat) (read : Nat → Prop)
    (typedReplies : Accepts (read first) (read later) (solved p updates i))
    (ys : List Nat) (v : Bool) (result : execute first later answer xs = some (ys,v)) :
    ∀ y ∈ ys, read y := by
  obtain ⟨same,le⟩ := observed _ first later _ ys v (verified p updates i answer xs ok covers) result
  rw [same,returned]
  exact ⟨fun _ => typedReplies.1 (by omega),fun _ => typedReplies.2 (by omega)⟩

end Fresh.ScriptSuffix.Multiplicity.Replay.Block
