import Fresh.LogicSplit

/-! The actual frontier holds only first-order saved segments. The
    resume argument and active bit are data, even for a delayed sibling. -/
namespace Fresh.Effect.Logic
open Branch.Machine Mono.Native.Arm
variable {n : Nat}

inductive Task (n : Nat) where
  | start (code : Instr n)
  | resume (r : Seg.Segment n) (active : Bool) (reply : Nat)

def Task.config : Task n → Seg.Config n
  | .start code => Seg.start code
  | .resume r _ i => Seg.resume {} r i

def Task.active : Task n → Bool
  | .start _ => true
  | .resume _ a _ => a

abbrev Queue (n : Nat) := List (Task n)

variable (s : Search n) (f : Decide n)

def Models (job : Task n) (t : Unit → Tree n) :=
  ∃ u, Seg.Models job.config u ∧ t () = view f job.active u

inductive Aligned : Queue n → Tasks n Result → Prop where
  | nil : Aligned [] []
  | cons {t x q r} : Models f t x → Aligned q r → Aligned (t::q) (x::r)

inductive Answer (n : Nat) where
  | endOfSearch
  | yield (x : Result) (tail : Queue n)
  | request (o : Mark n) (x : Nat) (r : Seg.Segment n) (a : Bool) (tail : Queue n)

inductive Matches : Answer n → Split n Result → Prop where
  | done : Matches .endOfSearch .endOfSearch
  | yield {x q r} : Aligned f q r → Matches (.yield x q) (.yield x r)
  | request {o x r a q k} : (∀ i, Aligned f (.resume r a i::q) (k i)) →
      Matches (.request o x r a q) (.request o x k)

def execute (before after : Nat) : Nat → Queue n → Option (Answer n)
  | _, [] => some .endOfSearch
  | 0, _::_ => none
  | limit+1, t::q =>
    match turn f t.active t.config before after with
    | none => none
    | some (.done v) => some (.yield v q)
    | some (.request o x r a) =>
      if o = s.pick then execute before after limit (.resume r a 0::.resume r a 1::q)
      else if o = s.reject then execute before after limit q
      else some (.request o x r a q)

theorem execute_exact (before after limit) {q r e} (ok : Aligned f q r)
    (hit : execute s f before after limit q = some e) :
    Matches f e (msplit s r) := by
  induction limit generalizing q r with
  | zero =>
    cases ok with
    | nil => cases hit; rw [msplit]; exact .done
    | cons => contradiction
  | succ d ih =>
    cases ok with
    | nil => cases hit; rw [msplit]; exact .done
    | @cons t x q r m rest =>
      obtain ⟨u,model,eq⟩ := m
      rw [execute] at hit
      cases h : turn f t.active t.config before after with
      | none => rw [h] at hit; contradiction
      | some event =>
        rw [h] at hit
        have rel := (interaction f model t.active).2 _ _ _ h
        rw [← eq] at rel
        rw [msplit]
        generalize x () = tree at rel ⊢
        cases rel with
        | done => cases hit; exact .yield rest
        | @request o x r' a k next =>
          have resume (i) : Models f (.resume r' a i) (fun _ => k i) := next i
          by_cases pick : o = s.pick
          · simp only [pick,ite_true] at hit ⊢
            exact ih (.cons (resume 0) (.cons (resume 1) rest)) hit
          · simp only [pick,ite_false] at hit ⊢
            by_cases fail : o = s.reject
            · simp only [fail,ite_true] at hit ⊢
              exact ih rest hit
            · simp only [fail,ite_false] at hit ⊢
              cases hit
              exact .request fun i => .cons (resume i) rest

end Fresh.Effect.Logic
