import Yulang.GeneralDeclarativeI65I74SurfaceS2Items576

/-! The unchanged C575 goal is proved by an executable producer. All
information used by the producer is read from the actual S1 tape. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Lower576
open Source576 Raw576 Items576

def callTyping (f : File) (q : Nat) (c : Call) (origin : ItemOrigin) : CallTyping :=
  let roles := methodRoles f c
  ⟨q,c.site,suffixSpan c.site 2,.unitArg,.strResult,listKey,
    receiverType q,itemType q,origin,roles,uniqueWrittenRole roles⟩

def fromOrigin (f : File) (q : Nat) (c : Call) (a : ItemOrigin) : TypedPrefix :=
  ⟨callTyping f q c a,recursiveReceipts f,equations f q c,intervals f q c⟩

def lower (t : Tape) : Option TypedPrefix :=
  (fileFromTape t).bind fun f =>
    (t.atStatement t.callOwner).bind fun s =>
      match s.value with
      | .invocation c => (itemOrigin f t.callOwner c).map (fromOrigin f t.callOwner c)
      | _ => none

theorem source_callTyping_exact {f : File} {q : Nat} {c : Call} {a : ItemOrigin}
    (sc : SyntaxScope f) (hc : CallAt f q c) (ha : WrittenItem f q c a) :
    ExactCallTyping f q c (callTyping f q c a) := by
  refine ⟨rfl,rfl,actual_call_unit_written sc hc,rfl,rfl,rfl,rfl,rfl,ha,rfl,?_,?_⟩
  · intro i n h
    exact written_method_signatures sc h
  · intro i n
    exact uniqueWrittenRole_iff _ _

theorem original_prefix_exact {f : File} {q : Nat} {c : Call} {t : Tape} {a : ItemOrigin}
    (sc : SyntaxScope f) (hc : CallAt f q c) (ht : ExactTape f q c t)
    (ha : WrittenItem f q c a) : ExactPrefix f q c t (fromOrigin f q c a) := by
  refine ⟨⟨ht.actualCall.1,?_⟩,source_callTyping_exact sc hc ha,recursiveReceipts_exact sc,
    recursiveReceipts_nodup f,equations_exact f q c,intervals_exact f q c⟩
  rw [←ht.actualCall.1]
  exact ht.actualCall.2

theorem lower_of_exact_source {f : File} {q : Nat} {c : Call} {t : Tape}
    (sc : SyntaxScope f) (hc : CallAt f q c) (ht : ExactTape f q c t) :
    ∃ p, lower t = some p ∧ ExactPrefix f q c t p := by
  obtain ⟨a,loc,correct⟩ := itemOrigin_exact sc hc
  refine ⟨fromOrigin f q c a,?_,original_prefix_exact sc hc ht correct⟩
  have hcall := ht.actualCall.2
  cases got : t.atStatement t.callOwner with
  | none => simp [got] at hcall
  | some s =>
    have w : s.value = .invocation c := by
      simpa only [got,Option.map_some,Option.some.injEq] using hcall
    have got' : t.atStatement q = some s := by simpa only [ht.actualCall.1] using got
    simp only [lower,fileFromTape_exact ht,Option.bind_some,ht.actualCall.1,got',w,loc,Option.map_some]

/-- The original S2 goal, with exactly its original source premises.
In particular the caller does not supply a successful S1 tape, a typed
author, a role decision, or a positive model. -/
theorem frozen_surface_S2_goal : SurfaceS2Goal575 := by
  refine ⟨lower,?_⟩
  intro f q c sc hc
  let t := Emit574.emittedTape f q
  have ht : ExactTape f q c t := Emit574.executable_tape_has_every_original_field sc hc
  obtain ⟨p,h₀,h₁⟩ := lower_of_exact_source sc hc ht
  exact ⟨t,p,rfl,ht,h₀,h₁⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Lower576
