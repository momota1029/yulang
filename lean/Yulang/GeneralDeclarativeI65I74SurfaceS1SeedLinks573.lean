import Yulang.GeneralDeclarativeI65I74SurfaceS1TapeProbe573

set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.ProbeExact573
open SurfaceA1Goal570.Positive
open Probe573

private theorem finite_seed_read (i : Nat) (x : Statement) (read : atStmt seedFile i = some x) :
    (i = 0 ∧ x = (.enum "seed" "one")) ∨
    (i = 1 ∧ x = (.enum "stone" "pebble")) ∨
    (i = 2 ∧ x = (.role "ShowAtom" "a" "x" "show_atom" ⟨59,85⟩)) ∨
    (i = 3 ∧ x = (.implementation seedImpl0)) ∨
    (i = 4 ∧ x = (.implementation seedImpl1)) ∨
    (i = 5 ∧ x = (.role "ShowPack" "a" "x" "show_pack" ⟨213,239⟩)) ∨
    (i = 6 ∧ x = (.implementation seedImpl2)) ∨
    (i = 7 ∧ x = (.role "Keep" "a" "x" "keep" ⟨339,360⟩)) ∨
    (i = 8 ∧ x = (.implementation seedImpl3)) ∨
    (i = 9 ∧ x = (.recursive ⟨"loop","n",⟨428,442⟩,"next","loop","n"⟩)) ∨
    (i = 10 ∧ x = (.invocation seedCall)) := by
  have bound : i < 11 := by
    cases h : seedFile.statements[i]? with
    | none => simp [atStmt,h] at read
    | some r => exact ((List.getElem?_eq_some_iff.mp h).choose : i < seedFile.statements.length)
  have present : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases present with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl ⟨rfl,(Option.some.inj (show some (.enum "seed" "one") = some x from read)).symm⟩
  · exact .inr ( .inl ⟨rfl,(Option.some.inj (show some (.enum "stone" "pebble") = some x from read)).symm⟩)
  · exact .inr ( .inr ( .inl ⟨rfl,(Option.some.inj (show some (.role "ShowAtom" "a" "x" "show_atom" ⟨59,85⟩) = some x from read)).symm⟩))
  · exact .inr ( .inr ( .inr ( .inl ⟨rfl,(Option.some.inj (show some (.implementation seedImpl0) = some x from read)).symm⟩)))
  · exact .inr ( .inr ( .inr ( .inr ( .inl ⟨rfl,(Option.some.inj (show some (.implementation seedImpl1) = some x from read)).symm⟩))))
  · exact .inr ( .inr ( .inr ( .inr ( .inr ( .inl ⟨rfl,(Option.some.inj (show some (.role "ShowPack" "a" "x" "show_pack" ⟨213,239⟩) = some x from read)).symm⟩)))))
  · exact .inr ( .inr ( .inr ( .inr ( .inr ( .inr ( .inl ⟨rfl,(Option.some.inj (show some (.implementation seedImpl2) = some x from read)).symm⟩))))))
  · exact .inr ( .inr ( .inr ( .inr ( .inr ( .inr ( .inr ( .inl ⟨rfl,(Option.some.inj (show some (.role "Keep" "a" "x" "keep" ⟨339,360⟩) = some x from read)).symm⟩)))))))
  · exact .inr ( .inr ( .inr ( .inr ( .inr ( .inr ( .inr ( .inr ( .inl ⟨rfl,(Option.some.inj (show some (.implementation seedImpl3) = some x from read)).symm⟩))))))))
  · exact .inr ( .inr ( .inr ( .inr ( .inr ( .inr ( .inr ( .inr ( .inr ( .inl ⟨rfl,(Option.some.inj (show some (.recursive ⟨"loop","n",⟨428,442⟩,"next","loop","n"⟩) = some x from read)).symm⟩)))))))))
  · exact .inr ( .inr ( .inr ( .inr ( .inr ( .inr ( .inr ( .inr ( .inr ( .inr ( ⟨rfl,(Option.some.inj (show some (.invocation seedCall) = some x from read)).symm⟩))))))))))

private theorem finite_seed_role (i : Nat) (n m : String) (ok : RoleAt seedFile i n m) :
    (i = 2 ∧ n = "ShowAtom" ∧ m = "show_atom") ∨
    (i = 5 ∧ n = "ShowPack" ∧ m = "show_pack") ∨
    (i = 7 ∧ n = "Keep" ∧ m = "keep") := by
  obtain ⟨b,r,span,read⟩ := ok
  have h := finite_seed_read _ _ read
  simp only [reduceCtorEq, Statement.role.injEq, and_false, false_or, or_false] at h
  rcases h with ⟨i,n,_,_,m,_⟩|⟨i,n,_,_,m,_⟩|⟨i,n,_,_,m,_⟩
  · exact .inl ⟨i,n,m⟩
  · exact .inr (.inl ⟨i,n,m⟩)
  · exact .inr (.inr ⟨i,n,m⟩)

private theorem finite_seed_impl (i : Nat) (d : Impl) (ok : ImplAt seedFile i d) :
    (i = 3 ∧ d = seedImpl0) ∨ (i = 4 ∧ d = seedImpl1) ∨
      (i = 6 ∧ d = seedImpl2) ∨ (i = 8 ∧ d = seedImpl3) := by
  have h := finite_seed_read _ _ ok
  simpa only [reduceCtorEq, Statement.implementation.injEq, and_false, false_or, or_false] using h

private theorem finite_seed_enum (i : Nat) (n : String) (ok : DeclTypeAt seedFile i n) :
    (i = 0 ∧ n = "seed") ∨ (i = 1 ∧ n = "stone") := by
  obtain ⟨tag,ok⟩ := ok
  have h := finite_seed_read _ _ ok
  simp only [reduceCtorEq, Statement.enum.injEq, and_false, or_false] at h
  exact h.elim (fun ⟨e,n,_⟩ => .inl ⟨e,n⟩) (fun ⟨e,n,_⟩ => .inr ⟨e,n⟩)

private theorem finite_seed_rec (i : Nat) (r : RecBinder) (ok : RecAt seedFile i r) : i = 9 := by
  have h := finite_seed_read _ _ ok
  simp only [reduceCtorEq, Statement.recursive.injEq, and_false, false_or, or_false] at h
  exact h.1

private theorem finite_seed_call (i : Nat) (c : Call) (ok : CallAt seedFile i c) :
    i = 10 ∧ c = seedCall := by
  have h := finite_seed_read _ _ ok
  simpa only [reduceCtorEq, Statement.invocation.injEq, and_false, false_or, or_false] using h

private def spine : List Link :=
  [⟨3,.implRole,2⟩,⟨3,.rigidHead,0⟩,⟨4,.implRole,2⟩,⟨4,.rigidHead,1⟩,
   ⟨6,.implRole,5⟩,⟨6,.whereRole,2⟩,⟨6,.whereBinder,6⟩,⟨8,.implRole,7⟩,
   ⟨9,.selfCallee,9⟩,⟨9,.selfArgument,9⟩,⟨10,.methodRole,5⟩,⟨10,.receiverSource,0⟩]

private theorem every_exact_seed_link_is_original (a : Link) (ha : a ∈ spine) : OriginalLink seedFile a := by
  simp only [spine,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨seedImpl0,rfl,"a","x",⟨59,85⟩,rfl⟩
  · exact ⟨seedImpl0,"seed",rfl,rfl,"one",rfl⟩
  · exact ⟨seedImpl1,rfl,"a","x",⟨59,85⟩,rfl⟩
  · exact ⟨seedImpl1,"stone",rfl,rfl,"pebble",rfl⟩
  · exact ⟨seedImpl2,rfl,"a","x",⟨213,239⟩,rfl⟩
  · exact ⟨seedImpl2,⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩,rfl,rfl,"show_atom","a","x",⟨59,85⟩,rfl⟩
  · exact ⟨seedImpl2,⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩,rfl,rfl,rfl,rfl⟩
  · exact ⟨seedImpl3,rfl,"a","x",⟨339,360⟩,rfl⟩
  · exact ⟨⟨"loop","n",⟨428,442⟩,"next","loop","n"⟩,rfl,rfl,rfl⟩
  · exact ⟨⟨"loop","n",⟨428,442⟩,"next","loop","n"⟩,rfl,rfl,rfl⟩
  · exact ⟨seedCall,"ShowPack",rfl,"a","x",⟨213,239⟩,rfl⟩
  · exact ⟨seedCall,rfl,.inl List.mem_cons_self⟩

private theorem original_seed_link_is_in_full_lexical_roster (a : Link)
    (h : OriginalLink seedFile a) : a ∈ spine := by
  rcases a with ⟨owner,site,target⟩
  cases site
  case implRole =>
    obtain ⟨d,seen,role⟩ := h
    have a := finite_seed_impl _ _ seen
    have b := finite_seed_role _ _ _ role
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases b with ⟨rfl,n,m⟩|⟨rfl,n,m⟩|⟨rfl,n,m⟩ <;>
      first | contradiction | decide +kernel
  case rigidHead =>
    obtain ⟨d,n,seen,head,enum⟩ := h
    have a := finite_seed_impl _ _ seen
    have b := finite_seed_enum _ _ enum
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      first | contradiction | decide +kernel
  case whereRole =>
    obtain ⟨d,c,seen,which,m,role⟩ := h
    have a := finite_seed_impl _ _ seen
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> try contradiction
    have e : c = ⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩ :=
      (Option.some.inj (show some _ = some c from which)).symm
    subst c
    have b := finite_seed_role _ _ _ role
    rcases b with ⟨rfl,n,m⟩|⟨rfl,n,m⟩|⟨rfl,n,m⟩ <;>
      first | contradiction | decide +kernel
  case whereBinder =>
    obtain ⟨d,c,seen,which,bind,equal⟩ := h
    have a := finite_seed_impl _ _ seen
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> try contradiction
    change target = 6 at equal
    subst target
    decide +kernel
  case selfCallee =>
    obtain ⟨r,seen,name,equal⟩ := h
    have e : owner = 9 := finite_seed_rec owner r seen
    subst owner
    change target = 9 at equal
    subst target
    decide +kernel
  case selfArgument =>
    obtain ⟨r,seen,name,equal⟩ := h
    have e : owner = 9 := finite_seed_rec owner r seen
    subst owner
    change target = 9 at equal
    subst target
    decide +kernel
  case methodRole =>
    obtain ⟨c,n,seen,role⟩ := h
    obtain ⟨rfl,rfl⟩ := finite_seed_call _ _ seen
    have e := finite_seed_role _ _ _ role
    rcases e with ⟨rfl,n,m⟩|⟨rfl,n,m⟩|⟨rfl,n,m⟩ <;>
      first | contradiction | decide +kernel
  case receiverSource =>
    obtain ⟨c,seen,source⟩ := h
    obtain ⟨rfl,rfl⟩ := finite_seed_call _ _ seen
    change (Sum.inl target : Nat ⊕ Nat) ∈ [.inl 0] ∨
      (Sum.inr target : Nat ⊕ Nat) ∈ [.inl 0] ∧ target < 10 at source
    rcases source with positive|⟨impossible,_⟩
    · have e := Sum.inl.inj (List.mem_singleton.mp positive)
      subst target
      decide +kernel
    · cases List.mem_singleton.mp impossible

theorem seed_probe_has_every_original_lexical_reference (a : Link) :
    a ∈ seedTapeProbe.links ↔ OriginalLink seedFile a :=
  ⟨every_exact_seed_link_is_original a,original_seed_link_is_in_full_lexical_roster a⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.ProbeExact573
