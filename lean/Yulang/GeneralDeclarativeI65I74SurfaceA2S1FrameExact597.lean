import Yulang.GeneralDeclarativeI65I74SurfaceA2S1Frame597

/-! Converse facts of the byte framing algorithm before any grammar test. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597

theorem takeFrame_exact_prefix {s w : Chars} {d : Delimiter}
    (hit : takeFrame s = some (w,d)) : s = w ++ d.spelling ∧ Interior w := by
  cases form : s with
  | nil => simp [form,takeFrame] at hit
  | cons c cs =>
    rw [form,takeFrame.eq_def] at hit
    by_cases e : c = '\n'
    · subst c
      simp only [ite_true] at hit
      cases cs with
      | nil =>
        simp only [Option.some.injEq,Prod.mk.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        exact ⟨rfl,Interior.empty⟩
      | cons k ks =>
        by_cases sep : k = '\n'
        · subst k
          simp only [ite_true,Option.some.injEq,Prod.mk.injEq] at hit
          obtain ⟨rfl,rfl⟩ := hit
          exact ⟨rfl,Interior.empty⟩
        · cases recd : takeFrame ks with
          | none => simp [sep,recd] at hit
          | some out =>
            obtain ⟨word,stop⟩ := out
            simp only [sep,ite_false,recd,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hit
            obtain ⟨rfl,rfl⟩ := hit
            have ih := takeFrame_exact_prefix recd
            exact ⟨congrArg (fun xs => '\n'::k::xs) ih.1,Interior.line sep ih.2⟩
    · cases recd : takeFrame cs with
      | none => simp [e,recd] at hit
      | some out =>
        obtain ⟨word,stop⟩ := out
        simp only [e,ite_false,recd,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        have ih := takeFrame_exact_prefix recd
        exact ⟨congrArg (List.cons c) ih.1,Interior.atom e ih.2⟩
termination_by s.length
decreasing_by all_goals simp_wf; simp [form] <;> omega

def interleaveLf : List Chars → Chars
  | [] => ['\n']
  | [s] => s ++ ['\n']
  | s::t::tail => s ++ '\n' :: '\n' :: interleaveLf (t::tail)

theorem scanFrames_produces_nonempty {fuel : Nat} {cs : Chars} {owners : List Chars}
    (h : scanFrames fuel cs = some owners) : owners ≠ [] := by
  cases fuel with
  | zero => simp [scanFrames] at h
  | succ fuel =>
    rw [scanFrames] at h
    cases found : takeFrame cs with
    | none => simp [found] at h
    | some pair =>
      obtain ⟨r,d⟩ := pair
      simp only [found,Option.bind_eq_bind,Option.bind_some] at h
      split at h
      · contradiction
      · cases d with
        | eof =>
          have eq := Option.some.inj h
          subst owners
          simp
        | more tail =>
          cases next : scanFrames fuel tail with
          | none => simp [next] at h
          | some x =>
            have eq : r::x = owners := by simpa [next] using h
            subst owners
            simp

theorem scanFrames_partitions_actual_source {fuel : Nat} {cs : Chars} {owners : List Chars}
    (h : scanFrames fuel cs = some owners) :
    cs = interleaveLf owners ∧ ∀ s ∈ owners, Interior s ∧ s ≠ [] := by
  induction fuel generalizing cs owners with
  | zero => simp [scanFrames] at h
  | succ fuel ih =>
    rw [scanFrames] at h
    cases found : takeFrame cs with
    | none => simp [found] at h
    | some pair =>
      obtain ⟨r,d⟩ := pair
      obtain ⟨covered,inside⟩ := takeFrame_exact_prefix found
      simp only [found,Option.bind_eq_bind,Option.bind_some] at h
      split at h
      · contradiction
      · rename_i notempty
        have nonnil : r ≠ [] := by rintro rfl; exact notempty rfl
        cases d with
        | eof =>
          have same := Option.some.inj h
          subst owners
          exact ⟨covered,fun s mem => by
            have eq : s = r := List.mem_singleton.mp mem
            subst s
            exact ⟨inside,nonnil⟩⟩
        | more tail =>
          cases next : scanFrames fuel tail with
          | none => simp [next] at h
          | some rest =>
            have hn := scanFrames_produces_nonempty next
            obtain ⟨shape,good⟩ := ih next
            simp only [next,Option.map_some,Option.some.injEq] at h
            subst owners
            refine ⟨?_,?_⟩
            · cases rest with
              | nil => contradiction
              | cons r₁ rs =>
                change cs = r ++ '\n' :: '\n' :: interleaveLf (r₁::rs)
                unfold Delimiter.spelling at covered
                rwa [←shape]
            · intro s mem
              rcases List.mem_cons.mp mem with eq | seen
              · subst s
                exact ⟨inside,nonnil⟩
              · exact good s seen

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597
