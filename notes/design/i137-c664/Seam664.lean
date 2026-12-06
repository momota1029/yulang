import Yulang.I137C663Prefix

namespace Seam664

open I137Prefix661 I137Prefix663

/-- The physical seam used by the terminal reader: the retained prefix
is empty or ends at LF. LF is never part of a two-character opener
or of the extra lookahead in the normal quote guard. -/
def SafeCut (xs : List Char) : Prop := xs = [] ∨ xs.getLast? = some '\n'

private theorem drop_safe {xs : List Char} (h : SafeCut xs) : SafeCut (xs.drop 1) := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons c xs =>
    cases xs with
    | nil => exact Or.inl rfl
    | cons d ds =>
      right
      simpa [List.getLast?_cons_cons] using h.resolve_left (by simp)

private theorem tail_safe {c : Char} {xs : List Char} (h : SafeCut (c::xs)) : SafeCut xs := by
  exact drop_safe h


private theorem event_stable {s : Region} {c : Char} {xs : List Char}
    (h : SafeCut (c :: xs)) (ys : List Char) :
    readEvent s c (xs ++ ys) = Prod.map id (· ++ ys) (readEvent s c xs) := by
  cases xs with
  | nil =>
    have e : c = '\n' := by simpa using h.resolve_left (by simp)
    subst c
    cases s <;> simp [readEvent,Prod.map]
  | cons x xs =>
    cases xs with
    | nil =>
      have e : x = '\n' := by simpa using h.resolve_left (by simp)
      subst x
      cases ys with
      | nil => cases ev : readEvent s c ['\n'] <;> simp [ev,Prod.map]
      | cons y ys =>
        cases s <;> simp [readEvent,Prod.map]
        all_goals repeat' (first | rfl | split)
    | cons y rest =>
      cases s <;> simp [readEvent,Prod.map]
      all_goals repeat' (first | rfl | split)

private theorem admission_stable {s : Region} {c : Char} {xs : List Char}
    (h : SafeCut (c :: xs)) (ys : List Char) :
    admitted s c (xs ++ ys) = admitted s c xs := by
  cases xs with
  | nil =>
    have e : c = '\n' := by simpa using h.resolve_left (by simp)
    subst c
    cases s <;> simp [admitted]
  | cons x xs => cases s <;> rfl

private theorem remaining_safe {s : Region} {c : Char} {xs rest : List Char} {e : Event}
    (h : SafeCut (c :: xs)) (read : readEvent s c xs = (e,rest)) : SafeCut rest := by
  have hs := tail_safe h
  have v : (readEvent s c xs).2 = xs ∨ (readEvent s c xs).2 = xs.drop 1 := by
    cases s <;> simp only [readEvent]
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inr rfl
        · split
          · exact Or.inr rfl
          · split
            · exact Or.inr rfl
            · split
              · exact Or.inl rfl
              · split <;> exact Or.inl rfl
    · exact Or.inl True.intro
    · split
      · exact Or.inr rfl
      · split
        · exact Or.inr rfl
        · exact Or.inl rfl
    · exact Or.inl True.intro
    · exact Or.inl True.intro
  rw [read] at v
  change rest = xs ∨ rest = xs.drop 1 at v
  rcases v with h | h
  · simpa only [h] using hs
  · simpa only [h] using drop_safe hs

/-- Appending any original tail after a safe physical cut preserves
every scoped prefix step and its exact remainder. No restriction on
what the appended tail itself does is needed. -/
theorem append_after_lf {s t u : State} {xs ys : List Char}
    (pre : ReadsScoped s xs t) (safe : SafeCut xs)
    (post : ReadsScoped t ys u) : ReadsScoped s (xs ++ ys) u := by
  induction pre with
  | done _ => simpa using post
  | @next s' v u' c cs remain e ha ev hs step ih =>
    apply ReadsScoped.next (t:=v) (e:=e) (rest:=remain ++ ys)
    · change admitted s'.mode c (cs ++ ys) = true
      rw [admission_stable safe ys]
      exact ha
    · change readEvent s'.mode c (cs ++ ys) = (e,remain ++ ys)
      rw [event_stable safe ys,ev]
      rfl 
    · exact hs
    · exact ih (remaining_safe safe ev) post

theorem append_code_after_checked_root {xs ys : List Char} {state : State}
    (prefixOk : incomingRootScoped xs = true) (terminal : ReadsScoped initial ys state) :
    readScoped (xs ++ ys).length initial (xs ++ ys) = some state := by
  obtain ⟨lf,steps⟩ := (incoming_scoped_exact xs).mp prefixOk
  exact complete (append_after_lf steps (.inr lf) terminal) _ (Nat.le_refl _)


/-- Conversely, a run on the original concatenation really passed
through a state at this LF seam. In particular an opening comment
cannot consume the last LF along with a following source character. -/
theorem split_at_lf {s u : State} {xs ys : List Char} (safe : SafeCut xs)
    (joined : ReadsScoped s (xs ++ ys) u) :
    ∃ t, ReadsScoped s xs t ∧ ReadsScoped t ys u := by
  cases xs with
  | nil => exact ⟨s, .done s, by simpa using joined⟩
  | cons c cs =>
    change ReadsScoped s (c :: (cs ++ ys)) u at joined
    cases joined with
    | next rawAllow rawEvent st restRun =>
      obtain ⟨e,r,h⟩ : ∃ e r, readEvent s.mode c cs = (e,r) := ⟨_,_,rfl⟩
      rw [event_stable safe ys,h] at rawEvent
      have p := Prod.mk.inj rawEvent
      rcases p with ⟨rfl,rfl⟩
      have hsmall : r.length < (c::cs).length := by
        have hle := read_remaining_le s.mode c cs
        rw [h] at hle
        simp only [List.length_cons] at *
        omega
      have rs : SafeCut r := remaining_safe safe h
      obtain ⟨t,hpre,hpost⟩ := split_at_lf rs restRun
      have allow : admitted s.mode c cs = true := by
        rwa [admission_stable safe ys] at rawAllow
      exact ⟨t,.next allow h st hpre,hpost⟩
termination_by xs.length

theorem deterministic_read {s t u : State} {xs : List Char}
    (h : ReadsScoped s xs t) (h' : ReadsScoped s xs u) : t = u :=
  Option.some.inj ((complete h _ (Nat.le_refl _)).symm.trans
    (complete h' _ (Nat.le_refl _)))

theorem protected_cut_iff (s u : State) (xs ys : List Char) (safe : SafeCut xs) :
    ReadsScoped s (xs ++ ys) u ↔
      ∃ t, (ReadsScoped s xs t ∧ ReadsScoped t ys u) ∧
        ∀ z, (ReadsScoped s xs z ∧ ReadsScoped z ys u) → z = t := by
  constructor
  · intro h
    obtain ⟨t,hp,hq⟩ := split_at_lf safe h
    exact ⟨t,⟨hp,hq⟩,fun _ h' => deterministic_read h'.1 hp⟩
  · rintro ⟨t,⟨hp,hq⟩,_⟩
    exact append_after_lf hp safe hq

/-- At a byte-zero normal root seam, the whole-source scoped execution
returns the same final state as execution on the suffix alone. The
explicit LF is needed only on the *retained* prefix, not on the suffix. -/
theorem exact_after_root_lf {xs ys : List Char} {u : State}
    (prefixOk : incomingRootScoped xs = true) :
    readScoped (xs ++ ys).length initial (xs ++ ys) = some u ↔
       readScoped ys.length initial ys = some u := by
  obtain ⟨e,pre⟩ := (incoming_scoped_exact _).mp prefixOk
  constructor
  · intro h
    obtain ⟨t,ht,tail⟩ := split_at_lf (.inr e) (sound h)
    cases deterministic_read ht pre
    exact complete tail _ (Nat.le_refl _)
  · intro h
    exact complete (append_after_lf pre (.inr e) (sound h)) _ (Nat.le_refl _)

theorem unsafe_cut_has_counterexample :
    readScoped 1 initial ['/'] = some initial ∧
      readScoped 1 initial ['*'] = some initial ∧
      readScoped 2 initial ['/','*'] = some ⟨.block 0,[]⟩ := by decide +kernel

end Seam664

#print axioms Seam664.append_after_lf
#print axioms Seam664.append_code_after_checked_root
#print axioms Seam664.unsafe_cut_has_counterexample

#print axioms Seam664.split_at_lf
#print axioms Seam664.protected_cut_iff
#print axioms Seam664.exact_after_root_lf
