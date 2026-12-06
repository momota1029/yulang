import Yulang.I137C663NormalString

namespace I137Prefix663

open I137Prefix661

/-- Scope, not a new Yulang grammar. Dash-document ownership depends on
the Rust parser context. Ordinary // already has its own lexical branch.
A quote immediately after a backslash needs the second close quote.
Unicode escape subgrammar is not simulated by this prefix trial. -/
def admitted (m : Region) (c : Char) (tail : List Char) : Bool :=
  match m with
  | .code => !(c == '-' && tail.head? == some '-')
  | .escaped =>
    (!(c == '"' && tail.head? != some '"')) &&
    (!(c == 'u' && tail.head? == some '{'))
  | _ => true

inductive ReadsScoped : State → List Char → State → Prop
  | done (s) : ReadsScoped s [] s
  | next {s t u : State} {c : Char} {cs rest : List Char} {e : Event} :
      admitted s.mode c cs = true →
      readEvent s.mode c cs = (e, rest) →
      LexStep s e t → ReadsScoped t rest u → ReadsScoped s (c::cs) u

def readScoped : Nat → State → List Char → Option State
  | _, s, [] => some s
  | 0, _, _::_ => none
  | fuel+1, s, c::cs => do
    if !admitted s.mode c cs then none else
      let (e, suffix) := readEvent s.mode c cs
      let t ← update s e
      readScoped fuel t suffix

theorem sound {fuel s xs t} (h : readScoped fuel s xs = some t) :
    ReadsScoped s xs t := by
  induction fuel generalizing s xs with
  | zero =>
    cases xs with
    | nil =>
      have e := Option.some.inj h
      subst t
      exact .done _
    | cons _ _ => contradiction
  | succ n ih =>
    cases xs with
    | nil =>
      have e := Option.some.inj h
      subst t
      exact .done _
    | cons c cs =>
      cases e : readEvent s.mode c cs with
      | mk tag rest =>
        cases a : admitted s.mode c cs with
        | false => simp [readScoped,a] at h
        | true =>
          have h' : (update s tag).bind (fun mid => readScoped n mid rest) = some t := by
            simpa [readScoped,a,e] using h
          obtain ⟨mid,b,d⟩ := Option.bind_eq_some_iff.mp h'
          exact .next a e (update_to_step b) (ih d)

theorem complete {s xs t} (h : ReadsScoped s xs t) (fuel : Nat)
    (bound : xs.length ≤ fuel) : readScoped fuel s xs = some t := by
  induction h generalizing fuel with
  | done s => cases fuel <;> rfl
  | @next s v u c cs rest tag ha htag hs _ ih =>
    cases fuel with
    | zero => simp at bound
    | succ n =>
      have le : rest.length ≤ cs.length := by
        simpa [htag] using read_remaining_le s.mode c cs
      have le' : rest.length ≤ n := by simp at bound; omega
      simp [readScoped,ha,htag,step_to_update hs,ih _ le']

theorem forget_scope {s xs t} (h : ReadsScoped s xs t) : Reads s xs t := by
  induction h with
  | done s => exact .done s
  | next _ e h _ ih => exact .next e h ih

def incomingRootScoped (pre : List Char) : Bool :=
  (pre.getLast? == some '\n') && (readScoped pre.length initial pre == some initial)

theorem incoming_scoped_exact (xs : List Char) :
    incomingRootScoped xs = true ↔ xs.getLast? = some '\n' ∧ ReadsScoped initial xs initial := by
  simp only [incomingRootScoped,Bool.and_eq_true,beq_iff_eq]
  exact and_congr_right fun _ => ⟨sound,fun h => complete h _ (Nat.le_refl _)⟩

theorem scoped_is_old_root {xs} (h : incomingRootScoped xs = true) : incomingRoot xs = true := by
  obtain ⟨lf,reads⟩ := (incoming_scoped_exact _).mp h
  exact (root_exact _).mpr ⟨lf,forget_scope reads⟩

/-- Both machines see the same full text. The old scope does not preserve
the escape-target test; the refined scope excludes it before accepting. -/
theorem whole_prefix_escape_contrast :
    let xs := ("my spare = " ++ String.ofList ['"','\\','"','x','"','\n']).toList
    incomingRoot xs = true ∧ incomingRootScoped xs = false := by decide +kernel

theorem safe_escape_and_nested_comments_preserved :
    let xs := ("// text \" (!\n/* 日 /* β */ gamma */\nmy spare = " ++
      String.ofList ['"','中','\\','"','"','\n']).toList
    incomingRootScoped xs = true := by decide +kernel

theorem dash_document_scope_not_silently_admitted :
    incomingRoot "-- text\n".toList = true ∧
    incomingRootScoped "-- text\n".toList = false := by decide +kernel


open I137NormalString663 in
/-- If a successful scoped traversal starting in a normal quoted body
ends outside that body, it reached the first Rust-model close on the
same tape. Neither recovery at a lone quote nor a skipped tail is allowed. -/
theorem scoped_quote_reaches_first_close {fuel xs stack endState}
    (h : readScoped fuel ⟨.quoted,stack⟩ xs = some endState)
    (out : endState.mode ≠ .quoted)
    (outEsc : endState.mode ≠ .escaped) :
    ∃ tail remaining, Written xs tail ∧
      readScoped remaining ⟨.code,stack⟩ tail = some endState := by
  induction fuel using Nat.strongRecOn generalizing xs with
  | ind fuel ih =>
    cases fuel with
    | zero =>
      cases xs with
      | nil => cases h; exact False.elim (out rfl)
      | cons c cs => contradiction
    | succ n =>
      cases xs with
      | nil => cases h; exact False.elim (out rfl)
      | cons c cs =>
        by_cases a : c = '"'
        · subst c
          exact ⟨cs,n,.close _,by simpa [readScoped,admitted,readEvent,update] using h⟩
        · by_cases b : c = '\\'
          · subst c
            cases n with
            | zero =>
              cases cs <;> simp [readScoped,admitted,readEvent,update] at h
              cases h
              exact False.elim (outEsc rfl)
            | succ n =>
              cases cs with
              | nil =>
                simp [readScoped,admitted,readEvent,update] at h
                cases h
                exact False.elim (outEsc rfl)
              | cons y ys =>
                by_cases cr : y = '\r'
                · subst y
                  simp [readScoped,admitted,readEvent,update] at h
                · by_cases lf : y = '\n'
                  · subst y
                    simp [readScoped,admitted,readEvent,update] at h
                  · by_cases quote : y = '"'
                    · subst y
                      cases ys with
                      | nil => contradiction
                      | cons d ds =>
                        by_cases second : d = '"'
                        · subst d
                          cases n with
                          | zero => contradiction
                          | succ m =>
                            exact ⟨ds,m,.quoteThenClose _,by
                              simpa [readScoped,admitted,readEvent,update] using h⟩
                        · simp [readScoped,admitted,readEvent,update,second] at h
                    · cases u : (y == 'u' && ys.head? == some '{') with
                      | true =>
                        simp [readScoped,admitted,readEvent,update,u] at h
                      | false =>
                        have hh : readScoped n ⟨.quoted,stack⟩ ys = some endState := by
                          simpa [readScoped,admitted,readEvent,update,cr,lf,quote,u] using h
                        obtain ⟨tail,m,write,hs⟩ := ih n (by omega) hh
                        have esc : oneEscape y ys = true := by
                          simp [oneEscape,quote,cr,lf,u]
                        exact ⟨tail,m,.escape esc write,hs⟩
          · by_cases p : c = '%' ∨ c = '\r' ∨ c = '\n'
            · simp [readScoped,admitted,readEvent,update,p] at h
            · have hh : readScoped n ⟨.quoted,stack⟩ cs = some endState := by
                simpa [readScoped,admitted,readEvent,update,p,a,b] using h
              obtain ⟨tail,m,write,hs⟩ := ih n (by omega) hh
              have full : textChar c = true := by
                simp [textChar,a,b,not_or] at p ⊢
                simpa [and_assoc] using p
              exact ⟨tail,m,.text full write,hs⟩

end I137Prefix663
