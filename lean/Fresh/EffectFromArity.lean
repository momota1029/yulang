import Fresh.EffectFromPrincipal

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
variable {k : Nat}

/-- Only positionals consume the curried suffix. -/
def Arguments.arity : Arguments → Nat
  | .ordinary (.c xs) => (positions xs).length
  | .ordinary (.direct xs) => xs.length
  | .explicit _ xs _ => xs.length

def Ready (n : Nat) (ps : Pattern (Ref k)) (act : Actual k) :=
  prepare ps act.view act.call = .fail ∨
    ∃ i, prepare ps act.view act.call = .ready i ∧ i.rest.length = n

theorem ordinary_ready (ps : Pattern (Ref k)) (ys : List (Arg (Ref k))) :
    Ready (positions ys).length ps (ordinary (.c ys)) := by
  change prepare ps (fun _ => .other) (.c ys) = .fail ∨
    ∃ i, prepare ps (fun _ => .other) (.c ys) = .ready i ∧ i.rest.length = _
  by_cases h : names ys = []
  · generalize eq : (positions ys).length = n
    rw [all_pos ys h]
    cases e : positions ys with
    | nil => exact .inl rfl
    | cons a xs =>
      rw [e] at eq
      simp only [by_position]
      cases Pattern.optional ps <;> simp [eq]
  · exact .inr ⟨_,named _ _ _ h,rfl⟩

theorem Each.length {A B : Type} {r : A → B → Prop} {xs ys}
    (h : Each r xs ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Each]
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons => exact congrArg Nat.succ (ih h.2)

theorem positions_length {le : Order k} {Γ xs ys}
    (h : Each (ArgType le Γ) xs ys) : (positions ys).length = (positions xs).length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Each,positions]
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      have k := h.1.1
      have rest := ih h.2
      cases a <;> cases b <;> simp [key] at k
      · exact congrArg Nat.succ rest
      · exact rest

theorem Arguments.ready {le : Order k} {Γ Δ token act} {args : Arguments}
    (h : args.Types le Γ Δ token act) (ps) : Ready args.arity ps act := by
  cases args with
  | ordinary call =>
    cases call with
    | c =>
      obtain ⟨ys,eq,rfl⟩ := h
      rw [arity,← positions_length eq]
      exact ordinary_ready ps ys
    | direct =>
      obtain ⟨ys,_,rfl⟩ := h
      cases ys <;> exact .inl rfl
  | explicit r xs dir =>
    obtain ⟨d,_,ys,eq,rfl⟩ := h
    refine .inr ⟨⟨d,ys⟩,?_,eq.length⟩
    cases dir with
    | true => simp [written,prepare,takeRecord]
    | false =>
      simp only [written,Bool.false_eq_true,↓reduceIte,by_position]

theorem Spine.walkable {ns : Nodes 0 k} {t xs a f} (h : Spine ns t xs a f)
    {vs : List (Ref k)} (fits : vs.length ≤ xs.length) : ∃ r, walk ns f vs = .ready r := by
  induction xs generalizing f vs with
  | nil =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero fits)
    subst vs
    exact ⟨_,rfl⟩
  | cons _ xs ih =>
    cases vs with
    | nil => exact ⟨_,rfl⟩
    | cons y ys =>
      obtain ⟨_,eq,rest⟩ := h
      obtain ⟨r,s⟩ := ih rest (Nat.le_of_succ_le_succ fits)
      simp only [walk,eq,s]
      exact ⟨_,rfl⟩

theorem Defines.spine_ok {le : Order k} {xs body Γ ps a r}
    (h : Defines le xs body Γ ps a r) (u : Unique a) :
    ∃ t b, Spine r.fn.nodes t xs b r.fn.root := by
  induction ps generalizing Γ r with
  | nil =>
    obtain ⟨t,_,rfl⟩ := h
    exact ⟨_,_,curry_exact t xs a u⟩
  | cons _ _ ih =>
    obtain ⟨_,_,_,rest,rfl⟩ := h
    have done := ih rest u.shifted
    exact done

namespace Program

theorem settledAt (p : Program) (Γ : Context k) (a : Slots k p.count) (u : Unique a)
    (tag : Ref k) (fits : p.args.arity ≤ p.positional.length)
    (site) (ok : p.lowerAt Γ a tag = some site) : site.compile ≠ .wait := by
  obtain ⟨⟨⟨sig,act⟩,cs⟩,gen,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨defn,actual⟩ := (p.generateAt_exact Γ a tag (fun _ _ => True) sig act).mp
    ⟨cs,gen,fun _ _ => trivial⟩
  obtain ⟨_,_,path⟩ := defn.spine_ok u
  let q : Problem 0 k := ⟨sig.fn.nodes,{output := .zero,base := cs},sig.fn.root⟩
  change (prepare sig.params act.view act.call).bind (checkInput q sig.params) ≠ .wait
  rcases Arguments.ready actual sig.params with bad|⟨i,b,len⟩
  · rw [bad]; exact fun h => by contradiction
  have walkable : ∃ r, walk q.nodes q.focus i.rest = .ready r :=
    path.walkable (len ▸ fits)
  obtain ⟨r,w⟩ := walkable
  rw [b,Stage.bind,checkInput]
  cases translate (Pattern.generate sig.params i.src) <;> simp [w,Stage.bind]

theorem settled (p : Program) (fits : p.args.arity ≤ p.positional.length)
    (site) (ok : p.lower = some site) : site.compile ≠ .wait :=
  p.settledAt empty (fresh p.count) (unique _) (token p.count) fits site ok

theorem within_arity (p : Program) (fits : p.args.arity ≤ p.positional.length) :
    p.infer = .fail ↔ ¬ p.HasSolution := p.rejects (p.settled fits)

end Program
end Fresh.Effect.Branch.Regular.Nested.Args.Source
