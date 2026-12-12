import Fresh.EscapeInference

/-! Forming the function may forward an effect. Applying the function
    can perform the original effects again, including a handled one. -/
namespace Fresh.Effect.Branch.Escape
variable {n : Nat}

abbrev FunctionValue (n : Nat) := Value → Run n
abbrev Creation (n : Nat) := Trace n (Option (FunctionValue n))

def close (b : Term n) (σ : Store n) : FunctionValue n := fun v => b.run (σ.put v)

def Source.handle (p : Source n) : Run n → Creation n
  | .ret x => .ret (x.map fun v => close p.normal (({} : Store n).put v))
  | .ask o x k =>
    match p.rules.find? (·.accepts o x) with
    | some r => .ret (some (close r.body ((({} : Store n).push k).put (payload x))))
    | none => .ask o x fun i => p.handle (k i)

def Source.run (p : Source n) := p.handle (p.action.run {})

def Signature.Safe (s : Signature n) (d : Domain) (t : Creation n) :=
  t.Fits (denotes s.now) (fun a =>
    ∃ f, a = some f ∧ ∀ v, point v ∈ d → s.later.OK (f v))

theorem Rule.captures (r : Rule n) {o x} (h : r.accepts o x = true) :
    point (payload x) ∈ r.domain := by
  cases e : r.literal with
  | none => rw [domain,e]; exact bit_mem _
  | some b =>
    simp [accepts,e] at h
    simp [domain,e,payload,point,h.2]

theorem forwarded {rs : List (Rule n)} {o x row} (m : o ∈ row)
    (miss : rs.find? (·.accepts o x) = none) : o ∈ residual rs row := by
  refine List.mem_filter.mpr ⟨m,?_⟩
  simp only [Bool.not_eq_true',List.any_eq_false]
  intro r mem
  have a := List.find?_eq_none.mp miss r mem
  cases e : r.literal with
  | none => simpa [Rule.accepts,e] using a
  | some b => simp

theorem Arms.selected {s : Summary n} {d rs t} (ok : Arms s d rs t)
    {r} (m : r ∈ rs) {σ} (valid : Valid (r.ctx s d) σ) : t.OK (r.body.run σ) := by
  induction ok with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp m with rfl|tail
    · exact (r.body.safety h valid).left _
    · exact (ih tail).right _

theorem safe {p : Source n} {d out} (ty : p.Typing d out) :
    out.Safe d p.run := by
  obtain ⟨_,s,a,b,act,norm,rules,rfl⟩ := ty
  have init : Valid (n := n) {} {} := by simp [Valid]
  suffices ok : ∀ t, s.OK t → (Signature.mk (residual p.rules s.row) (a.merge b)).Safe d
      (p.handle t) from ok _ (p.action.safety act init)
  intro t
  induction t with
  | ret =>
    rintro ⟨v,rfl,m⟩
    refine ⟨_,rfl,fun x mem => ?_⟩
    exact (p.normal.safety norm ((init.put m).put mem)).left _
  | ask o x k ih =>
    intro ok
    rw [Source.handle]
    cases eq : p.rules.find? (·.accepts o x) with
    | none => exact ⟨forwarded ok.1 eq,fun i => ih i (ok.2 i)⟩
    | some r =>
      have hits : r.accepts o x = true := List.find?_some (p := fun a : Rule n => a.accepts o x) eq
      have cap := r.captures hits
      refine ⟨_,rfl,fun v mem => ?_⟩
      exact (rules.selected (List.mem_of_find?_eq_some eq)
        (((init.push ok.2).put cap).put mem)).right _

end Fresh.Effect.Branch.Escape
