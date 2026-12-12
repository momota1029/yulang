import Fresh.EffectDefaultEffects

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults

variable {k : Nat} {le : Order k}

theorem Tree.Safe.weaken {A : Type} {t : Tree A} {row row' : List Op} {post : A → Prop}
    (h : Tree.Safe row post t) (sub : row ⊆ row') : Tree.Safe row' post t := by
  induction t with
  | fail => contradiction
  | done => exact h
  | request _ _ _ ih => exact ⟨sub h.1,fun x => ih x (h.2 x)⟩

theorem Field.select_safe (ok : Proper le) {Γ env r} {f : Field} {pair val}
    {d : Shape (Ref k)} {fields} (ctx : Valid le Γ env)
    (typed : Option.Rel (Term.Types le Γ) f.erase.fallback val)
    (decl : (f.erase.param pair val).Decl le)
    (accept : (f.erase.param pair val).Accepts le (fields f.label))
    (has : d.Has fields) (hit : Option.Rel (Holds le) (fields f.label) (r f.label)) :
    Tree.Safe (effectsFor d [f]) (Holds le (addr (pair true))) (f.select env r) := by
  have g := (Rhs.default_exact le Γ f.fallback val).mp typed
  cases e : r f.label <;> rw [e] at hit
  · cases h : fields f.label <;> rw [h] at hit accept
    · have present : val.isSome = true := accept
      obtain ⟨t,rfl⟩ := Option.isSome_iff_exists.mp present
      cases ef : f.fallback <;> rw [ef] at g
      · cases g
      · rename_i rhs
        cases g with
        | some ty =>
          have bound : rhs.events ⊆ effectsFor d [f] := fun o mem =>
            (effects_exact ..).mpr ⟨f,.head _,rhs,ef,mem,fields,has,h⟩
          rw [select,e,ef]
          exact (rhs.safe ok ctx ty bound).map fun _ => ok.up (decl.2.2 _ rfl)
    · cases hit
  · cases h : fields f.label <;> rw [h] at hit accept
    · cases hit
    · cases hit with
      | some mem =>
        rw [select,e]
        exact ok.up decl.2.1 (ok.up accept mem)

theorem capture_safe (ok : Proper le) {xs body Γ} {ps : List Field} {a sig env r vs z}
    {input : Input (Ref k)} (h : Defines le xs body Γ (ps.map Field.erase) a sig) (u : Unique a)
    (typed : Pattern.Typing sig.params le input.src)
    (applied : Applied sig.fn.nodes le sig.fn.root input.rest z)
    (related : Related le input.src r) (args : Each (Holds le) input.rest vs)
    (fits : input.rest.length ≤ xs.length) (ctx : Valid le Γ env) :
    Tree.Safe (effectsFor input.src ps)
      (Returned.Typed sig.fn.nodes le ⟨z,xs.length - input.rest.length⟩)
      (capture xs body r vs env ps) := by
  induction ps generalizing Γ env sig with
  | nil =>
    obtain ⟨t,b,rfl⟩ := h
    obtain ⟨ret,eq,mem⟩ := Returned.supply_safe ok ctx (curry_exact t xs a u) b applied args fits
    rw [capture,eq]
    exact mem
  | cons p ps ih =>
    obtain ⟨d,f,tail,rest,rfl⟩ := h
    obtain ⟨fields,has,rel⟩ := related
    obtain ⟨decl,all⟩ := typed
    have head := Field.select_safe (f := p) ok ctx f (decl _ (.head _))
      (all fields has _ (.head _)) has (rel p.label)
    have l : effectsFor input.src [p] ⊆ effectsFor input.src (p :: ps) := by
      simp only [effectsFor,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact fun _ mem => List.mem_append_left _ mem
    have r : effectsFor input.src ps ⊆ effectsFor input.src (p :: ps) :=
      fun _ mem => List.mem_append_right _ mem
    rw [capture]
    apply (head.weaken l).bind
    intro v b
    exact (ih (sig := tail) rest u.shifted ⟨fun _ m => decl _ (.tail _ m),
      fun w hw _ m => all w hw _ (.tail _ m)⟩ applied (extend ctx b)).weaken r

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults
