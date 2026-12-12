import Fresh.EffectPolyDeclare

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly
open Yulang
variable {k : Nat} {S : Type} {le : Order k}


namespace Lambda
variable (f : Lambda) (Γ caller : Context k) (a : Slots k f.count)
    (tag : Ref k) (args : Arguments)

def generate : Build k (Signature k × Actual k) :=
  Build.bind (defineFn f.positional f.body Γ f.params a) fun sig =>
  Build.bind (args.generate caller empty tag) fun act =>
  Build.pure (sig,act)

theorem generate_exact (r : Order k) (sig act) :
    Build.Yields r (f.generate Γ caller a tag args) (sig,act) ↔
      Defines r f.positional f.body Γ f.params a sig ∧
      args.Types r caller empty tag act := by
  simp only [generate,Build.bind_iff,Build.pure_iff,define_exact,Arguments.exact,Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,_,t,rfl,rfl⟩
    exact ⟨h,t⟩
  · exact fun h => ⟨_,h.1,_,h.2,rfl,rfl⟩

def compile : Stage (Problem 0 k) :=
  match f.generate Γ caller a tag args with
  | none => .fail
  | some ((sig,act),cs) =>
    (Site.mk (seed sig.fn.nodes sig.fn.root cs) sig.params act.view act.call).compile

theorem compiled (q) : f.compile Γ caller a tag args = .ready q ↔
    ∃ sig act cs, f.generate Γ caller a tag args = some ((sig,act),cs) ∧
      (Site.mk (seed sig.fn.nodes sig.fn.root cs) sig.params act.view act.call).compile =
        .ready q := by
  cases eq : f.generate Γ caller a tag args with
  | none => simp [compile,eq]
  | some pair => obtain ⟨⟨sig,act⟩,cs⟩ := pair
                 simp [compile,eq]
                 constructor
                 · exact fun h => ⟨_,_,_,⟨⟨rfl,rfl⟩,rfl⟩,h⟩
                 · rintro ⟨_,_,_,⟨⟨rfl,rfl⟩,rfl⟩,h⟩
                   exact h

theorem owned {q} (ok : f.compile Γ caller a tag args = .ready q) : Owned a q.nodes := by
  obtain ⟨sig,act,cs,eq,gen⟩ := (f.compiled ..).mp ok
  have h := ((f.generate_exact Γ caller a tag args (fun _ _ => True) sig act).mp
    ⟨cs,eq,fun _ _ => trivial⟩).1
  obtain ⟨i,_,passed⟩ := (Stage.bound ..).mp gen
  unfold checkInput at passed
  split at passed
  · contradiction
  · obtain ⟨_,_,e⟩ := (Stage.bound ..).mp passed
    cases e
    exact h.owned

def entry (q : Problem 0 k) : Entry k :=
  ⟨q.nodes,⟨q.focus,f.positional.length - args.arity⟩⟩

theorem instantiate (s) (m : Graph 0 S) (v) (slot) :
    (∃ q, f.compile Γ caller a tag args = .ready q ∧ q.Models s m v ∧
      f.entry args q = slot) ↔ f.Instance Γ caller a tag args m v slot := by
  constructor
  · rintro ⟨q,ok,sat,rfl⟩
    obtain ⟨sig,act,cs,eq,gen⟩ := (f.compiled ..).mp ok
    obtain ⟨i,used,⟨real,_,base,_⟩,fields,app⟩ :=
      (Site.compile_exact ..).mp ⟨q,gen,rfl,sat⟩
    obtain ⟨df,atyp⟩ := (f.generate_exact ..).mp ⟨cs,eq,base⟩
    refine ⟨sig,act,i,q.focus,df,atyp,used,real,fields,app,?_⟩
    obtain ⟨_,_,passed⟩ := (Stage.bound ..).mp gen
    unfold checkInput at passed
    split at passed
    · contradiction
    · obtain ⟨_,_,e⟩ := (Stage.bound ..).mp passed
      cases e
      rfl
  · rintro ⟨sig,act,i,z,df,atyp,used,real,fields,app,rfl⟩
    obtain ⟨cs,gen,base⟩ := (f.generate_exact ..).mpr ⟨df,atyp⟩
    let site := Site.mk (seed sig.fn.nodes sig.fn.root cs) sig.params act.view act.call
    obtain ⟨q,e,rfl,sat⟩ := (site.compile_exact z s m v).mpr
      ⟨i,used,(seed_exact ..).mpr ⟨real,base⟩,fields,app⟩
    refine ⟨q,(f.compiled ..).mpr ⟨sig,act,cs,gen,e⟩,sat,?_⟩
    obtain ⟨_,_,passed⟩ := (Stage.bound ..).mp e
    unfold checkInput at passed
    split at passed
    · contradiction
    · obtain ⟨_,_,h⟩ := (Stage.bound ..).mp passed
      cases h
      rfl

end Lambda
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly
