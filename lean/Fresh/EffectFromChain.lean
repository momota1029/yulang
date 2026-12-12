import Fresh.EffectFromCombine

/-! Results of earlier calls can be used by later arguments, default
    expressions and bodies. The scope is monomorphic. There is one
    saturation pass for the entire expression. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
variable {k : Nat} {S : Type}

namespace Program
variable (p : Program) (Γ : Context k) (a : Slots k p.count) (tag : Ref k)

def compileAt : Stage (Problem 0 k) :=
  match p.lowerAt Γ a tag with
  | none => .fail
  | some site => site.compile

theorem compiled (q) : p.compileAt Γ a tag = .ready q ↔
    ∃ site, p.lowerAt Γ a tag = some site ∧ site.compile = .ready q := by
  cases e : p.lowerAt Γ a tag <;> simp [compileAt,e]

theorem owned {q} (ok : p.compileAt Γ a tag = .ready q) : Owned a q.nodes := by
  obtain ⟨site,e,gen⟩ := (p.compiled ..).mp ok
  obtain ⟨⟨⟨sig,act⟩,cs⟩,g,rfl⟩ := Option.map_eq_some_iff.mp e
  have h := ((p.generateAt_exact Γ a tag (fun _ _ => True) sig act).mp
    ⟨cs,g,fun _ _ => trivial⟩).1
  obtain ⟨i,_,passed⟩ := (Stage.bound ..).mp gen
  unfold checkInput at passed
  split at passed
  · contradiction
  · obtain ⟨_,_,eq⟩ := (Stage.bound ..).mp passed
    cases eq
    exact Defines.owned h

theorem compileAt_exact (z s) (m : Graph 0 S) (v) :
    (∃ q, p.compileAt Γ a tag = .ready q ∧ q.focus = z ∧ q.Models s m v) ↔
      p.TypesAt Γ a tag z m v := by
  rw [← p.lowerAt_exact Γ a tag z s]
  constructor
  · rintro ⟨q,e,h,t⟩
    obtain ⟨site,b,c⟩ := (p.compiled ..).mp e
    exact ⟨site,b,(site.compile_exact ..).mp ⟨q,c,h,t⟩⟩
  · rintro ⟨site,b,h⟩
    obtain ⟨q,c,e,t⟩ := (site.compile_exact ..).mpr h
    exact ⟨q,(p.compiled ..).mpr ⟨site,b,c⟩,e,t⟩

theorem no_wait (u : Unique a) (fits : p.args.arity ≤ p.positional.length) :
    p.compileAt Γ a tag ≠ .wait := by
  rw [compileAt]
  split
  · exact fun h => by contradiction
  next e => exact p.settledAt Γ a u tag fits _ e

end Program

inductive Chain where
  | result (p : Program)
  | bind (name : Nat) (value : Program) (body : Chain)

namespace Chain

def count : Chain → Nat
  | .result p => p.count
  | .bind _ p b => p.count + b.count

def Fits : Chain → Prop
  | .result p => p.args.arity ≤ p.positional.length
  | .bind _ p b => p.args.arity ≤ p.positional.length ∧ b.Fits

def compile (Γ : Context k) (tag : Ref k) :
    (e : Chain) → Slots k e.count → Stage (Problem 0 k)
  | .result p, a => p.compileAt Γ a tag
  | .bind x p b, a =>
    (p.compileAt Γ (first a) tag).bind fun l =>
    (b.compile (put Γ x l.focus) tag (last a)).bind fun r =>
      .ready (combine l r)

def Types (m : Graph 0 S) (v : Ref k → S) (Γ : Context k) (tag : Ref k) :
    (e : Chain) → Slots k e.count → Ref k → Prop
  | .result p, a, z => p.TypesAt Γ a tag z m v
  | .bind x p b, a, z => ∃ t,
    p.TypesAt Γ (first a) tag t m v ∧ b.Types m v (put Γ x t) tag (last a) z

theorem owned (e : Chain) {Γ : Context k} {tag a q}
    (ok : e.compile Γ tag a = .ready q) : Owned a q.nodes := by
  induction e generalizing Γ q with
  | result p => exact p.owned _ _ _ ok
  | bind _ p _ ih =>
    rw [compile,Stage.bound] at ok
    obtain ⟨l,h,k⟩ := ok
    obtain ⟨r,m,eq⟩ := (Stage.bound ..).mp k
    cases eq
    exact combine_owned (p.owned _ _ _ h) (ih m)

end Chain
end Fresh.Effect.Branch.Regular.Nested.Args.Source
