import Fresh.CaseDynamic

/-! Infer all open uses together, then read the input representations
    of each use from the same witness. An unresolved representation
    never invalidates the common typing. -/
namespace Fresh.Effect.Branch.CaseTable.Instances
open Interval
open Regular.Nested.Args.Source.Link (Scalar)

def infer (f : Definition) (sites base d) :=
  (compile f).bind fun t => Center.solve d (system t sites base)

theorem exact (f : Definition) (sites base d) :
    (∃ ρ, infer f sites base d = some ρ) ↔ ∃ ρ, Accepts f sites base d ρ := by
  rw [← complete]
  simp only [infer,solve,Option.bind_eq_some_iff,Option.map_eq_some_iff]
  exact ⟨fun ⟨ρ,t,h,w⟩ => ⟨_,t,h,ρ,w,rfl⟩,fun ⟨_,t,h,ρ,w,_⟩ => ⟨ρ,t,h,w⟩⟩

theorem sound {f : Definition} {sites base d ρ} (ok : infer f sites base d = some ρ) :
    Accepts f sites base d ρ := by
  obtain ⟨t,h,w⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,rfl⟩ := (compile_exact ..).mp h
  exact ⟨v,(batch ..).mp (Center.solve_sound w)⟩

def scalar : Named.Value → Option Scalar
  | .atom .int => some .int
  | .atom .bool => some .bool
  | _ => none

theorem scalar_exact (v a ρ) : scalar v = some a ↔ v = Named.eval ρ a.term := by
  cases v with
  | var x => cases x
  | atom k => cases k <;> cases a <;> simp [scalar,Named.eval,Regular.Nested.Args.Source.Link.Scalar.term]
  | _ => cases a <;> simp [scalar,Named.eval,Regular.Nested.Args.Source.Link.Scalar.term]

def read (ρ : Named.Env) (n : Nat) (xs : Nat → Named.Term) :=
  let values := (List.range n).map fun i => scalar (Named.eval ρ (xs i))
  if values.all Option.isSome then some (values.toArray.map (·.getD .int)) else none

def Represents (ρ : Named.Env) (n : Nat) (xs : Nat → Named.Term) :=
  ∀ i, i < n → ∃ a : Scalar, Named.eval ρ (xs i) = Named.eval ρ a.term

theorem available (ρ n xs) : (read ρ n xs).isSome = true ↔ Represents ρ n xs := by
  simp only [read,Represents]
  split
  · rename_i h
    simp only [List.all_eq_true,List.forall_mem_map,List.mem_range,Option.isSome_iff_exists,
      scalar_exact _ _ ρ] at h
    exact iff_of_true rfl h
  · rename_i h
    simp only [List.all_eq_true,List.forall_mem_map,List.mem_range,Option.isSome_iff_exists,
      scalar_exact _ _ ρ] at h
    exact iff_of_false (by decide) h

theorem read_exact {ρ n xs a} (h : read ρ n xs = some a) :
    a.size = n ∧ ∀ i, i < n →
      Named.eval ρ (xs i) = Named.eval ρ (Dynamic.atType a i).term := by
  simp only [read] at h
  split at h
  · rename_i ok
    simp only [List.all_eq_true,List.forall_mem_map,List.mem_range,Option.isSome_iff_exists] at ok
    cases h
    refine ⟨by simp,?_⟩
    intro i lt
    obtain ⟨k,e⟩ := ok i lt
    simp only [Dynamic.atType,Array.getElem?_map,List.getElem?_toArray,List.getElem?_map,
      List.getElem?_range lt,Option.map_some,e,Option.getD_some]
    exact (scalar_exact ..).mp e
  · contradiction

def profile (ρ : Named.Env) (f : Definition) (s : Site) : Option Dynamic.Profile :=
  (read ρ f.decl.arity s.params).bind fun params =>
    (read ρ f.extra s.args).map fun args => ⟨params,args,s.target⟩

theorem profile_exact (ρ f s) : (profile ρ f s).isSome = true ↔
    Represents ρ f.decl.arity s.params ∧ Represents ρ f.extra s.args := by
  rw [← available,← available,profile]
  cases read ρ f.decl.arity s.params <;> cases read ρ f.extra s.args <;> simp

theorem concrete {f : Definition} {s : Site} {sites base d ρ b}
    (ok : infer f sites base d = some ρ) (mem : s ∈ sites) (p : profile ρ f s = some b) :
    Dynamic.Admissible f b base d ρ := by
  obtain ⟨v,ty,rest⟩ := sound ok
  obtain ⟨ps,hp,ha⟩ := Option.bind_eq_some_iff.mp p
  obtain ⟨args,argEq,rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨pn,pe⟩ := read_exact hp
  obtain ⟨an,ae⟩ := read_exact argEq
  refine ⟨⟨pn,an⟩,v,?_,rest⟩
  intro r m a h
  have t := ty s mem r m a h
  obtain ⟨q,hq,bound⟩ := v.2.2 r m
  rw [h] at hq
  cases hq
  cases hb : r.body <;> rw [hb] at t bound
  case payload =>
    intro i hi
    have lt := v.1 i (List.mem_of_getElem? ((f.decl.field_exact ..).mp (hi ▸ h)).2)
    have le := t i hi
    unfold Below at le
    rw [pe i lt] at le
    exact le
  case arg i =>
    simp only [Returns,Below] at t
    rw [ae i bound] at t
    exact t
  case lit => exact t
  case abort => trivial

def emit (f : Definition) (b : Dynamic.Profile) : Dynamic.Program :=
  ⟨Dynamic.interface f b,Bundle.build (Dynamic.items f b)⟩

theorem emitted {f : Definition} {s : Site} {sites base d ρ b}
    (ok : infer f sites base d = some ρ) (mem : s ∈ sites) (p : profile ρ f s = some b) :
    Dynamic.generate f b base d = some (emit f b) :=
  (Dynamic.generate_eq ..).mpr ⟨⟨ρ,concrete ok mem p⟩,rfl⟩

theorem run {f : Definition} {s : Site} {sites base d ρ b}
    (ok : infer f sites base d = some ρ) (mem : s ∈ sites) (p : profile ρ f s = some b)
    {c : Call} (m : Dynamic.Matches f b c) (native) :
    ∃ v, source f c = some v ∧ (emit f b).link.run native c = some (Bundle.observe v) ∧
      Dynamic.Safe d ρ s.target v := by
  obtain ⟨v,ev,exec,post⟩ := Dynamic.run (emitted ok mem p) m native
  have safe := post ρ (concrete ok mem p)
  obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp p
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp e
  exact ⟨v,ev,exec,safe⟩

theorem sharing (f : Definition) (b c : Dynamic.Profile)
    (ps : b.params = c.params) (as : b.args = c.args) : emit f b = emit f c := by
  obtain ⟨_,_,_⟩ := b
  obtain ⟨_,_,_⟩ := c
  simp only at ps as
  subst_vars
  rfl

end Fresh.Effect.Branch.CaseTable.Instances
