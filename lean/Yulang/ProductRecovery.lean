import Yulang.ProductPreservation

/-! Reconstruct original product layout derivations from accepted
converted programs. This discharges the source derivation premise of
source_sound without assuming an execution correspondence. -/
namespace Yulang.UnifiedInference.QualifiedExecution.ProductPackets

open FieldInference (Layout Local Program Emits Compiles)
open DictionaryParameters (extend layoutOf supply instantiate ValidDecls Assignment)

variable {n : Nat} {Key Leaf α : Type} {Γ Δ : List Layout} {a b : Layout}
  {sig : Signature Key α} {keys : List Key} {s : Scope}
  {δ : FieldInference.Decls n Key (Data Leaf)} {src dst : SourceTerm n Key Leaf}

private theorem uniqueLocal {i : Nat} (p : Local Γ i a) (q : Local Γ i b) : a = b := by
  induction p generalizing b with
  | here => cases q; rfl
  | there _ ih => cases q; exact ih ‹_›

private def Laid (δ : FieldInference.Decls n Key (Data Leaf)) (Γ : List Layout)
    (src : SourceTerm n Key Leaf) (a : Layout) := ∃ code, Emits δ Γ src a code

private theorem readCall {i : Nat} {arg : SourceTerm n Key Leaf} {l : Layout}
    (p : Local Δ i (.arrow a b)) (h : Laid δ Δ (.app (.var i) arg) l) :
    l = b ∧ Laid δ Δ arg a := by
  obtain ⟨_, proof⟩ := h
  cases proof with
  | app f x =>
    cases f with
    | var q =>
      obtain ⟨rfl,rfl⟩ := Layout.arrow.inj (uniqueLocal q p)
      exact ⟨rfl, _, x⟩

private theorem readArm {slot : Nat} {k : Key}
    (recv : Local Δ (slot + 1) (.arrow .atom (layout (sig.argument k))))
    (h : Laid δ (wireContext a Δ) (adaptArm sig k slot dst) b) :
    Laid δ (armContext sig k a (wireContext a Δ)) dst b := by
  unfold adaptArm wireContext at h
  obtain ⟨_, proof⟩ := h
  cases proof with
  | letE lam inner =>
    cases lam with
    | lam call =>
      obtain ⟨rfl, _⟩ := readCall (δ := δ) (.there (.there .here)) ⟨_, call⟩
      cases inner with
      | letE read body =>
        obtain ⟨rfl, _⟩ := readCall (δ := δ) (.there (.there (.there recv))) ⟨_, read⟩
        exact ⟨_,body⟩

/-- Index reflection excludes accidental reads of hidden packet locals.
Table lookup fixes the type of each inserted converter independently
of how the surrounding program uses its result. -/
structure Mirrors (sig : Signature Key α) (keys : List Key) (s : Scope)
    (Γ Δ : List Layout) : Prop where
  source : ∀ {i a}, Local Δ (s.index i) a → Nonempty (Local Γ i a)
  adapter : ∀ {i p}, (slots sig keys)[i]? = some p →
    Nonempty (Local Δ (s.start + i) p.layoutOf)

theorem Mirrors.local (h : Mirrors sig keys s Γ Δ) (a : Layout) :
    Mirrors sig keys s.local (a :: Γ) (a :: Δ) := by
  constructor
  · intro i l q
    cases i with
    | zero =>
      change Local _ 0 _ at q
      cases q
      exact ⟨.here⟩
    | succ i =>
      change Local _ (s.index i + 1) _ at q
      cases q with
      | there p =>
        obtain ⟨r⟩ := h.source p
        exact ⟨.there r⟩
  · intro i p hit
    obtain ⟨q⟩ := h.adapter hit
    rw [show s.local.start + i = s.start + i + 1 by simp [Scope.local, Scope.enter]; omega]
    exact ⟨.there q⟩

theorem Mirrors.arm (h : Mirrors sig keys s Γ Δ) (k : Key) (a : Layout) :
    Mirrors sig keys s.arm (armContext sig k a Γ)
      (armContext sig k a (wireContext a Δ)) := by
  constructor
  · intro i l q
    cases i with
    | zero =>
      rw [(binder_order s).1] at q
      cases q
      exact ⟨.here⟩
    | succ i =>
      cases i with
      | zero =>
        rw [(binder_order s).2.1] at q
        cases q with
        | there p => cases p; exact ⟨.there .here⟩
      | succ i =>
        rw [(binder_order s).2.2.1] at q
        cases q with
        | there p =>
          cases p with
          | there p =>
            cases p with
            | there p =>
              cases p with
              | there p =>
                obtain ⟨r⟩ := h.source p
                exact ⟨.there (.there r)⟩
  · intro i p hit
    obtain ⟨q⟩ := h.adapter hit
    rw [(binder_order s).2.2.2, Nat.add_right_comm]
    exact ⟨.there (.there (.there (.there q)))⟩

private theorem dropLocal {i : Nat} {as : List (Adapter α)}
    (p : Local (as.map Adapter.layoutOf ++ Γ) (i + as.length) a) :
    Nonempty (Local Γ i a) := by
  induction as with
  | nil => exact ⟨p⟩
  | cons x xs ih => cases p with | there q => exact ih q

private theorem portLocal {i : Nat} {as : List (Adapter α)} {a : Adapter α}
    (h : as[i]? = some a) :
    Nonempty (Local (as.map Adapter.layoutOf ++ Γ) i a.layoutOf) := by
  induction as generalizing i with
  | nil => cases i <;> cases h
  | cons x xs ih =>
    cases i with
    | zero => cases Option.some.inj h; exact ⟨.here⟩
    | succ i =>
      obtain ⟨q⟩ := ih (i := i) h
      exact ⟨.there q⟩

theorem Mirrors.initial (sig : Signature Key α) (keys : List Key) (Γ : List Layout) :
    Mirrors sig keys (ProductPackets.initial 0 (slots sig keys).length) Γ (layouts sig keys Γ) := by
  constructor
  · intro i l p
    exact dropLocal (i := i) (as := slots sig keys) p
  · intro i a hit
    rw [show (ProductPackets.initial 0 (slots sig keys).length).start + i = i by
      simp [ProductPackets.initial]]
    exact portLocal hit

private theorem extendOne (d h : Nat) :
    (initial d h).local = initial (d + 1) h := by
  unfold Scope.local Scope.enter initial
  simp only [Nat.add_zero, Scope.mk.injEq, true_and]
  funext i
  split <;> split <;> first | omega | split <;> omega

theorem Mirrors.dictionaries (sig : Signature Key α) (keys : List Key)
    (d : DictionaryParameters.Decls n Key (Data Leaf)) (qs : List Roles.Goal)
    (Γ : List Layout) :
    Mirrors sig keys (ProductPackets.initial qs.length (slots sig keys).length)
      (extend d qs Γ) (extend d qs (layouts sig keys Γ)) := by
  induction qs with
  | nil => exact Mirrors.initial sig keys Γ
  | cons q qs ih =>
    rw [List.length_cons, ← extendOne]
    exact ih.local (layoutOf d q.role)

variable [DecidableEq Key]

/-- Invert an accepted target derivation, including both of the arm's
inserted lets. Only the independently defined source layouts remain. -/
theorem recover_term {code : TermCode n Key Leaf Δ a}
    (mirror : Mirrors sig keys s Γ Δ) (ok : lower sig keys s src = some dst)
    (checked : Emits δ Δ dst a code) : Nonempty (Native sig δ Γ src a) := by
  induction src generalizing Γ Δ s dst a with
  | var i =>
    cases Option.some.inj ok
    cases checked with
    | var q =>
      obtain ⟨p⟩ := mirror.source q
      exact ⟨.var p⟩
  | lit =>
    cases Option.some.inj ok
    cases checked
    exact ⟨.lit⟩
  | head =>
    cases Option.some.inj ok
    cases checked with
    | head found => exact ⟨.head found⟩
  | pair _ _ left right =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, l, _, r, rfl⟩ := ok
    cases checked with
    | pair x y =>
      obtain ⟨a⟩ := left mirror l x
      obtain ⟨b⟩ := right mirror r y
      exact ⟨.pair a b⟩
  | record _ _ ih =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, h, rfl⟩ := ok
    cases checked with
    | record found distinct fit x =>
      obtain ⟨p⟩ := ih mirror h x
      exact ⟨.record found distinct fit p⟩
  | field _ _ ih =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, h, rfl⟩ := ok
    cases checked with
    | field found distinct fit slot x =>
      obtain ⟨p⟩ := ih mirror h x
      exact ⟨.field found distinct fit slot p⟩
  | letE _ _ first rest =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, h, _, j, rfl⟩ := ok
    cases checked with
    | letE x y =>
      obtain ⟨a⟩ := first mirror h x
      obtain ⟨b⟩ := rest (mirror.local _) j y
      exact ⟨.letE a b⟩
  | lam l _ ih =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, h, rfl⟩ := ok
    cases checked with
    | lam x =>
      obtain ⟨p⟩ := ih (mirror.local l) h x
      exact ⟨.lam p⟩
  | app _ _ left right =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, l, _, r, rfl⟩ := ok
    cases checked with
    | app f x =>
      obtain ⟨a⟩ := left mirror l f
      obtain ⟨b⟩ := right mirror r x
      exact ⟨.app a b⟩
  | boundary _ _ ih =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, h, rfl⟩ := ok
    cases checked with
    | boundary x =>
      obtain ⟨p⟩ := ih mirror h x
      exact ⟨.boundary p⟩
  | request k _ ih =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨i, here, _, h, rfl⟩ := ok
    have four := selected sig keys k i here
    have send := congrArg (fun xs => xs[0]?) four
    have recv := congrArg (fun xs => xs[2]?) four
    simp [List.getElem?_drop, ports] at send recv
    obtain ⟨t⟩ := mirror.adapter send
    obtain ⟨r⟩ := mirror.adapter recv
    rw [← Nat.add_assoc] at r
    obtain ⟨rfl, _, op⟩ := readCall (δ := δ) r ⟨_, checked⟩
    cases op with
    | request x =>
      obtain ⟨_, _, input⟩ := readCall (δ := δ) t ⟨_,x⟩
      obtain ⟨p⟩ := ih mirror h input
      exact ⟨.request p⟩
  | handler k _ _ _ act back arm =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨i, here, _, h, _, j, _, m, rfl⟩ := ok
    have recv := congrArg (fun xs => xs[1]?) (selected sig keys k i here)
    simp [List.getElem?_drop, ports] at recv
    obtain ⟨r⟩ := mirror.adapter recv
    rw [← Nat.add_assoc] at r
    cases checked with
    | handler x y z =>
      obtain ⟨_, inner⟩ := readArm (δ := δ) (sig := sig) (k := k) r ⟨_,z⟩
      obtain ⟨p⟩ := act mirror h x
      obtain ⟨q⟩ := back (mirror.local _) j y
      obtain ⟨u⟩ := arm (mirror.arm k _) m inner
      exact ⟨.handler p q u⟩

variable {p q : Program n Key (Data Leaf)} {depth dictionaries : Nat}
  {d : RecursiveExecution.Decls n Key (Data Leaf)}

theorem recover_block {z : Block n Key (Data Leaf) (FieldInference.shapes Δ) a.shape}
    (mirror : Mirrors sig keys s Γ Δ) (ok : block sig keys s p = some q)
    (checked : Compiles δ Δ q a z) : Nonempty (NativeBlock sig δ Γ p a) := by
  induction p generalizing Γ Δ s q with
  | last =>
    simp only [block, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, h, rfl⟩ := ok
    cases checked with
    | last x =>
      obtain ⟨p⟩ := recover_term mirror h x
      exact ⟨.last p⟩
  | bind _ _ ih =>
    simp only [block, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, h, _, j, rfl⟩ := ok
    cases checked with
    | bind x y =>
      obtain ⟨p⟩ := recover_term mirror h x
      obtain ⟨q⟩ := ih (mirror.local _) j y
      exact ⟨.bind p q⟩

private theorem recover_part
    (mirror : Mirrors sig keys (initial (depth + dictionaries) (slots sig keys).length) Γ Δ)
    (checked : CheckedGroups.Converted (conversion sig keys dictionaries) depth d Δ p a) :
    Nonempty (NativePart sig d Γ p a) := by
  obtain ⟨_, placed, _, _, h, ok, proof⟩ := checked
  obtain ⟨t⟩ := recover_block mirror ok proof
  exact ⟨placed, h, t⟩

omit [DecidableEq Key] in
private theorem Mirrors.deeper
    (h : Mirrors sig keys (ProductPackets.initial (depth + dictionaries) (slots sig keys).length) Γ Δ)
    (l : Layout) : Mirrors sig keys (ProductPackets.initial (depth + 1 + dictionaries)
      (slots sig keys).length) (l :: Γ) (l :: Δ) := by
  rw [Nat.add_right_comm, ← extendOne]
  exact h.local l

theorem recover_groups {prog : RecursiveExecution.Program n Key (Data Leaf)}
    (mirror : Mirrors sig keys (initial (depth + dictionaries) (slots sig keys).length) Γ Δ)
    (checked : CheckedGroups.GroupsUsing (conversion sig keys dictionaries) d depth Δ prog a) :
    Nonempty (NativeGroups sig d Γ prog a) := by
  induction checked generalizing Γ with
  | finish h =>
    obtain ⟨p⟩ := recover_part mirror h
    exact ⟨.finish p⟩
  | group _ h _ ih =>
    obtain ⟨p⟩ := recover_part (mirror.deeper _) h
    obtain ⟨q⟩ := ih (mirror.deeper _)
    exact ⟨.group p q⟩

open DictionaryParameters (bodyOf Reachable preparedUsing)
open InfiniteOperationalCorrespondence (CoreComp)

private theorem recover_supplied {prog : RecursiveExecution.Program n Key (Data Leaf)}
    (sig : Signature Key α) (keys : List Key)
    (decl : DictionaryParameters.Decls n Key (Data Leaf)) (qs : List Roles.Goal)
    (Γ : List Layout)
    (checked : CheckedGroups.GroupsUsing (conversion sig keys qs.length) decl.core 0
      (extend decl qs (layouts sig keys Γ)) prog a) :
    Nonempty (NativeGroups sig decl.core (extend decl qs Γ) prog a) := by
  apply recover_groups _ checked
  rw [Nat.zero_add]
  exact Mirrors.dictionaries sig keys decl qs Γ

variable (sig : Signature Key α) (keys : List Key) (tag : Leaf → Inference.Base)
    (decl : DictionaryParameters.Decls n Key (Data Leaf)) (Γ : List Layout)
    (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (client : Source n Key (Data Leaf))
    (out : Artifact decl (layouts sig keys Γ) α)

/-- The original layout derivations are consequences of compilation.
This includes unused dictionary methods and requires no solution of
the generated constraints. -/
theorem recover_client (ok : compile sig keys tag decl Γ ctx client = some out) :
    Nonempty (NativeGroups sig decl.core (extend decl client.requires Γ)
      client.body out.client.layout) ∧
    ∀ i ∈ decl.library.cores, ∃ body, bodyOf decl i = some body ∧
      Nonempty (NativeGroups sig decl.core (extend decl i.constraints [])
        body (layoutOf decl i.role)) := by
  obtain ⟨main, methods⟩ := CheckedGroups.all_checkedWith decl (protocol tag sig)
    (layouts sig keys Γ) (extendCtx (slots sig keys) ctx) client out
    (methodFrame sig keys tag) (conversion sig keys client.requires.length) ok
  refine ⟨recover_supplied sig keys decl client.requires Γ main, ?_⟩
  intro i mem
  obtain ⟨body, found, proof⟩ := methods i mem
  exact ⟨body, found, recover_supplied sig keys decl i.constraints [] proof⟩

variable (σ : Assignment n Key α) (c : CoreComp n Key) (env : Registers n Key Leaf Γ)

/-- The same four conditions as ProductPackets.sound, with an original
client derivation and an equality of executions at every unfolding.
No adapter environments or proofs of source layouts are supplied. -/
theorem native_sound (depth : Nat) (valid : ValidDecls decl)
    (ok : compile sig keys tag decl Γ ctx client = some out)
    (typed : Instance decl (scheme decl (layouts sig keys Γ) out) σ c)
    (inputs : EnvRel decl (protocol tag sig) Γ ctx σ env) :
    ∃ t : NativeGroups sig decl.core (extend decl client.requires Γ)
        client.body out.client.layout,
      ∀ fuel, ∃ args,
        supply decl (instantiate decl σ out.requires out.methods fuel) σ.nominal
          env client.requires = some args ∧
        execute sig keys decl Γ out σ env fuel = some (t.eval fuel args) ∧
        Observe tag sig σ.outer c (s := out.client.layout.shape) depth (t.eval fuel args) := by
  obtain ⟨t⟩ := (recover_client sig keys tag decl Γ ctx client out ok).1
  exact ⟨t, source_sound sig keys tag decl Γ ctx client out σ c env depth valid ok typed inputs t⟩

open DictionaryParameters (scope premises available)
open OperationalTyping (Env)

/-- Each reachable entry is the value of its original method, with
exactly its declared prerequisites. The equality compares the actual
dictionary cache at this fuel with a computation in a context without
the adapter table. -/
theorem native_method (valid : ValidDecls decl)
    (ok : compile sig keys tag decl Γ ctx client = some out)
    (typed : Instance decl (scheme decl (layouts sig keys Γ) out) σ c)
    (inputs : EnvRel decl (protocol tag sig) Γ ctx σ env)
    (fuel : Nat) (g : Roles.Goal) (reach : Reachable decl σ client.requires g) :
    let cache := instantiate decl σ out.requires out.methods fuel
    ∃ i, Roles.candidates (scope decl σ).cores g = [i] ∧
      ∃ body, bodyOf decl i = some body ∧
        ∃ t : NativeGroups sig decl.core (extend decl i.constraints []) body (layoutOf decl g.role),
          ∃ args, supply decl cache (premises i g) (Γ := []) Env.nil i.constraints = some args ∧
            cache g = some (t.eval fuel args) := by
  obtain ⟨i, selected, ⟨l, e, scheme⟩, lookup, target, linked, _, same, result⟩ :=
    linked_ports sig keys tag decl Γ ctx client out σ c env valid ok typed inputs fuel g reach
  have used : i ∈ Roles.candidates (scope decl σ).cores g := by rw [selected]; exact .head _
  have mem := available decl σ (Roles.mem_candidates.mp used).1
  change l = layoutOf decl g.role at same
  subst l
  unfold compile inferWith at ok
  obtain ⟨cat, prep, more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp more
  cases Option.some.inj eq
  obtain ⟨body, artifact, actual, found, built, _⟩ := preparedUsing decl (protocol tag sig)
    (methodFrame sig keys tag) prep i mem
  cases Option.some.inj (actual.symm.trans lookup)
  obtain ⟨t⟩ := recover_supplied sig keys decl i.constraints []
    (CheckedGroups.groupsUsing _ _ built)
  obtain ⟨args, supplied, matched⟩ :=
    supply_corresponds sig keys decl _ _ (Γ := []) Env.nil i.constraints target linked
  refine ⟨i, selected, body, found, t, args, supplied, ?_⟩
  have m : Corresponds sig keys (initial (0 + i.constraints.length) (slots sig keys).length)
      args target := by rw [Nat.zero_add]; exact matched
  exact result.trans (congrArg some (groups_correct t m built fuel))

end Yulang.UnifiedInference.QualifiedExecution.ProductPackets
