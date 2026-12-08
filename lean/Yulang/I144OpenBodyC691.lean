import Yulang.I144ClosedLambdaC691

/-! Open family models over a fixed finite vector of monomorphic
computation bindings. Closures and calls keep the actual sampled
value/row from the lexical slot rather than reading a guessed type. -/
namespace Yulang.I144.C691.OpenBody
open C691.ScopeSupport (bounded bounded_mono closed_env transport Agree)
open CommonEffectRecursiveSource (Typing Binding BindingTyping)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)
open C690.ApplicationComposition (result)
open C690.FamilySemantics (productComp le_trans)
open CommonPayloadProjection (fieldType ProfileBelow)
open CommonRecordTargetProfiles (subtype_required_iff)

inductive Code (n : Nat) : Nat → Type where
  | closed : Composed.Code n → Code n k
  | variable : Fin k → Code n k
  | pair : Code n k → Code n k → Code n k
  | call : OuterSymbolic.Signature n → Code n k → Code n k
  | letMinimum : Code n k → Code n (k+1) → Code n k
  | variant : Nat → Code n k → Code n k
  | branch : Code n k → Code n k → Code n k → Code n k
  | record : Nat → Code n k → Code n k → Code n k
  | field : Nat → Code n k → Code n k

def ret (offer : OuterSymbolic.Signature n) (v : Fin n → Common.Ty) : Computation :=
  let x := offer.interpret v
  (x.result,Yulang.I143.C680.FreeAxisFamily.row x.effect.declaration)

def Code.read (v : Fin n → Common.Ty) : Code n k → (Fin k → Computation) → Computation
  | .closed code, _ => code.read v
  | .variable j, env => env j
  | .pair a b, env => productComp (a.read v env) (b.read v env)
  | .call f _, _ => result (ret f v) Common.rowEmpty
  | .variant tag a, env => (Common.variant tag (a.read v env).1,(a.read v env).2)
  | .branch g a b, env => (Common.model.union (a.read v env).1 (b.read v env).1,
    Common.model.join (g.read v env).2 (Common.model.join (a.read v env).2 (b.read v env).2))
  | .record tag a b, env => (Common.model.record tag (a.read v env).1 (b.read v env).1,
    Common.model.join (a.read v env).2 (b.read v env).2)
  | .field tag a, env => (Option.getD (fieldType [] tag (a.read v env).1) .bottom,(a.read v env).2)
  | .letMinimum a b, env =>
    let rhs := a.read v env
    let body := b.read v (Fin.cases (pure rhs.1) env)
    (body.1,Common.rowJoin rhs.2 body.2)

def Code.Holds (v : Fin n → Common.Ty) : Code n k → (Fin k → Computation) → Prop
  | .closed code, _ => code.Holds v
  | .variable _, _ => True
  | .pair a b, env => a.Holds v env ∧ b.Holds v env
  | .call f a, env =>
    a.Holds v env ∧ Comp.le Common.model (a.read v env) (pure (f.interpret v).accepts)
  | .variant _ a, env => a.Holds v env
  | .branch g a b, env => (g.Holds v env ∧ Common.Subtype (g.read v env).1 (.base .bool)) ∧
    (a.Holds v env ∧ b.Holds v env)
  | .record _ a b, env => a.Holds v env ∧ b.Holds v env ∧ Common.Subtype (b.read v env).1 Common.emptyRecord
  | .field tag a, env => a.Holds v env ∧ ∃ value, fieldType [] tag (a.read v env).1 = some value
  | .letMinimum a b, env =>
    a.Holds v env ∧ b.Holds v (Fin.cases (pure (a.read v env).1) env)

def bindings (env : Fin k → Computation) : List (Binding 1) := List.ofFn (fun j => .mono (env j))

variable {table : List (SymbolicCenter.Ref n)} {f t a b c : Resolved 1}
structure Packet (table : List (SymbolicCenter.Ref n)) (k : Nat) (term : Resolved 1) where
  code : Code n k
  scope_ok : bounded k term = true
  exact : ∀ v env out, Typing (SymbolicTyping.semantics table v) (bindings env) term.embed out ↔
    code.Holds v env ∧ Comp.le Common.model (code.read v env) out

def closedPacket (p : Composed.Packet table t) (safe : bounded 0 t = true) : Packet table k t :=
  ⟨.closed p.code,bounded_mono t (Nat.zero_le _) safe,fun v _env out => (closed_env _ t safe _ out).trans (p.exact v out)⟩

def varPacket (j : Nat) (within : j < k) : Packet table k (.var j) :=
  ⟨.variable ⟨j,within⟩,decide_eq_true within,by
    intro v env out
    have read : (bindings env)[j]? = some (.mono (env ⟨j,within⟩)) := by
      simp [bindings,within]
    exact (Yulang.I143.C679.PurePairLet.mono_var read).trans ⟨fun yes => ⟨trivial,yes⟩,And.right⟩⟩

def pairPacket (p : Packet table k a) (q : Packet table k b) : Packet table k (.pair a b) :=
  ⟨.pair p.code q.code,Bool.and_eq_true_iff.mpr ⟨p.scope_ok,q.scope_ok⟩,by
    intro v env out
    constructor
    · intro typed
      change Typing _ _ (.pair a.embed b.embed) out at typed
      cases typed with
      | pair first second wider =>
        obtain ⟨l,ll⟩ := (p.exact v env _).mp first
        obtain ⟨r,rr⟩ := (q.exact v env _).mp second
        refine ⟨⟨l,r⟩,le_trans _ _ _ ?_ wider⟩
        exact ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨ll.1,rr.1⟩,
          fun z h => h.elim (fun e => .inl (ll.2 z e)) (fun e => .inr (rr.2 z e))⟩
    · rintro ⟨⟨l,r⟩,wider⟩
      exact .pair ((p.exact v env _).mpr ⟨l,comp_refl _⟩) ((q.exact v env _).mpr ⟨r,comp_refl _⟩) wider⟩

def callPacket (p : C690.FamilyComposition.Certified table f) (closed : bounded 0 f = true)
    (root : OuterSymbolic.Signature n) (sh : p.code = .imported root) (arg : Packet table k a) :
    Packet table k (.app f a) :=
  ⟨.call root arg.code,Bool.and_eq_true_iff.mpr ⟨bounded_mono f (Nat.zero_le _) closed,arg.scope_ok⟩,by
    intro v env out
    let S := SymbolicTyping.semantics table v
    let Γ := bindings env
    let domain := pure (root.interpret v).accepts
    have fn : C690.LetComposition.Minimum S Γ f.embed (Comp.arrow Common.model domain (ret root v),Common.rowEmpty) := by
      intro c
      have value : p.code.read v = (Comp.arrow Common.model domain (ret root v),Common.rowEmpty) :=
        congrArg (fun code => code.read v) sh
      exact (closed_env S f closed Γ c).trans <| (p.proof v c).trans
        (Iff.of_eq (congrArg (fun x => Comp.le Common.model x c) value))
    have supplied (h : arg.code.Holds v env) : C690.LetComposition.Minimum S Γ a.embed (arg.code.read v env) :=
      fun c => (arg.exact v env c).trans ⟨And.right,fun le => ⟨h,le⟩⟩
    constructor
    · intro typed
      change Typing S Γ (.app f.embed a.embed) out at typed
      obtain ⟨_,_,_,function,argument,above⟩ := (Typing.app_iff _ _ _ _ _).mp typed
      have ready := ((arg.exact v env _).mp argument).1
      have check := (C690.ApplicationComposition.exact S Γ f.embed a.embed domain (ret root v) _
        Common.rowEmpty fn (supplied ready) out).mp (.app function argument above)
      exact ⟨⟨ready,check.1⟩,check.2⟩
    · rintro ⟨⟨ready,yes⟩,larger⟩
      exact (C690.ApplicationComposition.exact S Γ f.embed a.embed domain (ret root v) _
        Common.rowEmpty fn (supplied ready) out).mpr ⟨yes,larger⟩⟩

theorem bindings_push (a : Computation) (env : Fin k → Computation) :
    bindings (Fin.cases a env) = .mono a :: bindings env := by
  simp [bindings,List.ofFn_succ]

def letPacket (p : Packet table k a) (q : Packet table (k+1) b) : Packet table k (.letE a b) :=
  ⟨.letMinimum p.code q.code,Bool.and_eq_true_iff.mpr ⟨p.scope_ok,q.scope_ok⟩,by
    intro v env out
    let S := SymbolicTyping.semantics table v
    let Γ := bindings env
    let rhs := p.code.read v env
    let seen : Fin (k+1) → Computation := Fin.cases (pure rhs.1) env
    have henv : bindings seen = .mono (pure rhs.1) :: Γ := bindings_push _ _
    change Typing S Γ (.letE a.embed b.embed) out ↔ _
    constructor
    · intro whole
      cases whole with
      | letComputed first second above =>
        rename_i a' b'
        obtain ⟨l,ll⟩ := (p.exact v env _).mp first
        have next : Typing S (bindings seen) b.embed b' := by
          rw [henv]
          exact C690.CaptureTransport.typing_refines second
            (.cons (.mono ⟨ll.1,Common.rowEmpty_le _⟩) (C690.CaptureTransport.Env.same Γ))
        obtain ⟨r,rr⟩ := (q.exact v seen _).mp next
        refine ⟨⟨l,r⟩,le_trans _ _ _ ?_ above⟩
        exact ⟨rr.1,fun k h => h.elim (fun e => .inl (ll.2 k e)) (fun e => .inr (rr.2 k e))⟩
      | letValue _ first second =>
        obtain ⟨ready,least⟩ := (p.exact v env _).mp first
        have pureRow : Common.rowLe rhs.2 Common.rowEmpty := least.2
        have head (c : Computation) : BindingTyping S (.poly a.embed Γ) c ↔ BindingTyping (scopes := 1) S (.mono (pure rhs.1)) c := by
          simp only [BindingTyping.poly_iff,BindingTyping.mono_iff]
          constructor
          · rintro ⟨t,row⟩
            exact ⟨((p.exact v env _).mp t).2.1,row⟩
          · intro ty
            exact ⟨(p.exact v env _).mpr ⟨ready,ty.1,pureRow⟩,ty.2⟩
        have reflexiveEnv : Agree S k Γ Γ := fun _ _ _ => Iff.rfl
        have next : Typing S (bindings seen) b.embed out := by
          rw [henv]
          exact (transport S b _ _ (k+1) q.scope_ok (reflexiveEnv.push _ _ head) out).mp second
        obtain ⟨r,rr⟩ := (q.exact v seen _).mp next
        exact ⟨⟨ready,r⟩,⟨rr.1,fun k h => h.elim (fun e => False.elim (pureRow k e)) (rr.2 k)⟩⟩
    · rintro ⟨⟨l,r⟩,above⟩
      refine .letComputed (a := rhs) (b := q.code.read v seen) ((p.exact v env _).mpr ⟨l,comp_refl _⟩) ?_ above
      change Typing S (.mono (pure rhs.1) :: Γ) b.embed (q.code.read v seen)
      have next := (q.exact v seen _).mpr ⟨r,comp_refl _⟩
      rw [henv] at next
      exact next⟩

def variant (tag : Nat) (p : Packet table k a) : Packet table k (.variant tag a) :=
  ⟨.variant tag p.code,p.scope_ok,by
    intro v env out
    constructor
    · intro typed
      change Typing _ _ (.variant tag a.embed) out at typed
      cases typed with
      | variant first wider =>
        obtain ⟨l,ll⟩ := (p.exact v env _).mp first
        refine ⟨l,le_trans _ _ _ ?_ wider⟩
        exact ⟨(Common.common_variant_iff _ _ _).mpr ll.1,ll.2⟩
    · rintro ⟨l,wider⟩
      exact .variant ((p.exact v env _).mpr ⟨l,comp_refl _⟩) wider⟩

def branch (g : Packet table k a) (p : Packet table k b) (q : Packet table k c) :
    Packet table k (.branch a b c) :=
  ⟨.branch g.code p.code q.code,Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨g.scope_ok,p.scope_ok⟩,q.scope_ok⟩,by
    intro v env out
    constructor
    · intro typed
      change Typing _ _ (.branch a.embed b.embed c.embed) out at typed
      cases typed with
      | branch first second third wider =>
        obtain ⟨x,xx⟩ := (g.exact v env _).mp first
        obtain ⟨l,ll⟩ := (p.exact v env _).mp second
        obtain ⟨r,rr⟩ := (q.exact v env _).mp third
        refine ⟨⟨⟨x,xx.1⟩,l,r⟩,le_trans _ _ _ ?_ wider⟩
        exact ⟨Common.common_union_mono ll.1 rr.1,fun k h => h.elim (fun e => .inl (xx.2 k e))
          (fun e => .inr (e.elim (fun x => .inl (ll.2 k x)) (fun x => .inr (rr.2 k x))))⟩
    · rintro ⟨⟨⟨x,isBool⟩,l,r⟩,wider⟩
      exact .branch ((g.exact v env (.base .bool,(g.code.read v env).2)).mpr ⟨x,isBool,fun _ h => h⟩)
        ((p.exact v env _).mpr ⟨l,comp_refl _⟩) ((q.exact v env _).mpr ⟨r,comp_refl _⟩) wider⟩

def record (tag : Nat) (p : Packet table k a) (q : Packet table k b) : Packet table k (.record tag a b) :=
  ⟨.record tag p.code q.code,Bool.and_eq_true_iff.mpr ⟨p.scope_ok,q.scope_ok⟩,by
    intro v env out
    constructor
    · intro typed
      change Typing _ _ (.record tag a.embed b.embed) out at typed
      cases typed with
      | record first rest width wider =>
        obtain ⟨l,ll⟩ := (p.exact v env _).mp first
        obtain ⟨r,rr⟩ := (q.exact v env _).mp rest
        refine ⟨⟨l,r,Common.subtype_trans rr.1 width⟩,le_trans _ _ _ ?_ wider⟩
        exact ⟨Common.common_record_mono _ ll.1 rr.1,fun k h => h.elim (fun e => .inl (ll.2 k e))
          (fun e => .inr (rr.2 k e))⟩
    · rintro ⟨⟨l,r,width⟩,wider⟩
      exact .record ((p.exact v env _).mpr ⟨l,comp_refl _⟩) ((q.exact v env _).mpr ⟨r,comp_refl _⟩) width wider⟩

def field (tag : Nat) (p : Packet table k a) : Packet table k (.field tag a) :=
  ⟨.field tag p.code,p.scope_ok,by
    intro v env out
    constructor
    · intro typed
      change Typing _ _ (.field tag a.embed) out at typed
      cases typed with
      | field offered wider =>
        rename_i witness er
        obtain ⟨holds,interval⟩ := (p.exact v env _).mp offered
        have needed := (subtype_required_iff _ _ tag).mp interval.1
        cases h : fieldType [] tag (p.code.read v env).1 with
        | none => rw [h] at needed; contradiction
        | some payload =>
          have pay : Common.Subtype payload witness := by rw [h] at needed; exact needed
          refine ⟨⟨holds,payload,h⟩,?_⟩
          change Comp.le Common.model
            ((fieldType [] tag (p.code.read v env).1).getD .bottom,(p.code.read v env).2) out
          rw [h]
          exact le_trans (payload,(p.code.read v env).2) (witness,er) out ⟨pay,interval.2⟩ wider
    · rintro ⟨⟨holds,payload,projected⟩,wider⟩
      have needed := (subtype_required_iff (p.code.read v env).1 payload tag).mpr (by
        rw [projected]
        exact Common.subtype_refl _)
      have typed := (p.exact v env (Common.required tag payload,(p.code.read v env).2)).mpr
        ⟨holds,needed,fun _ h => h⟩
      refine .field typed ?_
      change Comp.le Common.model
        ((fieldType [] tag (p.code.read v env).1).getD .bottom,(p.code.read v env).2) out at wider
      rw [projected] at wider
      exact wider⟩

def compile (table : List (SymbolicCenter.Ref n)) (k : Nat) : (t : Resolved 1) → Option (Packet table k t)
  | .var j => if h : j < k then some (varPacket j h) else none
  | .pair a b => do return pairPacket (← compile table k a) (← compile table k b)
  | .app f a =>
    if h : bounded 0 f = true then do
      let funPart ← C690.FamilyComposition.compile table f
      let arg ← compile table k a
      match sh : funPart.code with
      | .imported sig => some (callPacket funPart h sig sh arg)
      | _ => none
    else none
  | .variant tag a => do return variant tag (← compile table k a)
  | .branch g a b => do return branch (← compile table k g) (← compile table k a) (← compile table k b)
  | .record tag a b => do return record tag (← compile table k a) (← compile table k b)
  | .field tag a => do return field tag (← compile table k a)
  | .letE a b => do return letPacket (← compile table k a) (← compile table (k+1) b)
  | t => if h : bounded 0 t = true then (Composed.compile table t).map (fun p => closedPacket p h) else none

end Yulang.I144.C691.OpenBody
