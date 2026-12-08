import Yulang.I144LeastPolyCallC692

/-! One generalized closure shared by the lexical slots marked true.
The capture and the use-side environment are different vectors.
Code has no source Typing predicate in its executable representation. -/
namespace Yulang.I144.C692.PolyBody
open C691
open C691.ScopeSupport (bounded bounded_mono closed_env)
open C691.GeneralizedCapture (witness)
open C690.ApplicationComposition (result)
open C690.FamilySemantics (productComp le_trans)
open CommonEffectRecursiveSource (Typing Binding)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)
open CommonPayloadProjection (fieldType)
open CommonRecordTargetProfiles (subtype_required_iff)

inductive Code (n : Nat) : Nat → Type where
  | closed : Composed.Code n → Code n k
  | mono : Fin k → Code n k
  | polyCall : Fin k → Code n k → Code n k
  | importedCall : OuterSymbolic.Signature n → Code n k → Code n k
  | pair : Code n k → Code n k → Code n k
  | variant : Nat → Code n k → Code n k
  | branch : Code n k → Code n k → Code n k → Code n k
  | record : Nat → Code n k → Code n k → Code n k
  | field : Nat → Code n k → Code n k

def Code.read (rhs : OpenBody.Code n (m+1)) (v : Fin n → Common.Ty)
    (cap : Fin m → Computation) (env : Fin k → Computation) : Code n k → Computation
  | .closed z => z.read v
  | .mono a => env a
  | .polyCall _ a => rhs.read v (argumentEnv (a.read rhs v cap env) cap)
  | .importedCall f _ => result (OpenBody.ret f v) Common.rowEmpty
  | .pair a b => productComp (a.read rhs v cap env) (b.read rhs v cap env)
  | .variant tag a => (Common.variant tag (a.read rhs v cap env).1,(a.read rhs v cap env).2)
  | .branch g a b => (Common.model.union (a.read rhs v cap env).1 (b.read rhs v cap env).1,
      Common.model.join (g.read rhs v cap env).2
        (Common.model.join (a.read rhs v cap env).2 (b.read rhs v cap env).2))
  | .record tag a b => (Common.model.record tag (a.read rhs v cap env).1 (b.read rhs v cap env).1,
      Common.model.join (a.read rhs v cap env).2 (b.read rhs v cap env).2)
  | .field tag a =>
      (Option.getD (fieldType [] tag (a.read rhs v cap env).1) .bottom,(a.read rhs v cap env).2)

def Code.Holds (rhs : OpenBody.Code n (m+1)) (v : Fin n → Common.Ty)
    (cap : Fin m → Computation) (env : Fin k → Computation) : Code n k → Prop
  | .closed z => z.Holds v
  | .mono _ => True
  | .polyCall _ a => a.Holds rhs v cap env ∧ rhs.Holds v (argumentEnv (a.read rhs v cap env) cap)
  | .importedCall f a => a.Holds rhs v cap env ∧
      Comp.le Common.model (a.read rhs v cap env) (pure (f.interpret v).accepts)
  | .pair a b => a.Holds rhs v cap env ∧ b.Holds rhs v cap env
  | .variant _ a => a.Holds rhs v cap env
  | .branch g a b =>
      (g.Holds rhs v cap env ∧ Common.Subtype (g.read rhs v cap env).1 (.base .bool)) ∧
      (a.Holds rhs v cap env ∧ b.Holds rhs v cap env)
  | .record _ a b => a.Holds rhs v cap env ∧ b.Holds rhs v cap env ∧
      Common.Subtype (b.read rhs v cap env).1 Common.emptyRecord
  | .field tag a => a.Holds rhs v cap env ∧ ∃ value, fieldType [] tag (a.read rhs v cap env).1 = some value

def binds (e : Resolved 1) (cap : Fin m → Computation) (mask : Fin k → Bool)
    (env : Fin k → Computation) : List (Binding 1) :=
  List.ofFn (fun z => if mask z then .poly (.lam e.embed) (OpenBody.bindings cap) else .mono (env z))

theorem mono_lookup (e : Resolved 1) (cap : Fin m → Computation) (mask : Fin k → Bool)
    (env : Fin k → Computation) (j : Fin k) (known : mask j = false) :
    (binds e cap mask env)[j.val]? = some (.mono (env j)) := by
  simp [binds,j.isLt,known]

theorem poly_lookup (e : Resolved 1) (cap : Fin m → Computation) (mask : Fin k → Bool)
    (env : Fin k → Computation) (j : Fin k) (known : mask j = true) :
    (binds e cap mask env)[j.val]? = some (.poly (.lam e.embed) (OpenBody.bindings cap)) := by
  simp [binds,j.isLt,known]

variable {table : List (SymbolicCenter.Ref n)} {e t f a b c : Resolved 1}
variable {m k : Nat} {mask : Fin k → Bool}

structure Packet (q : OpenBody.Packet table (m+1) e) (mask : Fin k → Bool) (t : Resolved 1) where
  code : Code n k
  scope_ok : bounded k t = true
  exact : ∀ v cap env out, Typing (SymbolicTyping.semantics table v) (binds e cap mask env) t.embed out ↔
    code.Holds q.code v cap env ∧ Comp.le Common.model (code.read q.code v cap env) out

def closedPacket (q : OpenBody.Packet table (m+1) e) (p : Composed.Packet table t)
    (closed : bounded 0 t = true) : Packet q mask t :=
  ⟨.closed p.code,bounded_mono t (Nat.zero_le _) closed,
    fun v _cap _env out => (closed_env _ t closed _ out).trans (p.exact v out)⟩

def monoPacket (q : OpenBody.Packet table (m+1) e) (j : Fin k) (only : mask j = false) :
    Packet q mask (.var j.val) :=
  ⟨.mono j,decide_eq_true j.isLt,by
    intro v cap env out
    exact (Yulang.I143.C679.PurePairLet.mono_var (mono_lookup e cap mask env j only)).trans
      ⟨fun le => ⟨trivial,le⟩,And.right⟩⟩

def usePacket (q : OpenBody.Packet table (m+1) e) (j : Fin k) (poly : mask j = true)
    (arg : Packet q mask a) : Packet q mask (.app (.var j.val) a) :=
  ⟨.polyCall j arg.code,Bool.and_eq_true_iff.mpr ⟨decide_eq_true j.isLt,arg.scope_ok⟩,by
    intro v cap env out
    let Γ := binds e cap mask env
    let value := arg.code.read q.code v cap env
    let known (ready : arg.code.Holds q.code v cap env) :
        C690.LetComposition.Minimum (SymbolicTyping.semantics table v) Γ a.embed value :=
      fun c => (arg.exact v cap env c).trans ⟨And.right,fun le => ⟨ready,le⟩⟩
    have lookup := poly_lookup e cap mask env j poly
    constructor
    · intro typed
      change Typing _ Γ (.app (.var j.val) a.embed) out at typed
      obtain ⟨_,_,_,_,works,_⟩ := (Typing.app_iff _ _ _ _ _).mp typed
      have ready := ((arg.exact v cap env _).mp works).1
      obtain ⟨holds,sub⟩ := (lexical_call_least q v cap Γ j.val lookup a.embed value out (known ready)).mp typed
      exact ⟨⟨ready,holds⟩,sub⟩
    · rintro ⟨⟨ready,holds⟩,sub⟩
      exact (lexical_call_least q v cap Γ j.val lookup a.embed value out (known ready)).mpr ⟨holds,sub⟩⟩

variable {closure : OpenBody.Packet table (m+1) e}

def pairPacket (p : Packet closure mask a) (q : Packet closure mask b) : Packet closure mask (.pair a b) :=
  ⟨.pair p.code q.code,Bool.and_eq_true_iff.mpr ⟨p.scope_ok,q.scope_ok⟩,by
    intro v cap env out
    constructor
    · intro typed
      change Typing _ _ (.pair a.embed b.embed) out at typed
      cases typed with
      | pair first second wider =>
        obtain ⟨l,ll⟩ := (p.exact v cap env _).mp first
        obtain ⟨r,rr⟩ := (q.exact v cap env _).mp second
        refine ⟨⟨l,r⟩,le_trans _ _ _ ?_ wider⟩
        exact ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨ll.1,rr.1⟩,
          fun z h => h.elim (fun e => .inl (ll.2 z e)) (fun e => .inr (rr.2 z e))⟩
    · rintro ⟨⟨l,r⟩,wider⟩
      exact .pair ((p.exact v cap env _).mpr ⟨l,comp_refl _⟩) ((q.exact v cap env _).mpr ⟨r,comp_refl _⟩) wider⟩

def callPacket (p : C690.FamilyComposition.Certified table f) (closed : bounded 0 f = true)
    (root : OuterSymbolic.Signature n) (sh : p.code = .imported root) (arg : Packet closure mask a) :
    Packet closure mask (.app f a) :=
  ⟨.importedCall root arg.code,Bool.and_eq_true_iff.mpr ⟨bounded_mono f (Nat.zero_le _) closed,arg.scope_ok⟩,by
    intro v cap env out
    let S := SymbolicTyping.semantics table v
    let Γ := binds e cap mask env
    let domain := pure (root.interpret v).accepts
    have fn : C690.LetComposition.Minimum S Γ f.embed (Comp.arrow Common.model domain (OpenBody.ret root v),Common.rowEmpty) := by
      intro c
      have value : p.code.read v = (Comp.arrow Common.model domain (OpenBody.ret root v),Common.rowEmpty) :=
        congrArg (fun code => code.read v) sh
      exact (closed_env S f closed Γ c).trans <| (p.proof v c).trans
        (Iff.of_eq (congrArg (fun x => Comp.le Common.model x c) value))
    have supplied (h : arg.code.Holds closure.code v cap env) : C690.LetComposition.Minimum S Γ a.embed (arg.code.read closure.code v cap env) :=
      fun c => (arg.exact v cap env c).trans ⟨And.right,fun le => ⟨h,le⟩⟩
    constructor
    · intro typed
      change Typing S Γ (.app f.embed a.embed) out at typed
      obtain ⟨_,_,_,function,argument,above⟩ := (Typing.app_iff _ _ _ _ _).mp typed
      have ready := ((arg.exact v cap env _).mp argument).1
      have check := (C690.ApplicationComposition.exact S Γ f.embed a.embed domain (OpenBody.ret root v) _
        Common.rowEmpty fn (supplied ready) out).mp (.app function argument above)
      exact ⟨⟨ready,check.1⟩,check.2⟩
    · rintro ⟨⟨ready,yes⟩,larger⟩
      exact (C690.ApplicationComposition.exact S Γ f.embed a.embed domain (OpenBody.ret root v) _
        Common.rowEmpty fn (supplied ready) out).mpr ⟨yes,larger⟩⟩

def variant (tag : Nat) (p : Packet closure mask a) : Packet closure mask (.variant tag a) :=
  ⟨.variant tag p.code,p.scope_ok,by
    intro v cap env out
    constructor
    · intro typed
      change Typing _ _ (.variant tag a.embed) out at typed
      cases typed with
      | variant first wider =>
        obtain ⟨l,ll⟩ := (p.exact v cap env _).mp first
        refine ⟨l,le_trans _ _ _ ?_ wider⟩
        exact ⟨(Common.common_variant_iff _ _ _).mpr ll.1,ll.2⟩
    · rintro ⟨l,wider⟩
      exact .variant ((p.exact v cap env _).mpr ⟨l,comp_refl _⟩) wider⟩

def branch (g : Packet closure mask a) (p : Packet closure mask b) (q : Packet closure mask c) :
    Packet closure mask (.branch a b c) :=
  ⟨.branch g.code p.code q.code,Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨g.scope_ok,p.scope_ok⟩,q.scope_ok⟩,by
    intro v cap env out
    constructor
    · intro typed
      change Typing _ _ (.branch a.embed b.embed c.embed) out at typed
      cases typed with
      | branch first second third wider =>
        obtain ⟨x,xx⟩ := (g.exact v cap env _).mp first
        obtain ⟨l,ll⟩ := (p.exact v cap env _).mp second
        obtain ⟨r,rr⟩ := (q.exact v cap env _).mp third
        refine ⟨⟨⟨x,xx.1⟩,l,r⟩,le_trans _ _ _ ?_ wider⟩
        exact ⟨Common.common_union_mono ll.1 rr.1,fun k h => h.elim (fun e => .inl (xx.2 k e))
          (fun e => .inr (e.elim (fun x => .inl (ll.2 k x)) (fun x => .inr (rr.2 k x))))⟩
    · rintro ⟨⟨⟨x,isBool⟩,l,r⟩,wider⟩
      exact .branch ((g.exact v cap env (.base .bool,(g.code.read closure.code v cap env).2)).mpr ⟨x,isBool,fun _ h => h⟩)
        ((p.exact v cap env _).mpr ⟨l,comp_refl _⟩) ((q.exact v cap env _).mpr ⟨r,comp_refl _⟩) wider⟩

def record (tag : Nat) (p : Packet closure mask a) (q : Packet closure mask b) : Packet closure mask (.record tag a b) :=
  ⟨.record tag p.code q.code,Bool.and_eq_true_iff.mpr ⟨p.scope_ok,q.scope_ok⟩,by
    intro v cap env out
    constructor
    · intro typed
      change Typing _ _ (.record tag a.embed b.embed) out at typed
      cases typed with
      | record first rest width wider =>
        obtain ⟨l,ll⟩ := (p.exact v cap env _).mp first
        obtain ⟨r,rr⟩ := (q.exact v cap env _).mp rest
        refine ⟨⟨l,r,Common.subtype_trans rr.1 width⟩,le_trans _ _ _ ?_ wider⟩
        exact ⟨Common.common_record_mono _ ll.1 rr.1,fun k h => h.elim (fun e => .inl (ll.2 k e))
          (fun e => .inr (rr.2 k e))⟩
    · rintro ⟨⟨l,r,width⟩,wider⟩
      exact .record ((p.exact v cap env _).mpr ⟨l,comp_refl _⟩) ((q.exact v cap env _).mpr ⟨r,comp_refl _⟩) width wider⟩

def field (tag : Nat) (p : Packet closure mask a) : Packet closure mask (.field tag a) :=
  ⟨.field tag p.code,p.scope_ok,by
    intro v cap env out
    constructor
    · intro typed
      change Typing _ _ (.field tag a.embed) out at typed
      cases typed with
      | field offered wider =>
        rename_i witness er
        obtain ⟨holds,interval⟩ := (p.exact v cap env _).mp offered
        have needed := (subtype_required_iff _ _ tag).mp interval.1
        cases h : fieldType [] tag (p.code.read closure.code v cap env).1 with
        | none => rw [h] at needed; contradiction
        | some payload =>
          have pay : Common.Subtype payload witness := by rw [h] at needed; exact needed
          refine ⟨⟨holds,payload,h⟩,?_⟩
          change Comp.le Common.model
            ((fieldType [] tag (p.code.read closure.code v cap env).1).getD .bottom,(p.code.read closure.code v cap env).2) out
          rw [h]
          exact le_trans (payload,(p.code.read closure.code v cap env).2) (witness,er) out ⟨pay,interval.2⟩ wider
    · rintro ⟨⟨holds,payload,projected⟩,wider⟩
      have needed := (subtype_required_iff (p.code.read closure.code v cap env).1 payload tag).mpr (by
        rw [projected]
        exact Common.subtype_refl _)
      have typed := (p.exact v cap env (Common.required tag payload,(p.code.read closure.code v cap env).2)).mpr
        ⟨holds,needed,fun _ h => h⟩
      refine .field typed ?_
      change Comp.le Common.model
        ((fieldType [] tag (p.code.read closure.code v cap env).1).getD .bottom,(p.code.read closure.code v cap env).2) out at wider
      rw [projected] at wider
      exact wider⟩


end Yulang.I144.C692.PolyBody
