import Fresh.ScriptNormalArms

/-! Generate columns directly from Boolean record tests. Unit is the
    environment of these arms, so a pure default has one possible result.
    A suspended default may return either bit. -/
namespace Fresh.Effect.Packet.FieldMatch.Normal.Boolean
open ScriptRows.Clauses ProductCoverage.Matrix
variable {F B : Type} [DecidableEq F] {n : Nat}

abbrev BitField (F : Type) := Field F Bool Unit
abbrev Case (F B : Type) := Arm F Bool Unit B

def literal {V : Type} : Expr Unit V → Option V
  | .pure f => some (f ())
  | _ => none

theorem literal_eq {V : Type} (t : Expr Unit V) (v : V) (h : literal t = some v) :
    t = .pure (fun _ => v) := by
  cases t <;> simp [literal] at h
  subst v
  rfl

def absent (f : BitField F) : Bool :=
  match f.fallback with
  | none => false
  | some t => (literal t).elim (f.accept false && f.accept true) f.accept

omit [DecidableEq F] in
theorem absence (f : BitField F) (r : F → Option Bool) (h : r f.name = none)
    (ok : absent f = true) : Covered r f := by
  unfold Covered
  rw [h]
  cases e : f.fallback with
  | none => simp [absent,e] at ok
  | some t =>
    cases value : literal t with
    | some v =>
      rw [literal_eq t v value]
      have h : f.accept v = true := by simpa [absent,e,value] using ok
      exact fun _ _ => h
    | none =>
      have all : f.accept false = true ∧ f.accept true = true := by simpa [absent,e,value] using ok
      intro n env
      apply Trace.Fits.mono (everything _) (fun _ => id)
      intro b _
      cases b
      · exact all.1
      · exact all.2

def column (k : F) : Axis (Case F B) :=
  .optional (fun a => a.fields.all fun f => f.name != k || absent f)
    (.bits fun a b => a.fields.all fun f => f.name != k || f.accept b)

def encode (ks : List F) (r : F → Option Bool) :
    ProductCoverage.Matrix.Input (ks.map (column (B := B))) :=
  match ks with
  | [] => ()
  | k :: rest => (r k,encode rest r)

theorem reflects (ks : List F) (arms : List (Case F B))
    (keys : ∀ a ∈ arms, ∀ f ∈ a.fields, f.name ∈ ks) :
    Reflects id arms (ks.map column) (encode ks) := by
  intro r a mem hitRow f m
  have key := keys a mem f m
  change Covered r f
  clear keys
  induction ks with
  | nil => contradiction
  | cons k ks ih =>
    change (column k).accept a (r k) = true ∧ Matches (ks.map column) a (encode ks r) at hitRow
    rcases List.mem_cons.mp key with eq|tail
    · subst k
      have yes := hitRow.1
      cases h : r f.name with
      | none =>
        apply absence f r h
        simp [column,Axis.accept,Option.elim,h] at yes
        simpa using yes f m
      | some b =>
        simp [column,Axis.accept,Option.elim,h] at yes
        simpa [Covered,h] using yes f m
    · exact ih hitRow.2 tail

theorem checked (ks : List F) (arms : List (Case F B))
    (keys : ∀ a ∈ arms, ∀ f ∈ a.fields, f.name ∈ ks)
    (ok : unguarded (ks.map column) arms (fun a => a.guard.isSome) = true)
    (p : Handler F Bool Unit (F → Option Bool) B) (l r : Unit × (F → Option Bool) → B) :
    ({p with value := compile id l arms}).run (n := n) () =
      ({p with value := compile id r arms}).run () :=
  independent _ _ _ _ (reflects ks arms keys) ok p l r ()

def exampleArm (b d : Bool) : Case Unit Bool :=
  ⟨[⟨(),some (.pure fun _ => d),some (· == b),fun _ _ => ()⟩],none,.pure fun _ => b⟩

theorem total :
    unguarded [column ()] [exampleArm true true,exampleArm false true]
      (fun a => a.guard.isSome) = true := by decide +kernel

theorem hole :
    unguarded [column ()] [exampleArm true false,exampleArm false true]
      (fun a => a.guard.isSome) = false := by decide +kernel

end Fresh.Effect.Packet.FieldMatch.Normal.Boolean
