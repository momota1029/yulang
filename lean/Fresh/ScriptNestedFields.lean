import Fresh.ScriptFieldHandler

/-! §3b.3, §5.2. A nested record pattern without an outer default
    starts with a presence test. Index the child fields by some k.
    The value stored at none is only a witness of presence. -/
namespace Fresh.Effect.Packet.FieldMatch.Nested
open ScriptRows ScriptRows.OpenRecord
variable {F V Γ : Type} {n : Nat}

def paths (token : V) (r : Option (F → Option V)) : Option F → Option V
  | none => r.map fun _ => token
  | some k => r.bind fun child => child k

def demand (outer : Bool) (required : F → Bool) : Option F → Bool
  | none => outer
  | some k => outer && required k

def liftField (f : Field F V Γ) : Field (Option F) V Γ :=
  ⟨some f.name,f.fallback,f.test,f.bind⟩

def fields (fs : List (Field F V Γ)) : List (Field (Option F) V Γ) :=
  ⟨none,none,none,fun env _ => env⟩ :: fs.map liftField

theorem absent (token : V) (fs : List (Field F V Γ)) (env : Γ) :
    run (n := n) (paths token none) (fields fs) env = .ret none :=
  miss _ _ rfl rfl

theorem present (token : V) (r : F → Option V) (fs : List (Field F V Γ)) (env : Γ) :
    run (n := n) (paths token (some r)) (fields fs) env = run r fs env := by
  change run (paths token (some r)) (fs.map liftField) env = run r fs env
  induction fs generalizing env with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons,run,paths,Option.bind_some,liftField,Field.accept,ih]
    cases r f.name <;> rfl

theorem total (outer : Bool) (required : F → Bool) (fs : List (Field F V Γ)) :
    (fields fs).all (Field.total (demand outer required)) =
      (outer && fs.all (Field.total required)) := by
  cases outer
  · simp [fields,Field.total,demand]
  · simp [fields,Field.total,demand,List.all_map,Function.comp_def,liftField]
    rfl

theorem effects (fs : List (Field F V Γ)) :
    (fields fs).flatMap Field.effects = fs.flatMap Field.effects := by
  simp [fields,Field.effects,List.flatMap_map,liftField]
  rfl

def store (token : V) (outer : Key → Bool) (required : Key → F → Bool)
    (data : Key → Nat → Option (F → Option V))
    (has : ∀ o x, outer o = true → (data o x).isSome = true)
    (inside : ∀ o x r, data o x = some r → ∀ k, required o k = true → (r k).isSome = true) :
    Store (Option F) V where
  required o := demand (outer o) (required o)
  read o x := paths token (data o x)
  present o x k h := by
    cases k with
    | none => simp [paths,has o x h]
    | some f =>
      obtain ⟨needed,child⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨r,eq⟩ := Option.isSome_iff_exists.mp (has o x needed)
      exact by simpa [paths,eq] using inside o x r eq f child


namespace Examples
def take : Key := ⟨0,0⟩
def ask : Key := ⟨1,0⟩

def packets : Store (Option Unit) Nat :=
  store 0 (fun _ => false) (fun _ _ => false)
    (fun _ x => if x == 0 then none else some fun _ => none)
    (by simp) (by simp)

def pick : Handler (Option Unit) Nat Nat Nat Nat :=
  let x : Field Unit Nat Nat := ⟨(),some (.send ask fun _ => 0),none,fun _ v => v⟩
  ⟨packets,.send take id,.pure Prod.snd,
    [⟨take,fields [x],none,.pure id,3⟩,⟨take,[],none,.pure fun _ => 31,4⟩],1,2,5⟩

theorem effects :
    pick.operations [] (⟨{},[],⟨[],[]⟩,[],0,5,0,5⟩ : Context Nat)
      (Form.empty (κ := Nat)) [] (.known []) (fun _ => .glob) = some [ask] := by decide +kernel

theorem skip : pick.run (n := 1) 0 = .ret 31 := by rfl

theorem twice :
    (pick.run (n := 1) 1).handle (raw ask) (fun _ => true) .ret
      (fun _ k => (k 2).bind fun a => (k 4).bind fun b => .ret (a+b)) = .ret 6 := by rfl

end Examples

end Fresh.Effect.Packet.FieldMatch.Nested
