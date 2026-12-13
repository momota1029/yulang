import Fresh.UnionConsumerSource

/-! A call checks the run-time owner, tag, payload arity and the
    selected argument mask. Only the first matching arm executes.
    The dispatch itself adds no recursive call or synthetic wrapper. -/
namespace Fresh.Interval.UnionFlow.Returns.Consumer
open Heads (Source)
open Specialize (key)

structure Argument where
  owner : Nat
  tag : Nat
  payload : Option Value

def Argument.value (v : Argument) : Value := v.payload.getD (.bit false)

def Argument.Fits (v : Argument) (o : Nat) (d : Layout) (xs : Args) :=
  v.owner = o ∧ ∃ p, d.field v.tag = some p ∧
    (v.payload.isNone = true ↔ p = 0) ∧ (argument xs p).ty v.value.kind

def Argument.fits (v : Argument) (o : Nat) (d : Layout) (xs : Args) :=
  v.owner == o && (d.field v.tag).any fun p =>
    (v.payload.isNone == decide (p = 0)) && (argument xs p).get v.value.kind

theorem Argument.checked (v : Argument) (o d xs) :
    v.fits o d xs = true ↔ v.Fits o d xs := by
  cases h : d.field v.tag <;> cases z : v.payload <;> simp [fits,Fits,h,z,Bits.ty]

def Argument.datum (v : Argument) := Datum.tagged v.owner v.tag v.value

def Library.run (l : Library) (xs : Args) (n : Nat) (v : Argument) : Option Result :=
  if v.fits l.owner l.layout xs then
    some (dispatch (drive (load l.file) n) l.owner l.first v.datum)
  else none

def Definition.eval (d : Definition) (m : Source) (n : Nat) (v : Argument) :=
  dispatch (m.run n) d.owner d.first v.datum

def meaning (t : Masks) : Row := fun i => (mask t i).ty

theorem instanceOfValue {m : Module} {rel i k a r} (closed : m.Closed)
    (sol : m.Solution rel) (mem : i ∈ m.names) (ok : rel i k a r)
    {v : Value} (arg : a v.kind) : m.Supports i k v.kind r := by
  have law := (sol i mem).2
  obtain ⟨s,group,head,sub,out⟩ := (law ..).mp ok
  refine ⟨closed,mem,rel,sol,(law ..).mpr ⟨s,group,head,?_,out⟩⟩
  intro b eq
  cases eq
  exact sub _ arg

theorem safety {m : Source} {i k v r file} (built : m.compile = some file)
    (use : m.Supports i k (Value.kind v) r) (n) :
    drive (load file) n i v = m.run n i v ∧
      (drive (load file) n i v).Safe m.catalog k r := by
  obtain ⟨e,hit,offered⟩ := (m.exact_lookup ..).mp use
  rw [Heads.Source.lookup,built,Option.bind_some] at hit
  obtain ⟨eq,safe⟩ := m.executes built n v hit
  exact ⟨eq,wider safe offered.1 (fun j _ => offered.2 j)⟩

theorem actual {x : Result} {ds h k r} (same : ∀ l, h = some l → l = k)
    (ok : x.Safe ds (Option.getD h .scalar) (returns h r)) : x.Safe ds k r := by
  cases h with
  | none => exact never_ok ok rfl _ _
  | some l => cases same l rfl; exact ok

namespace Definition
variable (d : Definition) (m : Source)

theorem executes {l xs t} (ok : d.compile m = some l) (call : (l.infer xs).masks = some t)
    (n : Nat) (v : Argument) (arg : v.Fits d.owner (m.catalog d.owner) xs) :
    l.run xs n v = some (d.eval m n v) ∧
      (d.eval m n v).Safe m.catalog l.plan.kind (meaning t) := by
  have offer : l.Offers xs l.plan.kind (meaning t) := ⟨rfl,t,call,fun _ _ => id⟩
  obtain ⟨_,decl,s,rel,least,closed,sol,len,choice,arms⟩ := d.sound m ok offer
  obtain ⟨built,owner,layout,first,_⟩ := d.image m ok
  have check := (v.checked ..).mpr arg
  obtain ⟨o,j,f,_,value⟩ := arg
  have lt : v.tag < d.first.size := by
    rw [← len]
    have eq := (Option.filter_eq_some_iff.mp f).1
    exact (Array.getElem?_eq_some_iff.mp eq).elim (fun h _ => h)
  let i := d.first[v.tag]
  have found : d.first[v.tag]? = some i := Array.getElem?_eq_getElem lt
  have mem := d.covered found
  obtain ⟨p,field,use⟩ := arms _ mem
  have same : p = j := Option.some.inj (field.symm.trans f)
  subst p
  have supports := instanceOfValue closed sol (decl _ mem) use (v := v.value) value
  have hit : m.Supports i ((s (m.result i)).getD .scalar) v.value.kind
      (returns (s (m.result i)) (meaning t)) := ⟨s,least,supports⟩
  obtain ⟨eq,safe⟩ := safety (v := v.value) built hit n
  simp only [Library.run,owner,layout,first,check,↓reduceIte,eval,Argument.datum,dispatch,
    o,found,eq,true_and]
  rw [← eq]
  exact actual (choice.1 _ mem) safe

theorem rejects {l} (ok : d.compile m = some l) (xs n v) :
    l.run xs n v = none ↔ ¬v.Fits d.owner (m.catalog d.owner) xs := by
  obtain ⟨_,owner,layout,_⟩ := d.image m ok
  simp [Library.run,owner,layout,Argument.checked]

end Definition
end Fresh.Interval.UnionFlow.Returns.Consumer
