import Fresh.FoldCode
import Fresh.FieldScalar

/-! One parameter-threading handler, scalar update callbacks and a
    final read. Lower the field body and the nested escape handler
    before eliminating the outer handler. -/
namespace Fresh.Effect.Fold.Local
open Interval Branch.FieldScalar
variable {n : Nat}

structure Ops (n : Nat) where
  load : Mark n
  save : Mark n
  exit : Mark n
  diff : save ≠ load
  fresh : load ≠ exit

def payload : Body → Option Nat
  | .arg => none
  | .int i => some i
  | .bit b => some (if b then 1 else 0)

def source (o : Ops n) : List Body → Trace n Nat
  | [] => read o.load o.save o.exit
  | b::bs =>
    (modify o.load o.save (fun x => .ret ((payload b).getD x))).bind fun _ => source o bs

def lower (o : Ops n) : List Body → Script n
  | [] => [⟨o.load,some 0⟩]
  | b::bs => ⟨o.load,some 0⟩ :: ⟨o.save,payload b⟩ :: lower o bs

theorem lower_exact (o : Ops n) (bs) (prev) :
    run prev (lower o bs) = source o bs := by
  induction bs generalizing prev with
  | nil => rw [source,read_exact _ _ _ o.fresh]; rfl
  | cons b bs ih =>
    simp only [lower,source,run,modify,send,Trace.bind,ih]
    rfl

def result (x : Nat) : List Body → Nat
  | [] => x
  | b::bs => result ((payload b).getD x) bs

theorem state (o : Ops n) (bs) (x) :
    handle (cell o.load o.save) x (source o bs) = .ret (result x bs) := by
  induction bs generalizing x with
  | nil => exact read_handled _ _ _ o.fresh _
  | cons b bs ih =>
    rw [source,pure_update _ _ o.diff]
    exact ih _

def code (o : Ops n) (bs) := emit (cell o.load o.save) (lower o bs)

theorem total (o : Ops n) (bs) : (code o bs).isSome = true := by
  rw [code,closed_iff _ _ 0,lower_exact,state]
  exact ⟨_,rfl⟩

theorem correct (o : Ops n) (bs) {c} (ok : code o bs = some c)
    (x : Nat) (machine : Mono.Machine) :
    c.run machine x = .ok (Int.ofNat (result x bs)) := by
  obtain ⟨y,h,r⟩ := emitted ok x machine
  rw [lower_exact,state] at h
  cases h
  exact r

theorem size (o : Ops n) (bs) : (lower o bs).length = 2 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [lower,List.length_cons,ih]
    omega

theorem steps (o : Ops n) (bs) :
    (compile (cell o.load o.save) (some .input) .input (lower o bs)).1 ≤ 2 * bs.length + 1 :=
  by rw [← size o bs]; exact compile_cost ..

def siteFor (o : Ops n) (i : Nat) (b : Body) : Site n :=
  ⟨b,⟨.var i,.var i⟩,⟨⟨[],[0]⟩,⟨[o.load,o.save],[0]⟩⟩⟩

def system (o : Ops n) (bs : List Body) (i : Nat) (start expected : Named.Term)
    (base : Center.System) : Center.System :=
  (bs.map (siteFor o i)).flatMap Site.edges ++
    (.le start (.var i) :: .le (.var i) expected :: base)

/-- The store stays at the same type across the whole script. The
    initializer and the use of the read result give independent bounds. -/
def Accepts (o : Ops n) (bs : List Body) (i : Nat) (start expected : Named.Term)
    (base : Center.System) (d : Center.Declarations) (ρ : Named.Env) :=
  (∀ b ∈ bs, (siteFor o i b).Accepts d ρ [o.load,o.save]) ∧
  Center.Le d (Named.eval ρ start) (ρ i) ∧ Center.Le d (ρ i) (Named.eval ρ expected) ∧
  Center.Satisfies d base ρ

theorem principal (o : Ops n) (bs i start expected base d ρ) :
    (∃ table c, Center.infer d (system o bs i start expected base) = some table ∧
      Center.Admits d table ρ ∧ code o bs = some c) ↔
    Accepts o bs i start expected base d ρ := by
  have rows : effects (bs.map (siteFor o i)) ⊆ [o.load,o.save] := by
    intro m mem
    obtain ⟨s,hs,found⟩ := List.mem_flatMap.mp mem
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hs
    exact found
  have inf := Branch.FieldScalar.principal (bs.map (siteFor o i))
    (.le start (.var i) :: .le (.var i) expected :: base) d ρ [o.load,o.save]
  rw [and_iff_right rows] at inf
  have eq : (∃ out, Center.infer d (system o bs i start expected base) = some out ∧
      Center.Admits d out ρ) ↔ Accepts o bs i start expected base d ρ := by
    simpa only [system,List.forall_mem_map,Accepts,Center.Satisfies,List.forall_mem_cons,
      Center.Meaning,Named.eval] using inf
  rw [← eq]
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (total o bs)
  exact ⟨fun ⟨t,_,a,b,_⟩ => ⟨t,a,b⟩,fun ⟨t,a,b⟩ => ⟨t,c,a,b,hc⟩⟩

end Fresh.Effect.Fold.Local
