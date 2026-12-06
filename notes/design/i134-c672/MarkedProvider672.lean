import LoadedOperation672
import Visibility672

namespace Dots.I134.C672.Marked
open Dots.I134.C672 Dots.I134.C672.Visibility Dots.I134.C671 Dots.I134.C670
open Dots.I137.C669 Dots.I137.C667.Mask
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

structure Provider where
  file : File
  modifier : Modifier
  deriving DecidableEq, Repr

structure Origin where
  provider : Provider
  consumer : File
  names : PlainAct
  deriving DecidableEq, Repr

def chosenAt (named : PlainAct) (f : File) : Option Provider := do
  let (mark,actual) ← readMarked f.bytes
  if actual = named then some ⟨f,mark⟩ else none

def OriginalProvider (named : PlainAct) (f : File) (p : Provider) : Prop :=
  p.file = f ∧ Canonical f.bytes p.modifier named

theorem chosen_at_exact (name : PlainAct) (f : File) (p : Provider) :
    chosenAt name f = some p ↔ OriginalProvider name f p := by
  constructor
  · intro h
    unfold chosenAt at h
    obtain ⟨⟨mark,actual⟩,parse,ok⟩ := Option.bind_eq_some_iff.mp h
    by_cases same : actual = name
    · subst actual
      have eq : Provider.mk f mark = p := by simpa using ok
      cases eq
      exact ⟨rfl,(read_marked_exact _ _ _).mp parse⟩
    · simp [same] at ok
  · rintro ⟨rfl,written⟩
    cases p
    simp [chosenAt,(read_marked_exact _ _ _).mpr written]

def sourceProviders (scope : ReadEntry) (names : PlainAct) : List Provider :=
  (scope.children.map (fun c => projectFile c.file)).filterMap (chosenAt names)

theorem provider_list_iff_original (scope : ReadEntry) (n : PlainAct) (p : Provider) :
    p ∈ sourceProviders scope n ↔
      ∃ c ∈ scope.children, OriginalProvider n (projectFile c.file) p := by
  simp [sourceProviders,List.mem_filterMap,chosen_at_exact]

/-- No executable reader occurs in the source relation. A child either
provides no exact canonical declaration for the query, or contributes its
one verbatim provider at that position. -/
inductive ProviderList (name : PlainAct) : List DirectChild → List Provider → Prop
  | nil : ProviderList name [] []
  | skip {c cs ps} : (¬ ∃ p, OriginalProvider name (projectFile c.file) p) →
      ProviderList name cs ps → ProviderList name (c::cs) ps
  | keep {c cs p ps} : OriginalProvider name (projectFile c.file) p →
      ProviderList name cs ps → ProviderList name (c::cs) (p::ps)

theorem scan_providers_exact (name : PlainAct) (children : List DirectChild) (ps : List Provider) :
    (children.map (fun c => projectFile c.file)).filterMap (chosenAt name) = ps ↔
      ProviderList name children ps := by
  constructor
  · induction children generalizing ps with
    | nil =>
      intro h
      cases h
      exact .nil
    | cons c cs ih =>
      intro h
      cases e : chosenAt name (projectFile c.file) with
      | none =>
        have no : ¬ ∃ p, OriginalProvider name (projectFile c.file) p := by
          rintro ⟨p,w⟩
          have yes := (chosen_at_exact _ _ _).mpr w
          rw [e] at yes
          contradiction
        exact .skip no (ih _ (by simpa [e] using h))
      | some p =>
        have exactHead := (chosen_at_exact _ _ _).mp e
        have result : p :: (cs.map (fun c => projectFile c.file)).filterMap (chosenAt name) = ps := by
          simpa [e] using h
        cases result
        exact .keep exactHead (ih _ rfl)
  · intro h
    induction h with
    | nil => rfl
    | @skip c _ _ no tail ih =>
      have e : chosenAt name (projectFile c.file) = none := by
        cases x : chosenAt name (projectFile c.file) with
        | none => rfl
        | some p => exact False.elim (no ⟨p,(chosen_at_exact _ _ _).mp x⟩)
      simp [e,ih]
    | keep yes tail ih =>
      have e := (chosen_at_exact _ _ _).mpr yes
      simp [e,ih]

def scanIn (scope : ReadEntry) (q : Query) : Option Origin := do
  let .direct0 f o ← fromOriginal scope.file.bytes.data.toList q.window | none
  let names : PlainAct := ⟨f,o⟩
  let [p] := sourceProviders scope names | none
  return ⟨p, projectFile scope.file, names⟩

def scan (files : List OriginalFile) (q : Query) : Option Origin := do
  let scope ← readEntry files q.consumer
  scanIn scope q

def AuthoredResult (files : List OriginalFile) (q : Query) (out : Origin) : Prop :=
  ∃ scope, EntryReadWritten files q.consumer scope ∧
    out.consumer = projectFile scope.file ∧
    BodyOriginWritten scope.file.bytes.data.toList q.window (.direct0 out.names.family out.names.operation) ∧
    ProviderList out.names scope.children [out.provider]

theorem scoped_scan_exact (files : List OriginalFile) (q : Query) (out : Origin) :
    scan files q = some out ↔ AuthoredResult files q out := by
  unfold scan AuthoredResult
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,direct_entry_exact]
  constructor
  · rintro ⟨scope,relation,run⟩
    unfold scanIn at run
    obtain ⟨b,rb,rem⟩ := Option.bind_eq_some_iff.mp run
    cases b with
    | pureTrue => contradiction
    | direct0 f o =>
      change (match sourceProviders scope ⟨f,o⟩ with
        | [p] => some ⟨p,projectFile scope.file,⟨f,o⟩⟩
        | _ => none) = some out at rem
      split at rem
      next p pr =>
        cases rem
        exact ⟨scope,relation,rfl,(body_origin_exact _ _ _).mp rb,(scan_providers_exact _ _ _).mp pr⟩
      next => contradiction
  · rintro ⟨r,load,fileEq,body,only⟩
    have chosen : sourceProviders r out.names = [out.provider] := (scan_providers_exact _ _ _).mpr only
    exact ⟨r,load,by
      cases out
      simp_all [scanIn, (body_origin_exact _ _ _).mpr body]⟩

theorem operation_byte_names_and_label
    (raw : Bytes) (m : Modifier) (d : PlainAct) (known : Canonical raw m d) :
    originalSlice raw ⟨4,4+d.family.length⟩ = d.family ∧
    originalSlice raw ⟨4+d.family.length+10,4+d.family.length+10+d.operation.length⟩ = d.operation ∧
    originalSlice raw ⟨4+d.family.length+6,4+d.family.length+6+(spelling m).length⟩ = spelling m := by
  have modBytes := modifier_exact_bytes raw m d known
  obtain ⟨r,_,_⟩ := known
  have a := middle_original_slice start d.family (mid m ++ d.operation ++ finish)
  have b := middle_original_slice (start ++ d.family ++ mid m) d.operation finish
  have startLen : start.length = 4 := rfl
  exact ⟨by simpa only [r,List.append_assoc,startLen] using a,
    by simpa only [r,List.append_assoc,List.length_append,mid_length,Nat.add_assoc,startLen] using b,
    modBytes⟩

theorem successful_scan_recovers_actual_loader_edge_and_names
    (files : List OriginalFile) (q : Query) (out : Origin) (h : scan files q = some out) :
    ∃ scope c b, EntryReadWritten files q.consumer scope ∧ c ∈ scope.children ∧
      b ∈ scope.directives ∧ ChildWritten files b c ∧ IsOriginalBlock scope.file b ∧
      out.provider.file = projectFile c.file ∧
      Canonical c.file.bytes.data.toList out.provider.modifier out.names ∧
      BodyOriginWritten scope.file.bytes.data.toList q.window (.direct0 out.names.family out.names.operation) := by
  obtain ⟨scope,load,_,body,only⟩ := (scoped_scan_exact _ _ _).mp h
  have chosen : sourceProviders scope out.names = [out.provider] := (scan_providers_exact _ _ _).mpr only
  have mem : out.provider ∈ sourceProviders scope out.names := by simp [chosen]
  obtain ⟨c,cm,e,canon⟩ := (provider_list_iff_original _ _ _).mp mem
  obtain ⟨b,bd,edge,physical⟩ := loaded_child_has_origin_in_original_entry files q.consumer scope load c cm
  exact ⟨scope,c,b,load,cm,bd,edge,physical,e,canon,body⟩

#print axioms chosen_at_exact
#print axioms provider_list_iff_original
#print axioms scan_providers_exact
#print axioms scoped_scan_exact
#print axioms operation_byte_names_and_label
#print axioms successful_scan_recovers_actual_loader_edge_and_names
end Dots.I134.C672.Marked
