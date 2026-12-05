import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Final655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

/-- Transport a lexical subwindow to an already witnessed original block;
offsets use UTF-8 byte counts, not codepoint counts. -/
def afterPrefix655 (base : FileSite) (pre tok : String) : FileSite :=
  {base with
    lo := base.lo + pre.utf8ByteSize
    hi := base.lo + pre.utf8ByteSize + tok.utf8ByteSize}

theorem exact_lexical_subwindow655 {files : List OriginalFile} {whole pre tok post : String}
    {base : FileSite} (read : WindowInOriginal files whole.toUTF8 base)
    (cut : whole = pre ++ (tok ++ post)) (positive : 0 < tok.utf8ByteSize) :
    WindowInOriginal files tok.toUTF8 (afterPrefix655 base pre tok) := by
  obtain ⟨f,uf,valid,bound,source⟩ := read
  have length := congrArg ByteArray.size source
  rw [ByteArray.size_extract,Nat.min_eq_left bound] at length
  change base.hi - base.lo = whole.utf8ByteSize at length
  have bytes := congrArg String.utf8ByteSize cut
  simp only [String.utf8ByteSize_append] at bytes
  have inside : base.lo + pre.utf8ByteSize + tok.utf8ByteSize ≤ base.hi := by omega
  have lexical : whole.toUTF8.extract pre.utf8ByteSize (pre.utf8ByteSize+tok.utf8ByteSize) =
      tok.toUTF8 := by
    rw [cut]
    change (pre ++ (tok ++ post)).toByteArray.extract pre.toByteArray.size
      (pre.toByteArray.size+tok.toByteArray.size) = tok.toByteArray
    rw [String.toByteArray_append (s := pre),String.toByteArray_append (s := tok)]
    exact (ByteArray.extract_append_size_add (a := pre.toByteArray) (i := 0)).trans
      (ByteArray.extract_append_eq_left rfl)
  refine ⟨f,uf,?_,Nat.le_trans inside bound,?_⟩
  · dsimp only [afterPrefix655]
    omega
  · rw [← source,ByteArray.extract_extract,← Nat.add_assoc,Nat.min_eq_left inside] at lexical
    exact lexical

def aliasText655 (p : DemandPair655) : String := "'" ++ p.binder

def providerPrefix655 (p : DemandPair655) : String :=
  "    where " ++ p.provider.clause.role ++ "(" ++
    (match p.seed with | some seed => seed | none => aliasText655 p) ++ ", " ++
    p.provideSlot ++ " = "

def providerInputPrefix655 (p : DemandPair655) : String :=
  "    where " ++ p.provider.clause.role ++ "("

def consumerPrefix655 (p : DemandPair655) : String :=
  "    where " ++ p.consumer.clause.role ++ "("

def consumerSuffix655 (p : DemandPair655) : String :=
  ", " ++ p.consumeSlot ++ " = " ++ p.expected ++ ")"

def aliasOutput655 (p : DemandPair655) : FileSite :=
  afterPrefix655 p.provider.span (providerPrefix655 p) (aliasText655 p)

def aliasInput655 (p : DemandPair655) : FileSite :=
  afterPrefix655 p.consumer.span (consumerPrefix655 p) (aliasText655 p)

def aliasSelf655 (p : DemandPair655) : FileSite :=
  afterPrefix655 p.provider.span (providerInputPrefix655 p) (aliasText655 p)

private theorem alias_nonempty655 (p : DemandPair655) : 0 < (aliasText655 p).utf8ByteSize := by
  simp only [aliasText655,String.utf8ByteSize_append]
  have one : "'".utf8ByteSize = 1 := rfl
  omega

theorem provider_alias_render655 (p : DemandPair655)
    (s : DemandPairShapes655 p.provider p.consumer p) :
    p.provider.clause.emit = providerPrefix655 p ++ (aliasText655 p ++ ")") := by
  have form := s.2.2.1
  have input := s.2.2.2.2.2
  cases seed : p.seed with
  | none =>
    have a : p.provider.clause.args = [.var p.binder] := by simpa [ProviderInputWritten655,seed] using input
    simp [Where2.emit,form,a,providerPrefix655,seed,aliasText655,Pat.emit,Rhs.emit,
      String.intercalate_cons_cons,String.append_assoc]
  | some n =>
    have a : p.provider.clause.args = [.nominal n] := by simpa [ProviderInputWritten655,seed] using input
    simp [Where2.emit,form,a,providerPrefix655,seed,aliasText655,Pat.emit,Rhs.emit,
      String.intercalate_cons_cons,String.append_assoc]

theorem consumer_alias_render655 (p : DemandPair655)
    (s : DemandPairShapes655 p.provider p.consumer p) :
    p.consumer.clause.emit = consumerPrefix655 p ++ (aliasText655 p ++ consumerSuffix655 p) := by
  have form := s.2.2.2.1
  have args := s.2.2.2.2.1
  simp [Where2.emit,form,args,consumerPrefix655,consumerSuffix655,aliasText655,Pat.emit,Rhs.emit,
    String.intercalate_cons_cons,String.append_assoc]

theorem alias_physical_windows655 {files : List OriginalFile} {rs : List Role2} {h : HeadRead}
    {ws : List WhereAt} {p : DemandPair655} (auth : DemandPairWritten655 files rs h ws p) :
    WindowInOriginal files (aliasText655 p).toUTF8 (aliasOutput655 p) ∧
    WindowInOriginal files (aliasText655 p).toUTF8 (aliasInput655 p) ∧
    (p.seed = none → WindowInOriginal files (aliasText655 p).toUTF8 (aliasSelf655 p)) := by
  obtain ⟨_,shape,op,con,_,_,_⟩ := auth
  have render := provider_alias_render655 p shape
  have consumer := consumer_alias_render655 p shape
  refine ⟨exact_lexical_subwindow655 op render (alias_nonempty655 p),
    exact_lexical_subwindow655 con consumer (alias_nonempty655 p),?_⟩
  intro self
  have reshape : p.provider.clause.emit = providerInputPrefix655 p ++
      (aliasText655 p ++ (", " ++ p.provideSlot ++ " = " ++ (aliasText655 p ++ ")"))) := by
    rw [render]
    simp [providerPrefix655,providerInputPrefix655,self,String.append_assoc]
  exact exact_lexical_subwindow655 op reshape (alias_nonempty655 p)

theorem original_pair_where_order655 {f : OriginalFile} {b : Block} {h : HeadRead}
    {p c : WhereAt} (read : OriginalWhereWritten f b h [p,c]) :
    p.span.path = c.span.path ∧ p.span.hi + 1 = c.span.lo := by
  obtain ⟨_,hd,ls,_,written⟩ := read
  generalize rowsEq : ls.takeWhile (fun x => x.startsWith "    where ") = raw at written
  clear rowsEq
  cases written with
  | step parse spelling names win tail =>
    cases tail with
    | step parse' spelling' names' win' tail' =>
      simp only [tokenSite,String.utf8ByteSize_append]
      have one : "\n".utf8ByteSize = 1 := rfl
      exact ⟨True.intro,by omega⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
