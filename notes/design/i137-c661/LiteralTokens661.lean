import Yulang.I137C661TokenLex

namespace I137Terminal661

def auditedCallLine661 : String := "my answer = ({slot: wind released}).render (cobalt::blue)"

private theorem maximalLiteral (pr : Char → Bool) (chunk rest : List Char)
    (h : chunk.all pr = true) (g : (rest.head?.map pr).getD false = false) :
    Maximal pr chunk rest :=
  ⟨h,by intro a e; simpa [e] using g⟩

private def rest0 : List Char := ['m','y',' ','a','n','s','w','e','r',' ','=',' ','(','{','s','l','o','t',':',' ','w','i','n','d',' ','r','e','l','e','a','s','e','d','}',')','.','r','e','n','d','e','r',' ','(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks0 : List Token := [.word "my",.gap,.word "answer",.gap,.p '=',.gap,.p '(',.p '{',.word "slot",.p ':',.gap,.word "wind",.gap,.word "released",.p '}',.p ')',.p '.',.word "render",.gap,.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest1 : List Char := [' ','a','n','s','w','e','r',' ','=',' ','(','{','s','l','o','t',':',' ','w','i','n','d',' ','r','e','l','e','a','s','e','d','}',')','.','r','e','n','d','e','r',' ','(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks1 : List Token := [.gap,.word "answer",.gap,.p '=',.gap,.p '(',.p '{',.word "slot",.p ':',.gap,.word "wind",.gap,.word "released",.p '}',.p ')',.p '.',.word "render",.gap,.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest2 : List Char := ['a','n','s','w','e','r',' ','=',' ','(','{','s','l','o','t',':',' ','w','i','n','d',' ','r','e','l','e','a','s','e','d','}',')','.','r','e','n','d','e','r',' ','(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks2 : List Token := [.word "answer",.gap,.p '=',.gap,.p '(',.p '{',.word "slot",.p ':',.gap,.word "wind",.gap,.word "released",.p '}',.p ')',.p '.',.word "render",.gap,.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest3 : List Char := [' ','=',' ','(','{','s','l','o','t',':',' ','w','i','n','d',' ','r','e','l','e','a','s','e','d','}',')','.','r','e','n','d','e','r',' ','(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks3 : List Token := [.gap,.p '=',.gap,.p '(',.p '{',.word "slot",.p ':',.gap,.word "wind",.gap,.word "released",.p '}',.p ')',.p '.',.word "render",.gap,.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest4 : List Char := ['=',' ','(','{','s','l','o','t',':',' ','w','i','n','d',' ','r','e','l','e','a','s','e','d','}',')','.','r','e','n','d','e','r',' ','(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks4 : List Token := [.p '=',.gap,.p '(',.p '{',.word "slot",.p ':',.gap,.word "wind",.gap,.word "released",.p '}',.p ')',.p '.',.word "render",.gap,.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest5 : List Char := [' ','(','{','s','l','o','t',':',' ','w','i','n','d',' ','r','e','l','e','a','s','e','d','}',')','.','r','e','n','d','e','r',' ','(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks5 : List Token := [.gap,.p '(',.p '{',.word "slot",.p ':',.gap,.word "wind",.gap,.word "released",.p '}',.p ')',.p '.',.word "render",.gap,.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest6 : List Char := ['(','{','s','l','o','t',':',' ','w','i','n','d',' ','r','e','l','e','a','s','e','d','}',')','.','r','e','n','d','e','r',' ','(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks6 : List Token := [.p '(',.p '{',.word "slot",.p ':',.gap,.word "wind",.gap,.word "released",.p '}',.p ')',.p '.',.word "render",.gap,.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest7 : List Char := ['{','s','l','o','t',':',' ','w','i','n','d',' ','r','e','l','e','a','s','e','d','}',')','.','r','e','n','d','e','r',' ','(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks7 : List Token := [.p '{',.word "slot",.p ':',.gap,.word "wind",.gap,.word "released",.p '}',.p ')',.p '.',.word "render",.gap,.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest8 : List Char := ['s','l','o','t',':',' ','w','i','n','d',' ','r','e','l','e','a','s','e','d','}',')','.','r','e','n','d','e','r',' ','(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks8 : List Token := [.word "slot",.p ':',.gap,.word "wind",.gap,.word "released",.p '}',.p ')',.p '.',.word "render",.gap,.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest9 : List Char := [':',' ','w','i','n','d',' ','r','e','l','e','a','s','e','d','}',')','.','r','e','n','d','e','r',' ','(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks9 : List Token := [.p ':',.gap,.word "wind",.gap,.word "released",.p '}',.p ')',.p '.',.word "render",.gap,.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest10 : List Char := [' ','w','i','n','d',' ','r','e','l','e','a','s','e','d','}',')','.','r','e','n','d','e','r',' ','(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks10 : List Token := [.gap,.word "wind",.gap,.word "released",.p '}',.p ')',.p '.',.word "render",.gap,.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest11 : List Char := ['w','i','n','d',' ','r','e','l','e','a','s','e','d','}',')','.','r','e','n','d','e','r',' ','(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks11 : List Token := [.word "wind",.gap,.word "released",.p '}',.p ')',.p '.',.word "render",.gap,.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest12 : List Char := [' ','r','e','l','e','a','s','e','d','}',')','.','r','e','n','d','e','r',' ','(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks12 : List Token := [.gap,.word "released",.p '}',.p ')',.p '.',.word "render",.gap,.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest13 : List Char := ['r','e','l','e','a','s','e','d','}',')','.','r','e','n','d','e','r',' ','(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks13 : List Token := [.word "released",.p '}',.p ')',.p '.',.word "render",.gap,.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest14 : List Char := ['}',')','.','r','e','n','d','e','r',' ','(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks14 : List Token := [.p '}',.p ')',.p '.',.word "render",.gap,.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest15 : List Char := [')','.','r','e','n','d','e','r',' ','(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks15 : List Token := [.p ')',.p '.',.word "render",.gap,.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest16 : List Char := ['.','r','e','n','d','e','r',' ','(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks16 : List Token := [.p '.',.word "render",.gap,.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest17 : List Char := ['r','e','n','d','e','r',' ','(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks17 : List Token := [.word "render",.gap,.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest18 : List Char := [' ','(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks18 : List Token := [.gap,.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest19 : List Char := ['(','c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks19 : List Token := [.p '(',.word "cobalt",.path,.word "blue",.p ')']
private def rest20 : List Char := ['c','o','b','a','l','t',':',':','b','l','u','e',')']
private def toks20 : List Token := [.word "cobalt",.path,.word "blue",.p ')']
private def rest21 : List Char := [':',':','b','l','u','e',')']
private def toks21 : List Token := [.path,.word "blue",.p ')']
private def rest22 : List Char := ['b','l','u','e',')']
private def toks22 : List Token := [.word "blue",.p ')']
private def rest23 : List Char := [')']
private def toks23 : List Token := [.p ')']
private def rest24 : List Char := []
private def toks24 : List Token := []

private theorem step24 : Lexed rest24 toks24 := Lexed.empty
private theorem step23 : Lexed rest23 toks23 := Lexed.mark (c := ')') (by unfold Punct; decide) (by decide) step24
private theorem step22 : Lexed rest22 toks22 := Lexed.word (c := 'b') (chunk := ['l','u','e'])
  (by decide) (maximalLiteral nameTail _ _ (by decide) (by decide)) step23
private theorem step21 : Lexed rest21 toks21 := Lexed.path step22
private theorem step20 : Lexed rest20 toks20 := Lexed.word (c := 'c') (chunk := ['o','b','a','l','t'])
  (by decide) (maximalLiteral nameTail _ _ (by decide) (by decide)) step21
private theorem step19 : Lexed rest19 toks19 := Lexed.mark (c := '(') (by unfold Punct; decide) (by decide) step20
private theorem step18 : Lexed rest18 toks18 := Lexed.gap (c := ' ') (chunk := [])
  (by decide) (maximalLiteral horizontal _ _ (by decide) (by decide)) step19
private theorem step17 : Lexed rest17 toks17 := Lexed.word (c := 'r') (chunk := ['e','n','d','e','r'])
  (by decide) (maximalLiteral nameTail _ _ (by decide) (by decide)) step18
private theorem step16 : Lexed rest16 toks16 := Lexed.mark (c := '.') (by unfold Punct; decide) (by decide) step17
private theorem step15 : Lexed rest15 toks15 := Lexed.mark (c := ')') (by unfold Punct; decide) (by decide) step16
private theorem step14 : Lexed rest14 toks14 := Lexed.mark (c := '}') (by unfold Punct; decide) (by decide) step15
private theorem step13 : Lexed rest13 toks13 := Lexed.word (c := 'r') (chunk := ['e','l','e','a','s','e','d'])
  (by decide) (maximalLiteral nameTail _ _ (by decide) (by decide)) step14
private theorem step12 : Lexed rest12 toks12 := Lexed.gap (c := ' ') (chunk := [])
  (by decide) (maximalLiteral horizontal _ _ (by decide) (by decide)) step13
private theorem step11 : Lexed rest11 toks11 := Lexed.word (c := 'w') (chunk := ['i','n','d'])
  (by decide) (maximalLiteral nameTail _ _ (by decide) (by decide)) step12
private theorem step10 : Lexed rest10 toks10 := Lexed.gap (c := ' ') (chunk := [])
  (by decide) (maximalLiteral horizontal _ _ (by decide) (by decide)) step11
private theorem step9 : Lexed rest9 toks9 := Lexed.mark (c := ':') (by unfold Punct; decide) (by decide) step10
private theorem step8 : Lexed rest8 toks8 := Lexed.word (c := 's') (chunk := ['l','o','t'])
  (by decide) (maximalLiteral nameTail _ _ (by decide) (by decide)) step9
private theorem step7 : Lexed rest7 toks7 := Lexed.mark (c := '{') (by unfold Punct; decide) (by decide) step8
private theorem step6 : Lexed rest6 toks6 := Lexed.mark (c := '(') (by unfold Punct; decide) (by decide) step7
private theorem step5 : Lexed rest5 toks5 := Lexed.gap (c := ' ') (chunk := [])
  (by decide) (maximalLiteral horizontal _ _ (by decide) (by decide)) step6
private theorem step4 : Lexed rest4 toks4 := Lexed.mark (c := '=') (by unfold Punct; decide) (by decide) step5
private theorem step3 : Lexed rest3 toks3 := Lexed.gap (c := ' ') (chunk := [])
  (by decide) (maximalLiteral horizontal _ _ (by decide) (by decide)) step4
private theorem step2 : Lexed rest2 toks2 := Lexed.word (c := 'a') (chunk := ['n','s','w','e','r'])
  (by decide) (maximalLiteral nameTail _ _ (by decide) (by decide)) step3
private theorem step1 : Lexed rest1 toks1 := Lexed.gap (c := ' ') (chunk := [])
  (by decide) (maximalLiteral horizontal _ _ (by decide) (by decide)) step2
private theorem step0 : Lexed rest0 toks0 := Lexed.word (c := 'm') (chunk := ['y'])
  (by decide) (maximalLiteral nameTail _ _ (by decide) (by decide)) step1

/-- This is a direct written-token and complete-call certificate; neither
the old isolated reader nor the new executable terminal read is used. -/
theorem audited_call_source661 : ByteLineWritten auditedCallLine661 := by
  refine ⟨toks0,step0,?_⟩
  exact ⟨"answer","render",
    [.p '{',.word "slot",.p ':',.gap,.word "wind",.gap,.word "released",.p '}'],
    [.word "cobalt",.path,.word "blue"],rfl,by decide,by decide,
    .ordinary (.recordApplication (by decide) (by decide) (by decide)),
    .selected (by decide) (by decide)⟩

#print axioms audited_call_source661

end I137Terminal661
