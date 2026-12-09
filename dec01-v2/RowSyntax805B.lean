import Mathlib
import Std.Tactic.BVDecide

namespace Choice805.Bundle
open Lean Elab Command

private def armor (letters payload : String) : Option ByteArray := Id.run do
  let alphabet := letters.toUTF8
  let src := payload.toUTF8
  if alphabet.size != 85 || src.size%5 != 0 then return none
  let mut ranks := Array.replicate 256 256
  for j in [:85] do
    ranks := ranks.set! alphabet[j]!.toNat j
  let mut out := ByteArray.empty
  for i in [:src.size/5] do
    let mut v := 0
    for j in [:5] do
      let d := ranks[src[5*i+j]!.toNat]!
      if 85 ≤ d then return none
      v := v*85+d
    if 2^32 ≤ v then return none
    for j in [:4] do
      out := out.push ((v / 256^(3-j))%256).toUInt8
  return some out

private def peek (b : ByteArray) (pos count : Nat) :=
  let off := pos/8
  let w := (b[off]?.getD 0).toNat + 256*(b[off+1]?.getD 0).toNat + 65536*(b[off+2]?.getD 0).toNat
  w / 2^(pos%8) % 2^count

private def reversed (v count : Nat) : Nat := Id.run do
  let mut n := v
  let mut acc := 0
  for _ in [:count] do
    acc := 2*acc+n%2
    n := n/2
  return acc

private def lengthBase : Array Nat := #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]
private def lengthExtra : Array Nat := #[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0]
private def distanceBase : Array Nat := #[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577]

private def inflateFixed (input : ByteArray) (expected : Nat) : Option ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut pos := 0
  let mut finish := false
  let reverse9 := (List.range 512).map (fun v => reversed v 9) |>.toArray
  let reverse5 := (List.range 32).map (fun v => reversed v 5) |>.toArray
  while !finish do
    if input.size*8 < pos+3 then return none
    finish := peek input pos 1 == 1
    let kind := peek input (pos+1) 2
    pos := pos+3
    if kind == 0 then
      pos := ((pos+7)/8)*8
      let size := peek input pos 16
      if size+peek input (pos+16) 16 != 65535 then return none
      pos := pos+32
      if pos+8*size > 8*input.size || out.size+size > expected then return none
      for _ in [:size] do
        out := out.push input[pos/8]!
        pos := pos+8
    else if kind == 1 then
      let mut more := true
      while more do
        if 8*input.size ≤ pos then return none
        let prefix9 := reverse9[peek input pos 9]!
        let short := prefix9/4
        let mid := prefix9/2
        let (length, symbol) := if short < 24 then (7,256+short)
          else if mid < 192 then (8,mid-48) else if mid < 200 then (8,280+mid-192)
          else (9,144+prefix9-400)
        pos := pos+length
        if symbol < 256 then
          if expected ≤ out.size then return none
          out := out.push symbol.toUInt8
        else if symbol == 256 then more := false
        else
          let index := symbol-257
          if 29 ≤ index then return none
          let extra := lengthExtra[index]!
          let count := lengthBase[index]! + peek input pos extra
          pos := pos+extra
          let distCode := reverse5[peek input pos 5]!
          if 30 ≤ distCode then return none
          pos := pos+5
          let distExtra := distCode/2-1
          let distance := distanceBase[distCode]! + peek input pos distExtra
          pos := pos+distExtra
          if distance > out.size || out.size+count > expected then return none
          for _ in [:count] do
            let value := out[out.size-distance]!
            out := out.push value
    else return none
  if out.size != expected then return none
  return some out

private def readVar (b : ByteArray) (i : Nat) : Option (Nat × Nat) := Id.run do
  let mut value:=0
  let mut shift:=0
  for j in [i:min b.size (i+12)] do
    let byte:=b[j]!.toNat
    value:=value+((byte%128)<<<shift)
    if byte<128 then return some (value,j+1)
    shift:=shift+7
  return none

private structure Pattern where
  parts : Array (String ⊕ Nat)
  width : Nat
deriving Inhabited

private def pattern (src : String) : Option Pattern := Id.run do
  let mut parts : Array (String ⊕ Nat):=#[]
  let mut literal:=true
  let mut width:=0
  for item in src.splitOn (String.singleton (Char.ofNat 30)) do
    if literal then parts:=parts.push (.inl item) else
      let some k:=item.toNat? | return none
      if 4096≤k then return none
      parts:=parts.push (.inr k)
      width:=max width (k+1)
    literal:= !literal
  return some ⟨parts,width⟩

private def expandRows (data : ByteArray) : Option String := Id.run do
  let some (keyLen,start):=readVar data 0 | return none
  let stop:=start+keyLen
  let some keys:=String.fromUTF8? (data.extract start stop) | return none
  let some (indices,start):=readVar data stop | return none
  let mut j:=start
  let mut a:=start+indices
  let mut lines : Array String:=#[]
  let mut patterns : Array Pattern:=#[]
  let mut previous : Array (Array Int):=#[]
  for key in keys.splitOn "\n" do
    let some p:=pattern key | return none
    patterns:=patterns.push p
    previous:=previous.push (Array.replicate p.width 0)
  while j<start+indices do
    let some (idx,next):=readVar data j | return none
    j:=next
    let some p:=patterns[idx]? | return none
    let mut vals:=previous[idx]!
    for k in [:p.width] do
      let some (code,afterArg):=readVar data a | return none
      a:=afterArg
      let delta : Int := if code%2=0 then Int.ofNat (code/2) else -Int.ofNat (code/2+1)
      let n:=vals[k]!+delta
      if n<0 then return none
      vals:=vals.set! k n
    previous:=previous.set! idx vals
    let mut line:=""
    for item in p.parts do
      match item with
      | .inl txt => line:=line++txt
      | .inr k => line:=line++toString vals[k]!
    lines:=lines.push line
  if j != start+indices || a != data.size then return none
  return some ("\n".intercalate lines.toList)

elab "elaborateRows " symbols:str expected:num payload:str : command => do
  let some binary:=armor symbols.getString payload.getString | throwError "invalid proof alphabet"
  let some data:=inflateFixed binary expected.getNat | throwError "invalid fixed proof stream"
  let some src:=expandRows data | throwError "invalid command rows"
  for cmd in src.splitOn (String.singleton (Char.ofNat 31)) do
    match Parser.runParserCategory (← getEnv) `command cmd with
    | .error message => throwError "parse failed for {cmd.take 95}: {message}"
    | .ok stx => elabCommand stx
end Choice805.Bundle

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
elaborateRows "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz!#$%&()*+-;<=>?@^_`{|}~" 7047 "J7}7hn44N$keHmR;GB`4nVc$TAg33clV1{)nv<B6n!_c}m6?}Pnp~1umZ}g^l$xrbac-l6l|o2mL8_)gc}8kcDwl#njY3XpVj55wDEFvs5=7y-jbNFy{Gx22j8lGo4ze6BHdjh&8knsIG_owUSfLtjUoD76(&3X?TmrL25A1+M1zS6X=)_ov5ZLB;g&c(<kZ=ynKy7V>A}AYSS#Dwh*rs!v;Ff71dFb3GO*G3P>`myFLzqCViJC}`$S;7o0?yaS0o$3Tsi08=Wg%RXT9%lD;&EiRfI<@8H6Sr`rvNFePRL9HaY`~$^MGLjwkb_PO$`_(P<CogaVkQlrUov<1=N#Yl$wihV?4HCO9wf16OvQW15%>|;d-D)fR0oEia`SbVpqC?twITe2{i9f#|%(FS=lNiRRUE*6J&m#LWzQnwVgt7W^O@zVor`iG%PB0;4X~iDk#b<ODsuMfH^)VGp!`PAhjqLdwfG24suv^MX^F<F;EPe&T1hJEdYvC6zc_mOsFgd`X&di1mw32AP*X~wiU%N?>*{h1_nM{oeoe5*nlFS%yI>20<Z<yhT+Eoh4j?C)S|?k%&N@1bYLWwXO?7uBQ`HH2Na*F6^Y3u3XkTm$k72A4>nk@C^aodAzmlr(fpNQwaNK;#lU0%_IG9mP#f4;$%)0l3;{P1$xu+3DkPRDz=Xm2lN6GQVOkXw@{>vuGxI<eXC&!lBoza#0y!V-29R>S%)Bh9eq_Z(It4{K8AVXlK(_$R1nP#WgL@{)$_k`X4`Q)SQYFMm(IC5uVqxAYE(Zo&BG6$#({o@>gSs|ZAsNZF5U&D7;C{vFTet}+3Moh?p!hghCj;bRD_iW|MNylglaYc|aWPyq+}kNuR>@XYDaA-p3HD<=2qJ|7(0;J7@Q^4eN(8#NK%o#6q*;Y9XCs_ZtW!`7b2Ly%4%DsKBF4%VXh1Q{eQ>t{6%^}1?SZPq$X&$+Ihnxh1x$XK6@)SvYB_+Ck04pCD7Cl*k^j&#R|&KX*VYCpL(XU##c*>$IWn~Z=w>9dbrgzWMu2l)G29@qO4}T;D3}dZ2XP0M(g!VPg4MyZC%h!alCz?bYPeYBlm`!NNI?!v_{E4=hZk=dNwGRbX*tkbhp1-rA(<gFQ6V!4W^o444uuSLq>xL5dsrh0JrF^j1lyK~;zmevOe`o!%}a?-EH2JZj#Vfv2KgF26%{AyB&L<57CGwVChFuQ>ZB$@Qd}Z1d@!ubP)FCD1kvrJlbfWIlcbZH1ks(O05KF2#Hop>2@_t!6(=enOu!5_po?;WAqNd=B0UOp2F$M@?|>WxuL!|Sr1<>g<kF&|)VyS9YXx7DPfE<oMyW55^8liP0jq=6h~Sz6mfVpOI#N2vm8c<_A+|yjF!mges20<Jr3hF9FokiUmLQ-~RwuVuCkI%Plz_FN<o7gSmMBt)js-d&7PintQUvlFI3)th3M+7FZ3|R~oZO%)OJE993xNt@-mon~O`0XC@Hhb#Qt*^e400V%=c8#mfMt|kab<2Ua(oqJR2F9@1KTZN|Is0?G*W<?GxL%`I>E~P@>5C+@WdfB*1*beMI=xdnuH&9G$>S{whTdrK-x_euyzx?DOG_b4S++e0Gb9cl5-lw#u9}B)KCV7Z63&p@tJ99dbtHf3NU|yQdC-L9?&XaQ3s5#qH=}kM{N^OT8uy&!POQpi{a>WlqD8rCMM;iqO^gdT~d=XQ$WJ5g+L$2f}6`p!0ISD1E>#J>Sv~;qPLPY@(ZAS4<H*<G$I<JD9S1nD#22q5)f3zrzwC<tAI3<HDLTo2tQE)q#oQ(&MyF^1TYg#5zuC^a1ux{*sZy#sU?mjXf1b4=ODG?<8^=#+?G!S8imoC*QwB{gcb8h0RamCY>=)LP=En@Y}t=GI$+%&O-*p`1L_u#-=WMRO}ImWHGFw$5h!)%;qP{!biTk=W+OSWq^L9%snY@NQshCy5Ml?&iXuorA&KN5nF97YrZEK=#^hiaQ-skxfk?*Z0-0#753GJgG7D6!cEEEs*46-O&7Y06ve$ta8H?2X21W<07o(7$ms1Jsz=GB2U{p&$XU9XTrdWs;P~i(^l_Zvy<YV|YzqACDBI9B43CREmKLhh0u=qkW2Vm8+CbXD>m2vn(CJ7iaoeGJVAyZP64{jbn$_)*$7a*ku#1p`RLm@9kQxBB;ff(4r%>ZHzq&P|fS)d87h+uvy$}f)xrC9X%1N)@}rTm1(YA%}VA-+lhmRza8QmzConjdv8fOCN*ImoZj3{nDf8bqNc5*MV<7M$E+zK13Pc=rs+KA>-az1*D4T(q`NUZPH3l1@CLqktJ!hz1=nYOQS1;ujRXP&KfW1?C*u4&`Tnn!$;%`~yrk@csv8;>$?X0fm+xIQzw?7RH0Tr;}Nd8V?o$vp_=N)+@qukGd9N8XOG?K^=G*rGtoL9iS(4G81(&lXM^f05>ZZx8w7`i5@DRgb>dq>?vUXkrIEwl3{XwPHApld{#a%?ubl@g&6sW*pyfZNpFNxB1EArq{xINMSKYWOBfcy!w`4SV|M#WlYz~JVj>DvjY?1%0c(*IfO8ErAoB7N5_u3$fIMA*=37Wc1GSCv&}C3Pj$9DK+b%%sb@K8dy(X|1!PzM{v$z<^k5Gd^b|j$+VRn$fqfF4oXkI?bXhUilQgB0MU^ZrCg4=}1!GObXozyaz`9Q~`r0zs`%0{RG_LV?pgM0)kRT0+W)Q|{rD2jSiM<${;5-CvdIvdl?n1PZ<l<R=50M`$xWoTgtjWwd82+2rzED;Jsu&p3V;Mu+y*hnpoPfyGRHBC1u1St3+x(`K(<!IxaC>;pY0T0*^2e`+D+=l>~LToPrI!KaV4hn<-sI|yh4OmElr2H_YkOoUqQ_@p$HH!-}le6Jw`@wofunx2asQUrTc{=c+TCiIRU^x`18YTgDNggbN0%hPa0MP;oJ&1jvDjzA6L$qQlfR+!4&JfHw3b{H8Fm=E(6w1s6y9ex9geh=lF2q7C#ubA6hi)9GoW*TiA>5~$SUX&KDZpkuFy(=3dekl{$dj-h7bp$DA|7Z0sEeJK3Nis&3lxJpS|ASt%QsjP4;q}Ho*yVB!9pG(P^@Dg4?&PJ5SW)BEj5rql?qizBP*~%y%;?Dr~&L?<toH$LPr2AHPJ<?G|`RA1y`U*Cc+zUKqsX@#x!9{kTilq7fmB_b&IBVJ0k-l6Eh1VD;ql_2PYRJHxDl(AHM*jppdYLsF=8fq?ELbthj`nyn>>VvWlvjx(1`BmbQ+rxSphxzJZ~Uv56_8nYo3fm9>p6qn*8jqmwhE3(!ngMmKj4Mo%wqA4Xq4{{Y6opkRX##?Y|v2*${$plE}b*tqzF#H8dz#*|bDH!V3aJt2`XBQq$=ATB#6H!r`Su&B6%v9zqbqOz*GrnauWfw7UXiLsfng^|(a6wfIh1{M}3CKd(&"
