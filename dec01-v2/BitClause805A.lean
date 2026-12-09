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
elaborateRows "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz!#$%&()*+-;<=>?@^_`{|}~" 67589 "JNk_|FEKZ@xF9h(RlzwUKQlR1&OlDjzbGlQgiD?)F)67iwM-#Q!OB*_Ei+F6C<hY@hKd!ZmMDb51OqaYvys#)JZhT+VH?VErKF}Ql;;<vC}<QbSb<e)0%;^;^h)zG%k(mH6Vp=_G}21*6p|Ed?G(~7^8$+UQ-Dfb3rjQ06f}}_iWQPHHNocPq^2k4pc)8NTmUjt<59;%g(Mx2WD-#LQOi_KO$Al3t8C%!sY)%%4+psk>X2%nv<^^GN6rX{jpb^=s&ezofG$b}DhgA0)Y+^Mrm3J&0n!5ZKn2v<sSx#v#n})?fmQe=mVnfN+>;3;I~0m_K+cHE)GJHOL3jh?4v-#bm_ppcrJ$gJ;V7`dI=H1Et}aR~C`v6(%_~VP$t+7H%48im6CgGPVlyB%$7d6ErL|lIMVV!ZC8-J^7o_DEl_!D&7dbsZgF`VIXsnTesiB#%rG>G9k%^h9nT~>?xuKznv9Y0%p{0?5AxOZ&%*?>h#L&{z!UQ4!Qeh6{SQ?v{z*U$US{fSz&9VdvfDAP?H8VFiv^2ATtFSaTGBN_{GlZ$IG%*F5WMKg_)Y#J0*wo0<z`_#A79#@_0|PT8TTDz$&5ccvY=O8P$rfWnOG|STBwLIO%z-{Yvc=5E5a<@D3Xt~=EP*aHL-Ib*rzT((Fz=fKtwIO@Z80%6Fa`P_VT&<PjRi;mW{Wvc#L~zRVT+-qp@k7l1;`dd0}E52=?GgaOw7$80<b_fFf=kYGDLXa$i&DJtODkJGb3{ob7Wf(QE36xV{T+&Xkcjs2~%KTTbhAX8=3>{0SXu!83V%#7&;ba2Jm<R>NmA8wlp?}ngNUz6JtvQb2E?%OCvKwQzIi210z!~A1G>Q0TckH1`AWD9cC6FLqYaH?EuC+F!>monwUaN0D2Xu$i%?d7-E6}$g9AJH#JAZiMgejIZ(t9?hl}ofv&JLg!{wH!W^W|5bh5%GYexQpywcF7@L_Im>L@x7+FHi0L3%VMhjp}=_nYR85;vN8<_&_0b2qLIG`N{z~Hff*<or5lr}Q3Ff@kRVG0y7H3Hgd4l%*V04Qc`X#(a0O#tzLX%iSkhVZa7wghT7H$#La&>90EfQO|aFr8R{`H-+QG&Qy`GlHdGkS~CV-V7LE2wwnG1u%5YV7@T3G%^AvJu{dufPrOcVqgKb!PFd>hJfJ;j0><02Eb4>Fa{<P69b5TppPw0Kwh<g=m(~4OCw95PmB<;2@GfpQwsw_cx(b=%GAUFl$0T{X%5Wn7T~lFiA{48U`jSLLkdR&Q=l`95a9^45)^;%a0FU!VFu<y!V%~RQ=k?@xF3K?&cfKt5bg({EoR`10QCbftbukJ!u()iX=(<HUc*?F0x>BuIh*7X5o-a6QA8paZy2Q+*76Re5XD|*BA2Qd1rOG82BRcGDMc^}4XniqYFUM~XhJEx(2Hv9B{O>2jau$v6th?hV&u{tYhjL3+|#E-B&x*2TV~R$M8sbj5tY~RmRE$z0>Y&-;Zm1ynMk<AAyg_7QR3jOI|$Vbgi38fB_g3xo0JkUvBWbkCAC69qXe@|1h%ph5u!j|Ca49j32ug4*#gVTNAp)`05v8m*xA`BXaLn{ft%EjcD|t;m;$y|L1yXY=BLExlqkdl`wx{so0BtBQZ*mVUkP_iNk(dZQEIM2L26NMDX7VupBIvtlmlw?Kk8_}?h;VLSOM+@c;TK1R1Fn_wSW^9GBttS4p8%dIf^EP0u3zYKs5pDhNMcMHelmDKED9uG+-B_!Xq`Ys3a*hv7{IrXh63?yrrO>om!Na3h7xSCWDouIv?JTQ7F$yElLHNT$1kw>~8_>!EhH)GBd9XO%~xqpma`ZT1h-m4aA`u7y$_Kh90QnsGv}knVvzMT3B=>Czd4U<foUW#usN+fg%IZRnkiaxxf~ZVmg+i_jlmZhH{VqL=PVHm`^E6EYE{=!ZeV(q-mKsC8<S_J}IoL3F?|cyO_9on3|f<ULm;GYm3s$!y2POsmU&>1tl3c;uGdjka6*uX=w@?<<KrBI7yX*`<6(SJZhT)6l#V$SqIu(E(Qk|*ipqmXO+WUQ&g@H{itmMQb@#t+?bhLpb!n#ikf#pCir9)gK{pI0{1JUad%5&F@ih?s4X5cCIIsa)EjWKL7u?y8O*^MiNKC|21pZBxgIbfLpr&b!HpiA2>)ipT7!Lw;yYmSDar(Pn>Esq`~6l5PWkyckm3h!X<|-}0w`^igAxVQ77g&AK^lhJHMt1nVlKRC0wV~a&U6Gi0a8*S<#Zi{C!pm(BB($qDJo3`Cjm@Zz2eH;T$mDAC=<vxX+`<D@i3#RkwU9hK?4*wFsU?Kkg1yRsMg3RhetP3_&`%Lj^KlYe12Ly#8L67h4EmwYQQ1_CZY#Sv>8C{8XAa17Ox2uEmFuR*VM%D1tbWdi4nE1C*HkC!Hk(3fdP)D2ol=Zy$Gz^Py$v1DWVg>Wh78zM!61NMTQVX*y_2G{HWBTeB`VHO2rzmWDNEbBv8{b^MVrdfW;UnH1rblD#2+z5hJamc-|I1w5F+vnx4=dl2nwLmmUvNO*o{%#TiNh$7eG<0p}-`Bmy-6gEUbmUMC~71Q;M7Nr<=eDv{F+)`SENEZnI{K_RsQ=m>}vn5h$DC2H{k9&0Ve(-Q>tRluDO0}~4)VDrxq*wHdGvjjFiO@JK^14Cd7&%y-MwK4^^vw=MoU|ZhA%o5l)GX}MRf$dXsLsOkmLq-i5YKB;XI^4kCy9LlJ6GLEE2-vd$cB+A0YI9%@${5(oF#vVBj4jN8-4aV+N5;g|(8wIvcQLTEFf;*nG|UH+cg%nuFf;-7IV}v$fjwDZZxPsW19sLdfm(q5X`nBRf&Frz2&ji|W^7_)3F>JBO)>>~3~082ficJ>=7uJwpl+!d&~!6%U|$Ysk`b_HYYH0bFflU#_PERqEr9(yGYdllGc(W#jUll62<n$v0Q<To=A(&iL>K~04kkvX#wMUqCy<e#aW^wy5->C~H2`-14S*(sEif`Nv@`^b=a?CqTbNo}S{fJttu`?+9#pxQIz@r0v5|p+g{3JlBNzj7oS^}DbjsAi($LfhWQwV|p&=;a7#SOwgL105p)t@?K$SqXmLOTG<ziDqkQShzsVOjOEKCiIEe(u;1{#@x#!O8tKqD+h7Qo0bw6L%=0S&)cTACUe83QdbG&eT@4fcR+2dV}7&Dac-zk!Z41qKdKJur$bEKGrx1Ff;N0D2l|t|4e32UsLnm{=GBgT~O@2xv7dia{|23|S)(%gD&m0BDz?1+W}3F$WrFU}Od?TY&n2+Cjs97N9Xe1JF>Ip%E}47!SL=0~%Wd1|l%_O@S(brT~pIGXzBsFl>y0$pKjY8XEx%Vsi`7P@f4ftr#1d0`rW8ImiwZU@jUhPiR-345GRi5+*>uSpsv0C9o6$%9$Gi9b;q!^tp+tfw`d(u;elZ<{o2U(F3#|SX~1%9x!`Znj3=)C91i^3^ZM10JIZWo|&6lm;iae;>!{kHwK{D4REdnrcw(769Xeqs90D4qY{|Z4S``|U`SMXVrFb^VhT+3APvBh$kY;Ol7WFKs9*wR5DRz|19?CX0TT$&0YE<+nwx+|?9I%8<%J250=fhgBEW(OSkxK;;|3T2K+geF4akv$DHl_zC;$!lTN;^~K`JX?<zi_93Sd)E^UNIVDbSRj8Mrb6w(HD*1TeyYrU8=-Fhy7nDwklyjwR4?V_-xB%K#H#$^_LBmgeS`hM*z<Sc{ngYY<>6H2}@x0n-mK<-wbvK&Kc2ZMOub6k~9rwlDxqW|)~8f=o05dIne@g4(UX)M5$rDbNT|ooob}x&hV2z!V9ZX#;x7*aDd9Ou*Avz#L-=n(;FR1`tp=u*nO|89;xTf~F3EO$T89GY94)V7j$5h9rA4P>b0DsLR9%*laKZwx<n%78wD3YXnU9z^n&Ms}`WCJQJYvfqBycG!FvwxB+M$7Frh@10_t&Kr=ZYyFgQ9K+7yaSqR85G6qe#0ljZ#3Tku!Edy7lz#IdLLtq#KOA1(+n1QBqLGxMWpzLpK2+T1++s%Nrupy{K0p@UHb0d%dXy(ZRk{wNfaRiJ?W2j4jg@mOMFcSmS0y_pkcL6&Kz&v9LE**e{gSmkbFh`mKOK{KxtSK<}0oxd6=D-pQ*d#G9#t}QfKm^8zIcT~Gl%+xG5okLwx<IpPM!>cPumUhO15MExAQ=KoN=Be5HBc5c1|>RE3t(CUsWSzJC9n(xW@XT%F3`K6pfUwDf{aZ;?H?l}jIN3y$U7E5RiK0l$__@Bz&468uuTVS9|1D}5Cc;&sF?$F53qOyM#C`d?@%e(54*O#F|b7nDy4vgC1`Hg5}3At;Q*vS)95CkMmDheGc*Esj1586FDMU!=G1{TkEQ8oe+O%S2b8_dKs^Q^2BtA1VC?`5N?=a60QFcvYZ!o~Cnyv^1v{{a1U6ZKjUY>KNe`?U49ratu>)!jnS+XT(7F#$bz%UjU_b#03_egX334r{?F2LuSaku*9B}dlMi!*<0yblS1s~Auz|?LC3K?L`0kZ&TA%=kgs9^(apnzt^&42|Lu=E19KMjGQVFX&h0W4V%Wh}VA1GLQ$<W+M^1JIy~Ik4aW+HD9dH-YH`*h(`3HFSXmI51RAL3JUpx->SX-k1_qaxv9vKw#Ve+v}#lst4G}GyugHP#Z8~01IkhjRCCZOhL<zj6l`^Yd;fEixAjy1Xd5gexe1apa%6%jV*xj04$;{L2EaFwTcO-jb{#Y6)+ru0RU|D0mIZ7Q~`ljAOTy+KqbIdA}|I(m5@22eF9owV+d+s8iE27w5Z1r6kDK1u?Z+20FyDW_5&s|LkmzR8d%qvg9?9Og$J&8fX)Wif57?>*z^S^WT0n&eg~y%P}>?9K)|XPm_UF*0BqI(U10!Pz5=XLL3RRT%p6fXf@(luSpizX0!&SopztsPuT3!mwabA7Xt@W-GoUp~KoZpQ1vUY|OI}O|Q|y?62MU4mz#1G_0UH~E7H|NKu>j^)P|gM>PS9`!um}KVE1<O&pmkWl&;{~MKnt>vy0oxX0nq2bW*IPjgVxlTfQ$ti56q&#Oag3l8bH>ZfMU%Q+`O;=2N*bZfCVnF1qy5vS%BOOEJ{p4V-i3XsEq;4I>7J(HcfzGYzSJdV`K@;V8Esl&}d+p04xwpak#`3yrRtv<N(l8EMN%<v<1|Q0djx^Brr1q%N1bj0ocwlLU;$<J^>~GV5wsWT8af)(gPZ70cB=Oa97O80N6?c6*S<5VL+z>OA}Br0bcKf);<9(N&?m}zz_r`UNcaM3mS0+#xQ6g2Ur#xf(jZ?x-kZI7cD{Mjpd-~?@%ch11nWv!3=DI0W%@676t|!u*?T$IWthx&H%Kc$=Cv1ftZ0h(7?tTFzA3m04l42g}s3}HC+OX3SfMh0Br`9@u2DuSg`_&5i?LT8(0(o<ID)uE;cX$b*zEK0jRSI%!7uY=7Bk+JONcJpoTZ70Rc>+ptWkix)0Qy2DYDpHIEsnez62)B2X-V+Q}B67A>e&G(gHb;I_RvXw4ot@0tLc!l2>-)JF#vV4!*!nCXB81hBhp0qTc=7K<4GTfCs2H_#B!s6R07fMx@G2f)f47%V2B-aOF%zz!GC_m<$bcV^&(43q=qF(6?HT0v<E8pwkrHb{TR5-0?O=Aeb1zz6|1Gk`8I1=W9+Mxa3(V95u}w4hEqXlMuMZZmL&327+-!xNbQEI{k=fTb+3V_|3xsda(HmO02=&>A#D(0Wcwkn1f#<s+~YV*%<d0z=Wz5IszQNf*?|1Vt9GI|K9uC|rP91eghdjRjDi2Bv&q!U07TDAgE)>SnM@K$*@AG&Th)CX7HG3Ugov19nG&ttg;oGfPkx2oz>O9l#g`wlP4f(SSWHU^W3-Z;7M71I)RGK%aw0EPx5h6y$tkP@l^fRN6rbIbie{gBBN>BD`Y`8VfN3wTw)F1(q?m)di|VK=BN!H-M!AxG@2&-+*xk^cbjm0H#cAO$+?}9bmA4T63VqkHEAFY!CuFo2FFEJ3y;|o&bh4s0{>+0AP}^1UVg4+W-?8u&OcxuRJvbFU$m0(<a6S-~z_f!Vu^=aA^;;8(4LM7IuP$8Ng`~H1q_F7GS~zm4+se))lZvY5{8Z0mVQaSkRams4hgL6JTh9(u4(QlniK`C3wWh2vozHft_svstG|O8^GKQj7U(RffqIc6BA_Af{;sqjZu)52EY&nrd$J1`Y{HrNCh?xfNnH4hNlw~@K8B0n}gDp8K~4S2GyCCpyX`|nw~QU4Zs1@4rm<R1T-878Y~61Wh@bffLbk}@)%SvfkFZ3A7FPClvaTC7HG9LFo6K0&jOSs41jTF3Tlso#sCZr42&`B9Z*vV)NwWjtsDi012A=inmC}gz6mgLLCZIRAqw;;F!DeR1!$oJtWJQw1QmC{@B<b-z`y~fSWq4XC0bw~9Oy3taOMWJqCizVu=E3FGGGB=3`&8<$gu--xEZL?49sW1+-3@1ac%?}Rsj~Ezy>w2KM(4n7=g-2P_Y9VmoP^$1RN%yrV23o0rNgEtpf85sNoJQnSdDz=p#_M1`I?{>jJ389NY*571b7In0W^jVxT5IC_{o8`M}%@8uS3B74X0{sD%L<paKoG0*gvu1!0J2_<=IK3ApPB>L`Ii(iE5x%uGO802ol<aVkq-#sroCz;+~PK+V7yvXI);jKtUhh7G7KVFn6o6HsvtG|>dJRbU7jmIbv0OhG9L6h^>A3`}r9Ux4ZlQ27cP`2ZGEz@8DXy$EXc5N=uk>t0YN2bc^%>Oh)-P5_qCpkXZ|&=?FbpkvWjtK=7_IzktdmcrKR!IrLoS1jeEmMG+cR<D4!zm>w)=fW1cfH=AOpfyCQpp}831$p_osp*NJwK$OVyGC*fS_&GusvtEeYj}-OmBSZ8=H(aVCgx;TrN$SR78K+cl|Yxkf!(L0PzqiGY71RkgSkpe1I1URKr7)ZhmaN#!B*@N&{_&!t%R}X4!i;h=3bBy@g+rxdEixr=~(v@BH5Lu2T_}@sZarQ5m+!CzOb-D6S}MsvOW_essr0d30`&@4<><PrFmdy>Lusr7Q_Q%GZxiB;B~U7s~i!#8xgj_*3(u%7~m*}S_cw<*cP9k7N41ym6{ClzCyf0njV}7w=_K!7?CAKm7pD!rLYBGpryU37z@5MGC&Ft@dyha&@wP22kXFA3#Ot)984U0<iKK90kn{}0b{+H4z4wbn#AhFzP?Wr>$<dzMChV4r1fyA3K^-;j8z8CSZIsgN}-ZTAW4)IS%$PY))q@XDO1qUKtz5#Xe}Egt!0#g7PA$lre)@(g0n1Qu_83#LIsjEbrkI5kufM|DkvP<4qjG^Na{L3hs1(I3$jEm1G*L*Lt!jLFf*?NywonE9IOdb4a^`7<RzO)pq2f|0*PQFzzZc|tIrjHVFX^t2nk1oPr&hn=0E7_Ow5IxxLlBk?t&zA7o_H;U~I8QY`zX~Ei6sU@e9!NO)W`u24>Zq)QZfKO0LYjlu}4`a`ANoMr3JDqJl;qbiFx{3aKmrC6XG2oJ`mriahXILhwRm5Cfqv53DdT53~UdNfccbR$ci;Bx(ZH8*si}YFT2ALN(OgwOEYOKy|q$oCUTWVGzihnV^l`6`&QUnQ6dq29_*&KyIc&YEE&gf+CQGrU&HX^KA;}JD|GGw?W)fp`fM)6oqooGyy$~T~AF7k{(oF=A<TqN)~+n1PWvE5ikpaEP*6ctWJlz0cwLb$O#ZO4rk+54@!r)QX7`^7?hfr;-8nC3bg<!LHZZKH;{l+6*QfImy81&55RIv!3DGs7PPg)wNOVP2v`6kX~#^>2-AR0O@nN+0VfMhuwY(3Xt6P9(XxL5uyV*z03}Iy=xQQ49_H4v#G*{_#u9jpfFleXcSu@^NPu7mW$GwYg2J^Dn!>;i@-F~K63{hJ*&ImPs01ahA}AY0IWUT_s0Jo0xN69u0Ey6T`zX!??~2es3KfXUKt@Gp#v<&A2iXC!0G0-{ffgX80azfRqzCla&MyGwEgY!@w=U>$5H6tF2ay4gPLJ>fANznL4)SqkUO{OIyzv3w?qv&KXAU_&p#pODLlP*|;Vl*DKA_Geum%dK`iC)rqOcPm()06Cbb*=@nDsYMq^k{>yOA48De<{L7WRe`+^yi+Aq{%Y1FY=?-oyfRJG}Bw&d)0@DFS8%aE5_bd>LR95G{i&os2A<)Iw<E0NUUJIt0?*0`GD_s*#Y|TMDU#3Xi7kP{_!F7!OrYng?tX08<4PlZrt0W$I+;6s6@LH?vFgQu1*&5RqFtNKI2)B%e~+KrJpU%0jol5@tUr{wj13L2V1nNw5tR$Zo6Df%pT)MfM;hb|L8rhc_XT2>*d%6fB1BO^~1tqG272W(mlPIk;>=-uQyN0ZkzW5~Qd?a4*9gkXliqkcHB$%!EcIND0v6z;J}7jVzdZ^Yd~lA#npv-a5$XqBtcpEe%BkWU~%<Ge<noo9KQ^ElMm-B`Sl!{8*s}(F5M+h}6}9o0N&Iv7AlNS2#QbHZ~Sq40z<DXJv3%KteA7HH|`w6;!W-Ha~&vNz+uQ1_uLZLllSsRt)ODK}#dF9vzBj%XKo!b&5-qp#IIMK;CNtbDB;DWHS&-?gDB8Z6$+jL4=q9_IgULZ(;$)wl)_?`wd)wK-*ZwpmGAthQtJ<r2($&5+P^vfY}-l1Jgh~5;!{vQa6FBI+$7@6PHr(p*h%G<qLL|FVt1=iVngAy9y!&uJQ5<;C8|I8c6mbtb_0P%!TYKMT<93Guj2*`Gq;LL=#qr+A5U5n6S8lHfVr-h7tuEYddfXj0bI|iUw=f!Dt>L<r|##`$9V3Xx0O%y!4U`Bv-&h2s;Mi7F;e#0cCE?Vjdn8(2#(Z^N4T(IfdAeK(P(n(7|pSYI%qp2@p-tW&%9dfE|G%hm?~@h#im#I*>+)4x+|KjxAh{_Qh~C)!ba3S(1U)%!3wjDDjEQ?eOLxG;?GmDrA7ONHVY}ECz|f0tLH?8Hqrg1SvBMKpjf(u~v}wF|5!CMlLjxV7)TiVo1NNI<pqiFMHI{idul66c1p-i-EjH9jjoRBzVw+1mbfs3J4^}z>_LC{GkS*CRA9h1C=a61URJg40U``WjrKsK;<{c8;B4B>C{nxCLBnECL<Q!r$z~1EE*tT3DbyDRs$>6{JdCLKbvxcK+#oP0Q8hAq^ARoC?pczv4O@Ls8ZKa02&^Tys;C~Xf4o0R+*Lvj7^|A9bkt9Ln*XR0*hm?iC|?2*CZ+w0EK{kBZN>ANC>&Yz^xD1OG4KNOC(@%Y^elRu7LC-Wm1GW$ms-@M+*?lJW%REs4f9J1Z&!XB%CCqBm<2yxNeNxi6iA;>VsuP+=&FY9#DD+&MyVk*06j6Y3=}<&d_EoC{bXPNU+V~KsiXG1=4s*EOrC6w@}P#R;YjsyH}te%z(pGuu;yyz$hw4L{Sm6?!)3b(7^)u99V>14mMh=QAE&lkcNnBMRF>5`+Z`LV+q1#sjx017i9bylHOBwP!fhlDxyV;)`Cxk`y0~jD=kV@a4Jg7OU^(Z2!~g=;A0G7;~~(qFG>)t5XeALL4I*2>~KGDsRs5C=<oy3&~P5Gt%@QG&beS|G^c^A0H+QsXeucIiX<k3!XY&UY%y}srE1#3<Ig8QIWfl>+*(I?A{#zB35iCqr*vSx1*t26MkpvC!BMUQO9>@FKKL{bv<42S51-A2*fb6@3R_-BZgfLkRI5-8b^)mQ4Pqd>16CHmVgfdifXMu%nkdBsEZf6-)Ecl>B)GPRj-r?7frJpF+_3sf2P6fLwOAYq;1Q>T+-pP`AFou%s01dDO0>~}3Z$+PqVJrh08s~?5y%H0&<S!OIHoJ0GXc>4FSz>!8dRv%1fP@xDp(Ssy+mlMEmonl7&Np8v|STv=mF6UN(0uM`Pt}U1WrM~Fam}xB9vfh3~}BIC>0QjS7>ZjgHsMDR+E7YMEZfnDXeTkDcm8<BIL#vEIhf04M~KmN?;u2<-_`B$#_B&dfW&!AatOO$ynsx9LO;6_zZa14mCVA^74V=n#iLT;6O|RpG$)pQfY{w(#S}HaUjzfkk%=dtO^cbq}+@(BV@yZ7NHPiR5n^*mH?v`C76nIGLm(Qt6<@T8YM`18R%0WDnXrsLhgAK>Db5XXuvWYR1DNRf+i`j9net#q+|=~+Q5=6B85Tq1A{0d86K+OlOI6G6rqGoGIVCS4BJGa4pMNyXCKRefrTE}M9gwRigrzuxIhhJM5w0eWPr}V$SBfDE7wUXhlVbEdKIJ%Xk!MbDo89S00sp-#iS{ul`ABbLrjLIOpsZK<OuX}JTSo_CT)QUF+MdfIX?vyhTsEIg5d)giJ;*y_{1#YxFIa(BY`IOZ9(UffXaAKh$caMEua&ya2@q)i*g(dsKkV%Gw|>TXxsxfyn$L6f~FpU7?F=P;3p@QL$W1wiV>dFpgLf4nXvSngeX11`3Z+R;RhEf6yq4H1&^>M>7b3M0h`j$5m#`l6r6OU!GQuxvq0|wZASMy)V07A3)7463B(yX2p>aFD*<Z*>VjCPgYMHzg^WzJP)yQ^M=A=j4nSw(bU3J^odiFK4Af+-fRt76Nfs<8KqDWw1@7>IruLwXIe3BuTN97lRA`4AssL?78fY?TuoUEOL{|@F3!>c)(FpHSXJ8&)m6Q)!_D~KfED&ce1w+$)CXm*ECGAXLotF<f(hlT~MA!-n<h3D*CGo&^0kA5J2kU`MGi$()KO>|30hJ>ZltA!?FU~d-tnr3x7Dx|1!3R2;544y^2WztqwD1S9q5|CRhtB)KHNvA7DR3(gp$hg8GzoboCxd$)U{j&Xe!!ssZNygCqW2goY~lR`crO8=3T^<Rbi;DGIZ9z?1ug0ffkhpP-w-}bLO#T(f<V!SZCtoWCmEPrbdnPbpg9v!ae<tMNI39n09Gv{3W*|+c6b>8DFG@VL(Jg9E*WeuaxzEcCupsKoDE}viC7^Sra1{dYl6swFmIq%(2yw;&_Qg;D8u!@n1q!hU^gMve3?Z+zZa(_=jWwBy$=cvWUG>JIS{N@0iqWrG$4kehDHWjTLRTIh}$$!>qc-vtDpg~Kp_Ltrwl0q%}Qe%hXM8TFvejDbPB;^Vz!{cGf=WDw1tnJArHd9)d6Lp>VP^BBQT&@W~ds-$yrIjI0c3^#5p-&0gyHbzX&7=<`>u|KI&MN3^g(d$WDQe&LEiyGp0bH5U6wo+!!Dqxs{rn3OTJX4O*Z$DmY;uhDlQZO2IN7<m^JAQ84GGLG1xL?@?EqBgAn)mJ^n7(=?=UQ^;IKW_liCfCkJ%l=X-K6R=H)aT(AIdS;G7W)bW}G*F5{s0I~Cpm2tr^QDuSqmx+#S)+tHy^B_JgI9bd>15>SWF+cjfSN8k$vP>ZmK?C1oRI>nlaWsq1I339I3{$Uy1_bfK$?KnGps^K)T8-%&>0}`C{Z$Y8DO&lZX1dVfiaA1572yMTOjRDVEKl{rBGctFbkp6P!M}TXNAIge;_jmssUS}gHn8gECIQx2&-=J5u=2xKve{`1L70#$Qm)Ro?nD5(h)(Z0S&_p9bjMp&8|V?YeKyQ?;=Cx{fqQ6^Kukm%J8WwLREzkeHs}x8JalEfm(y+D6FcAFjS#8gn(^`%)G>+O6c?m)>#}Z19!;dW))cGyNMiNMVr4t#1o_;if@b+r&e&T#5dAPNGFzMRQ|w5U1mzEo=<#oPEtHDWyU9#R_K8X94FA)DKf4zfpw<9dfmZO$&Rp&8B8C+17JZ5T^x~@-$0GfD8pEOQwD5iIU<_ii0&ZVR<I)+F}j0<8cYZeA(~9k-XX+Mj>L8jA<+YJh7Q=TIv`&{48cA-o`$sA1k%VUhPJhl`mvCp(nPE$M?O#%G5?TSkXV!m88L+zP=c*1Y=zbl1}!~<%9dc01&1VTagzqjEkGMqLLCO|RY2D{0gXZ&>kF2`?$WgU(jtXwN7$MKP`AYqX_2)?Iy@?o+xo@W(vPhpmc}W#i<to|E39nOkw>_|;?QUS7N7ZPuxJ3Xz>COpKr5C(<Bs4Fi9{V}jKrc0eC4Gkf?e-~)BWIHx)X{BXaolwprAl>1O}cHB+#H;r1V52FKeVH!FW!fRPAW%gw>Nduzs|aEjUDh4oOc$QB$ImQ-Y=@Ng+K69wvw+14=A8#R@qk$b(U-c{zzi>8T*khC)3H8VaxiWiep34b@br&W5ct)yT<*2LoiZ9OP}#vYTu$Hx%Msr1*5wftuq4j!!3unGiN4?6Of$T23uQ>Z*g|3%o=qJ~1T)5`Dlp1zQhvBuX&2>SUzqB&UKy0T%rgnZ+f=u=t1S26`_ezg!_(7s(qMp}^|E5t_nbyFfHyPD;rHWmA{T;;ejN<p=bSE0Pmapu&(Q1!(vKJf;wjD9ts{mpg&m?x5}xuw(%rvYU~Ja=I%p<*ahW*=)hu$O6R}&`4-=1Ev)ma1a&HbL63^9yxd+=77$Vg?SLj00v~NHO5|;;#^<{(6t!Yp~IG3fH51YiIP)*K?}_prI4Hf6u_QDz)fs$q5zqKoIGF?e23OR@(Pwr5~7n>qOMa?s*_v-j(u2)29IbZg0ni<D<C%*Ah`j>kO-ZU3Y`j|85JmIl$4_A4?*=8Q6^{UWR>b<RbWY&pcIjpU*Zd-;Du8Obgv9Jkw$=xvkAqKFtb2qf7YXp&JbY62My{2Q(G43o`VWdpAfQdBhtziWM@%{LY6`ZyweR@+8Bvm)j;aCNS!QTmml1yfv-|XuYi?R5zqlbc#k#`6!@@x4X9}rVXr2<UIYulQf*eL0w~rhF@^}!k>-+eGeLD-2rykl087+Jco@Ph0gdC8RN%23VODCPl`XhrPp$xk0Vw_;Bd%~$p)~{~5`b1iGJz&21fY(B40C5yz+3I9g~&TbkOwcJo=we3g9biw8#@9i;9yBlC%pnWzoq3DC8q{JXYxQf&QBo%n&%SpP>Uo#P%Z<B`5~uJNWFu|pAnkS)qxRMR6!?aL9GfW$QUCuTY}c?!EAB@x&b5rN$yUFHh~k|L}+^hUbTUZha?`<q8?nFz_X4c@`xp*tcnMAaDf4&2wi>*O3tBJ26KUBw;v*o6H8%*5qRw;czib_6Ky#%tQ-b+JTQmKag^=AHa^fOSW<<goKm#BkK_TE5|A)z0>e?IX<(H3Wx$9<F)I!2-Ux7`7)P5Cq7S+s3F1by9*`eID^w*osiTd|JLx1Q=_CQuW|B@`I=Bc!t^^X1N=Hq|ED&sD4kdj8Qw=--a95a_xNFO#QlK=XwnUx}2K5Ud>DEahF$rWTl5-GDP0WU4aU#SsV9kzjTZ6$NuLmsNaunh<LGcYqq#7F7$_HRP!RMJPG%*^X#fh*PL&(e#${q+}x@wtu8Hq`mpq85kXjlq)J3#~_hk{0_BEa<{Jgg(216Ys<k3eixh(OAr5aV-!UCQJ{pdK{i8_<kLE&#yB!wY~2L;(<iwE&1f%(~|!78hrxRVq|NEd!QfMXBJGV+el&r645+!foIIxwa_~;|joIfEsAYxKI<dtpMq!qN~9+!X2Sg04#b7bt*ukI2Djl8Y^3nvtWf(K_PNN20PtWp`uVPH$N{QoP-q$;A7bppu!*m7-ncz6H^dzK}Vg4FN`V*kqRTkg2DoLfmDFV+~|Wc8W}*Z;7Ig99|H}+p5hBCU<tkgyn`BMIHYjOgIisQSr(!c=-^xhmjLSqS9YKd404^P5n*Lp0Co~`#>V3A0!^gxJLED6E{t3N#6wrRL#;z~NKO*=)&Qi#0Rf<TAJ%UK4fy9Eq!6Vjtg%IQ*<XlK_UEKxcUMIzvMNyjNg=`(O9~{=C$2y)%TWeg5kqt^c^%lkA7F7%PytGbpyZ%X0UxbJY&BAdR4Axas4P^d1gWS5l|A49gw2V9#?TQZW&v~<Gg&7cY0MF=SS^4i!GcO8HDJ$If-+zv1sM=N_)B~?tVGU+*gCPe0=yDSfFrjjVZomcSy>6$RSjNmggn~{Tg(U>i~~(KVVnPiU0{W6l^tyLBKEy0<-qVP#j^UbT+<e1?IUbbHCP8@nWQboB1rV{UC=;JF?1gZft#_g4D=ygl%;@etPgfe7C2mqt%CJ%U8#kbb}EH!%BetEs{+}KN3=ce5IwNMvNSI(KPLrZ5@}`-ts3klq|2$0LO&LB^$UD+5XRaU_#zLS%QninP$q7Qb&%V4keCIlD+agi5cZ%gLIGuagcIP#krtK3I=Gh0pvb^og`;zjQ4E?cg3eMwU4?P;5y<9%{QR6^#7aWw%5Y$_rv#K~Arp?^b>5(a18Qm^FRuk<);yRPY*8(?%^T^dd8tL9lNUgv<RClHW+kysX+U<TfSsTNvH|-P23mX<fMO^QL==Dq*YiLG>ZBdWfh9$#afD^K3Nq#d9xBR#jDUegQ;Q%;fUtT)gnC$ggE5DKT*&}~8(hm|0F`B6)F~iSGr(4(jh<l)yunl&5>kn+>H@i#pf%t*Lmik>LxM`NB|Y$EU7#V$>O^>g%Rp|!CPETi9(X7gwW3T!TVx4cs)aGKL7@8#9*a^(s%SAP%?yw{q}qgUzsaa92DbQf;tPuM!J93CF%Hi=p!yEJy%D^=2xZ_MWAzYZNCQ070a@G++Rh7Jq+WupYJ!bYfVTFgLb@2xo!^f-R+d6m?LZ59gaE2ZP#N^aG@ud|W$qH(T&x72sDPBSbn<jcigYpxbTaZ_>j)8x8bDK*kQE;geUN?$xNrgIH+WG4&U)Zk4WtF&I>?K?!M207!uu>J9rX&xrW5>Kb#N;x1JBSlF!o_1+nMmeN<=5miuj5Oxn~G=8F<w+Fq|s#bTTSHSp-ZOL5l&1MY#neS%K8k%tPw2z}9R7TdygV3OV_(C5VvmKMh3X4~`lnDfqJYN|0-F@^ui+L(J5Ge9{YYj8`Hpri7-Bf=V5D-cErweW4|s2GPES_rl>J3r<*|Fawv7pksW1#bjy)tPV~Gujhg#y5bU~<bg5*3+yt2(-r(29I%G;bZA<J1y%vXS0HP+u=L7c3yk6Nke*LI`kWA~@1s#%4(kjQLvuYSjEQd-Aot<&(Od*>`IN)fzNM$5Eq{eXF4k@`e6$-FGO#)fl!p+bMWA2;wI2}HApC*4XcnH{5Q!rmnmAA^T39kEE<vOdjfy;^kqVs7g15OqJfz|BVDQLsDwdie52bI9wy>AH8Y9yWcaZ{5T0m9sq6K9jwgT){TSWB-^f_qhJ@VkcD-pdiu%F?x!>Kx{;HZj4nM8;nraKKb2cjF&SFS)Gy#yKrjdY;XAdW@sMTL~!@udauE?#woLM6(KTLm~?Dxv!-ittrzsFIav3mOp3$s$~PffE&?QC6d1EFFhTSiue;f$!?Uqboxb=gwis>NeQ!VW^W}EmWv9%F$*SI!PJOe2TtcE*_eOGEkBx4prdf33LU}K%hgwW<qVwFG5%hEp^crX~8Xml%$EE=4Mg``g$kqnt(Mcd}Iz}yQU^-`ij6U;v|qh_+%|)z#ty77X@6)r51w+2^FegTh?Hkn>;{#<N*fw67N#PRwpbAz)Kb2lMblunW9W!#{#5G2iVcj0au66=<z^X9c&-316B>K&)_mZap>kT<h8Pp1`ss-v9%ZxH?IS|1al`+TM^h)1hxu6O+j!Z0lO{0SOQuXuY=mv)j=FJ2MK?WS;&0k99jg<k*JMz%tBT{1JvmPouNTUIk?sZMkVUGNa*JufzQm$Nh~b}w`+Y72R8+yA7v3;omm@;bchAgmUx%}iJ+64V4NgmwMa*CXuwr#>ZRo*mOxI^D9wW$UIv#<0#;5i8SwE_z^3u4N~EL-Q3zSETZHXs16<=rQ;?2Qg4tFCKS>FBH6PkR2AHLg4pcvEtPSa;8WhFoD>1=~?_ipBz!&*~sw!YDoeDaw20G`4wlEic)h0NhWkAO|;T*&eHgd<Y9KK!?q6(j)A~Z#4134NQ<uw`QnmCL>tk;CQ2#2B~Y>My(Ao2oc93cozPzZrs&}kl6{DEw@PMJ<dnNBvcQxRbTOm$`OYz<b3ZvnGHHjZ$M$7)6fRy$!T39UJXJDuRlVT?PSQ;SMK?RO1~0bs<X@vya&I0k|>kq(W6W-<6h+CVAvTj$~Tbt@=pz)S{@32SO1ohJt$6owiBFAa(`5vC-AOhFi)SBYdeveC(!SZ+^;`aC{A8^iOEJK&)q1FW)OZ6Dl~8tP(BNV0_*fSF=ZZ`uaZI_MX8gF6rzD0LtNfi{tXD?(6=Lw3=jREHTTl^$F*s9Hoi?G$ldDSQ?Rvep5*DF^4R;mDijfI8t@=8%nr?#4lOdop-0E&M<z4Wt4a+V{ZJ15Wp#K3+M#o6jM2da^=BvL<Tp1z0+vc>q+FX<*)S4z@xQb!HuW-eO{LWeE5jMl0y~g~1Akr$Y~V0Nr)2Q4Jbi1PvL;83C~|5Ssw8DG-|hvAJBWj)DeKrH7jhu3aEQPf)h8oF;-}hRm@5oinXNPwOp^IhNG19_}$X+Z<vGygfmr6Y;7yLQ-#ntR7jBA(A3fknhO$AlxIk-9>t^;|evRJx)wO84?pv23P`$hCv0li0o8>FDcL<Z1Dx?PzowT`UaK3;14Pb63ZG=k_EY8YdHAAmZ(5PR3lV~Br*em+%PAzq#-BJ@dhp>l{eKZWkV9{8UteL8Y66V%|L~rDN)rjb&4G$`j*h-mm<`P4I)yBDKV+UOiq(<+B23TA|g%DG60S|Lqr6c5)*-_4#(wMh(m^Cpj*h{ErF;J=!V2N+<;zzPGU&YuqQ*6s4*MJWJr7&NL=AdRNsmkd7t>wl%Q(|Pu@2is(IgNfD2r58^};E8ql`UF=TqsnwTeAfrjZoL%3Fm0XxL_a20q;3ObHk1)e&u(gPa}Jx3LJf0KfCc4|>xY7Q5Q(aDel8DUeL;E`d-)m#YsK(kYzeg1lB#TW-o`RWicXpAz-TdY$A8r20|1dv*ohdlTRoyCC7K7$7NOTee5!bd%ebdW~1i$N2K=p)M@&9E@j09vJ~05lb4t9o%}MM-LE9(4Z)DIO<fO1DTSqX_CZ<Z#YFY%|9_-;8v|UvhqFUP(OE$)J_qI2@-}l8>~o24im<Jnq3)BZ2N&C{+MWLsr6fF@cw(LzW|y>cH0}faXXc>`LfaTnJ@(5M`Z6$~u9{Fj6q+V4u_!@X8G6F(mMn8PH{iAW@K;kk<2RLV3`YyrA3mKnph#v8+ghpDB#(R1@^28_27CkycG4AupPM*a=^~0G>Ih0&Tm3`WCVKHxc915!93RkWGLb@d{a!13$(Ua>#6~ra~3ctRMkXv!Tue`wP1(J4kmW^1XLS1eS&*auHq_!Uf+Nk_nz8Mcz&V4+YePP0%?%@YY669W)JwgfxKMoCrUaD6@!oOTqJpB-x6j17t0Hp*{YEE{V{EE}(TTT%;{>$wX}aqF-PlwyP1jq$ab73|CSf`kIjQ+=5aIOEZB5PAX`FW)XN_7ep({A>PP0$^aGVpp_TpNatt=fY#ZhU_Y4`-F*C~YNNOfq_qTohzz->ZI>35gLlUP>&VjF0?6ub#M#>L6G)(&M_~?yuZ1fBF99jkM3lf#-$D+yEzm?4f$s?`0j~)HpEZ{O;Xvo4Gr-f*KpDt-9nf?t($S!~1^LCrnZSB09^4kf;Z`J<LR^-Yp9ec<6Ia+CT7we21>nOl(Yynh=SMgnyw)C6%<HA*WadJxfk+{(2un>YO3uLRUht8nD8UPvVTU+AsWc@$wFJD@5KB}7QxW(^Q7i15%&;6YfO;_i;Z0*;1E7n&2m~VGdk4@D->k5u%F2JJD<LNvfLu|jqfiOoK?gRw65**zEIzN)eAKxB&2gYyRRw9K0Aol8+`K5oa{528)eLn&az<tjES!;bqNF1Y=qVXhzzhOwZ(t-e=v8vyh2zQKZDWWNxS<F57b71Q0&D=H9F>lC?gi*j(J~!KQbJm_pPN}+jJRqI7H?Q?c7X3##7Ho(U_-1-hOC_i+K05FAHLiH?jrCywbWur2~YuD9|&802;@RsiF|B(k`BtD>>#%zElY$ZP;mHE0Gnc%s|}MXD|ON<bxJDH78#;uVQ`}yzJDSw5+i59QXZ1W;dk!=wQHcRQN*<{5wZ{$;k_!Ij4GX!{9MGDufVzq=Q2fLP**CXR|1^}KQ4)=_Ae|yRpB_W70(tHNHY)ULih#5nc!^+h=zFy$Pp!#@I%QVnW0J{qY8FFEy@kR(1^o0x&^Wb1v&2Wb5fAw3urMi7n&J>#)8zriru38{1WK8TP%exW?l8DqZRwv?8qfPQf&oqdLz{uv5+Q2erZW@2{0>x!V6KVgTkts@E{4ejiAFtZH2X{eL>L86N!)|tmt=V+Y;^_f^Tv{_9g5bWcZFI!bYHJN9Ggge8LZl%gjrK_yU+U($X@aCkkkQ#8D2_MlzbZ2Ws15J<uQ2;DqHaNJc<Cz&Re}{C-H5C{xHNgYF_ji68JT2=FSmGORfU+>`}pm@?GemhjwxI!>VhA0dJF^g)_6k#&H>59lC7R!U7SEh+|;XrMLYpa?@`DJ=T};mun@EgNi&E9BNvkpi^o18(3zY6jS;HQ<(e1*`(Wwk91Ez_4ZKn&9#jTpmGA<IGGefuD8(TgB~yc^4u4+-4k0vms+~D5il<%0LlF(!{<796atvP%A7BK;qC-SdrImqn?b9s=G)NcCEE7{5*8@#o9o30E<|X?vg{cLkDd{0EGiRFcrlI&|8iW%V#m148I4d2**8$WV#gfdPE)cn;T)SMciTSoDa-~z|@PlxjG|12Yw;853rnpq;04=(3N$N{SPjhFhxN~Vi@Y7`=<#TlwXA39LQx`V2)lvPH8$q4w9^q6F0~UI^cS&1b&vdk3zCSB1909o|7TQ09}#@R}=&c?PMfHiAc&|2Z$pZ1WMc(=74;HFb13zkW4}LM-r$oMfC^lc6G2HkZ)9n`vKXhNG?LM8JtkShHJwj9<lig=!|%9;R|#WN^~G@4TU=vkxZe+;ki3B8EyYRa$M;kdl(~8#)5T1j<!J#og!cvh$Z_YhZcBQI_hnJ;J7aX1wk2F+?PSZr3k#Iqztr9JrP=7pv6B}AxsXW4z39`4WJoVQ-fw8EFqwp2ULbI4_^6{=EZ{p9ebo;D+Lj;1TX(!=EARv&?Gmafaai;da)>O1?~GpcPqLZH4?#xr9e55p_D{K$2$qR=MLFF4|9Jae2qO!Bnj81!eqpzLRgN0O&KIXcXUBZvSiS;<{7X-V5Ft_$bLp2p@r?JS9sL52(@DeG^!HPa?t_Ph|?m#=_n0oAHp`|E3&{^V7igdm>|W8h>=AcE(Dnl(hoE)GX-A2VsjN-WeQLVngMfxJ;2mrr$j>cEozkD+)M=<S3xwd3UU&Y!5xTra8tYpTt#9}?#Np&knTl;q!sAFZm6z==LSt&Qs{Ls`VDFoV2`2R(~(}3Uk*BJFD(^*^%p`J<Tkn-@JVD~HzA}zEnHZZ21gL2Z-*?b18?h~-iw!7jC$r;ZV|5ix2OZoAV&ffqY4781@DZ2XIap#SRe>)U;?|8=wo|8+km3LumLqEk=+G~PUN8t3=_dYrJw<^u?V6bIrhQV!6iX&DMX2Nl!G`B^NU!{+(?3s@1gZX!0mB@sRDfj8Q)1(L?$4_#W*<Cz$#1|EY&LZOL2gy9lmQ7a(@l@LQAyWJWw?{*t1nKcwiiC7C33b_xpgaYJ@idbdZ=x4Og8E@a>PFbP1`I;e)&x`9&qbUKV&CJg5UjQCAev4TTP@6WbNVbF&k4d=jNlNzN}Sf(+^skvOU#W4<UVtH5cZiqxo#*U3PMNYp%#3?5&>?A=2;rtrSArUKOY$TRym5*w0zNEbLbXXFFLKxYH_7bRtu=z*dFc1kDsZX{r?w*p^6Md&IsTf1C6V3?FRfjW$Ozyb+cgM-c<#bpcLZN>-*-_(*sP?+bWR%Dh`g56eHoSNdCkyum$a~H(1p!P8Gp2h6E{PH|^l!MZ2iP;8Nfn^sU+$_lUVfevo2s<j!D>!U>{ou-VF!rhGC}8gQQ-JSH(*YYAi{d{}mEr_+i&ZenRThw=Fe?xzuvQ=)k&5XvuqmKr9@RjDYN00=IU#!oTB{?U)(uvp10o?8F#F|)qynP|WUfX4Y$qHf<zSo9LoEA%$0TAZ@6Z~^@`zk;eh)yOTGW6<b}nq@11%k)B^Qiis`5*VAe;R(%3<SNAVxVx;Q|yx8;9dUKR1TJ^^4H+bub3-kZ#mNzJw!D6R998hTL<WlMlYL!v(R+ULy>&y%5}T#<-h4S|d{@Ni!DDRrC-8!MpAu%p}ZpCLnQOai53W?}I1?7i!=d(N+OZf3F0s8v)j=qkz%5!)i6?bb3TFo&~w6MFV`R6|BPmDUvm^bU>nz3-X}u11Hxk$i?oU{vTLd3DQtM+8tS#SMEUFiu-UnOm)OuUyfBda$YV;Oov>K1ML$b3akpq8InkMMgn8G7)ucaGy--y5vDo7AO+e`47#)zdJ|#=?5td%vyl%Ig4`jKpBA5)2OdcT)*tb(QO9`5Bu{dFUV4#ZQ968B8#I85H8P>Y39y6&or{GfCX~fipmBHPnHz|pHrfOZ>H)vtc6K330)>yS+k(RsY#8c{5NPZkBn2@NZGH%mRKNoXplcN1%Th2?3(y!HSfY)^ac_qPc4ufpB(OO`6Jsh7*THB=^NUrWqp&ja&=w(O>L|qPD5T;$DzgAhOBPs58a^#~h^^p=1qqOw3Xu~=F{mj8yBq}hl4eLiBD6wVpM^RKgl`CeCvyY~vmnXKj|aAXQ-Qs!>T?@GhhA0|q}D1#yMT&e(435Gp~AV1vA|Xmtg1S<5orlW4o1SvftGukU|GNXl+pq$<z5bAz#%U)2bTH4e9*}pz;Yo6sf&#`Iy)CM`T?nbP>vNYhOAYDN+D7<@{%;@nMS!N#{h#eM52{d4oYsoY5=fg0$LJ_d<-zOWdiXq=;Z8T_$dQOXF|glo5Bo*pFoA`hr}e%%o@}eokaQqlIX$4=Yhf+><XmSaEQK6MlNW)1aWE^eB~dS+kpB}6BqQ73}EVl+=K#kDEyEp%=00Eou!ocd|(R|c|H}=KP9@80>6M3=f$&#f($j4L5}o>%(cUtFu-0wD*R5;WFjvx!gk^}c&rWiBo)+bSOyNe5@05R2mwPMoF<Zz;WK>j90$$Ih|*sN(W1}+A5sW9Y(fELo?QWXq8-R9jpa&AN-9b%Q*bQF&jtAl-sk~0iwc0PCa{bK^l)2EcpC{MjL|LvH;YhPML^NaG}y>1v}FlwO8{d%4`DpW^dyB;P^pX}1|QAGX;c9=qY|+gh1vcBNuxG`kUWW^w*;l>gSs>q-tvIy0M}E+INCIbo1!s71X0<cngr}o;<-u?mw^Su7zm1Dpq|oHc=JUA)b|D{MLKW>6zGt(`rwd;j(<TG?n44vQ3FK~G2{fYI5j0c1>BXx2xY7%wickQCd<pmP>`o-3$DLGE`&H9bbcU8bRn%Ff~d&DQ~_xNV7(s_d88P!2ngvum;!tYjbS5)&{)aC63?(g8+k1ZJbp5uL(5>tAub0^iw6t9%S>S87eLNP%tNUIz?ZTlVGS+3%d0c;U`FTVqm=HL&I7syGU5$&N)pT|Nl0xKtR9ED0~9IvoCrH%3mk%}xH1YvIt`0=(Yi$F6DUZrQ-CGYpay3FhWQ1^%ky!CW&td8V95bqSt3HR04W5MKrKD^xvKEAfmL-Pr1c3_jZ%<-#-|eV(t+&)ct!({)1uXL(EL}Zkc%|xSDcueic#j-!nq*DC1{0WF0ukh8HrIYLgxFCo4k36I(bPtz}6-5E*eP719HF`C==zS5XwVHNdVHOLy^zLTJ!<aZbmM+G6nk<HdBLG>XoRFmk5?a6-OSK2X#2&Aw>ze;z)!X?v5;!1PU!pusNEf7zEaZY7p3LkU>ZddW3V66!MY~&c&0Ykprs`L%tAuU=`?O6ru(esIEu^$`!*}@~{>|G-w=52V7?BfXBpiAjLC?V~8YSh%8}*Bw>UsVT>eUj4WY-Bw>omMkq2v=9nX?vOr}c6j{PJklHXAwBQ50YX@ElW|oAdCc`#OL3n!kX?}^2B~}{XFwx6QsqhDe4`$~a-nR#~XyL<Apw<LfpAO`LT4VvR3lc#S$sk4&xUB`^CgI*6<(UUwvw=2CScTkZ(SdTomVh;RWFm$O5F?3*odE^d2L%g|_8a(umh{5S@WV7C4{U~?4vrceY=|4^f}RwR6R;Qn9n3^;tAoM>>S@Rt1dwM+6av6(u&YX-*VutG9oqSNIXT!`e9!<#Zzo_xXl`P5Dw3~(l}tWpSQF+Pl=clcKjLfNfJ--A%^Qt^BJg4ANGTBHCD1)EusN2T{NhxUHQ>-h1Zx*nA*T9a4WTMnJq#2BTc82<cNKgF1}X>&CfMZ_7-O=CEmz1bJje;_u+b4nIR$ZIJS?D)OE`$>nxOV9MkwcG=4Gd*5Uk2@gg$ERmRgtxK0OfTAzLUDT;w82<k}+CfSW0Bb$Q4#C>=%cVlk9Fj@PR=Btb6GQ~<gYWr7Jd#DhqeNR>P=p+L^e2l+Ka6X|w)G<{e#f;55S3R1Pe&Z30y&`+cU4G9IM=72_cYT?Vn&TT|qWs+Q4f*1*fEIENHKvf6XM|p0eCS)`e*s%Z`R{`l+Xu$ZD5Pl+f!zZ|h0ki;o{~m~qrV3;?SUd@&9I_D#m{;72Qd6N$PQ~FI<O|Llz}>23g%nUo9$KRTDua^{-3XBB$;e!wN@Q*#P!`d?1@Ti*_(?E6W`P0<UXX){4qsRxVt5GYQVe(qfG)<!s6-a2)I{cKz+x9{Z!)+OSBbtX0~$061>jK!$ZiGjG!@V;s2p6p5-eVcBo1kNB!X*Dh&72wZIVRrB4&tq5{kGHTs#>?+!!vN0uo1R|A3s2Xw5)<rUSBB2V{*7$V?rO0g!7l5+SNf5=%?+!Re+bH75}~z=%A^fyzKEasxGTK?C)`hAwQ(9>fG!IOroFus}u}rVN`ytU#)z6M=;QWc(WLkVH)+PLd}2a0v0{LWjR`8jM&Z0uhS`T?Q1N22LXI*(pS-fonw?$%nW5Q4)<cG&W#5a14w<iamH<h=)S3Jl25^yc*E+SU%*M2+$-Ttb9VRRgkCZQ2R<q=T@T)Sb+vwVY*?V0G*4((X)YE5Cm~>2DbJ-sLzDhSW@l<^dAxRAjmn$RbB>`5v<MyX#F=$@Rkf%JYuwbPy}+}gDM!Y4fQa12aP7Ue}fnZfOq-giRkb_)^dSE5;?v=(M6puA?88WsJ%n1V=pDCkii!)3vm=Ms857$COnPnz=|GN?CRtvLXX9U1V=_JF}*f??kyn8v51{HIi<OI!Knp_Mc|bL1d~@GG#?O`yb2)+h}h&+h;2lUU~J=$O>(1>!j3flD9b1$%U#Hgv7DqFv?~%}{cy!-r2aN?cN?j<jojHr>T4r+wUK(-U?yDH6d`Pe!i1|ZM`BwblvtuL;VKLb5M6Kd@*0?Kf-7^8Y97ella)HiDGJmMvPBlCMBR0QTp0nY25b0u6l|?&CEE001?0{ZM7;@)afCdm8C8iPk0a}6ROn<>0y90>*%{!rDW*Sj5|dJMJoB=kKFn0e(gDYCrY(rff}B%gn}xmWkJT_xPZ-)E1UeKx$k42i2{XA0ziHrhP=0wZXiBsiSoQ*&qy?~BITOJS0<SjG$b$(cAqm3DkxZBdO~}+QG`(t~9$yb~Ru;?@9i+)7=#n^~y_ultdngxZV-~1|1e#(6`XomawO^l~Lz$c5E+Ob<xbG-&Gg2k*nv$MMzPquO*^qJ?H5#&!J*5Hav8NV6ri^oJvSB4V$mg)=2f8H>G?bF509|DWl+VU0pN)DM5mKoS@im0bMr%SKFNMg+g0>Ja4}{OiK~bBblaYa2Z8l<YNLm_f!!)Qv1$GEHTV;c1D)YcgZ*oc$-~j=0B`iOJnv$vTt=YiNad|5EbSOlV4BU^#AL~fm3{6e=Mqc<1XrQk%;JclHu7J%AV^sig1Lma(`8hO8KBzf@=;Q;-iLm66g_e9U<%v!{s7(aq)i>bV!tkUYw0J~o0O5<w0$A*!#VuN7W)h0bOkyIlEValPG}J_9bi&W3z!((+HQ6Aeq#BUENq(9eC<-7~`GEZf@>L#49dra0Sz#WkLd@a?Ijtmv*CE5NX@Dgf_`ww**<xrdl>-~BL=SyP%%hKAqQ?SM6=Fy;2UzPtY=9*v2oJFe8JzvG6k*^^W|&D6XPK3wlL}ju3a@!_jPKzsCNxn`XDG-o*2zmv$2z=<*Bt2SDd1iu+UayfkZW$>qM#^+31`ACyn#?KbMi<vCku-?NXv^*?+GbF*+-G114|P*82KtS2bO1m0i%gW8W?7pI{0pVgWb4-b|eQ{VFC6@Y7TfLl%UE?WR>WdIU}>g6}*DU3bB3(%dQ%X34m0z6bGH}(}Ns7k(vUx2)c5|H?cSyx*`c<VSZj>iGLa-qk@!yECWqkfyS&sdj~MbN%B&iQRYW*PH#YrL(0rp^Ljq`peLlf4jSTxW?ICGk^+!h;JX^&(uQ&%ap(#YylODc`oU^V9ud~$;kO1`Ia7?XeG=;uda&c+R|jKT)B;tQ2UQ4L;DS_u72_zuAW;k<LDLK<<ru1D9#u;-h^Nq8PI6g>%@pufO7Kb)<T3)5mXON`VE)$uR}4B}{ix>zq7@i;)q+b8aA;Gd2+1S52q{2Pd0mi!k%^I+k%f_!k&Tg^k%N(wk&7EA;9=zD!vXji1q2y|gc(Id8O6jUBpIcoWn|?T<rx(e8I_b(R2kK9o2t&Jp{d2Ft;49Rr*FV$Xk^T2Vrs@{ZlTC%X=Tl5W6Nk~?*No@baFOeba7>Lb7%DM^z!!c_45x13<?ek2@MMg4~<}qWQ<~rj){$9j88~RVoU}WMvUo<8H|}(**T24dHFev1&oD^Ma3nhjAi8&jFpU4j0}v`j5Un4jCG9lj17#8jf_o<&5SLKt&DAq?Tm~ajGc^(U5wp~j6ICKjEsGZ{frYBCo)cAWSq=61<0JrIE|5UIwRu@#+i(>7#U|X&S9L(IFFHWKH~z$g^Y}g7#A}#E@52C$heGgIV0l=#+8h#7#UYHu3=ouxQ=l>BjX0fjf|TZ88<U-0g7y8+{U<_k#Ps(PR3n~yBYT|GVW#E2Nd7Wc!2RBBjX`P#>0$^M;MPX9%E!Y&Uk{6@g(CZ#?y>v7|$}EV`Mzfc!81eBI6~X^Di@AVZ6$Cjqy6;4aS>{w-_03Gu~mm%Xp9RKH~$%hm4Gm7#}k}VSLK?jPW_+3r1j|fdb(r<15D3jBgm<GQMMEe9!m+XwFB*PmG@#zc7Af{Koj5@dx8i#$SxT85#dDGX7=!$M~NS7$FTz28@kNO-#*9EljOUZA|S<9Za1}T}<6fJxsk!eN6pK6PPA4O=6nNG=+(AD$_Kk=}a@2W->9(Vw%k~hiNX;Jf`_f3z!x%En-^Cw1jCX(=w*zK>iA*l}xLcRx_<(TFb<^j%hv9TE-1b8<{pS0o}Tp37%TFFfndrV%)~WxSeSS(@rKvJ>6X(VmH$sCdR!?`<V7K9bjTS$aIM5Fw+sHqfCs)n2s}@U^>Zkis>}d879WFOy`)+GhJZ1$aIP6GSd~Nt4!CJt~1?Wy2*5l={D0Hrn^jx_n7W8Jz#ps^oZ#((-WqrOwX8}GreGX$@GfpHPaiWw@mMt-ZL?NU;;VnBNO8%CdSW9Uzol!ePjC0^n(eMj(#%zV*1VWhv_fVKc@do4a|+qP0Y>AFPK`GTbbLK+nGC<JDIzfyP12Kdzt%~K}Lb%qMvyJ^F-!J%#4$nr!XrrPGz3PJe|3jaR&2D=2^_MnddMw&Sjp*JfC?1^FroD%!`?qFfV0Z#>}{!c?I)IX2w;_tC`m@uVr4xyq<Xj^G4=P%$u3FFmGkv#=M<*2lGzmUCg_g_b~5e-p9P3`2h1lpy(my!^}sRk1`))KF)lC`6Tlx=F`lKXPD12pJP7He1Z8Q^CjlX%vYGNGGAl9&U}NJ@h0;v=BJFeneQ-nGu>sr$9$jp0rNv<a6)>-%=no33G-9tXUvSxnO^`+cnLP)D)TGm*UWF2-!i{re$V`Y`6JNGPe75+%wL$lGJj)c{LcJ?`6u%)X2##lf0+L=|6~5o+`!Vv(!|ot(!$cp!q~>r&eFls$<oEr&C<it%hJcv&oY5!BFiL}$t+V?rm{?90Y?3F7RDJYGg)S_%x0Ox0(Q?_mU%4mSr`|vK$H1G7RE&^i&>VitYuuvvW#Up%L<m2EUQ>nv#bHr^O)AMtYcZvvVmn8(?*s}ESp)juxw>v+{VJVon;3L<4%@cER4HZ_OR?_Vcf^EpXC6{L6$=-hgpuW9A!Dia-8J^%So0~ET>r>Go4{M%W{t8Jj(@^i!7H|F0))=xyo{l<vPm^mYXcMSZ=d0-eI{5ann7P`zY`M3*$qUM=XqwS)Q;wWqHQ(oaF_}OO{tGuUQ!1fUSgB_m<@y%unxGKCpab`NYEbndKbw7nZLqjNibF?<|ZzSbnnnV)@PThvhE|<3E=FEDfxUtWB)Vtc)$Jt*mXVjP0x)tc;zkU98=#J*>T~eXNZAtP@xnC$dgroy<Cgbt>yL*6FM>faFZpS*){J=djKNlJi&@=d&^{U|q<%h;=dR64s@x%UGKkm$R;5UCFwNbv5f6R>rlg>sZ&bZeZQWx`}l&>lRk9Q@65iW8KcWgLNnCF4o;3p*^gOds!Lxv4R-;Ss4$oG9F}QJj8mKmGKBG<55<|W30zv(kECMPqLn3J<ZB^hV?A#IabE=tQS}rFS1@@1;ylL)+?-6SsAafGG1rB!OD1(^%m=G);p|sS?{slXMMo>ko6JkW7a3EPgxnCu|8*g!TOT*73*u(H>_`2-?6@DeZ};F^&{&i*3YbrUs%7geq;U4`h)c+>o3;dAeY1K|HI1om-Qd(f7S*z#zwZaj7@CKY%Oezt!#{KZ0$gP2ipSXPPQ(#Znhq_Ube-|eQf<~6WAuQO=6qO#yEv-Dp1KZppxlqGuURb&0?F)HV3F^I@??zJsZfM$p*D*9vkC)Hb%V#Y>W%p7#FcIE@op~!p69ijd2;<a<&z0E7?}Dt!86f!?u=f9ou@g4KQsR**39lW@FsKwv~->8{2la9c(+<cCqbd+r!4Vmu(;0ezpT_j0b^kIK+0C?Fbv=QMO}jlbMdQF`i&M2^2jAblGXPGi+zs&as^bx(md<z;+SHX1v698A-tvwySUj*VwLu6hQ31!NzzKsO}a}-EFozKoua8@h%(VJvPSsY!BENAF@4SV|>i^gzYKYGq&e!FW6qPy<&UK#`uQqE!#V`_iP`)LLb>au`zyT`@;5>?Hk*7wjXRi*?zJ8X8XhTm+c?he>PA$X<%<;XKZ3;Y-VR{VQ*z`V{d2gVDDt_V*kU|&ECV_%ihNhbkivw2@W<k1_m}BAr=t9z`(=;#Ec9~%uHY!mCeG$%*=pIoB=EW(Tk)8MI5G{g-bvPD8$CW#lyz{224y4nh{Flqu|OJfi)Zx9(9b2Fli=q{SX2KF*LztQ50iXz{JAA#U~&lHjNPkITR$OF)~bJWMVNhVq-Y41L$c+M!E$h&_0kOm{`DWXaI5?8kqQioQ6l70s>4-Of08(m>47^IC!`e7#IYAkqtCcPJn|=j)RSdgN=bh4(J#lWH`mc0Fnd>?O(vvu;c|Z2Z+nY!NJDD#>D}o`FJ>ZIJhLZfCe&ffY=~H0L%oM2-F7@KgDy32V@}&1ag4cAVDUeI13Y#9MDiXSoA~F0iOU5EJeUXgm}OVs1m4BuogCG;0v+wK-G#sb@A|tz*LLCl#8%IO%#Bt;^Gm2NeVzD!7&L;`wQg%FMh!c3Sc>4II%Foya0*;uuDW3ATAOiH?;`K3CPJYaezgbSmfkD(EtpvH_{-?!0<*I6pjoG92^253K&?x0Aqma=K=ayM2zEq4F^OC2goyEuW@jIoXDVnPzCO3H#jJOoX@}j00000"
