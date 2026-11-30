import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18560_aux
namespace RP
abbrev qv:=Nat×Bool
abbrev q0:=List qv
def w3 (l:qv):qv:=(l.1,l.2.rec true false)
def w2 (v:Nat->Bool)(l:qv):Prop:=v l.1=l.2
def Hd (v:Nat->Bool)(c:q0):Prop:=∃l∈c,w2 v l
lemma qs (v:Nat->Bool)(l:qv):w2 v (w3 l)↔¬w2 v l:=by simp only[w2,w3];cases v l.1<;>cases l.2<;>decide
def q2 (v:Nat->Bool)(a:Nat->q0)(n:Nat):Prop:=∀i,i<n->Hd v (a i)
def w0:Nat:=0x8a14b431116b5a84294a4a92652949524c5420a8010c652108529882108f4a5295294a7ad4c4210e74108428cb34624328d15ad6f495054290e7b95262a4c528c96a544220e5239487316b5a10a518c4
def qz:Nat:=0xfe45f1534603d5b078da6563020b
def qx (t:Nat):Nat:=(w0.shiftRight (Nat.mul 5 t)).land 31
def qw (i:Nat):Nat:=(qz.shiftRight (Nat.mul 7 i)).land 127
def qh (b c a:Nat):Nat×Nat×Nat:=((a.land 1).beq 1).rec (((a.land 2).beq 0).rec (let t:=(a.shiftRight 2).land 127;let d:=qx t;(t,(a.shiftRight 9).land ((Nat.shiftLeft 1 d).sub 1),a.shiftRight (Nat.add 9 d))) (let t:=qw ((a.shiftRight 2).land 15);let d:=qx t;(t,(a.shiftRight 6).land ((Nat.shiftLeft 1 d).sub 1),a.shiftRight (Nat.add 6 d)))) (let d:=qx b;((a.land 2).beq 0).rec (((a.land 4).beq 0).rec ((b,(a.shiftRight 3).land ((Nat.shiftLeft 1 d).sub 1),a.shiftRight (Nat.add 3 d))) ((b,c.add (Nat.add 17 ((a.shiftRight 3).land 255)),a.shiftRight 11))) ((b,c.add (Nat.add 1 ((a.shiftRight 2).land 15)),a.shiftRight 6)))
def fN {α} (x:Nat)(k:Nat->α):α:=match x with|0=>k 0|n+1=>k (n+1)
lemma uP {α} (x:Nat)(k:Nat->α):fN x k=k x:=by cases x<;>rfl
def wI (b c w k:Nat):Nat×Nat×Nat:=k.rec (qh b c w) (λ _ s=>s.rec λ g s2=>s2.rec λ r a=>qh g r a)
def qg (k w:Nat):Nat:=(wI 128 0 w k).rec λ g s2=>s2.rec λ r _=>g.lor (r.shiftLeft 7)
def BD (a:Nat->Nat)(i:Nat):=fN (a (i.div 32)) (qg (i.mod 32))
def q3 (w k:Nat):Nat->Nat:=k.rec (λ b=>b) (λ _ ih b=>((b.land 1).beq 0).rec (((b.land 2).beq 0).rec (ih (b.shiftRight (Nat.add 2 w))) (ih (b.shiftRight 11))) (ih (b.shiftRight 5)))
def q8 (w b r:Nat):Nat:=r.rec b (λ _ x=>let e:=x.land 15;let fl:=e.blt 15;let f:Nat:=fl.rec ((x.shiftRight 4).land 255) e;let b1:Nat:=fl.rec (x.shiftRight 12) (x.shiftRight 4);f.rec b1 (λ c _=>q3 w c (b1.shiftRight w)))
def q9 (w m k:Nat):Nat->Nat->q0:=k.rec (λ _ _=>[]) (λ _ ih v b=>let x:Nat:=((b.land 1).beq 0).rec (((b.land 2).beq 0).rec ((b.shiftRight 2).land m) (v.add (Nat.add 17 ((b.shiftRight 2).land 511)))) (v.add (Nat.add 1 ((b.shiftRight 1).land 15)));let t:Nat:=((b.land 1).beq 0).rec (((b.land 2).beq 0).rec (b.shiftRight (Nat.add 2 w)) (b.shiftRight 11)) (b.shiftRight 5);(x.shiftRight 1,(x.land 1).beq 1)::ih x t)
def qq (b a:Nat):q0:=let e:=a.land 15;let fl:=e.blt 15;let f:Nat:=fl.rec ((a.shiftRight 4).land 255) e;let h:Nat:=fl.rec (a.shiftRight 12) (a.shiftRight 4);f.rec [] (λ c _=>let d:=(Nat.shiftLeft 1 b).sub 1;let g:=h.land d;(g.shiftRight 1,(g.land 1).beq 1)::q9 b d c g (h.shiftRight b))
def Eu (a B:Nat)(b:Nat->Nat)(d:Nat):q0:=fN (b (d.div B)) λ w=>qq a (q8 a w (d.mod B))
def qp (w n a:Nat):Nat×Nat:=let b:=w.sub 1;let m:=(Nat.shiftLeft 1 w).sub n;let v:=a.land ((Nat.shiftLeft 1 b).sub 1);(v.blt m).rec ((((v.shiftLeft 1).add ((a.shiftRight b).land 1)).sub m,a.shiftRight w)) ((v,a.shiftRight b))
def qj (w n b a:Nat):Nat×Nat:=((a.land 1).beq 1).rec (((a.land 2).beq 2).rec (((a.land 4).beq 0).rec (((n.sub 1).sub ((a.shiftRight 3).land 7),a.shiftRight 6)) ((b.add (Nat.add 2 ((a.shiftRight 3).land 7)),a.shiftRight 6))) ((b.add 1,a.shiftRight 2))) (qp w n (a.shiftRight 1))
def qr (a:Nat):Nat×Nat:=((a.land 1).beq 0).rec (((a.land 2).beq 0).rec (((a.shiftRight 2).land 255,a.shiftRight 10)) ((Nat.add 8 ((a.shiftRight 2).land 15),a.shiftRight 6))) (((a.shiftRight 1).land 7,a.shiftRight 4))
def B1 (a:Nat->q0)(c:Nat->Nat)(b:Nat->q0)(n i:Nat):q0:=fN i λ i=>(i.blt n).rec (fN (i.sub n) b) (fN (c i) a)
def Al (e:Nat->Bool)(m:Nat):Nat->Nat->Nat->Bool:=m.rec (λ _ _ _=>true) (λ _ ih b c w=>(qh b c w).rec λ s1 s2=>s2.rec λ r w2=>(e (s1.lor (r.shiftLeft 7))).rec false (ih s1 r w2))
def Cl (e:Nat->Bool)(f:Nat->Nat)(q:Nat):Bool:=q.rec true (λ k ih=>(fN (f k) λ w=>Al e 32 128 0 w).rec false ih)
def wA (a:Nat->Bool)(b:Nat->Nat)(n:Nat):Bool:=(fN (b (n.div 32)) λ w=>Al a (n.mod 32) 128 0 w).rec false (Cl a b (n.div 32))
lemma Ak (b c w k:Nat):wI b c w (k+1)=wI (qh b c w).1 (qh b c w).2.1 (qh b c w).2.2 k:=by induction k with|zero=>rfl|succ k ih=>simp only[wI] at ih ⊢;rw[ih]
lemma Dd {e:Nat->Bool}{m b c w:Nat}(h:Al e m b c w=true):∀k,k<m->e ((wI b c w k).1.lor ((wI b c w k).2.1.shiftLeft 7))=true:=by induction m generalizing b c w with|zero=>{intro _ hk;omega}|succ m ih=>{unfold Al at ih h;dsimp only at h;rcases hq:qh b c w with ⟨s1,r,w2⟩;rw[hq] at h;cases he:e (s1.lor (r.shiftLeft 7));{rw[he] at h;cases h};rw[he] at h;intro k hk;cases k with|zero=>simpa[wI,hq] using he|succ k=>{have hs:=Ak b c w k;rw[hq] at hs;simpa[hs] using ih h k (by omega)}}
lemma Ck {e:Nat->Bool}{f:Nat->Nat}{q:Nat}(h:Cl e f q=true):∀b,b<q->Al e 32 128 0 (f b)=true:=by induction q with|zero=>{intro _ hk;omega}|succ q ih=>{unfold Cl at ih h;dsimp only at h;rw[uP] at h;cases h1:Al e 32 128 0 (f q);{rw[h1] at h;cases h};rw[h1] at h;intro b hb;exact (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hb)).elim (ih h b) (λ eq=>eq▸h1)}
lemma qk {a:Nat->Bool}{b:Nat->Nat}{n:Nat}(h:wA a b n=true):∀i,i<n->a (BD b i)=true:=by simp only[wA,uP] at h;cases h1:Al a (n.mod 32) 128 0 (b (n.div 32));{rw[h1] at h;cases h};rw[h1] at h;intro i hi;simp only[BD,uP,qg];by_cases e:i.div 32<n.div 32;{exact Dd (Ck h _ e) _ (Nat.mod_lt i (by decide))};{have d:i.div 32=n.div 32:=(by change i/32=n/32;have:¬i/32<n/32:=e;omega);exact d▸Dd h1 _ (by change i%32<n%32;have:i/32=n/32:=d;omega)}
lemma EL {v:Nat->Bool}{b:Nat->q0}{g:Nat->Bool}{f:Nat->Nat}{e:Nat->q0}{n:Nat}(a:∀c,g c=true->Hd v (b c))(d:wA g f n=true):q2 v (B1 b (BD f) e n) n:=by intro i h;simp only[B1,uP];rw[Nat.blt_eq.mpr h];exact a _ (qk d i h)
def qG (e:Nat):=[0,0,1,1,2,2,3,3,4,4,5,5,6,7].getD e 0
def kZ (gi:Fin 4)(e:Nat):=(match gi.1 with|0=>[3,7,4,9,5,6,7,9,7,8,6,9,8,8]|1=>[8,9,4,9,5,6,7,9,7,8,6,9,8,8]|2=>[8,9,3,7,5,6,7,9,7,8,6,9,8,8]|_=>[8,9,3,7,4,9,7,9,7,8,6,9,8,8]).getD e 0
def yS (gi:Fin 4)(s e:Nat):=if s==0 then qG e else kZ gi e
def xX (gi:Fin 4)(x:Nat):=(match gi.1 with|0=>[136,528,96,641,386,580,292,281,208,42]|1=>[768,528,96,640,386,580,292,280,209,43]|2=>[768,136,96,642,384,580,292,282,209,41]|_=>[768,136,528,642,388,576,288,282,209,45]).getD x 0
def qR (gi:Fin 4)(x y:Nat):=(xX gi x).testBit y
def kG (gi:Fin 4)(x:Nat):List Nat:=(match gi.1 with|0=>[[3,7],[4,9],[5,6],[0,7,9],[1,7,8],[2,6,9],[2,5,8],[0,3,4,8],[4,6,7],[1,3,5]]|1=>[[8,9],[4,9],[5,6],[7,9],[1,7,8],[2,6,9],[2,5,8],[3,4,8],[0,4,6,7],[0,1,3,5]]|2=>[[8,9],[3,7],[5,6],[1,7,9],[7,8],[2,6,9],[2,5,8],[1,3,4,8],[0,4,6,7],[0,3,5]]|_=>[[8,9],[3,7],[4,9],[1,7,9],[2,7,8],[6,9],[5,8],[1,3,4,8],[0,4,6,7],[0,2,3,5]]).getD x []
def yN (gi:Fin 4)(a:Nat):=(match gi.1 with|0=>[28,49,56,67,74,88,134,162,194,263,270,291,298,533,593,773]|1=>[15,29,43,57,75,89,135,163,195,270,298,532,592,644,704,772]|2=>[23,29,51,57,83,89,133,161,193,268,290,296,534,594,644,774]|_=>[39,45,51,57,71,77,83,89,165,197,294,300,594,704,770,770]).getD a 0
def B8 (gi:Fin 4)(a:Nat):=((match gi.1 with|0=>0x50011411014011110444104051005410015050040440404014011400104401005005400050100150|1=>0x50010450004401041100401101044410054050050440504015011410104500541004450015100055|2=>0x50014440104110440114104401040410050050010440104011011410110500541005050015100115|_=>0x50004500044500041104104501041405011044110114101105010510101500541005050045100415).shiftRight (Nat.mul 20 a)).land 0xFFFFF
def B7 (gi:Fin 4)(a:Nat):=((match gi.1 with|0=>0xa00228220280222208882080a200a82002a0a008088080802802280020880200a00a8000a02002a0|1=>0xa00208a00088020822008022020888200a80a00a0880a0802a022820208a00a820088a002a2000aa|2=>0xa00288802082208802282088020808200a00a0020880208022022820220a00a8200a0a002a20022a|_=>0xa0008a00088a00082208208a0208280a02208822022820220a020a20202a00a8200a0a008a20082a).shiftRight (Nat.mul 20 a)).land 0xFFFFF
def BZ (gi:Fin 4)(x:Nat):=((match gi.1 with|0=>0x444051001014110410410101400444001014004010004040|1=>0x445051011014010410410101400444000014004010050000|2=>0x441051011014410410410101400044004014000404050000|_=>0x451051011014410400410001401044004401000404050000).shiftRight (Nat.mul 20 x)).land 0xFFFFF
def BY (gi:Fin 4)(x:Nat):=((match gi.1 with|0=>0x8880a2002028220820820202800888002028008020008080|1=>0x88a0a20220280208208202028008880000280080200a0000|2=>0x8820a20220288208208202028000880080280008080a0000|_=>0x8a20a20220288208008200028020880088020008080a0000).shiftRight (Nat.mul 20 x)).land 0xFFFFF
def wS (e:Nat):=(0x76554433221100.shiftRight (Nat.mul 4 e)).land 15
def wR (gi:Fin 4)(e:Nat):=((match gi.1 with|0=>0x88968797659473|1=>0x88968797659498|2=>0x88968797657398|_=>0x88968797947398).shiftRight (Nat.mul 4 e)).land 15
def vG (gi:Fin 4)(x:Nat):=((match gi.1 with|0=>0xa8d04652491182a046084088|1=>0xacd14612491182a006084300|2=>0xa4d14692491180a086022300|_=>0xb4d14692090184a0a1022300).shiftRight (Nat.mul 10 x)).land 1023
def zG (gi:Fin 4)(x y:Nat):=((match gi.1 with|0=>0xd82e098000ef0190000003400062c00440c00340054005800a00014000094000000240380c0000000400001480000001800000800000000800000000|1=>0xd82e09c400ef0190001003400062c00000c00340054005800a00014000094000000240380c0000000000001480000001800000800000200000000000|2=>0xd82e004400ef0190001003400062c09800c00340054005800a00014000094000000000380c0000009000001480000000006000040000200000000000|_=>0xd82f504400ef0190001003400062c09800c00340000005800a00000000094000005000380c000000900a000004000000006000040000200000000000).shiftRight (Nat.mul 5 ((Nat.mul 10 x).add y))).land 15
def qd (gi:Fin 4)(x y:Nat):Nat->Nat×Nat
| 0=>(0,0)
| i+1=>if qG i==x&&kZ gi i==y then (i,0) else if kZ gi i==x&&qG i==y then (i,1) else qd gi x y i
def w4 (gi:Fin 4)(x y:Nat):=qd gi x y 14
def kJ (I x:Nat):=I.testBit x
def kF (k I x:Nat):=if kJ I x then 1 else 2+k
def zT (gi:Fin 4)(I x:Nat):List Nat:=(kG gi x).filter (kJ I)
def AX (gi:Fin 4)(I x:Nat):List Nat:=(kG gi x).filter (λ y=>!(kJ I y))
def yV (m:Nat):=(m&&&1)+((m>>>1)&&&1)+((m>>>2)&&&1)
def wD (s:Nat):=(s / 5,s %5)
def kL (x j:Nat):Nat:=x*5+j
def kE (x j c:Nat):Nat:=50+(x*5+j)*10+c
def kB (x j c:Nat):Nat:=550+(x*5+j)*10+c
def kV (t x:Nat):Nat:=1050+t*10+x
def vN (x y:Nat):Nat:=1080+(min x y)*10+(max x y)
def AE (t x y:Nat):Nat:=1180+(t*10+x)*10+y
def BE (t x:Nat):Nat:=1480+t*10+x
def vY (x:Nat):Nat:=1500+x
def yP (t x j:Nat):Nat:=1510+(t*10+x)*5+j
def kQ (s e x:Nat):Nat:=1660+(s*14+e)*10+x
def uC (s e x j:Nat):Nat:=1940+((s*14+e)*10+x)*5+j
def uW (x j:Nat):Nat:=3340+x*5+j
def xP (x j:Nat):Nat:=3390+x*5+j
def zZ (b a:Nat):Nat:=3440+b*14+a
def Aa (b a:Nat):Nat:=3636+b*14+a
def uR (b a:Nat):Nat:=3832+(min b a)*14+(max b a)
def uF (b a:Nat):Nat:=4028+b*14+a
def uY (e x j:Nat):Nat:=4224+(e*10+x)*5+j
def Dv (e:Nat):Nat:=4924+e
def zW (e b a:Nat):Nat:=4938+(e*5+b)*5+a
def AH (e x j:Nat):Nat:=5288+(e*10+x)*5+j
def yQ (e x j:Nat):Nat:=5988+(e*10+x)*5+j
def AB (e:Nat):Nat:=6688+e
def xI (e z:Nat):Nat:=6716+e*10+z
def zY (e z l:Nat):Nat:=6856+(e*10+z)*5+l
def AF (a b:Nat):Nat:=7742+a*14+b
def AG (x a j:Nat):Nat:=7998+(x*16+a)*5+j
def wO (a l:Nat):Nat:=8798+a*5+l
def vJ (a b:Nat):Nat:=9118+a*14+b
def AC (a z l:Nat):Nat:=10014+(a*10+z)*5+l
def zV (x j y l:Nat):Nat:=11230+((x*5+j)*10+y)*5+l
def zX (x j y l:Nat):Nat:=13730+((x*5+j)*10+y)*5+l
def AD (i y a l:Nat):Nat:=16230+((i*10+y)*3+a)*5+l
def uE (k a x:Nat):q0:=(if 0<k&&a.testBit 0 then [(kV 0 x,true)] else [])++(if 1<k&&a.testBit 1 then [(kV 1 x,true)] else [])++(if 2<k&&a.testBit 2 then [(kV 2 x,true)] else [])
def wV (k I u v a b:Nat)(f:Nat->Nat->qv):q0:=(if u != a&&u != b then (List.range (kF k I u)).map (f u) else [])++(if v != a&&v != b then (List.range (kF k I v)).map (f v) else [])
def zK (b:List Nat)(a:Nat):=let v:=b.getD a 0;(v&&&15,(v>>>4)&&&15,(v>>>8)&&&15)
abbrev ug:=zK
def zJ (gi:Fin 4)(b:List Nat)(a:Nat):=a<b.length&&let t:=zK b a;t.1<14&&t.2.1<10&&t.2.2<10&&!qR gi t.2.1 t.2.2
def xA (gi:Fin 4)(d b:List Nat)(a:Nat):=a<b.length&&let c:=ug b a;zJ gi d c.1&&c.2.1<14&&c.2.2<10
def vE (b:List Nat)(a:Nat):=let v:=b.getD a 0;(v&&&15,(v>>>4)&&&16383,(v>>>18)&&&1023)
def Af (b:List Nat)(a:Nat):=a<b.length&&a<6&&let u:=vE b a;u.1<14&&u.2.1.testBit u.1
namespace R1
abbrev P (x:Nat):qv:=(x,true)
abbrev M (x:Nat):qv:=(x,false)
abbrev G (k I:Nat)(s:Nat×Nat):Bool:=s.1<10&&s.2<kF k I s.1
abbrev C a b:=[M a,P b]
abbrev W a b:=[M a,M b]
abbrev K a b c:=[M a,M b,P c]
abbrev p2 a b c:=[M a,P b,P c]
abbrev L:=wD
abbrev N:=List.range
abbrev B:=kJ
abbrev D:=kF
abbrev F:=kL
abbrev E:=kB
abbrev O:=zK
abbrev R:=kE
abbrev S:=kV
abbrev V:=zT
abbrev U:=kZ
abbrev A:=qG
abbrev H:=uR
abbrev Q:=uC
abbrev T:=ug
abbrev X:=kG
abbrev J:=kQ
abbrev z3:=uY
abbrev z4:=zJ
abbrev z5:=vN
abbrev z6:=yQ
abbrev z9:=wV
abbrev za:=xI
abbrev zb:=Dv
abbrev zc:=xA
abbrev zd:=zW
abbrev ze:=AD
abbrev zf:=uW
abbrev zg:=AX
abbrev zh:=yN
end R1
section B0
open R1
variable (gi:Fin 4)
def AI (k I g r:Nat):q0:=let c n m:=(r>>>n)&&&m;let e:=L (r&&&63);let f:=e.1;let h:=e.2;let o:=L (c 3 63);let p:=o.1;let q:=o.2;let s:=D k I;let u:=r&&&15;let v:=r&&&7;let w:=c 6 15;let z:=c 4 15;let Y:=c 3 15;match g with| 4=>M (F u (2+(c 4 7)))::uE k (c 7 7) u| 7=>K (S v Y) (S v (c 7 15)) (z5 Y (c 7 15))| 11=>[M (z5 u z),M (F u (c 11 7)),P (R u (c 8 7) z),P (R u (c 11 7) z)]++(N k).map (λ t=>P (AE t u z))| 12=>(N (s u)).map (λ j=>P (AG u z j))| 15=>C (S u 9) (S (u+1) 9)| 16=>let b:=(c 4 1)==1;[(S u 9,b),(S (u+1) 9,b),P (BE u 9)]| 17=>K (BE v (Y+1)) (S v Y) (S (v+1) Y)| 18=>let b:=(c 7 1)==1;[M (BE v (Y+1)),(S v Y,b),(S (v+1) Y,b),P (BE v Y)]| 21=>M (vY u)::M (F u (1+(c 4 7)))::uE k (c 7 7) u| 24=>M (S v p)::P (vY p)::((N (s p)).filter (λ j=>j != q)).map (λ j=>P (yP v p j))| 26=>[M (F f h),M (R f h w),M (E f h w),P (vY w)]| 27=>M (F f h)::M (R f h w)::P (E f h w)::(N (s w)).map (λ l=>P (zV f h w l))| 30=>M (F f h)::M (E f h w)::P (R f h w)::(N (s w)).map (λ l=>P (zX f h w l))| _=>[]
def zB (k I g r:Nat):q0:=let f n m:=(r>>>n)&&&m;let h:=L (r&&&63);let m:=h.1;let n:=h.2;let o:=L (f 6 63);let p:=o.1;let t:=o.2;let u:=L (f 5 63);let v:=u.1;let w:=u.2;let z:=r&&&15;let Y:=f 4 15;let Z:=f 1 15;match g with| 36=>[M (F z (f 8 7)),M (F z (f 11 7)),M (E z (f 8 7) Y),M (E z (f 11 7) Y)]| 38=>M (E z 0 Y)::(N (D k I (((X gi) z).getD (f 8 3) 0))).map (λ l=>P (ze z Y (f 8 3) l))| 41=>K (J 0 z Y) (J 1 z Y) (vY Y)| 43=>let s:=r&&&1;let x:=f 5 15;M (J s Z x)::P (J (1-s) Z x)::(N (D k I x)).map (λ j=>P (Q s Z x j))| 44=>W (Q (r&&&1) Z (f 5 15) (f 9 7)) (Q (r&&&1) Z (f 5 15) (f 12 7))| 48=>let s:=r&&&1;let y:=f 11 15;let b:=(f 16 1)==1;[M (Q s Z v w),((if ((f 15 1)==1) then E v w y else R v w y),b),((J (if ((f 15 1)==1) then 1-s else s) Z y),!b)]| 53=>let e:=f 13 15;K (zV m n p t) (Q (f 12 1) e p t) (Q (f 12 1) e m n)| 54=>let e:=f 13 15;K (zX m n p t) (Q (f 12 1) e p t) (Q (1-(f 12 1)) e m n)| 61=>[M (H z Y),P (zZ z Y),P (Aa z Y)]| 62=>let q:=L (f 8 63);[M (Q (f 14 1) z q.1 q.2),M (Q (f 15 1) Y q.1 q.2),((if (f 14 1)==(f 15 1) then zZ z Y else Aa z Y),true)]| _=>[]
def zA (k I _m g r:Nat):q0:=let c n m:=(r>>>n)&&&m;let d:=L (c 4 63);let f:=d.1;let h:=d.2;let i:=r&&&15;let j:=c 4 15;match g with| 66=>[P (H i j),P (uF i j),P (uF j i)]| 68=>K (uF i j) (uF j (c 8 15)) (uF i (c 8 15))| 71=>K (z3 i f h) (Q (c 10 1) (c 11 15) f h) (uF i (c 11 15))| 81=>M (zb i)::(N (D k I (A i))).flatMap λ b=>(N (D k I ((U gi) i))).map λ e=>P (zd i b e)| 82=>P (AB i)::(N 10).map (λ z=>P (za i z))| 84=>[M (H i j),M (AB i),P (AB j)]| 85=>let z:=c 8 15;[M (H i j),M (za i z),P (za j z)]| 87=>p2 (zY i f h) (E f h (A i)) (E f h ((U gi) i))| 88=>M (za i j)::P (zb i)::(N (D k I j)).map (λ l=>P (zY i j l))| _=>[]
def wQ (k I:Nat)(t0 c0 x1:List Nat)(g r:Nat):q0:=let f n m:=(r>>>n)&&&m;let h:=D k I;let m:=z9 k I;let n:=O t0;let o:=T c0;let q:=r&&&15;let u:=r&&&63;let v:=f 4 15;let w:=f 6 15;match g with| 97=>let a:=(f 4 1)==1;let t:=n q;K (J 0 t.1 (if a then t.2.2 else t.2.1)) (J 1 t.1 (if a then t.2.1 else t.2.2)) (AF q t.1)| 98=>let t:=n q;[M (AF q v),M (AB v),P (zb t.1)]++m (A t.1) ((U gi) t.1) t.2.1 t.2.2 (λ z l=>P (z6 v z l))| 101=>let c:=o u;let a:=c.2.1;let b:=c.2.2;let t:=n c.1;[M (AF c.1 a),M (za a b)]++m (A t.1) ((U gi) t.1) t.2.1 t.2.2 (λ z l=>P (z6 a z l))++[P (zb t.1)]++(if b != t.2.1&&b != t.2.2 then [P (vY b)] else [])++(N (h b)).flatMap (λ l=>[P (wO u l),P (AH a b l)])++((N 14).filter (λ e=>e != a)).map (λ e=>P (vJ u e))| 106=>p2 (vJ u w) (J 0 w (o u).2.2) (J 1 w (o u).2.2)| 108=>let a:=r&&&7;let um:=vE x1 a;let am:=um.2.1;let cm:=um.2.2;P (zb um.1)::((N 14).filter (λ e=>am.testBit e)).flatMap (λ e=>P (AB e)::((N 10).filter (λ z=>!(cm.testBit z))).map (λ z=>P (za e z)))++((N 10).filter (λ z=>cm.testBit z)).flatMap (λ z=>(N (h z)).flatMap (λ l=>P (zf z l)::P (AC a z l)::((N 10).filter (λ y=>cm.testBit y)).map (λ y=>P (E z l y))))| 110=>let a:=r&&&7;let am:=(vE x1 a).2.1;let s:=L (f 3 63);M (AC a s.1 s.2)::((N 14).filter (λ e=>!(am.testBit e))).flatMap (λ e=>[P (Q 0 e s.1 s.2),P (Q 1 e s.1 s.2)])| 126=>M (z5 q v)::(N (h q)).map (λ j=>P (R q j v))++(N (h v)).map (λ l=>P (R v l q))| 127=>let p:=f 4 3;let a:=if p==2 then 1 else 0;let b:=if p==0 then 1 else 2;let y1:=f 6 15;let y2:=f 10 15;let j:=f 14 7;[P (vY q),M (S a q),M (S b q),M (S a y1),P (S b y1),M (S b y2),P (S a y2),M (F q j),P (yP a q j),P (yP b q j)]++(if 2<k then [P (F q 4)] else [])| _=>[]
def BF (k I b:Nat)(c d e:List Nat)(a:Nat):q0:=let f:=a&&&127;let r:=a>>>7;if f<64 then if f<32 then AI k I f r else zB gi k I f r else if f<96 then zA gi k I b f r else wQ gi k I c d e f r
def zE (k I g r:Nat):Bool:=let e n m:=(r>>>n)&&&m;let f:=L (r&&&63);let h:=f.1;let o:=L (e 3 63);let p:=o.1;let q:=D k I;let s:=G k I;let u:=B I;let v:=r&&&15;let w:=r&&&7;let z:=e 6 15;let N:=e 4 15;let Y:=e 3 15;match g with| 4=>v<10&&!u v&&(e 4 7) < k&&(e 7 7)<(1<<<k)&&yV (e 7 7)==k-(e 4 7)| 7=>w < k&&Y < (e 7 15)&&(e 7 15)<10| 11=>v<10&&!u v&&N<10&&N != v&&(e 8 7) < (e 11 7)&&(e 11 7) < q v| 12=>v<10&&N<16&&!(((zh gi) N).testBit v)&&(((zh gi) N)&&&(xX gi) v) != 0| 15=>v+1 < k| 16=>v+1 < k| 17=>w+1 < k&&Y<9| 18=>w+1 < k&&0 < Y&&Y<9| 21=>v<10&&!u v&&(e 4 7) < k&&(e 7 7)<(1<<<k)&&yV (e 7 7)==k-(e 4 7)| 24=>w < k&&p<10&&!u p&&o.2 < q p| 26=>s f&&z<10&&z != h| 27=>s f&&z<10&&z != h&&!u z| 30=>s f&&z<10&&z != h&&!u z| _=>false
def zD (k I m g r:Nat):Bool:=let b n m:=(r>>>n)&&&m;let c:=L (r&&&63);let f:=c.1;let l:=L (b 6 63);let n:=l.1;let o:=L (b 5 63);let p:=D k I;let s:=G k I;let t:=B I;let u:=r&&&15;let v:=b 4 15;let z:=b 1 15;match g with| 36=>u<10&&!t u&&v<10&&t v&&(b 8 7) < (b 11 7)&&(b 11 7) < p u| 38=>m==1&&u<10&&t u&&v<10&&!t v&&!(qR gi) u v&&(b 8 3)<3&&(b 8 3)<((X gi) u).length| 41=>u<14&&v<10| 43=>z<14&&(b 5 15)<10| 44=>z<14&&(b 5 15)<10&&(b 9 7) < (b 12 7)&&(b 12 7) < p (b 5 15)| 48=>z<14&&s o&&(b 11 15)<10| 53=>s c&&n<10&&n != f&&!t n&&l.2 < p n&&(b 13 15)<14| 54=>s c&&n<10&&n != f&&!t n&&l.2 < p n&&(b 13 15)<14| 61=>u < v&&v<14| 62=>u < v&&v<14&&s (L (b 8 63))| _=>false
def zC (_gi:Fin 4)(k I m g r:Nat):Bool:=let b n m:=(r>>>n)&&&m;let c:=L (b 4 63);let f:=G k I;let h:=r&&&15;let i:=b 4 15;match g with| 66=>h < i&&i<14| 68=>let e:=b 8 15;h<14&&i<14&&e<14&&h != i&&i != e&&h != e| 71=>h<14&&f c&&(b 11 15)<14&&(b 11 15) != h| 81=>h<14| 82=>m>0&&h<14| 84=>m>0&&h<14&&i<14&&h != i| 85=>m>0&&h<14&&i<14&&h != i&&(b 8 15)<10| 87=>m>0&&h<14&&f c| 88=>m>0&&h<14&&i<10| _=>false
def wT (k I m _q:Nat)(t0 c0 x0:List Nat)(g r:Nat):Bool:=let b n m:=(r>>>n)&&&m;let c:=D k I;let d:=B I;let e:=(zc gi) t0 c0;let h:=(z4 gi) t0;let j:=r&&&15;let n:=b 4 15;let o:=r&&&63;let u:=b 6 15;match g with| 97=>m>0&&h j| 98=>m>0&&h j&&n<14| 101=>m>0&&e o| 106=>m>0&&e o&&u<14&&u != (T c0 o).2.1| 108=>m==1&&Af x0 (r&&&7)| 110=>m==1&&Af x0 (r&&&7)&&G k I (L (b 3 63))| 126=>j < n&&n<10&&!d j&&!d n| 127=>j<10&&!d j&&let p:=b 4 3;((p==0&&1<k)||(0<p&&p<3&&2<k))&&(b 6 15)<10&&(b 10 15)<10&&(b 14 7)<c j| _=>false
end B0
def ur (gi:Fin 4)(k I a c:Nat)(d e f:List Nat)(b:Nat):Bool:=let g:=b.land 127;let r:=b.shiftRight 7;(g.blt 64).rec ((g.blt 96).rec (wT gi k I a c d e f g r) (zC gi k I a g r)) ((g.blt 32).rec (zD gi k I a g r) (zE gi k I g r))
abbrev wP:=BF
abbrev AJ:=ur
def ut:Nat:=0x55555
def us:Nat:=0xAAAAA
def zH:Nat:=0xFFFFF
abbrev CC:=List (Nat×List Nat)
abbrev CI:=List (Nat×Nat×Nat)
def tB (x i:Nat):Bool:=((x.shiftRight i).land 1).beq 1
def BM (p:Bool):Nat:=p.rec 0 1
def kk (k I x:Nat):Nat:=(tB I x).rec (Nat.add 2 k) 1
def xc (m n:Nat):Nat->Nat:=n.rec (λ a=>a) (λ i ih a=>ih ((tB m i).rec a (a.lor (Nat.shiftLeft 1 (Nat.mul 2 i)))))
def ue (m:Nat):Nat:=xc m 10 0
def qI (m:Nat):Nat:=(ue m).shiftLeft 1
def xS (b:Nat):Nat:=((b.land ut).shiftLeft 1).lor ((b.shiftRight 1).land ut)
def kY (a v:Nat):Nat:=(a.shiftRight (Nat.mul 2 v)).land zH
def un (a u v:Nat):Bool:=(((kY a u).land (xS (kY a v))).beq 0).rec true false
def gB (a b v:Nat)(p:Bool):Bool:=(v.blt 1940).rec (tB b ((Nat.mul 2 (v.sub 1940)).add (BM p))) (tB a ((Nat.mul 2 v).add (BM p)))
def AP (a b v:Nat)(p:Bool):Nat×Nat:=(v.blt 1940).rec (a,b.lor (Nat.shiftLeft 1 ((Nat.mul 2 (v.sub 1940)).add (BM p)))) (a.lor (Nat.shiftLeft 1 ((Nat.mul 2 v).add (BM p))),b)
def xB (a v m:Nat):Option Nat:=(((kY a v).land (xS m)).beq 0).rec none (some (a.lor (m.shiftLeft (Nat.mul 2 v))))
structure OC where
  gi:Fin 4
  k:Nat
  I:Nat
  m:Nat
  t:List Nat
  c:List Nat
  x:List Nat
  ie:Nat
  io:Nat
def ua (gi:Fin 4)(k I m:Nat)(t c x:List Nat):OC:=fN (ue I) λ ie=>fN (qI I) λ io=>⟨gi,k,I,m,t,c,x,ie,io⟩
def kH (u:Nat):Nat:=Nat.shiftLeft 1 (u.div 10)
def CY (v:Nat):Nat:=(v.blt 1080).rec ((v.blt 1940).rec 0 ((v.blt 1660).rec (Nat.shiftLeft 1 (v.div 10)) 0)) ((v.blt 50).rec (Nat.shiftLeft 1 (v.div 10)) 0)
def bM (u v:Nat):Nat:=(kH u).lor (kH v)
def BQ {α}(xs ys:List α):List α:=xs.rec ys (λ h _ ih=>h::ih)
def CO (m:Nat)(cs:CC):Bool:=cs.rec false (λ c _ ih=>c.rec λ cm _=>((cm.land m).beq m).rec ih true)
def xo (mu mv muv u v:Nat)(cs:CC):Nat->List Nat->CC->CC:=cs.rec (λ M B R=>let b1:List Nat:=((M.land mu).beq 0).rec B (u::B);let b2:List Nat:=((M.land mv).beq 0).rec b1 (v::b1);(M.lor muv,b2)::R) (λ c _ ih M B R=>c.rec λ cm cb=>((cm.land muv).beq 0).rec (ih (M.lor cm) (BQ cb B) R) (ih M B (c::R)))
def qH (cs:CC)(em u v:Nat):CC×Nat:=let mu:=kH u;let mv:=kH v;let m:=mu.lor mv;(CO m cs).rec (xo mu mv m u v cs 0 [] [],em.lor m) (cs,em)
def C0 (u v:Nat)(ps:CI):Bool:=ps.rec false (λ p _ ih=>p.rec λ pu p2=>(pu.beq u).rec ih ((p2.1.beq v).rec ih true))
def yM (ps:CI)(im u v:Nat):CI×Nat:=let m:=bM u v;((C0 u v ps).rec ((u,v,m)::ps) ps,im.lor m)
structure St where
  a:Nat
  b:Nat
  e:CC
  em:Nat
  i:CI
  im:Nat
  d:Nat
def Am (a:Nat)(bs:List Nat):Nat->Nat:=bs.rec (λ c=>c) (λ u _ ih c=>ih (c.lor (kY a u)))
def A5 (uA a:Nat)(bs:List Nat):Nat->Nat:=bs.rec (λ c=>c) (λ u _ ih c=>ih (((kY a u).beq uA).rec (c.lor (uA.shiftLeft (Nat.mul 2 u))) c))
def Ah (cs:CC):Nat->Nat->Nat->Option (Nat×Nat):=cs.rec (λ a _ n=>some (a,n)) (λ c _ ih a d n=>c.rec λ cm bs=>((d.land cm).beq 0).rec (let u:=Am a bs 0;((u.land (xS u)).beq 0).rec none (let t:=A5 u a bs 0;(t.beq 0).rec (ih (a.lor t) d (n.lor cm)) (ih a d n))) (ih a d n))
def Ag (ps:CI):Nat->Nat->Nat->Option (Nat×Nat):=ps.rec (λ a _ n=>some (a,n)) (λ p _ ih a d n=>p.rec λ u p2=>p2.rec λ v m=>((d.land m).beq 0).rec (let b1:=kY a u;let b2:=kY a v;let p1:=b1.land us;let n2:=b2.land ut;((p1.land (n2.shiftLeft 1)).beq 0).rec none (let c2:Bool:=((p1.land b2).beq p1).rec true false;let c1:Bool:=((n2.land b1).beq n2).rec true false;c1.rec (c2.rec (ih a d n) (ih (a.lor (p1.shiftLeft (Nat.mul 2 v))) d (n.lor (kH v)))) (c2.rec (ih (a.lor (n2.shiftLeft (Nat.mul 2 u))) d (n.lor (kH u))) (ih (a.lor ((p1.shiftLeft (Nat.mul 2 v)).lor (n2.shiftLeft (Nat.mul 2 u)))) d ((n.lor (kH u)).lor (kH v)))))) (ih a d n))
def Ai (cs:CC)(em:Nat)(ps:CI)(im f:Nat):Nat->Nat->Option Nat:=f.rec (λ a _=>some a) (λ _ ih a d=>let dE:=d.land em;(((dE.beq 0).rec (Ah cs a dE 0) (some (a,0))):Option (Nat×Nat)).rec none (λ p1=>p1.rec λ a1 n1=>let dI:=(d.lor n1).land im;(dI.beq 0).rec ((Ag ps a1 dI 0).rec none (λ p2=>p2.rec λ a2 n2=>(n2.beq 0).rec (ih a2 n2) (some a2))) (some a1)))
def kT (st:St):Option St:=let ⟨a,b,e,em,i,im,d⟩:=st;((d.land (em.lor im)).beq 0).rec ((Ai e em i im 10 a d).rec none (λ a'=>some ⟨a',b,e,em,i,im,0⟩)) (some ⟨a,b,e,em,i,im,0⟩)
def wv (a x y n:Nat):Bool:=n.rec false (λ j ih=>(tB a ((Nat.mul 2 (kE x j y)).add 1)).rec ih true)
def xl (a b e z n:Nat):Bool:=n.rec false (λ u ih=>(((u.beq z).rec true false:Bool).rec false (gB a b (xI e u) true):Bool).rec ih true)
def yA (a b u v:Nat):Bool:=(((u.blt 14).rec false (v.blt 14):Bool).rec false ((u.beq v).rec true false):Bool).rec false ((gB a b (uF u v) true).rec (gB a b (uF v u) true) true)
def zn (a b u v:Nat):Bool:=(((u.blt 14).rec false (v.blt 14):Bool).rec false ((u.beq v).rec true false):Bool).rec false ((gB a b (uR u v) true).rec (gB a b (uF v u) true) true)
def vV (C:OC)(a b e x j:Nat):Bool:=(gB a b (uY e x j) false).rec ((((e.blt 14).rec false (x.blt 10):Bool).rec false (j.blt (kk C.k C.I x)):Bool).rec false (((tB a (Nat.mul 2 (kL x j))).rec (gB a b (uC 0 e x j) true) true:Bool).rec (gB a b (uC 1 e x j) true) true)) true
def yC (C:OC)(a b x j:Nat):Bool:=(gB a b (uW x j) false).rec (((x.blt 10).rec false (j.blt (kk C.k C.I x)):Bool).rec false ((tB a (Nat.mul 2 (kL x j))).rec (((((kY a (kB x j 0)).land us).land (C.io.xor (C.io.land (Nat.shiftLeft 1 ((Nat.mul 2 x).add 1))))).beq 0).rec true false) true)) true
def yE (C:OC)(a b x j:Nat):Bool:=(gB a b (xP x j) false).rec (((x.blt 10).rec false (j.blt (kk C.k C.I x)):Bool).rec false ((tB a (Nat.mul 2 (kL x j))).rec ((((kY a (kB x j 0)).land us).beq 0).rec true false) true)) true
def Ay (C:OC)(a b vr:Nat):Bool:=(vr.blt 50).rec ((vr.blt 550).rec (let i:=vr.sub 550;let s:=i.div 10;let y:=i.mod 10;let x:=s.div 5;let j:=s.mod 5;(((x.blt 10).rec false (j.blt (kk C.k C.I x)):Bool).rec false (y.blt 10):Bool).rec false (((tB a (Nat.mul 2 (kL x j))).rec (gB a b (xP x j) true) true:Bool).rec (((tB C.I y).rec false ((x.beq y).rec true false):Bool).rec false (((gB a b (uW x j) true).rec (((((kY a (kB x j 0)).land us).land (us.xor (Nat.shiftLeft 1 ((Nat.mul 2 y).add 1)))).beq 0).rec true false) true:Bool).rec (un a (kE x j 0) (kB y 0 0)) true)) true)) (let i:=vr.sub 50;let s:=i.div 10;let y:=i.mod 10;let x:=s.div 5;let j:=s.mod 5;(((x.blt 10).rec false (j.blt (kk C.k C.I x)):Bool).rec false (y.blt 10):Bool).rec false ((tB a (Nat.mul 2 (kL x j))).rec (tB a (Nat.mul 2 (vN x y))) true))) (let x:=vr.div 5;let j:=vr.mod 5;((x.blt 10).rec false (j.blt (kk C.k C.I x)):Bool).rec false (((((j.beq 0).rec true false:Bool).rec false (tB a (Nat.mul 2 (kL x (j.sub 1)))):Bool).rec (tB a (Nat.mul 2 (kE x j x))) true:Bool).rec (((j.beq (Nat.add 1 C.k)).rec false ((tB C.I x).rec true false):Bool).rec false (tB a ((Nat.mul 2 (vY x)).add 1))) true))
def Ax (C:OC)(a b vr:Nat):Bool:=(vr.blt 1940).rec (let i:=vr.sub 1940;let se:=i.div 50;let r:=i.mod 50;let x:=r.div 5;let j:=r.mod 5;let s:=se.div 14;let e:=se.mod 14;((((s.blt 2).rec false (e.blt 14):Bool).rec false (x.blt 10):Bool).rec false (j.blt (kk C.k C.I x)):Bool).rec false (((((((tB a (Nat.mul 2 (kL x j))).rec (tB a (Nat.mul 2 (kQ s e x))) true:Bool).rec (tB a ((Nat.mul 2 (kQ (Nat.sub 1 s) e x)).add 1)) true:Bool).rec (gB a b (uW x j) true) true:Bool).rec (gB a b (uY e x j) true) true:Bool).rec (un a (kE x j 0) (kQ s e 0)) true:Bool).rec (un a (kB x j 0) (kQ (Nat.sub 1 s) e 0)) true)) ((vr.blt 1180).rec ((vr.blt 1480).rec ((vr.blt 1500).rec ((vr.blt 1510).rec ((vr.blt 1660).rec false (let i:=vr.sub 1510;let t:=i.div 50;let r:=i.mod 50;let x:=r.div 5;let j:=r.mod 5;((((t.blt C.k).rec false (x.blt 10):Bool).rec false ((tB C.I x).rec true false):Bool).rec false (j.blt (kk C.k C.I x)):Bool).rec false ((tB a (Nat.mul 2 (kL x j))).rec (((((kY a (kV t 0)).land us).land (((kY a (kE x j 0)).land ut).shiftLeft 1)).beq 0).rec true false) true))) (let x:=vr.sub 1500;(((x.blt 10).rec false ((tB C.I x).rec true false):Bool).rec false ((Nat.add 1 C.k).blt 5):Bool).rec false (tB a ((Nat.mul 2 (kL x (Nat.add 1 C.k))).add 1)))) false) (let i:=vr.sub 1180;let t:=i.div 100;let r:=i.mod 100;let x:=r.div 10;let y:=r.mod 10;((((t.blt C.k).rec false (x.blt 10):Bool).rec false (y.blt 10):Bool).rec false ((x.beq y).rec true false):Bool).rec false ((tB a (Nat.mul 2 (kV t x))).rec (tB a ((Nat.mul 2 (kV t y)).add 1)) true))) false)
def Aw (C:OC)(a b vr:Nat):Bool:=(vr.blt 3390).rec ((vr.blt 3440).rec ((vr.blt 3636).rec ((vr.blt 3832).rec ((vr.blt 4028).rec ((vr.blt 4224).rec ((vr.blt 4924).rec ((vr.blt 4938).rec ((vr.blt 5288).rec ((vr.blt 5988).rec (let i:=vr.sub 5988;let e:=i.div 50;let r:=i.mod 50;let x:=r.div 5;let j:=r.mod 5;(((e.blt 14).rec false (x.blt 10):Bool).rec false (j.blt (kk C.k C.I x)):Bool).rec false ((vV C a b e x j).rec (yE C a b x j) true)) (let i:=vr.sub 5288;let e:=i.div 50;let r:=i.mod 50;let x:=r.div 5;let j:=r.mod 5;(((e.blt 14).rec false (x.blt 10):Bool).rec false (j.blt (kk C.k C.I x)):Bool).rec false ((vV C a b e x j).rec (yC C a b x j) true))) (let i:=vr.sub 4938;let e:=i.div 25;let r:=i.mod 25;let p:=r.div 5;let q:=r.mod 5;let u:=wS e;let w:=wR C.gi e;(((e.blt 14).rec false (p.blt (kk C.k C.I u)):Bool).rec false (q.blt (kk C.k C.I w)):Bool).rec false ((((((tB a (Nat.mul 2 (kL u p))).rec (tB a (Nat.mul 2 (kL w q))) true:Bool).rec (gB a b (uC 0 e u p) true) true:Bool).rec (gB a b (uC 1 e w q) true) true:Bool).rec (un a (kE u p 0) (kB w q 0)) true:Bool).rec (un a (kE w q 0) (kB u p 0)) true))) false) (let i:=vr.sub 4224;let e:=i.div 50;let r:=i.mod 50;vV C a b e (r.div 5) (r.mod 5))) (let i:=vr.sub 4028;zn a b (i.div 14) (i.mod 14))) (let i:=vr.sub 3832;let u:=i.div 14;let v:=i.mod 14;((u.blt v).rec false (v.blt 14):Bool).rec false (yA a b u v))) (let i:=vr.sub 3636;let u:=i.div 14;let v:=i.mod 14;((u.blt v).rec false (v.blt 14):Bool).rec false ((((gB a b (uR u v) false).rec (yA a b u v) true:Bool).rec (un a (kQ 0 u 0) (kQ 1 v 0)) true:Bool).rec (un a (kQ 1 u 0) (kQ 0 v 0)) true))) (let i:=vr.sub 3440;let u:=i.div 14;let v:=i.mod 14;((u.blt v).rec false (v.blt 14):Bool).rec false ((((gB a b (uR u v) false).rec (yA a b u v) true:Bool).rec (un a (kQ 0 u 0) (kQ 0 v 0)) true:Bool).rec (un a (kQ 1 u 0) (kQ 1 v 0)) true))) (let i:=vr.sub 3390;yE C a b (i.div 5) (i.mod 5))) (let i:=vr.sub 3340;yC C a b (i.div 5) (i.mod 5))
def wL (C:OC)(a b vr7:Nat):Bool:=(vr7.blt 800).rec ((vr7.blt 1120).rec ((vr7.blt 2016).rec ((vr7.blt 2316).rec false (let i:=vr7.sub 2016;let m0:=i.div 50;let r:=i.mod 50;let z:=r.div 5;let l0:=r.mod 5;((((C.m.beq 1).rec false (Af C.x m0):Bool).rec false (z.blt 10):Bool).rec false (l0.blt (kk C.k C.I z)):Bool).rec false (let d:=(vE C.x m0).1;(tB a (Nat.mul 2 (kB z l0 (wS d)))).rec false (tB a (Nat.mul 2 (kB z l0 (wR C.gi d))))))) (let i:=vr7.sub 1120;let u:=i.div 14;let e2:=i.mod 14;(((0:Nat).blt C.m).rec false (xA C.gi C.t C.c u):Bool).rec false (let cu:=ug C.c u;((e2.blt 14).rec false ((e2.beq cu.2.1).rec true false):Bool).rec false ((((gB a b (uF cu.2.1 e2) false).rec (zn a b cu.2.1 e2) true:Bool).rec (gB a b (AF cu.1 e2) false) true:Bool).rec ((tB a (Nat.mul 2 (kQ 0 e2 cu.2.2))).rec false (tB a (Nat.mul 2 (kQ 1 e2 cu.2.2)))) true)))) (let i:=vr7.sub 800;let u:=i.div 5;let l0:=i.mod 5;(((0:Nat).blt C.m).rec false (xA C.gi C.t C.c u):Bool).rec false (let cu:=ug C.c u;let tr:=zK C.t cu.1;(l0.blt (kk C.k C.I cu.2.2)).rec false ((((vV C a b cu.2.1 cu.2.2 l0).rec (tB a ((Nat.mul 2 (kB cu.2.2 l0 tr.2.1)).add 1)) true:Bool).rec (tB a ((Nat.mul 2 (kB cu.2.2 l0 tr.2.2)).add 1)) true:Bool).rec ((tB a (Nat.mul 2 (kB cu.2.2 l0 (wS tr.1)))).rec false (tB a (Nat.mul 2 (kB cu.2.2 l0 (wR C.gi tr.1))))) true)))) (let x:=vr7.div 80;let r:=vr7.mod 80;let c:=r.div 5;let j:=r.mod 5;(((x.blt 10).rec false (c.blt 16):Bool).rec false (j.blt (kk C.k C.I x)):Bool).rec false ((tB a (Nat.mul 2 (kL x j))).rec (((((kY a (kE x j 0)).land us).land (B7 C.gi c)).beq 0).rec true false) true))
def xZ (C:OC)(a b vr6:Nat):Bool:=(vr6.blt 1310).rec (wL C a b (vr6.sub 1310)) ((vr6.blt 28).rec ((vr6.blt 168).rec ((vr6.blt 868).rec false (let i:=vr6.sub 168;let e:=i.div 50;let r:=i.mod 50;let z:=r.div 5;let l0:=r.mod 5;(((((0:Nat).blt C.m).rec false (e.blt 14):Bool).rec false (z.blt 10):Bool).rec false (l0.blt (kk C.k C.I z)):Bool).rec false ((vV C a b e z l0).rec ((tB a (Nat.mul 2 (kB z l0 (wS e)))).rec false (tB a (Nat.mul 2 (kB z l0 (wR C.gi e))))) true))) (let i:=vr6.sub 28;let e:=i.div 10;let z:=i.mod 10;((((0:Nat).blt C.m).rec false (e.blt 14):Bool).rec false (z.blt 10):Bool).rec false (xl a b e z 10))) false)
def xY (C:OC)(a b vr11:Nat):Bool:=(vr11.blt 2500).rec ((vr11.blt 5000).rec ((vr11.blt 6500).rec false (let id:=vr11.sub 5000;let i:=id.div 150;let r:=id.mod 150;let y:=r.div 15;let r2:=r.mod 15;let n:=r2.div 5;let l0:=r2.mod 5;((((((((C.m.beq 1).rec false (i.blt 10):Bool).rec false (tB C.I i):Bool).rec false (y.blt 10):Bool).rec false ((tB C.I y).rec true false):Bool).rec false ((tB (vG C.gi i) y).rec true false):Bool).rec false (n.blt 3):Bool).rec false (n.blt (kG C.gi i).length):Bool).rec false (let x:=(kG C.gi i).getD n 0;(l0.blt (kk C.k C.I x)).rec false (let e:=zG C.gi i x;(((((gB a b (yQ e x l0) false).rec (vV C a b e x l0) true:Bool).rec (yE C a b x l0) true:Bool).rec (yC C a b x l0) true:Bool).rec (tB a ((Nat.mul 2 (kE x l0 y)).add 1)) true:Bool).rec (((((kY a (kE x l0 0)).land ut).land (BZ C.gi i)).beq 0).rec true false) true)))) (let i:=vr11.sub 2500;let s1:=i.div 50;let s2:=i.mod 50;let x:=s1.div 5;let j:=s1.mod 5;let y:=s2.div 5;let l0:=s2.mod 5;((((((x.blt 10).rec false (j.blt (kk C.k C.I x)):Bool).rec false (y.blt 10):Bool).rec false ((y.beq x).rec true false):Bool).rec false ((tB C.I y).rec true false):Bool).rec false (l0.blt (kk C.k C.I y)):Bool).rec false (((tB a (Nat.mul 2 (kL y l0))).rec (un a (kE x j 0) (kB y l0 0)) true:Bool).rec (un a (kB x j 0) (kE y l0 0)) true))) (let s1:=vr11.div 50;let s2:=vr11.mod 50;let x:=s1.div 5;let j:=s1.mod 5;let y:=s2.div 5;let l0:=s2.mod 5;((((((x.blt 10).rec false (j.blt (kk C.k C.I x)):Bool).rec false (y.blt 10):Bool).rec false ((y.beq x).rec true false):Bool).rec false ((tB C.I y).rec true false):Bool).rec false (l0.blt (kk C.k C.I y)):Bool).rec false (((tB a (Nat.mul 2 (kL y l0))).rec (un a (kE x j 0) (kE y l0 0)) true:Bool).rec (un a (kB x j 0) (kB y l0 0)) true))
def Av (C:OC)(a b vr:Nat):Bool:=(vr.blt 11230).rec (xY C a b (vr.sub 11230)) (xZ C a b (vr.sub 6688))
def AV (C:OC)(a b:Nat)(l:qv):Bool:=l.rec λ vr pl=>(gB a b vr (pl.rec true false):Bool).rec ((pl.rec true false:Bool).rec ((vr.blt 1050).rec ((vr.blt 3340).rec ((vr.blt 6688).rec (Av C a b vr) (Aw C a b vr)) (Ax C a b vr)) (Ay C a b vr)) ((((vr.blt 1080).rec true false:Bool).rec false (vr.blt 1180):Bool).rec false (let i:=vr.sub 1080;let x:=i.div 10;let y:=i.mod 10;(((y.blt x).rec true false:Bool).rec false (y.blt 10):Bool).rec false ((wv a x y (kk C.k C.I x)).rec (wv a y x (kk C.k C.I y)) true)))) true
def Cn (x y n:Nat):List qv->List qv:=n.rec (λ a=>a) (λ j ih a=>ih ((kE x j y,false)::a))
def Cm (e z n:Nat):List qv->List qv:=n.rec (λ a=>a) (λ u ih a=>ih ((u.beq z).rec ((xI e u,false)::a) a))
abbrev zI:=List qv->Nat->CC->Nat->CI->Nat->Nat->Option St
def Cw (C:OC)(go:zI)(vr:Nat)(r:List qv)(a:Nat)(cs:CC)(em:Nat)(i:CI)(k d:Nat):Option St:=let df:=go r a cs em i k d;(vr.blt 50).rec ((vr.blt 550).rec (let i0:=vr.sub 550;let s:=i0.div 10;let y:=i0.mod 10;let x:=s.div 5;let j:=s.mod 5;(((x.blt 10).rec false (j.blt (kk C.k C.I x)):Bool).rec false (y.blt 10):Bool).rec df (let q1:=(kL x j,true)::r;((tB C.I y).rec false ((x.beq y).rec true false):Bool).rec (go q1 a cs em i k d) ((xB a (kB x j 0) (ut.xor (Nat.shiftLeft 1 (Nat.mul 2 y)))).rec none λ a'=>(qH cs em (kE x j 0) (kB y 0 0)).rec λ c1 e1=>go ((uW x j,false)::q1) a' c1 e1 i k (d.lor ((bM (kE x j 0) (kB y 0 0)).lor (kH (kB x j 0))))))) (let i0:=vr.sub 50;let s:=i0.div 10;let y:=i0.mod 10;let x:=s.div 5;let j:=s.mod 5;(((x.blt 10).rec false (j.blt (kk C.k C.I x)):Bool).rec false (y.blt 10):Bool).rec df (go ((kL x j,true)::(vN x y,true)::r) a cs em i k d))) (let x:=vr.div 5;let j:=vr.mod 5;((x.blt 10).rec false (j.blt (kk C.k C.I x)):Bool).rec df (let q1:=(kE x j x,true)::r;go (((j.beq 0).rec true false:Bool).rec q1 ((kL x (j.sub 1),true)::q1)) a cs em i k d))
def Cu (C:OC)(go:zI)(vr:Nat)(r:List qv)(a:Nat)(cs:CC)(em:Nat)(i:CI)(k d:Nat):Option St:=let df:=go r a cs em i k d;(vr.blt 1940).rec (let i0:=vr.sub 1940;let se:=i0.div 50;let q:=i0.mod 50;let x:=q.div 5;let j:=q.mod 5;let s:=se.div 14;let e0:=se.mod 14;((((s.blt 2).rec false (e0.blt 14):Bool).rec false (x.blt 10):Bool).rec false (j.blt (kk C.k C.I x)):Bool).rec df ((qH cs em (kE x j 0) (kQ s e0 0)).rec λ c1 e1=>(qH c1 e1 (kB x j 0) (kQ (Nat.sub 1 s) e0 0)).rec λ c2 e2=>go ((kL x j,true)::(kQ s e0 x,true)::(kQ (Nat.sub 1 s) e0 x,false)::(uW x j,false)::(uY e0 x j,false)::r) a c2 e2 i k (d.lor ((bM (kE x j 0) (kQ s e0 0)).lor (bM (kB x j 0) (kQ (Nat.sub 1 s) e0 0)))))) ((((vr.blt 1180).rec true false:Bool).rec false (vr.blt 1480):Bool).rec ((((vr.blt 1500).rec true false:Bool).rec false (vr.blt 1510):Bool).rec ((((vr.blt 1510).rec true false:Bool).rec false (vr.blt 1660):Bool).rec df (let i0:=vr.sub 1510;let t:=i0.div 50;let q:=i0.mod 50;let x:=q.div 5;let j:=q.mod 5;((((t.blt C.k).rec false (x.blt 10):Bool).rec false ((tB C.I x).rec true false):Bool).rec false (j.blt (kk C.k C.I x)):Bool).rec df ((yM i k (kV t 0) (kE x j 0)).rec λ p1 p2=>go ((kL x j,true)::r) a cs em p1 p2 (d.lor (bM (kV t 0) (kE x j 0)))))) (let x:=vr.sub 1500;(((x.blt 10).rec false ((tB C.I x).rec true false):Bool).rec false ((Nat.add 1 C.k).blt (kk C.k C.I x)):Bool).rec df (go ((kL x (Nat.add 1 C.k),false)::r) a cs em i k d))) (let i0:=vr.sub 1180;let t:=i0.div 100;let q:=i0.mod 100;let x:=q.div 10;let y:=q.mod 10;((((t.blt C.k).rec false (x.blt 10):Bool).rec false (y.blt 10):Bool).rec false ((x.beq y).rec true false):Bool).rec df (go ((kV t x,true)::(kV t y,false)::r) a cs em i k d)))
def Cs (C:OC)(go:zI)(vr:Nat)(r:List qv)(a:Nat)(cs:CC)(em:Nat)(i:CI)(k d:Nat):Option St:=let df:=go r a cs em i k d;(vr.blt 3390).rec ((vr.blt 3440).rec ((vr.blt 3636).rec ((vr.blt 3832).rec ((vr.blt 4028).rec ((vr.blt 4224).rec ((vr.blt 4924).rec ((vr.blt 4938).rec ((vr.blt 5288).rec ((vr.blt 5988).rec (let i0:=vr.sub 5988;let e0:=i0.div 50;let q:=i0.mod 50;let x:=q.div 5;let j:=q.mod 5;(((e0.blt 14).rec false (x.blt 10):Bool).rec false (j.blt (kk C.k C.I x)):Bool).rec df (go ((uY e0 x j,true)::(xP x j,true)::r) a cs em i k d)) (let i0:=vr.sub 5288;let e0:=i0.div 50;let q:=i0.mod 50;let x:=q.div 5;let j:=q.mod 5;(((e0.blt 14).rec false (x.blt 10):Bool).rec false (j.blt (kk C.k C.I x)):Bool).rec df (go ((uY e0 x j,true)::(uW x j,true)::r) a cs em i k d))) (let i0:=vr.sub 4938;let e0:=i0.div 25;let q:=i0.mod 25;let p:=q.div 5;let t:=q.mod 5;let u:=wS e0;let w:=wR C.gi e0;(((e0.blt 14).rec false (p.blt (kk C.k C.I u)):Bool).rec false (t.blt (kk C.k C.I w)):Bool).rec df ((qH cs em (kE u p 0) (kB w t 0)).rec λ c1 e1=>(qH c1 e1 (kE w t 0) (kB u p 0)).rec λ c2 e2=>go ((kL u p,true)::(kL w t,true)::(uC 0 e0 u p,false)::(uC 1 e0 w t,false)::r) a c2 e2 i k (d.lor ((bM (kE u p 0) (kB w t 0)).lor (bM (kE w t 0) (kB u p 0))))))) df) (let i0:=vr.sub 4224;let e0:=i0.div 50;let q:=i0.mod 50;let x:=q.div 5;let j:=q.mod 5;(((e0.blt 14).rec false (x.blt 10):Bool).rec false (j.blt (kk C.k C.I x)):Bool).rec df (go ((kL x j,true)::(uC 0 e0 x j,false)::(uC 1 e0 x j,false)::r) a cs em i k d))) (let i0:=vr.sub 4028;let u:=i0.div 14;let v:=i0.mod 14;(((u.blt 14).rec false (v.blt 14):Bool).rec false ((u.beq v).rec true false):Bool).rec df (go ((uF v u,false)::(uR u v,false)::r) a cs em i k d))) (let i0:=vr.sub 3832;let u:=i0.div 14;let v:=i0.mod 14;((u.blt v).rec false (v.blt 14):Bool).rec df (go ((uF u v,false)::(uF v u,false)::r) a cs em i k d))) (let i0:=vr.sub 3636;let u:=i0.div 14;let v:=i0.mod 14;((u.blt v).rec false (v.blt 14):Bool).rec df ((qH cs em (kQ 0 u 0) (kQ 1 v 0)).rec λ c1 e1=>(qH c1 e1 (kQ 1 u 0) (kQ 0 v 0)).rec λ c2 e2=>go ((uR u v,true)::r) a c2 e2 i k (d.lor ((bM (kQ 0 u 0) (kQ 1 v 0)).lor (bM (kQ 1 u 0) (kQ 0 v 0))))))) (let i0:=vr.sub 3440;let u:=i0.div 14;let v:=i0.mod 14;((u.blt v).rec false (v.blt 14):Bool).rec df ((qH cs em (kQ 0 u 0) (kQ 0 v 0)).rec λ c1 e1=>(qH c1 e1 (kQ 1 u 0) (kQ 1 v 0)).rec λ c2 e2=>go ((uR u v,true)::r) a c2 e2 i k (d.lor ((bM (kQ 0 u 0) (kQ 0 v 0)).lor (bM (kQ 1 u 0) (kQ 1 v 0))))))) (let i0:=vr.sub 3390;let x:=i0.div 5;let j:=i0.mod 5;((x.blt 10).rec false (j.blt (kk C.k C.I x)):Bool).rec df ((xB a (kB x j 0) ut).rec none λ a'=>go ((kL x j,true)::r) a' cs em i k (d.lor (kH (kB x j 0)))))) (let i0:=vr.sub 3340;let x:=i0.div 5;let j:=i0.mod 5;((x.blt 10).rec false (j.blt (kk C.k C.I x)):Bool).rec df ((xB a (kB x j 0) (C.ie.xor (C.ie.land (Nat.shiftLeft 1 (Nat.mul 2 x))))).rec none λ a'=>go ((kL x j,true)::r) a' cs em i k (d.lor (kH (kB x j 0)))))
def xW (C:OC)(go:zI)(vr7:Nat)(r:List qv)(a:Nat)(cs:CC)(em:Nat)(i:CI)(k d:Nat):Option St:=let df:=go r a cs em i k d;(vr7.blt 800).rec ((vr7.blt 1120).rec ((vr7.blt 2016).rec df (let i0:=vr7.sub 1120;let u:=i0.div 14;let e2:=i0.mod 14;(((0:Nat).blt C.m).rec false (xA C.gi C.t C.c u):Bool).rec df (let cu:=ug C.c u;((e2.blt 14).rec false ((e2.beq cu.2.1).rec true false):Bool).rec df (go ((uF cu.2.1 e2,true)::(AF cu.1 e2,true)::r) a cs em i k d)))) (let i0:=vr7.sub 800;let u:=i0.div 5;let l0:=i0.mod 5;(((0:Nat).blt C.m).rec false (xA C.gi C.t C.c u):Bool).rec df (let cu:=ug C.c u;let tr:=zK C.t cu.1;(l0.blt (kk C.k C.I cu.2.2)).rec df (go ((uY cu.2.1 cu.2.2 l0,true)::(kB cu.2.2 l0 tr.2.1,false)::(kB cu.2.2 l0 tr.2.2,false)::r) a cs em i k d)))) (let x:=vr7.div 80;let q:=vr7.mod 80;let c:=q.div 5;let j:=q.mod 5;(((x.blt 10).rec false (c.blt 16):Bool).rec false (j.blt (kk C.k C.I x)):Bool).rec df ((xB a (kE x j 0) (B8 C.gi c)).rec none λ a'=>go ((kL x j,true)::r) a' cs em i k (d.lor (kH (kE x j 0)))))
def Aq (C:OC)(go:zI)(vr:Nat)(r:List qv)(a:Nat)(cs:CC)(em:Nat)(i:CI)(k d:Nat):Option St:=let df:=go r a cs em i k d;(vr.blt 7998).rec (xW C go (vr.sub 7998) r a cs em i k d) ((((vr.blt 6716).rec true false:Bool).rec false (vr.blt 6856):Bool).rec ((((vr.blt 6856).rec true false:Bool).rec false (vr.blt 7556):Bool).rec df (let i0:=vr.sub 6856;let e0:=i0.div 50;let q:=i0.mod 50;let z:=q.div 5;let l0:=q.mod 5;(((((0:Nat).blt C.m).rec false (e0.blt 14):Bool).rec false (z.blt 10):Bool).rec false (l0.blt (kk C.k C.I z)):Bool).rec df (go ((uY e0 z l0,true)::r) a cs em i k d))) (let i0:=vr.sub 6716;let e0:=i0.div 10;let z:=i0.mod 10;go (((((0:Nat).blt C.m).rec false (e0.blt 14):Bool).rec false (z.blt 10):Bool).rec r (Cm e0 z 10 r)) a cs em i k d))
def Ao (C:OC)(go:zI)(vr11:Nat)(r:List qv)(a:Nat)(cs:CC)(em:Nat)(i:CI)(k d:Nat):Option St:=let df:=go r a cs em i k d;(vr11.blt 2500).rec ((vr11.blt 5000).rec ((vr11.blt 6500).rec df (let id:=vr11.sub 5000;let i0:=id.div 150;let q:=id.mod 150;let y:=q.div 15;let q2:=q.mod 15;let n:=q2.div 5;let l0:=q2.mod 5;((((((((C.m.beq 1).rec false (i0.blt 10):Bool).rec false (tB C.I i0):Bool).rec false (y.blt 10):Bool).rec false ((tB C.I y).rec true false):Bool).rec false ((tB (vG C.gi i0) y).rec true false):Bool).rec false (n.blt 3):Bool).rec false (n.blt (kG C.gi i0).length):Bool).rec df (let x:=(kG C.gi i0).getD n 0;(l0.blt (kk C.k C.I x)).rec df (let e0:=zG C.gi i0 x;(xB a (kE x l0 0) (BY C.gi i0)).rec none λ a'=>go ((yQ e0 x l0,true)::(uW x l0,true)::(kE x l0 y,false)::r) a' cs em i k (d.lor (kH (kE x l0 0))))))) (let i0:=vr11.sub 2500;let s1:=i0.div 50;let s2:=i0.mod 50;let x:=s1.div 5;let j:=s1.mod 5;let y:=s2.div 5;let l0:=s2.mod 5;((((((x.blt 10).rec false (j.blt (kk C.k C.I x)):Bool).rec false (y.blt 10):Bool).rec false ((y.beq x).rec true false):Bool).rec false ((tB C.I y).rec true false):Bool).rec false (l0.blt (kk C.k C.I y)):Bool).rec df ((qH cs em (kE x j 0) (kB y l0 0)).rec λ c1 e1=>(qH c1 e1 (kB x j 0) (kE y l0 0)).rec λ c2 e2=>go ((kL y l0,true)::r) a c2 e2 i k (d.lor ((bM (kE x j 0) (kB y l0 0)).lor (bM (kB x j 0) (kE y l0 0))))))) (let s1:=vr11.div 50;let s2:=vr11.mod 50;let x:=s1.div 5;let j:=s1.mod 5;let y:=s2.div 5;let l0:=s2.mod 5;((((((x.blt 10).rec false (j.blt (kk C.k C.I x)):Bool).rec false (y.blt 10):Bool).rec false ((y.beq x).rec true false):Bool).rec false ((tB C.I y).rec true false):Bool).rec false (l0.blt (kk C.k C.I y)):Bool).rec df ((qH cs em (kE x j 0) (kE y l0 0)).rec λ c1 e1=>(qH c1 e1 (kB x j 0) (kB y l0 0)).rec λ c2 e2=>go ((kL y l0,true)::r) a c2 e2 i k (d.lor ((bM (kE x j 0) (kE y l0 0)).lor (bM (kB x j 0) (kB y l0 0))))))
def Cq (C:OC)(go:zI)(vr:Nat)(r:List qv)(a:Nat)(cs:CC)(em:Nat)(i:CI)(k d:Nat):Option St:=(vr.blt 11230).rec (Ao C go (vr.sub 11230) r a cs em i k d) (Aq C go vr r a cs em i k d)
def Be (C:OC)(f:Nat):List qv->Nat->Nat->CC->Nat->CI->Nat->Nat->Option St:=f.rec (λ _ a b e em i im d=>some ⟨a,b,e,em,i,im,d⟩) (λ _ ih q a b e em i im d=>q.rec (some ⟨a,b,e,em,i,im,d⟩) λ lp r _=>lp.rec λ vr pl=>(gB a b vr pl).rec ((AV C a b lp).rec ((AP a b vr pl).rec λ a1 b1=>let d1:=d.lor (CY vr);let go:zI:=λ q' a' e' em' i' im' d'=>ih q' a' b1 e' em' i' im' d';(pl.rec true false:Bool).rec ((vr.blt 1050).rec ((vr.blt 3340).rec ((vr.blt 6688).rec (Cq C go vr r a1 e em i im d1) (Cs C go vr r a1 e em i im d1)) (Cu C go vr r a1 e em i im d1)) (Cw C go vr r a1 e em i im d1)) ((vr.blt 50).rec ((((vr.blt 1080).rec true false:Bool).rec false (vr.blt 1180):Bool).rec (go r a1 e em i im d1) (let u:=vr.sub 1080;let x:=u.div 10;let y:=u.mod 10;go ((((y.blt x).rec true false:Bool).rec false (y.blt 10):Bool).rec r (Cn y x (kk C.k C.I y) (Cn x y (kk C.k C.I x) r))) a1 e em i im d1)) (let x:=vr.div 5;let j:=vr.mod 5;go (((x.blt 10).rec false ((j.add 1).blt (kk C.k C.I x)):Bool).rec r ((kL x (j.add 1),false)::r)) a1 e em i im d1))) none) (ih r a b e em i im d))
def CL (l:qv):Bool:=l.rec λ vr pl=>pl.rec false ((((vr.blt 6856).rec true false:Bool).rec false (vr.blt 7556):Bool).rec (((vr.blt 8798).rec true false:Bool).rec false (vr.blt 10314)) true)
def ul (C:OC)(st:St)(l:qv):Option St:=let ⟨a,b,e,em,i,im,d⟩:=st;((CL l).rec false (((d.land (em.lor im)).beq 0).rec true false):Bool).rec (Be C 64 [l] a b e em i im d) ((kT ⟨a,b,e,em,i,im,d⟩).rec none λ s=>let ⟨a',b',e',em',i',im',d'⟩:=s;Be C 64 [l] a' b' e' em' i' im' d')
def zQ (C:OC)(ls:List qv):St->Option St:=ls.rec (λ st=>some st) (λ l _ ih st=>(ul C st l).rec none ih)
def yW (C:OC)(c:q0):St->Option St:=c.rec (λ st=>some st) (λ l _ ih st=>(ul C st (w3 l)).rec none ih)
def wM (C:OC):List qv:=
  ((List.range 10).map λ x=>(kL x 0,true))++
  ((List.range 10).flatMap λ x=>
    (if kJ C.I x then
      ((List.range C.k).map λ t=>(kV t x,false))++[(vY x,false)]++
      ((kG C.gi x).flatMap λ y=>((kG C.gi x).filter λ z=>y.blt z).map λ z=>(vN y z,true))++
      ((List.range 10).flatMap λ y=>if qR C.gi x y then [(kB x 0 y,true)] else if !(x.beq y)&&kJ C.I y then [(kB x 0 y,false)] else [])
    else [])++
    (((List.range 10).filter λ y=>x.blt y&&(kJ C.I x||kJ C.I y)).map λ y=>(vN x y,false))++
    ((List.range (kF C.k C.I x)).map λ j=>(kB x j x,false)))++
  ((List.range 14).flatMap λ e=>let a0:=qG e;let a1:=kZ C.gi e;[(kQ 0 e a0,true),(kQ 0 e a1,false),(kQ 1 e a1,true),(kQ 1 e a0,false)])++
  ((List.range 10).flatMap λ x=>if kJ C.I x then [] else
    let iN:=zT C.gi C.I x;let eN:=AX C.gi C.I x;let cp:=kF C.k C.I x
    ((List.range (min (iN.length+(if eN.isEmpty then 0 else 1)) cp)).map λ h=>(kL x h,true))++
    ((List.range (min iN.length cp)).flatMap λ h=>let y:=iN.getD h 0;let p:=w4 C.gi x y;[(kB x h y,true),(uC p.2 p.1 x h,true)])++
    (if !eN.isEmpty&&iN.length.blt cp then let p:=w4 C.gi x (eN.getD 0 0);[(uC p.2 p.1 x iN.length,true)] else []))
def CN (C:OC):Option St:=(zQ C (wM C) ⟨0,0,[],0,[],0,0⟩).rec none kT
def AW (C:OC)(a b:Nat)(c:q0):Option qv->Option (Option qv):=c.rec (λ acc=>some acc) (λ l _ ih acc=>(AV C a b l).rec (acc.rec (ih (some l)) (λ p=>(((p.1.beq l.1).rec false (p.2.rec (l.2.rec true false) l.2)):Bool).rec none (ih acc))) (ih acc))
def fU (C:OC)(a b:Nat)(c:q0):Option (Option qv):=AW C a b c none
def A8 (w n c:Nat):Nat->Nat->Nat:=c.rec (λ _ b=>b) (λ _ ih v b=>(qj w n v b).rec ih)
def uG (C:OC)(st:St)(cl:q0):Option (Option St):=let ⟨a,b,e,em,i,im,d⟩:=st;(fU C a b cl).rec (((d.land (em.lor im)).beq 0).rec ((kT ⟨a,b,e,em,i,im,d⟩).rec (some none) (λ s1=>let ⟨a1,b1,_,_,_,_,_⟩:=s1;(fU C a1 b1 cl).rec none (λ op=>op.rec (some none) (λ p=>some (ul C s1 p))))) none) (λ op=>op.rec (some none) (λ p=>some (ul C ⟨a,b,e,em,i,im,d⟩ p)))
def uc (C:OC)(st:St)(cl:q0):Bool:=let ⟨a,b,e,em,i,im,d⟩:=st;(fU C a b cl).rec (((d.land (em.lor im)).beq 0).rec ((kT ⟨a,b,e,em,i,im,d⟩).rec true (λ s1=>let ⟨a1,b1,_,_,_,_,_⟩:=s1;(fU C a1 b1 cl).rec false (λ op=>op.rec true (λ p=>(ul C s1 p).rec true (λ s2=>(kT s2).rec true (λ _=>false)))))) false) (λ op=>op.rec true (λ p=>(ul C ⟨a,b,e,em,i,im,d⟩ p).rec true (λ s2=>(kT s2).rec true (λ _=>false))))
def q5 (C:OC)(B:Nat->q0)(w n c:Nat):Nat->Nat->St->Option Nat:=c.rec (λ _ _ _=>none) (λ c' ih v b st=>(qj w n v b).rec λ h1 h2=>(h1.blt n).rec none (c'.rec ((uc C st (B h1)).rec none (some h2)) (λ _ _=>(uG C st (B h1)).rec none (λ os=>os.rec (some (A8 w n c' h1 h2)) (λ s=>ih h1 h2 s)))))
def AQ (C:OC)(B:Nat->q0)(w n c:Nat):Nat->Nat->St->Option (Option (St×Nat)):=c.rec (λ _ b st=>(kT st).rec (some none) (λ s=>some (some (s,b)))) (λ _ ih v b st=>(qj w n v b).rec λ h1 h2=>(h1.blt n).rec none ((uG C st (B h1)).rec none (λ os=>os.rec (some none) (λ s=>ih h1 h2 s))))
def qb (C:OC)(B:Nat->q0)(w n b:Nat)(st:St):Bool:=(qr b).rec λ r1 r2=>(q5 C B w n r1 0 r2 st).rec false (λ _=>true)
def wU (C:OC)(B:Nat->q0)(w m:Nat):Nat->Nat->St->Bool:=m.rec (λ i h st=>qb C B w i h st) (λ _ ih i h st=>(qr h).rec λ r1 r2=>let c:=B i;let nx (h':Nat):Bool:=c.rec (ih (i.add 1) h' st) (λ l r _=>r.rec ((ul C st l).rec true (λ s0=>(kT s0).rec true (λ s=>ih (i.add 1) h' s))) (λ _ _ _=>ih (i.add 1) h' st));(yW C c st).rec ((r1.beq 0).rec false (nx r2)) (λ s0=>(r1.beq 0).rec ((q5 C B w i r1 0 r2 s0).rec false nx) ((kT s0).rec (nx r2) (λ _=>false))))
def qt (gi:Fin 4)(k I m:Nat)(t c x:List Nat)(f:Nat->Nat)(d:Nat->q0)(nb nd w h:Nat):Bool:=let C:=ua gi k I m t c x;let B:=B1 (wP gi k I m t c x) (BD f) d nb;(wA (AJ gi k I m 0 t c x) f nb).rec false ((CN C).rec true (λ s0=>(qr h).rec λ r1 r2=>(AQ C B w nb r1 0 r2 s0).rec false (λ op=>op.rec true (λ p=>p.rec λ ps ph=>wU C B w nd nb ph ps))))
structure OK (gi:Fin 4)(k I m:Nat)(t c x:List Nat)(v:Nat->Bool):Prop where
  o0:k<=3
  o1:∀a,a<10->v (kL a 0)=true
  o2:∀a j,a<10->j<kF k I a->v (kL a j)=true->v (kE a j a)=true
  o3:∀a j,a<10->j+1<kF k I a->v (kL a (j+1))=true->v (kL a j)=true
  o4:∀a j y,a<10->j<kF k I a->y<10->v (kE a j y)=true->v (kL a j)=true
  o5:∀a j y,a<10->j<kF k I a->y<10->v (kE a j y)=true->v (vN a y)=true
  o6:∀a t0,a<10->kJ I a=true->t0<k->v (kV t0 a)=false
  o7:∀a y,a<y->y<10->(kJ I a=true\/kJ I y=true)->v (vN a y)=false
  o8:∀i y z,i<10->kJ I i=true->y<z->z<10->qR gi i y=true->qR gi i z=true->v (vN y z)=true
  o9:∀t0 a y,t0<k->a<10->y<10->a≠y->v (AE t0 a y)=true->v (kV t0 a)=true/\v (kV t0 y)=false
  oa:∀a c0 j,a<10->c0<16->j<kF k I a->v (AG a c0 j)=true->v (kL a j)=true/\∀y,y<10->(yN gi c0).testBit y=true->v (kE a j y)=false
  ob:∀a,a<10->kJ I a=true->v (vY a)=false
  oc:∀a,a<10->kJ I a=false->v (vY a)=true->v (kL a (1+k))=false
  od:∀t0 a j,t0<k->a<10->kJ I a=false->j<kF k I a->v (yP t0 a j)=true->v (kL a j)=true/\∀y,y<10->v (kV t0 y)=true->v (kE a j y)=true
  oe:∀a j,a<10->j<kF k I a->v (kB a j a)=false
  of:∀a j y,a<10->j<kF k I a->y<10->v (kB a j y)=true->v (kL a j)=true
  og:∀a j y,a<10->j<kF k I a->y<10->kJ I y=true->a≠y->v (kB a j y)=true->v (uW a j)=false/\(∀d,d<10->d≠y->v (kB a j d)=false)/\(∀d,d<10->v (kE a j d)=v (kB y 0 d))
  oh:∀a y,a<10->kJ I a=true->y<10->(qR gi a y=true->v (kB a 0 y)=true)/\(kJ I y=true->a≠y->v (kB a 0 y)=false)
  oi:∀s e,s<2->e<14->v (kQ s e (yS gi s e))=true/\v (kQ s e (yS gi (1-s) e))=false
  oj:∀s e a j,s<2->e<14->a<10->j<kF k I a->v (uC s e a j)=true->v (kL a j)=true/\v (kQ s e a)=true/\v (kQ (1-s) e a)=false/\v (uW a j)=false/\v (uY e a j)=false/\(∀y,y<10->v (kE a j y)=v (kQ s e y))/\(∀y,y<10->v (kB a j y)=v (kQ (1-s) e y))
  ok:∀a,a<10->kJ I a=false->(∀h,h<(zT gi I a).length+(if (AX gi I a).isEmpty then 0 else 1)->h<kF k I a->v (kL a h)=true)/\(∀h,h<(zT gi I a).length->h<kF k I a->let y:=(zT gi I a).getD h 0;let p:=w4 gi a y;v (kB a h y)=true/\v (uC p.2 p.1 a h)=true)/\((AX gi I a).isEmpty=false->(zT gi I a).length<kF k I a->let p:=w4 gi a ((AX gi I a).getD 0 0);v (uC p.2 p.1 a (zT gi I a).length)=true)
  ov:∀a j,a<10->j<kF k I a->(v (uW a j)=true->v (kL a j)=true)/\(v (xP a j)=true->v (kL a j)=true/\∀y,y<10->v (kB a j y)=false)
  om:∀b a,b<a->a<14->(v (zZ b a)=true->v (uR b a)=true/\(∀y,y<10->v (kQ 0 b y)=v (kQ 0 a y))/\(∀y,y<10->v (kQ 1 b y)=v (kQ 1 a y)))/\(v (Aa b a)=true->v (uR b a)=true/\(∀y,y<10->v (kQ 0 b y)=v (kQ 1 a y))/\(∀y,y<10->v (kQ 1 b y)=v (kQ 0 a y)))
  on:∀b a,b<14->a<14->b≠a->(v (uR b a)=true->v (uF b a)=false)/\(v (uF b a)=true->v (uF a b)=false/\v (uR b a)=false)
  oo:∀e a j,e<14->a<10->j<kF k I a->(v (uY e a j)=true->v (kL a j)=true/\v (uC 0 e a j)=false/\v (uC 1 e a j)=false)/\(v (AH e a j)=true->v (uY e a j)=true/\v (uW a j)=true)/\(v (yQ e a j)=true->v (uY e a j)=true/\v (xP a j)=true)
  op:∀e b a,e<14->b<kF k I (qG e)->a<kF k I (kZ gi e)->v (zW e b a)=true->v (kL (qG e) b)=true/\v (kL (kZ gi e) a)=true/\v (uC 0 e (qG e) b)=false/\v (uC 1 e (kZ gi e) a)=false/\(∀y,y<10->v (kE (qG e) b y)=v (kB (kZ gi e) a y))/\(∀y,y<10->v (kE (kZ gi e) a y)=v (kB (qG e) b y))
  oq:0<m->(∀e z z2,e<14->z<10->z2<10->z≠z2->v (xI e z)=true->v (xI e z2)=false)/\(∀e z l0,e<14->z<10->l0<kF k I z->v (zY e z l0)=true->v (uY e z l0)=true/\(v (kB z l0 (qG e))=true\/v (kB z l0 (kZ gi e))=true))
  or:0<m->∀u,u<64->xA gi t c u=true->let cu:=ug c u;let tr:=zK t cu.1;(∀l0,l0<kF k I cu.2.2->v (wO u l0)=true->v (uY cu.2.1 cu.2.2 l0)=true/\v (kB cu.2.2 l0 tr.2.1)=false/\v (kB cu.2.2 l0 tr.2.2)=false/\(v (kB cu.2.2 l0 (qG tr.1))=true\/v (kB cu.2.2 l0 (kZ gi tr.1))=true))/\(∀e2,e2<14->e2≠cu.2.1->v (vJ u e2)=true->v (uF cu.2.1 e2)=true/\v (AF cu.1 e2)=true/\(v (kQ 0 e2 cu.2.2)=true\/v (kQ 1 e2 cu.2.2)=true))
  os:m=1->∀a,Af x a=true->∀z l0,z<10->l0<kF k I z->v (AC a z l0)=true->let d:=(vE x a).1;v (kB z l0 (qG d))=true\/v (kB z l0 (kZ gi d))=true
  ot:∀a j y l0,a<10->j<kF k I a->y<10->y≠a->kJ I y=false->l0<kF k I y->(v (zV a j y l0)=true->v (kL y l0)=true/\(∀d,d<10->v (kE a j d)=v (kE y l0 d))/\(∀d,d<10->v (kB a j d)=v (kB y l0 d)))/\(v (zX a j y l0)=true->v (kL y l0)=true/\(∀d,d<10->v (kE a j d)=v (kB y l0 d))/\(∀d,d<10->v (kB a j d)=v (kE y l0 d)))
  ou:m=1->∀i y n l0,i<10->kJ I i=true->y<10->kJ I y=false->qR gi i y=false->n<3->n<(kG gi i).length->let x0:=(kG gi i).getD n 0;l0<kF k I x0->v (AD i y n l0)=true->v (yQ (w4 gi i x0).1 x0 l0)=true/\v (uW x0 l0)=true/\v (kE x0 l0 y)=false/\(∀d,d<10->qR gi i d=true->v (kE x0 l0 d)=true)
abbrev Unsat (gi:Fin 4)(k I m s:Nat)(t c x:List Nat):Prop:=∀(v:Nat->Bool),(∀a,ur gi k I m s t c x a=true->Hd v (BF gi k I m t c x a))->OK gi k I m t c x v->False
section OS
abbrev uf (C:OC)(v:Nat->Bool):=OK C.gi C.k C.I C.m C.t C.c C.x v
lemma sA {a b:Bool}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
lemma sO {a b:Bool}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
lemma sN {a:Bool}:((!a)=true)=(a=false):=Bool.not_eq_true' a
lemma sD {p:Prop}[Decidable p]:(decide p=true)=p:=decide_eq_true_eq
lemma tA {a b i:Nat}:(a&&&b).testBit i=(a.testBit i&&b.testBit i):=Nat.testBit_land a b i
lemma tO {a b i:Nat}:(a|||b).testBit i=(a.testBit i||b.testBit i):=Nat.testBit_lor a b i
lemma tX {a b i:Nat}:(a^^^b).testBit i=(a.testBit i^^b.testBit i):=Nat.testBit_xor a b i
lemma t2 {n i:Nat}:(2^n).testBit i=decide (n=i):=Nat.testBit_two_pow
lemma sL {a b:Nat}:a<<<b=a*2^b:=Nat.shiftLeft_eq a b
lemma oM {a:Nat}:1*a=a:=Nat.one_mul a
lemma nL {a b:Nat}:(¬a<b)↔b<=a:=Nat.not_lt
lemma mC {α}{a b:α}{l:List α}:(a∈b::l)↔(a=b\/a∈l):=List.mem_cons
lemma wK {α}{a:α}{l:List α}:a∈a::l:=List.mem_cons_self
lemma vA {α}{a:α}(b:α){l:List α}(h:a∈l):a∈b::l:=List.mem_cons_of_mem b h
lemma bF:(false=true)=False:=Bool.false_eq_true
lemma nF:(!false)=true:=Bool.not_false
lemma nT:(!true)=false:=Bool.not_true
lemma iT {α}(a b:α):(if True then a else b)=a:=ite_true a b
lemma iF {α}(a b:α):(if False then a else b)=b:=ite_false a b
lemma tL {a b i:Nat}:(a<<<b).testBit i=(decide (i>=b)&&a.testBit (i-b)):=Nat.testBit_shiftLeft a
lemma tR {a b i:Nat}:(a>>>b).testBit i=a.testBit (b+i):=Nat.testBit_shiftRight a
lemma lR {a n:Nat}:a∈List.range n↔a<n:=List.mem_range
lemma lM {α β}{f:α->β}{l:List α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma vM {α β}{f:α->List β}{l:List α}{b:β}:b∈l.flatMap f↔∃a∈l,b∈f a:=List.mem_flatMap
lemma CE {α}{a:α}{s:List α}(t:List α)(h:a∈s):a∈s++t:=List.mem_append_left t h
lemma CB {α}{a:α}(s:List α){t:List α}(h:a∈t):a∈s++t:=List.mem_append_right s h
lemma Bt {α}{a:α}{s t:List α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma Dm {α}{p:α->Bool}{a:α}{l:List α}:a∈l.filter p↔a∈l/\p a=true:=List.mem_filter
lemma Bs {α}{a b:α}:a∈[b]↔a=b:=List.mem_singleton
lemma Dt {α}(l:List α)(d:α){i}(h:i<l.length):l.getD i d=l[i]:=List.getD_eq_getElem l d h
lemma Ds {α}{l:List α}{i}(h:i<l.length):l[i]∈l:=List.getElem_mem h
lemma B5 {a:Bool}(h:a≠true):a=false:=Bool.eq_false_iff.mpr h
@[local simp] lemma xE (a b:Nat):a.add b=a+b:=rfl
@[local simp] lemma kP (a b:Nat):a.sub b=a-b:=rfl
@[local simp] lemma xD (a b:Nat):a.mul b=a*b:=rfl
@[local simp] lemma kM (a b:Nat):a.div b=a/b:=rfl
@[local simp] lemma kO (a b:Nat):a.mod b=a %b:=rfl
@[local simp] lemma wX (a b:Nat):a.lor b=a|||b:=rfl
@[local simp] lemma vo (a b:Nat):a.land b=a&&&b:=rfl
@[local simp] lemma AS (a b:Nat):a.xor b=a^^^b:=rfl
@[local simp] lemma vH (a b:Nat):a.shiftLeft b=a<<<b:=rfl
@[local simp] lemma BX (a b:Nat):a.shiftRight b=a>>>b:=rfl
lemma yJ {a b:Nat}:a.beq b=true↔a=b:=Iff.of_eq Nat.beq_eq
lemma qQ {a b:Nat}:a.beq b=false↔a≠b:=by rw[<-Bool.not_eq_true,Nat.beq_eq]
lemma kd {a b:Nat}:a.blt b=true↔a<b:=Iff.of_eq Nat.blt_eq
lemma kz {a b:Nat}:a.blt b=false↔b<=a:=by rw[<-Bool.not_eq_true,Nat.blt_eq,nL]
lemma bR {α}(c:Bool)(t e:α):c.rec e t=(if c=true then t else e):=by cases c<;>rfl
lemma bA (a b:Bool):a.rec false b=(a&&b):=by cases a<;>rfl
lemma bO (a b:Bool):a.rec b true=(a||b):=by cases a<;>rfl
lemma bN (a:Bool):a.rec true false=!a:=by cases a<;>rfl
lemma kI {c e t:Bool}(h:c.rec e t=true):(c=true/\t=true)\/(c=false/\e=true):=by cases c<;>simp at h ⊢<;>exact h
lemma qU (x i:Nat):tB x i=x.testBit i:=by unfold tB;simp only[Nat.testBit,vo,BX,Nat.land_comm 1,Nat.and_one_is_mod];cases h:(x>>>i)%2 with|zero=>rfl|succ n=>cases n with|zero=>rfl|succ _=>omega
lemma BL (p:Bool):BM p=p.toNat:=by cases p<;>rfl
lemma ki (k I x:Nat):kk k I x=kF k I x:=by unfold kk kF kJ;simp[bR,qU]
lemma oR {α β}(o:Option α)(n:β)(s:α->β):o.rec n s=(match o with|none=>n|some x=>s x):=by cases o<;>rfl
lemma pR {α β γ}(p:α×β)(f:α->β->γ):p.rec f=f p.1 p.2:=by cases p;rfl
lemma wq {e}(he:e<14):wS e=qG e:=(by decide +kernel:∀u:Fin 14,wS u.1=qG u.1) ⟨e,he⟩
lemma wj {gi:Fin 4}{e}(he:e<14):wR gi e=kZ gi e:=(by decide +kernel:∀g:Fin 4,∀u:Fin 14,wR g u.1=kZ g u.1) gi ⟨e,he⟩
lemma Bp {gi:Fin 4}{x}(hx:x<10):vG gi x=xX gi x:=(by decide +kernel:∀g:Fin 4,∀u:Fin 10,vG g u.1=xX g u.1) gi ⟨x,hx⟩
lemma Ad {gi:Fin 4}{x y}(hx:x<10)(hy:y<10)(ha:qR gi x y=true):zG gi x y=(w4 gi x y).1:=(by decide +kernel:∀g:Fin 4,∀u v:Fin 10,qR g u.1 v.1=true->zG g u.1 v.1=(w4 g u.1 v.1).1) gi ⟨x,hx⟩ ⟨y,hy⟩ ha
def qE (v:Nat->Bool)(a b:Nat):Prop:=(∀x (p:Bool),x<1940->a.testBit (2*x+p.toNat)=true->v x=p)/\(∀x (p:Bool),1940<=x->b.testBit (2*(x-1940)+p.toNat)=true->v x=p)
def EH (v:Nat->Bool)(c:Nat×List Nat):Prop:=(∀u∈c.2,u+10<=1940/\u %10=0/\∀w∈c.2,∀y<10,v (u+y)=v (w+y))/\∀k,c.1.testBit k=true->∃w∈c.2,w/10=k
def vK (v:Nat->Bool)(cs:CC):Prop:=∀c∈cs,EH v c
def wN (v:Nat->Bool)(ym:List (Nat×Nat×Nat)):Prop:=∀p∈ym,p.1+10<=1940/\p.2.1+10<=1940/\∀y<10,v (p.1+y)=true->v (p.2.1+y)=true
def uo (v:Nat->Bool)(st:St):Prop:=qE v st.a st.b/\vK v st.e/\wN v st.i
abbrev uk {α}(Q:α->Prop)(o:Option α):Prop:=(o=none->False)/\∀x,o=some x->Q x
lemma uu {α}{Q:α->Prop}{x}(h:Q x):uk Q (some x):=⟨(λ e=>nomatch e),fun _ e=>(by cases e;exact h)⟩
lemma Co {P:Prop}[Decidable P]{α}{Q:α->Prop}{a b:Option α}(h1:P->uk Q a)(h2:¬P->uk Q b):uk Q (if P then a else b):=by by_cases h:P<;>simp[h];{exact h1 h};{exact h2 h}
lemma qC {v l q}(hl:w2 v l)(hq:∀x∈q,w2 v x):∀x∈l::q,w2 v x:=λ _ hx=>(mC.mp hx).elim (λ e=>e▸hl) (hq _)
lemma yI {k I x:Nat}(o0:k<=3):kF k I x<=5:=by unfold kF;split<;>omega
lemma BH {e:Nat}(he:e<14):qG e<10:=(by decide +kernel:∀u:Fin 14,qG u.1<10) ⟨e,he⟩
lemma BG {gi:Fin 4}{e:Nat}(he:e<14):kZ gi e<10:=(by decide +kernel:∀g:Fin 4,∀u:Fin 14,kZ g u.1<10) gi ⟨e,he⟩
lemma Bo {gi:Fin 4}{i n:Nat}(hi:i<10)(hn:n<(kG gi i).length):(kG gi i).getD n 0<10:=by have h:∀g:Fin 4,∀u:Fin 10,∀j:Fin 5,j.1<(kG g u.1).length->(kG g u.1).getD j.1 0<10:=(by decide +kernel);have hl:∀g:Fin 4,∀u:Fin 10,(kG g u.1).length<5:=(by decide +kernel);exact h gi ⟨i,hi⟩ ⟨n,Nat.lt_trans hn (hl gi ⟨i,hi⟩)⟩ hn
lemma yX {gi:Fin 4}{i y:Nat}(hi:i<10)(hy:y∈kG gi i):y<10/\qR gi i y=true:=by have h:∀g:Fin 4,∀u:Fin 10,(kG g u.1).all (λ z=>decide (z<10)&&qR g u.1 z)=true:=(by decide +kernel);simpa[sA,sD] using List.all_eq_true.mp (h gi ⟨i,hi⟩) y hy
lemma CW {gi:Fin 4}{a b:Nat}(ha:a<10)(hb:b<10):(w4 gi a b).1<14:=(by decide +kernel:∀g:Fin 4,∀u v:Fin 10,(w4 g u.1 v.1).1<14) gi ⟨a,ha⟩ ⟨b,hb⟩
lemma qY (x j y:Nat):kE x j 0+y=kE x j y:=by unfold kE;omega
lemma qW (x j y:Nat):kB x j 0+y=kB x j y:=by unfold kB;omega
lemma qN (s e y:Nat):kQ s e 0+y=kQ s e y:=by unfold kQ;omega
lemma CS (t y:Nat):kV t 0+y=kV t y:=by unfold kV;omega
lemma qX {x j:Nat}(hx:x<10)(hj:j<5):kE x j 0+10<=1940:=by unfold kE;omega
lemma qV {x j:Nat}(hx:x<10)(hj:j<5):kB x j 0+10<=1940:=by unfold kB;omega
lemma qL {s e:Nat}(hs:s<2)(he:e<14):kQ s e 0+10<=1940:=by unfold kQ;omega
lemma CR {t:Nat}(ht:t<3):kV t 0+10<=1940:=by unfold kV;omega
lemma vX (x j:Nat):kE x j 0 %10=0:=by unfold kE;omega
lemma vW (x j:Nat):kB x j 0 %10=0:=by unfold kB;omega
lemma uX (s e:Nat):kQ s e 0 %10=0:=by unfold kQ;omega
lemma yO {v a b x p}(hb:qE v a b)(h:gB a b x p=true):v x=p:=by unfold gB at h;simp only[bR,qU,BL] at h;split at h<;>rename_i c<;>[exact hb.1 x p (kd.mp c) (by simpa using h);exact hb.2 x p (by rw[kd,nL] at c;exact c) (by simpa using h)]
lemma uz {v a b x}(hb:qE v a b)(hx:x<1940)(hv:v x=true)(ht:a.testBit (Nat.mul 2 x)=true):False:=by have:=hb.1 x false hx (by simpa using ht);rw[hv] at this;cases this
lemma Ar {v a b x}(hb:qE v a b)(hx:x<1940)(hv:v x=false)(ht:a.testBit ((Nat.mul 2 x).add 1)=true):False:=by have:=hb.1 x true hx (by simpa using ht);rw[hv] at this;cases this
lemma xC {v a b x p}(hb:qE v a b)(hv:v x=p)(hg:gB a b x (!p)=true):False:=by have:=yO hb hg;rw[hv] at this;cases p<;>cases this
lemma Ch {v a b x p}(hb:qE v a b)(hv:v x=p):qE v (AP a b x p).1 (AP a b x p).2:=by unfold AP;simp only[bR,BL];split<;>rename_i c;{refine⟨fun y q hy h=>?_,hb.2⟩;simp only[wX,vH,xE,xD,tO,sL,oM,t2,sO,sD] at h;rcases h with h1|h2;{exact hb.1 y q hy h1};{have ex:x=y:=(by cases p<;>cases q<;>simp[Bool.toNat] at h2<;>omega);have ep:p=q:=(by cases p<;>cases q<;>simp[Bool.toNat] at h2 ⊢<;>omega);subst ex;subst ep;exact hv}};{refine⟨hb.1,fun y q hy h=>?_⟩;rw[kd,nL] at c;simp only[wX,vH,xE,xD,kP,tO,sL,oM,t2,sO,sD] at h;rcases h with h1|h2;{exact hb.2 y q hy h1};{have ex:x=y:=(by cases p<;>cases q<;>simp[Bool.toNat] at h2<;>omega);have ep:p=q:=(by cases p<;>cases q<;>simp[Bool.toNat] at h2 ⊢<;>omega);subst ex;subst ep;exact hv}}
lemma uV' {x:Nat}(h:x≠0):∃k,x.testBit k=true:=by by_contra hn;push Not at hn;apply h;apply Nat.eq_of_testBit_eq;intro k;simp[B5 (hn k)]
lemma uV {x:Nat}(h:!(x.beq 0)=true):∃k,x.testBit k=true:=by cases hx:x.beq 0;{exact uV' (qQ.mp hx)};{rw[hx] at h;cases h}
lemma wE {n k:Nat}(hl:n<2^20)(o0:¬k<20):n.testBit k=false:=Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by omega) (by omega:20<=k)))
lemma Bq (k:Nat):zH.testBit k=decide (k<20):=by by_cases o0:k<20;{exact ((by decide +kernel:∀u:Fin 20,zH.testBit u.1=true) ⟨k,o0⟩).trans (by simp[o0])};{simp[o0,wE (by decide +kernel:zH<2^20) o0]}
lemma uq (k:Nat):ut.testBit k=decide (k<20/\k %2=0):=by by_cases o0:k<20;{simpa[o0] using (by decide +kernel:∀u:Fin 20,ut.testBit u.1=decide (u.1 %2=0)) ⟨k,o0⟩};{simp[o0,wE (by decide +kernel:ut<2^20) o0]}
lemma uK (k:Nat):us.testBit k=decide (k<20/\k %2=1):=by by_cases o0:k<20;{simpa[o0] using (by decide +kernel:∀u:Fin 20,us.testBit u.1=decide (u.1 %2=1)) ⟨k,o0⟩};{simp[o0,wE (by decide +kernel:us<2^20) o0]}
lemma BP (gi:Fin 4){c:Nat}(hc:c<16)(k:Nat):(B8 gi c).testBit k=(decide (k<20/\k %2=0)&&(yN gi c).testBit (k/2)):=by by_cases o0:k<20;{simpa[o0] using (by decide +kernel:∀g:Fin 4,∀a:Fin 16,∀u:Fin 20,(B8 g a.1).testBit u.1=(decide (u.1 %2=0)&&(yN g a.1).testBit (u.1/2))) gi ⟨c,hc⟩ ⟨k,o0⟩};{simp[o0,wE ((by decide +kernel:∀g:Fin 4,∀a:Fin 16,B8 g a.1<2^20) gi ⟨c,hc⟩) o0]}
lemma CZ (gi:Fin 4){c:Nat}(hc:c<16)(k:Nat):(B7 gi c).testBit k=(decide (k<20/\k %2=1)&&(yN gi c).testBit (k/2)):=by by_cases o0:k<20;{simpa[o0] using (by decide +kernel:∀g:Fin 4,∀a:Fin 16,∀u:Fin 20,(B7 g a.1).testBit u.1=(decide (u.1 %2=1)&&(yN g a.1).testBit (u.1/2))) gi ⟨c,hc⟩ ⟨k,o0⟩};{simp[o0,wE ((by decide +kernel:∀g:Fin 4,∀a:Fin 16,B7 g a.1<2^20) gi ⟨c,hc⟩) o0]}
lemma Cy (gi:Fin 4){i:Nat}(hi:i<10)(k:Nat):(BZ gi i).testBit k=(decide (k<20/\k %2=0)&&qR gi i (k/2)):=by by_cases o0:k<20;{simpa[o0] using (by decide +kernel:∀g:Fin 4,∀a:Fin 10,∀u:Fin 20,(BZ g a.1).testBit u.1=(decide (u.1 %2=0)&&qR g a.1 (u.1/2))) gi ⟨i,hi⟩ ⟨k,o0⟩};{simp[o0,wE ((by decide +kernel:∀g:Fin 4,∀a:Fin 10,BZ g a.1<2^20) gi ⟨i,hi⟩) o0]}
lemma Bj (gi:Fin 4){i:Nat}(hi:i<10)(k:Nat):(BY gi i).testBit k=(decide (k<20/\k %2=1)&&qR gi i (k/2)):=by by_cases o0:k<20;{simpa[o0] using (by decide +kernel:∀g:Fin 4,∀a:Fin 10,∀u:Fin 20,(BY g a.1).testBit u.1=(decide (u.1 %2=1)&&qR g a.1 (u.1/2))) gi ⟨i,hi⟩ ⟨k,o0⟩};{simp[o0,wE ((by decide +kernel:∀g:Fin 4,∀a:Fin 10,BY g a.1<2^20) gi ⟨i,hi⟩) o0]}
lemma zM (a v k:Nat):(kY a v).testBit k=(decide (k<20)&&a.testBit (2*v+k)):=by unfold kY;simp only[vo,BX,xD,tA,tR,Bq,Bool.and_comm]
lemma qJ {a v k:Nat}(h:(kY a v).testBit k=true):k<20/\a.testBit (2*v+k)=true:=by simpa[zM,sA,sD] using h
lemma xR (b k:Nat):(xS b).testBit k=if k<20 then b.testBit (if k %2=0 then k+1 else k-1) else false:=by unfold xS;simp only[wX,vH,vo,BX,tO,tL,tA,tR,uq];by_cases o0:k<20;{simp only[o0,iT];by_cases hp:k %2=0;{simp[hp,Nat.add_comm 1 k];intro h1 _ h2 h3;omega};{have h1:k>=1:=(by omega);have h2:k-1<20/\(k-1) %2=0:=(by omega);simp[hp,h1,h2]}};{simp[o0];intro h1 _ h2;omega}
lemma qP {v a b u w}(hb:qE v a b)(hu:u+10<=1940)(hw:w+10<=1940)(he:∀y<10,v (u+y)=v (w+y))(hc:un a u w=true):False:=by unfold un at hc;simp only[bN] at hc;obtain⟨k,o0⟩:=uV hc;simp only[vo,tA,sA] at o0;obtain⟨yj,h1⟩:=qJ o0.1;simp only[xR,yj,iT] at o0;obtain⟨_,h2⟩:=qJ o0.2;let y:=k/2;have hy:y<10:=(by omega);by_cases hp:k %2=0;{simp only[hp,iT] at h2;have w1:=hb.1 (u+y) false (by omega) ((by simp[Bool.toNat,y];omega:2*u+k=2*(u+y)+false.toNat)▸h1);have w2:=hb.1 (w+y) true (by omega) ((by simp[Bool.toNat,y];omega:2*w+(k+1)=2*(w+y)+true.toNat)▸h2);have:=he y hy;rw[w1,w2] at this;cases this};{simp only[hp,iF] at h2;have w1:=hb.1 (u+y) true (by omega) ((by simp[Bool.toNat,y];omega:2*u+k=2*(u+y)+true.toNat)▸h1);have w2:=hb.1 (w+y) false (by omega) ((by simp[Bool.toNat,y];omega:2*w+(k-1)=2*(w+y)+false.toNat)▸h2);have:=he y hy;rw[w1,w2] at this;cases this}
lemma kD {c:Bool}{α}{Q:α->Prop}{e t:Option α}(h1:c=true->uk Q t)(h2:c=false->uk Q e):uk Q (c.rec e t):=by cases c<;>[exact h2 rfl;exact h1 rfl]
lemma kX {c:Bool}{α}{Q:α->Prop}{e t:Option α}(ht:c=true->uk Q t)(he:uk Q e):uk Q (if c=true then t else e):=Co ht λ _=>he
lemma uy {α β}{Q:α->Prop}{R:β->Prop}{o:Option α}{f:α->Option β}(ho:uk Q o)(hf:∀x,Q x->uk R (f x)):uk R (o.rec none f):=by cases o with|none=>exact⟨(λ _=>ho.1 rfl),fun _ e=>nomatch e⟩|some x=>exact hf x (ho.2 x rfl)
lemma Bh {n:Nat}(h:n.beq 0=false):∃k,n.testBit k=true:=uV' (qQ.mp h)
lemma vP {v a b u m}(hb:qE v a b)(hu:u+10<=1940)(hm20:∀k,20<=k->m.testBit k=false)(hmok:∀y<10,∀q:Bool,m.testBit (2*y+q.toNat)=true->v (u+y)=q):uk (λ a'=>qE v a' b) (xB a u m):=by refine kD (λ _=>uu ⟨fun x p hx ht=>?_,hb.2⟩) λ hc=>⟨fun _=>?_,fun _ e=>nomatch e⟩;{simp only[wX,vH,xD,tO,tL,sO,sA,sD] at ht;rcases ht with h1|⟨hge,h2⟩;{exact hb.1 x p hx h1};have hlt:2*x+p.toNat-2*u<20:=(by by_contra hg;rw[hm20 _ (by omega)] at h2;cases h2);have hxu:u<=x:=(by cases p<;>simp[Bool.toNat] at hge<;>omega);let y:=x-u;have hy:y<10:=(by cases p<;>simp[Bool.toNat] at hlt<;>omega);exact (by omega:u+y=x)▸hmok y hy p ((by cases p<;>simp[Bool.toNat,y]<;>omega:2*x+p.toNat-2*u=2*y+p.toNat)▸h2)};{obtain⟨k,o0⟩:=Bh hc;simp only[vo,tA,sA] at o0;obtain⟨yj,h1⟩:=qJ o0.1;simp only[xR,yj,iT] at o0;let y:=k/2;have hy:y<10:=(by omega);by_cases hp:k %2=0;{simp only[hp,iT] at o0;have w1:=hb.1 (u+y) false (by omega) ((by simp[Bool.toNat,y];omega:2*u+k=2*(u+y)+false.toNat)▸h1);have w2:=hmok y hy true ((by simp[Bool.toNat,y];omega:k+1=2*y+true.toNat)▸o0.2);rw[w1] at w2;cases w2};{simp only[hp,iF] at o0;have w1:=hb.1 (u+y) true (by omega) ((by simp[Bool.toNat,y];omega:2*u+k=2*(u+y)+true.toNat)▸h1);have w2:=hmok y hy false ((by simp[Bool.toNat,y];omega:k-1=2*y+false.toNat)▸o0.2);rw[w1] at w2;cases w2}}
lemma BO (m n a k:Nat):(xc m n a).testBit k=(a.testBit k||(decide (k<2*n/\k %2=0)&&m.testBit (k/2))):=by induction n generalizing a with| zero=>simp[xc]| succ n ih=>{unfold xc at ih ⊢;dsimp only;rw[ih];simp only[bR,qU];by_cases hm:m.testBit n=true;{simp only[hm,iT,wX,vH,xD,tO,sL,oM,t2];by_cases o0:k=2*n;{subst o0;simp[hm]};have he:decide (k<2*(n+1)/\k %2=0)=decide (k<2*n/\k %2=0):=(by simp only[decide_eq_decide];omega);have yd:decide (2*n=k)=false:=decide_eq_false (λ h=>o0 h.symm);simp[yd,he]};{simp only[hm];by_cases o0:k=2*n;{subst o0;simp[hm]};have he:decide (k<2*(n+1)/\k %2=0)=decide (k<2*n/\k %2=0):=(by simp only[decide_eq_decide];omega);simp[he]}}
lemma yK (m k:Nat):(ue m).testBit k=(decide (k<20/\k %2=0)&&m.testBit (k/2)):=by unfold ue;rw[BO];simp
lemma BN (m k:Nat):(qI m).testBit k=(decide (k<20/\k %2=1)&&m.testBit (k/2)):=by unfold qI;simp only[vH,tL,yK];by_cases o0:k<20/\k %2=1;{have h1:k>=1:=(by omega);have h2:k-1<20/\(k-1) %2=0:=(by omega);have h3:(k-1)/2=k/2:=(by omega);simp[o0,h1,h2,h3]};{simp only[o0,decide_false,Bool.false_and];exact B5 (λ hm=>by simp at hm;omega)}
lemma Ae {α}(xs ys:List α):BQ xs ys=xs++ys:=by induction xs with|nil=>rfl|cons h _ ih=>exact congrArg (h::·) ih
lemma zP {a bs c k}(h:(Am a bs c).testBit k=true):c.testBit k=true\/∃u∈bs,(kY a u).testBit k=true:=by induction bs generalizing c with|nil=>exact Or.inl h|cons u _ ih=>{rcases ih h with h1|⟨w,hw,ht⟩;{simp only[wX,tO,sO] at h1;exact h1.elim Or.inl λ h2=>Or.inr ⟨u,wK,h2⟩};{exact Or.inr ⟨w,vA _ hw,ht⟩}}
lemma A4 {uA a bs c k}(h:(A5 uA a bs c).testBit k=true):c.testBit k=true\/∃u∈bs,2*u<=k/\uA.testBit (k-2*u)=true:=by induction bs generalizing c with|nil=>exact Or.inl h|cons u _ ih=>{rcases ih h with h1|⟨w,hw,ht⟩;{simp only[bR] at h1;split at h1;{exact Or.inl h1};simp only[wX,vH,xD,tO,tL,sO,sA,sD] at h1;exact h1.elim Or.inl λ h2=>Or.inr ⟨u,wK,h2⟩};{exact Or.inr ⟨w,vA _ hw,ht⟩}}
lemma A7 {v b cs a d n}(hb:qE v a b)(y2:vK v cs):uk (λ p=>qE v p.1 b) (Ah cs a d n):=by induction cs generalizing a d n with|nil=>exact uu (Q:=λ p:Nat×Nat=>qE v p.1 b) hb|cons c r ih=>{rcases c with ⟨cm,bs⟩;have hc:=y2 (cm,bs) wK;have hr:vK v r:=λ q hq=>y2 q (vA _ hq);unfold Ah at ih ⊢;dsimp only;refine kD (λ _=>ih hb hr) λ _=>?_;have hu:∀k,(Am a bs 0).testBit k=true->k<20/\∀u∈bs,v (u+k/2)=decide (k %2=1):=(by intro k o0;rcases zP o0 with h0|⟨w,hw,hs⟩;{simp at h0};obtain⟨yj,ha⟩:=qJ hs;have hwc:=hc.1 w hw;refine⟨yj,fun u hu=>?_⟩;have hvw:=hb.1 (w+k/2) (decide (k %2=1)) (by omega) ((by by_cases hp:k %2=1<;>simp[hp,Bool.toNat]<;>omega:2*w+k=2*(w+k/2)+(decide (k %2=1)).toNat)▸ha);rw[hc.1 u hu |>.2.2 w hw (k/2) (by omega),hvw]);refine kD (λ _=>kD (λ _=>ih hb hr) λ _=>ih ⟨fun x q hx ht=>?_,hb.2⟩ hr) λ hcf=>⟨fun _=>?_,fun _ e=>nomatch e⟩;{simp only[wX,tO,sO] at ht;rcases ht with h0|hd;{exact hb.1 x q hx h0};rcases A4 hd with h0|⟨u,hu0,hge,hu1⟩;{simp at h0};obtain⟨yj,hv1⟩:=hu _ hu1;have huc:=hc.1 u hu0;have hxu:u<=x:=(by cases q<;>simp[Bool.toNat] at hge<;>omega);have h1:=hv1 u hu0;rwa[(by cases q<;>simp[Bool.toNat] at hge yj ⊢<;>omega:u+(2*x+q.toNat-2*u)/2=x),(by cases q<;>simp[Bool.toNat] at hge ⊢<;>omega:decide ((2*x+q.toNat-2*u) %2=1)=q)] at h1};{obtain⟨k,o0⟩:=Bh hcf;simp only[vo,tA,sA] at o0;rcases zP o0.1 with h0|⟨u0,hu0,_⟩;{simp at h0};obtain⟨yj,h1⟩:=hu k o0.1;simp only[xR,yj,iT] at o0;obtain⟨_,h2⟩:=hu _ o0.2;have v1:=h1 u0 hu0;have v2:=h2 u0 hu0;by_cases hp:k %2=0;{simp only[hp,iT] at v2;rw[(by omega:(k+1)/2=k/2),v1] at v2;have:(k+1) %2=1:=(by omega);simp[hp,this] at v2};{simp only[hp,iF] at v2;rw[(by omega:(k-1)/2=k/2),v1] at v2;have:k %2=1:=(by omega);have h0:(k-1) %2=0:=(by omega);simp[this,h0] at v2}}}
lemma Ca {v b ps a d n}(hb:qE v a b)(y0:wN v ps):uk (λ p=>qE v p.1 b) (Ag ps a d n):=by induction ps generalizing a d n with|nil=>exact uu (Q:=λ p:Nat×Nat=>qE v p.1 b) hb|cons p r ih=>{rcases p with ⟨u,w,m⟩;have hp:=y0 (u,w,m) wK;dsimp only at hp;have hr:wN v r:=λ q hq=>y0 q (vA _ hq);unfold Ag at ih ⊢;dsimp only;refine kD (λ _=>ih hb hr) λ _=>kD (λ _=>?_) λ hc=>⟨fun _=>?_,fun _ e=>nomatch e⟩;{have s1:qE v (a.lor (((kY a u).land us).shiftLeft (Nat.mul 2 w))) b:=⟨(λ x q hx ht=>by simp only[wX,vH,vo,xD,tO,tL,tA,uK,sO,sA,sD] at ht;rcases ht with h0|⟨hge,hs,h20,ho⟩;{exact hb.1 x q hx h0};have hq:q=true:=(by cases q;{simp[Bool.toNat] at hge ho;omega};rfl);subst hq;have hxw:w<=x:=(by simp[Bool.toNat] at hge;omega);let y:=x-w;have hy:y<10:=(by simp[Bool.toNat] at h20;omega);exact (by omega:w+y=x)▸hp.2.2 y hy (hb.1 (u+y) true (by omega) ((by simp[Bool.toNat,y];omega:2*u+(2*x+true.toNat-2*w)=2*(u+y)+true.toNat)▸(qJ hs).2))),hb.2⟩;have s2:∀a0,qE v a0 b->qE v (a0.lor (((kY a w).land ut).shiftLeft (Nat.mul 2 u))) b:=λ a0 ha0=>⟨(λ x q hx ht=>by simp only[wX,vH,vo,xD,tO,tL,tA,uq,sO,sA,sD] at ht;rcases ht with h0|⟨hge,hs,h20,he⟩;{exact ha0.1 x q hx h0};have hq:q=false:=(by cases q;rfl;{simp[Bool.toNat] at hge he;omega});subst hq;have hxu:u<=x:=(by simp[Bool.toNat] at hge;omega);let y:=x-u;have hy:y<10:=(by simp[Bool.toNat] at h20;omega);have w2:=hb.1 (w+y) false (by omega) ((by simp[Bool.toNat,y];omega:2*w+(2*x+false.toNat-2*u)=2*(w+y)+false.toNat)▸(qJ hs).2);cases hvx:v x;rfl;{have:=hp.2.2 y hy ((by omega:u+y=x).symm▸hvx);rw[w2] at this;cases this}),ha0.2⟩;have s12:qE v (a.lor ((((kY a u).land us).shiftLeft (Nat.mul 2 w)).lor (((kY a w).land ut).shiftLeft (Nat.mul 2 u)))) b:=(by have h':=s2 _ s1;rwa[show (a.lor (((kY a u).land us).shiftLeft (Nat.mul 2 w))).lor (((kY a w).land ut).shiftLeft (Nat.mul 2 u))=a.lor ((((kY a u).land us).shiftLeft (Nat.mul 2 w)).lor (((kY a w).land ut).shiftLeft (Nat.mul 2 u))) by simp only[wX,Nat.lor_assoc]] at h');exact kD (λ _=>kD (λ _=>ih s12 hr) λ _=>ih (s2 a hb) hr) λ _=>kD (λ _=>ih s1 hr) λ _=>ih hb hr};{obtain⟨k,o0⟩:=Bh hc;simp only[vo,vH,tA,tL,uK,uq,zM,sA,sD] at o0;obtain⟨⟨⟨yj,h1⟩,_,_⟩,hge1,⟨_,h2⟩,_,_⟩:=o0;let y:=k/2;have hy:y<10:=(by omega);have:=hp.2.2 y hy (hb.1 (u+y) true (by omega) ((by simp[Bool.toNat,y];omega:2*u+k=2*(u+y)+true.toNat)▸h1));rw[hb.1 (w+y) false (by omega) ((by simp[Bool.toNat,y];omega:2*w+(k-1)=2*(w+y)+false.toNat)▸h2)] at this;cases this}}
lemma Cb {v b cs em ps im f a d}(hb:qE v a b)(y2:vK v cs)(y0:wN v ps):uk (λ a'=>qE v a' b) (Ai cs em ps im f a d):=by induction f generalizing a d with|zero=>exact uu (Q:=λ a'=>qE v a' b) hb|succ f ih=>{unfold Ai at ih ⊢;dsimp only;exact uy (kD (λ _=>uu (Q:=λ p:Nat×Nat=>qE v p.1 b) hb) λ _=>A7 hb y2) λ p1 hp1=>kD (λ _=>uu (Q:=λ a'=>qE v a' b) hp1) λ _=>uy (Ca hp1 y0) λ p2 hp2=>kD (λ _=>uu (Q:=λ a'=>qE v a' b) hp2) λ _=>ih hp2}
lemma qF {v st}(hs:uo v st):uk (uo v) (kT st):=by rcases st with ⟨a,b,e,em,i,im,d⟩;exact kD (λ _=>uu hs) λ _=>uy (Cb hs.1 hs.2.1 hs.2.2) λ a' ha'=>uu ⟨ha',hs.2.1,hs.2.2⟩
lemma AM {v u w cs M B R}(h1:u+10<=1940)(hm1:u %10=0)(h2:w+10<=1940)(hm2:w %10=0)(hp:∀y<10,v (u+y)=v (w+y))(hcs:vK v cs)(hR:vK v R)(hB:∀x∈B,x+10<=1940/\x %10=0/\∀y<10,v (x+y)=v (u+y))(hM:∀k,M.testBit k=true->∃x∈B,x/10=k):vK v (xo (kH u) (kH w) ((kH u).lor (kH w)) u w cs M B R):=by induction cs generalizing M B R with| nil=>{intro c hc;simp only[xo] at hc;rcases mC.mp hc with rfl|hr;swap;{exact hR c hr};simp only[bR];set b1:=if (M.land (kH u)).beq 0=true then u::B else B;have hb1:∀x∈b1,x+10<=1940/\x %10=0/\∀y<10,v (x+y)=v (u+y):=λ x hx=>(by dsimp only[b1] at hx;split at hx;{rcases mC.mp hx with rfl|h';exact⟨h1,hm1,fun _ _=>rfl⟩;exact hB x h'};exact hB x hx);have hb2:∀x∈(if (M.land (kH w)).beq 0=true then w::b1 else b1),x+10<=1940/\x %10=0/\∀y<10,v (x+y)=v (u+y):=λ x hx=>(by split at hx;{rcases mC.mp hx with rfl|h';exact⟨h2,hm2,fun y hy=>(hp y hy).symm⟩;exact hb1 x h'};exact hb1 x hx);refine⟨fun x hx=>let ⟨hx1,hx2,hx3⟩:=hb2 x hx;⟨hx1,hx2,fun z hz y hy=>(hx3 y hy).trans (hb2 z hz |>.2.2 y hy).symm⟩,fun k o0=>?_⟩;simp only[wX,vH,kM,kH,tO,sL,oM,t2,sO,sD] at o0;have s1:∀x∈B,x∈b1:=λ x hx=>(by dsimp only[b1];split;{exact vA _ hx};exact hx);have s2:∀x∈b1,x∈(if (M.land (kH w)).beq 0=true then w::b1 else b1):=λ x hx=>(by split;{exact vA _ hx};exact hx);have hpk:∀z,(M.land (kH z)).beq 0≠true->∃x∈B,x/10=z/10:=λ z hz=>(by obtain⟨j,hj⟩:=Bh (B5 hz);simp only[vo,vH,kM,kH,tA,sL,oM,t2,sA,sD] at hj;obtain⟨x,hx,hxk⟩:=hM j hj.1;exact⟨x,hx,hxk.trans hj.2.symm⟩);rcases o0 with ha|(rfl|rfl);{obtain⟨x,hx,hxk⟩:=hM k ha;exact⟨x,s2 x (s1 x hx),hxk⟩};{by_cases hz:(M.land (kH u)).beq 0=true;{exact⟨u,s2 u (by dsimp only[b1];simp only[hz,iT];exact wK),rfl⟩};{obtain⟨x,hx,hxk⟩:=hpk u hz;exact⟨x,s2 x (s1 x hx),hxk⟩}};{by_cases hz:(M.land (kH w)).beq 0=true;{exact⟨w,by simp only[hz,iT];exact wK,rfl⟩};{obtain⟨x,hx,hxk⟩:=hpk w hz;exact⟨x,s2 x (s1 x hx),hxk⟩}}}| cons c r ih=>{rcases c with ⟨cm,cb⟩;have hc:=hcs (cm,cb) wK;have hr:vK v r:=λ q hq=>hcs q (vA _ hq);unfold xo at ih ⊢;dsimp only;cases hnz:(cm.land ((kH u).lor (kH w))).beq 0;{obtain⟨k,o0⟩:=Bh hnz;simp only[vo,wX,vH,kM,kH,tA,tO,sL,oM,t2,sA,sO,sD] at o0;obtain⟨z0,hz0,hzk⟩:=hc.2 k o0.1;have hze:∀y<10,v (z0+y)=v (u+y):=(by have hzm:=hc.1 z0 hz0 |>.2.1;rcases o0.2 with hu|hw;{have:z0=u:=(by omega);subst this;intro _ _;rfl};{have:z0=w:=(by omega);subst this;intro y hy;exact (hp y hy).symm});refine ih hr hR (λ x hx=>?_) λ j hj=>?_;{rw[Ae,Bt] at hx;rcases hx with hcb|hab;{have hxc:=hc.1 x hcb;exact⟨hxc.1,hxc.2.1,fun y hy=>(hxc.2.2 z0 hz0 y hy).trans (hze y hy)⟩};exact hB x hab};{simp only[wX,tO,sO] at hj;rw[Ae];rcases hj with ha|hcm;{obtain⟨x,hx,hxj⟩:=hM j ha;exact⟨x,CB _ hx,hxj⟩};{obtain⟨x,hx,hxj⟩:=hc.2 j hcm;exact⟨x,CE _ hx,hxj⟩}}};{exact ih hr (λ q hq=>(mC.mp hq).elim (λ e=>e▸hc) (hR q)) hB hM}}
lemma qS {v cs em u w}(h:vK v cs)(h1:u+10<=1940)(hm1:u %10=0)(h2:w+10<=1940)(hm2:w %10=0)(hp:∀y<10,v (u+y)=v (w+y)):vK v (qH cs em u w).1:=by unfold qH;simp only[bR];split;{exact h};exact AM h1 hm1 h2 hm2 hp h (λ _ h=>nomatch h) (λ _ h=>nomatch h) (λ _ h=>by simp at h)
lemma AL {v ps im u w}(y0:wN v ps)(h1:u+10<=1940)(h2:w+10<=1940)(hp:∀y<10,v (u+y)=true->v (w+y)=true):wN v (yM ps im u w).1:=by unfold yM;simp only[bR];split;{exact y0};intro q hq;rcases mC.mp hq with rfl|h';exact⟨h1,h2,hp⟩;exact y0 q h'
lemma yL {v a b x y n}(hb:qE v a b)(hx:x<10)(hn:n<=5)(hy:y<10)(h:wv a x y n=true):∃j<n,v (kE x j y)=true:=by induction n with| zero=>simp[wv] at h| succ n ih=>{unfold wv at ih h;dsimp only at h;rw[bO,qU] at h;simp only[sO] at h;rcases h with h1|h2;{exact⟨n,by omega,hb.1 (kE x n y) true (by unfold kE;omega) (by simpa using h1)⟩};{obtain⟨j,hj,hv⟩:=ih (by omega) h2;exact⟨j,by omega,hv⟩}}
lemma AK {v a b e z n}(hb:qE v a b)(h:xl a b e z n=true):∃u<n,u≠z/\v (xI e u)=true:=by induction n with| zero=>simp[xl] at h| succ n ih=>{unfold xl at ih h;dsimp only at h;rw[bO,bA,bN] at h;simp only[sO,sA,sN,qQ] at h;rcases h with ⟨yd,hg⟩|h2;{exact⟨n,by omega,yd,yO hb hg⟩};{obtain⟨u,hu,yd,hv⟩:=ih h2;exact⟨u,by omega,yd,hv⟩}}
lemma x4 {C:OC}{v a b u w}(hO:uf C v)(hb:qE v a b)(h:yA a b u w=true):v (uR u w)=false:=by unfold yA at h;simp only[bA,bO,bN] at h;simp only[sA,sO,kd,sN,qQ] at h;obtain⟨⟨⟨hu,hw⟩,yd⟩,h1|h2⟩:=h;{exact (hO.on u w hu hw yd).2 (yO hb h1) |>.2};{rw[(by unfold uR;omega:uR u w=uR w u)];exact (hO.on w u hw hu yd.symm).2 (yO hb h2) |>.2}
lemma zR {C:OC}{v a b u w}(hO:uf C v)(hb:qE v a b)(h:zn a b u w=true):v (uF u w)=false:=by unfold zn at h;simp only[bA,bO,bN] at h;simp only[sA,sO,kd,sN,qQ] at h;obtain⟨⟨⟨hu,hw⟩,yd⟩,h1|h2⟩:=h;{exact (hO.on u w hu hw yd).1 (yO hb h1)};{exact (hO.on w u hw hu yd.symm).2 (yO hb h2) |>.1}
lemma vB {C:OC}{v a b e x j}(hO:uf C v)(hb:qE v a b)(h:vV C a b e x j=true):v (uY e x j)=false:=by unfold vV at h;simp only[bA,bO,qU,ki] at h;simp only[sO,sA,kd] at h;rcases h with h0|⟨⟨⟨he,hx⟩,hj⟩,h1⟩;{exact yO hb h0};{have ye:j<5:=Nat.lt_of_lt_of_le hj (yI hO.o0);cases hv:v (uY e x j);{rfl};{have ha:=(hO.oo e x j he hx hj).1 hv;rcases h1 with (hL|hR0)|hR1;{exact (uz hb (by unfold kL;omega) ha.1 hL).elim};{exact (xC hb ha.2.1 hR0).elim};{exact (xC hb ha.2.2 hR1).elim}}}
lemma yB {C:OC}{v a b x j}(hO:uf C v)(hb:qE v a b)(yf:C.io=qI C.I)(h:yC C a b x j=true):v (uW x j)=false:=by unfold yC at h;simp only[bA,bO,bN,qU,ki] at h;simp only[sO,sA,kd] at h;rcases h with h0|⟨⟨hx,hj⟩,h1⟩;{exact yO hb h0};{have ye:j<5:=Nat.lt_of_lt_of_le hj (yI hO.o0);cases hv:v (uW x j);{rfl};{rcases h1 with hL|hO1;{exact (uz hb (by unfold kL;omega) ((hO.ov x j hx hj).1 hv) hL).elim};{obtain⟨k0,hk0⟩:=uV hO1;simp only[vo,AS,vH,xE,xD,tA,tX,uK,yf,BN,sL,oM,t2,sA,sD] at hk0;obtain⟨⟨hs,yj,hodd⟩,hxr⟩:=hk0;let y:=k0/2;have hy:y<10:=(by omega);have hiy:kJ C.I y=true:=(by unfold kJ;cases hI:C.I.testBit y<;>simp[hI,yj,hodd,y] at hxr ⊢);have hxy:x≠y:=(by intro he;subst he;have o0:2*y+1=k0:=(by omega);simp[yj,hodd,o0,y] at hxr);have hop:=hb.1 (kB x j y) true (by unfold kB;omega) ((by unfold kB;simp[Bool.toNat,y];omega:2*kB x j 0+k0=2*kB x j y+true.toNat)▸(qJ hs).2);have hnf:=(hO.og x j y hx hj hy hiy hxy hop).1;rw[hv] at hnf;cases hnf}}}
lemma yD {C:OC}{v a b x j}(hO:uf C v)(hb:qE v a b)(h:yE C a b x j=true):v (xP x j)=false:=by unfold yE at h;simp only[bA,bO,bN,qU,ki] at h;simp only[sO,sA,kd] at h;rcases h with h0|⟨⟨hx,hj⟩,h1⟩;{exact yO hb h0};{have ye:j<5:=Nat.lt_of_lt_of_le hj (yI hO.o0);cases hv:v (xP x j);{rfl};{have hem:=(hO.ov x j hx hj).2 hv;rcases h1 with hL|hO1;{exact (uz hb (by unfold kL;omega) hem.1 hL).elim};{obtain⟨k0,hk0⟩:=uV hO1;simp only[vo,tA,uK,sA,sD] at hk0;obtain⟨hs,yj,hodd⟩:=hk0;let y:=k0/2;have hy:y<10:=(by omega);have hop:=hb.1 (kB x j y) true (by unfold kB;omega) ((by unfold kB;simp[Bool.toNat,y];omega:2*kB x j 0+k0=2*kB x j y+true.toNat)▸(qJ hs).2);rw[hem.2 y hy] at hop;cases hop}}}
lemma Bz {C:OC}{v a b vr}(hO:uf C v)(hb:qE v a b)(hr:vr<1050)(hw:v vr=true)(hf:Ay C a b vr=true):False:=by unfold Ay at hf;rcases kI hf with ⟨h50,hf⟩|⟨h50,hf⟩;{rw[kd] at h50;simp only[bA,bO,bN,qU,ki,sA,sO,kd,sN,qQ,yJ,xE,kP,kM,kO] at hf;set x:=vr/5;set j:=vr %5;have ye:j<5:=(by omega);rw[(by unfold kL;omega:vr=kL x j)] at hw;rcases hf.2 with (⟨hj0,hp⟩|hs)|⟨⟨hjk,hni⟩,hhm⟩;{exact uz hb (by unfold kL;omega) (hO.o3 x (j-1) hf.1.1 (by omega) (by simpa[Nat.sub_add_cancel (by omega:1<=j)] using hw)) hp};{exact uz hb (by unfold kE;omega) (hO.o2 x j hf.1.1 hf.1.2 hw) hs};{exact Ar hb (by unfold vY;omega) (by cases hh:v (vY x);{rfl};{have:=hO.oc x hf.1.1 hni hh;rw[<-hjk,hw] at this;cases this}) hhm}};{rw[kz] at h50;rcases kI hf with ⟨jp,hf⟩|⟨jp,hf⟩;{rw[kd] at jp;simp only[bA,bO,qU,ki,sA,sO,kd,kP,kM,kO] at hf;set x:=(vr-50)/10/5;set j:=(vr-50)/10 %5;set y:=(vr-50) %10;have ye:j<5:=(by omega);rw[(by unfold kE;omega:vr=kE x j y)] at hw;rcases hf.2 with hL|hC;{exact uz hb (by unfold kL;omega) (hO.o4 x j y hf.1.1.1 hf.1.1.2 hf.1.2 hw) hL};{exact uz hb (by unfold vN;omega) (hO.o5 x j y hf.1.1.1 hf.1.1.2 hf.1.2 hw) hC}};{rw[kz] at jp;simp only[bA,bO,bN,qU,ki,sA,sO,kd,sN,qQ,kP,kM,kO] at hf;set x:=(vr-550)/10/5;set j:=(vr-550)/10 %5;set y:=(vr-550) %10;have ye:j<5:=(by omega);rw[(by unfold kB;omega:vr=kB x j y)] at hw;rcases hf.2 with (hL|hEm)|⟨⟨hiy,yd⟩,BB⟩;{exact uz hb (by unfold kL;omega) (hO.of x j y hf.1.1.1 hf.1.1.2 hf.1.2 hw) hL};{have:=((hO.ov x j hf.1.1.1 hf.1.1.2).2 (yO hb hEm)).2 y hf.1.2;rw[hw] at this;cases this};{have hin:=hO.og x j y hf.1.1.1 hf.1.1.2 hf.1.2 hiy yd hw;rcases BB with (hFr|hOt)|hCf;{exact xC hb hin.1 hFr};{obtain⟨k0,hk0⟩:=uV' hOt;simp only[vo,AS,vH,xE,xD,tA,tX,uK,sL,oM,t2,sA,sD] at hk0;obtain⟨⟨hs,yj,hodd⟩,hxr⟩:=hk0;let d:=k0/2;have hd:d<10:=(by omega);have hdy:d≠y:=(by intro he;have o0:2*y+1=k0:=(by omega);simp[yj,hodd,o0] at hxr);have h2:=hb.1 (kB x j d) true (by unfold kB;omega) ((by unfold kB;simp[Bool.toNat,d];omega:2*kB x j 0+k0=2*kB x j d+true.toNat)▸(qJ hs).2);rw[hin.2.1 d hd hdy] at h2;cases h2};{exact qP hb (qX hf.1.1.1 ye) (qV hf.1.2 (by omega)) (λ d hd=>by rw[qY,qW];exact hin.2.2 d hd) hCf}}}}
lemma By {C:OC}{v a b vr}(hO:uf C v)(hb:qE v a b)(hr1:1050<=vr)(hr2:vr<3340)(hw:v vr=true)(hf:Ax C a b vr=true):False:=by unfold Ax at hf;rcases kI hf with ⟨j5,hf⟩|⟨j5,hf⟩;{rw[kd] at j5;rcases kI hf with ⟨_,hf⟩|⟨jl,hf⟩;{cases hf};rw[kz] at jl;rcases kI hf with ⟨jh,hf⟩|⟨jh,hf⟩;{rw[kd] at jh;simp only[bA,bO,bN,qU,ki,sA,sO,kd,sN,qQ,kP,kM,kO] at hf;set t:=(vr-1180)/100;set x:=(vr-1180) %100/10;set y:=(vr-1180) %100 %10;rw[(by unfold AE;omega:vr=AE t x y)] at hw;have hd:=hO.o9 t x y hf.1.1.1.1 hf.1.1.1.2 hf.1.1.2 hf.1.2 hw;have o0:=hO.o0;rcases hf.2 with h1|h2;{exact uz hb (by unfold kV;omega) hd.1 h1};{exact Ar hb (by unfold kV;omega) hd.2 h2}};{rw[kz] at jh;rcases kI hf with ⟨_,hf⟩|⟨ji,hf⟩;{cases hf};rw[kz] at ji;rcases kI hf with ⟨jj,hf⟩|⟨jj,hf⟩;{rw[kd] at jj;simp only[bA,bO,bN,qU,ki,sA,kd,sN,kP,xE] at hf;set x:=vr-1500;rw[(by unfold vY;omega:vr=vY x)] at hw;exact Ar hb (by unfold kL;omega) (hO.oc x hf.1.1.1 hf.1.1.2 hw) hf.2};{rw[kz] at jj;rcases kI hf with ⟨jk,hf⟩|⟨_,hf⟩;swap;{cases hf};rw[kd] at jk;simp only[bA,bO,bN,qU,ki,sA,sO,kd,sN,kP,kM,kO] at hf;set t:=(vr-1510)/50;set x:=(vr-1510) %50/5;set j:=(vr-1510) %50 %5;have ye:j<5:=(by omega);rw[(by unfold yP;omega:vr=yP t x j)] at hw;have hr:=hO.od t x j hf.1.1.1.1 hf.1.1.1.2 hf.1.1.2 hf.1.2 hw;rcases hf.2 with hL|hC;{exact uz hb (by unfold kL;omega) hr.1 hL};{obtain⟨k0,hk0⟩:=uV' (qQ.mp hC);simp only[vo,vH,tA,tL,uK,uq,sA,sD] at hk0;obtain⟨⟨hs1,yj,hodd⟩,hge1,hs2,_,_⟩:=hk0;let y:=k0/2;have hy:y<10:=(by omega);have o0:=hO.o0;have w1:=hb.1 (kV t y) true (by unfold kV;omega) ((by unfold kV;simp[Bool.toNat,y];omega:2*kV t 0+k0=2*kV t y+true.toNat)▸(qJ hs1).2);have w2:=hb.1 (kE x j y) false (by unfold kE;omega) ((by unfold kE;simp[Bool.toNat,y];omega:2*kE x j 0+(k0-1)=2*kE x j y+false.toNat)▸(qJ hs2).2);have:=hr.2 y hy w1;rw[w2] at this;cases this}}}};{rw[kz] at j5;simp only[bA,bO,qU,ki,sA,sO,kd,kP,kM,kO] at hf;set s:=(vr-1940)/50/14;set e:=(vr-1940)/50 %14;set x:=(vr-1940) %50/5;set j:=(vr-1940) %50 %5;have ye:j<5:=(by omega);rw[(by unfold uC;omega:vr=uC s e x j)] at hw;have hr:=hO.oj s e x j hf.1.1.1.1 hf.1.1.1.2 hf.1.1.2 hf.1.2 hw;rcases hf.2 with (((((hL|hE1)|hE2)|hFr)|hAf)|hC1)|hC2;{exact uz hb (by unfold kL;omega) hr.1 hL};{exact uz hb (by unfold kQ;omega) hr.2.1 hE1};{exact Ar hb (by unfold kQ;omega) hr.2.2.1 hE2};{exact xC hb hr.2.2.2.1 hFr};{exact xC hb hr.2.2.2.2.1 hAf};{exact qP hb (qX hf.1.1.2 ye) (qL hf.1.1.1.1 hf.1.1.1.2) (λ y hy=>by rw[qY,qN];exact hr.2.2.2.2.2.1 y hy) hC1};{exact qP hb (qV hf.1.1.2 ye) (qL (by omega) hf.1.1.1.2) (λ y hy=>by rw[qW,qN];exact hr.2.2.2.2.2.2 y hy) hC2}}
lemma Bx {C:OC}{v a b vr}(hO:uf C v)(hb:qE v a b)(yf:C.io=qI C.I)(hr1:3340<=vr)(hr2:vr<6688)(hw:v vr=true)(hf:Aw C a b vr=true):False:=by unfold Aw at hf;rcases kI hf with ⟨jb,hf⟩|⟨jb,hf⟩;{rw[kd] at jb;simp only[kP,kM,kO] at hf;have:=yB hO hb yf hf;rw[(by unfold uW;omega:vr=uW ((vr-3340)/5) ((vr-3340) %5))] at hw;rw[hw] at this;cases this};{rw[kz] at jb;rcases kI hf with ⟨jc,hf⟩|⟨jc,hf⟩;{rw[kd] at jc;simp only[kP,kM,kO] at hf;have:=yD hO hb hf;rw[(by unfold xP;omega:vr=xP ((vr-3390)/5) ((vr-3390) %5))] at hw;rw[hw] at this;cases this};{rw[kz] at jc;rcases kI hf with ⟨jd,hf⟩|⟨jd,hf⟩;{rw[kd] at jd;simp only[bA,bO,qU,ki,sA,sO,kd,kP,kM,kO] at hf;set u:=(vr-3440)/14;set w:=(vr-3440) %14;rw[(by unfold zZ;omega:vr=zZ u w)] at hw;have hg:=(hO.om u w hf.1.1 hf.1.2).1 hw;rcases hf.2 with ((h1|h2)|h3)|h4;{exact xC hb hg.1 h1};{have:=x4 hO hb h2;rw[hg.1] at this;cases this};{exact qP hb (qL (by omega) (by omega)) (qL (by omega) hf.1.2) (λ y hy=>by rw[qN,qN];exact hg.2.1 y hy) h3};{exact qP hb (qL (by omega) (by omega)) (qL (by omega) hf.1.2) (λ y hy=>by rw[qN,qN];exact hg.2.2 y hy) h4}};{rw[kz] at jd;rcases kI hf with ⟨je,hf⟩|⟨je,hf⟩;{rw[kd] at je;simp only[bA,bO,qU,ki,sA,sO,kd,kP,kM,kO] at hf;set u:=(vr-3636)/14;set w:=(vr-3636) %14;rw[(by unfold Aa;omega:vr=Aa u w)] at hw;have hg:=(hO.om u w hf.1.1 hf.1.2).2 hw;rcases hf.2 with ((h1|h2)|h3)|h4;{exact xC hb hg.1 h1};{have:=x4 hO hb h2;rw[hg.1] at this;cases this};{exact qP hb (qL (by omega) (by omega)) (qL (by omega) hf.1.2) (λ y hy=>by rw[qN,qN];exact hg.2.1 y hy) h3};{exact qP hb (qL (by omega) (by omega)) (qL (by omega) hf.1.2) (λ y hy=>by rw[qN,qN];exact hg.2.2 y hy) h4}};{rw[kz] at je;rcases kI hf with ⟨jf,hf⟩|⟨jf,hf⟩;{rw[kd] at jf;simp only[bA,bO,bN,qU,ki,sA,kd,kP,kM,kO] at hf;rw[(by unfold uR;omega:vr=uR ((vr-3832)/14) ((vr-3832) %14))] at hw;have:=x4 hO hb hf.2;rw[hw] at this;cases this};{rw[kz] at jf;rcases kI hf with ⟨jg,hf⟩|⟨jg,hf⟩;{rw[kd] at jg;simp only[kP,kM,kO] at hf;rw[(by unfold uF;omega:vr=uF ((vr-4028)/14) ((vr-4028) %14))] at hw;have:=zR hO hb hf;rw[hw] at this;cases this};{rw[kz] at jg;rcases kI hf with ⟨j8,hf⟩|⟨j8,hf⟩;{rw[kd] at j8;simp only[kP,kM,kO] at hf;rw[(by unfold uY;omega:vr=uY ((vr-4224)/50) ((vr-4224) %50/5) ((vr-4224) %50 %5))] at hw;have:=vB hO hb hf;rw[hw] at this;cases this};{rw[kz] at j8;rcases kI hf with ⟨_,hf⟩|⟨j7,hf⟩;{cases hf};rw[kz] at j7;rcases kI hf with ⟨j9,hf⟩|⟨j9,hf⟩;{rw[kd] at j9;simp only[bA,bO,qU,ki,sA,sO,kd,kP,kM,kO] at hf;set e:=(vr-4938)/25;set p:=(vr-4938) %25/5;set q:=(vr-4938) %25 %5;rw[wq hf.1.1.1,wj hf.1.1.1] at hf;rw[(by unfold zW;omega:vr=zW e p q)] at hw;have hs:=hO.op e p q hf.1.1.1 hf.1.1.2 hf.1.2 hw;have hu:=BH hf.1.1.1;have hw1:=BG (gi:=C.gi) hf.1.1.1;have hp5:p<5:=(by omega);have hq5:q<5:=(by omega);rcases hf.2 with ((((hL1|hL2)|hR1)|hR2)|hC1)|hC2;{exact uz hb (by unfold kL;omega) hs.1 hL1};{exact uz hb (by unfold kL;omega) hs.2.1 hL2};{exact xC hb hs.2.2.1 hR1};{exact xC hb hs.2.2.2.1 hR2};{exact qP hb (qX hu hp5) (qV hw1 hq5) (λ y hy=>by rw[qY,qW];exact hs.2.2.2.2.1 y hy) hC1};{exact qP hb (qX hw1 hq5) (qV hu hp5) (λ y hy=>by rw[qY,qW];exact hs.2.2.2.2.2 y hy) hC2}};{rw[kz] at j9;rcases kI hf with ⟨ja,hf⟩|⟨ja,hf⟩;{rw[kd] at ja;simp only[bA,bO,qU,ki,sA,sO,kd,kP,kM,kO] at hf;set e:=(vr-5288)/50;set x:=(vr-5288) %50/5;set j:=(vr-5288) %50 %5;rw[(by unfold AH;omega:vr=AH e x j)] at hw;have ha:=(hO.oo e x j hf.1.1.1 hf.1.1.2 hf.1.2).2.1 hw;rcases hf.2 with h1|h2;{have:=vB hO hb h1;rw[ha.1] at this;cases this};{have:=yB hO hb yf h2;rw[ha.2] at this;cases this}};{rw[kz] at ja;simp only[bA,bO,qU,ki,sA,sO,kd,kP,kM,kO] at hf;set e:=(vr-5988)/50;set x:=(vr-5988) %50/5;set j:=(vr-5988) %50 %5;rw[(by unfold yQ;omega:vr=yQ e x j)] at hw;have ha:=(hO.oo e x j hf.1.1.1 hf.1.1.2 hf.1.2).2.2 hw;rcases hf.2 with h1|h2;{have:=vB hO hb h1;rw[ha.1] at this;cases this};{have:=yD hO hb h2;rw[ha.2] at this;cases this}}}}}}}}}}
lemma yZ {C:OC}{v a b vr jy}(hO:uf C v)(hb:qE v a b)(j2:7998<=vr)(h5:vr<11230)(jv:jy=vr-7998)(hw:v vr=true)(hf:wL C a b jy=true):False:=by unfold wL at hf;rcases kI hf with ⟨j1,hf⟩|⟨j1,hf⟩;{rw[kd] at j1;simp only[bA,bO,bN,qU,ki,sA,sO,kd,kM,kO] at hf;set x:=jy/80;set c:=jy %80/5;set j:=jy %80 %5;have ye:j<5:=(by omega);rw[(by unfold AG;omega:vr=AG x c j)] at hw;have ha:=hO.oa x c j hf.1.1.1 hf.1.1.2 hf.1.2 hw;rcases hf.2 with hL|hM;{exact uz hb (by unfold kL;omega) ha.1 hL};{obtain⟨k0,hk0⟩:=uV hM;simp only[vo,tA,uK,CZ C.gi hf.1.1.2,sA,sD] at hk0;obtain⟨⟨hs,yj,hodd⟩,_,yb⟩:=hk0;let y:=k0/2;have hy:y<10:=(by omega);have w1:=hb.1 (kE x j y) true (by unfold kE;omega) ((by unfold kE;simp[Bool.toNat,y];omega:2*kE x j 0+k0=2*kE x j y+true.toNat)▸(qJ hs).2);rw[ha.2 y hy yb] at w1;cases w1}};{rw[kz] at j1;rcases kI hf with ⟨j0,hf⟩|⟨j0,hf⟩;{rw[kd] at j0;rcases kI hf with ⟨y9,hf⟩|⟨_,hf⟩;swap;{cases hf};simp only[bA,bO,bN,qU,ki,sA,kd,kP,kM,kO] at y9 hf;set u:=(jy-800)/5;set l0:=(jy-800) %5;have yi:l0<5:=(by omega);have hu64:u<64:=(by omega);rw[(by unfold wO;omega:vr=wO u l0)] at hw;have yc:=(hO.or y9.1 u hu64 y9.2).1 l0 hf.1 hw;have hctx:=y9.2;simp only[xA,zJ,sA,sD,and_assoc] at hctx;obtain⟨_,_,he0,hta,htb,_,_,hz10⟩:=hctx;have hu0:=BH he0;have hu1:=BG (gi:=C.gi) he0;simp only[sO,sA] at hf;rcases hf.2 with ((hAf|hTa)|hTb)|⟨hO0,hO1⟩;{have:=vB hO hb hAf;rw[yc.1] at this;cases this};{exact Ar hb (by unfold kB;omega) yc.2.1 hTa};{exact Ar hb (by unfold kB;omega) yc.2.2.1 hTb};{rw[wq he0] at hO0;rw[wj he0] at hO1;rcases yc.2.2.2 with h0|h1;{exact uz hb (by unfold kB;omega) h0 hO0};{exact uz hb (by unfold kB;omega) h1 hO1}}};{rw[kz] at j0;rcases kI hf with ⟨h9,hf⟩|⟨h9,hf⟩;{rw[kd] at h9;rcases kI hf with ⟨y9,hf⟩|⟨_,hf⟩;swap;{cases hf};simp only[bA,bO,bN,qU,ki,sA,sO,kd,sN,qQ,kP,kM,kO] at y9 hf;set u:=(jy-1120)/14;set e2:=(jy-1120) %14;have hu64:u<64:=(by omega);rw[(by unfold vJ;omega:vr=vJ u e2)] at hw;have hes:=(hO.or y9.1 u hu64 y9.2).2 e2 hf.1.1 hf.1.2 hw;have hctx:=y9.2;simp only[xA,sA,sD,and_assoc] at hctx;have hz10:=hctx.2.2.2;rcases hf.2 with ((hL1|hL2)|hBc)|⟨hE0,hE1⟩;{exact xC hb hes.1 hL1};{have:=zR hO hb hL2;rw[hes.1] at this;cases this};{exact xC hb hes.2.1 hBc};{rcases hes.2.2 with h0|h1;{exact uz hb (by unfold kQ;omega) h0 hE0};{exact uz hb (by unfold kQ;omega) h1 hE1}}};{rw[kz] at h9;rcases kI hf with ⟨hk,hf⟩|⟨_,hf⟩;swap;{cases hf};rw[kd] at hk;rcases kI hf with ⟨ya,hf⟩|⟨_,hf⟩;swap;{cases hf};simp only[bA,bO,bN,qU,ki,sA,kd,yJ,kP,kM,kO] at ya hf;set m0:=(jy-2016)/50;set z:=(jy-2016) %50/5;set l0:=(jy-2016) %50 %5;have yi:l0<5:=(by omega);rw[(by unfold AC;omega:vr=AC m0 z l0)] at hw;have hm:=hO.os ya.1.1.1 m0 ya.1.1.2 z l0 ya.1.2 ya.2 hw;have yb:=ya.1.1.2;simp only[Af,sA,sD,and_assoc] at yb;have hu0:=BH yb.2.2.1;have hu1:=BG (gi:=C.gi) yb.2.2.1;rw[wq yb.2.2.1,wj yb.2.2.1] at hf;rcases hm with h0|h1;{exact uz hb (by unfold kB;omega) h0 hf.1};{exact uz hb (by unfold kB;omega) h1 hf.2}}}}
lemma Au {C:OC}{v a b vr jz}(hO:uf C v)(hb:qE v a b)(hr1:6688<=vr)(h5:vr<11230)(ju:jz=vr-6688)(hw:v vr=true)(hf:xZ C a b jz=true):False:=by unfold xZ at hf;rcases kI hf with ⟨j2,hf⟩|⟨j2,hf⟩;{rw[kd] at j2;rcases kI hf with ⟨_,hf⟩|⟨jm,hf⟩;{cases hf};rw[kz] at jm;rcases kI hf with ⟨jn,hf⟩|⟨jn,hf⟩;{rw[kd] at jn;simp only[bA,bO,bN,qU,ki,sA,kd,kP,kM,kO] at hf;set e:=(jz-28)/10;set z:=(jz-28) %10;rw[(by unfold xI;omega:vr=xI e z)] at hw;obtain⟨z2,hz2,yd,hv2⟩:=AK hb hf.2;have:=(hO.oq hf.1.1.1).1 e z z2 hf.1.1.2 hf.1.2 hz2 yd.symm hw;rw[hv2] at this;cases this};{rw[kz] at jn;rcases kI hf with ⟨jo,hf⟩|⟨_,hf⟩;swap;{cases hf};rw[kd] at jo;simp only[bA,bO,qU,ki,sA,sO,kd,kP,kM,kO] at hf;set e:=(jz-168)/50;set z:=(jz-168) %50/5;set l0:=(jz-168) %50 %5;have yi:l0<5:=(by omega);rw[(by unfold zY;omega:vr=zY e z l0)] at hw;have hh:=(hO.oq hf.1.1.1.1).2 e z l0 hf.1.1.1.2 hf.1.1.2 hf.1.2 hw;rcases hf.2 with hAf|⟨hO0,hO1⟩;{have:=vB hO hb hAf;rw[hh.1] at this;cases this};{have hu:=BH hf.1.1.1.2;have hv':=BG (gi:=C.gi) hf.1.1.1.2;rw[wq hf.1.1.1.2] at hO0;rw[wj hf.1.1.1.2] at hO1;rcases hh.2 with h0|h1;{exact uz hb (by unfold kB;omega) h0 hO0};{exact uz hb (by unfold kB;omega) h1 hO1}}}};{rw[kz] at j2;exact yZ hO hb (by omega) h5 (by rw[kP];omega) hw hf}
lemma At {C:OC}{v a b vr jx}(hO:uf C v)(hb:qE v a b)(yf:C.io=qI C.I)(h5:11230<=vr)(jw:jx=vr-11230)(hw:v vr=true)(hf:xY C a b jx=true):False:=by unfold xY at hf;rcases kI hf with ⟨h6,hf⟩|⟨h6,hf⟩;{rw[kd] at h6;simp only[bA,bO,bN,qU,ki,sA,sO,kd,sN,qQ,kM,kO] at hf;obtain⟨⟨⟨⟨⟨⟨hx,hj⟩,hy⟩,yd⟩,hni⟩,hl⟩,hd⟩:=hf;set x:=jx/50/5;set j:=jx/50 %5;set y:=jx %50/5;set l0:=jx %50 %5;have ye:j<5:=(by omega);have yi:l0<5:=(by omega);rw[(by unfold zV;omega:vr=zV x j y l0)] at hw;have hs:=(hO.ot x j y l0 hx hj hy yd hni hl).1 hw;rcases hd with (hL|hC1)|hC2;{exact uz hb (by unfold kL;omega) hs.1 hL};{exact qP hb (qX hx ye) (qX hy yi) (λ d hd=>by rw[qY,qY];exact hs.2.1 d hd) hC1};{exact qP hb (qV hx ye) (qV hy yi) (λ d hd=>by rw[qW,qW];exact hs.2.2 d hd) hC2}};{rw[kz] at h6;rcases kI hf with ⟨h7,hf⟩|⟨h7,hf⟩;{rw[kd] at h7;simp only[bA,bO,bN,qU,ki,sA,sO,kd,sN,qQ,kP,kM,kO] at hf;obtain⟨⟨⟨⟨⟨⟨hx,hj⟩,hy⟩,yd⟩,hni⟩,hl⟩,hd⟩:=hf;set x:=(jx-2500)/50/5;set j:=(jx-2500)/50 %5;set y:=(jx-2500) %50/5;set l0:=(jx-2500) %50 %5;have ye:j<5:=(by omega);have yi:l0<5:=(by omega);rw[(by unfold zX;omega:vr=zX x j y l0)] at hw;have ho:=(hO.ot x j y l0 hx hj hy yd hni hl).2 hw;rcases hd with (hL|hC1)|hC2;{exact uz hb (by unfold kL;omega) ho.1 hL};{exact qP hb (qX hx ye) (qV hy yi) (λ d hd=>by rw[qY,qW];exact ho.2.1 d hd) hC1};{exact qP hb (qV hx ye) (qX hy yi) (λ d hd=>by rw[qW,qY];exact ho.2.2 d hd) hC2}};{rw[kz] at h7;rcases kI hf with ⟨h8,hf⟩|⟨_,hf⟩;swap;{cases hf};rw[kd] at h8;rcases kI hf with ⟨hc,hf⟩|⟨_,hf⟩;swap;{cases hf};rcases kI hf with ⟨hl,hf⟩|⟨_,hf⟩;swap;{cases hf};simp only[bA,bO,bN,qU,ki,sA,kd,yJ,sN,kP,kM,kO] at hc hl;obtain⟨⟨⟨⟨⟨⟨⟨hm1,hi⟩,hii⟩,hy⟩,jt⟩,jr⟩,hn3⟩,js⟩:=hc;set i:=(jx-5000)/150;set y:=(jx-5000) %150/15;set n:=(jx-5000) %150 %15/5;set l0:=(jx-5000) %150 %15 %5;rw[(by unfold AD;omega:vr=AD i y n l0)] at hw;rw[Bp hi] at jr;have y3:=hO.ou hm1 i y n l0 hi hii hy jt jr hn3 js hl hw;set x:=(kG C.gi i).getD n 0;have yh:=Bo hi js;have yi:l0<5:=(by omega);have he14:=CW (gi:=C.gi) hi yh;have hmem:x∈kG C.gi i:=(by dsimp only[x];rw[Dt _ _ js];exact Ds js);simp only[bO,bN,qU,sO,kP,kM,kO] at hf;rw[Ad hi yh (yX hi hmem).2] at hf;rcases hf with ((((hAe|hAf)|hEm)|hFr)|hLy)|hNb;{exact xC hb y3.1 hAe};{have:=vB hO hb hAf;rw[((hO.oo _ x l0 he14 yh hl).2.2 y3.1).1] at this;cases this};{have:=yD hO hb hEm;rw[((hO.oo _ x l0 he14 yh hl).2.2 y3.1).2] at this;cases this};{have:=yB hO hb yf hFr;rw[y3.2.1] at this;cases this};{exact Ar hb (by unfold kE;omega) y3.2.2.1 hLy};{obtain⟨k0,hk0⟩:=uV hNb;have hnb:=Cy C.gi hi k0;dsimp only[i] at hnb;simp only[vo,tA,uq,hnb,sA,sD] at hk0;obtain⟨⟨hs,yj,hev⟩,_,hadj⟩:=hk0;let d:=k0/2;have hd:d<10:=(by omega);have w1:=hb.1 (kE x l0 d) false (by unfold kE;omega) ((by unfold kE;simp[Bool.toNat,d];omega:2*kE x l0 0+k0=2*kE x l0 d+false.toNat)▸(qJ hs).2);rw[y3.2.2.2 d hd hadj] at w1;cases w1}}}
lemma Bw {C:OC}{v a b vr}(hO:uf C v)(hb:qE v a b)(yf:C.io=qI C.I)(hr1:6688<=vr)(hw:v vr=true)(hf:Av C a b vr=true):False:=by unfold Av at hf;rcases kI hf with ⟨h5,hf⟩|⟨h5,hf⟩;{exact Au hO hb hr1 (kd.mp h5) rfl hw hf};{exact At hO hb yf (kz.mp h5) rfl hw hf}
lemma Bv {C:OC}{v a b l}(hO:uf C v)(hb:qE v a b)(yf:C.io=qI C.I)(hf:AV C a b l=true):¬w2 v l:=by rcases l with ⟨vr,pl⟩;intro hw;change v vr=pl at hw;unfold AV at hf;rcases kI hf with ⟨hgb,_⟩|⟨_,hf⟩;{exact xC hb hw (by simpa[bN] using hgb)};cases pl;{dsimp only at hf;rcases kI hf with ⟨hr,hf⟩|⟨_,hf⟩;swap;{cases hf};simp only[bA,bO,bN,qU,ki,sA,sO,sN,kd,kz,kP,kM,kO] at hr hf;set x:=(vr-1080)/10;set y:=(vr-1080) %10;have hx:x<10:=(by omega);have he1:vN x y=vr:=(by unfold vN;omega);have he2:vN y x=vr:=(by unfold vN;omega);rcases hf.2 with h1|h2;{obtain⟨j,hj,hlv⟩:=yL hb hx (yI hO.o0) hf.1.2 h1;have:=hO.o5 x j y hx hj hf.1.2 hlv;rw[he1,hw] at this;cases this};{obtain⟨j,hj,hlv⟩:=yL hb hf.1.2 (yI hO.o0) hx h2;have:=hO.o5 y j x hf.1.2 hj hx hlv;rw[he2,hw] at this;cases this}};{dsimp only at hf;rcases kI hf with ⟨h1,hf⟩|⟨h1,hf⟩;{exact Bz hO hb (kd.mp h1) hw hf};rw[kz] at h1;rcases kI hf with ⟨h2,hf⟩|⟨h2,hf⟩;{exact By hO hb h1 (kd.mp h2) hw hf};rw[kz] at h2;rcases kI hf with ⟨h3,hf⟩|⟨h3,hf⟩;{exact Bx hO hb yf h2 (kd.mp h3) hw hf};rw[kz] at h3;exact Bw hO hb yf h3 hw hf}
lemma zO {v x y n a}(ha:∀l∈a,w2 v l)(h:∀j<n,v (kE x j y)=false):∀l∈Cn x y n a,w2 v l:=by induction n generalizing a with| zero=>exact ha| succ n ih=>exact ih (qC (h n (by omega)) ha) (λ j hj=>h j (by omega))
lemma Bc {v e z n a}(ha:∀l∈a,w2 v l)(h:∀u<n,u≠z->v (xI e u)=false):∀l∈Cm e z n a,w2 v l:=by induction n generalizing a with| zero=>exact ha| succ n ih=>{unfold Cm at ih ⊢;dsimp only;rw[bR];apply ih _ (λ u hu yd=>h u (by omega) yd);split;{exact ha};{rename_i yd;rw[yJ] at yd;exact qC (h n (by omega) yd) ha}}
abbrev wC (v:Nat->Bool)(b:Nat)(go:zI):Prop:=∀{q a yl em ym im dm},qE v a b->vK v yl->wN v ym->(∀l∈q,w2 v l)->uk (uo v) (go q a yl em ym im dm)
lemma Cv {C:OC}{v b go vr r a yl em ym im dm}(hO:uf C v)(y1:wC v b go)(hb:qE v a b)(y2:vK v yl)(y0:wN v ym)(hr:∀l∈r,w2 v l)(j6:vr<1050)(hh:v vr=true):uk (uo v) (Cw C go vr r a yl em ym im dm):=by unfold Cw;refine kD (λ h50=>?_) λ h50=>kD (λ jp=>?_) λ jp=>?_;{rw[kd] at h50;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,ki,sA,kd,kM,kO] at hc;simp only[kP,kM,kO];set x:=vr/5;set j:=vr %5;rw[(by unfold kL;omega:vr=kL x j)] at hh;have hq1:=qC (l:=(kE x j x,true)) (hO.o2 x j hc.1 hc.2 hh) hr;apply y1 hb y2 y0;rw[bN,bR];split;swap;{exact hq1};rename_i hj0;rw[sN,qQ] at hj0;exact qC (l:=(kL x (j-1),true)) (hO.o3 x (j-1) hc.1 (by omega) (by simpa[Nat.sub_add_cancel (by omega:1<=j)] using hh)) hq1};{rw[kz] at h50;rw[kd] at jp;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,ki,sA,kd,kP,kM,kO] at hc;simp only[kP,kM,kO];set x:=(vr-50)/10/5;set j:=(vr-50)/10 %5;set y:=(vr-50) %10;have ye:j<5:=(by omega);rw[(by unfold kE;omega:vr=kE x j y)] at hh;exact y1 hb y2 y0 (qC (hO.o4 x j y hc.1.1 hc.1.2 hc.2 hh) (qC (hO.o5 x j y hc.1.1 hc.1.2 hc.2 hh) hr))};{rw[kz] at jp;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,ki,sA,kd,kP,kM,kO] at hc;set x:=(vr-550)/10/5;set j:=(vr-550)/10 %5;set y:=(vr-550) %10;have ye:j<5:=(by omega);rw[(by unfold kB;omega:vr=kB x j y)] at hh;have hq1:=qC (l:=(kL x j,true)) (hO.of x j y hc.1.1 hc.1.2 hc.2 hh) hr;refine kD (λ hiy=>?_) (λ _=>y1 hb y2 y0 hq1);simp only[bA,bN,qU,ki,sA,sN,qQ,kP,kM,kO] at hiy;have hin:=hO.og x j y hc.1.1 hc.1.2 hc.2 hiy.1 hiy.2 hh;simp only[kP,kM,kO];refine uy (vP hb (qV hc.1.1 ye) (λ k0 hk0=>by simp only[AS,vH,xD,tX,uq,sL,oM,t2];have h1:¬(k0<20/\k0 %2=0):=(by omega);simp[h1];omega) (λ d hd q ht=>by simp only[AS,vH,xD,tX,uq,sL,oM,t2] at ht ⊢;cases q;{simp only[Bool.toNat] at ht;have h20:2*d<20/\(2*d) %2=0:=(by omega);have yd:d≠y:=(by intro he;have h2e:2*((vr-550) %10)=2*d:=(by omega);simp[h20,h2e] at ht);rw[qW];exact hin.2.1 d hd yd};{simp[Bool.toNat] at ht;omega})) λ a' ha'=>y1 ha' (qS y2 (qX hc.1.1 ye) (vX _ _) (qV hc.2 (by omega)) (vW _ _) λ d hd=>by rw[qY,qW];exact hin.2.2 d hd) y0 (qC hin.1 hq1)}
lemma Ct {C:OC}{v b go vr r a yl em ym im dm}(hO:uf C v)(y1:wC v b go)(hb:qE v a b)(y2:vK v yl)(y0:wN v ym)(hr:∀l∈r,w2 v l)(j6:1050<=vr)(j4:vr<3340)(hh:v vr=true):uk (uo v) (Cu C go vr r a yl em ym im dm):=by unfold Cu;refine kD (λ j5=>?_) λ j5=>?_;{rw[kd] at j5;refine kD (λ jq=>?_) λ _=>kD (λ jq=>?_) λ _=>kD (λ jq=>?_) λ _=>y1 hb y2 y0 hr;{simp only[bA,bN,sA,sN,kd,kz] at jq;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,bN,qU,ki,sA,kd,sN,qQ,kP,kM,kO] at hc;simp only[kP,kM,kO];set t:=(vr-1180)/100;set x:=(vr-1180) %100/10;set y:=(vr-1180) %100 %10;rw[(by unfold AE;omega:vr=AE t x y)] at hh;have hd:=hO.o9 t x y hc.1.1.1 hc.1.1.2 hc.1.2 hc.2 hh;exact y1 hb y2 y0 (qC hd.1 (qC hd.2 hr))};{simp only[bA,bN,sA,sN,kd,kz] at jq;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,bN,qU,ki,sA,kd,sN,kP,xE] at hc;simp only[kP,xE];set x:=vr-1500;rw[(by unfold vY;omega:vr=vY x)] at hh;exact y1 hb y2 y0 (qC (hO.oc x hc.1.1 hc.1.2 hh) hr)};{simp only[bA,bN,sA,sN,kd,kz] at jq;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,bN,qU,ki,sA,kd,sN,kP,kM,kO] at hc;simp only[kP,kM,kO];set t:=(vr-1510)/50;set x:=(vr-1510) %50/5;set j:=(vr-1510) %50 %5;have ye:j<5:=(by omega);have o0:=hO.o0;rw[(by unfold yP;omega:vr=yP t x j)] at hh;have hrs:=hO.od t x j hc.1.1.1 hc.1.1.2 hc.1.2 hc.2 hh;exact y1 hb y2 (AL y0 (CR (t:=t) (by omega)) (qX hc.1.1.2 ye) λ y hy hv1=>by rw[qY];exact hrs.2 y hy (CS t y▸hv1)) (qC hrs.1 hr)}};{rw[kz] at j5;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,ki,sA,kd,kP,kM,kO] at hc;simp only[kP,kM,kO];set s:=(vr-1940)/50/14;set e:=(vr-1940)/50 %14;set x:=(vr-1940) %50/5;set j:=(vr-1940) %50 %5;have ye:j<5:=(by omega);rw[(by unfold uC;omega:vr=uC s e x j)] at hh;have hra:=hO.oj s e x j hc.1.1.1 hc.1.1.2 hc.1.2 hc.2 hh;exact y1 hb (qS (qS y2 (qX hc.1.2 ye) (vX _ _) (qL hc.1.1.1 hc.1.1.2) (uX _ _) λ y hy=>by rw[qY,qN];exact hra.2.2.2.2.2.1 y hy) (qV hc.1.2 ye) (vW _ _) (qL (s:=1-s) (e:=e) (by omega) hc.1.1.2) (uX _ _) λ y hy=>by rw[qW,qN];exact hra.2.2.2.2.2.2 y hy) y0 (qC hra.1 (qC hra.2.1 (qC hra.2.2.1 (qC hra.2.2.2.1 (qC hra.2.2.2.2.1 hr)))))}
lemma Cr {C:OC}{v b go vr r a yl em ym im dm}(hO:uf C v)(yg:C.ie=ue C.I)(y1:wC v b go)(hb:qE v a b)(y2:vK v yl)(y0:wN v ym)(hr:∀l∈r,w2 v l)(j4:3340<=vr)(j3:vr<6688)(hh:v vr=true):uk (uo v) (Cs C go vr r a yl em ym im dm):=by unfold Cs;refine kD (λ jb=>?_) λ jb=>kD (λ jc=>?_) λ jc=>kD (λ jd=>?_) λ jd=>kD (λ je=>?_) λ je=>kD (λ jf=>?_) λ jf=>kD (λ jg=>?_) λ jg=>kD (λ j8=>?_) λ j8=>kD (λ _=>y1 hb y2 y0 hr) λ j7=>kD (λ j9=>?_) λ j9=>kD (λ ja=>?_) λ ja=>?_;{rw[kd] at jb;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,ki,sA,kd,kP,kM,kO] at hc;set x:=(vr-3340)/5;set j:=(vr-3340) %5;have ye:j<5:=(by omega);rw[(by unfold uW;omega:vr=uW x j)] at hh;simp only[kP,kM,kO];refine uy (vP hb (qV hc.1 ye) (λ k0 hk0=>by simp only[AS,vo,tX,tA,yg,yK];have h1:¬(k0<20/\k0 %2=0):=(by omega);simp[h1]) (λ y hy q ht=>by simp only[AS,vo,vH,xD,tX,tA,yg,yK,sL,oM,t2] at ht ⊢;cases q;{simp only[Bool.toNat] at ht;have h20:2*y<20/\(2*y) %2=0:=(by omega);have hiy:kJ C.I y=true:=(by unfold kJ;cases hI:C.I.testBit y<;>simp[hI,h20] at ht ⊢);have hxy:x≠y:=(by intro he;simp[he,h20,x] at ht);rw[qW];cases hv1:v (kB x j y);{rfl};{have:=(hO.og x j y hc.1 hc.2 hy hiy hxy hv1).1;rw[hh] at this;cases this}};{simp[Bool.toNat] at ht})) λ a' ha'=>y1 ha' y2 y0 (qC ((hO.ov x j hc.1 hc.2).1 hh) hr)};{rw[kz] at jb;rw[kd] at jc;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,ki,sA,kd,kP,kM,kO] at hc;set x:=(vr-3390)/5;set j:=(vr-3390) %5;have ye:j<5:=(by omega);rw[(by unfold xP;omega:vr=xP x j)] at hh;have hem:=(hO.ov x j hc.1 hc.2).2 hh;simp only[kP,kM,kO];refine uy (vP hb (qV hc.1 ye) (λ k0 hk0=>by rw[uq];have h1:¬(k0<20/\k0 %2=0):=(by omega);simp[h1]) (λ y hy q ht=>by rw[uq,sD] at ht;cases q;{rw[qW];exact hem.2 y hy};{simp[Bool.toNat] at ht})) λ a' ha'=>y1 ha' y2 y0 (qC hem.1 hr)};{rw[kz] at jc;rw[kd] at jd;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,ki,sA,kd,kP,kM,kO] at hc;simp only[kP,kM,kO];set u:=(vr-3440)/14;set w:=(vr-3440) %14;rw[(by unfold zZ;omega:vr=zZ u w)] at hh;have hg:=(hO.om u w hc.1 hc.2).1 hh;exact y1 hb (qS (qS y2 (qL (s:=0) (e:=u) (by omega) (by omega)) (uX _ _) (qL (s:=0) (e:=w) (by omega) hc.2) (uX _ _) λ y hy=>by rw[qN,qN];exact hg.2.1 y hy) (qL (s:=1) (e:=u) (by omega) (by omega)) (uX _ _) (qL (s:=1) (e:=w) (by omega) hc.2) (uX _ _) λ y hy=>by rw[qN,qN];exact hg.2.2 y hy) y0 (qC hg.1 hr)};{rw[kz] at jd;rw[kd] at je;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,ki,sA,kd,kP,kM,kO] at hc;simp only[kP,kM,kO];set u:=(vr-3636)/14;set w:=(vr-3636) %14;rw[(by unfold Aa;omega:vr=Aa u w)] at hh;have hg:=(hO.om u w hc.1 hc.2).2 hh;exact y1 hb (qS (qS y2 (qL (s:=0) (e:=u) (by omega) (by omega)) (uX _ _) (qL (s:=1) (e:=w) (by omega) hc.2) (uX _ _) λ y hy=>by rw[qN,qN];exact hg.2.1 y hy) (qL (s:=1) (e:=u) (by omega) (by omega)) (uX _ _) (qL (s:=0) (e:=w) (by omega) hc.2) (uX _ _) λ y hy=>by rw[qN,qN];exact hg.2.2 y hy) y0 (qC hg.1 hr)};{rw[kz] at je;rw[kd] at jf;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,ki,sA,kd,kP,kM,kO] at hc;set u:=(vr-3832)/14;set w:=(vr-3832) %14;have h1:=(hO.on u w (by omega) hc.2 (by omega)).1 ((by unfold uR;omega:vr=uR u w)▸hh);have h2:=(hO.on w u hc.2 (by omega) (by omega)).1 ((by unfold uR;omega:vr=uR w u)▸hh);exact y1 hb y2 y0 (qC h1 (qC h2 hr))};{rw[kz] at jf;rw[kd] at jg;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,bN,qU,ki,sA,kd,sN,qQ,kP,kM,kO] at hc;set u:=(vr-4028)/14;set w:=(vr-4028) %14;have ho:=(hO.on u w hc.1.1 hc.1.2 hc.2).2 ((by unfold uF;omega:vr=uF u w)▸hh);exact y1 hb y2 y0 (qC ho.1 (qC ho.2 hr))};{rw[kz] at jg;rw[kd] at j8;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,ki,sA,kd,kP,kM,kO] at hc;set e:=(vr-4224)/50;set x:=(vr-4224) %50/5;set j:=(vr-4224) %50 %5;have ha:=(hO.oo e x j hc.1.1 hc.1.2 hc.2).1 ((by unfold uY;omega:vr=uY e x j)▸hh);exact y1 hb y2 y0 (qC ha.1 (qC ha.2.1 (qC ha.2.2 hr)))};{rw[kz] at j7;rw[kd] at j9;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,ki,sA,kd,kP,kM,kO] at hc;simp only[kP,kM,kO];set e:=(vr-4938)/25;set p:=(vr-4938) %25/5;set t:=(vr-4938) %25 %5;rw[wq hc.1.1,wj hc.1.1] at hc ⊢;have hs:=hO.op e p t hc.1.1 hc.1.2 hc.2 ((by unfold zW;omega:vr=zW e p t)▸hh);have hu:=BH hc.1.1;have hw1:=BG (gi:=C.gi) hc.1.1;have hp5:p<5:=(by omega);have ht5:t<5:=(by omega);exact y1 hb (qS (qS y2 (qX hu hp5) (vX _ _) (qV hw1 ht5) (vW _ _) λ y hy=>by rw[qY,qW];exact hs.2.2.2.2.1 y hy) (qX hw1 ht5) (vX _ _) (qV hu hp5) (vW _ _) λ y hy=>by rw[qY,qW];exact hs.2.2.2.2.2 y hy) y0 (qC hs.1 (qC hs.2.1 (qC hs.2.2.1 (qC hs.2.2.2.1 hr))))};{rw[kz] at j9;rw[kd] at ja;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,ki,sA,kd,kP,kM,kO] at hc;set e:=(vr-5288)/50;set x:=(vr-5288) %50/5;set j:=(vr-5288) %50 %5;have ha:=(hO.oo e x j hc.1.1 hc.1.2 hc.2).2.1 ((by unfold AH;omega:vr=AH e x j)▸hh);exact y1 hb y2 y0 (qC ha.1 (qC ha.2 hr))};{rw[kz] at ja;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,ki,sA,kd,kP,kM,kO] at hc;set e:=(vr-5988)/50;set x:=(vr-5988) %50/5;set j:=(vr-5988) %50 %5;have ha:=(hO.oo e x j hc.1.1 hc.1.2 hc.2).2.2 ((by unfold yQ;omega:vr=yQ e x j)▸hh);exact y1 hb y2 y0 (qC ha.1 (qC ha.2 hr))}
lemma Ap {C:OC}{v b go vr jy r a yl em ym im dm}(hO:uf C v)(y1:wC v b go)(hb:qE v a b)(y2:vK v yl)(y0:wN v ym)(hr:∀l∈r,w2 v l)(j2:7998<=vr)(h5:vr<11230)(jv:jy=vr-7998)(hh:v vr=true):uk (uo v) (xW C go jy r a yl em ym im dm):=by unfold xW;refine kD (λ j1=>?_) λ j1=>kD (λ j0=>?_) λ j0=>kD (λ h9=>?_) λ _=>y1 hb y2 y0 hr;{rw[kd] at j1;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,ki,sA,kd,kM,kO] at hc;set x:=jy/80;set c:=jy %80/5;set j:=jy %80 %5;have ye:j<5:=(by omega);have ha:=hO.oa x c j hc.1.1 hc.1.2 hc.2 ((by unfold AG;omega:vr=AG x c j)▸hh);simp only[kM,kO];refine uy (vP hb (qX hc.1.1 ye) (λ k0 hk0=>by rw[BP C.gi hc.1.2];have h1:¬(k0<20/\k0 %2=0):=(by omega);simp[h1]) (λ y hy q ht=>by rw[BP C.gi hc.1.2,sA,sD] at ht;cases q;{simp only[Bool.toNat] at ht;rw[qY];exact ha.2 y hy (by simpa using ht.2)};{simp[Bool.toNat] at ht})) λ a' ha'=>y1 ha' y2 y0 (qC ha.1 hr)};{rw[kz] at j1;rw[kd] at j0;rw[bR];refine kX (λ y9=>?_) (y1 hb y2 y0 hr);simp only[bA,sA,kd,kP,kM] at y9;rw[bR];refine kX (λ hl=>?_) (y1 hb y2 y0 hr);rw[ki,kd] at hl;simp only[kP,kM,kO] at hl ⊢;set u:=(jy-800)/5;set l0:=(jy-800) %5;have hu64:u<64:=(by omega);have yc:=(hO.or y9.1 u hu64 y9.2).1 l0 hl ((by unfold wO;omega:vr=wO u l0)▸hh);exact y1 hb y2 y0 (qC yc.1 (qC yc.2.1 (qC yc.2.2.1 hr)))};{rw[kz] at j1;rw[kz] at j0;rw[kd] at h9;rw[bR];refine kX (λ y9=>?_) (y1 hb y2 y0 hr);simp only[bA,sA,kd,kP,kM] at y9;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,bN,qU,ki,sA,kd,sN,qQ,kP,kM,kO] at hc;simp only[kP,kM,kO];set u:=(jy-1120)/14;set e2:=(jy-1120) %14;have hu64:u<64:=(by omega);have hes:=(hO.or y9.1 u hu64 y9.2).2 e2 hc.1 hc.2 ((by unfold vJ;omega:vr=vJ u e2)▸hh);exact y1 hb y2 y0 (qC hes.1 (qC hes.2.1 hr))}
lemma Bg {C:OC}{v b go vr r a yl em ym im dm}(hO:uf C v)(y1:wC v b go)(hb:qE v a b)(y2:vK v yl)(y0:wN v ym)(hr:∀l∈r,w2 v l)(j3:6688<=vr)(h5:vr<11230)(hh:v vr=true):uk (uo v) (Aq C go vr r a yl em ym im dm):=by unfold Aq;refine kD (λ j2=>?_) λ j2=>Ap hO y1 hb y2 y0 hr (kz.mp j2) h5 rfl hh;{rw[kd] at j2;refine kD (λ jq=>?_) λ _=>kD (λ jq=>?_) λ _=>y1 hb y2 y0 hr;{simp only[bA,bN,sA,sN,kd,kz] at jq;apply y1 hb y2 y0;simp only[bA];rw[bR];split;swap;{exact hr};rename_i hc;simp only[bA,ki,sA,kd,kP,kM,kO] at hc;set e:=(vr-6716)/10;set z:=(vr-6716) %10;exact Bc hr λ z2 hz2 yd=>(hO.oq hc.1.1).1 e z z2 hc.1.2 hc.2 hz2 yd.symm ((by unfold xI;omega:vr=xI e z)▸hh)};{simp only[bA,bN,sA,sN,kd,kz] at jq;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,ki,sA,kd,kP,kM,kO] at hc;set e:=(vr-6856)/50;set z:=(vr-6856) %50/5;set l0:=(vr-6856) %50 %5;exact y1 hb y2 y0 (qC ((hO.oq hc.1.1.1).2 e z l0 hc.1.1.2 hc.1.2 hc.2 ((by unfold zY;omega:vr=zY e z l0)▸hh)).1 hr)}}
lemma Bf {C:OC}{v b go vr jx r a yl em ym im dm}(hO:uf C v)(y1:wC v b go)(hb:qE v a b)(y2:vK v yl)(y0:wN v ym)(hr:∀l∈r,w2 v l)(h5:11230<=vr)(jw:jx=vr-11230)(hh:v vr=true):uk (uo v) (Ao C go jx r a yl em ym im dm):=by unfold Ao;refine kD (λ h6=>?_) λ h6=>kD (λ h7=>?_) λ h7=>kD (λ h8=>?_) λ _=>y1 hb y2 y0 hr;{rw[kd] at h6;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,bN,qU,ki,sA,kd,sN,qQ,kM,kO] at hc;obtain⟨⟨⟨⟨⟨hx,hj⟩,hy⟩,yd⟩,hni⟩,hl⟩:=hc;set x:=jx/50/5;set j:=jx/50 %5;set y:=jx %50/5;set l0:=jx %50 %5;have ye:j<5:=(by omega);have yi:l0<5:=(by omega);have hs:=(hO.ot x j y l0 hx hj hy yd hni hl).1 ((by unfold zV;omega:vr=zV x j y l0)▸hh);exact y1 hb (qS (qS y2 (qX hx ye) (vX _ _) (qX hy yi) (vX _ _) λ d hd=>by rw[qY,qY];exact hs.2.1 d hd) (qV hx ye) (vW _ _) (qV hy yi) (vW _ _) λ d hd=>by rw[qW,qW];exact hs.2.2 d hd) y0 (qC hs.1 hr)};{rw[kz] at h6;rw[kd] at h7;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,bN,qU,ki,sA,kd,sN,qQ,kP,kM,kO] at hc;obtain⟨⟨⟨⟨⟨hx,hj⟩,hy⟩,yd⟩,hni⟩,hl⟩:=hc;set x:=(jx-2500)/50/5;set j:=(jx-2500)/50 %5;set y:=(jx-2500) %50/5;set l0:=(jx-2500) %50 %5;have ye:j<5:=(by omega);have yi:l0<5:=(by omega);have ho:=(hO.ot x j y l0 hx hj hy yd hni hl).2 ((by unfold zX;omega:vr=zX x j y l0)▸hh);exact y1 hb (qS (qS y2 (qX hx ye) (vX _ _) (qV hy yi) (vW _ _) λ d hd=>by rw[qY,qW];exact ho.2.1 d hd) (qV hx ye) (vW _ _) (qX hy yi) (vX _ _) λ d hd=>by rw[qW,qY];exact ho.2.2 d hd) y0 (qC ho.1 hr)};{rw[kz] at h7;rw[kd] at h8;dsimp only;rw[bR];refine kX (λ hc=>?_) (y1 hb y2 y0 hr);simp only[bA,bN,qU,ki,sA,kd,yJ,sN,kP,kM,kO] at hc;obtain⟨⟨⟨⟨⟨⟨⟨hm1,hi⟩,hii⟩,hy⟩,jt⟩,jr⟩,hn3⟩,js⟩:=hc;rw[bR];refine kX (λ hl=>?_) (y1 hb y2 y0 hr);rw[ki,kd] at hl;simp only[kP,kM,kO] at hl;set i:=(jx-5000)/150;set y:=(jx-5000) %150/15;set n:=(jx-5000) %150 %15/5;set l0:=(jx-5000) %150 %15 %5;rw[Bp hi] at jr;have y3:=hO.ou hm1 i y n l0 hi hii hy jt jr hn3 js hl ((by unfold AD;omega:vr=AD i y n l0)▸hh);simp only[kP,kM,kO];set x:=(kG C.gi i).getD n 0;have yh:=Bo hi js;have yi:l0<5:=(by omega);have hmem:x∈kG C.gi i:=(by dsimp only[x];rw[Dt _ _ js];exact Ds js);rw[Ad hi yh (yX hi hmem).2];refine uy (vP hb (qX yh yi) (λ k0 hk0=>by rw[Bj C.gi hi];have h1:¬(k0<20/\k0 %2=1):=(by omega);simp[h1]) (λ d hd q ht=>by rw[Bj C.gi hi,sA,sD] at ht;cases q;{simp[Bool.toNat] at ht};{simp only[Bool.toNat] at ht;rw[qY];exact y3.2.2.2 d hd ((by omega:(2*d+1)/2=d)▸ht.2)})) λ a' ha'=>y1 ha' y2 y0 (qC y3.1 (qC y3.2.1 (qC y3.2.2.1 hr)))}
lemma Cp {C:OC}{v b go vr r a yl em ym im dm}(hO:uf C v)(y1:wC v b go)(hb:qE v a b)(y2:vK v yl)(y0:wN v ym)(hr:∀l∈r,w2 v l)(j3:6688<=vr)(hh:v vr=true):uk (uo v) (Cq C go vr r a yl em ym im dm):=by unfold Cq;exact kD (λ h5=>Bg hO y1 hb y2 y0 hr j3 (kd.mp h5) hh) λ h5=>Bf hO y1 hb y2 y0 hr (kz.mp h5) rfl hh
lemma Bd {C:OC}{v f q a b e em i im d}(hO:uf C v)(yg:C.ie=ue C.I)(yf:C.io=qI C.I)(hb:qE v a b)(y2:vK v e)(y0:wN v i)(hq:∀l∈q,w2 v l):uk (uo v) (Be C f q a b e em i im d):=by induction f generalizing q a b e em i im d with|zero=>exact uu (Q:=uo v) ⟨hb,y2,y0⟩|succ f ih=>{cases q with|nil=>exact uu (Q:=uo v) ⟨hb,y2,y0⟩|cons hd r=>{rcases hd with ⟨vr,pl⟩;have hh:v vr=pl:=hq (vr,pl) wK;have hr:∀l∈r,w2 v l:=λ l hl=>hq l (vA _ hl);unfold Be at ih ⊢;dsimp only;refine kD (λ _=>ih hb y2 y0 hr) λ _=>kD (λ y3=>⟨fun _=>Bv hO hb yf y3 hh,fun _ e=>nomatch e⟩) λ _=>?_;have hb':=Ch hb hh;have y1:wC v (AP a b vr pl).2 (λ q a' e' em' i' im' d'=>Be C f q a' (AP a b vr pl).2 e' em' i' im' d'):=λ ha he hi hq'=>ih ha he hi hq';cases pl;{dsimp only;refine kD (λ h50=>?_) λ _=>kD (λ jq=>?_) λ _=>y1 hb' y2 y0 hr;{rw[kd] at h50;apply y1 hb' y2 y0;simp only[bA,ki];rw[bR];split;swap;{exact hr};rename_i hc;simp only[sA,kd,xE,kM,kO] at hc;refine qC ?_ hr;change v (kL (vr.div 5) ((vr.mod 5).add 1))=false;simp only[xE,kM,kO];cases hv1:v (kL (vr/5) (vr %5+1));rfl;{have:=hO.o3 (vr/5) (vr %5) hc.1 hc.2 hv1;rw[(by unfold kL;omega:kL (vr/5) (vr %5)=vr),hh] at this;cases this}};{simp only[bA,bN,sA,sN,kd,kz] at jq;apply y1 hb' y2 y0;simp only[bA,bN,ki];rw[bR];split;swap;{exact hr};rename_i hc;simp only[sA,sN,kd,kz,kP,kM,kO] at hc;set x:=(vr-1080)/10;set y:=(vr-1080) %10;have hx:x<10:=(by omega);refine zO (zO hr λ j hj=>?_) λ l0 hl0=>?_;{cases hv1:v (kE x j y);rfl;{have:=hO.o5 x j y hx hj hc.2 hv1;rw[(by unfold vN;omega:vN x y=vr),hh] at this;cases this}};{cases hv1:v (kE y l0 x);rfl;{have:=hO.o5 y l0 x hc.2 hl0 hx hv1;rw[(by unfold vN;omega:vN y x=vr),hh] at this;cases this}}}};{dsimp only;refine kD (λ h1=>Cv hO y1 hb' y2 y0 hr (kd.mp h1) hh) λ h1=>kD (λ h2=>Ct hO y1 hb' y2 y0 hr (kz.mp h1) (kd.mp h2) hh) λ h2=>kD (λ h3=>Cr hO yg y1 hb' y2 y0 hr (kz.mp h2) (kd.mp h3) hh) λ h3=>Cp hO y1 hb' y2 y0 hr (kz.mp h3) hh}}}
lemma vU {C:OC}{v st l}(hO:uf C v)(yg:C.ie=ue C.I)(yf:C.io=qI C.I)(hs:uo v st)(hl:w2 v l):uk (uo v) (ul C st l):=by rcases st with ⟨a,b,e,em,i,im,d⟩;exact kD (λ _=>uy (qF hs) λ s hs'=>by rcases s with ⟨_,_,_,_,_,_,_⟩;exact Bd hO yg yf hs'.1 hs'.2.1 hs'.2.2 (qC hl λ _ h=>nomatch h)) (λ _=>Bd hO yg yf hs.1 hs.2.1 hs.2.2 (qC hl λ _ h=>nomatch h))
lemma An {C:OC}{v ls st}(hO:uf C v)(yg:C.ie=ue C.I)(yf:C.io=qI C.I)(hs:uo v st)(hl:∀l∈ls,w2 v l):uk (uo v) (zQ C ls st):=by induction ls generalizing st with|nil=>exact uu hs|cons l _ ih=>exact uy (vU hO yg yf hs (hl l wK)) λ _ hs'=>ih hs' λ x hx=>hl x (vA _ hx)
lemma Bi {C:OC}{v c st}(hO:uf C v)(yg:C.ie=ue C.I)(yf:C.io=qI C.I)(hs:uo v st)(hc:¬Hd v c):uk (uo v) (yW C c st):=by induction c generalizing st with|nil=>exact uu hs|cons l _ ih=>exact uy (vU hO yg yf hs ((qs v l).2 λ h=>hc ⟨l,wK,h⟩)) λ _ hs'=>ih hs' λ ⟨x,hx,hw⟩=>hc ⟨x,vA _ hx,hw⟩
lemma Ej {C:OC}{v}(hO:uf C v):∀l∈wM C,w2 v l:=by intro l hl;unfold wM at hl;simp only[Bt] at hl;rcases hl with ((h0|h1)|h2)|h3;{obtain⟨x,hx,rfl⟩:=lM.mp h0;exact hO.o1 x (lR.mp hx)};{obtain⟨x,hx,hm⟩:=vM.mp h1;have yh:=lR.mp hx;simp only[Bt] at hm;rcases hm with (hA|hB)|hC;{split at hA;swap;{cases hA};rename_i hix;simp only[Bt] at hA;rcases hA with ((hR|hH)|hAc)|yf;{obtain⟨t0,ht,rfl⟩:=lM.mp hR;exact hO.o6 x t0 yh hix (lR.mp ht)};{simp only[Bs] at hH;subst hH;exact hO.ob x yh hix};{obtain⟨y,hy,hm2⟩:=vM.mp hAc;obtain⟨z,hz,rfl⟩:=lM.mp hm2;simp only[Dm,kd] at hz;have hy':=yX yh hy;have hz':=yX yh hz.1;exact hO.o8 x y z yh hix hz.2 hz'.1 hy'.2 hz'.2};{obtain⟨y,hy,hm2⟩:=vM.mp yf;have hy10:=lR.mp hy;split at hm2;{rename_i had;simp only[Bs] at hm2;subst hm2;exact (hO.oh x y yh hix hy10).1 had};{split at hm2;swap;{cases hm2};rename_i _ yd;simp only[sA,sN,qQ] at yd;simp only[Bs] at hm2;subst hm2;exact (hO.oh x y yh hix hy10).2 yd.2 yd.1}}};{obtain⟨y,hy,rfl⟩:=lM.mp hB;simp only[Dm,lR,sA,sO,kd] at hy;exact hO.o7 x y hy.2.1 hy.1 hy.2.2};{obtain⟨j,hj,rfl⟩:=lM.mp hC;exact hO.oe x j yh (lR.mp hj)}};{obtain⟨e,he,hm⟩:=vM.mp h2;have he14:=lR.mp he;have h0:=hO.oi 0 e (by omega) he14;have h1:=hO.oi 1 e (by omega) he14;simp only[yS,beq_self_eq_true,iT,show (1==0)=false by rfl,bF,iF] at h0 h1;simp only[mC,List.not_mem_nil,or_false] at hm;rcases hm with rfl|rfl|rfl|rfl;exact h0.1;exact h0.2;exact h1.1;exact h1.2};{obtain⟨x,hx,hm⟩:=vM.mp h3;have yh:=lR.mp hx;split at hm;{cases hm};rename_i hni;have hp:=hO.ok x yh (B5 hni);simp only[Bt] at hm;rcases hm with (hL|BB)|hEl;{obtain⟨h0,hh,rfl⟩:=lM.mp hL;rw[lR,Nat.lt_min] at hh;exact hp.1 h0 hh.1 hh.2};{obtain⟨h0,hh,hm2⟩:=vM.mp BB;rw[lR,Nat.lt_min] at hh;have hp2:=hp.2.1 h0 hh.1 hh.2;simp only[mC,List.not_mem_nil,or_false] at hm2;rcases hm2 with rfl|rfl;exact hp2.1;exact hp2.2};{split at hEl;swap;{cases hEl};rename_i hc;simp only[sA,sN,kd] at hc;simp only[Bs] at hEl;subst hEl;exact hp.2.2 hc.1 hc.2}}
lemma CM {C:OC}{v}(hO:uf C v)(yg:C.ie=ue C.I)(yf:C.io=qI C.I):uk (uo v) (CN C):=
  uy (An hO yg yf ⟨⟨fun _ _ _ h=>(by simp at h),fun _ _ _ h=>(by simp at h)⟩,(λ _ h=>nomatch h),fun _ h=>nomatch h⟩ (Ej hO)) λ _ hs=>qF hs
lemma CP {C:OC}{v a b acc c yk}(hO:uf C v)(hb:qE v a b)(yf:C.io=qI C.I)(y4:AW C a b c acc=some yk):∀l∈c,w2 v l->some l=yk\/some l=acc:=by have o0:∀(u:qv)(bs:q0),AW C a b bs (some u)=some yk->yk=some u:=(by intro u bs;induction bs with|nil=>intro h;simp[AW] at h;exact h.symm|cons y _ iy=>{intro h;unfold AW at iy h;dsimp only at h;cases y3:AV C a b y;{simp only[y3] at h;cases y2:(((u.1.beq y.1).rec false (u.2.rec (y.2.rec true false) y.2)):Bool);{simp only[y2] at h;cases h};simp only[y2] at h;exact iy h};{simp only[y3] at h;exact iy h}});induction c generalizing acc with|nil=>intro _ hl;cases hl|cons x xs ih=>{unfold AW at ih y4;dsimp only at y4;cases y3:AV C a b x;{simp only[y3] at y4;cases acc with| none=>intro l hl hw;rcases mC.mp hl with rfl|hl';{exact Or.inl (o0 l xs y4).symm};exact (ih y4 l hl' hw).elim Or.inl λ h2=>Or.inl (h2.trans (o0 x xs y4).symm)| some p=>{cases y2:(((p.1.beq x.1).rec false (p.2.rec (x.2.rec true false) x.2)):Bool);{simp only[y2] at y4;cases y4};simp only[y2] at y4;have he:p=x:=(by rcases p with ⟨p1,p2⟩;rcases x with ⟨x1,x2⟩;cases p2<;>cases x2<;>simp[bA] at y2;all_goals simp[y2]);subst he;intro l hl hw;rcases mC.mp hl with rfl|hl';{exact Or.inr rfl};exact ih y4 l hl' hw}};{simp only[y3] at y4;intro l hl hw;rcases mC.mp hl with rfl|hl';{exact (Bv hO hb yf y3 hw).elim};exact ih y4 l hl' hw}}
lemma Du {C:OC}{v a b c yk}(hO:uf C v)(hb:qE v a b)(yf:C.io=qI C.I)(hd:Hd v c)(y4:fU C a b c=some yk):∃l,some l=yk/\w2 v l:=by obtain⟨l,hl,hw⟩:=hd;rcases CP hO hb yf y4 l hl hw with h1|h2;{exact⟨l,h1,hw⟩};cases h2
lemma xT {C:OC}{v st cl}(hO:uf C v)(yg:C.ie=ue C.I)(yf:C.io=qI C.I)(hs:uo v st)(hd:Hd v cl):(uG C st cl=some none->False)/\∀s',uG C st cl=some (some s')->uo v s':=by have ho:∀s:St,uo v s->∀yk,fU C s.a s.b cl=some yk->(yk.rec (some none) (λ p=>some (ul C s p))=some none->False)/\∀s',yk.rec (some none) (λ p=>some (ul C s p))=some (some s')->uo v s':=λ s hs' yk y4=>(by obtain⟨l,rfl,hw⟩:=Du hO hs'.1 yf hd y4;have h1:=vU hO yg yf hs' hw;dsimp only;cases hos:ul C s l with|none=>{exact⟨(λ _=>h1.1 hos),fun _ e=>nomatch e⟩}|some s'=>{exact⟨(λ e=>nomatch e),fun _ e=>(by cases e;exact h1.2 s' hos)⟩});rcases st with ⟨a,b,e,em,i,im,d⟩;unfold uG;dsimp only;cases y4:fU C a b cl with| some yk=>exact ho ⟨a,b,e,em,i,im,d⟩ hs yk y4| none=>dsimp only;cases (d.land (em.lor im)).beq 0;{dsimp only;cases y6:kT ⟨a,b,e,em,i,im,d⟩ with|none=>{exact⟨(λ _=>(qF hs).1 y6),fun _ e=>nomatch e⟩}|some s1=>{dsimp only;have hs1:=(qF hs).2 s1 y6;rcases s1 with ⟨a1,b1,e1,em1,i1,im1,d1⟩;cases hfu1:fU C a1 b1 cl with|none=>{exact⟨(λ e=>nomatch e),fun _ e=>nomatch e⟩}|some yk=>{dsimp only;exact ho ⟨a1,b1,e1,em1,i1,im1,d1⟩ hs1 yk hfu1}}};exact⟨(λ e=>nomatch e),fun _ e=>nomatch e⟩
lemma wF {C:OC}{v st cl}(hO:uf C v)(yg:C.ie=ue C.I)(yf:C.io=qI C.I)(hs:uo v st)(hd:Hd v cl)(h:uc C st cl=true):False:=by have ho:∀s:St,uo v s->∀yk,fU C s.a s.b cl=some yk->yk.rec true (λ p=>(ul C s p).rec true λ s2=>(kT s2).rec true λ _=>false)=true->False:=λ s hs' yk y4 h'=>(by obtain⟨l,rfl,hw⟩:=Du hO hs'.1 yf hd y4;have h1:=vU hO yg yf hs' hw;cases hos:ul C s l with|none=>exact h1.1 hos|some s2=>{simp only[hos] at h';cases y6:kT s2 with|none=>exact (qF (h1.2 s2 hos)).1 y6|some _=>{simp only[y6] at h';cases h'}});rcases st with ⟨a,b,e,em,i,im,d⟩;unfold uc at h;dsimp only at h;cases y4:fU C a b cl with| some yk=>{simp only[y4] at h;exact ho ⟨a,b,e,em,i,im,d⟩ hs yk y4 h}| none=>{simp only[y4] at h;cases h0:(d.land (em.lor im)).beq 0;{simp only[h0] at h;cases y6:kT ⟨a,b,e,em,i,im,d⟩ with|none=>exact (qF hs).1 y6|some s1=>{have hs1:=(qF hs).2 s1 y6;simp only[y6] at h;rcases s1 with ⟨a1,b1,e1,em1,i1,im1,d1⟩;cases hfu1:fU C a1 b1 cl with|none=>{simp only[hfu1] at h;cases h}|some yk=>{simp only[hfu1] at h;exact ho ⟨a1,b1,e1,em1,i1,im1,d1⟩ hs1 yk hfu1 h}}};simp only[h0] at h;cases h}
lemma qm {C:OC}{v f w n}(hO:uf C v)(yg:C.ie=ue C.I)(yf:C.io=qI C.I)(h:q2 v f n)(i d g:Nat)(st:St)(j:Nat)(hs:uo v st)(hc:q5 C f w n i d g st=some j):False:=by induction i generalizing d g st with|zero=>cases hc|succ k ih=>{unfold q5 at ih hc;dsimp only at hc;cases hlt:(qj w n d g).1.blt n;{simp only[hlt] at hc;cases hc};simp only[hlt] at hc;have hlt':=kd.mp hlt;cases k with| zero=>{cases hl:uc C st (f (qj w n d g).1);{simp only[hl] at hc;cases hc};exact wF hO yg yf hs (h _ hlt') hl}| succ q=>{have hst:=xT hO yg yf hs (h _ hlt');cases hr:uG C st (f (qj w n d g).1) with|none=>{simp only[hr] at hc;cases hc}|some yk=>{simp only[hr] at hc;cases yk with|none=>exact hst.1 hr|some s'=>exact ih _ _ s' (hst.2 s' hr) hc}}}
lemma Cj {C:OC}{v f w n}(hO:uf C v)(yg:C.ie=ue C.I)(yf:C.io=qI C.I)(h:q2 v f n)(c d g:Nat)(st:St)(hs:uo v st):(AQ C f w n c d g st=some none->False)/\∀p,AQ C f w n c d g st=some (some p)->uo v p.1:=by induction c generalizing d g st with| zero=>{have h0:AQ C f w n 0 d g st=(kT st).rec (some none) (λ s=>some (some (s,g))):=rfl;rw[h0];cases y6:kT st with|none=>{exact⟨(λ _=>(qF hs).1 y6),fun _ e=>nomatch e⟩}|some s=>{exact⟨(λ e=>nomatch e),fun _ e=>(by cases e;exact (qF hs).2 s y6)⟩}}| succ c ih=>{unfold AQ at ih ⊢;dsimp only;cases hlt:(qj w n d g).1.blt n;{exact⟨(λ e=>nomatch e),fun _ e=>nomatch e⟩};have hst:=xT hO yg yf hs (h _ (kd.mp hlt));cases hr:uG C st (f (qj w n d g).1) with|none=>{exact⟨(λ e=>nomatch e),fun _ e=>nomatch e⟩}|some yk=>{cases yk with|none=>{exact⟨(λ _=>hst.1 hr),fun _ e=>nomatch e⟩}|some s'=>{exact ih _ _ s' (hst.2 s' hr)}}}
lemma BK {C:OC}{v B w m i h st}(hO:uf C v)(yg:C.ie=ue C.I)(yf:C.io=qI C.I)(y7:q2 v B i)(hs:uo v st)(hc:wU C B w m i h st=true):False:=by induction m generalizing i h st with| zero=>{have h0:wU C B w 0 i h st=(q5 C B w i (qr h).1 0 (qr h).2 st).rec false (λ _=>true):=rfl;rw[h0] at hc;cases h1:q5 C B w i (qr h).1 0 (qr h).2 st with|none=>{simp only[h1] at hc;cases hc}|some j=>exact qm hO yg yf y7 _ _ _ st j hs h1}| succ m ih=>{unfold wU at hc;dsimp only at hc;have y8:Hd v (B i):=(by by_contra hnh;have hn:=Bi hO yg yf hs hnh;cases y5:yW C (B i) st with| none=>exact hn.1 y5| some s0=>{simp only[y5] at hc;cases hz:(qr h).1.beq 0;{simp only[hz] at hc;cases hq5:q5 C B w i (qr h).1 0 (qr h).2 s0 with|none=>{simp only[hq5] at hc;cases hc}|some j=>exact qm hO yg yf y7 _ _ _ s0 j (hn.2 s0 y5) hq5};{simp only[hz] at hc;cases y6:kT s0 with|none=>exact (qF (hn.2 s0 y5)).1 y6|some _=>{simp only[y6] at hc;cases hc}}});have y7':q2 v B (i+1):=λ j hj=>(Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj)).elim (y7 j) (λ e=>e▸y8);have hst:∀h',((B i).rec (wU C B w m (i.add 1) h' st) (λ l r _=>r.rec ((ul C st l).rec true λ s0=>(kT s0).rec true λ s=>wU C B w m (i.add 1) h' s) (λ _ _ _=>wU C B w m (i.add 1) h' st)))=true->False:=λ h' hx=>(by cases hci:B i with|nil=>{simp only[hci,xE] at hx;exact ih y7' hs hx}|cons l ls=>cases ls with| nil=>{simp only[hci,xE] at hx y8;have hwl:w2 v l:=(by obtain⟨x,hx1,hw⟩:=y8;rcases Bs.mp hx1 with rfl;exact hw);have ho1:=vU hO yg yf hs hwl;cases hos:ul C st l with|none=>exact ho1.1 hos|some s0=>{simp only[hos] at hx;cases y6:kT s0 with|none=>exact (qF (ho1.2 s0 hos)).1 y6|some s'=>{simp only[y6] at hx;exact ih y7' ((qF (ho1.2 s0 hos)).2 s' y6) hx}}}| cons _ _=>{simp only[hci,xE] at hx;exact ih y7' hs hx});cases y5:yW C (B i) st with| none=>{simp only[y5] at hc;cases hz:(qr h).1.beq 0;{simp only[hz] at hc;cases hc};{simp only[hz] at hc;exact hst _ hc}}| some s0=>{simp only[y5] at hc;cases hz:(qr h).1.beq 0;{simp only[hz] at hc;cases hq5:q5 C B w i (qr h).1 0 (qr h).2 s0 with|none=>{simp only[hq5] at hc;cases hc}|some h'=>{simp only[hq5] at hc;exact hst h' hc}};{simp only[hz] at hc;cases y6:kT s0 with|none=>{simp only[y6] at hc;exact hst _ hc}|some _=>{simp only[y6] at hc;cases hc}}}}
end OS
lemma sc {gi k I m t c x}(f:Nat->Nat)(d:Nat->q0)(nb nd w h:Nat)(hqt:qt gi k I m t c x f d nb nd w h=true):Unsat gi k I m 0 t c x:=by intro v hEn hO;unfold qt at hqt;dsimp only at hqt;have hIe:(ua gi k I m t c x).ie=ue (ua gi k I m t c x).I:=(by simp[ua,uP]);have hIo:(ua gi k I m t c x).io=qI (ua gi k I m t c x).I:=(by simp[ua,uP]);have hO':OK (ua gi k I m t c x).gi (ua gi k I m t c x).k (ua gi k I m t c x).I (ua gi k I m t c x).m (ua gi k I m t c x).t (ua gi k I m t c x).c (ua gi k I m t c x).x v:=(by simpa[ua,uP] using hO);cases hall:wA (AJ gi k I m 0 t c x) f nb;{simp only[hall] at hqt;cases hqt};simp only[hall] at hqt;have hq2:=EL hEn hall (e:=d);have his:=CM hO' hIe hIo;cases hi0:CN (ua gi k I m t c x) with|none=>exact his.1 hi0|some s0=>{simp only[hi0] at hqt;have hru:=Cj (w:=w) hO' hIe hIo hq2 (qr h).1 0 (qr h).2 s0 (his.2 s0 hi0);cases hru0:AQ (ua gi k I m t c x) (B1 (wP gi k I m t c x) (BD f) d nb) w nb (qr h).1 0 (qr h).2 s0 with| none=>{simp only[hru0] at hqt;cases hqt}|some res=>{simp only[hru0] at hqt;cases res with|none=>exact hru.1 hru0|some p=>exact BK hO' hIe hIo hq2 (hru.2 p hru0) hqt}}
end RP

section
private abbrev tS (n:Nat):=Finset (Fin n)
private abbrev tX (n:Nat):=Fin n->Bool
private abbrev tY (n:Nat):=Fin n->Nat
private abbrev tK:=Finset Nat
private abbrev tL:=List Bool
private abbrev tJ:=Nat×Bool
private abbrev tG:=Bool×Nat×Nat
private abbrev tF:=Finset
open List renaming all_eq_true->p0,any_cons->p1,any_eq_true->p2,getD_eq_getElem?_getD->p3,getElem?_append_left->p4,getElem?_eq_getElem->p5,getElem?_map->p6,getElem_of_mem->p7,length_ofFn->p8,length_singleton->p9,length_take->p10,map_append->p11,map_cons->p12,map_nil->p13,mem_cons_self->p14,mem_filter->p15,mem_map->p16,mem_range->p17,mem_toFinset->p18,nodup_append->p19,range->p20,toFinset_card_of_nodup->p21
open Nat renaming find->p22,find_min->p23,find_spec->p24,not_lt->p25,one_shiftLeft->p26,testBit_or->p27,zero_testBit->p28
open Finset renaming card_eq_one->p29,card_filter->p30,card_filter_add_card_filter_not->p31,card_image_of_injOn->p32,card_image_of_injective->p33,card_le_card->p34,card_sdiff_add_card_eq_card->p35,disjoint_left->p36,eq_empty_of_forall_notMem->p37,filter_filter->p38,image_nonempty->p39,inter_subset_right->p40,le_max'->p41,max'_mem->p42,mem_insert->p43,mem_sigma->p44,mem_toList->p45,one_lt_card->p46,range->p47,singleton_injective->p48,singleton_subset_iff->p49,sum_add_distrib->p50,sum_congr->p51,sum_eq_zero->p52,univ->p53
open Bool renaming eq_false_iff->p54,false->p55,false_and->p56,false_or->p57,noConfusion->p58,not_eq_false->p59,not_not->p60,not_true->p61,or_assoc->p62,true->p63,true_and->p64
open Prod renaming fst->p65
open Sum (inl inr)
open List renaming length->tD
namespace DT
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Finset (mem_coe mem_biUnion sum_subset mem_product filter_congr univ)
namespace A0
abbrev RT:=@Relation.ReflTransGen
abbrev rC:=@Relation.ReflTransGen.cases_head
abbrev rI:=@Relation.ReflTransGen.head_induction_on
abbrev sI:=@Nat.strong_induction_on
abbrev oF:=@List.ofFn
lemma lL{a b c:Nat}:a<b->b<=c->a<c:=lt_of_lt_of_le
lemma dT{p:Prop}[Decidable p]:(decide p=p63)=p:=decide_eq_true_eq
lemma m0{α}[DecidableEq α](a:α):a∈({a}:tF α):=Finset.mem_singleton_self a
noncomputable abbrev cP:=@Classical.decPred
lemma bA{a b:Bool}:((a&&b)=p63)=(a=p63/\b=p63):=Bool.and_eq_true a b
lemma bO{a b:Bool}:((a||b)=p63)=(a=p63\/b=p63):=Bool.or_eq_true a b
abbrev EP:=@Equiv.Perm
lemma mF{α}{s:tF α}{p}[DecidablePred p]{a}:a∈s.filter p<->a∈s/\p a:=Finset.mem_filter
lemma mS{α}[DecidableEq α]{a b:α}:a∈({b}:tF α)<->a=b:=Finset.mem_singleton
lemma mR{n m:Nat}:n∈p47 m<->n<m:=Finset.mem_range
lemma mI{α}[DecidableEq α]{s t:tF α}{a}:a∈s∩t<->a∈s/\a∈t:=Finset.mem_inter
lemma mU{α}[Fintype α](a:α):a∈(p53:tF α):=Finset.mem_univ a
lemma mD{α}[DecidableEq α]{s t:tF α}{a}:a∈s\t<->a∈s/\a∉t:=Finset.mem_sdiff
lemma mG{α β}[DecidableEq β]{f:α->β}{s:tF α}{b}:b∈s.image f<->∃a∈s,f a=b:=Finset.mem_image
lemma mN{α}[DecidableEq α]{s t:tF α}{a}:a∈s∪t<->a∈s\/a∈t:=Finset.mem_union
lemma nE{α}(a:α):a∉(∅:tF α):=Finset.notMem_empty a
abbrev U0:=Σ _:Nat,Nat
abbrev rH:=@Relation.ReflTransGen.head
abbrev rR:=@Relation.ReflTransGen.refl
abbrev rK:=@Relation.ReflTransGen.cases_tail
abbrev rT:=@Relation.ReflTransGen.tail
abbrev fE:=@Finset.eq_empty_iff_forall_notMem
abbrev fS:=@Finset.sum_filter_add_sum_filter_not
abbrev fN:=@Finset.not_nonempty_iff_eq_empty
abbrev fU:=@Finset.card_union_of_disjoint
abbrev fI:=@Finset.inter_subset_left
abbrev lP:=@List.length_pos_of_ne_nil
abbrev lR:=List.finRange
abbrev lS:=@List.mem_singleton
abbrev nA:=@Nat.add_sub_cancel_left
abbrev nL:=@Nat.le_add_right
abbrev bF:=Bool.false_eq_true
abbrev lA:=@List.length_append
abbrev lO:=@List.foldl_cons
abbrev o1:=@Or.inl
abbrev o2:=@Or.inr
abbrev nZ:=@Nat.zero_le
abbrev nO:=@Nat.zero_lt_one
abbrev nT:=@Nat.lt_of_lt_of_le
lemma fw{α}(a:α):({a}:tF α).card=1:=Finset.card_singleton a
abbrev fz:=@Finset.card_pos
abbrev gk:=@Finset.not_nonempty_empty
abbrev g5:=p47
abbrev g6:=@List.mem_append
abbrev g8:=@Finset.card_eq_zero
abbrev gI:=@Finset.filter_eq_empty_iff
abbrev hC:=@List.mem_finRange
abbrev hE:=@Finset.single_le_sum
abbrev hD:=@dite_eq_left
abbrev hF:=@Sum.inl.injEq
abbrev hG:=@List.getElem_append_left
abbrev hH:=@List.getElem_append_right
abbrev hI:=@Option.some.injEq
abbrev hJ:=@Nat.not_lt_zero
abbrev hK:=@List.length_replicate
abbrev hL:=@List.getElem_mem
abbrev hN:=@Finset.card_le_card_of_injOn
abbrev hO:=@Finset.card_filter_le
end A0
section
open A0
def xp:Bool->Bool->Bool->Bool
 | true,a,b=>a&&b
 | false,a,b=>a||b
@[simp] lemma xO(a b:Bool):xp p63 a b=(a&&b):=rfl
@[simp] lemma B3(a b:Bool):xp p55 a b=(a||b):=rfl
abbrev qD:=List (tG)
abbrev Dag:=qD
def gZ(D:qD)(j:Nat):Bool:=(D.getD j (p55,0,0)).1
def yx(D:qD)(j:Nat):Nat:=(D.getD j (p55,0,0)).2.1
def yf(D:qD)(j:Nat):Nat:=(D.getD j (p55,0,0)).2.2
def zp(w:tL)(g:tG):tL:=w++[xp g.1 (w.getD g.2.1 p55) (w.getD g.2.2 p55)]
def wl(D:qD)(w:tL):tL:=D.foldl zp w
def fO(D:qD){n:Nat}(x:tX n)(w:Nat):Bool:=(wl D (oF x)).getD w p55
abbrev val(D:qD){n:Nat}:=@fO D n
def q0(n:Nat)(D:qD):Prop:=∀j,j<(tD D)->yx D j<n+j/\yf D j<n+j/\yx D j≠yf D j
def qg(D:qD)(w:Nat):tK:=(g5 (tD D)).filter (λ j=>yx D j=w\/yf D j=w)
def kW (D:qD)(w:Nat):Nat:=(qg D w).card
def b5(n:Nat)(D:qD):Prop:=∀w,w+1<n+(tD D)->1<=kW D w
def fV(n:Nat)(D:qD):Prop:=q0 n D/\b5 n D/\D≠[]
abbrev C8:=fV
def qb(n:Nat)(D:qD):Nat:=n+(tD D)-1
def q9{n:Nat}(v:Fin n):tX n:=λ i=>decide (i=v)
def fM(n:Nat)(D:qD)(w:Nat):tS n:=univ.filter (λ v=>fO D (q9 v) w=p63)
abbrev Cc:=fM
def q6(D:qD)(K:tK):Nat:=∑ w∈K,(kW D w-1)
def kS(n:Nat)(D:qD):tK:=g5 (n+(tD D)-1)
def yr(n:Nat)(D:qD):Nat:=q6 D (kS n D)
def fJ(n:Nat)(D:qD):Nat:=q6 D ((kS n D).filter (λ w=>(fM n D w).Nonempty))
def vO (n:Nat)(D:qD):Nat:=q6 D ((kS n D).filter (λ w=>¬(fM n D w).Nonempty))
def kl(n:Nat)(D:qD):tK:=(g5 (n+(tD D))).filter (λ w=>2<=kW D w)
def fX(n:Nat)(D:qD):tS n:=(kl n D).biUnion (fM n D)
def kK (n:Nat)(D:qD):Finset (Fin n):=univ \ fX n D
def qZ(n:Nat)(D:qD):tF U0:=(kS n D).sigma (λ w=>g5 (kW D w-1))
def ww(n:Nat)(D:qD):tF U0:=(qZ n D).filter (λ u=>(fM n D u.1).Nonempty)
def jw(D:qD):tF (tJ):=g5 (tD D)×ˢ p53
def fC(D:qD)(e:tJ):Nat:=if e.2=p63 then yf D e.1 else yx D e.1
def qc(n:Nat)(D:qD)(K:tK):tF (tJ):=(jw D).filter (λ e=>fC D e∈K/\n+e.1∉K)
def w5(n:Nat)(D:qD)(K:tK):tK:=(g5 (tD D)).filter (λ j=>n+j∈K/\yx D j∈K/\yf D j∈K)
def z8(n:Nat)(K:tK):tK:=K.filter (λ w=>w<n)
def q2(n:Nat)(D:qD)(T:tS n):tK:=(g5 (n+(tD D))).filter (λ w=>(fM n D w∩T).Nonempty)
def q4(n:Nat)(D:qD)(x y:Fin n):tK:=(g5 (n+(tD D))).filter (λ w=>x∈fM n D w/\y∉fM n D w)
def gN(n:Nat)(D:qD)(b:tY n):Prop:=∀v∈fX n D,2<=kW D (b v)/\fM n D (b v)={v}
abbrev Df:=gN
def qh(n:Nat)(D:qD)(b:tY n):tF U0:=(fX n D).image (λ v=>(⟨b v,0⟩:U0))
def kU (n:Nat)(D:qD)(b:Fin n->Nat):Finset (U0):=ww n D \ qh n D b
section
variable (D:qD)(j:Nat)(h:j<(tD D))
include D j h
lemma xd :gZ D j=(D[j]).1:=by simp[gZ,p5 h]
lemma xe :yx D j=(D[j]).2.1:=by simp[yx,p5 h]
lemma xf :yf D j=(D[j]).2.2:=by simp[yf,p5 h]
end
lemma km(g:tG)(D:qD)(w:tL):wl (g::D) w=wl D (zp w g):=rfl
lemma vi(D E:qD)(w:tL):wl (D++E) w=wl E (wl D w):=by simp[wl,List.foldl_append]
lemma zf(w:tL)(g:tG):(zp w g).length=w.length+1:=by simp[zp]
lemma jk(D:qD):∀w:tL,(wl D w).length=w.length+(tD D):=by induction D with|nil=>{intro w;simp[wl]}|cons g D ih=>{intro w;rw[km,ih,zf];simp;omega}
lemma jo(w:tL)(g:tG)(i:Nat)(h:i<w.length):(zp w g).getD i p55=w.getD i p55:=by simp[zp,p4 h]
lemma jx(D:qD):∀(w:tL) (i:Nat),i<w.length->(wl D w).getD i p55=w.getD i p55:=by induction D with|nil=>{intro w i _;rfl}|cons g D ih=>{intro w i h;rw[km,ih _ _ (by rw[zf];omega),jo _ _ _ h]}
lemma b6(w:tL)(i:Nat)(h:w.length<=i):w.getD i p55=p55:=by simp[List.getElem?_eq_none h]
lemma zq(w:tL)(g:tG):(zp w g).getD w.length p55=xp g.1 (w.getD g.2.1 p55) (w.getD g.2.2 p55):=by simp[zp]
lemma kn(D:qD)(w:tL)(j:Nat)(a:j<(tD D)):(wl D w).getD (w.length+j) p55=xp (gZ D j) ((wl (D.take j) w).getD (yx D j) p55) ((wl (D.take j) w).getD (yf D j) p55):=by have c:D=D.take j++D[j]::D.drop (j+1):=by{simp};have d:(wl (D.take j) w).length=w.length+j:=by{rw[jk,p10];omega};rw[xd D j a,xe D j a,xf D j a];conv_lhs=>{rw[c,vi,km]};rw[jx _ _ _ (by rw[zf,d];omega),<-d,zq]
lemma zg(D:qD)(w:tL)(j i:Nat)(a:i<w.length+j)(c:j<=(tD D)):(wl (D.take j) w).getD i p55=(wl D w).getD i p55:=by have d:D=D.take j++D.drop j:=by{simp};have g:(wl (D.take j) w).length=w.length+j:=by{rw[jk,p10];omega};conv_rhs=>{rw[d,vi]};rw[jx (D.drop j) (wl (D.take j) w) i (by rw[g];exact a)]
section
variable (D:qD){n:Nat}(x:tX n)
include D n x
lemma qa(i:Nat)(h:i<n):fO D x i=x ⟨i,h⟩:=by unfold fO;rw[jx _ _ _ (by simpa using h)];simp[h]
lemma z0(w:Nat)(h:n+(tD D)<=w):fO D x w=p55:=by unfold fO;exact b6 _ _ (by rw[jk];simpa using h)
lemma xx(k w:Nat)(a:w<n+k)(c:k<=(tD D)):fO (D.take k) x w=fO D x w:=by unfold fO;exact zg D _ k w (by simpa using a) c
end
lemma qu{n:Nat}{D:qD}(c:q0 n D)(x:tX n)(j:Nat)(a:j<(tD D)):fO D x (n+j)=xp (gZ D j) (fO D x (yx D j)) (fO D x (yf D j)):=by obtain⟨g,d,-⟩:=c j a;have h:=kn D (oF x) j a;simp only[p8] at h;unfold fO;rw[h,zg D _ j _ (by simpa using g) a.le,zg D _ j _ (by simpa using d) a.le]
lemma jy{n:Nat}{D:qD}(c:q0 n D)(x:tX n)(f:Nat->Bool)(a:∀i (h:i<n),f i=x ⟨i,h⟩)(d:∀j,j<(tD D)->f (n+j)=xp (gZ D j) (f (yx D j)) (f (yf D j))):∀w,w<n+(tD D)->fO D x w=f w:=by intro w;induction w using sI with|_ w ih=>{intro q;by_cases l:w<n;{rw[qa D x w l,a w l]};{obtain⟨j,rfl⟩:∃j,w=n+j:=⟨w-n,by omega⟩;have g:j<(tD D):=by{omega};obtain⟨p,m,-⟩:=c j g;rw[qu c x j g,d j g,ih _ p (by omega),ih _ m (by omega)]}}
abbrev ko:=Bool ⊕ Nat
def qv(W:tL):ko->Bool
 | inl b=>b
 | inr k=>W.getD k p55
def wz(m:List ko)(i:Nat):ko:=m.getD i (inl p55)
def wf(t:Bool):ko->ko->ko ⊕ (Nat×Nat)
 | inl a,r=>inl (if a=t then r else inl a)
 | inr i,inl b=>inl (if b=t then inr i else inl b)
 | inr i,inr j=>if i=j then inl (inr i) else inr (i,j)
def w9:GateOp->Bool
 | GateOp.and=>p63
 | _=>p55
def qi(n:Nat)(st:List ko×qD)(g:Gate):List ko×qD:=match g.inputs with|[]=>(st.1++[inl (w9 g.op)],st.2)|[a]=>(st.1++[wz st.1 a],st.2)|a::b::_=>match wf (w9 g.op) (wz st.1 a) (wz st.1 b) with|inl r=>(st.1++[r],st.2)|inr p=>(st.1++[inr (n+st.2.length)],st.2++[(w9 g.op,p.1,p.2)])
def jp(B:Nat):ko->Prop
 | inl _=>True
 | inr k=>k<B
def v6(n:Nat)(st:List ko×qD):Prop:=q0 n st.2/\∀r∈st.1,jp (n+st.2.length) r
lemma xg{B a:Nat}(h:B<=a)(r:ko)(c:jp B r):jp a r:=by rcases r with b|k;{trivial};{exact lL c h}
lemma yg(W:tL)(m:List ko)(i:Nat):qv W (wz m i)=(m.map (qv W)).getD i p55:=by simp only[wz,p3,p6];cases m[i]?<;>rfl
lemma zh(B:Nat)(m:List ko)(a:∀r∈m,jp B r)(i:Nat):jp B (wz m i):=by simp only[wz,p3];rcases h:m[i]? with _|r;{trivial};{exact a r (List.mem_of_getElem? h)}
lemma vs(W:tL)(g:tG)(r:ko)(a:jp W.length r):qv (zp W g) r=qv W r:=by rcases r with b|k;{rfl};{exact jo W g k a}
lemma x5(t:Bool)(W:tL)(a b r:ko)(h:wf t a b=inl r):qv W r=xp t (qv W a) (qv W b):=by rcases a with a|i;{simp only[wf,hF] at h;subst h;cases t<;>cases a<;>simp[qv]};{rcases b with b|j;{simp only[wf,hF] at h;subst h;cases t<;>cases b<;>simp[qv]};{simp only[wf] at h;split_ifs at h with hij;simp only[hF] at h;subst h;subst hij;cases t<;>simp[qv]}}
lemma xh(B:Nat)(t:Bool)(a b r:ko)(c:jp B a)(d:jp B b)(h:wf t a b=inl r):jp B r:=by rcases a with a|i;{simp only[wf,hF] at h;subst h;split_ifs;{exact d};{trivial}};{rcases b with b|j;{simp only[wf,hF] at h;subst h;split_ifs;{exact c};{trivial}};{simp only[wf] at h;split_ifs at h;simp only[hF] at h;subst h;exact c}}
lemma x6(t:Bool)(a b:ko)(p:Nat×Nat)(h:wf t a b=inr p):a=inr p.1/\b=inr p.2/\p.1≠p.2:=by rcases a with a|i;{simp[wf] at h};{rcases b with b|j;{simp[wf] at h};{simp only[wf] at h;split_ifs at h with hij;cases h;exact⟨rfl,rfl,hij⟩}}
section
variable (op:GateOp)(a:op∈({GateOp.and,GateOp.or}:Set GateOp))
include op a
lemma xz :op.eval []=w9 op:=by rcases a with rfl|rfl<;>rfl
lemma b3(u:Bool):op.eval [u]=u:=by rcases a with rfl|rfl<;>simp[GateOp.eval]
lemma x7(u v:Bool):op.eval [u,v]=xp (w9 op) u v:=by rcases a with rfl|rfl<;>simp[GateOp.eval,w9]
end
lemma v7(D E:qD)(k:Nat)(h:k<(tD D)):(D++E).getD k (p55,0,0)=D.getD k (p55,0,0):=by simp[p4 h]
lemma kp(D:qD)(g:tG):(D++[g]).getD (tD D) (p55,0,0)=g:=by simp[]
lemma vz{n:Nat}{D:qD}(d:q0 n D)(t:Bool)(i j:Nat)(c:i<n+(tD D))(a:j<n+(tD D))(l:i≠j):q0 n (D++[(t,i,j)]):=by intro k m;simp only[lA,p9] at m;by_cases h:k<(tD D);{simp only[yx,yf,v7 D _ k h];exact d k h};{have g:k=(tD D):=by{omega};subst g;simp only[yx,yf,kp];exact⟨c,a,l⟩}
lemma k1{n:Nat}{D:qD}(a:q0 n D)(k:Nat):q0 n (D.take k):=by intro j g;simp only[p10] at g;have d:j<k:=by{omega};have c:j<(tD D):=by{omega};have e:(D.take k).getD j (p55,0,0)=D.getD j (p55,0,0):=by{simp[d]};simp only[yx,yf,e];exact a j c
lemma kq(n:Nat)(st:List ko×qD)(g:Gate)(d:g.op∈({GateOp.and,GateOp.or}:Set GateOp)/\g.inputs.length<=2)(h:v6 n st):v6 n (qi n st g)/\(qi n st g).2.length<=st.2.length+1/\∀(x:tX n) (w:tL),st.1.map (qv (wl st.2 (oF x)))=w->(qi n st g).1.map (qv (wl (qi n st g).2 (oF x)))=w++[g.op.eval (g.inputs.map λ i=>w.getD i p55)]:=by obtain⟨m,D⟩:=st;obtain⟨op,L⟩:=g;obtain⟨q,v⟩:=d;obtain⟨J,l⟩:=h;dsimp only at J l q v ⊢;rcases L with _|⟨a,_|⟨b,_|⟨c,P⟩⟩⟩;{exact⟨⟨J,λ r j=>by{simp only[qi,g6,lS] at j;rcases j with j|rfl;exact l r j;trivial}⟩,by simp[qi],λ x w y=>by{subst y;simp only[qi,p11,p12,p13,qv,xz op q]}⟩};{exact⟨⟨J,λ r j=>by{simp only[qi,g6,lS] at j;rcases j with j|rfl;exact l r j;exact zh _ m l a}⟩,by simp[qi],λ x w y=>by{subst y;simp only[qi,p11,p12,p13,b3 op q,yg]}⟩};{have H:=zh _ m l a;have z:=zh _ m l b;rcases hc:wf (w9 op) (wz m a) (wz m b) with r|p;{exact⟨⟨by simpa only[qi,hc] using J,λ K j=>by{simp only[qi,hc,g6,lS] at j ⊢;rcases j with j|rfl;exact l K j;exact xh _ _ _ _ _ H z hc}⟩,by simp[qi,hc],λ x w y=>by{subst y;simp only[qi,hc,p11,p12,p13,x7 op q,x5 _ (wl D (oF x)) _ _ _ hc,yg]}⟩};{obtain⟨R,Q,M⟩:=x6 _ _ _ _ hc;rw[R] at H;rw[Q] at z;exact⟨⟨by simpa only[qi,hc] using vz J (w9 op) p.1 p.2 H z M,λ K j=>by{simp only[qi,hc,g6,lS,lA,p9] at j ⊢;rcases j with j|rfl;exact xg (by omega) K (l K j);show n+(tD D)<n+((tD D)+1);omega}⟩,by simp[qi,hc],λ x w y=>by{subst y;have u:=jk D (oF x);rw[p8] at u;have hW':wl (D++[(w9 op,p.1,p.2)]) (oF x)=zp (wl D (oF x)) (w9 op,p.1,p.2):=by{rw[vi];rfl};have X:m.map (qv (zp (wl D (oF x)) (w9 op,p.1,p.2)))=m.map (qv (wl D (oF x))):=List.map_congr_left (λ r j=>vs _ _ r (u.symm▸l r j));have U:(zp (wl D (oF x)) (w9 op,p.1,p.2)).getD (n+(tD D)) p55=xp (w9 op) ((m.map (qv (wl D (oF x)))).getD a p55) ((m.map (qv (wl D (oF x)))).getD b p55):=by{rw[<-u,zq,<-yg,<-yg,R,Q];rfl};simp only[qi,hc,hW',p11,p12,p13,X,qv,U,x7 op q]}⟩}};{simp at v}
lemma kr(n:Nat)(a:List Gate)(c:∀g∈a,g.op∈({GateOp.and,GateOp.or}:Set GateOp)/\g.inputs.length<=2):∀st:List ko×qD,v6 n st->v6 n (a.foldl (qi n) st)/\(a.foldl (qi n) st).2.length<=st.2.length+a.length/\∀(x:tX n) (w:tL),st.1.map (qv (wl st.2 (oF x)))=w->(a.foldl (qi n) st).1.map (qv (wl (a.foldl (qi n) st).2 (oF x)))=a.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i p55)]) w:=by induction a with|nil=>{exact λ st h=>⟨h,by simp,λ _ _ d=>d⟩}|cons g a ih=>{intro st h;obtain⟨q,v,p⟩:=kq n st g (c g (by simp)) h;obtain⟨m,u,l⟩:=ih (λ r j=>c r (by simp[j])) _ q;exact⟨m,by{simp only[lO,List.length_cons];omega},λ x w d=>by{simp only[lO];exact l x _ (p x w d)}⟩}
lemma b7(n:Nat)(x:tX n):((p20 n).map inr).map (qv (wl ([]:qD) (oF x)))=oF x:=by apply List.ext_getElem;{simp};{intro i a c;simp only[List.length_map,List.length_range] at a;simp[qv,wl,a]}
lemma z3{n:Nat}(C:Circuit)(a:Monotone2 C):(∃b:Bool,∀x:tX n,C.eval (oF x)=b)\/(∃i:Fin n,∀x:tX n,C.eval (oF x)=x i)\/(∃D:qD,q0 n D/\D≠[]/\(tD D)<=C.size/\∀x:tX n,fO D x (qb n D)=C.eval (oF x)):=by obtain⟨⟨v,l⟩,d,c⟩:=kr n C.gates a ((p20 n).map inr,([]:qD)) ⟨λ j z=>absurd z (by simp),λ r g=>by{simp only[p16,p17] at g;obtain⟨k,hk,rfl⟩:=g;simpa[jp] using hk}⟩;generalize C.gates.foldl (qi n) ((p20 n).map inr,([]:qD))=st at v l d c;obtain⟨m,D⟩:=st;dsimp only at v l d c;have p:∀x:tX n,C.eval (oF x)=qv (wl D (oF x)) (wz m C.output):=λ x=>by{rw[yg,c x (oF x) (b7 n x)];rfl};have hk:=zh _ m l C.output;rcases g:wz m C.output with b|k;{exact .inl ⟨b,λ x=>by{rw[p x,g];rfl}⟩};{rw[g] at hk;have hk':k<n+(tD D):=hk;by_cases q:k<n;{exact .inr (.inl ⟨⟨k,q⟩,λ x=>by{rw[p x,g];exact qa D x k q}⟩)};{have u:(D.take (k-n+1)).length=k-n+1:=by{rw[p10];omega};exact .inr (.inr ⟨D.take (k-n+1),k1 v _,λ h=>by{rw[h] at u;simp at u},by{simp only[List.length_nil,Nat.zero_add] at d;unfold Circuit.size;omega},λ x=>by{have y:qb n (D.take (k-n+1))=k:=by{unfold qb;rw[u];omega};rw[y,xx D x (k-n+1) k (by omega) (by omega),p x,g];rfl}⟩)}}
lemma zi{D:qD}{w:Nat}(h:kW D w=0)(j:Nat)(a:j<(tD D)):yx D j≠w/\yf D j≠w:=by unfold kW qg at h;rw[g8,gI] at h;have:=h (mR.2 a);tauto
def v8(c a:Nat):Nat:=if c<a then a-1 else a
def qw(c w:Nat):Nat:=if w<c then w else w+1
def y0(n j:Nat)(D:qD):qD:=(D.eraseIdx j).map (λ g=>(g.1,v8 (n+j) g.2.1,v8 (n+j) g.2.2))
lemma yb(n j:Nat)(D:qD)(a:j<(tD D)):(y0 n j D).length=(tD D)-1:=by simp[y0,List.length_eraseIdx,a]
lemma k2(n j:Nat)(D:qD)(k:Nat)(c:qw j k<(tD D)):gZ (y0 n j D) k=gZ D (qw j k)/\yx (y0 n j D) k=v8 (n+j) (yx D (qw j k))/\yf (y0 n j D) k=v8 (n+j) (yf D (qw j k)):=by have e:(y0 n j D).getD k (p55,0,0)=((D.getD (qw j k) (p55,0,0)).1,v8 (n+j) (D.getD (qw j k) (p55,0,0)).2.1,v8 (n+j) (D.getD (qw j k) (p55,0,0)).2.2):=by{simp only[y0,p3,p6,List.getElem?_eraseIdx];unfold qw at c ⊢;split_ifs at c ⊢<;>simp[p5 c]};unfold gZ yx yf;rw[e];exact⟨rfl,rfl,rfl⟩
section
variable {n:Nat}{D:qD}(g:q0 n D)(j:Nat)(c:j<(tD D))(d:kW D (n+j)=0)
include n D g j c d
lemma jq :q0 n (y0 n j D):=by intro k u;rw[yb n j D c] at u;have hk':qw j k<(tD D):=by{unfold qw;split_ifs<;>omega};have h:(k<j/\qw j k=k)\/(j<=k/\qw j k=k+1):=by{unfold qw;split_ifs<;>omega};obtain⟨r,q,i⟩:=g _ hk';obtain⟨ra,p⟩:=zi d _ hk';obtain⟨-,m,l⟩:=k2 n j D k hk';rw[m,l];generalize qw j k=k' at *;generalize yx D k'=a at *;generalize yf D k'=b at *;refine⟨?_,?_,?_⟩<;>unfold v8<;>split_ifs<;>omega
lemma xi(x:tX n)(w:Nat)(h:w<n+((tD D)-1)):fO (y0 n j D) x w=fO D x (qw (n+j) w):=by refine jy (jq g j c d) x (λ u=>fO D x (qw (n+j) u)) (λ i l=>by{show fO D x (qw (n+j) i)=_;rw[show qw (n+j) i=i by{unfold qw;split_ifs<;>omega}];exact qa D x i l}) (λ k y=>by{rw[yb n j D c] at y;have hk':qw j k<(tD D):=by{unfold qw;split_ifs<;>omega};obtain⟨q,v,r⟩:=k2 n j D k hk';obtain⟨ra,p⟩:=zi d _ hk';have m:∀a,a≠n+j->qw (n+j) (v8 (n+j) a)=a:=λ a z=>by{unfold qw v8;split_ifs<;>omega};show fO D x (qw (n+j) (n+k))=_;rw[show qw (n+j) (n+k)=n+qw j k by{unfold qw;split_ifs<;>omega},q,v,r,m _ ra,m _ p];exact qu g x _ hk'}) w (by{rw[yb n j D c];exact h})
end
section
variable {n:Nat}(F:(tX n)->Bool)(a:∀i:Fin n,∃x y:tX n,(∀k,k≠i->x k=y k)/\F x≠F y)
include n F a
lemma x8 :∀(s:Nat) (D:qD),(tD D)=s->q0 n D->D≠[]->(∀x:tX n,fO D x (qb n D)=F x)->∃D':qD,fV n D'/\D'.length<=s/\∀x:tX n,fO D' x (qb n D')=F x:=by intro s;induction s using sI with|_ s ih=>{intro D r z q K;have Q:0<(tD D):=lP q;by_cases U:b5 n D;{exact⟨D,⟨z,U,q⟩,r.le,K⟩};{obtain⟨w,P,d⟩:∃w,w+1<n+(tD D)/\kW D w=0:=by_contra λ v=>U (λ w P=>by_contra λ h0=>v ⟨w,P,by omega⟩);by_cases m:w<n;{obtain⟨x,y,L,H⟩:=a ⟨w,m⟩;exact absurd (by{rw[<-K x,<-K y];have p:qb n D≠w:=by{unfold qb;omega};have l:=jy z y (λ u=>if u=w then y ⟨w,m⟩ else fO D x u) (λ i R=>by{by_cases c:i=w;subst c;simp;simp only[c,ite_false];rw[qa D x i R];exact L ⟨i,R⟩ (λ h=>c (congrArg Fin.val h))}) (λ j g=>by{obtain⟨ha,Z⟩:=zi d j g;have M:n+j≠w:=by{omega};simp only[M,ha,Z,ite_false];exact qu z x j g}) (qb n D) (by{unfold qb;omega});simp only[p,ite_false] at l;exact l.symm}) H};{obtain⟨j,rfl⟩:∃j,w=n+j:=⟨w-n,by omega⟩;have g:j<(tD D):=by{omega};have J:=yb n j D g;obtain⟨D',h1,h2,h3⟩:=ih ((tD D)-1) (by omega) (y0 n j D) J (jq z j g d) (λ h=>by{rw[h] at J;simp at J;omega}) (λ x=>by{have Y:qb n (y0 n j D)=n+((tD D)-1)-1:=by{unfold qb;rw[J]};have X:qw (n+j) (n+((tD D)-1)-1)=qb n D:=by{unfold qw qb;split_ifs<;>omega};rw[Y,xi z j g d x _ (by omega),X];exact K x});exact⟨D',h1,by omega,h3⟩}}}
lemma yt(D:qD)(d:q0 n D)(c:D≠[])(g:∀x:tX n,fO D x (qb n D)=F x):∃D':qD,fV n D'/\D'.length<=(tD D)/\∀x:tX n,fO D' x (qb n D')=F x:=x8 F a (tD D) D rfl d c g
end
lemma zy{n:Nat}(C:Circuit)(a:Monotone2 C)(g:∀b:Bool,∃x:tX n,C.eval (oF x)≠b)(d:∀i:Fin n,∃x:tX n,C.eval (oF x)≠x i)(c:∀i:Fin n,∃x y:tX n,(∀k,k≠i->x k=y k)/\C.eval (oF x)≠C.eval (oF y)):∃D:qD,fV n D/\(tD D)<=C.size/\∀x:tX n,fO D x (qb n D)=C.eval (oF x):=by rcases z3 (n:=n) C a with ⟨b,p⟩|⟨i,m⟩|⟨D,q,j,l,r⟩;{obtain⟨x,h⟩:=g b;exact absurd (p x) h};{obtain⟨x,h⟩:=d i;exact absurd (m x) h};{obtain⟨D',v,z,u⟩:=yt (λ x=>C.eval (oF x)) c D q j r;exact⟨D',v,by omega,u⟩}
section
variable {n:ℕ} {D:qD}
lemma ql{w:Nat}:w∈kS n D↔w+1<n+(tD D):=by unfold kS;rw[mR];omega
lemma qf(j:Nat):fC D (j,p55)=yx D j:=by simp[fC]
lemma qo(j:Nat):fC D (j,p63)=yf D j:=by simp[fC]
lemma qz(a:q0 n D)(w:Nat)(h:n+(tD D)<=w+1):kW D w=0:=by unfold kW qg;rw[g8,gI];intro j d;have c:=mR.1 d;have:=a j c;omega
lemma wk(a:q0 n D){w:Nat}(h:1<=kW D w):w+1<n+(tD D):=by by_contra c;have:=qz a w (by omega);omega
lemma yo(P:tJ->Prop) [DecidablePred P]:((jw D).filter P).card=∑ j∈g5 (tD D),((if P (j,p55) then 1 else 0)+(if P (j,p63) then 1 else 0)):=by rw[p30,jw,Finset.sum_product];refine p51 rfl (λ j _=>?_);rw[Fintype.sum_bool,add_comm]
lemma ks:(jw D).card=2*(tD D):=by simp[jw,Finset.card_product,Nat.mul_comm]
lemma xq(d:q0 n D)(e:tJ)(a:e∈jw D):fC D e+1<n+(tD D):=by obtain⟨j,c⟩:=e;have g:j<(tD D):=by{simpa[jw] using a};have:=d j g;cases c;{rw[qf];omega};{rw[qo];omega}
lemma k3(a:q0 n D)(w:Nat):kW D w=((jw D).filter (λ e=>fC D e=w)).card:=by rw[yo,kW,qg,p30];refine p51 rfl (λ j c=>?_);have:=(a j (mR.1 c)).2.2;rw[qf,qo];split_ifs<;>omega
lemma zd(a:q0 n D)(K:tK):∑ w∈K,kW D w=((jw D).filter (λ e=>fC D e∈K)).card:=by rw[Finset.card_eq_sum_card_fiberwise (f:=fC D) (s:=(jw D).filter (λ e=>fC D e∈K)) (t:=K) (λ e c=>mem_coe.2 (mF.1 (mem_coe.1 c)).2)];refine p51 rfl (λ w d=>by{rw[k3 a,p38];congr 1;ext e;simp only[mF];exact⟨λ⟨c,rfl⟩=>⟨c,d,rfl⟩,λ⟨c,_,h⟩=>⟨c,h⟩⟩})
lemma yp{K:tK}(a:∀w∈K,1<=kW D w):q6 D K+K.card=∑ w∈K,kW D w:=by rw[q6,Finset.card_eq_sum_ones,<-p50];exact p51 rfl (λ w c=>Nat.sub_add_cancel (a w c))
lemma vj(h:fV n D):yr n D+n=(tD D)+1:=by obtain⟨d,j,a⟩:=h;have:=lP a;have:=yp (λ w g=>j w (ql.1 g));have:∑ w∈kS n D,kW D w=2*(tD D):=by{rw[zd d,Finset.filter_true_of_mem (λ e i=>ql.2 (xq d e i)),ks]};have:(kS n D).card=n+(tD D)-1:=Finset.card_range _;unfold yr;omega
lemma jz(n:Nat)(D:qD):yr n D=fJ n D+vO n D:=by unfold yr fJ vO q6;exact (fS _ _ _).symm
lemma vk(h:fV n D)(w:Nat)(c:w<n+(tD D)):RT (λ a b=>b<n+(tD D)/\n<=b/\(yx D (b-n)=a\/yf D (b-n)=a)) w (qb n D):=by obtain⟨l,m,-⟩:=h;generalize hk:n+(tD D)-w=k;induction k using sI generalizing w with|_ k ih=>{by_cases g:w+1=n+(tD D);{rw[show w=qb n D by{unfold qb;omega}]};{obtain⟨j,i⟩:=fz.1 (m w (by omega));simp only[qg,mF,mR] at i;have:=l j i.1;exact rH (b:=n+j) ⟨by omega,by omega,by simpa using i.2⟩ (ih (n+(tD D)-(n+j)) (by omega) (n+j) (by omega) rfl)}}
lemma w3{v:Fin n}{w:Nat}:v∈fM n D w↔fO D (q9 v) w=p63:=by simp[fM]
lemma x9(c:q0 n D)(x y:tX n)(a:∀i,x i=p63->y i=p63)(w:Nat):fO D x w=p63->fO D y w=p63:=by induction w using sI with|_ w ih=>{by_cases g:w<n;{rw[qa D x w g,qa D y w g];exact a _};{by_cases m:w<n+(tD D);{obtain⟨j,rfl⟩:∃j,w=n+j:=⟨w-n,by omega⟩;have d:j<(tD D):=by{omega};obtain⟨l,h,-⟩:=c j d;rw[qu c x j d,qu c y j d];have:=ih _ l;have:=ih _ h;cases gZ D j<;>simp only[xO,B3,bA,bO]<;>tauto};{rw[z0 D x w (by omega)];simp}}}
lemma wc(D:qD)(i:Fin n):fM n D i.1={i}:=by ext v;rw[w3,qa D (q9 v) i.1 i.2];simp[q9,eq_comm]
lemma xn(D:qD)(w:Nat)(h:n+(tD D)<=w):fM n D w=∅:=by ext v;simp[w3,z0 D (q9 v) w h]
lemma yy(c:q0 n D)(j:Nat)(a:j<(tD D)):fM n D (n+j)=if gZ D j=p63 then fM n D (yx D j)∩fM n D (yf D j) else fM n D (yx D j)∪fM n D (yf D j):=by ext v;rw[w3,qu c _ j a];cases gZ D j<;>simp[w3]
lemma v9(h:fV n D)(K:tK)(c:K⊆kS n D)(a:∀j,j<(tD D)->n+j∈K->yx D j∈K\/yf D j∈K):(qc n D K).card+(w5 n D K).card=(z8 n K).card+q6 D K:=by obtain⟨p,q,-⟩:=h;have d:∀w∈K,w+1<n+(tD D):=λ w g=>ql.1 (c g);have J:q6 D K+K.card=((jw D).filter (λ e=>fC D e∈K)).card:=by{rw[<-zd p,yp (λ w g=>q w (d w g))]};have r:=p31 (s:=(jw D).filter (λ e=>fC D e∈K)) (λ e:tJ=>n+e.1∈K);rw[p38,p38] at r;have H:((jw D).filter (λ e=>fC D e∈K/\n+e.1∈K)).card=((g5 (tD D)).filter (λ j=>n+j∈K)).card+(w5 n D K).card:=by{rw[yo,w5,p30,p30,<-p50];refine p51 rfl (λ j l=>?_);have:=a j (mR.1 l);rw[qf,qo];by_cases m:n+j∈K<;>by_cases y:yx D j∈K<;>by_cases v:yf D j∈K<;>simp_all};have z:K.card=(z8 n K).card+((g5 (tD D)).filter (λ j=>n+j∈K)).card:=by{rw[<-p31 (s:=K) (λ w=>w<n),z8];congr 1;have i:K.filter (λ w=>¬w<n)=((g5 (tD D)).filter (λ j=>n+j∈K)).image (λ j=>n+j):=by{ext w;simp only[mF,mG,mR];exact⟨λ⟨g,u⟩=>⟨w-n,⟨by{have:=d w g;omega},by rwa[Nat.add_sub_cancel' (by omega)]⟩,by omega⟩,λ⟨j,⟨_,l⟩,h⟩=>⟨h▸l,by omega⟩⟩};rw[i,p33 _ (add_right_injective n)]};unfold qc;omega
lemma vt(T:tS n)(a:fM n D (qb n D)∩T=∅):q2 n D T⊆kS n D:=by intro w d;simp only[q2,mF,mR] at d;rw[ql];by_contra g;have c:w=qb n D:=by{unfold qb;omega};rw[c,a] at d;exact gk d.2
lemma jl(D:qD)(T:tS n):(z8 n (q2 n D T)).card=T.card:=by have c:z8 n (q2 n D T)=T.image (λ v:Fin n=>v.1):=by{ext w;simp only[z8,q2,mF,mR,mG];constructor;{rintro⟨⟨-,v,a⟩,d⟩;have g:fM n D w={⟨w,d⟩}:=wc D ⟨w,d⟩;rw[g,mI,mS] at a;exact⟨v,a.2,by rw[a.1]⟩};{rintro⟨v,a,rfl⟩;refine⟨⟨by have:=v.2;omega,v,?_⟩,v.2⟩;rw[wc];simp[a]}};rw[c,p33 _ Fin.val_injective]
lemma z4(h:fV n D)(T:tS n)(a:fM n D (qb n D)∩T=∅):(qc n D (q2 n D T)).card+(w5 n D (q2 n D T)).card=T.card+q6 D (q2 n D T):=by rw[<-jl D T];refine v9 h _ (vt T a) (λ j g i=>by{obtain⟨m,l,-⟩:=h.1 j g;simp only[q2,mF,mR] at i ⊢;obtain⟨v,c⟩:=i.2;rw[mI,yy h.1 j g] at c;split_ifs at c with ht;{rw[mI] at c;exact .inl ⟨by omega,v,mI.2 ⟨c.1.1,c.2⟩⟩};{rw[mN] at c;exact c.1.elim (λ d=>.inl ⟨by omega,v,mI.2 ⟨d,c.2⟩⟩) (λ d=>.inr ⟨by omega,v,mI.2 ⟨d,c.2⟩⟩)}})
lemma va(h:fV n D)(x y:Fin n)(c:x≠y)(a:x∉fM n D (qb n D)):(qc n D (q4 n D x y)).card+(w5 n D (q4 n D x y)).card=1+q6 D (q4 n D x y):=by have m:q4 n D x y⊆kS n D:=λ w i=>by{simp only[q4,mF,mR] at i;rw[ql];by_contra r;have:w=qb n D:=by{unfold qb;omega};exact a (this▸i.2.1)};have p:z8 n (q4 n D x y)={x.1}:=by{ext w;simp only[z8,q4,mF,mR,mS];exact⟨λ⟨⟨_,d,_⟩,i⟩=>by{rw[wc D ⟨w,i⟩,mS] at d;rw[d]},λ h=>h▸⟨⟨by{have:=x.2;omega},by{rw[wc];exact m0 x},by{rw[wc,mS];exact λ r=>c r.symm}⟩,x.2⟩⟩};have q:=v9 h _ m (λ j v z=>by{obtain⟨K,J,-⟩:=h.1 j v;simp only[q4,mF,mR] at z ⊢;obtain⟨-,d,g⟩:=z;rw[yy h.1 j v] at d g;split_ifs at d g with ht;{rw[mI] at d g;exact if l:y∈fM n D (yx D j) then .inr ⟨by omega,d.2,λ r=>g ⟨l,r⟩⟩ else .inl ⟨by omega,d.1,l⟩};{rw[mN] at d g;exact d.elim (λ u=>.inl ⟨by omega,u,λ r=>g (.inl r)⟩) (λ u=>.inr ⟨by omega,u,λ r=>g (.inr r)⟩)}});rwa[p,fw] at q
lemma xr{u:U0}:u∈qZ n D↔u.1∈kS n D/\u.2+1<kW D u.1:=by rw[qZ,p44,mR];constructor<;>rintro⟨a,c⟩<;>exact⟨a,by omega⟩
lemma wh(n:Nat)(D:qD)(p:Nat->Prop) [DecidablePred p]:((qZ n D).filter (λ u=>p u.1)).card=q6 D ((kS n D).filter p):=by have a:(qZ n D).filter (λ u=>p u.1)=((kS n D).filter p).sigma (λ w=>g5 (kW D w-1)):=by{ext u;simp only[qZ,mF,p44];tauto};rw[a,Finset.card_sigma,q6];simp
lemma k4(n:Nat)(D:qD):(ww n D).card=fJ n D:=by unfold ww fJ;exact wh n D (λ w=>(fM n D w).Nonempty)
lemma zz{v:Fin n}:v∈fX n D↔∃w,2<=kW D w/\v∈fM n D w:=by simp only[fX,kl,mem_biUnion,mF,mR];constructor;{rintro⟨w,⟨-,c⟩,a⟩;exact⟨w,c,a⟩};{rintro⟨w,c,a⟩;refine⟨w,⟨?_,c⟩,a⟩;by_contra d;rw[xn D w (by omega)] at a;exact nE v a}
lemma zb{v:Fin n}:v∈kK n D↔∀w,v∈fM n D w->kW D w<=1:=by rw[kK,mD,zz];constructor;{rintro⟨-,h⟩ w a;by_contra d;exact h ⟨w,by omega,a⟩};{intro h;refine⟨mU v,?_⟩;rintro⟨w,a,c⟩;have:=h w c;omega}
lemma wg{v:Fin n}{T:tS n}:(({v}:tS n)∩T).Nonempty↔v∈T:=by constructor;{rintro⟨u,a⟩;rw[mI,mS] at a;exact a.1▸a.2};{intro h;exact⟨v,mI.2 ⟨m0 v,h⟩⟩}
lemma zr(b:tY n)(a:gN n D b):Set.InjOn (λ v=>(⟨b v,0⟩:U0)) (fX n D:Set (Fin n)):=by intro v i g c j;have d:b v=b g:=congrArg Sigma.fst j;have h:=(a v i).2;rw[d,(a g c).2] at h;exact (p48 h).symm
lemma yl(c:q0 n D)(b:tY n)(a:gN n D b):qh n D b⊆ww n D:=by intro u g;obtain⟨v,d,rfl⟩:=mG.1 g;obtain⟨j,h⟩:=a v d;have i:1<=kW D (b v):=by{omega};rw[ww,mF,xr];refine⟨⟨ql.2 (wk c i),?_⟩,?_⟩;{show 0+1<kW D (b v);omega};{show (fM n D (b v)).Nonempty;rw[h];exact Finset.singleton_nonempty v}
lemma ke(b:tY n)(a:gN n D b):(qh n D b).card=(fX n D).card:=p32 (zr b a)
lemma kf(c:q0 n D)(b:tY n)(a:gN n D b):(kU n D b).card+(fX n D).card=fJ n D:=by rw[<-ke b a,<-k4];exact p35 (yl c b a)
lemma jm(c:q0 n D)(b:tY n)(a:gN n D b)(T:tS n):q6 D (q2 n D T)=(T∩fX n D).card+((kU n D b).filter (λ u=>(fM n D u.1∩T).Nonempty)).card:=by have H:q6 D (q2 n D T)=((qZ n D).filter (λ u=>(fM n D u.1∩T).Nonempty)).card:=by{rw[wh n D (λ w=>(fM n D w∩T).Nonempty)];symm;refine sum_subset (λ w g=>by{rw[mF] at g;have:=ql.1 g.1;exact mF.2 ⟨mR.2 (by omega),g.2⟩}) (λ w g j=>by{rw[q2,mF] at g;have m:w∉kS n D:=λ hc=>j (mF.2 ⟨hc,g.2⟩);rw[ql] at m;simp[qz c w (by omega)]})};have z:(qZ n D).filter (λ u=>(fM n D u.1∩T).Nonempty)=(qh n D b).filter (λ u=>(fM n D u.1∩T).Nonempty)∪(kU n D b).filter (λ u=>(fM n D u.1∩T).Nonempty):=by{ext u;have i:=yl c b a;simp only[kU,ww,mN,mF,mD];exact⟨λ d=>if p:u∈qh n D b then .inl ⟨p,d.2⟩ else .inr ⟨⟨⟨d.1,d.2.mono fI⟩,p⟩,d.2⟩,λ| .inl d=>⟨(mF.1 (i d.1)).1,d.2⟩| .inr d=>⟨d.1.1.1,d.2⟩⟩};have r:(qh n D b).filter (λ u=>(fM n D u.1∩T).Nonempty)=(T∩fX n D).image (λ v=>(⟨b v,0⟩:U0)):=by{rw[qh,Finset.filter_image];congr 1;ext v;simp only[mF,mI];exact⟨λ⟨h,l⟩=>⟨by rwa[(a v h).2,wg] at l,h⟩,λ⟨q,h⟩=>⟨h,by rwa[(a v h).2,wg]⟩⟩};rw[H,z,fU (Finset.disjoint_filter_filter (show Disjoint (qh n D b) (kU n D b) from Finset.disjoint_sdiff)),r,p32 ((zr b a).mono (Finset.coe_subset.2 p40))]
end
def gL{n:Nat}(a:EP (Fin n))(w:Nat):Nat:=if h:w<n then (a ⟨w,h⟩).1 else w
def ux {n:Nat}(a:EP (Fin n))(D:qD):qD:=D.map (λ g=>(g.1,gL a g.2.1,gL a g.2.2))
section
variable {n:Nat}(a:EP (Fin n))
include n a
lemma yh{w:Nat}(h:w<n):gL a w=(a ⟨w,h⟩).1:=by simp[gL,h]
lemma qt{w:Nat}(h:n<=w):gL a w=w:=by simp[gL,p25.2 h]
lemma qy{m:Nat}(c:n<=m)(w:Nat):gL a w<m↔w<m:=by by_cases h:w<n;{rw[yh a h];have:=(a ⟨w,h⟩).2;constructor<;>intro<;>omega};{rw[qt a (p25.1 h)]}
lemma yz(w:Nat):gL a⁻¹ (gL a w)=w:=by by_cases h:w<n;{rw[yh a h,yh a⁻¹ (a ⟨w,h⟩).2];simp};{rw[qt a (p25.1 h),qt a⁻¹ (p25.1 h)]}
lemma C6'(w:Nat):gL a (gL a⁻¹ w)=w:=by simpa using yz a⁻¹ w
end
lemma BU{n:Nat}(c:EP (Fin n)){a b:Nat}:gL c a=gL c b↔a=b:=by refine⟨λ h=>?_,congrArg _⟩;have:=congrArg (gL c⁻¹) h;rwa [yz,yz] at this
lemma xM{n:Nat}(a:EP (Fin n))(D:qD):(ux a D).length=(tD D):=by simp[ux]
lemma ba{n:Nat}(c:EP (Fin n))(D:qD)(j:Nat)(a:j<(tD D)):gZ (ux c D) j=gZ D j:=by rw[xd _ j (by rw[xM];exact a),xd D j a];simp[ux]
section
variable {n:Nat}(a:EP (Fin n))
include n a
lemma kt(D:qD)(j:Nat)(c:j<(tD D)):yx (ux a D) j=gL a (yx D j):=by rw[xe _ j (by rw[xM];exact c),xe D j c];simp[ux]
lemma ku(D:qD)(j:Nat)(c:j<(tD D)):yf (ux a D) j=gL a (yf D j):=by rw[xf _ j (by rw[xM];exact c),xf D j c];simp[ux]
lemma j3{D:qD}(c:q0 n D):q0 n (ux a D):=by intro j d;rw[xM] at d;obtain⟨l,i,g⟩:=c j d;rw[kt a D j d,ku a D j d];exact⟨(qy a (nL n j) _).2 l,(qy a (nL n j) _).2 i,λ h=>g ((BU a).1 h)⟩
lemma fH{D:qD}(c:q0 n D)(x:tX n)(w:Nat):fO (ux a D) x (gL a w)=fO D (λ i=>x (a i)) w:=by by_cases h:w<n+(tD D);{refine (jy (j3 a c) x (λ l=>fO D (λ i=>x (a i)) (gL a⁻¹ l)) (λ i g=>by{show fO D (λ i=>x (a i)) (gL a⁻¹ i)=x ⟨i,g⟩;rw[yh a⁻¹ g,qa D _ _ (a⁻¹ ⟨i,g⟩).2];simp}) (λ j d=>by{rw[xM] at d;show fO D (λ i=>x (a i)) (gL a⁻¹ (n+j))=_;rw[qt a⁻¹ (nL n j),ba a D j d,kt a D j d,ku a D j d,yz,yz,qu c _ j d]}) (gL a w) (by{rw[xM];exact (qy a (nL _ _) w).2 h})).trans (by{show fO D (λ i=>x (a i)) (gL a⁻¹ (gL a w))=_;rw[yz]})};{have hw':=p25.1 h;rw[qt a (le_trans (nL _ _) hw'),z0 _ _ _ (by{rw[xM];exact hw'}),z0 _ _ _ hw']}
lemma wa(D:qD)(w:Nat):kW (ux a D) (gL a w)=kW D w:=by unfold kW qg;rw[xM];congr 1;apply filter_congr;intro j c;have hj':=mR.1 c;rw[kt a D j hj',ku a D j hj',BU,BU]
lemma kv{D:qD}(c:b5 n D):b5 n (ux a D):=by rcases eq_or_ne D [] with rfl|g;{exact c};{intro d j;rw[xM] at j;have i:=lP g;rw[<-C6' a d,wa];apply c;by_cases h:d<n;{have:=(qy a⁻¹ le_rfl d).2 h;omega};{rw[qt a⁻¹ (p25.1 h)];exact j}}
lemma DR{D:qD}(h:fV n D):fV n (ux a D):=⟨j3 a h.1,kv a h.2.1,by simpa[ux] using h.2.2⟩
lemma xa{D:qD}(d:q0 n D)(c:D≠[])(x:tX n):fO (ux a D) x (qb n (ux a D))=fO D (λ i=>x (a i)) (qb n D):=by have g:=lP c;have e:qb n (ux a D)=gL a (qb n D):=by{rw[qt a (by unfold qb;omega)];simp[qb,xM]};rw[e,fH a d]
lemma k5(v:Fin n):(λ i=>q9 v (a i))=q9 (a⁻¹ v):=by funext i;simp only[q9,decide_eq_decide];constructor;{intro h;rw[<-h];simp};{intro h;rw[h];simp}
end
lemma vF{n:Nat}(c:EP (Fin n)){D:qD}(d:q0 n D)(w:Nat):fM n (ux c D) (gL c w)=(fM n D w).image c:=by ext v;simp only[fM,mF,mU,true_and,mG];rw[fH c d,k5];constructor;{intro h;exact⟨c⁻¹ v,h,by simp⟩};{rintro⟨a,g,rfl⟩;simpa using g}
namespace A0r
abbrev rL:=@xM
abbrev rS:=@vF
abbrev tI:=@C6'
abbrev gq:=@BU
end A0r
open A0r
lemma ym{n:Nat}(c:EP (Fin n)){D:qD}(d:q0 n D):fX n (ux c D)=(fX n D).image c:=by ext v;simp only[fX,mem_biUnion,mG,kl,mF,mR];constructor;{rintro⟨h,⟨hw',g⟩,j⟩;obtain⟨w,rfl⟩:∃w,h=gL c w:=⟨gL c⁻¹ h,(tI c h).symm⟩;rw[rS c d,mG] at j;obtain⟨a,i,rfl⟩:=j;rw[wa] at g;rw[rL,qy c (nL _ _)] at hw';exact⟨a,⟨w,⟨hw',g⟩,i⟩,rfl⟩};{rintro⟨a,⟨w,⟨l,g⟩,i⟩,rfl⟩;refine⟨gL c w,⟨?_,?_⟩,?_⟩;{rw[rL];exact (qy c (nL _ _) w).2 l};{rw[wa];exact g};{rw[rS c d];exact Finset.mem_image_of_mem _ i}}
lemma DV{n:Nat}(c:EP (Fin n)){D:qD}(d:q0 n D):kK n (ux c D)=(kK n D).image c:=by ext v;simp only[kK,ym c d,mD,mU,true_and,mG];constructor;{intro h;exact⟨c⁻¹ v,λ i=>h ⟨c⁻¹ v,i,by simp⟩,by simp⟩};{rintro⟨a,l,rfl⟩ ⟨b,j,g⟩;exact l (c.injective g▸j)}
lemma vu(n:Nat)(D:qD):(kK n D).card+(fX n D).card=n:=by have h:=p35 (Finset.subset_univ (fX n D));rw[Finset.card_univ,Fintype.card_fin] at h;exact h
def yi{n:Nat}(G:Fin n->Fin n->Prop)(x:tX n):Prop:=∃u v:Fin n,G u v/\x u=p63/\x v=p63
def gK(n:Nat)(G:Fin n->Fin n->Prop)(D:qD):Prop:=∀x:tX n,fO D x (qb n D)=p63↔yi G x
abbrev uH:=gK
def w6{n:Nat}(G:Fin n->Fin n->Prop):Prop:=(∀u v,G u v->G v u)/\(∀u,¬G u u)/\(∀v w,v≠w->∃z,G v z/\¬G w z)/\(∀u v,∃a,G u a/\a≠v)
def q5(n:Nat)(D:qD)(a b:Nat):Prop:=b<n+(tD D)/\n<=b/\(yx D (b-n)=a\/yf D (b-n)=a)
def q1{n:Nat}(u z:Fin n):tX n:=λ i=>decide (i=u)||decide (i=z)
def wm{n:Nat}(v:Fin n)(x:tX n):tX n:=λ i=>decide (i=v)||x i
def yc{n:Nat}(A:tS n):tX n:=λ i=>decide (i∈A)
lemma yu{α:Type}{r p:α->α->Prop}(h:∀a b,r a b->p a b){a b:α}(c:RT r a b):RT p a b:=by induction c with|refl=>{exact .refl}|tail _ d ih=>{exact rT ih (h _ _ d)}
section
variable {n:ℕ} {G:Fin n->Fin n->Prop} {D:qD}
lemma jr(v:Fin n)(x:tX n):∀k,k≠v->x k=wm v x k:=by intro k c;simp[wm,c]
lemma vb(v:Fin n)(x:tX n):wm v x v=p63:=by simp[wm]
lemma kg{x:tX n}{u:Fin n}(a:x u=p63):∀i,q9 u i=p63->x i=p63:=by intro i c;simp only[q9,dT] at c;rw[c];exact a
lemma q3(d:q0 n D){u:Fin n}{w:Nat}(c:u∈fM n D w){x:tX n}(a:x u=p63):fO D x w=p63:=x9 d (q9 u) x (kg a) w (w3.1 c)
lemma wx{v:Fin n}{w:Nat}(a:v∈fM n D w):w<n+(tD D):=by by_contra c;rw[xn D w (by omega)] at a;exact nE v a
section
variable (Q:q0 n D){j:Nat}(A:j<(tD D))
include Q j A
lemma qm(d:gZ D j=p63):fM n D (n+j)=fM n D (yx D j)∩fM n D (yf D j):=by rw[yy Q j A];simp[d]
lemma yj(d:gZ D j=p55):fM n D (n+j)=fM n D (yx D j)∪fM n D (yf D j):=by rw[yy Q j A];simp[d]
lemma Cd(d:gZ D j=p63)(s:Bool):fM n D (n+j)⊆fM n D (fC D (j,s)):=by rw[qm Q A d];cases s;{rw[qf];exact fI};{rw[qo];exact p40}
lemma w7(s:Bool):fC D (j,s)<n+j:=by obtain⟨g,d,-⟩:=Q j A;cases s;{rw[qf];exact g};{rw[qo];exact d}
lemma xj(s:Bool):fC D (j,s)≠fC D (j,!s):=by obtain⟨-,-,d⟩:=Q j A;cases s;{simpa[fC] using d};{simpa[fC] using d.symm}
end
lemma qs{j:Nat}(a:j<(tD D))(s:Bool):q5 n D (fC D (j,s)) (n+j):=by refine⟨by omega,by omega,?_⟩;rw[nA];cases s;{exact .inl (qf j).symm};{exact .inr (qo j).symm}
lemma y3{a b:Nat}:q5 n D a b↔∃j s,j<(tD D)/\b=n+j/\fC D (j,s)=a:=by constructor;{rintro⟨h,g,c|c⟩;{exact⟨b-n,p55,by omega,by omega,by rw[qf];exact c⟩};{exact⟨b-n,p63,by omega,by omega,by rw[qo];exact c⟩}};{rintro⟨j,s,d,rfl,rfl⟩;refine⟨by omega,by omega,?_⟩;rw[nA];cases s;{exact .inl (qf j).symm};{exact .inr (qo j).symm}}
lemma wb(c:q0 n D){a b:Nat}(h:q5 n D a b):a<b:=by obtain⟨i,g,d⟩:=h;have:=c (b-n) (by omega);omega
lemma wr{a c:Nat}(h:q5 n D a c):c-n∈qg D a:=by unfold qg;rw[mF,mR];exact⟨by have:=h.1;have:=h.2.1;omega,h.2.2⟩
lemma zs{a c:Nat}(h:q5 n D a c):1<=kW D a:=fz.2 ⟨_,wr h⟩
lemma qj{a c h:Nat}(g:q5 n D a c)(d:q5 n D a h)(i:kW D a=1):c=h:=by have l:=wr g;have j:=wr d;obtain⟨r,m⟩:=p29.1 (show (qg D a).card=1 from i);rw[m,mS] at l j;have:=g.2.1;have:=d.2.1;omega
lemma wn(g:q0 n D)(x y:tX n)(v:Fin n)(d:∀k,k≠v->x k=y k)(w:Nat)(c:fO D x w≠fO D y w):RT (λ a b=>q5 n D a b/\fO D x b≠fO D y b) v.1 w:=by induction w using sI with|_ w ih=>{by_cases l:w<n;{rw[qa D x w l,qa D y w l] at c;have i:(⟨w,l⟩:Fin n)=v:=by_contra λ hc=>c (d _ hc);rw[<-i]};{by_cases h:w<n+(tD D);{obtain⟨j,rfl⟩:∃j,w=n+j:=⟨w-n,by omega⟩;have m:j<(tD D):=by{omega};obtain⟨z,u,-⟩:=g j m;have q:=c;rw[qu g x j m,qu g y j m] at q;by_cases r:fO D x (yx D j)=fO D y (yx D j);exact rT (ih _ u λ p=>q (by rw[r,p])) ⟨⟨h,by omega,.inr (by rw[nA])⟩,c⟩;exact rT (ih _ z r) ⟨⟨h,by omega,.inl (by rw[nA])⟩,c⟩};{exact absurd (by rw[z0 D x w (by omega),z0 D y w (by omega)]) c}}}
def kw(n:Nat)(D:qD)(b v:Nat):Prop:=b=v\/¬RT (λ a c=>q5 n D a c/\c≠b) v (qb n D)
lemma k6(j:q0 n D)(x y:tX n)(v:Fin n)(g:∀k,k≠v->x k=y k)(b:Nat)(d:kw n D b v.1)(i:fO D x b=fO D y b):fO D x (qb n D)=fO D y (qb n D):=by by_contra m;rcases d with rfl|d;{rw[qa D x _ v.2,qa D y _ v.2] at i;exact m (congrArg (λ f=>fO D f (qb n D)) (funext λ k=>if hk:k=v then hk▸i else g k hk))};{exact d (yu (λ _ _ h=>⟨h.1,λ hc=>h.2 (hc▸i)⟩) (wn j x y v g _ m))}
def q7(n:Nat)(D:qD)(a b:Nat):Prop:=RT (λ a c=>q5 n D a c/\kW D a=1) a b
lemma wp(d:q0 n D){v b:Nat}(h:q7 n D v b):kw n D b v:=by induction h using rI with|refl=>{exact .inl rfl}|@head a c g _ ih=>{by_cases m:b=a;{exact .inl m};{right;intro q;rcases rC q with j|⟨r,p,i⟩;{have y:=qz d a (by rw[j];unfold qb;omega);have u:=g.2;omega};{have l:c=r:=qj g.1 p.1 g.2;subst l;rcases ih with rfl|ih;{exact p.2 rfl};{exact ih i}}}}
lemma z9(a:q0 n D)(v:Fin n):∀w,v∈fM n D w->(∀u,u<w->v∈fM n D u->kW D u<=1)->q7 n D v.1 w:=by intro w;induction w using sI with|_ w ih=>{intro h d;by_cases p:w<n;{have:=wc D ⟨w,p⟩;rw[this,mS] at h;rw[h];exact .refl};{have r:=wx h;obtain⟨j,rfl⟩:∃j,w=n+j:=⟨w-n,by omega⟩;have m:j<(tD D):=by{omega};have g:∀s:Bool,v∈fM n D (fC D (j,s))->q7 n D v.1 (n+j):=λ s i=>by{have c:q5 n D (fC D (j,s)) (n+j):=qs m s;have hlt':=w7 a m s;have:=zs c;have:=d _ hlt' i;exact rT (ih _ hlt' i (λ u y=>d u (by omega))) ⟨c,by omega⟩};rw[yy a j m] at h;split_ifs at h with ht;exact g p55 (by{rw[qf];exact (mI.1 h).1});rcases mN.1 h with l|l;exact g p55 (by{rw[qf];exact l});exact g p63 (by{rw[qo];exact l})}}
lemma wd(d:w6 G)(v:Fin n):¬yi G (q9 v):=by rintro⟨a,c,g,h,hc⟩;simp only[q9,dT] at h hc;rw[h,hc] at g;exact d.2.1 _ g
lemma yv{u v:Fin n}(a:G u v):yi G (q1 u v):=⟨u,v,a,by simp[q1],by simp[q1]⟩
lemma qn(a:w6 G)(c:gK n G D):fM n D (qb n D)=∅:=fE.2 (λ v d=>wd a v ((c _).1 (w3.1 d)))
lemma yw(i:w6 G)(g:q0 n D)(h:gK n G D)(v:Fin n)(b:Nat)(d:kw n D b v.1):fM n D b⊆{v}:=by intro u M;rw[mS];by_contra L;obtain⟨p,l,q,-⟩:=i;obtain⟨z,K,m⟩:=q v u (Ne.symm L);have r:=k6 g _ _ v (jr v (q1 u z)) b d (by rw[q3 g M (by simp[q1]),q3 g M (by simp[wm,q1])]);have P:=(h (wm v (q1 u z))).2 ⟨v,z,K,vb v _,by simp[wm,q1]⟩;rw[<-r] at P;obtain⟨a,c,j,y,hc⟩:=(h _).1 P;simp only[q1,bO,dT] at y hc;rcases y with rfl|rfl<;>rcases hc with rfl|rfl;{exact l _ j};{exact m j};{exact m (p _ _ j)};{exact l _ j}
lemma vl(d:w6 G)(a:q0 n D)(g:gK n G D)(v:Fin n)(c:v∈fX n D):∃b,2<=kW D b/\fM n D b={v}/\q7 n D v.1 b:=by classical have h:∃w,2<=kW D w/\v∈fM n D w:=zz.1 c;obtain⟨p,l⟩:=p24 h;have i:q7 n D v.1 (p22 h):=z9 a v _ l (λ u m j=>by{have:=p23 h m;by_contra q;exact this ⟨by omega,j⟩});exact⟨p22 h,p,Finset.Subset.antisymm (yw d a g v _ (wp a i)) (p49.2 l),i⟩
def zt(n:Nat)(D:qD)(b:tY n):Prop:=∀v∈fX n D,2<=kW D (b v)/\fM n D (b v)={v}/\q7 n D v.1 (b v)
lemma zj(c:w6 G)(a:q0 n D)(d:gK n G D):∃b:tY n,zt n D b:=by classical have h:∀v:Fin n,∃b,v∈fX n D->2<=kW D b/\fM n D b={v}/\q7 n D v.1 b:=by{intro v;by_cases g:v∈fX n D;{obtain⟨b,i⟩:=vl c a d v g;exact⟨b,λ _=>i⟩};{exact⟨0,λ h=>absurd h g⟩}};choose b i using h;exact⟨b,λ v g=>i v g⟩
lemma j4{b:tY n}(a:zt n D b):gN n D b:=λ v c=>⟨(a v c).1,(a v c).2.1⟩
lemma DM(c:w6 G)(a:q0 n D)(d:gK n G D):∃b:tY n,gN n D b:=by obtain⟨b,g⟩:=zj c a d;exact⟨b,j4 g⟩
lemma Cf{v:Fin n}:v∈kK n D↔v∉fX n D:=by simp[kK]
lemma vm(d:q0 n D){v:Fin n}(c:v∈kK n D){w:Nat}(a:v∈fM n D w):q7 n D v.1 w:=z9 d v w a (λ u _ g=>zb.1 c u g)
lemma Cg(g:w6 G)(a:q0 n D)(h:gK n G D){v:Fin n}(d:v∈kK n D){w:Nat}(c:v∈fM n D w):fM n D w={v}:=Finset.Subset.antisymm (yw g a h v w (wp a (vm a d c))) (p49.2 c)
lemma q8{v:Fin n}{w:Nat}:w∈q2 n D {v}↔v∈fM n D w:=by simp only[q2,mF,mR];constructor;{rintro⟨-,u,a⟩;rw[mI,mS] at a;exact a.2▸a.1};{intro h;exact⟨wx h,v,mI.2 ⟨h,m0 v⟩⟩}
lemma we{v:Fin n}{e:tJ}:e∈qc n D (q2 n D {v})↔e.1<(tD D)/\v∈fM n D (fC D e)/\v∉fM n D (n+e.1):=by simp only[qc,jw,mF,mem_product,mR,mU,and_true,q8]
lemma v1{v:Fin n}(a:v∈kK n D):q6 D (q2 n D {v})=0:=by unfold q6;refine p52 (λ w c=>?_);have:=zb.1 a w (q8.1 c);omega
lemma y4(i:w6 G)(c:q0 n D)(g:gK n G D){u v:Fin n}(d:G u v):∃j,j<(tD D)/\gZ D j=p63/\fO D (q1 u v) (n+j)=p63/\u∉fM n D (n+j)/\v∉fM n D (n+j)/\∃s:Bool,u∈fM n D (fC D (j,s))/\v∉fM n D (fC D (j,s))/\v∈fM n D (fC D (j,!s))/\u∉fM n D (fC D (j,!s)):=by classical have y:∃w,fO D (q1 u v) w=p63/\u∉fM n D w/\v∉fM n D w:=⟨qb n D,(g _).2 (yv d),by{rw[qn i g];simp},by{rw[qn i g];simp}⟩;obtain⟨l,p,m⟩:=p24 y;have q:∀a,a<p22 y->fO D (q1 u v) a=p63->u∈fM n D a\/v∈fM n D a:=λ a Q R=>by_contra λ hc=>by{rw[not_or] at hc;exact p23 y Q ⟨R,hc.1,hc.2⟩};generalize p22 y=w at l p m q;have Y:w<n+(tD D):=by{by_contra hc;rw[z0 D _ w (by omega)] at l;cases l};have Z:n<=w:=by{by_contra hc;rw[qa D _ w (by omega)] at l;have X:fM n D w={⟨w,by omega⟩}:=wc D ⟨w,by omega⟩;rw[X,mS] at p m;simp only[q1,bO,dT] at l;rcases l with h|h;exact p h.symm;exact m h.symm};obtain⟨j,rfl⟩:∃j,w=n+j:=⟨w-n,by omega⟩;have J:j<(tD D):=by{omega};obtain⟨Q,U,-⟩:=c j J;have H:=l;have A:=p;have B:=m;rw[qu c _ j J] at l;rw[yy c j J] at p m;cases ht:gZ D j;{rw[ht] at l p m;simp only[B3,bO] at l;simp only[bF,ite_false,mN,not_or] at p m;rcases l with h|h;{rcases q _ Q h with z|z;exact (p.1 z).elim;exact (m.1 z).elim};{rcases q _ U h with z|z;exact (p.2 z).elim;exact (m.2 z).elim}};{rw[ht] at l p m;simp only[xO,bA] at l;simp only[ite_true,mI,not_and] at p m;refine⟨j,J,ht,H,A,B,?_⟩;rcases q _ Q l.1 with P|P;{have M:=p P;have K:=(q _ U l.2).resolve_left M;exact⟨p55,P,λ h=>m h K,K,M⟩};{have M:=m P;have L:=(q _ U l.2).resolve_right M;exact⟨p63,L,M,P,λ h=>p h L⟩}}
lemma qe(c:w6 G)(h:fV n D)(d:gK n G D){v:Fin n}(g:v∈kK n D):∃e:tJ,e.1<(tD D)/\gZ D e.1=p63/\fM n D (fC D e)={v}/\fM n D (n+e.1)=∅/\(∀a,G v a->a∈fM n D (fC D (e.1,!e.2)))/\qc n D (q2 n D {v})={e}/\w5 n D (q2 n D {v})=∅:=by have R:=h.1;have P:=z4 h {v} (by{rw[qn c d];simp});rw[v1 g,fw] at P;have i:∀a,G v a->∃j s,j<(tD D)/\gZ D j=p63/\(j,s)∈qc n D (q2 n D {v})/\a∈fM n D (fC D (j,!s)):=λ a m=>by{obtain⟨j,X,ht,-,M,-,s,h1,-,Z,-⟩:=y4 c R d m;exact⟨j,s,X,ht,we.2 ⟨X,h1,M⟩,Z⟩};obtain⟨a0,Q,-⟩:=c.2.2.2 v v;obtain⟨K,s0,H,u,p,-⟩:=i a0 Q;have q:(qc n D (q2 n D {v})).card=1:=by{have:=fz.2 ⟨_,p⟩;omega};obtain⟨e,J⟩:=p29.1 q;rw[J,mS] at p;subst p;have M:=we.1 (J▸m0 _);have l:fM n D (fC D (K,s0))={v}:=Cg c R d g M.2.1;exact⟨(K,s0),H,u,l,p37 (λ x U=>M.2.2 ((mS.1 (l▸Cd R H u s0 U))▸U)),λ a m=>by{obtain⟨j,s,-,-,L,Y⟩:=i a m;rw[J,mS,Prod.mk.injEq] at L;obtain⟨rfl,rfl⟩:=L;exact Y},J,g8.1 (by omega)⟩
lemma j5(c:w6 G)(h:fV n D)(g:gK n G D){u v:Fin n}(d:G u v):u∈fX n D\/v∈fX n D:=by by_contra hc;rw[not_or] at hc;obtain⟨R,-,-,-,-,q,l,-⟩:=qe c h g (Cf.2 hc.1);obtain⟨Q,-,-,p,-,-,i,-⟩:=qe c h g (Cf.2 hc.2);obtain⟨j,K,-,-,y,r,s,P,-,M,-⟩:=y4 c h.1 g d;have J:(j,s)∈qc n D (q2 n D {u}):=we.2 ⟨K,P,y⟩;have H:(j,!s)∈qc n D (q2 n D {v}):=we.2 ⟨K,M,r⟩;rw[l,mS] at J;rw[i,mS] at H;subst J;subst H;obtain⟨a,m,z⟩:=c.2.2.2 u v;have L:a∈fM n D (fC D (j,!s)):=q a m;rw[p,mS] at L;exact z L
lemma vv{A:tS n}(d:∀a∈A,∀b∈A,¬G a b):¬yi G (yc A):=by rintro⟨a,c,g,h,hc⟩;simp only[yc,dT] at h hc;exact d a h c hc g
lemma vc(h:w6 G)(c:q0 n D)(g:gK n G D)(A:tS n)(i:∀a∈A,∀b∈A,¬G a b)(x:Fin n)(d:∃a∈A,G x a):∃j s,j<(tD D)/\gZ D j=p63/\x∈fM n D (fC D (j,s))/\x∉fM n D (n+j)/\Disjoint (fM n D (fC D (j,s))) A:=by by_contra H;have m:∀j s,j<(tD D)->gZ D j=p63->x∈fM n D (fC D (j,s))->x∉fM n D (n+j)->fO D (yc A) (fC D (j,s))=p63/\fO D (wm x (yc A)) (fC D (j,s))=p63:=λ j s p y q R=>by{obtain⟨a,K,J⟩:=Finset.not_disjoint_iff.1 (λ Z=>H ⟨j,s,p,y,q,R,Z⟩);exact⟨q3 c K (by simp[yc,J]),q3 c K (by simp[wm,yc,J])⟩};have P:∀w,x∉fM n D w->fO D (yc A) w=fO D (wm x (yc A)) w:=λ w=>by{induction w using sI with|_ w ih=>{intro r;by_cases M:w<n;{rw[qa D _ w M,qa D _ w M];rw[wc D ⟨w,M⟩,mS] at r;exact jr x _ _ (λ hc=>r hc.symm)};by_cases Y:w<n+(tD D);{obtain⟨j,rfl⟩:∃j,w=n+j:=⟨w-n,by omega⟩;have p:j<(tD D):=by{omega};obtain⟨L,Q,-⟩:=c j p;rw[qu c _ j p,qu c _ j p];cases y:gZ D j;{rw[yj c p y,mN,not_or] at r;rw[ih _ L r.1,ih _ Q r.2]};{have v:=r;rw[qm c p y,mI,not_and] at v;by_cases l:x∈fM n D (yx D j);{have q:=m j p55 p y (l) r;rw[qf] at q;rw[ih _ Q (v l),q.1,q.2]};by_cases u:x∈fM n D (yf D j);{have q:=m j p63 p y (u) r;rw[qo] at q;rw[ih _ L l,q.1,q.2]};{rw[ih _ L l,ih _ Q u]}}};{rw[z0 D _ w (by omega),z0 D _ w (by omega)]}}};obtain⟨a,L,l⟩:=d;exact vv i ((g _).1 (P (qb n D) (qn h g▸nE x)▸(g _).2 ⟨x,a,l,vb x _,by simp[wm,yc,L]⟩))
def fD(n:Nat)(D:qD)(x:Fin n):tF (tJ):=qc n D (q2 n D {x})
def uh (e:Nat×Bool):Nat×Bool:=(e.1,!e.2)
lemma Ce{x:Fin n}{e:tJ}:e∈fD n D x↔e.1<(tD D)/\x∈fM n D (fC D e)/\x∉fM n D (n+e.1):=we
lemma Ci(e:tJ):uh (uh e)=e:=by simp[uh]
lemma uS{e f:tJ}(h:e.1=f.1):f=e\/f=uh e:=by obtain⟨j,s⟩:=e;obtain⟨k,t⟩:=f;simp only at h;subst h;cases s<;>cases t<;>simp[uh]
lemma vh(c:q0 n D){x:Fin n}{e:tJ}(a:e∈fD n D x):gZ D e.1=p63:=by obtain⟨g,d,h⟩:=Ce.1 a;by_contra i;rw[Bool.not_eq_true] at i;apply h;rw[yj c g i,mN];obtain⟨j,s⟩:=e;cases s;{left;simpa[fC] using d};{right;simpa[fC] using d}
namespace A0b
abbrev sM:=@Ce
abbrev sA:=@vh
abbrev sP:=@Cg
abbrev sU:=@Cd
abbrev sE:=@Cf
lemma sK{g:Nat}{s:Bool}:uh (g,!s)=(g,s):=by cases s<;>rfl
lemma sX{D:qD}{g w:Nat}(h:yx D g=w\/yf D g=w):∃s,fC D (g,s)=w:=h.elim (λ h=>⟨p55,h⟩) (λ h=>⟨p63,h⟩)
end A0b
open A0b
lemma xt(a:w6 G)(h:fV n D)(c:gK n G D)(x:Fin n):(fD n D x).card+(w5 n D (q2 n D {x})).card=1+q6 D (q2 n D {x}):=by have d:=z4 h {x} (by rw[qn a c];simp);rwa [fw] at d
lemma z5(d:w6 G)(c:q0 n D)(g:gK n G D){x y:Fin n}(a:G x y):∃e,e∈fD n D x/\uh e∈fD n D y/\y∉fM n D (fC D e)/\x∉fM n D (fC D (uh e))/\fO D (q1 x y) (n+e.1)=p63:=by obtain⟨j,m,-,h,l,i,s,u,r,q,p⟩:=y4 d c g a;exact⟨(j,s),sM.2 ⟨m,u,l⟩,sM.2 ⟨m,q,i⟩,r,p,h⟩
lemma qk(c:q0 n D){R:Nat->Nat->Prop}(d:∀a b,R a b->q5 n D a b){a b:Nat}(h:RT R a b):a<=b:=by induction h with|refl=>{exact le_refl _}|tail _ g ih=>{exact le_trans ih (le_of_lt (wb c (d _ _ g)))}
lemma j6(d:q0 n D){x:Fin n}(g:w5 n D (q2 n D {x})=∅){j:Nat}(c:j<(tD D))(a:x∈fM n D (n+j)):gZ D j=p55/\¬(x∈fM n D (yx D j)/\x∈fM n D (yf D j)):=by have h:¬(x∈fM n D (yx D j)/\x∈fM n D (yf D j)):=by{intro m;have i:j∈w5 n D (q2 n D {x}):=by{rw[w5,mF,mR];exact⟨c,q8.2 a,q8.2 m.1,q8.2 m.2⟩};rw[g] at i;exact nE _ i};refine⟨?_,h⟩;by_contra l;rw[p59] at l;rw[qm d c l,mI] at a;exact h a
lemma j7(c:w6 G)(h:fV n D)(d:gK n G D)(b:tY n)(a:gN n D b)(x:Fin n):(fD n D x).card+(w5 n D (q2 n D {x})).card=1+(({x}:tS n)∩fX n D).card+((kU n D b).filter (λ u=>x∈fM n D u.1)).card:=by have m:=xt c h d x;have l:=jm h.1 b a {x};have j:(kU n D b).filter (λ u=>(fM n D u.1∩{x}).Nonempty)=(kU n D b).filter (λ u=>x∈fM n D u.1):=by{refine filter_congr (λ u _=>?_);constructor;{rintro⟨y,g⟩;rw[mI,mS] at g;exact g.2▸g.1};{intro i;exact⟨x,mI.2 ⟨i,m0 x⟩⟩}};rw[j] at l;omega
section
variable (Q:q0 n D)
include Q
lemma qd(x:tX n){j:Nat}(a:j<(tD D))(s:Bool):fO D x (n+j)=xp (gZ D j) (fO D x (fC D (j,s))) (fO D x (fC D (j,!s))):=by rw[qu Q x j a];cases s;{simp[fC]};{cases gZ D j<;>simp[fC,Bool.and_comm,Bool.or_comm]}
lemma vn{v b t:Nat}(h:q7 n D v b)(g:b<=t):b=v\/¬RT (λ a c=>q5 n D a c/\c≠b) v t:=by induction h using rI with|refl=>{exact .inl rfl}|@head a c i l ih=>{by_cases p:b=a;{exact .inl p};{right;intro u;rcases rC u with y|⟨z,r,j⟩;{have J:=wb Q i.1;have H:=qk Q (λ _ _ q=>q.1) l;omega};{have m:c=z:=qj i.1 r.1 i.2;subst m;rcases ih with rfl|ih;{exact r.2 rfl};{exact ih j}}}}
lemma kh(x y:tX n)(v:Fin n)(g:∀k,k≠v->x k=y k)(b t:Nat)(d:b=v.1\/¬RT (λ a c=>q5 n D a c/\c≠b) v.1 t)(i:fO D x b=fO D y b):fO D x t=fO D y t:=by by_contra m;rcases d with rfl|d;{rw[qa D x _ v.2,qa D y _ v.2] at i;have l:x=y:=by{funext k;by_cases p:k=v;{rw[p];exact i};{exact g k p}};exact m (by rw[l])};{exact d (yu (λ a c h=>⟨h.1,λ hc=>h.2 (by rw[hc];exact i)⟩) (wn Q x y v g _ m))}
lemma j8{a c q:Nat}(hc:q7 n D a c)(d:RT (q5 n D) a q):RT (q5 n D) c q\/(q7 n D q c/\q≠c):=by revert d;induction hc using rI with|refl=>{exact λ d=>.inl d}|@head a v h i ih=>{intro d;rcases rC d with l|⟨r,u,j⟩;{right;have z:=wb Q h.1;have y:=qk Q (λ _ _ p=>p.1) i;refine⟨?_,by omega⟩;rw[<-l];exact rH h i};{have m:v=r:=qj h.1 u h.2;subst m;exact ih j}}
lemma vd(v:Fin n){j:Nat}(c:j<(tD D))(s:Bool)(g:q7 n D v.1 (fC D (j,!s)))(i:kW D (fC D (j,!s))=1)(x y:tX n)(d:∀k,k≠v->x k=y k):fO D x (fC D (j,s))=fO D y (fC D (j,s)):=by by_contra z;have M:=yu (λ _ _ h=>h.1) (wn Q x y v d _ z);have:=w7 Q c s;have:=w7 Q c (!s);rcases j8 Q g M with H|⟨H,P⟩;{rcases rC H with q|⟨A,u,l⟩;exact xj Q c s q.symm;have r:=qj (qs c (!s)) u i;subst r;have:=qk Q (λ _ _ h=>h) l;omega};{rcases rC H with q|⟨L,u,l⟩;exact P q;have r:=qj (qs c s) u.1 u.2;subst r;have:=qk Q (λ _ _ h=>h.1) l;omega}
end
lemma ze(g:w6 G)(c:q0 n D)(h:gK n G D){i:Fin n}(d:i∈kK n D){b:Nat}(a:q7 n D i.1 b)(j:2<=kW D b):fM n D b=∅:=by have l:=yw g c h i b (wp c a);refine p37 (λ x m=>?_);have p:=l m;rw[mS] at p;have q:=zb.1 d b (p▸m);omega
lemma j9{a t:Nat}(c:RT (q5 n D) a t):q7 n D a t\/∃b,q7 n D a b/\2<=kW D b:=by induction c using rI with|refl=>{exact .inl rR}|@head a j d _ ih=>{by_cases h:kW D a=1;{rcases ih with g|⟨b,g,i⟩;{exact .inl (rH ⟨d,h⟩ g)};{exact .inr ⟨b,rH ⟨d,h⟩ g,i⟩}};{have:=zs d;exact .inr ⟨a,rR,by omega⟩}}
lemma yd(c:q0 n D){b:Nat}(d:2<=kW D b)(a:fM n D b=∅):b∈(kS n D).filter (λ w=>¬(fM n D w).Nonempty):=mF.2 ⟨ql.2 (wk c (w:=b) (by omega)),by rw[a];exact gk⟩
lemma y7(d:q0 n D)(a:vO n D=0){b:Nat}(c:2<=kW D b):(fM n D b).Nonempty:=by by_contra g;rw[fN] at g;have h:kW D b-1<=∑ w∈(kS n D).filter (λ w=>¬(fM n D w).Nonempty),(kW D w-1):=hE (f:=λ w=>kW D w-1) (λ _ _=>nZ _) (yd d c g);unfold vO q6 at a;omega
section
variable (K:w6 G)(H:fV n D)(C:gK n G D)(B:vO n D=0){i:Fin n}(M:i∈kK n D)
include K H C B i M
lemma v3{w:Nat}(c:RT (q5 n D) i.1 w):q7 n D i.1 w:=by rcases j9 c with l|⟨b,l,p⟩;{exact l};{have m:=y7 H.1 B p;rw[ze K H.1 C M l p] at m;exact absurd m gk}
lemma zv:q7 n D i.1 (qb n D):=v3 K H C B M (vk H i.1 (by have:=i.2;omega))
end
lemma zk{x y:Fin n}{w:Nat}:w∈q4 n D x y↔x∈fM n D w/\y∉fM n D w:=by simp only[q4,mF,mR];exact⟨λ h=>h.2,λ h=>⟨wx h.1,h⟩⟩
lemma y5{x y:Fin n}{e:tJ}:e∈qc n D (q4 n D x y)↔e.1<(tD D)/\(x∈fM n D (fC D e)/\y∉fM n D (fC D e))/\¬(x∈fM n D (n+e.1)/\y∉fM n D (n+e.1)):=by simp only[qc,jw,mF,mem_product,mR,mU,and_true,zk]
lemma vp(g:q0 n D)(b:tY n)(d:gN n D b){x y:Fin n}(a:x≠y)(c:x∈fX n D):q6 D (q4 n D x y)=1+((kU n D b).filter (λ u=>x∈fM n D u.1/\y∉fM n D u.1)).card:=by have K:q6 D (q4 n D x y)=((qZ n D).filter (λ u=>x∈fM n D u.1/\y∉fM n D u.1)).card:=by{rw[wh n D (λ w=>x∈fM n D w/\y∉fM n D w)];symm;refine sum_subset (λ w p=>zk.2 (mF.1 p).2) (λ w p l=>by{have q:w∉kS n D:=λ hc=>l (mF.2 ⟨hc,zk.1 p⟩);rw[ql] at q;simp[qz g w (by omega)]})};have J:(qZ n D).filter (λ u=>x∈fM n D u.1/\y∉fM n D u.1)={(⟨b x,0⟩:U0)}∪(kU n D b).filter (λ u=>x∈fM n D u.1/\y∉fM n D u.1):=by{ext u;have j:=yl g b d;simp only[kU,ww,mN,mF,mD,mS];exact⟨λ h=>if r:u∈qh n D b then .inl (by{obtain⟨v,z,rfl⟩:=mG.1 r;have i:=h.2.1;rw[(d v z).2,mS] at i;rw[i]}) else .inr ⟨⟨⟨h.1,⟨x,h.2.1⟩⟩,r⟩,h.2⟩,λ| .inl h=>h▸⟨(mF.1 (j (mG.2 ⟨x,c,rfl⟩))).1,by{rw[(d x c).2];exact m0 x},by{rw[(d x c).2,mS];exact λ hc=>a hc.symm}⟩| .inr h=>⟨h.1.1.1,h.2⟩⟩};have H:(⟨b x,0⟩:U0)∉(kU n D b).filter (λ u=>x∈fM n D u.1/\y∉fM n D u.1):=λ hc=>(mD.1 (mF.1 hc).1).2 (mG.2 ⟨x,c,rfl⟩);rw[K,J,Finset.singleton_union,Finset.card_insert_of_notMem H];omega
lemma vw(c:q0 n D){x y:Fin n}(a:x≠y){w:Nat}(d:x∈fM n D w/\y∈fM n D w):∃j s,j<(tD D)/\gZ D j=p55/\x∈fM n D (n+j)/\y∈fM n D (n+j)/\x∈fM n D (fC D (j,s))/\y∉fM n D (fC D (j,s))/\y∈fM n D (fC D (j,!s))/\x∉fM n D (fC D (j,!s)):=by classical have l:∃u,x∈fM n D u/\y∈fM n D u:=⟨w,d⟩;obtain⟨m,p⟩:=p24 l;have i:∀u<p22 l,¬(x∈fM n D u/\y∈fM n D u):=λ _ J=>p23 l J;generalize p22 l=f at m p i;have L:=wx m;have Q:n<=f:=by{by_contra hc;have K:fM n D f={⟨f,by omega⟩}:=wc D ⟨f,by omega⟩;rw[K,mS] at m p;exact a (m.trans p.symm)};obtain⟨j,rfl⟩:∃j,f=n+j:=⟨f-n,by omega⟩;have H:j<(tD D):=by{omega};obtain⟨P,M,-⟩:=c j H;have q:=i _ P;have z:=i _ M;cases ht:gZ D j;{have h1':=m;have h2':=p;rw[yj c H ht,mN] at h1' h2';refine⟨j,?_⟩;rcases h1' with v|r;{have h:=λ hc=>q ⟨v,hc⟩;have g:=h2'.resolve_left h;exact⟨p55,H,ht,m,p,v,h,g,λ hc=>z ⟨hc,g⟩⟩};{have g:=λ hc=>z ⟨r,hc⟩;have h:=h2'.resolve_right g;exact⟨p63,H,ht,m,p,r,g,h,λ hc=>q ⟨hc,h⟩⟩}};{rw[qm c H ht,mI] at m p;exact absurd ⟨m.1,p.1⟩ q}
section
variable (K:w6 G)(H:fV n D)(C:gK n G D)(b:tY n)(P:gN n D b)
include K H C b P
lemma v4{x c z:Fin n}(a:x≠c)(m:x∈fX n D)(d:∀u∈kU n D b,x∈fM n D u.1->c∈fM n D u.1){w:Nat}(p:x∈fM n D w/\c∈fM n D w)(j:G x z)(g:¬G c z):q6 D (q4 n D x c)=1/\w5 n D (q4 n D x c)=∅/\(qc n D (q4 n D x c)).card=2/\∃e∈qc n D (q4 n D x c),gZ D e.1=p55/\c∈fM n D (n+e.1):=by have hS:=H.1;have r:q6 D (q4 n D x c)=1:=by{rw[vp hS b P a m,gI.2 (λ u y hc=>hc.2 (d u y hc.1)),Finset.card_empty]};have h4:=va H x c a (qn K C▸nE x);rw[r] at h4;obtain⟨U,R,h3,Z,Y,Q,B,A,-,-⟩:=vw hS a p;have M:(U,R)∈qc n D (q4 n D x c):=y5.2 ⟨h3,⟨B,A⟩,λ hc=>hc.2 Q⟩;obtain⟨j2,s2,h1,-,X,N,h6⟩:=vc K hS C {c,z} (λ u y v J=>by{simp only[p43,mS] at y J;rcases y with rfl|rfl<;>rcases J with rfl|rfl;{exact K.2.1 _};{exact g};{exact λ hc=>g (K.1 _ _ hc)};{exact K.2.1 _}}) x ⟨z,by simp,j⟩;have h5:(j2,s2)∈qc n D (q4 n D x c):=y5.2 ⟨h1,⟨X,λ hc=>p36.1 h6 hc (by simp)⟩,λ hc=>N hc.1⟩;have:=p46.2 ⟨_,M,_,h5,λ L=>N ((Prod.mk.inj L).1▸Y)⟩;exact⟨r,g8.1 (by omega),by omega,(U,R),M,Z,Q⟩
lemma bb{x c:Fin n}(a:x≠c)(i:x∈fX n D)(d:∀u∈kU n D b,x∈fM n D u.1->c∈fM n D u.1){w:Nat}(j:x∈fM n D w/\c∈fM n D w):∃e0,∀e∈fD n D x,e≠e0->c∈fM n D (fC D e):=by classical obtain⟨z,p,J⟩:=K.2.2.1 x c a;obtain⟨-,-,X,Q,y,q,-⟩:=v4 K H C b P a i d j p J;obtain⟨e0,B⟩:=p29.1 (show ((qc n D (q4 n D x c)).erase Q).card=1 by rw[Finset.card_erase_of_mem y,X]);refine⟨e0,λ e A r=>by_contra λ L=>?_⟩;obtain⟨Y,U,R⟩:=sM.1 A;exact r (mS.1 (B▸Finset.mem_erase.2 ⟨λ v=>Bool.false_ne_true (q▸v▸sA H.1 A),y5.2 ⟨Y,⟨U,L⟩,λ hc=>R hc.1⟩⟩))
end
end
end
end DT
structure G9 where
  g:Fin 4
abbrev GI:=Inhabited G9
abbrev gV [GI]:Fin 4:=(default:G9).g
def k7T (gi:Fin 4):List (Nat×Nat):=(match gi.1 with|0=>[(0,3),(0,7),(1,4),(1,9),(2,5),(2,6),(3,7),(3,9),(4,7),(4,8),(5,6),(5,9),(6,8),(7,8)]|1=>[(0,8),(0,9),(1,4),(1,9),(2,5),(2,6),(3,7),(3,9),(4,7),(4,8),(5,6),(5,9),(6,8),(7,8)]|2=>[(0,8),(0,9),(1,3),(1,7),(2,5),(2,6),(3,7),(3,9),(4,7),(4,8),(5,6),(5,9),(6,8),(7,8)]|_=>[(0,8),(0,9),(1,3),(1,7),(2,4),(2,9),(3,7),(3,9),(4,7),(4,8),(5,6),(5,9),(6,8),(7,8)])
def Cx (gi:Fin 4):List Nat:=(match gi.1 with|0=>[1,2,4,8,16,32,64,128,256,512,3,5,6,10,12,17,20,24,33,34,40,48,65,66,72,80,130,132,160,192,257,258,260,264,288,513,516,528,576,640,768,7,14,21,28,35,42,49,56,67,74,81,88,134,162,194,259,261,262,266,268,289,290,296,517,529,532,577,592,644,704,769,772,263,270,291,298,533,593,773]|1=>[1,2,4,16,32,64,256,512,3,5,17,33,65,6,10,34,66,130,258,20,260,516,48,80,528,288,576,768,7,11,35,67,131,21,49,81,14,134,262,42,74,266,162,290,194,532,772,592,15,135,43,75,163,195,270,298]|2=>[1,2,4,8,16,32,64,128,256,512,3,5,6,9,12,17,18,20,24,33,34,40,48,65,66,72,80,129,132,160,192,258,260,264,288,514,516,528,576,640,768,7,13,19,21,22,25,28,35,41,49,50,56,67,73,81,82,88,133,161,193,262,268,290,296,518,530,532,578,592,644,704,770,772,23,29,51,57,83,89,534,594,774]|_=>[1,2,4,8,16,32,64,128,256,512,3,5,6,9,12,17,18,24,33,34,36,40,48,65,66,68,72,80,129,132,160,192,258,260,264,288,514,528,576,640,768,7,13,19,25,35,37,38,41,44,49,50,56,67,69,70,73,76,81,82,88,133,161,164,193,196,262,268,290,292,296,530,578,592,704,770,39,45,51,57,71,77,83,89,165,197,294,300,594])
def xK (gi:Fin 4)(e:Fin 14):Fin 10:=Fin.ofNat 10 ((k7T gi).getD e.val (0,0)).1
def xJ (gi:Fin 4)(e:Fin 14):Fin 10:=Fin.ofNat 10 ((k7T gi).getD e.val (0,0)).2
def zF (gi:Fin 4)(s:Bool)(e:Fin 14):Fin 10:=if s then xJ gi e else xK gi e
def Do (gi:Fin 4)(u v:Fin 10):List (Fin 14)->Fin 14×Bool
| []=>(0,false)
| e::rest=>if xK gi e==u&&xJ gi e==v then (e,false) else if xJ gi e==u&&xK gi e==v then (e,true) else Do gi u v rest
def AA (gi:Fin 4)(u v:Fin 10):=Do gi u v (List.finRange 14)
abbrev uD (gi:Fin 4)(u v:Fin 10):Prop:=(RP.xX gi u.1).testBit v.1=true
def C5 (a:List Nat)(v:Fin 10):Fin 10:=Fin.ofNat 10 (a.getD v.1 0)
def Ey:Equiv.Perm (Fin 10):=Equiv.refl (Fin 10)
def Ex:Equiv.Perm (Fin 10):=⟨C5 [0,3,2,1,7,5,6,4,8,9],C5 [0,3,2,1,7,5,6,4,8,9],by decide +kernel,by decide +kernel⟩
def B6 (gi:Fin 4)(a:Fin 2):Equiv.Perm (Fin 10):=if gi.1==1&&a.1==1 then Ex else Ey
def CA (gi:Fin 4)(a:Fin 2)(m:Nat):Nat:=(List.finRange 10).foldl (λ c v=>if m.testBit v.1 then c|||(1<<<(B6 gi a v).1) else c) 0
def CH (gi:Fin 4)(m:Nat):Bool:=(k7T gi).all (λ e=>!(m.testBit e.1&&m.testBit e.2))
def B9 (gi:Fin 4)(m:Nat):Bool:=m==0||!CH gi m||(List.finRange 2).any (λ a=>(Cx gi).elem (CA gi a m))
def BT (gi:Fin 4)(lo:Nat):Nat->Bool
| 0=>true
| n+1=>B9 gi lo&&BT gi (lo+1) n
lemma DJ:∀(gi:Fin 4)(u v:Fin 10),uD gi u v->zF gi (AA gi u v).2 (AA gi u v).1=u/\zF gi (!(AA gi u v).2) (AA gi u v).1=v:=by decide +kernel
lemma xH:∀gi:Fin 4,DT.w6 (uD gi):=by unfold DT.w6;decide +kernel
lemma Ef:∀(gi:Fin 4)(u v:Fin 10),uD gi u v↔(u.1,v.1)∈k7T gi\/(v.1,u.1)∈k7T gi:=by decide +kernel
lemma DI:∀(gi:Fin 4)(e:Fin 14),uD gi (xK gi e) (xJ gi e):=by decide +kernel
lemma xG:∀gi:Fin 4,(6,8)∈k7T gi:=by decide +kernel
lemma uZ:∀(gi:Fin 4)(a:Fin 2)(i j:Fin 10),uD gi (B6 gi a i) (B6 gi a j)↔uD gi i j:=by decide +kernel
lemma DK:∀gi:Fin 4,(List.range 16).all (λ b=>BT gi (b*64) 64)=true:=by decide +kernel
lemma Bu:∀gi:Fin 4,(k7T gi).all (λ p=>decide (p.1<10/\p.2<10))=true:=by decide +kernel
section GraphSec
variable [GI]
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Finset (card_le_univ nodup_toList univ)
open List (Nodup)
open DT
abbrev V:=Fin 10
abbrev xw:=Fin 14
section
open DT.A0
abbrev qO:=tJ
abbrev Slot:=qO
abbrev k7:=k7T gV
def gJ(x:Fin 10->Bool):Prop:=∃u v:Fin 10,(u.1,v.1)∈k7/\x u=p63/\x v=p63
def fL(C:Circuit):Prop:=∀x:Fin 10->Bool,C.eval (oF x)=p63↔gJ x
abbrev wW (v:V):=RP.xX gV v.1
abbrev ub (u v:V):=uD gV u v
end
namespace A1
abbrev EI:=xw
abbrev SL:=fV 10
abbrev PB:=gN 10
abbrev SC:=gK 10 ub
end A1
section
open DT.A0 DT.A0r DT.A0b A1
abbrev qA (e:EI):=xK gV e
abbrev qB (e:EI):=xJ gV e
abbrev xQ (s:Bool)(e:EI):=zF gV s e
def kN(s:Bool)(p:qO):qO:=(p.1,xor s p.2)
omit [GI] in @[simp] lemma AO(p:qO):kN p55 p=p:=by rcases p with ⟨g,b⟩;simp[kN]
omit [GI] in @[simp] lemma A9(p:qO):kN p63 p=uh p:=by rcases p with ⟨g,b⟩;cases b<;>rfl
omit [GI] in lemma BV(s:Bool)(p:qO):kN (!s) p=uh (kN s p):=by rcases p with ⟨g,b⟩;cases s<;>cases b<;>rfl
omit [GI] in lemma vg(s:Bool){p q:qO}(h:kN s p=kN s q):p=q:=by rcases p with ⟨g,c⟩;rcases q with ⟨d,a⟩;cases s<;>cases c<;>cases a<;>simp[kN] at h ⊢<;>exact h
abbrev fW:=AA gV
abbrev uQ:=fW
lemma wt(u v:V)(h:ub u v):xQ (fW u v).2 (fW u v).1=u/\xQ (!(fW u v).2) (fW u v).1=v:=DJ gV u v h
lemma uN:w6 ub:=xH gV
namespace A1b
abbrev G0:=uN
end A1b
open A1b
lemma ja:∀u v:V,ub u v↔(u.1,v.1)∈k7\/(v.1,u.1)∈k7:=Ef gV
lemma xk(e:EI):ub (qA e) (qB e):=DI gV e
lemma xm(x:V->Bool):gJ x↔yi ub x:=by constructor;{rintro⟨u,v,e,d,c⟩;exact⟨u,v,(ja u v).2 (o1 e),d,c⟩};{rintro⟨u,v,a,d,c⟩;rcases (ja u v).1 a with e|e;{exact⟨u,v,e,d,c⟩};{exact⟨v,u,e,c,d⟩}}
lemma xu:¬gJ (λ _=>p55):=by rintro⟨_,_,_,h,_⟩;contradiction
lemma k8(i:V):¬gJ (q9 i):=λ h=>wd G0 i ((xm _).1 h)
lemma wJ(C:Circuit)(c:Monotone2 C)(a:fL C):∃D:qD,SL D/\(tD D)<=C.size/\SC D:=by obtain⟨D,l,le,m⟩:=zy (n:=10) C c (by{intro b;cases b;{refine⟨λ _=>p63,?_⟩;rw[Ne,p59];exact (a _).2 ⟨6,8,xG gV,rfl,rfl⟩};{exact⟨λ _=>p55,λ h=>xu ((a _).1 h)⟩}}) (by{intro i;exact⟨q9 i,λ h=>k8 i ((a _).1 (by rw[h];simp[q9]))⟩}) (by{intro i;obtain⟨j,g,_⟩:=G0.2.2.2 i i;refine⟨q9 j,q1 i j,?_,?_⟩;{intro k d;simp[q1,q9,d]};{intro h;exact k8 j ((a _).1 (h.trans ((a _).2 ((xm _).2 (yv g)))))}});exact⟨D,l,le,λ x=>by rw[m,a];exact xm x⟩
def kR (m:Nat):Finset V:=univ.filter (λ v=>m.testBit v.val)
abbrev BA(T:tF V):Prop:=∀a∈T,∀b∈T,¬ub a b
def zw(a:EP V):Prop:=∀i j,ub (a i) (a j)↔ub i j
abbrev AY:=B6 gV
lemma vL(a:Fin 2):zw (AY a):=uZ gV a
lemma Aj{D:qD}(h:SL D)(d:SC D)(c:EP V)(a:zw c):SC (ux c D):=by intro x;rw[xa c h.1 h.2.2,d];constructor;{rintro⟨u,v,g,j,i⟩;exact⟨c u,c v,(a _ _).2 g,j,i⟩};{rintro⟨u,v,g,j,i⟩;refine⟨c.symm u,c.symm v,(a _ _).1 (by simpa using g),by simpa using j,by simpa using i⟩}
omit [GI] in lemma yn(a:EP V)(D:qD)(c:D≠[]){w:Nat}:gL a w∈kS 10 (ux a D)↔w∈kS 10 D:=by have g:0<(tD D):=lP c;simp only[kS,mR,rL];by_cases d:w<10;{rw[yh a d];have:=(a ⟨w,d⟩).2;omega};{rw[qt a (by omega)]}
def gn(a:EP V)(b:V->Nat)(v:V):Nat:=gL a (b (a.symm v))
abbrev uT:=gn
omit [GI] in lemma DU(a:EP V){D:qD}(c:q0 10 D){b:V->Nat}(d:PB D b):PB (ux a D) (gn a b):=by intro v h;rw[ym a c] at h;obtain⟨u,i,rfl⟩:=mG.1 h;have g:=d u i;simp only[gn,Equiv.symm_apply_apply];refine⟨by rw[wa];exact g.1,?_⟩;rw[rS a c,g.2,Finset.image_singleton]
omit [GI] in lemma DS(a:EP V){D:qD}(h:SL D)(b:V->Nat)(u:U0):(⟨gL a u.1,u.2⟩:U0)∈kU 10 (ux a D) (gn a b)↔u∈kU 10 D b:=by rcases u with ⟨w,i⟩;simp only[kU,mD,ww,qZ,mF,p44,mR,qh,mG,ym a h.1,yn a D h.2.2,wa,rS a h.1,p39,Sigma.mk.inj_iff,heq_eq_eq];exact⟨λ⟨⟨⟨l,hr⟩,g⟩,d⟩=>⟨⟨⟨l,hr⟩,g⟩,λ⟨v,j,c⟩=>d ⟨a v,⟨v,j,rfl⟩,by simpa[gn] using ⟨congrArg (gL a) c.1,c.2⟩⟩⟩,λ⟨⟨⟨l,hr⟩,g⟩,d⟩=>⟨⟨⟨l,hr⟩,g⟩,λ⟨_,⟨v,j,rfl⟩,c⟩=>d ⟨v,j,by{simp only[gn,Equiv.symm_apply_apply] at c;exact⟨(gq a).1 c.1,c.2⟩}⟩⟩⟩
def gP(D:qD)(a:EI->qO):Prop:=∀s e,kN s (a e)∈fD 10 D (xQ s e)/\xQ (!s) e∉fM 10 D (fC D (kN s (a e)))
abbrev Ew:=gP
lemma vC{D:qD}(c:q0 10 D)(a:SC D):∃edge:EI->qO,gP D edge:=by classical have j:∀e:EI,∃p:qO,p∈fD 10 D (qA e)/\uh p∈fD 10 D (qB e)/\qB e∉fM 10 D (fC D p)/\qA e∉fM 10 D (fC D (uh p)):=by{intro e;obtain⟨p,i,h,g,d,_⟩:=z5 G0 c a (xk e);exact⟨p,i,h,g,d⟩};choose edge hedge using j;refine⟨edge,λ s e=>?_⟩;cases s;{simpa[xQ,AO] using ⟨(hedge e).1,(hedge e).2.2.1⟩};{simpa[xQ,A9] using ⟨(hedge e).2.1,(hedge e).2.2.2⟩}
def vR(c:EP V)(a:EI->qO)(e:EI):qO:=let p:=fW (c.symm (qA e)) (c.symm (qB e));kN p.2 (a p.1)
lemma uw(c:EP V)(a:EI->qO)(e:EI):(vR c a e).1=(a (fW (c.symm (qA e)) (c.symm (qB e))).1).1:=rfl
omit [GI] in lemma Db{D:qD}(h:SL D)(a:(tD D)<=18)(b:V->Nat)(c:PB D b):(kU 10 D b).card+vO 10 D+1<=(kK 10 D).card:=by have j:=vj h;have i:=jz 10 D;have g:=vu 10 D;have d:=kf h.1 b c;omega
lemma vI{D:qD}(h:SL D)(c:SC D):BA (kK 10 D):=by intro a l b j i;rcases j5 G0 h c i with g|d;{exact (sE.1 l) g};{exact (sE.1 j) d}
abbrev D4:=Cx gV
abbrev AT:=CA gV
omit [GI] in lemma za(n k:Nat):(1<<<n).testBit k=decide (n=k):=by rw[p26,Nat.testBit_two_pow]
lemma k9(a:Fin 2)(m:Nat)(L:List V)(c:Nat)(k:Nat):(L.foldl (λ s v=>if m.testBit v.1 then s|||(1<<<(AY a v).1) else s) c).testBit k=(c.testBit k||L.any (λ v=>m.testBit v.1&&decide ((AY a v).1=k))):=by induction L generalizing c with|nil=>{simp}|cons v d ih=>{simp only[lO,p1,ih];by_cases g:m.testBit v.1=p63;{simp only[g,ite_true,p64,p27,za,p62]};{simp only[g,bF,ite_false,p56,p57]}}
lemma uM(a:Fin 2)(m:Fin 1024):kR (AT a m.1)=(kR m.1).image (AY a):=by ext u;simp only[kR,AT,CA,mF,mU,true_and,mG,k9,p28,p57,p2,hC,bA,dT];constructor;{rintro⟨v,d,c⟩;exact⟨v,d,Fin.ext c⟩};{rintro⟨v,d,rfl⟩;exact⟨v,d,rfl⟩}
abbrev jc:=CH gV
abbrev zc:=B9 gV
abbrev wu:=BT gV
lemma v5:(p20 16).all (λ b=>wu (b*64) 64)=p63:=DK gV
lemma jd(a n m:Nat)(h:wu a n=p63)(c:a<=m)(d:m<a+n):zc m=p63:=by induction n generalizing a with|zero=>{omega}|succ n ih=>{simp only[wu,BT,bA] at h;by_cases g:m=a;{subst g;exact h.1};{exact ih (a+1) h.2 (by omega) (by omega)}}
lemma je{m:Nat}(a:BA (kR m)):jc m=p63:=by unfold jc CH;rw[p0];intro e d;have c:e.1<10/\e.2<10:=of_decide_eq_true (p0.1 (Bu gV) e d);cases h:m.testBit e.1<;>cases g:m.testBit e.2;rfl;rfl;rfl;exact absurd ((ja ⟨e.1,c.1⟩ ⟨e.2,c.2⟩).2 (.inl d)) (a ⟨e.1,c.1⟩ (mF.2 ⟨mU _,h⟩) ⟨e.2,c.2⟩ (mF.2 ⟨mU _,g⟩))
lemma uJ(m:Fin 1024)(d:m.1≠0)(c:BA (kR m.1)):∃a:Fin 2,AT a m.1∈D4:=by have j:=jd ((m.1/64)*64) 64 m.1 (p0.1 v5 (m.1/64) (p17.2 (by omega))) (by omega) (by omega);simp only[zc,B9,je c,p61,Bool.or_false,bO,beq_iff_eq,p2,hC,true_and,List.elem_eq_mem,dT] at j;exact j.resolve_left d
omit [GI] in lemma kj(S:tF V)(L:List V)(a:Nat)(k:Nat):(L.foldl (λ s v=>if v∈S then s|||(1<<<v.1) else s) a).testBit k=(a.testBit k||L.any (λ v=>decide (v∈S)&&decide (v.1=k))):=by induction L generalizing a with|nil=>{simp}|cons v c ih=>{simp only[lO,p1,ih];by_cases d:v∈S;{simp only[d,ite_true,decide_true,p64,p27,za,p62]};{simp only[d,ite_false,decide_false,p56,p57]}}
omit [GI] in lemma kx(S:tF V)(L:List V)(c:Nat)(a:c<2^10):L.foldl (λ s v=>if v∈S then s|||(1<<<v.1) else s) c<2^10:=by induction L generalizing c with|nil=>{exact a}|cons v d ih=>{simp only[lO];by_cases g:v∈S;{simp only[g,ite_true];apply ih;apply Nat.or_lt_two_pow a;rw[p26];exact Nat.pow_lt_pow_right (by omega) v.2};{simp only[g,ite_false];exact ih c a}}
omit [GI] in lemma vQ(S:tF V):∃m:Fin 1024,kR m.1=S:=by let n:Nat:=(lR 10).foldl (λ s v=>if v∈S then s|||(1<<<v.1) else s) 0;refine⟨⟨n,kx S (lR 10) 0 (by omega)⟩,?_⟩;ext v;simp only[kR,mF,mU,true_and,n,kj,p28,p57,p2,hC,bA,dT];exact⟨λ⟨u,d,a⟩=>Fin.ext a▸d,λ c=>⟨v,c,rfl⟩⟩
def fF(D:qD)(x:V):Nat:=(fD 10 D x).card
def ud(k I:Nat)(x:V):Nat:=if I.testBit x.1 then 1 else 2+k
def gQ(D:qD)(x:V)(j:Nat):Prop:=j<fF D x
abbrev BS:=gQ
def zL(D:qD)(x c:V):Prop:=∃w,x∈fM 10 D w/\c∈fM 10 D w
def Az(I:Nat)(x:V):List V:=(lR 10).filter (λ y=>(wW x).testBit y.1&&I.testBit y.1)
def Ac(I:Nat)(x:V):List V:=(lR 10).filter (λ y=>(wW x).testBit y.1&&!I.testBit y.1)
def zN(a:EI->qO)(x y:V):qO:=let p:=fW x y;kN p.2 (a p.1)
def xN(I:Nat)(a:EI->qO)(x:V):List qO:=let c:=Az I x;let d:=Ac I x;c.map (zN a x)++match d with|[]=>[]|y::_=>[zN a x y]
def yk(D:qD)(w:Nat):Nat:=∑ v∈fM 10 D w,2^v.1
def zl(D:qD):Option U0->Nat
 | none=>0
 | some u=>yk D u.1
def Dr(D:qD)(k I:Nat)(d:V->Nat->qO)(g:EI->qO)(c:V->Nat)(a:Fin k->Option U0):Prop:=PB D c/\(∀u∈kU 10 D c,∃t:Fin k,a t=some u)/\(∀t u,a t=some u->u∈kU 10 D c)/\(∀i h u,a i=some u->a h=some u->i=h)/\(∀i h:Fin k,i.1<h.1->zl D (a i)<=zl D (a h))/\(∀x,fF D x<=ud k I x)/\(∀x j,d x j∈fD 10 D x)/\(∀x m l,m<fF D x->l<fF D x->d x m=d x l->m=l)/\(∀x e,e∈fD 10 D x->∃j<fF D x,d x j=e)/\gP D g/\(∀x:V,¬I.testBit x.1->∀r,(hr:r<(xN I g x).length)->r<fF D x/\d x r=(xN I g x)[r])
end
namespace A2
abbrev G1:=Dr
abbrev L5{D k I W E F O}(g:G1 D k I W E F O):=g.2.2.2.2.2.1
abbrev L6{D k I W E F O}(g:G1 D k I W E F O):=g.2.2.2.2.2.2.1
abbrev L7{D k I W E F O}(g:G1 D k I W E F O):=g.2.2.2.2.2.2.2.1
abbrev L8{D k I W E F O}(g:G1 D k I W E F O):=g.2.2.2.2.2.2.2.2.1
abbrev L9{D k I W E F O}(g:G1 D k I W E F O):=g.2.2.2.2.2.2.2.2.2.1
end A2
section
open DT.A0 DT.A0r DT.A0b A1 A1b A2
lemma Bb{D:qD}{a:EI->qO}(c:gP D a){x y:V}(i:ub x y):zN a x y∈fD 10 D x/\uh (zN a x y)∈fD 10 D y:=by have d:=wt x y i;unfold zN;have h:=(c (fW x y).2 (fW x y).1).1;have g:=(c (!(fW x y).2) (fW x y).1).1;rw[d.1] at h;rw[d.2,BV] at g;exact⟨h,g⟩
lemma z6{D:qD}(h:SL D)(g:SC D){I:Nat}(c:kR I=kK 10 D){a:EI->qO}(d:gP D a)(x:V):(xN I a x).Nodup/\∀p∈xN I a x,p∈fD 10 D x:=by have i:∀y∈Az I x,ub x y/\y∈kK 10 D:=λ y v=>by{simp only[Az,p15,hC,true_and,bA] at v;exact⟨v.1,c▸mF.2 ⟨mU _,v.2⟩⟩};have j:∀y∈Ac I x,ub x y/\y∉kK 10 D:=λ y v=>by{simp only[Ac,p15,hC,true_and,bA,Bool.not_eq_true'] at v;exact⟨v.1,by{rw[<-c,kR,mF];simp[v.2]}⟩};have u:∀y∈Az I x,fM 10 D (fC D (uh (zN a x y)))={y}:=λ y v=>sP G0 h.1 g (i y v).2 (sM.1 (Bb d (i y v).1).2).2.1;have H:((Az I x).map (zN a x)).Nodup:=Nodup.map_on (λ M h0 L Z U=>p48 (((u M h0).symm.trans (U.symm▸u L Z)))) ((List.nodup_finRange 10).filter _);constructor;{unfold xN;cases r:Ac I x with|nil=>{simpa using H}|cons y _=>{refine p19.2 ⟨H,List.nodup_singleton _,λ p h3 q hq U=>?_⟩;simp only[lS] at hq;subst hq U;obtain⟨z,hz,Q⟩:=p16.1 h3;have ⟨hxy,hyn⟩:=j y (r▸p14);have l:=(sM.1 (Bb d hxy).2).2.1;rw[<-Q,u z hz,mS] at l;exact hyn (l▸(i z hz).2)}};{intro p m;unfold xN at m;rcases g6.1 m with Y|X;{obtain⟨y,v,rfl⟩:=p16.1 Y;exact (Bb d (i y v).1).1};{cases r:Ac I x with|nil=>{simp[r] at X}|cons y _=>{simp only[r,lS] at X;subst X;exact (Bb d (j y (r▸p14)).1).1}}}
lemma jn{D:qD}(h:SL D)(d:SC D){I:Nat}(c:kR I=kK 10 D){a:EI->qO}(g:gP D a)(x:V):(xN I a x).length<=fF D x:=by obtain⟨j,i⟩:=z6 h d c g x;rw[<-p21 j];exact p34 (λ p l=>i p (p18.1 l))
def b4(I:Nat)(x:V):Nat:=(Az I x).length+if (Ac I x).isEmpty then 0 else 1
lemma vx(I:Nat)(a:EI->qO)(x:V):(xN I a x).length=b4 I x:=by unfold xN b4;cases Ac I x<;>simp
section
variable {D:qD}(H:SL D)(S:SC D){k I:Nat}(M:kR I=kK 10 D){b:V->Nat}(P:PB D b)(K:(kU 10 D b).card<=k)
include D H S k I M b P K
lemma jf(x:V):fF D x<=ud k I x:=by unfold ud fF;by_cases l:I.testBit x.1=p63;{simp only[l,ite_true];have j:x∈kK 10 D:=M▸mF.2 ⟨mU _,l⟩;obtain⟨p,_,_,_,_,_,m,_⟩:=qe G0 H S j;change fD 10 D x={p} at m;rw[m,fw]};{simp[l];have i:=p34 (fI:({x}:tF V)∩fX 10 D⊆{x});have:=hO (kU 10 D b) (λ u=>x∈fM 10 D u.1);have:=j7 G0 H S b P x;simp only[fw] at i;omega}
lemma xU(x:V)(d:I.testBit x.1=p55)(g:2+k<b4 I x):False:=by obtain⟨l,m⟩:=vC H.1 S;have q:=jn H S M m x;rw[vx] at q;have p:=jf H S M P K x;simp only[ud,d,bF,ite_false] at p;omega
lemma EJ{d:EI->qO}(l:gP D d):∃(wire:V->Nat->qO) (order:Fin k->Option U0),G1 D k I wire d b order:=by classical let R:=(kU 10 D b).toList;let A:=R.mergeSort (λ u v=>decide (yk D u.1<=yk D v.1));have U:A.Perm R:=List.mergeSort_perm R _;have h7:A.length=(kU 10 D b).card:=U.length_eq.trans (Finset.length_toList _);have h4:A.Nodup:=U.nodup_iff.2 (nodup_toList _);have hf:A.Pairwise (λ u v=>yk D u.1<=yk D v.1):=(List.pairwise_mergeSort (le:=λ u v:U0=>decide (yk D u.1<=yk D v.1)) (λ _ _ _ h1 h2=>decide_eq_true (Nat.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2))) (λ _ _=>by simp[Nat.le_total]) R).imp of_decide_eq_true;let C:List (Option U0):=List.replicate (k-A.length) none++A.map some;have X:C.length=k:=by{simp[C,h7];omega};let order:Fin k->Option U0:=λ t=>C[t.1]'(X.symm▸t.2);let L (x:V):List qO:=if I.testBit x.1 then [] else xN I d x;have Z (x:V):(L x).Nodup:=by{unfold L;split;exact .nil;exact (z6 H S M l x).1};have Y (x:V):∀p∈L x,p∈fD 10 D x:=by{unfold L;split;simp;exact (z6 H S M l x).2};let J (x:V):List qO:=L x++((fD 10 D x) \ (L x).toFinset).toList;have h3 (x:V):(J x).Nodup:=p19.2 ⟨Z x,nodup_toList _,λ p hp q hq h5=>by{subst h5;exact (mD.1 (p45.1 hq)).2 (p18.2 hp)}⟩;have N (x:V) (p:qO):p∈J x↔p∈fD 10 D x:=by{simp only[J,g6,p45,mD,p18];exact⟨λ| .inl h1=>Y x p h1| .inr h2=>h2.1,λ h1=>if hp:p∈L x then .inl hp else .inr ⟨h1,hp⟩⟩};have B (x:V):(J x).length=fF D x:=by{rw[<-p21 (h3 x)];congr 1;ext p;simp[N]};let wire (x:V) (j:Nat):qO:=if hj:j<(J x).length then (J x)[j] else (J x)[0]'(by{rw[B];obtain⟨y,xy,_⟩:=G0.2.2.2 x x;obtain⟨p,hp,_⟩:=z5 G0 H.1 S xy;exact fz.2 ⟨p,hp⟩});refine⟨wire,order,P,?_,?_,?_,?_,jf H S M P K,?_,?_,?_,l,?_⟩;{intro u hu;obtain⟨ht,f1,rfl⟩:=p7 (U.mem_iff.2 (p45.2 hu));exact⟨⟨k-A.length+ht,by omega⟩,by{simp only[order,C];rw[hH (by simp)];simp}⟩};{intro t u hw;have Q:some u∈C:=hw▸hL _;simp only[C,g6,List.mem_replicate,p16] at Q;rcases Q with ⟨_,hh⟩|⟨v,hv,h5⟩;cases hh;cases h5;exact p45.1 (U.mem_iff.1 hv)};{intro t1 t2 u h1 h2;have f2:∀t:Fin k,order t=some u->k-A.length<=t.1:=λ t ht=>by{by_contra c;simp only[order,C] at ht;rw[hG (by{simp;omega}),List.getElem_replicate] at ht;cases ht};have:=f2 t1 h1;have:=f2 t2 h2;simp only[order,C] at h1 h2;rw[hH (by{simp;omega})] at h1 h2;simp only[hK,List.getElem_map,hI] at h1 h2;have:=(Nodup.getElem_inj_iff h4).1 (h1.trans h2.symm);exact Fin.ext (by omega)};{intro t1 t2 c;have hg:C.Pairwise (λ a b=>zl D a<=zl D b):=by{rw[List.pairwise_append];refine⟨List.pairwise_replicate.2 (.inr (Nat.le_refl 0)),List.pairwise_map.2 hf,?_⟩;intro a ha _ _;rw[List.eq_of_mem_replicate ha];exact nZ _};exact List.pairwise_iff_getElem.1 hg t1.1 t2.1 (X.symm▸t1.2) (X.symm▸t2.2) c};{intro x j;unfold wire;split<;>exact (N x _).1 (hL _)};{intro x j1 j2 hm hl h5;rw[<-B x] at hm hl;simp only[wire,hm,hl,hD] at h5;exact (Nodup.getElem_inj_iff (h3 x)).1 h5};{intro x e he;obtain⟨j,hj,rfl⟩:=p7 ((N x e).2 he);exact⟨j,B x▸hj,by simp[wire,hj]⟩};{intro x hy r hr;have hd:L x=xN I d x:=by{simp[L,hy]};have c:r<(J x).length:=by{simp only[J,lA,hd];omega};exact⟨B x▸c,by{simp only[wire,c,hD,J];rw[hG (hd▸hr)];simp[hd]}⟩}
end
def kA(D:qD){k:Nat}(a:Fin k->Option U0)(t:Nat)(x:V):Prop:=∃c:t<k,match a ⟨t,c⟩ with|none=>False|some u=>x∈fM 10 D u.1
def gR(D:qD)(x:V):Prop:=1<=(w5 10 D (q2 10 D {x})).card
abbrev xF:=gR
def qK(D:qD)(a:V->Nat->qO)(x:V)(j:Nat)(y:V):Prop:=gQ D x j/\y∈fM 10 D (fC D (uh (a x j)))
def uv(D:qD)(a:V->Nat->qO)(x:V)(j:Nat)(y:V):Prop:=gQ D x j/\y∈fM 10 D (fC D (a x j))
def wH(D:qD){k:Nat}(c:V->Nat->qO)(a:Fin k->Option U0)(t:Nat)(x:V)(j:Nat):Prop:=gQ D x j/\∀y:V,kA D a t y->uv D c x j y
def ra(D:qD)(a:V->Nat->qO)(c:EI->qO)(s:Bool)(e:EI)(x:V)(j:Nat):Prop:=gQ D x j/\a x j=kN s (c e)
def gT(D:qD)(a:V->Nat->qO)(c:EI->qO)(x:V)(j:Nat):Prop:=gQ D x j/\∀(e:EI) (s:Bool),a x j≠kN s (c e)
abbrev CQ:=gT
def gU(D:qD)(a:V->Nat->qO)(x:V)(j:Nat):Prop:=gQ D x j/\fM 10 D (fC D (uh (a x j)))=∅
abbrev EA:=gU
def wB(D:qD)(a:V->Nat->qO)(c:EI->qO)(e:EI)(x:V)(j:Nat):Prop:=gQ D x j/\(c e).1<(a x j).1
def DG(D:qD)(a:V->Nat->qO)(c:EI->qO)(e:EI)(x:V)(j:Nat):Prop:=wB D a c e x j/\gT D a c x j
def BR(D:qD)(a:V->Nat->qO)(c:EI->qO)(e:EI)(x:V)(j:Nat):Prop:=wB D a c e x j/\gU D a x j
lemma BB{D:qD}(h:SL D)(c:SC D){x:V}(a:x∈kK 10 D):¬gR D x:=by obtain⟨_,_,_,_,_,_,_,d⟩:=qe G0 h c a;simp[gR,d]
lemma ka{D:qD}{a:V->Nat->qO}{c:EI->qO}(g:gP D c){x:V}{j:Nat}(d:gU D a x j):gT D a c x j:=by refine⟨d.1,λ e s i=>?_⟩;have l:=(g (!s) e).1;rw[BV,<-i] at l;have h:=(sM.1 l).2.1;rw[d.2] at h;exact nE _ h
lemma DE{D:qD}(g:q0 10 D)(d:SC D){x y:V}(c:x∈kK 10 D)(a:x≠y):¬zL D x y:=by rintro⟨w,hxw,hyw⟩;have h:=sP G0 g d c hxw;rw[h,mS] at hyw;exact a hyw.symm
section
variable {D:qD} {k I:Nat} {W:V->Nat->qO} {E:EI->qO} {F:V->Nat} {O:Fin k->Option U0}
lemma EK(h:SL D)(d:SC D)(c:G1 D k I W E F O){x y:V}(a:zL D x y):(∃j<ud k I x,uv D W x j y)\/(∃l<ud k I y,uv D W y l x):=by obtain⟨w0,v,U⟩:=a;let S:=(g5 (10+(tD D))).filter (λ w=>x∈fM 10 D w/\y∈fM 10 D w);have M:S.Nonempty:=⟨w0,mF.2 ⟨mR.2 (wx v),v,U⟩⟩;set w:=S.max' M;have ⟨H,hxw,hyw⟩:=mF.1 (p42 S M);have:=mR.1 H;have z:w+1<10+(tD D):=by{have p:w≠qb 10 D:=λ h0=>nE x (qn G0 d▸h0▸hxw);unfold qb at p;omega};obtain⟨g,hg⟩:=fz.1 (nT nO (h.2.1 w z));obtain⟨q,Q⟩:=mF.1 hg;have hg_lt':=mR.1 q;obtain⟨s,K⟩:=sX Q;have J:=K▸w7 h.1 hg_lt' s;have m:¬(x∈fM 10 D (10+g)/\y∈fM 10 D (10+g)):=λ r=>by{have:=p41 S (10+g) (mF.2 ⟨mR.2 (by omega),r⟩);omega};by_cases u:x∈fM 10 D (10+g);{obtain⟨l,i,X⟩:=L8 c y (g,s) (sM.2 ⟨hg_lt',K▸hyw,λ hy=>m ⟨u,hy⟩⟩);exact .inr ⟨l,lL i (L5 c y),i,X▸K▸hxw⟩};{obtain⟨j,i,Y⟩:=L8 c x (g,s) (sM.2 ⟨hg_lt',K▸hxw,u⟩);exact .inl ⟨j,lL i (L5 c x),i,Y▸K▸hyw⟩}
lemma Ed{x y:V}{j:Nat}(h:uv D W x j y):gQ D x j:=h.1
lemma DL(c:G1 D k I W E F O){x:V}{j:Nat}(a:gQ D x j):uv D W x j x:=⟨a,(sM.1 (L6 c x j)).2.1⟩
lemma Ee(c:G1 D k I W E F O){x y:V}{j:Nat}(a:uv D W x j y):zL D x y:=⟨fC D (W x j),(sM.1 (L6 c x j)).2.1,a.2⟩
lemma CG(c:q0 10 D)(a:SC D)(x:V):gQ D x 0:=by obtain⟨y,d,_⟩:=G0.2.2.2 x x;obtain⟨p,g,_⟩:=z5 G0 c a d;exact fz.2 ⟨p,g⟩
lemma En(d:G1 D k I W E F O)(a:kR I=kK 10 D){t:Nat}{x:V}(c:I.testBit x.1=p63):¬kA D O t x:=by rintro⟨p,g⟩;cases j:O ⟨t,p⟩ with|none=>{rw[j] at g;exact g}|some u=>{rw[j] at g;have:=mR.1 (p44.1 (mF.1 (mD.1 (d.2.2.1 ⟨t,p⟩ u j)).1).1).2;exact (sE.1 (a▸mF.2 ⟨mU _,c⟩)) (zz.2 ⟨u.1,by omega,g⟩)}
lemma DX{t:Nat}{x y:V}(a:kA D O t x)(c:kA D O t y):zL D x y:=by obtain⟨g,a⟩:=a;obtain⟨_,c⟩:=c;cases d:O ⟨t,g⟩ with|none=>{rw[d] at a;exact a.elim}|some u=>{rw[d] at a c;exact⟨u.1,a,c⟩}
lemma ES(h:SL D)(d:SC D){i a b:V}(c:i∈kK 10 D)(j:ub i a)(g:ub i b):zL D a b:=by obtain⟨e,_,_,_,_,l,_,_⟩:=qe G0 h d c;exact⟨fC D (e.1,!e.2),l a j,l b g⟩
lemma ky(a:G1 D k I W E F O)(x:V):haveI:=cP (λ t:Fin k=>kA D O t.1 x);((p53:tF (Fin k)).filter (λ t:Fin k=>kA D O t.1 x)).card=((kU 10 D F).filter (λ u=>x∈fM 10 D u.1)).card:=by classical let S:=(p53:tF (Fin k)).filter (λ t:Fin k=>kA D O t.1 x);let T:=(kU 10 D F).filter (λ u=>x∈fM 10 D u.1);have g:∀t∈S,∃u∈T,O t=some u:=λ t L=>by{obtain⟨_,c⟩:=(mF.1 L).2;cases p:O t with|none=>{rw[p] at c;exact c.elim}|some u=>{rw[p] at c;exact⟨u,mF.2 ⟨a.2.2.1 t u p,c⟩,rfl⟩}};have Y:=hN (λ t=>(O t).getD ⟨0,0⟩) (λ t L=>by{obtain⟨u,h,p⟩:=g t L;simpa[p] using h}) (λ R K Q J d=>by{obtain⟨v,_,m⟩:=g R K;obtain⟨P,_,l⟩:=g Q J;simp only[m,l,Option.getD_some] at d;exact a.2.2.2.1 R Q v m (d▸l)});have X:T.card<=S.card:=by{by_cases U:k=0;{subst U;have M:T=∅:=fE.2 (λ u h=>(a.2.1 u (mF.1 h).1).elim (λ t _=>t.elim0));simp[M]};choose f hf using a.2.1;refine hN (λ u=>if h:u∈kU 10 D F then f u h else ⟨0,Nat.pos_of_ne_zero U⟩) (λ u h=>by{have ⟨j,y⟩:=mF.1 h;simp only[j,hD];exact mF.2 ⟨mU _,(f u j).2,by simpa[hf u j] using y⟩}) (λ v H P z d=>by{have r:=(mF.1 H).1;have q:=(mF.1 z).1;simp only[r,q,hD] at d;exact Option.some.inj ((hf v r).symm.trans (d▸hf P q))})};change S.card=T.card;omega
omit [GI] in lemma sC{x:V}{d:Nat}{S:tF (Fin k)}[DecidablePred (λ t:Fin k=>kA D O t.1 x)](i:S.card=k-d)(u:d+1<=((p53:tF (Fin k)).filter (λ t:Fin k=>kA D O t.1 x)).card):∃t∈S,kA D O t.1 x:=by by_contra l;push Not at l;let C:=(p53:tF (Fin k)).filter (λ t:Fin k=>kA D O t.1 x);have m:(S∪C).card<=k:=by{simpa using card_le_univ (S∪C)};rw[fU (p36.2 λ t r p=>l t r (mF.1 p).2)] at m;omega
section
variable (H:SL D)(S:SC D)(G:G1 D k I W E F O)
include H S G
lemma wo(x:V):haveI:=cP (λ t:Fin k=>kA D O t.1 x);fF D x+(w5 10 D (q2 10 D {x})).card<=2+((p53:tF (Fin k)).filter (λ t:Fin k=>kA D O t.1 x)).card:=by classical have i:=j7 G0 H S F G.1 x;have d:=p34 (fI:({x}:tF V)∩fX 10 D⊆{x});simp only[fw] at d;have g:=ky G x;change ((p53:tF (Fin k)).filter (λ t:Fin k=>kA D O t.1 x)).card=_ at g;unfold fF;omega
lemma DN(x:V)(d:Nat)(A:tF (Fin k))(i:A.card=k-d)(a:gQ D x (2+d)):∃t∈A,kA D O t.1 x:=by classical have q:=wo H S G x;exact sC i (by{unfold gQ at a;change _<=2+_ at q;omega})
lemma Ep(x:V)(a:gR D x):¬gQ D x (1+k):=by classical intro g;have i:=wo H S G x;let C:=(p53:tF (Fin k)).filter (λ t:Fin k=>kA D O t.1 x);have:C.card<=k:=by{simpa using card_le_univ C};unfold gQ at g;unfold gR at a;change _<=2+C.card at i;omega
lemma Et(x:V)(d:Nat)(A:tF (Fin k))(j:A.card=k-d)(c:gR D x)(a:gQ D x (1+d)):∃t∈A,kA D O t.1 x:=by classical have r:=wo H S G x;exact sC j (by{unfold gQ at a;unfold gR at c;change _<=2+_ at r;omega})
lemma DQ(p:kR I=kK 10 D){x c:V}(m:x≠c)(q:I.testBit x.1=p55){j l:Nat}(d:j<l)(a:gQ D x l)(g:zL D x c):uv D W x j c\/uv D W x l c\/∃t:Fin k,kA D O t.1 x/\¬kA D O t.1 c:=by by_contra P;push Not at P;obtain⟨J,A,K⟩:=P;have y:x∈fX 10 D:=by_contra λ Q=>by{have U:=sE.2 Q;rw[<-p,kR,mF] at U;simp[q] at U};obtain⟨w,hw⟩:=g;obtain⟨e0,X⟩:=bb G0 H S F G.1 m y (λ u hu Y=>by{obtain⟨t,ht⟩:=G.2.1 u hu;obtain⟨_,L⟩:=K t ⟨t.2,by simpa[ht] using Y⟩;simpa[ht] using L}) hw;have v:=lt_trans d a;have z:W x j≠W x l:=λ h1=>Nat.ne_of_lt d (L7 G x j l v a h1);by_cases R:W x j=e0;exact A ⟨a,X (W x l) (L6 G x l) (λ h2=>z (R.trans h2.symm))⟩;exact J ⟨v,X (W x j) (L6 G x j) R⟩
lemma Ez(x:V)(A:Nat)(d:BA (kR A))(i:∃a∈kR A,ub x a):∃j<ud k I x,gQ D x j/\∀c∈kR A,¬uv D W x j c:=by obtain⟨g,s,hlt,_,v,y,u⟩:=vc G0 H.1 S (kR A) d x i;obtain⟨j,p,r⟩:=L8 G x (g,s) (sM.2 ⟨hlt,v,y⟩);exact⟨j,lL p (L5 G x),p,λ c S q=>p36.1 u (r▸q.2) S⟩
end
omit [GI] in lemma xb(S:tF V)(m:Nat)(a:∀v∈S,v.1<m):∑ v∈S,2^v.1<2^m:=by induction m generalizing S with|zero=>{simp[fE.2 λ v g=>hJ _ (a v g)]}|succ m ih=>{rw[<-fS S (λ v:V=>v.1<m)];have:=ih (S.filter (λ v=>v.1<m)) (λ v g=>(mF.1 g).2);have:∑ v∈S.filter (λ v=>¬v.1<m),2^v.1<=2^m:=by{by_cases j:(S.filter (λ v=>¬v.1<m)).Nonempty;{obtain⟨p,d⟩:=j;have c:p.1=m:=by{have:=a p (mF.1 d).1;have:=(mF.1 d).2;omega};have i:S.filter (λ v=>¬v.1<m)={p}:=by{ext v;simp only[mS];exact⟨λ g=>Fin.ext (by{have:=a v (mF.1 g).1;have:=(mF.1 g).2;omega}),λ h=>h▸d⟩};rw[i,Finset.sum_singleton,c]};{rw[fN.1 j];simp}};rw[Nat.pow_succ];omega}
lemma Dk(g:G1 D k I W E F O){t:Nat}(c:t+1<k)(x:V)(a:∀y:V,x.1<y.1->(kA D O t y↔kA D O (t+1) y))(d:kA D O t x):kA D O (t+1) x:=by classical by_contra K;let C (s:Nat):=univ.filter (λ v:V=>kA D O s v);have i:∀(s:Nat)(r:s<k),zl D (O ⟨s,r⟩)=∑ v∈C s,2^v.1:=λ s r=>by{cases X:O ⟨s,r⟩ with|none=>{have:C s=∅:=by{ext v;simp[C,kA,X]};simp[zl,this]}|some u=>{have:C s=fM 10 D u.1:=by{ext v;simp[C,kA,r,X]};simp[zl,yk,this]}};let A:=univ.filter (λ v:V=>kA D O t v);let B:=univ.filter (λ v:V=>kA D O (t+1) v);have p:∑ v∈A,2^v.1<=∑ v∈B,2^v.1:=by{rw[<-i t (by omega),<-i (t+1) c];exact g.2.2.2.2.1 ⟨t,by omega⟩ ⟨t+1,c⟩ (by simp)};rw[<-fS A (λ v=>x.1<v.1),<-fS B (λ v=>x.1<v.1)] at p;have m:A.filter (λ v=>x.1<v.1)=B.filter (λ v=>x.1<v.1):=by{ext v;simp only[A,B,mF,mU,true_and];exact⟨λ⟨Q,q⟩=>⟨(a v q).1 Q,q⟩,λ⟨Q,q⟩=>⟨(a v q).2 Q,q⟩⟩};rw[m] at p;have P:2^x.1<=∑ v∈A.filter (λ v=>¬x.1<v.1),2^v.1:=hE (f:=λ v:V=>2^v.1) (λ _ _=>nZ _) (mF.2 ⟨mF.2 ⟨mU _,d⟩,Nat.lt_irrefl _⟩);have L:=xb (B.filter (λ v=>¬x.1<v.1)) x.1 (λ v U=>by{have:=mF.1 U;have:=(mF.1 this.1).2;have:v.1≠x.1:=λ h=>K (Fin.ext h▸this);omega});omega
def b8(D:qD)(x:V)(a b:Nat):Prop:=q5 10 D a b/\x∈fM 10 D a/\x∈fM 10 D b
section
variable (Q:q0 10 D){x:V}(M:w5 10 D (q2 10 D {x})=∅){a b c:Nat}
include Q x M a b c
omit [GI] in lemma vy(d:b8 D x a c)(g:b8 D x b c):a=b:=by have l:=d.1.2.1;have j:c-10<(tD D):=by{have:=d.1.1;omega};have m:=j6 Q M j (by simpa[Nat.add_sub_of_le l] using d.2.2);rcases d.1.2.2 with u|r<;>rcases g.1.2.2 with q|p;{exact u.symm.trans q};{exact (m.2 ⟨u.symm▸d.2.1,p.symm▸g.2.1⟩).elim};{exact (m.2 ⟨q.symm▸g.2.1,r.symm▸d.2.1⟩).elim};{exact r.symm.trans p}
omit [GI] in lemma kb(h:RT (b8 D x) a c)(g:RT (b8 D x) b c):RT (b8 D x) a b\/RT (b8 D x) b a:=by induction h with|refl=>{exact .inr g}|@tail u c q l ih=>{rcases rK g with rfl|⟨d,r,p⟩;{exact .inl (rT q l)};{have m:u=d:=vy Q M l p;subst m;exact ih r}}
end
lemma jg(h:SL D)(a:SC D){x:V}(c:w5 10 D (q2 10 D {x})=∅):∀(d:Nat) (g:Nat) (s:Bool),g<(tD D)->(tD D)-g<=d->x∈fM 10 D (fC D (g,s))->∃e∈fD 10 D x,fM 10 D (fC D (g,s))⊆fM 10 D (fC D e)/\(e=(g,s)\/(x∈fM 10 D (10+g)/\RT (b8 D x) (10+g) (fC D e))):=by intro d;induction d with|zero=>{intro _ _ _ _ _;omega}|succ d ih=>{intro g s K P X;by_cases i:x∈fM 10 D (10+g);{have L:=j6 h.1 c K i;have u:fM 10 D (fC D (g,s))⊆fM 10 D (10+g):=by{rw[yj h.1 K L.1];cases s<;>simp[fC]};have m:10+g+1<10+(tD D):=by{have:10+g≠qb 10 D:=λ R=>wd G0 x ((a (q9 x)).1 (w3.1 (R▸i)));unfold qb at this;omega};obtain⟨H,z⟩:=fz.1 (nT nO (h.2.1 (10+g) m));simp only[qg,mF,mR] at z;obtain⟨J,p⟩:=sX z.2;have M:g<H:=by{have:=h.1 H z.1;cases J<;>simp[fC] at p<;>omega};obtain⟨e,U,q,r⟩:=ih H J z.1 (by omega) (p▸i);refine⟨e,U,u.trans (p▸q),.inr ⟨i,?_⟩⟩;rcases r with rfl|⟨y,j⟩;rw[p];exact .head ⟨⟨by omega,by omega,by simpa using z.2⟩,i,y⟩ j};{exact⟨(g,s),sM.2 ⟨K,X,i⟩,Finset.Subset.refl _,.inl rfl⟩}}
lemma uI(h:SL D)(l:SC D)(d:G1 D k I W E F O){t:Nat}{x:V}(c:kA D O t x)(hM:w5 10 D (q2 10 D {x})=∅):∃u:U0,∃ht:t<k,O ⟨t,ht⟩=some u/\∃j1 j2:Nat,j1<fF D x/\j2<fF D x/\j1≠j2/\wH D W O t x j1/\wH D W O t x j2/\RT (b8 D x) u.1 (fC D (W x j1))/\RT (b8 D x) u.1 (fC D (W x j2)):=by obtain⟨ht,v⟩:=c;cases p:O ⟨t,ht⟩ with|none=>{rw[p] at v;exact v.elim}|some u=>{rw[p] at v;have X:=d.2.2.1 ⟨t,ht⟩ u p;have fc:2<=kW D u.1:=by{have:=mR.1 (p44.1 (mF.1 (mD.1 X).1).1).2;omega};obtain⟨g1,L,g2,K,R⟩:=(p46 (s:=qg D u.1)).1 (by{unfold kW at fc;omega});simp only[qg,mF,mR] at L K;obtain⟨s1,J⟩:=sX L.2;obtain⟨s2,H⟩:=sX K.2;obtain⟨e1,hi,h3,f7⟩:=jg h l hM (tD D) g1 s1 L.1 (by omega) (J▸v);obtain⟨e2,hg,h0,f6⟩:=jg h l hM (tD D) g2 s2 K.1 (by omega) (H▸v);have h5:e1≠e2:=λ hf=>by{subst hf;rcases f7 with rfl|⟨_,g⟩<;>rcases f6 with hh|⟨_,h2⟩;{exact R (congrArg p65 hh)};{have:=qk h.1 (λ _ _ h=>h.1) h2;rw[J] at this;have:=w7 h.1 K.1 s2;omega};{subst hh;have:=qk h.1 (λ _ _ h=>h.1) g;rw[H] at this;have:=w7 h.1 L.1 s1;omega};{have hu:∀z U Z Y,z<(tD D)->U<(tD D)->z≠U->fC D (z,Z)=u.1->fC D (U,Y)=u.1->RT (b8 D x) (10+z) (10+U)->False:=λ z U Z Y fb fa f8 f5 Q h4=>by{rcases rK h4 with hf|⟨w,hw,q⟩;exact f8 (by omega);have:=qk h.1 (λ _ _ h=>h.1) hw;have:=w7 h.1 fb Z;have M:=j6 h.1 hM fa q.2.2;have m:=q.1.2.2;rw[nA] at m;cases Y<;>simp[fC] at Q<;>rcases m with hA|hB;{omega};{exact M.2 ⟨Q.symm▸v,hB.symm▸q.2.1⟩};{exact M.2 ⟨hA.symm▸q.2.1,Q.symm▸v⟩};{omega}};rcases kb h.1 hM g h2 with fe|fd;exact hu g1 g2 s1 s2 L.1 K.1 R J H fe;exact hu g2 g1 s2 s1 K.1 L.1 R.symm H J fd}};obtain⟨j1,he,h9⟩:=L8 d x e1 hi;obtain⟨j2,hd,h8⟩:=L8 d x e2 hg;have r:∀j e,j<fF D x->W x j=e->fM 10 D u.1⊆fM 10 D (fC D e)->wH D W O t x j:=λ j e hj hwe ha=>⟨hj,λ y ⟨_,h7⟩=>⟨hj,hwe▸ha (by{rw[p] at h7;exact h7})⟩⟩;have mkRT:∀g s e,g<(tD D)->(yx D g=u.1\/yf D g=u.1)->fC D (g,s)=u.1->(e=(g,s)\/(x∈fM 10 D (10+g)/\RT (b8 D x) (10+g) (fC D e)))->RT (b8 D x) u.1 (fC D e):=λ g s e hg hq hf hc=>by{rcases hc with rfl|⟨hx,hrt⟩;{rw[hf]};{exact .head ⟨⟨by omega,by omega,by simpa using hq⟩,v,hx⟩ hrt}};exact⟨u,ht,p,j1,j2,he,hd,λ hje=>h5 (h9.symm.trans (hje▸h8)),r j1 e1 he h9 (J▸h3),r j2 e2 hd h8 (H▸h0),h9▸mkRT g1 s1 e1 L.1 L.2 J f7,h8▸mkRT g2 s2 e2 K.1 K.2 H f6⟩}
lemma DP(h:SL D)(l:SC D)(d:G1 D k I W E F O){t:Nat}{x:V}(c:kA D O t x)(i:¬gR D x)(a:Nat):∃j<ud k I x,j≠a/\wH D W O t x j:=by have hM:w5 10 D (q2 10 D {x})=∅:=g8.1 (by{unfold gR at i;omega});obtain⟨_,_,_,j1,j2,he,hd,hne,r1,r2,_,_⟩:=uI h l d c hM;by_cases g:j1=a;{exact⟨j2,lL hd (L5 d x),λ hm=>hne (g.trans hm.symm),r2⟩};{exact⟨j1,lL he (L5 d x),g,r1⟩}
lemma DW(h:SL D)(l:SC D)(d:G1 D k I W E F O){t1 t2:Nat}{x y1 y2:V}{j:Nat}(c1:kA D O t1 x)(c2:kA D O t2 x)(hy1:kA D O t1 y1)(hn2:¬kA D O t2 y1)(hy2:kA D O t2 y2)(hn1:¬kA D O t1 y2)(i:¬gR D x)(hj:gQ D x j)(hr1:¬wH D W O t1 x j)(hr2:¬wH D W O t2 x j):5<=fF D x:=by have hM:w5 10 D (q2 10 D {x})=∅:=g8.1 (by{unfold gR at i;omega});have hsub:∀{a b},RT (b8 D x) a b->fM 10 D a⊆fM 10 D b:=λ r=>by{induction r with|refl=>{exact Finset.Subset.refl _}|@tail u v _ s ih=>{have l0:=s.1.2.1;have j0:v-10<(tD D):=by{have:=s.1.1;omega};have m:=j6 h.1 hM j0 (by simpa[Nat.add_sub_of_le l0] using s.2.2);have hv:fM 10 D v=fM 10 D (yx D (v-10))∪fM 10 D (yf D (v-10)):=(by simpa[Nat.add_sub_of_le l0] using yj h.1 j0 m.1);refine ih.trans ?_;rw[hv];rcases s.1.2.2 with hu|hu;{rw[hu];exact Finset.subset_union_left};{rw[hu];exact Finset.subset_union_right}}};obtain⟨u1,ht1,p1,a1,a2,ha1,ha2,ha12,ra1,ra2,ta1,ta2⟩:=uI h l d c1 hM;obtain⟨u2,ht2,p2,b1,b2,hb1,hb2,hb12,rb1,rb2,tb1,tb2⟩:=uI h l d c2 hM;have h12:∀a b,RT (b8 D x) u1.1 (fC D (W x a))->RT (b8 D x) u2.1 (fC D (W x b))->a≠b:=λ a b ta tb hab=>by{subst hab;rcases kb h.1 hM ta tb with h1|h2;{obtain⟨_,hy1m⟩:=hy1;rw[p1] at hy1m;exact hn2 ⟨ht2,by rw[p2];exact hsub h1 hy1m⟩};{obtain⟨_,hy2m⟩:=hy2;rw[p2] at hy2m;exact hn1 ⟨ht1,by rw[p1];exact hsub h2 hy2m⟩}};have:=h12 a1 b1 ta1 tb1;have:=h12 a1 b2 ta1 tb2;have:=h12 a2 b1 ta2 tb1;have:=h12 a2 b2 ta2 tb2;have:j≠a1:=λ e=>hr1 (e▸ra1);have:j≠a2:=λ e=>hr1 (e▸ra2);have:j≠b1:=λ e=>hr2 (e▸rb1);have:j≠b2:=λ e=>hr2 (e▸rb2);have:j<fF D x:=hj;omega
lemma Di(a:q0 10 D)(c:G1 D k I W E F O)(x:V)(j:Nat):¬qK D W x j x:=by rintro⟨_,d⟩;have h:=L6 c x j;have ⟨hlt,hx1,hxn⟩:=sM.1 h;have i:=sA a h;apply hxn;rw[qm a hlt i,mI];rcases hwe:W x j with ⟨g,s⟩;rw[hwe] at hx1 d;cases s<;>simp[fC,uh] at hx1 d ⊢;{exact⟨hx1,d⟩};{exact⟨d,hx1⟩}
section
variable (Q:q0 10 D)(G:G1 D k I W E F O){x y:V}{j:Nat}
include Q G x y j
lemma Dl(c:uv D W x j y)(a:qK D W x j y):gR D y:=by rcases c with ⟨_,c⟩;rcases a with ⟨_,a⟩;have m:=L6 G x j;have i:=(sM.1 m).1;have l:y∈fM 10 D (yx D (W x j).1)/\y∈fM 10 D (yf D (W x j).1):=by{rcases hwe:W x j with ⟨g,s⟩;rw[hwe] at c a;cases s<;>simp[fC,uh] at c a ⊢;exact⟨c,a⟩;exact⟨a,c⟩};exact fz.2 ⟨_,mF.2 ⟨mR.2 i,q8.2 (by{rw[qm Q i (sA Q m),mI];exact l}),q8.2 l.1,q8.2 l.2⟩⟩
lemma DO(c:uv D W x j y)(a:¬qK D W x j y):∃l<ud k I y,gQ D y l/\W y l=W x j:=by rcases c with ⟨i,c⟩;have p:=L6 G x j;have q:=(sM.1 p).1;obtain⟨l,h,m⟩:=L8 G y (W x j) (sM.2 ⟨q,c,λ r=>a ⟨i,sU Q q (sA Q p) (!(W x j).2) r⟩⟩);exact⟨l,lL h (L5 G y),h,m⟩
lemma D5(a:qK D W x j y)(c:¬uv D W x j y):∃l<ud k I y,gQ D y l/\W y l=uh (W x j):=by rcases a with ⟨i,a⟩;have q:=L6 G x j;have m:=(sM.1 q).1;obtain⟨l,h,p⟩:=L8 G y (uh (W x j)) (sM.2 ⟨m,a,λ u=>c ⟨i,sU Q m (sA Q q) (W x j).2 u⟩⟩);exact⟨l,lL h (L5 G y),h,p⟩
end
section
variable (H:SL D)(S:SC D)(G:G1 D k I W E F O)(M:kR I=kK 10 D)
include H S G M
lemma B2{y:V}(d:I.testBit y.1=p63):fD 10 D y={W y 0}/\∀a,ub y a->a∈fM 10 D (fC D (uh (W y 0))):=by have p:y∈kK 10 D:=M▸mF.2 ⟨mU _,d⟩;obtain⟨e,_,_,_,_,m,j,_⟩:=qe G0 H S p;change fD 10 D y={e} at j;have l:=mS.1 (j▸L6 G y 0);rw[l];exact⟨j,m⟩
lemma Dp{x y:V}(d:x≠y)(g:I.testBit y.1=p63){j:Nat}(a:qK D W x j y):uh (W x j)=W y 0:=by have r:=L6 G x j;have m:=(sM.1 r).1;have q:uh (W x j)∈fD 10 D y:=sM.2 ⟨m,a.2,λ z=>d (mS.1 (sP G0 H.1 S (M▸mF.2 ⟨mU _,g⟩) (sU H.1 m (sA H.1 r) (W x j).2 z)▸(sM.1 r).2.1))⟩;rwa[(B2 H S G M g).1,mS] at q
lemma Ek{x y:V}(g:x≠y)(l:I.testBit y.1=p63){j:Nat}(c:qK D W x j y):¬gT D W E x j:=by intro r;obtain⟨a,z,_⟩:=G0.2.2.2 y y;set p:=fW y a;have u:kN p.2 (E p.1)∈fD 10 D y:=by{simpa[p,(wt y a z).1] using (L9 G p.2 p.1).1};rw[(B2 H S G M l).1,mS] at u;exact r.2 p.1 (!p.2) (by rw[BV,u,<-Dp H S G M g l c,Ci])
lemma El{i j:V}(g:I.testBit i.1=p63)(l:I.testBit j.1=p63)(_hne:i≠j):¬qK D W i 0 j:=by rintro⟨_,r⟩;have y:i∈kK 10 D:=M▸mF.2 ⟨mU _,g⟩;have u:j∈kK 10 D:=M▸mF.2 ⟨mU _,l⟩;obtain⟨a,v,_⟩:=G0.2.2.2 i i;have p:=(B2 H S G M g).2 a v;rw[sP G0 H.1 S u r,mS] at p;subst a;exact (j5 G0 H S v).elim (sE.1 y) (sE.1 u)
end
lemma Eo(h:SL D)(m:SC D)(H:vO 10 D=0)(r:G1 D k I W E F O)(J:kR I=kK 10 D){i y d:V}(K:I.testBit i.1=p63)(j:¬ub i y)(p:ub i d)(q:qK D W i 0 y):∃l<ud k I d,BR D W E (fW i d).1 d l/\gT D W E d l/\¬uv D W d l y/\∀x2:V,ub i x2->uv D W d l x2/\¬qK D W d l x2:=by have fj:i∈kK 10 D:=J▸mF.2 ⟨mU _,K⟩;have hx:=zv G0 h m H fj;obtain⟨L,hq,fb,he,hg,_,h6,_⟩:=qe G0 h m fj;have g3:W i 0=L:=by{simpa[fD,h6] using (L6 r) i 0};have U:(E (fW i d).1).1=L.1:=by{have hW:=(L9 r (fW i d).2 (fW i d).1).1;rw[(wt i d p).1] at hW;simp only[fD,h6,mS] at hW;simpa[kN] using congrArg p65 hW};have M:∀w,fO D (λ _:V=>p55) w=p55:=λ w=>if z:w<10+(tD D) then jy h.1 _ (λ _=>p55) (λ _ _=>rfl) (λ j _=>by cases gZ D j<;>rfl) w z else z0 D _ w (by omega);have Y:RT (q5 10 D) i.1 (10+L.1):=(yu (λ _ _ h=>h.1) (wn h.1 (q9 i) (λ _=>p55) i (λ _ hk=>by simp[q9,hk]) (fC D L) (by{rw[w3.1 (he▸m0 i),M];decide}))).tail (qs hq L.2);have h7:q7 10 D (10+L.1) (qb 10 D):=by{rcases j8 h.1 hx Y with g9|⟨fy,_⟩;{have:=qk h.1 (λ _ _ h=>h) g9;have:=lP h.2.2;rw[show 10+L.1=qb 10 D by{unfold qb at *;omega}];exact .refl};{exact fy}};have hf:fO D (q1 i y) (10+L.1)=p63:=by{rw[qd h.1 _ hq L.2,fb,xO,q3 h.1 (he▸m0 i) (by simp[q1]),q3 h.1 (by simpa[g3,uh] using q.2) (by simp[q1])];rfl};have f4:fO D (q1 i y) (qb 10 D)=p55:=by{cases hv:fO D (q1 i y) (qb 10 D);rfl;exfalso;obtain⟨a,b,fc,ha,hb⟩:=(m _).1 hv;simp only[q1,bO,dT] at ha hb;rcases ha with rfl|rfl<;>rcases hb with rfl|rfl;{exact G0.2.1 _ fc};{exact j fc};{exact j (G0.1 _ _ fc)};{exact G0.2.1 _ fc}};have fk:∀{a b},q7 10 D a b->fO D (q1 i y) a=p63->fO D (q1 i y) b=p55->∃u v,q7 10 D a u/\q5 10 D u v/\kW D u=1/\fO D (q1 i y) u=p63/\fO D (q1 i y) v=p55:=by{intro a b gc;induction gc using rI with|refl=>{intro h1 h2;rw[h1] at h2;cases h2}|@head a c f7 _ ih=>{intro ha hb;cases hs:fO D (q1 i y) c;{exact⟨a,c,.refl,f7.1,f7.2,ha,hs⟩};{obtain⟨u,v,ga,B⟩:=ih hs hb;exact⟨u,v,.head f7 ga,B⟩}}};obtain⟨u,v,h5,ff,fa,fr,h9⟩:=fk h7 hf f4;obtain⟨g,s,P,rfl,rfl⟩:=y3.1 ff;have h4:gZ D g=p63/\fO D (q1 i y) (fC D (g,!s))=p55:=by{rw[qd h.1 _ P s,fr] at h9;cases fs:gZ D g;simp[fs] at h9;exact⟨rfl,by simpa[fs,xO] using h9⟩};have f9:L.1<g:=by{have:=qk h.1 (λ _ _ h=>h.1) h5;have:=w7 h.1 P s;omega};have Z:q7 10 D i.1 (10+L.1):=by{rcases j9 Y with ge|⟨b,gd,fx⟩;exact ge;exact absurd (ze G0 h.1 m fj gd fx▸y7 h.1 H fx) gk};have Q:q7 10 D i.1 (fC D (g,s)):=Z.trans h5;have hy:=Q.tail ⟨qs P s,fa⟩;have X:fM 10 D (fC D (g,s))=∅:=by{have hn:=kh h.1 (q9 i) (λ _=>p55) i (λ _ hk=>by simp[q9,hk]) (10+L.1) (fC D (g,s)) (vn h.1 Z (qk h.1 (λ _ _ h=>h.1) h5)) (by{rw[M];exact p54.2 (λ ht=>nE i (hg▸w3.2 ht))});rw[M] at hn;exact fE.2 λ z hz=>p58 ((w3.1 hz).symm.trans ((mS.1 (yw G0 h.1 m i _ (wp h.1 Q) hz))▸hn))};have f1:∀x2,ub i x2->x2∈fM 10 D (fC D (g,!s))/\x2∉fM 10 D (10+g):=λ x2 fd=>by{have hp:fO D (q1 i x2) (10+g)≠fO D (q9 x2) (10+g):=λ fl=>by{have fu:=k6 h.1 (q1 i x2) (q9 x2) i (λ _ hk=>by simp[q1,q9,hk]) (10+g) (wp h.1 hy) fl;rw[(m _).2 (yv fd),p54.2 (λ ht=>wd G0 x2 ((m _).1 ht))] at fu;cases fu};have fh:=x9 h.1 (q9 x2) (q1 i x2) (kg (by simp[q1])) (10+g);have ⟨R,hh⟩:fO D (q1 i x2) (10+g)=p63/\fO D (q9 x2) (10+g)=p55:=by{cases f6:fO D (q1 i x2) (10+g)<;>cases f5:fO D (q9 x2) (10+g)<;>first|exact⟨rfl,rfl⟩|exact absurd (f6.trans f5.symm) hp|exact absurd (fh f5) (by{rw[f6];decide})};rw[qd h.1 _ P s,h4.1,xO,bA] at R;have fn:=vd h.1 i P (!s) (by simpa[p60] using Q) (by simpa[p60] using fa) (q1 i x2) (q9 x2) (λ _ hk=>by simp[q1,q9,hk]);exact⟨w3.2 (fn▸R.2),λ hm=>p58 ((w3.1 hm).symm.trans hh)⟩};obtain⟨l,h3,hl⟩:=L8 r d (g,!s) (sM.2 ⟨P,(f1 d p).1,(f1 d p).2⟩);have hd:gU D W d l:=⟨h3,by{rw[hl,sK];exact X}⟩;exact⟨l,lL h3 (L5 r d),⟨⟨h3,by{rw[U,hl];exact f9}⟩,hd⟩,ka (L9 r) hd,λ⟨_,hj⟩=>p58 ((q3 h.1 (hl▸hj) (x:=q1 i y) (by simp[q1])).symm.trans h4.2),λ x2 fd=>⟨⟨h3,hl▸(f1 x2 fd).1⟩,λ⟨_,ho⟩=>nE x2 (by{rw[hl,sK,X] at ho;exact ho})⟩⟩
end
def es(D:qD)(a:EI->qO)(s:Bool)(e:EI)(x:V):Prop:=x∈fM 10 D (fC D (kN s (a e)))
def As(a:EI->qO)(d c:EI):Prop:=(a d).1<(a c).1
def up(a:EI->qO)(d c:EI):Prop:=(a d).1=(a c).1
def jh(D:qD)(u v:V)(g:Nat):Prop:=g<(tD D)/\gZ D g=p63/\∃s:Bool,u∈fM 10 D (fC D (g,s))/\v∉fM 10 D (fC D (g,s))/\v∈fM 10 D (fC D (g,!s))/\u∉fM 10 D (fC D (g,!s))
def fZ(D:qD)(a:EI->qO)(e:EI):Prop:=∃g,g≠(a e).1/\jh D (qA e) (qB e) g
abbrev Dq:=fZ
def Ba(D:qD)(a:V->Nat->qO)(c:EI->qO)(e:EI)(d g:Nat):Prop:=gQ D (qA e) d/\gQ D (qB e) g/\(a (qA e) d).1≠(c e).1/\a (qB e) g=uh (a (qA e) d)
def wy(D:qD)(x:V->Bool)(d c:Nat):Prop:=RT (λ a b=>q5 10 D a b/\fO D x a=p63/\fO D x b=p63) d c
def zm(D:qD)(d c:Nat):Prop:=RT (λ a b=>q5 10 D a b/\fM 10 D a=∅/\kW D a=1) d c
def xv(D:qD)(b:Nat):Prop:=fM 10 D b=∅/\2<=kW D b
def gS(D:qD)(a:Nat):Prop:=zm D a (qb 10 D)/\fM 10 D (qb 10 D)=∅
abbrev Da:=gS
def zU(D:qD)(a:Nat):Prop:=vO 10 D=1/\∃b0,zm D a b0/\xv D b0
def gX(D:qD)(a:Nat)(z:V):Prop:=∃r,zm D a r/\z∈fM 10 D r/\∀t∈fM 10 D r,z<=t
abbrev De:=gX
def yF(D:qD)(a:V->Nat->qO)(c:EI->qO)(d:EI)(z:V)(l:Nat):Prop:=wB D a c d z l/\(qK D a z l (qA d)\/qK D a z l (qB d))
def kc(D:qD)(c:EI->qO)(d:EI)(a b:V)(h:Nat):Prop:=h<(tD D)/\wy D (q1 (qA d) (qB d)) (10+(c d).1) (10+h)/\fO D (q1 a b) (10+h)=p55
noncomputable def wi(D:qD)(c:EI->qO)(d:EI)(a b:V):Nat:=open Classical in if hex:∃h,kc D c d a b h then p22 hex else 0
def bc(D:qD)(c:EI->qO)(d:EI)(a b:V)(g:EI):Prop:=fZ D c d\/(fO D (q1 a b) (10+(c d).1)=p63/\wy D (q1 (qA d) (qB d)) (10+(c d).1) (10+(c g).1)/\wy D (q1 (qA d) (qB d)) (10+(c g).1) (10+wi D c d a b)/\(c g).1<wi D c d a b)
def wZ(D:qD)(c:V->Nat->qO)(d:EI->qO)(h:EI)(a b:V)(i:EI)(g:V)(l:Nat):Prop:=wB D c d i g l/\¬qK D c g l a/\¬qK D c g l b/\(qK D c g l (qA h)\/qK D c g l (qB h))
def wY(D:qD)(c:EI->qO)(h:EI)(a b:V)(i:EI)(g:V)(d:EI):Prop:=As c i d/\(es D c p55 d g\/es D c p63 d g)/\bc D c h a b d
def uL(D:qD)(w:V->Nat->qO)(e:EI->qO)(d:EI)(am:Nat)(z:V)(l:Nat):Prop:=(qK D w z l (qA d)\/qK D w z l (qB d))/\∃e':EI,!am.testBit e'.1/\∃s:Bool,ra D w e s e' z l
section
open Finset (min'_mem min'_le)
variable {D:qD} {k I:Nat} {W:V->Nat->qO} {E:EI->qO} {F:V->Nat} {O:Fin k->Option U0}
abbrev AR:=wy
abbrev EC:=zm
abbrev s2:=@q1 10
omit [GI] in lemma sF(h:q0 10 D){u a b:V}{w:Nat}(m:u∈fM 10 D w)(e:u=a\/u=b)(v:fO D (s2 a b) w=p55):False:=by cases (q3 h m (x:=s2 a b) (by rcases e with rfl|rfl<;>simp[q1])).symm.trans v
omit [GI] in lemma ji(a:q0 10 D){u v:V}{g:Nat}(c:jh D u v g):∃s:Bool,(g,s)∈fD 10 D u/\(g,!s)∈fD 10 D v/\u∈fM 10 D (fC D (g,s))/\v∈fM 10 D (fC D (g,!s)):=by obtain⟨d,p,s,m,i,l,j⟩:=c;exact⟨s,sM.2 ⟨d,m,λ h=>j (sU a d p (!s) h)⟩,sM.2 ⟨d,l,λ h=>i (sU a d p s h)⟩,m,l⟩
lemma D7{e:EI}{a c:Nat}(d:Ba D W E e a c):¬ra D W E p55 e (qA e) a:=λ g=>d.2.2.1 (by rw[g.2,AO])
lemma D6{e:EI}{c a:Nat}(d:Ba D W E e c a):¬ra D W E p63 e (qB e) a:=λ g=>by have i:(W (qB e) a).1=(W (qA e) c).1:=by{rw[d.2.2.2];rfl};have h:(W (qB e) a).1=(E e).1:=by{rw[g.2,A9];rfl};exact d.2.2.1 (i.symm.trans h)
lemma C9{e:EI}{c a:Nat}(d:Ba D W E e c a)(y:V):(uv D W (qB e) a y↔qK D W (qA e) c y)/\(uv D W (qA e) c y↔qK D W (qB e) a y):=by have _:=d.1;have _:=d.2.1;constructor<;>(simp only[uv,qK,d.2.2.2,Ci];tauto)
section
variable (Q:q0 10 D)
include Q
lemma Er(a:G1 D k I W E F O){e:EI}(c:fZ D E e):∃ju<ud k I (qA e),∃jv<ud k I (qB e),Ba D W E e ju jv:=by obtain⟨g,m,r⟩:=c;obtain⟨s,l,j,_,_⟩:=ji Q r;obtain⟨ju,i,p⟩:=L8 a (qA e) (g,s) l;obtain⟨jv,h,q⟩:=L8 a (qB e) (g,!s) j;exact⟨ju,lL i (L5 a _),jv,lL h (L5 a _),i,h,by rw[p];exact m,by rw[p,q];rfl⟩
lemma fG(a:gP D E)(e:EI):jh D (qA e) (qB e) (E e).1:=by have d:=a p55 e;have h:=a p63 e;rw[AO] at d;rw[A9] at h;obtain⟨g,j,_⟩:=sM.1 d.1;obtain⟨_,i,_⟩:=sM.1 h.1;exact⟨g,sA Q d.1,(E e).2,by simpa[xQ,zF] using j,by simpa[xQ,zF] using d.2,by simpa[xQ,zF,uh] using i,by simpa[xQ,zF,uh] using h.2⟩
omit [GI] in lemma qp{x:V->Bool}{a b:Nat}(h:AR D x a b):a<=b:=qk Q (λ _ _ d=>d.1) h
omit [GI] in lemma vq(u v:V):∀w:Nat,fO D (s2 u v) w=p63->u∉fM 10 D w->v∉fM 10 D w->∃g,jh D u v g/\AR D (s2 u v) (10+g) w:=by intro w;induction w using sI with|ind w ih=>{intro q l i;by_cases A:w<10;{rw[qa D _ w A] at q;simp only[q1,bO,dT] at q;rcases q with L|L;exact absurd (w3.2 (by{rw[qa D _ w A,q9,L];simp})) l;exact absurd (w3.2 (by{rw[qa D _ w A,q9,L];simp})) i};by_cases m:w-10<(tD D);{set j:=w-10;let X:=yx D j;let Y:=yf D j;have c:w=10+j:=by{omega};have:=Q j m;have y:=c▸qs m p55;have r:=c▸qs m p63;have p:=q;rw[c,qu Q _ j m] at q;cases P:gZ D j;{rw[P,B3,bO] at q;rw[c,yj Q m P,mN,not_or] at l i;rcases q with z|d;obtain⟨g,K,J⟩:=ih (X) (by omega) z l.1 i.1;exact⟨g,K,J.tail ⟨y,z,p⟩⟩;obtain⟨g,K,J⟩:=ih (Y) (by omega) d l.2 i.2;exact⟨g,K,J.tail ⟨r,d,p⟩⟩};{rw[P,xO,bA] at q;by_cases U:u∉fM 10 D (X)/\v∉fM 10 D (X);{obtain⟨g,K,J⟩:=ih (X) (by omega) q.1 U.1 U.2;exact⟨g,K,J.tail ⟨y,q.1,p⟩⟩};by_cases R:u∉fM 10 D (Y)/\v∉fM 10 D (Y);{obtain⟨g,K,J⟩:=ih (Y) (by omega) q.2 R.1 R.2;exact⟨g,K,J.tail ⟨r,q.2,p⟩⟩};rw[c,qm Q m P,mI] at l i;have ha':u∈fM 10 D (X)\/v∈fM 10 D (X):=by{tauto};have hb':u∈fM 10 D (Y)\/v∈fM 10 D (Y):=by{tauto};refine⟨j,⟨m,P,?_⟩,c▸.refl⟩;rcases ha' with M|z;{have H:=λ h=>l ⟨M,h⟩;have d:=hb'.resolve_left H;exact⟨p55,M,λ h=>i ⟨h,d⟩,d,H⟩};{have d:=λ h=>i ⟨z,h⟩;have H:=hb'.resolve_right d;exact⟨p63,H,d,z,λ h=>l ⟨h,H⟩⟩}}};{rw[z0 D _ w (by omega)] at q;cases q}}
lemma y8{e:EI}(a:¬fZ D E e){w:Nat}(h:fO D (s2 (qA e) (qB e)) w=p63)(d:qA e∉fM 10 D w)(c:qB e∉fM 10 D w):AR D (s2 (qA e) (qB e)) (10+(E e).1) w:=by obtain⟨g,m,l⟩:=vq Q (qA e) (qB e) w h d c;have:g=(E e).1:=by{by_contra j;exact a ⟨g,j,m⟩};rwa [this] at l
lemma jt(c:SC D){e:EI}(a:¬fZ D E e):AR D (s2 (qA e) (qB e)) (10+(E e).1) (qb 10 D):=by have g:=qn G0 c;exact y8 Q a ((c _).2 (yv (xk e))) (by rw[g];exact nE _) (by rw[g];exact nE _)
omit [GI] in lemma y6{x:V->Bool}{z:V}{a b:Nat}(h:AR D x a b)(c:z∈fM 10 D a)(d:z∉fM 10 D b):∃g s,g<(tD D)/\10+g<=b/\fO D x (10+g)=p63/\AR D x a (fC D (g,s))/\z∈fM 10 D (fC D (g,s))/\z∉fM 10 D (10+g)/\AR D x (10+g) b:=by induction h using rI with|refl=>{exact absurd c d}|@head u v l p ih=>{by_cases m:z∈fM 10 D v;{obtain⟨g,s,P,M,L,K,J,H,y⟩:=ih m;exact⟨g,s,P,M,L,rH l K,J,H,y⟩};{obtain⟨g,s,r,rfl,rfl⟩:=y3.1 l.1;exact⟨g,s,r,qp Q p,l.2.2,rR,c,m,p⟩}}
omit [GI] in lemma w8{a b:Nat}(c:EC D a b):a<=b:=qk Q (λ _ _ h=>h.1) c
end
section
variable {R:Nat->Nat->Prop}(Q:q0 10 D)(Y:∀x y,R x y->q5 10 D x y){a c q:Nat}(M:EC D a c)(N:RT R a q)
include R Q Y a c q M N
omit [GI] in lemma y9:RT R c q\/(EC D a q/\EC D q c/\q≠c):=by induction M using rI with|refl=>{exact .inl N}|@head u v j m ih=>{rcases rC N with rfl|⟨r,p,l⟩;{have:=wb Q j.1;have:=w8 Q m;exact .inr ⟨rR,rH j m,by omega⟩};{have:r=v:=qj (Y _ _ p) j.1 j.2.2;subst this;rcases ih l with K|⟨J,H,z⟩;exact .inl K;exact .inr ⟨rH j J,H,z⟩}}
omit [GI] in lemma qx(h:c<=q):RT R a c/\RT R c q:=by induction M using rI with|refl=>{exact⟨rR,N⟩}|@head u v m r ih=>{rcases rC N with rfl|⟨z,l,p⟩;{have:=wb Q m.1;have:=w8 Q r;omega};{have:z=v:=qj (Y _ _ l) m.1 m.2.2;subst this;obtain⟨J,H⟩:=ih p;exact⟨rH l J,H⟩}}
omit [GI] in lemma qr(i:q<=c):EC D a q:=by rcases y9 Q Y M N with m|⟨p,_,_⟩;{have:=qk Q Y m;have l:q=c:=by{omega};rw[l];exact M};{exact p}
end
section
variable (Q:q0 10 D)
include Q
omit [GI] in lemma z7{a d c:Nat}(m:EC D a d)(l:EC D a c)(i:¬(fM 10 D d=∅/\kW D d=1))(g:¬(fM 10 D c=∅/\kW D c=1)):d=c:=by rcases y9 Q (λ _ _ h=>h.1) m l with v|⟨_,u,q⟩;{rcases rC v with rfl|⟨_,p,_⟩;{rfl};{exact absurd p.2 i}};{rcases rC u with r|⟨_,p,_⟩;{exact absurd r q};{exact absurd p.2 g}}
omit [GI] in lemma vr(c:D≠[]):kW D (qb 10 D)=0:=by by_contra d;have g:=wk Q (w:=qb 10 D) (by omega);have h:=lP c;unfold qb at g;omega
omit [GI] in lemma DZ{w:Nat}{c a:V}(i:gX D w c)(g:gX D w a):c=a:=by obtain⟨y,u,l,p⟩:=i;obtain⟨v,r,j,m⟩:=g;have q:=z7 Q u r (λ h=>by rw[h.1] at l;exact nE _ l) (λ h=>by rw[h.1] at j;exact nE _ j);subst q;exact le_antisymm (p a j) (m c l)
end
omit [GI] in lemma Ea{d c:EI}(a:up E d c)(g:gS D (10+(E d).1)):gS D (10+(E c).1):=by unfold up at a;rw[<-a];exact g
omit [GI] in lemma Eb{d c:EI}{z:V}(a:up E d c)(g:gX D (10+(E d).1) z):gX D (10+(E c).1) z:=by unfold up at a;rw[<-a];exact g
section
variable (H:SL D)(S:SC D)
include H S
lemma yq(c:vO 10 D<=1):∀d w,w<10+(tD D)->qb 10 D-w=d->gS D w\/zU D w\/∃z:V,gX D w z:=by intro d;induction d using sI with|ind d ih=>{intro w P M;by_cases j:(fM 10 D w).Nonempty;{exact .inr (.inr ⟨(fM 10 D w).min' j,w,rR,min'_mem _ j,min'_le _⟩)};rw[fN] at j;by_cases p:w=qb 10 D;{exact .inl ⟨p▸rR,qn G0 S⟩};have:=lP H.2.2;have q:w+1<10+(tD D):=by{unfold qb at p;omega};have L:=H.2.1 w q;by_cases v:2<=kW D w;{exact .inr (.inl ⟨by{by_cases J:vO 10 D=0;exact absurd (y7 H.1 J v) (j▸gk);omega},w,rR,j,v⟩)};have m:kW D w=1:=by{omega};obtain⟨g,i⟩:=fz.1 (show 0<(qg D w).card by{unfold kW at m;omega});simp only[qg,mF,mR] at i;have l:q5 10 D w (10+g):=⟨by omega,by omega,by{rw[nA];exact i.2}⟩;have:=wb H.1 l;have y:q5 10 D w (10+g)/\fM 10 D w=∅/\kW D w=1:=⟨l,j,m⟩;rcases ih (qb 10 D-(10+g)) (by{unfold qb at M ⊢;omega}) (10+g) (by omega) rfl with ⟨hch,hso⟩|⟨u,b0,hcb,his⟩|⟨z,r,hcr,hzr,hmin⟩;{exact .inl ⟨.head y hch,hso⟩};{exact .inr (.inl ⟨u,b0,.head y hcb,his⟩)};{exact .inr (.inr ⟨z,r,.head y hcr,hzr,hmin⟩)}}
lemma wG(c:vO 10 D<=1)(g:gP D E)(a:EI):gS D (10+(E a).1)\/zU D (10+(E a).1)\/∃z:V,gX D (10+(E a).1) z:=yq H S c _ (10+(E a).1) (by have i:=(sM.1 (g p55 a).1).1;rw[AO] at i;omega) rfl
lemma Dc(g:vO 10 D=0)(d:gP D E)(a:EI):gS D (10+(E a).1)\/∃z:V,gX D (10+(E a).1) z:=by rcases wG H S (by omega) d a with i|l|j;{exact .inl i};{exact absurd l.1 (by omega)};{exact .inr j}
lemma DY(j:G1 D k I W E F O){c:EI}{z:V}(d:gX D (10+(E c).1) z)(a:¬fZ D E c):∃l<ud k I z,yF D W E c z l:=by classical set u:=qA c;set v:=qB c;obtain⟨r,hcr,hzr,_⟩:=d;have L:=(qx H.1 (λ _ _ d=>d.1) hcr (jt H.1 S a) (by{have:=wx hzr;have:=lP H.2.2;unfold qb;omega})).2;have hb:∃g,g<(tD D)/\fO D (s2 u v) (10+g)=p63/\z∉fM 10 D (10+g)/\∃s:Bool,AR D (s2 u v) r (fC D (g,s))/\z∈fM 10 D (fC D (g,s)):=by{obtain⟨g,s,h1,_,h3,h4,h5,h6,_⟩:=y6 H.1 L hzr (by{rw[qn G0 S];exact nE _});exact⟨g,h1,h3,h6,s,h4,h5⟩};set g0:=p22 hb;obtain⟨m,J,A,s,K,p⟩:=p24 hb;have hW:(g0,s)∈fD 10 D z:=sM.2 ⟨m,p,A⟩;have M:=sA H.1 hW;obtain⟨l,q,h7⟩:=L8 j z (g0,s) hW;have Z:r<10+g0:=lt_of_le_of_lt (qp H.1 K) (w7 H.1 m s);refine⟨l,lL q (L5 j z),⟨q,by{have:=w8 H.1 hcr;rw[h7];dsimp;omega}⟩,?_⟩;set y:=fC D (g0,!s);rw[show (qK D W z l u\/qK D W z l v)↔(u∈fM 10 D y\/v∈fM 10 D y) by simp[qK,gQ,q,h7,uh,y]];by_contra Y;push Not at Y;have h8:fO D (s2 u v) y=p63:=by{rw[qd H.1 _ m s,M,xO,bA] at J;exact J.2};have R:z∉fM 10 D y:=λ Q=>A <| by{rw[qm H.1 m M,mI];cases s<;>simp only[fC,y,Bool.not_false,p61] at p Q ⊢;exact⟨p,Q⟩;exact⟨Q,p⟩};rcases y9 H.1 (λ _ _ d=>d.1) hcr (y8 H.1 a h8 Y.1 Y.2) with ha|⟨_,h0,U⟩;{obtain⟨g1,s1,h1,h2,h3,h4,h5,h6,_⟩:=y6 H.1 ha hzr R;have hk:y<10+p22 hb:=w7 H.1 m (!s);exact p23 hb (by omega:g1<p22 hb) ⟨h1,h3,h6,s1,h4,h5⟩};{rcases rC h0 with he|⟨_,h9,X⟩;exact U he;have:=w8 H.1 (qj h9.1 (qs m (!s)) h9.2.2▸X);omega}
end
lemma ve(d:SC D){a b:V}(c:¬ub a b):fO D (s2 a b) (qb 10 D)=p55:=by cases j:fO D (s2 a b) (qb 10 D) with|false=>{rfl}|true=>{exfalso;obtain⟨x,y,g,i,h⟩:=(d (s2 a b)).1 j;simp only[q1,bO,dT] at i h;rcases i with rfl|rfl<;>rcases h with rfl|rfl;{exact G0.2.1 _ g};{exact c g};{exact c (G0.1 _ _ g)};{exact G0.2.1 _ g}}
section
variable (H:SL D)(S:SC D){d:EI}{a b:V}(U:¬ub a b)(N:¬fZ D E d)
include H S d a b U N
lemma ya:kc D E d a b (wi D E d a b)/\∀w<10+wi D E d a b,AR D (s2 (qA d) (qB d)) (10+(E d).1) w->fO D (s2 a b) w=p63:=by classical have v:=lP H.2.2;have q:10+((tD D)-1)=qb 10 D:=by{unfold qb;omega};have p:∃g,kc D E d a b g:=⟨(tD D)-1,by omega,q▸jt H.1 S N,q▸ve S U⟩;rw[show wi D E d a b=p22 p by{unfold wi;exact hD p}];refine⟨p24 p,λ w z u=>?_⟩;have:=qp H.1 u;have m:w-10<p22 p:=by{omega};have l:10+(w-10)=w:=by{omega};cases y:fO D (s2 a b) w;exact absurd ⟨lt_trans m (p24 p).1,l.symm▸u,l.symm▸y⟩ (p23 p m);rfl
lemma zo{s:Bool}(g:AR D (s2 (qA d) (qB d)) (10+(E d).1) (fC D (wi D E d a b,s))):gZ D (wi D E d a b)=p63/\a∉fM 10 D (fC D (wi D E d a b,!s))/\b∉fM 10 D (fC D (wi D E d a b,!s))/\(qA d∈fM 10 D (fC D (wi D E d a b,!s))\/qB d∈fM 10 D (fC D (wi D E d a b,!s))):=by set y:=wi D E d a b;obtain⟨⟨m,u,z⟩,hmin⟩:=ya H S U N;have p:=w7 H.1 m s;have hvf':=z;rw[qd H.1 _ m s,hmin _ p g] at hvf';have J:gZ D y=p63:=by{cases A:gZ D y;rw[A,B3] at hvf';simp at hvf';rfl};have l:fO D (s2 a b) (fC D (y,!s))=p55:=by{rw[J,xO,p64] at hvf';exact hvf'};have q:fO D (s2 (qA d) (qB d)) (10+y)=p63:=by{rcases rK u with M|⟨_,_,P⟩;exact absurd (lt_of_le_of_lt (qp H.1 g) p) (M▸lt_irrefl _);exact P.2.2};have r:fO D (s2 (qA d) (qB d)) (fC D (y,!s))=p63:=by{rw[qd H.1 _ m s,J,xO,bA] at q;exact q.2};refine⟨J,λ R=>sF H.1 R (.inl rfl) l,λ Q=>sF H.1 Q (.inr rfl) l,by_contra λ v=>?_⟩;push Not at v;exact p58 ((hmin _ (w7 H.1 m (!s)) (y8 H.1 N r v.1 v.2)).symm.trans l)
lemma x3(A:fO D (s2 a b) (10+(E d).1)=p63):gZ D (wi D E d a b)=p63:=by obtain⟨⟨_,m,q⟩,_⟩:=ya H S U N;rcases rK m with u|⟨_,r,v⟩;{rw[<-u,q] at A;cases A};{obtain⟨g,s,_,y,p⟩:=y3.1 v.1;have z:g=wi D E d a b:=by{omega};rw[z] at p;subst p;exact (zo H S U N r).1}
end
lemma Ec(H:SL D)(S:SC D)(B:vO 10 D=0)(G:G1 D k I W E F O){d:EI}{am cm:Nat}(hd:am.testBit d.1=p63)(hnsec:¬fZ D E d)(hstay:∀e:EI,am.testBit e.1=p63->¬gS D (10+(E e).1))(hpick:∀e:EI,am.testBit e.1=p63->∀z:V,cm.testBit z.1=p55->¬gX D (10+(E e).1) z)(hfree:∀z:V,cm.testBit z.1=p63->∀l<ud k I z,¬gT D W E z l)(hopp:∀z:V,cm.testBit z.1=p63->∀l<ud k I z,∀y:V,cm.testBit y.1=p63->¬qK D W z l y)(hesc:∀z:V,cm.testBit z.1=p63->∀l<ud k I z,¬uL D W E d am z l):False:=by set x:=s2 (qA d) (qB d);let Good (w:Nat):Prop:=(∃z:V,cm.testBit z.1=p63/\z∈fM 10 D w)\/(∃e:EI,am.testBit e.1=p63/\EC D (10+(E e).1) w);have hstep:{a b:Nat}->{e:EI}->am.testBit e.1=p63->EC D (10+(E e).1) a->q5 10 D a b->(∃z:V,cm.testBit z.1=p63/\z∈fM 10 D a)\/EC D (10+(E e).1) b:=by{intro a b e he hza hab;rcases Dc H S B (L9 G) e with hs|⟨z,hzx⟩;{exact absurd hs (hstay e he)};{have hzc:cm.testBit z.1=p63:=by{cases hcb:cm.testBit z.1;{exact absurd hzx (hpick e he z hcb)};{rfl}};obtain⟨r,hzr,hzmr,_⟩:=hzx;rcases y9 H.1 (λ _ _ h=>h.1) hzr hza with hra|⟨_,har,hne⟩;{rcases rC hra with rfl|⟨_,hr,_⟩;{exact .inl ⟨z,hzc,hzmr⟩};{rw[hr.2.1] at hzmr;exact absurd hzmr (nE z)}};{rcases rC har with rfl|⟨c,ha,_⟩;{exact absurd rfl hne};{have hcb:c=b:=qj ha.1 hab ha.2.2;exact .inr (hza.tail ⟨hab,ha.2.1,ha.2.2⟩)}}}};have hGood:∀w,AR D x (10+(E d).1) w->Good w:=by{intro w;induction w using sI with|ind b ih=>{intro har;rcases rK har with rfl|⟨a,hara,hstep_ab⟩;{exact .inr ⟨d,hd,rR⟩};{have hga:Good a:=ih a (wb H.1 hstep_ab.1) hara;have hfrom_z:(∃z:V,cm.testBit z.1=p63/\z∈fM 10 D a)->Good b:=by{rintro⟨z,hzc,hza⟩;obtain⟨g,s,hg,rfl,rfl⟩:=y3.1 hstep_ab.1;by_cases hzb:z∈fM 10 D (10+g);{exact .inl ⟨z,hzc,hzb⟩};{have hW:(g,s)∈fD 10 D z:=sM.2 ⟨hg,hza,hzb⟩;have hA:=sA H.1 hW;obtain⟨l,hl,hWl⟩:=L8 G z (g,s) hW;have hlcap:l<ud k I z:=lL hl (L5 G z);have hnf:=hfree z hzc l hlcap;have ⟨e',s',he'⟩:∃e' s',W z l=kN s' (E e'):=by{unfold gT at hnf;push Not at hnf;exact hnf hl};have hge':(E e').1=g:=by{have:=congrArg p65 (hWl.symm.trans he');cases s'<;>simpa[kN] using this.symm};set y:=fC D (g,!s);have hOy:fO D x y=p63:=by{have hOb:=hstep_ab.2.2;rw[qd H.1 x hg s,hA,xO,bA] at hOb;exact hOb.2};have hy_eq:fC D (uh (W z l))=y:=by{rw[hWl];rfl};by_cases hopp_uv:qA d∈fM 10 D y\/qB d∈fM 10 D y;{have hopp':qK D W z l (qA d)\/qK D W z l (qB d):=hopp_uv.imp (λ h=>⟨hl,hy_eq.symm▸h⟩) (λ h=>⟨hl,hy_eq.symm▸h⟩);have ham':am.testBit e'.1=p63:=by{cases hbit:am.testBit e'.1;{exact absurd ⟨hopp',e',by simp[hbit],s',hl,he'⟩ (hesc z hzc l hlcap)};{rfl}};exact .inr ⟨e',ham',by{rw[hge'];exact rR}⟩};{push Not at hopp_uv;have hgy:Good y:=ih y (w7 H.1 hg (!s)) (y8 H.1 hnsec hOy hopp_uv.1 hopp_uv.2);rcases hgy with ⟨z',hz'c,hz'y⟩|⟨e'',he'',hze''⟩;{exact absurd ⟨hl,hy_eq.symm▸hz'y⟩ (hopp z hzc l hlcap z' hz'c)};{rcases hstep he'' hze'' (qs hg (!s)) with ⟨z'',hz''c,hz''y⟩|hzb'';{exact absurd ⟨hl,hy_eq.symm▸hz''y⟩ (hopp z hzc l hlcap z'' hz''c)};{exact .inr ⟨e'',he'',hzb''⟩}}}}};rcases hga with hza|⟨e,he,hza⟩;{exact hfrom_z hza};{rcases hstep he hza hstep_ab.1 with hza'|hzb';{exact hfrom_z hza'};{exact .inr ⟨e,he,hzb'⟩}}}}};rcases hGood (qb 10 D) (jt H.1 S hnsec) with ⟨z,_,hzq⟩|⟨e,he,hze⟩;{rw[qn G0 S] at hzq;exact nE z hzq};{exact hstay e he ⟨hze,qn G0 S⟩}
lemma EO(h:SL D)(i:SC D)(j:gP D E){c:EI}{a b:V}(d:¬ub a b)(g:(es D E p55 c a/\es D E p63 c b)\/(es D E p55 c b/\es D E p63 c a)):bc D E c a b c:=by by_cases q:fZ D E c;{exact .inl q};{right;have p:=fG h.1 j c;have l:fO D (s2 a b) (10+(E c).1)=p63:=by{rw[qd h.1 _ p.1 (E c).2,p.2.1,xO];have K:fC D ((E c).1,(E c).2)=fC D (kN p55 (E c)):=by{simp[AO]};have J:fC D ((E c).1,!(E c).2)=fC D (kN p63 (E c)):=by{simp[A9,uh]};rw[K,J];rcases g with ⟨y,v⟩|⟨v,y⟩<;>{rw[q3 h.1 y (by simp[q1]),q3 h.1 v (by simp[q1])];rfl}};obtain⟨⟨_,m,r⟩,_⟩:=ya h i d q;have H:=qp h.1 m;have z:(E c).1≠wi D E c a b:=λ u=>by{rw[u,r] at l;cases l};exact⟨l,rR,m,by omega⟩}
section
variable (H:SL D)(S:SC D)(G:G1 D k I W E F O){d:EI}{a b:V}(U:¬ub a b)
include H S G d a b U
lemma zu(g:¬fZ D E d){s:Bool}(j:AR D (s2 (qA d) (qB d)) (10+(E d).1) (fC D (wi D E d a b,s)))(i:fM 10 D (fC D (wi D E d a b,s))=∅):∃z:V,(z=qA d\/z=qB d)/\z≠a/\z≠b/\∃l<ud k I z,gQ D z l/\(W z l).1=wi D E d a b/\gU D W z l:=by set M:=wi D E d a b;have v:=(ya H S U g).1.1;obtain⟨ht,X,B,R⟩:=zo H S U g j;have A:fM 10 D (10+M)=∅:=fE.2 λ c P=>nE _ (i▸sU H.1 v ht s P);have y:∀{z:V},z=qA d\/z=qB d->z∈fM 10 D (fC D (M,!s))->∃z:V,(z=qA d\/z=qB d)/\z≠a/\z≠b/\∃l<ud k I z,gQ D z l/\(W z l).1=M/\gU D W z l:=λ {z} L r=>by{obtain⟨l,u,Q⟩:=L8 G z (M,!s) (sM.2 ⟨v,r,A▸nE _⟩);exact⟨z,L,λ Y=>X (by{rw[Y] at r;exact r}),λ Y=>B (by{rw[Y] at r;exact r}),l,lL u (L5 G z),u,by rw[Q],u,by{rw[Q,sK];exact i}⟩};exact R.elim (y (.inl rfl)) (y (.inr rfl))
lemma qq(j:¬fZ D E d){m:Nat}(_hws_lt:m<10+wi D E d a b)(i:AR D (s2 (qA d) (qB d)) (10+(E d).1) m)(A:AR D (s2 (qA d) (qB d)) m (10+wi D E d a b))(r:EC D m (10+wi D E d a b)):∃z:V,(z=qA d\/z=qB d)/\z≠a/\z≠b/\∃l<ud k I z,gQ D z l/\(W z l).1=wi D E d a b/\gU D W z l:=by rcases rK r with Q|⟨p,K,y⟩;{omega};{obtain⟨g,s,_,M,B⟩:=y3.1 y.1;have P:g=wi D E d a b:=by{omega};rw[P] at B;exact zu H S G U j (B▸i.trans (qx H.1 (λ _ _ L=>L.1) K A (le_of_lt (wb H.1 y.1))).1) (B▸y.2.1)}
lemma vf(i:¬fZ D E d)(p:fO D (s2 a b) (10+(E d).1)=p63){m:Nat}(_hws_lt:m<10+wi D E d a b)(q:AR D (s2 (qA d) (qB d)) (10+(E d).1) m)(j:AR D (s2 (qA d) (qB d)) m (10+wi D E d a b)){c:V}(v:gX D m c):EC D m (10+wi D E d a b)\/(c≠a/\c≠b/\gR D c)\/(∃l<ud k I c,gQ D c l/\m<10+(W c l).1/\((¬qK D W c l a/\¬qK D W c l b/\(qK D W c l (qA d)\/qK D W c l (qB d)))\/gT D W E c l))\/(∃e3:EI,m<10+(E e3).1/\(es D E p55 e3 c\/es D E p63 e3 c)/\bc D E d a b e3):=by set hs:=wi D E d a b;obtain⟨r,hcr,hd,_⟩:=v;by_cases hm:10+hs<=r;{exact .inl (qr H.1 (λ _ _ hp=>hp.1) hcr j hm)};obtain⟨X,Z⟩:=qx H.1 (λ _ _ hp=>hp.1) hcr j (by omega);by_cases J:c∈fM 10 D (10+hs);{obtain⟨⟨Q,_,h3⟩,_⟩:=ya H S U i;have hf:=mI.1 (qm H.1 Q (x3 H S U i p)▸J);exact .inr (.inl ⟨λ he=>sF H.1 J (.inl he) h3,λ he=>sF H.1 J (.inr he) h3,fz.2 ⟨hs,mF.2 ⟨mR.2 Q,q8.2 J,q8.2 hf.1,q8.2 hf.2⟩⟩⟩)};obtain⟨g,s,L,_,h8,Y,M,h7,h5⟩:=y6 H.1 Z hd J;have hW:(g,s)∈fD 10 D c:=sM.2 ⟨L,M,h7⟩;obtain⟨l,A,P⟩:=L8 G c (g,s) hW;have B:m<10+g:=by{have:=w8 H.1 hcr;have:=qp H.1 Y;have:=w7 H.1 L s;omega};have K:=(q.trans X).trans Y;by_cases ha:g=hs;{subst ha;obtain⟨_,hl,hk,hi⟩:=zo H S U i K;exact .inr (.inr (.inl ⟨l,lL A (L5 G c),A,P▸B,.inl (by simpa[qK,gQ,A,P,uh] using And.intro hl (And.intro hk hi))⟩))};by_cases h6:gT D W E c l;{exact .inr (.inr (.inl ⟨l,lL A (L5 G c),A,P▸B,.inr h6⟩))};have ⟨e3,s3,hb⟩:∃e3 s3,W c l=kN s3 (E e3):=by{unfold gT at h6;push Not at h6;exact h6 A};have h2:(E e3).1=g:=by{simpa[kN,P] using (congrArg p65 hb).symm};have h4:fO D (s2 (qA d) (qB d)) (fC D (g,s))=p63:=by{rw[qd H.1 _ L s,sA H.1 hW,xO,bA] at h8;exact h8.1};have R:es D E s3 e3 c:=by{unfold es;rw[<-hb,P];exact M};exact .inr (.inr (.inr ⟨e3,by omega,by{cases s3;exact .inl R;exact .inr R},.inr ⟨p,h2.symm▸K.tail ⟨qs L s,h4,h8⟩,h2.symm▸h5,by omega⟩⟩))
lemma EM{j:EI}(i:bc D E d a b j)(g:gS D (10+(E j).1)):fZ D E d\/∃z:V,(z=qA d\/z=qB d)/\z≠a/\z≠b/\∃l<ud k I z,BR D W E j z l:=by rcases i with q|⟨_,K,r,v⟩;{exact .inl q};{by_cases q:fZ D E d;{exact .inl q};{right;have:=(ya H S U q).1.1;have:=lP H.2.2;obtain⟨z,Q,P,M,l,y,u,J,L⟩:=qq H S G U q (by omega) K r (qr H.1 (λ _ _ R=>R.1) g.1 r (by{unfold qb;omega}));exact⟨z,Q,P,M,l,y,⟨u,J▸v⟩,L⟩}}
lemma EN{A:EI}{c:V}(m:bc D E d a b A)(j:gX D (10+(E A).1) c):fZ D E d\/(∃z:V,(z=qA d\/z=qB d)/\z≠a/\z≠b/\∃l<ud k I z,BR D W E A z l)\/(c≠a/\c≠b/\gR D c)\/(∃l<ud k I c,wZ D W E d a b A c l\/DG D W E A c l)\/(∃e3:EI,e3≠A/\wY D E d a b A c e3):=by rcases m with v|⟨Q,B,y,J⟩;{exact o1 v};{by_cases v:fZ D E d;{exact o1 v};{rcases vf H S G U v Q (by omega) B y j with K|hm|⟨l,u,r,h2,R⟩|⟨e3,C,X,Z⟩;{obtain⟨z,P,h1,h0,l,u,r,M,Y⟩:=qq H S G U v (by omega) B y K;exact o2 (o1 ⟨z,P,h1,h0,l,u,⟨r,by{rw[M];exact J}⟩,Y⟩)};{exact o2 (o2 (o1 hm))};{exact o2 (o2 (o2 (o1 ⟨l,u,R.elim (λ⟨ha,hb,P⟩=>o1 ⟨⟨r,by omega⟩,ha,hb,P⟩) (λ h3=>o2 ⟨⟨r,by omega⟩,h3⟩)⟩)))};{exact o2 (o2 (o2 (o2 ⟨e3,λ he=>by{rw[he] at C;omega},by{unfold As;omega},X,Z⟩)))}}}
end
end
end
end GraphSec
end
abbrev CK0 (gi:Fin 4)(k I m s:Nat):Prop:=∃t c x:List Nat,RP.Unsat gi k I m s t c x
section P3Closed
lemma ED:∀(gi:Fin 4)(e:Fin 14),Fin.ofNat 10 (RP.qG e.1)=xK gi e/\Fin.ofNat 10 (RP.kZ gi e.1)=xJ gi e/\RP.qG e.1<10/\RP.kZ gi e.1<10:=by decide +kernel
lemma CT:∀(gi:Fin 4)(s:Fin 2)(e:Fin 14),Fin.ofNat 10 (RP.yS gi s.1 e.1)=zF gi (s.1==1) e:=by decide +kernel
lemma C3:∀(gi:Fin 4)(u v:Fin 10),RP.qR gi u.1 v.1=true <->uD gi u v:=by decide +kernel
lemma Bm:∀(gi:Fin 4)(x:Fin 10),(RP.kG gi x.1).map (Fin.ofNat 10)=(List.finRange 10).filter (λ y=>(RP.xX gi x.1).testBit y.1):=by decide +kernel
lemma Cz:∀(gi:Fin 4)(u:Fin 10)(k:Fin 3),k.1<(RP.kG gi u.1).length->(RP.kG gi u.1).getD k.1 0<10/\uD gi u (Fin.ofNat 10 ((RP.kG gi u.1).getD k.1 0)):=by decide +kernel
lemma CU:∀(gi:Fin 4)(u v:Fin 10),uD gi u v->(RP.w4 gi u.1 v.1).1<14/\(RP.w4 gi u.1 v.1).2<2/\Fin.ofNat 14 (RP.w4 gi u.1 v.1).1=(AA gi u v).1/\((RP.w4 gi u.1 v.1).2==1)=(AA gi u v).2:=by decide +kernel
lemma C2:∀(gi:Fin 4)(u:Fin 16),∀a∈kR (RP.yN gi u.1),∀b∈kR (RP.yN gi u.1),¬uD gi a b:=by decide +kernel
lemma C1:∀(gi:Fin 4)(u:Fin 10)(v:Fin 16),((RP.yN gi v.1)&&&RP.xX gi u.1)≠0->∃w∈kR (RP.yN gi v.1),uD gi u w:=by decide +kernel
lemma Bk:∀(gi:Fin 4)(u:Fin 10),∀y∈RP.kG gi u.1,y<10:=by decide +kernel
end P3Closed
namespace P3
abbrev CK [GI]:=CK0 gV
open DT
open RP
open PEqualNP.Outside.L_meta_18560_aux renaming Dr->V0,BS->V1,AY->V2,Dp->V3,As->V4,AT->V5,xN->V6,zN->V7,uw->V8,DS->V9,kA->Va,kN->Vb,BV->Vc
open DT renaming C8->Vd,kK->Ve,kU->Vf,uh->Vg,Ci->Vh,Ce->Vi
lemma nC {P:Prop}(h:false=true):P:=Bool.noConfusion h
lemma vM {α β}{f:α->List β}{l:List α}{b:β}:b∈l.flatMap f↔∃a∈l,b∈f a:=List.mem_flatMap
lemma wK {α}{a:α}{l:List α}:a∈a::l:=List.mem_cons_self
lemma vA {α}{a:α}(b:α){l:List α}(h:a∈l):a∈b::l:=List.mem_cons_of_mem b h
lemma Dn {α}{a:α}{s:List α}(t:List α)(h:a∈s):a∈s++t:=List.mem_append_left t h
lemma CF {α}{a:α}(s:List α){t:List α}(h:a∈t):a∈s++t:=List.mem_append_right s h
open List renaming mem_map->Vo,length_map->Vp,range->Vq
open Nat renaming reduceLT->Vr
abbrev Ei:=xw
abbrev Ws:=V->Nat->Slot
abbrev Es:=Ei->Slot
abbrev Os k:=Fin k->Option (Σ _:Nat,Nat)
abbrev LN:=List Nat
abbrev F(x:Nat):V:=Fin.ofNat 10 x
abbrev J(e:Nat):Ei:=Fin.ofNat 14 e
noncomputable def bP(P:Prop):Bool:=@decide P (Classical.propDecidable P)
@[local simp] lemma bt{P:Prop}:bP P=true <->P:=@decide_eq_true_iff P (Classical.propDecidable P)
@[local simp] lemma bf{P:Prop}:bP P=false <->¬P:=@decide_eq_false_iff_not P (Classical.propDecidable P)
lemma sA{a b}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
lemma sD{p} [Decidable p]:(decide p=true)=p:=decide_eq_true_eq
lemma sQ{α} [BEq α] [LawfulBEq α] {a b:α}:(a==b)=true <->a=b:=beq_iff_eq
lemma sN{α} [BEq α] [LawfulBEq α] {a b:α}:(a != b)=true <->a≠b:=bne_iff_ne
lemma sB{a}:((!a)=true)=(a=false):=Bool.not_eq_true' a
lemma sC{a b c:Prop}:(a/\b)/\c <->a/\b/\c:=and_assoc
lemma sT{α}{a b:α}:(if True then a else b)=a:=ite_true a b
lemma sF{α}{a b:α}:(if False then a else b)=b:=ite_false a b
abbrev mo{a b:Nat} (h:a<b):=Nat.mod_eq_of_lt h
abbrev T{P Q:Prop} (h:P <->Q):=h.1
abbrev W{P Q:Prop} (h:P <->Q):=h.2
lemma zx{x}(h:x<10):(F x).1=x:=mo h
lemma yR{x y}(hx:x<10)(hy:y<10)(h:x≠y):F x≠F y:=λ q=>h (by rw[<-zx hx,<-zx hy,q])
lemma vZ(x:V):F x.1=x:=Fin.ext (mo x.2)
lemma Ab(e:Ei):J e.1=e:=Fin.ext (mo e.2)
lemma aM(n r:Nat):r&&&(2^n-1)<2^n:=by rw[Nat.and_two_pow_sub_one_eq_mod];exact Nat.mod_lt _ (Nat.two_pow_pos n)
lemma a1(r:Nat):r&&&1<2:=aM 1 r
lemma a4(r:Nat):r&&&15<16:=aM 4 r
lemma a6(r:Nat):r&&&63<64:=aM 6 r
lemma vD{s}(h:s<2):((1-s)==1)=!(s==1):=by rcases (by omega:s=0\/s=1) with rfl|rfl<;>rfl
section P3G
variable [GI]
abbrev kZ:=RP.kZ gV
abbrev yS:=RP.yS gV
abbrev xX:=RP.xX gV
abbrev qR:=RP.qR gV
abbrev Vn:=RP.kG gV
abbrev Vj:=RP.yN gV
abbrev Vk:=RP.w4 gV
abbrev Vm:=RP.zT gV
abbrev Vl:=RP.AX gV
abbrev zJ:=RP.zJ gV
abbrev xA:=RP.xA gV
abbrev zB:=RP.zB gV
abbrev zA:=RP.zA gV
abbrev wQ:=RP.wQ gV
abbrev BF:=RP.BF gV
abbrev zE:=RP.zE gV
abbrev zD:=RP.zD gV
abbrev zC:=RP.zC gV
abbrev wT:=RP.wT gV
abbrev ur:=RP.ur gV
abbrev wP:=RP.wP gV
abbrev AJ:=RP.AJ gV
abbrev mF{α p} [DecidablePred p] {s:Finset α} {a}:=@Finset.mem_filter α p _ s a
abbrev mU{α} [Fintype α]:=@Finset.mem_univ α _
abbrev mG{α β} [DecidableEq β] {f:α->β} {s a}:=@Finset.mem_image α β _ f s a
abbrev lR{n m}:=@List.mem_range n m
abbrev lF{α p} {l:List α} {a}:=@List.mem_filter α p l a
omit [GI] in lemma uB{n x}(h:x<n):∃u:Fin n,u.1=x:=⟨⟨x,h⟩,rfl⟩
lemma eN{e}(h:e<14):F (qG e)=qA (J e)/\F (kZ e)=qB (J e)/\qG e<10/\kZ e<10:=by obtain⟨u,rfl⟩:=uB h;simpa[Ab] using ED gV u
abbrev yU{e} (h:e<14):=(eN h).1
abbrev yT{e} (h:e<14):=(eN h).2.1
abbrev yH{e} (h:e<14):=(eN h).2.2.1
abbrev yG{e} (h:e<14):=(eN h).2.2.2
lemma Dw{s e}(d:s<2)(he:e<14):F (yS s e)=xQ (s==1) (J e):=by obtain⟨u,rfl⟩:=uB d;obtain⟨v,rfl⟩:=uB he;simpa[Ab] using CT gV u v
lemma Dx{s e}(he:e<14):yS s e<10:=by unfold yS RP.yS;split<;>[exact yH he;exact yG he]
lemma AZ{x y}(d:x<10)(hy:y<10):RP.qR gV x y=true <->ub (F x) (F y):=by obtain⟨u,rfl⟩:=uB d;obtain⟨v,rfl⟩:=uB hy;simpa[vZ] using C3 gV u v
omit [GI] in lemma BJ(k I){x}(d:x<10):kF k I x=ud k I (F x):=by unfold kF kJ ud;simp[mo d]
omit [GI] in lemma c5{k I x j}(h:j<kF k I x)(_:k<=3:=by omega):j<5:=by unfold kF at h;split at h<;>omega
omit [GI] in lemma DF{k I j}{z:V}(h:j<ud k I z)(_:k<=3:=by omega):j<5:=c5 (by rw[BJ k I z.2,vZ];exact h)
omit [GI] in lemma iB{I x}(d:x<10)(h:kJ I x=true):I.testBit (F x).1=true:=by rw[zx d];exact h
omit [GI] in lemma nB{I x}(d:x<10)(h:kJ I x=false):I.testBit (F x).1=false:=by rw[zx d];exact h
lemma Bn(x:V):(Vn x.1).map F=(List.finRange 10).filter (λ y=>(wW x).testBit y.1):=Bm gV x
lemma Dj{i n}(d:i<10)(h3:n<3)(hn:n<(Vn i).length):(Vn i).getD n 0<10/\ub (F i) (F ((Vn i).getD n 0))/\n<3:=by obtain⟨u,rfl⟩:=uB d;have k:=Cz gV u ⟨n,h3⟩ hn;exact⟨k.1,(vZ u).symm▸k.2,h3⟩
lemma B4{x y}(d:x<10)(hy:y<10)(f:ub (F x) (F y)):(Vk x y).1<14/\(Vk x y).2<2/\J (Vk x y).1=(uQ (F x) (F y)).1/\((Vk x y).2==1)=(uQ (F x) (F y)).2:=by obtain⟨u,rfl⟩:=uB d;obtain⟨v,rfl⟩:=uB hy;simpa[vZ] using CU gV u v (by simpa[vZ] using f)
lemma ER{a}(d:a<16):BA (kR (Vj a)):=by obtain⟨u,rfl⟩:=uB d;exact C2 gV u
lemma EQ{x a}(d:x<10)(f:a<16)(h:((Vj a)&&&xX x)≠0):∃v∈kR (Vj a),ub (F x) v:=by obtain⟨u,rfl⟩:=uB d;obtain⟨v,rfl⟩:=uB f;simpa[vZ] using C1 gV u v h
lemma Bl{x}(d:x<10):∀y∈Vn x,y<10:=by obtain⟨u,rfl⟩:=uB d;exact Bk gV u
lemma nF{x}(d:x<10)(p:Nat->Bool)(q:V->Bool)(hp:∀y<10,p y=q (F y)):((Vn x).filter p).map F=(List.finRange 10).filter (λ y=>(wW (F x)).testBit y.1&&q y):=by have f:=Bn (F x);simp only[Fin.val_ofNat,mo d] at f;rw[show (Vn x).filter p=(Vn x).filter (q ∘ F) from List.filter_congr λ y hy=>hp y (Bl d y hy),<-List.filter_map,f,List.filter_filter];exact List.filter_congr λ _ _=>Bool.and_comm _ _
lemma Em I {x}(hx:x<10):(Vm I x).map F=Az I (F x):=nF hx (kJ I) (λ y=>I.testBit y.1) λ y hy=>by simp[kJ,mo hy]
lemma EB I {x}(hx:x<10):(Vl I x).map F=Ac I (F x):=nF hx (λ y=>!kJ I y) (λ y=>!I.testBit y.1) λ y hy=>by simp[kJ,mo hy]
omit [GI] in lemma Dh{k m}(hk:k<=3)(d:m<1<<<k):((Finset.univ:Finset (Fin k)).filter (λ t=>m.testBit t.1)).card=yV m:=by have q:∀a:Fin 4,∀b:Fin 8,b.1<1<<<a.1->((Finset.univ:Finset (Fin a.1)).filter (λ t=>b.1.testBit t.1)).card=yV b.1:=(by decide +kernel);exact q ⟨k,by omega⟩ ⟨m,by interval_cases k<;>omega⟩ d
namespace EP
omit [GI] in lemma sL(a b:Nat):a+b-a=b:=Nat.add_sub_cancel_left a b
omit [GI] in lemma d1{a b m:Nat}(h:b<m:=by omega):(a*m+b)/m=a:=by rw[Nat.mul_comm,Nat.mul_add_div (by omega),Nat.div_eq_of_lt h,Nat.add_zero]
omit [GI] in lemma m1{a b m:Nat}(h:b<m:=by omega):(a*m+b) %m=b:=by rw[Nat.mul_comm,Nat.mul_add_mod,mo h]
abbrev C b (P Q:Nat->Prop) (i:Nat):=cond (i.blt b) (P i) (Q i)
omit [GI] in lemma cT{a b}{P Q:Nat->Prop}(h:a<b:=by omega):C b P Q a=P a:=by simp[C,Nat.blt_eq,h]
omit [GI] in lemma cF{a b}{P Q:Nat->Prop}(h:b<=a:=by omega):C b P Q a=Q a:=by simp[C,Nat.blt_eq,Nat.not_lt.2 h]
def s0 n (f:Nat->Prop) i:=f (i-n)
def s1 n u (f:Nat->Nat->Prop) i:=f ((i-n)/u) ((i-n) %u)
def s2 n u v (f:Nat->Nat->Nat->Prop) i:=f ((i-n)/v/u) ((i-n)/v %u) ((i-n) %v)
def s3 n u v w (f:Nat->Nat->Nat->Nat->Prop) i:=f ((i-n)/w/v/u) ((i-n)/w/v %u) ((i-n)/w %v) ((i-n) %w)
omit [GI] in lemma b0 a {n f}:s0 n f (n+a)=f a:=by rw[s0,sL]
omit [GI] in lemma b1 a b {n u f}(_:b<u:=by omega):s1 n u f (n+a*u+b)=f a b:=by rw[s1,Nat.add_assoc,sL,d1,m1]
omit [GI] in lemma b2 a b c {n u v f}(_:b<u/\c<v:=by omega):s2 n u v f (n+(a*u+b)*v+c)=f a b c:=by rw[s2,Nat.add_assoc,sL,d1,m1,d1,m1]
omit [GI] in lemma b3 a b c d {n u v w f}(_:b<u/\c<v/\d<w:=by omega):s3 n u v w f (n+((a*u+b)*v+c)*w+d)=f a b c d:=by rw[s3,Nat.add_assoc,sL,d1,m1,d1,m1,d1,m1]
omit [GI] in lemma l{i b}{P Q:Nat->Prop}{R}(h:P i=R)(_:i<b:=by omega):C b P Q i=R:=(cT (a:=i) (b:=b)).trans h
omit [GI] in lemma r{i b}{P Q:Nat->Prop}{R}(h:Q i=R)(_:b<=i:=by omega):C b P Q i=R:=(cF (a:=i) (b:=b)).trans h
abbrev U3{α} (t:LN) d (f:Ei->V->V->α):=let v:=zK t d;f (J v.1) (F v.2.1) (F v.2.2)
abbrev Uc{α} (t c:LN) (f:Ei->V->V->Ei->V->α) d:=let u:=ug c d;U3 t u.1 f (J u.2.1) (F u.2.2)
abbrev Um{α} (b:LN) a (f:Ei->Nat->α):=let u:=vE b a;f (J u.1) u.2.1
abbrev CV D {k} w (o:Os k):=C 1080 (C 550 (C 50 (λ i=>V1 D (F (i/5)) (i %5)) (s2 50 5 10 λ x j c=>uv D w (F x) j (F c))) (C 1050 (s2 550 5 10 λ x j c=>qK D w (F x) j (F c)) (s1 1050 10 λ t x=>Va D o t (F x)))) (C 1480 (C 1180 (s1 1080 10 λ x y=>zL D (F x) (F y)) (s2 1180 10 10 λ t x y=>Va D o t (F x)/\¬Va D o t (F y))) (C 1500 (s1 1480 10 λ t x=>∀v:V,x<=v.1->(Va D o t v <->Va D o (t+1) v)) (C 1510 (s0 1500 λ x=>xF D (F x)) (s2 1510 10 5 λ t x j=>wH D w o t (F x) j))))
abbrev DA D w e:=C 3636 (C 3340 (C 1940 (s2 1660 14 10 λ s a x=>es D e (s==1) (J a) (F x)) (s3 1940 14 10 5 λ s a x j=>ra D w e (s==1) (J a) (F x) j)) (C 3390 (s1 3340 5 λ x j=>CQ D w e (F x) j) (C 3440 (s1 3390 5 λ x j=>EA D w (F x) j) (s1 3440 14 λ a b=>e (J a)=e (J b))))) (C 4224 (C 3832 (s1 3636 14 λ a b=>e (J a)=Vg (e (J b))) (C 4028 (s1 3832 14 λ a b=>up e (J a) (J b)) (s1 4028 14 λ a b=>V4 e (J a) (J b)))) (C 4924 (s2 4224 10 5 λ a x j=>wB D w e (J a) (F x) j) (C 4938 (s0 4924 λ a=>Dq D e (J a)) (s2 4938 5 5 λ a u v=>Ba D w e (J a) u v))))
abbrev Dz D w e t:=C 7556 (C 6702 (C 5988 (s2 5288 10 5 λ a x j=>DG D w e (J a) (F x) j) (C 6688 (s2 5988 10 5 λ a x j=>BR D w e (J a) (F x) j) (s0 6688 λ a=>Da D (10+(e (J a)).1)))) (C 6716 (λ _=>False) (C 6856 (s1 6716 10 λ a z=>De D (10+(e (J a)).1) (F z)) (s2 6856 10 5 λ a z l=>yF D w e (J a) (F z) l)))) (C 7720 (λ _=>False) (C 7742 (λ _=>False) (C 7966 (s1 7742 14 λ d a=>U3 t d (bc D e) (J a)) (λ _=>False))))
abbrev Dy D w e t c (b:LN):=C 10334 (C 9118 (C 8798 (s2 7998 16 5 λ x a j=>V1 D (F x) j/\∀y∈kR (Vj a),¬uv D w (F x) j y) (s1 8798 5 λ d l=>Uc t c (wZ D w e) d l)) (C 10014 (s1 9118 14 λ d a=>Uc t c (wY D e) d (J a)) (s2 10014 10 5 λ a z l=>Um b a (uL D w e) (F z) l))) (C 13730 (C 11230 (λ _=>False) (s3 11230 5 10 5 λ x j y l=>V1 D (F x) j/\V1 D (F y) l/\w (F y) l=w (F x) j)) (C 16230 (s3 13730 5 10 5 λ x j y l=>V1 D (F x) j/\V1 D (F y) l/\w (F y) l=Vg (w (F x) j)) (s3 16230 10 3 5 λ a y n l=>let x:=(Vn a).getD n 0;BR D w e (J (Vk a x).1) (F x) l/\CQ D w e (F x) l/\¬uv D w (F x) l (F y)/\∀z:V,ub (F a) z->uv D w (F x) l z)))
def eP(D:Dag)(w:Ws)(e:Es)(t c b:LN){k}(o:Os k):Nat->Prop:=C 5288 (C 1660 (CV D w o) (DA D w e)) (C 7998 (Dz D w e t) (Dy D w e t c b))
lemma p0(D:Dag)(w:Ws)(e:Es)(t c b:LN){k}(o:Os k)(i:Nat){n P}(h:CV D w o n=P)(eq:i=n:=by rfl)(_:n<1660:=by omega):eP D w e t c b o i <->P:=by rw[eq,eP,cT,cT,h]
lemma p1(D:Dag)(w:Ws)(e:Es)(t c b:LN){k}(o:Os k)(i:Nat){n P}(h:DA D w e n=P)(eq:i=n:=by rfl)(_:1660<=n/\n<5288:=by omega):eP D w e t c b o i <->P:=by rw[eq,eP,cT,cF,h]
lemma p2(D:Dag)(w:Ws)(e:Es)(t c b:LN){k}(o:Os k)(i:Nat){n P}(h:Dz D w e t n=P)(eq:i=n:=by rfl)(_:5288<=n/\n<7998:=by omega):eP D w e t c b o i <->P:=by rw[eq,eP,cF,cT,h]
lemma p3(D:Dag)(w:Ws)(e:Es)(t c b:LN){k}(o:Os k)(i:Nat){n P}(h:Dy D w e t c b n=P)(eq:i=n:=by rfl)(_:7998<=n:=by omega):eP D w e t c b o i <->P:=by rw[eq,eP,cF,cF,h]
omit [GI] in lemma A6{P:Nat->Nat->Prop}(s:∀a b,P a b->P b a){x y}:P (min x y) (max x y) <->P x y:=by by_cases h:x<=y;{simp[Nat.min_eq_left h,Nat.max_eq_right h]};{simp only[Nat.min_eq_right (by omega:y<=x),Nat.max_eq_left (by omega:y<=x)];exact⟨s _ _,s _ _⟩}
end EP
noncomputable def AN(D:Dag)(w:Ws)(e:Es)(t c b:LN){k}(o:Os k)(i:Nat):Bool:=bP (EP.eP D w e t c b o i)
section Ev
open EP
variable {D:Dag} {w:Ws} {e:Es} {t c b:LN} {k:Nat} {o:Os k}
lemma v0{x j}(_:x<10/\j<5:=by constructor<;>first|assumption|omega):eP D w e t c b o (kL x j) <->V1 D (F x) j:=by rw[kL,eP,cT,cT,CV,cT,cT,cT,d1,m1]
abbrev v1{x j y} (_:x<10/\j<5/\y<10:=by refine⟨?_,?_,?_⟩<;>first|assumption|omega):=p0 D w e t c b o (kE x j y) (l (l (r (b2 x j y))))
abbrev v2{x j y} (_:x<10/\j<5/\y<10:=by refine⟨?_,?_,?_⟩<;>first|assumption|omega):=p0 D w e t c b o (kB x j y) (l (r (l (b2 x j y))))
abbrev v3{a x} (_:a<3/\x<10:=by omega):=p0 D w e t c b o (kV a x) (l (r (r (b1 a x))))
abbrev v4{x y} (_:x<10/\y<10:=by omega):=(p0 D w e t c b o (vN x y) (r (l (l (b1 (min x y) (max x y)))))).trans (A6 (P:=λ a b=>zL D (F a) (F b)) λ _ _ ⟨z,p,q⟩=>⟨z,q,p⟩)
abbrev v5{a x y} (_:a<3/\x<10/\y<10:=by omega):=p0 D w e t c b o (AE a x y) (r (l (r (b2 a x y))))
abbrev v6{a x} (_:a<2/\x<10:=by omega):=p0 D w e t c b o (BE a x) (r (r (l (b1 a x))))
abbrev v7{x} (_:x<10:=by first|assumption|omega):=p0 D w e t c b o (vY x) (r (r (r (l (b0 x)))))
abbrev v8{a x j} (_:a<3/\x<10/\j<5:=by omega):=p0 D w e t c b o (yP a x j) (r (r (r (r (b2 a x j)))))
abbrev v9{s a x} (_:s<2/\a<14/\x<10:=by refine⟨?_,?_,?_⟩<;>first|assumption|omega):=p1 D w e t c b o (kQ s a x) (l (l (l (b2 s a x))))
abbrev u0{s a x j} (_:s<2/\a<14/\x<10/\j<5:=by refine⟨?_,?_,?_,?_⟩<;>first|assumption|omega):=p1 D w e t c b o (uC s a x j) (l (l (r (b3 s a x j))))
abbrev u1{x j} (_:x<10/\j<5:=by constructor<;>first|assumption|omega):=p1 D w e t c b o (uW x j) (l (r (l (b1 x j))))
abbrev u2{x j} (_:x<10/\j<5:=by constructor<;>first|assumption|omega):=p1 D w e t c b o (xP x j) (l (r (r (l (b1 x j)))))
abbrev u3{a d} (_:a<14/\d<14:=by omega):=p1 D w e t c b o (zZ a d) (l (r (r (r (b1 a d)))))
abbrev u4{a d} (_:a<14/\d<14:=by omega):=p1 D w e t c b o (Aa a d) (r (l (l (b1 a d))))
abbrev u5{a d} (_:a<14/\d<14:=by omega):=(p1 D w e t c b o (uR a d) (r (l (r (l (b1 (min a d) (max a d))))))).trans (A6 (P:=λ a b=>up e (J a) (J b)) λ _ _=>Eq.symm)
abbrev u6{a d} (_:a<14/\d<14:=by constructor<;>first|assumption|omega):=p1 D w e t c b o (uF a d) (r (l (r (r (b1 a d)))))
abbrev u7{a x j} (_:a<14/\x<10/\j<5:=by refine⟨?_,?_,?_⟩<;>first|assumption|omega):=p1 D w e t c b o (uY a x j) (r (r (l (b2 a x j))))
abbrev u8{a} (_:a<14:=by first|assumption|omega):=p1 D w e t c b o (Dv a) (r (r (r (l (b0 a)))))
abbrev u9{a u v} (_:a<14/\u<5/\v<5:=by omega):=p1 D w e t c b o (zW a u v) (r (r (r (r (b2 a u v)))))
abbrev t0{a x j} (_:a<14/\x<10/\j<5:=by refine⟨?_,?_,?_⟩<;>first|assumption|omega):=p2 D w e t c b o (AH a x j) (l (l (l (b2 a x j))))
abbrev t1{a x j} (_:a<14/\x<10/\j<5:=by refine⟨?_,?_,?_⟩<;>first|assumption|omega):=p2 D w e t c b o (yQ a x j) (l (l (r (l (b2 a x j)))))
abbrev t2{a} (_:a<14:=by first|assumption|omega):=p2 D w e t c b o (AB a) (l (l (r (r (b0 a)))))
abbrev t4{a z} (_:a<14/\z<10:=by constructor<;>first|assumption|omega):=p2 D w e t c b o (xI a z) (l (r (r (l (b1 a z)))))
abbrev t5{a z l0} (_:a<14/\z<10/\l0<5:=by omega):=p2 D w e t c b o (zY a z l0) (l (r (r (r (b2 a z l0)))))
abbrev y2{d a} (_:d<16/\a<14:=by constructor<;>first|assumption|omega):=p2 D w e t c b o (AF d a) (r (r (r (l (b1 d a)))))
abbrev y4{x a j} (_:x<10/\a<16/\j<5:=by omega):=p3 D w e t c b o (AG x a j) (l (l (l (b2 x a j))))
abbrev y5{d l0} (_:d<64/\l0<5:=by constructor<;>first|assumption|omega):=p3 D w e t c b o (wO d l0) (l (l (r (b1 d l0))))
abbrev y6{d a} (_:d<64/\a<14:=by constructor<;>first|assumption|omega):=p3 D w e t c b o (vJ d a) (l (r (l (b1 d a))))
abbrev y7{a z l0} (_:a<6/\z<10/\l0<5:=by refine⟨?_,?_,?_⟩<;>first|assumption|omega):=p3 D w e t c b o (AC a z l0) (l (r (r (b2 a z l0))))
abbrev y9{x j y l0} (_:x<10/\j<5/\y<10/\l0<5:=by omega):=p3 D w e t c b o (zV x j y l0) (r (l (r (b3 x j y l0))))
abbrev x0{x j y l0} (_:x<10/\j<5/\y<10/\l0<5:=by omega):=p3 D w e t c b o (zX x j y l0) (r (r (l (b3 x j y l0))))
abbrev x1{a y n l0} (_:a<10/\y<10/\n<3/\l0<5:=by omega):=p3 D w e t c b o (AD a y n l0) (r (r (r (b3 a y n l0))))
abbrev Hp(P:Nat->Prop):=Hd (λ i=>bP (P i))
section Hc
variable {P:Nat->Prop}
omit [GI] in lemma R{a}(h:P a):Hp P [(a,true)]:=⟨_,.head _,bt.2 h⟩
omit [GI] in lemma j0{a}(h:¬P a):Hp P [(a,false)]:=⟨_,.head _,bf.2 h⟩
omit [GI] in lemma G{a c}(h:P a->Hp P c):Hp P ((a,false)::c):=(Classical.em (P a)).elim (λ q=>let ⟨l,hl,hy⟩:=h q;⟨l,.tail _ hl,hy⟩) (λ q=>⟨_,.head _,bf.2 q⟩)
omit [GI] in lemma jT{a c}(h:¬P a->Hp P c):Hp P ((a,true)::c):=(Classical.em (P a)).elim (λ q=>⟨_,.head _,bt.2 q⟩) (λ q=>let ⟨l,hl,hy⟩:=h q;⟨l,.tail _ hl,hy⟩)
abbrev B{a b} (h:P a->P b):=G λ q=>R (h q)
abbrev Z{a b} (h:P a->¬P b):=G λ q=>j0 (h q)
abbrev j3{a b c} (h:P a->P b->P c):=G λ p=>B (h p)
abbrev k3{a b c} (h:P a->P b->¬P c):=G λ p=>Z (h p)
abbrev AU{a b c} (h:P a->¬P b->Hp P c):=G λ p=>jT (h p)
abbrev CJ{a b c} (h:P a->P b->Hp P c):=G λ p=>G (h p)
abbrev Eg{a b c} (h:¬P a->¬P b->Hp P c):=jT λ p=>jT (h p)
abbrev yY{a b c d} (h:P a->P b->¬P c->Hp P d):=G λ p=>AU (h p)
omit [GI] in lemma cb{a b}{p q:Prop}(ha:P a <->p)(hb:P b <->q)(f:p->q):Hp P [(a,false),(b,true)]:=B λ h=>hb.2 (f (ha.1 h))
omit [GI] in lemma c3{a b c}{p q r:Prop}(ha:P a <->p)(hb:P b <->q)(hc:P c <->r)(f:p->q->r):Hp P [(a,false),(b,false),(c,true)]:=j3 λ h k=>hc.2 (f (ha.1 h) (hb.1 k))
omit [GI] in lemma jI{a b c}{p:Bool}(h:P a->(P b <->P c)):Hp P [(a,false),(b,p),(c,!p)]:=G λ q=>match p with|false=>G λ r=>R ((h q).1 r)|true=>jT λ r=>j0 λ s=>r ((h q).2 s)
omit [GI] in lemma jQ{a b c}{p:Bool}(h:(P a <->P b)->P c):Hp P [(a,p),(b,p),(c,true)]:=by cases p;{exact G λ a=>G λ b=>R (h ⟨λ _=>b,λ _=>a⟩)};{exact jT λ a=>jT λ b=>R (h ⟨λ x=>absurd x a,λ x=>absurd x b⟩)}
omit [GI] in lemma jL{c1 c2}:Hp P c1->Hp P (c1++c2)|⟨l,hl,hy⟩=>⟨l,List.mem_append_left _ hl,hy⟩
omit [GI] in lemma jR{c1 c2}:Hp P c2->Hp P (c1++c2)|⟨l,hl,hy⟩=>⟨l,List.mem_append_right _ hl,hy⟩
omit [GI] in lemma jG{n} {f:Nat->Nat}:(∃j<n,P (f j))->Hp P ((Vq n).map λ j=>(f j,true))
 | ⟨j,hj,q⟩=>⟨_,Vo.2 ⟨j,lR.2 hj,rfl⟩,bt.2 q⟩
omit [GI] in lemma Eh{n} {f g:Nat->Nat}:(∃j<n,P (f j)\/P (g j))->Hp P ((Vq n).flatMap λ j=>[(f j,true),(g j,true)])
 | ⟨j,hj,h⟩=>h.elim (λ p=>⟨(f j,true),List.mem_flatMap.2 ⟨j,lR.2 hj,by simp⟩,bt.2 p⟩) (λ p=>⟨(g j,true),List.mem_flatMap.2 ⟨j,lR.2 hj,by simp⟩,bt.2 p⟩)
end Hc
lemma jM{m x}(hk:k<=3)(hx:x<10)(h:∃i:Fin k,m.testBit i.1=true/\Va D o i.1 (F x)):Hd (AN D w e t c b o) (uE k m x):=by obtain⟨⟨i,d⟩,f,j⟩:=h;have q:=W (v3 (D:=D) (w:=w) (e:=e) (t:=t) (c:=c) (b:=b) (o:=o)) j;unfold uE;rcases (by omega:i=0\/i=1\/i=2) with rfl|rfl|rfl;{exact jL (jL (by simp[d,f];exact R q))};{exact jL (jR (by simp[d,f];exact R q))};{exact jR (by simp[d,f];exact R q)}
lemma jU{I eo x y}{f:Nat->Nat->Nat}(d:eo<14)(h:∃z:V,(z=qA (J eo)\/z=qB (J eo))/\z≠F x/\z≠F y/\∃l<ud k I z,eP D w e t c b o (f z.1 l)):Hd (AN D w e t c b o) (wV k I (qG eo) (kZ eo) x y λ z l=>(f z l,true)):=by obtain⟨z,n,m,j,l,hl,i⟩:=h;have p u (hu:u<10) (he:F u=z):Hd (AN D w e t c b o) (if u != x&&u != y then (Vq (kF k I u)).map λ l=>(f u l,true) else []):=by{have ha:u≠x:=λ q=>m (by rw[<-he,q]);have v:u≠y:=λ q=>j (by rw[<-he,q]);simp[ha,v];exact jG ⟨l,by rw[BJ k I hu,he];exact hl,by rw[<-he,zx hu] at i;exact i⟩};rcases n with rfl|rfl;{exact jL (p _ (yH d) (yU d))};{exact jR (p _ (yG d) (yT d))}
end Ev
def C4(D:Dag):Nat->Prop
 | 0=>True
 | 1=>vO 10 D=0
 | _=>False
def DH(_D:Dag) (_e:Es) {k} (_o:Os k):Nat->Prop
 | 0=>True
 | _=>False
omit [GI] in lemma Br{D I x}(q:kR I=Ve 10 D)(d:x<10)(h:kJ I x=true):F x∈Ve 10 D:=by rw[<-q];exact mF.2 ⟨mU _,iB d h⟩
omit [GI] in lemma C7(s:Bool)(p:Slot):Vb s (Vg p)=Vb (!s) p:=by rcases p with ⟨g,b⟩;cases s<;>cases b<;>rfl
omit [GI] in lemma BW(s:Bool)(p:Slot):(Vb s p).1=p.1:=by cases s<;>rfl
def uj(I x:Nat):LN:=Vm I x++(Vl I x).take 1
lemma xV I {x}(hx:x<10)(e:Es):V6 I e (F x)=(uj I x).map λ y=>V7 e (F x) (F y):=by dsimp only[V6,uj];rw[List.map_append,<-Em I hx,List.map_map];congr 1;have q:=EB I hx;cases h:Vl I x<;>rw[h] at q<;>rw[<-q]<;>rfl
lemma D1{I x}(d:x<10)(e:Es):(V6 I e (F x)).length=(Vm I x).length+(if (Vl I x).isEmpty then 0 else 1):=by rw[xV I d,Vp,uj,List.length_append];cases Vl I x<;>rfl
abbrev pR(D:Dag) (w:Ws) (e:Es) (x r y:Nat):=y<10/\ub (F x) (F y)/\V1 D (F x) r/\w (F x) r=V7 e (F x) (F y)
section Pin
variable {D:Dag} {k I x r:Nat} {w:Ws} {e:Es} {br:V->Nat} {o:Os k} (L:V0 D k I w e br o)
include L
lemma Dg(f:x<10)(h:kJ I x=false)(i:r<(uj I x).length):pR D w e x r (uj I x)[r]:=by have hp:r<(V6 I e (F x)).length:=by{rw[xV I f,Vp];exact i};have hn:=L.2.2.2.2.2.2.2.2.2.2 (F x) (by rw[nB f h];decide) r hp;have j:(uj I x)[r]∈Vn x:=(List.mem_append.1 (List.getElem_mem i)).elim (λ d=>(lF.1 d).1) (λ d=>(lF.1 (List.mem_of_mem_take d)).1);have m:F (uj I x)[r]∈(Vn x).map F:=Vo.2 ⟨_,j,rfl⟩;have h3:=Bn (F x);simp only[Fin.val_ofNat,mo f] at h3;rw[h3,lF] at m;refine⟨Bl f _ j,m.2,hn.1,hn.2.trans ?_⟩;simp only[xV I f,List.getElem_map]
lemma D2(h:x<10)(d:kJ I x=false)(f:r<(Vm I x).length):pR D w e x r ((Vm I x).getD r 0):=by have hl:r<(uj I x).length:=by{unfold uj;simp;omega};have i:(Vm I x).getD r 0=(uj I x)[r]:=by{rw[List.getD_eq_getElem _ _ f];simp[uj,List.getElem_append_left f]};simpa only[i] using Dg L h d hl
lemma D3(i:x<10)(f:kJ I x=false)(h:(Vl I x).isEmpty=false):pR D w e x (Vm I x).length ((Vl I x).getD 0 0):=by cases d:Vl I x with|nil=>{simp[d] at h}|cons y m=>{have hl:(Vm I x).length<(uj I x).length:=by{unfold uj;rw[d];simp};have j:(uj I x)[(Vm I x).length]=y:=(by simp[uj,d]);simpa only[j,List.getD_cons_zero] using Dg L i f hl}
end Pin
abbrev QT t d:=let v:=zK t d;v.1<14/\v.2.1<10/\v.2.2<10/\¬ub (F v.2.1) (F v.2.2)
lemma qT{t d}(h:zJ t d=true):QT t d:=by simp only[zJ,RP.zJ,sA,sD,sB,sC] at h;obtain⟨_,a,b,c,d⟩:=h;exact⟨a,b,c,λ q=>by rw[(AZ b c).2 q] at d;cases d⟩
lemma qC{t c d}(h:xA t c d=true):let u:=ug c d;u.1<16/\u.2.1<14/\u.2.2<10/\QT t u.1:=by simp only[xA,RP.xA,sA,sD,sC] at h;exact⟨a4 _,h.2.2.1,h.2.2.2,qT h.2.1⟩
omit [GI] in lemma qM{b a}(h:Af b a=true):a<6/\(vE b a).1<14/\(vE b a).2.1.testBit (vE b a).1=true:=by simp only[Af,sA,sD,sC] at h;exact⟨h.2.1,h.2.2.1,h.2.2.2⟩
section Sound
variable {D:Dag} {k I P N:Nat} {w:Ws} {e:Es} {br:V->Nat} {o:Os k} {U X Y:LN} (H:Vd 10 D) (A:uH 10 ub D) (K:k<=3) (Q:kR I=Ve 10 D) (L:V0 D k I w e br o) (M:C4 D P) (S:DH D e o N)
abbrev H0 D w e U X Y {k} (o:Os k):=Hd (AN D w e U X Y o)
lemma cN{x}(d:x<10){j}(f:j<ud k I (F x)):j<kF k I x:=by rw[BJ k I d];exact f
abbrev Lc(L:V0 D k I w e br o):=L.2.2.2.2.2.1
abbrev Li(L:V0 D k I w e br o):=L.2.2.2.2.2.2.2.1
abbrev Lw(L:V0 D k I w e br o):=L.2.2.2.2.2.2.2.2.1
abbrev Le(L:V0 D k I w e br o):=L.2.2.2.2.2.2.2.2.2.1
abbrev Lp(L:V0 D k I w e br o):=L.2.2.2.2.2.2.2.2.2.2
lemma A3{z l a}(h:qK D w (F z) l (qA (J a))\/qK D w (F z) l (qB (J a)))(hz:z<10:=by first|assumption|omega)(hl:l<5:=by first|assumption|omega)(ha:a<14:=by first|assumption|omega):H0 D w e U X Y o [(kB z l (qG a),true),(kB z l (kZ a),true)]:=jT λ n=>h.elim (λ j=>absurd ((v2 ⟨hz,hl,yH ha⟩).2 (by rw[yU ha];exact j)) n) (λ i=>R ((v2 ⟨hz,hl,yG ha⟩).2 (by rw[yT ha];exact i)))
variable {g r:Nat}
include H A K Q L M S
omit M S in lemma z0 (_:g<16)(q:zE k I g r=true):H0 D w e U X Y o (AI k I g r):=by interval_cases g<;>(simp only[AI,zE,RP.AI,RP.zE,sA,sD,sQ,sN,sB,sC] at q ⊢;first|exact nC q|(have q_:=q;repeat have ⟨_,q_⟩:=(q_:_/\_)));{apply G;intro i;have d:=(Dh K q.2.2.2.1).trans q.2.2.2.2;have ⟨t,h,f⟩:=DN H A L (F _) _ _ d (T v0 i);exact jM K q.1 ⟨t,(mF.1 h).2,f⟩};{exact c3 v3 v3 v4 DX};{have:=c5 q.2.2.2.2.2;apply yY;intro d m j;apply jT;intro i;rcases DQ H A L Q (yR q.1 q.2.2.1 q.2.2.2.1.symm) (nB q.1 q.2.1) q.2.2.2.2.1 (T v0 m) (T v4 d) with p|n|⟨t,h,f⟩;{exact absurd (W v1 p) j};{exact absurd (W v1 n) i};{exact jG ⟨t.1,t.2,W v5 ⟨h,f⟩⟩}};{have ⟨j,i,h,d⟩:=Ez H A L (F _) (Vj ((r>>>4)&&&15)) (ER q.2.1) (EQ q.1 q.2.1 q.2.2.2);have f:=cN q.1 i;exact jG ⟨j,f,(y4 ⟨q.1,q.2.1,(c5 f)⟩).2 ⟨h,d⟩⟩};{exact cb v3 v3 (Dk L q (F 9) (λ y d=>by have:=y.2;simp at d;omega))}
omit Q M S in lemma z1 (_:16<=g)(_:g<32)(q:zE k I g r=true):H0 D w e U X Y o (AI k I g r):=by interval_cases g<;>(simp only[AI,zE,RP.AI,RP.zE,sA,sD,sQ,sN,sB,sC] at q ⊢;first|exact nC q|(have q_:=q;repeat have ⟨_,q_⟩:=(q_:_/\_)));{exact jQ λ d=>W v6 λ v h=>by{have f:v=F 9:=Fin.ext (by have:=v.2;simp;omega);rw[f];exact (v3).symm.trans (d.trans (v3 ⟨(by omega),(by omega)⟩))}};{exact j3 λ d h=>W v3 (Dk L q.1 (F _) (λ y f=>T v6 d y (by rw[zx (by omega)] at f;omega)) (T v3 h))};{apply G;intro i;exact jQ λ d=>W v6 λ v j=>by{by_cases h:v.1=((r>>>3)&&&15);{have f:v=F ((r>>>3)&&&15):=Fin.ext (by rw[zx (by omega)];exact h);rw[f];exact (v3).symm.trans (d.trans (v3 ⟨(by omega),(by omega)⟩))};{exact T v6 i v (by omega)}}};{apply CJ;intro i j;have d:=(Dh K q.2.2.2.1).trans q.2.2.2.2;have ⟨t,h,f⟩:=Et H A L (F _) _ _ d (T v7 i) (T v0 j);exact jM K q.1 ⟨t,(mF.1 h).2,f⟩};{apply AU;intro d m;have ⟨j,p,f,i⟩:=DP H A L (T v3 d) (λ n=>m (W v7 n)) (wD ((r>>>3)&&&63)).2;have h:=cN q.2.1 p;exact⟨(yP (r&&&7) (wD ((r>>>3)&&&63)).1 j,true),Vo.2 ⟨j,lF.2 ⟨lR.2 h,by simp[f]⟩,rfl⟩,bt.2 ((v8 ⟨(by omega),q.2.1,(c5 h)⟩).2 i)⟩};{have:=c5 q.2.1;exact G λ _=>j3 λ f d=>W v7 (Dl H.1 L (T v1 f) (T v2 d))};{have u:=c5 q.2.1;apply yY;intro j f h;have ⟨l,p,i,m⟩:=DO H.1 L (T v1 f) (λ n=>h (W v2 n));have d:=cN q.2.2.1 p;exact jG ⟨l,d,(y9 ⟨q.1,u,q.2.2.1,(c5 d)⟩).2 ⟨T v0 j,i,m⟩⟩};{have u:=c5 q.2.1;apply yY;intro j d h;have ⟨l,p,i,n⟩:=D5 H.1 L (T v2 d) (λ m=>h (W v1 m));have f:=cN q.2.2.1 p;exact jG ⟨l,f,(x0 ⟨q.1,u,q.2.2.1,(c5 f)⟩).2 ⟨T v0 j,i,n⟩⟩}
omit S in lemma z2 (_:32<=g)(_:g<48)(q:zD k I P g r=true):H0 D w e U X Y o (zB k I g r):=by have hE:=Le L;interval_cases g<;>(simp only[zB,zD,RP.zB,RP.zD,sA,sD,sQ,sB,sC] at q ⊢;first|exact nC q|(have q_:=q;repeat have ⟨_,q_⟩:=(q_:_/\_)));{have ⟨h1,h2,h,z,h5,h6⟩:=q;have:=c5 h6;have f:(r&&&15)≠((r>>>4)&&&15):=λ p=>by{rw[p,z] at h2;cases h2};apply CJ;intro n m;exact Z λ j i=>by{have v:=V3 H A L Q (yR h1 h f) (iB h z) (T v2 j);have u:=V3 H A L Q (yR h1 h f) (iB h z) (T v2 i);have d:=congrArg Vg (v.trans u.symm);rw[Vh,Vh] at d;have a0:=Li L (F (r&&&15)) _ _ (T v0 n) (T v0 m) d;omega}};{have ⟨h1,n,h3,h4,_,h6,h3lt,h7⟩:=q;have a3:vO 10 D=0:=by{rw[h1] at M;exact M};have ⟨f,d,i⟩:=Dj n h3lt h7;have v:¬ub (F (r&&&15)) (F ((r>>>4)&&&15)):=λ ha=>by{rw[(AZ n h4).2 ha] at h6;cases h6};apply G;intro h;have ⟨l,hl,a2,z,u,m⟩:=Eo H A a3 L Q (iB n h3) v d (T v2 h);have j:=cN f hl;have a0:=(B4 n f d).2.2.1;exact jG ⟨l,j,(x1 ⟨n,h4,i,(c5 j)⟩).2 ⟨by rw[a0];exact a2,z,u,λ x2 p=>(m x2 p).1⟩⟩};{exact j3 λ f d=>W v7 (by{have ⟨j,i,h⟩:=Lw L (qA (J (r&&&15))) (e (J (r&&&15))) (by simpa[xQ,zF,Vb] using (hE false (J (r&&&15))).1);exact Dl H.1 L ⟨i,by rw[h];simpa[es,Vb] using T v9 f⟩ ⟨i,by rw[h];simpa[es,Vb,Vg] using T v9 d⟩})};{let b0:=(r&&&1)==1;let z:=J ((r>>>1)&&&15);let x0:=F ((r>>>5)&&&15);let p0:=Vb b0 (e z);have hs:(r&&&1)<2:=a1 _;apply AU;intro v u;have f:=(hE b0 z).1;have i:=(Vi.1 f).1;have h:x0∉Cc 10 D (10+p0.1):=λ n=>u (W v9 (by rw[vD hs];have d:=Cd H.1 i (vh H.1 f) (!p0.2) n;rw[show (p0.1,!p0.2)=Vb (!b0) (e z) by rw[Vc];rfl] at d;exact d));have ⟨j,hj,p⟩:=Lw L x0 _ (Vi.2 ⟨i,T v9 v,h⟩);have m:=cN q.2 (lt_of_lt_of_le hj (Lc L _));exact jG ⟨j,m,(u0 ⟨hs,q.1,q.2,(c5 m)⟩).2 ⟨hj,p⟩⟩};{have:(r&&&1)<2:=a1 _;have:=c5 q.2.2.2;exact Z λ f d=>by{have ⟨i,m⟩:=T u0 f;have ⟨h,j⟩:=T u0 d;have:=Li L (F _) _ _ i h (m.trans j.symm);omega}}
omit H A Q L M S in lemma z3 (_:48<=g)(_:g<64)(q:zD k I P g r=true):H0 D w e U X Y o (zB k I g r):=by interval_cases g<;>(simp only[zB,zD,RP.zB,RP.zD,sA,sD,sQ,sN,sB,sC] at q ⊢;first|exact nC q|(have q_:=q;repeat have ⟨_,q_⟩:=(q_:_/\_)));{have i:(r&&&1)<2:=a1 _;have:=c5 q.2.2.1;exact jI λ j=>by{have ⟨d,f⟩:=T u0 j;by_cases h:((r>>>15)&&&1)=1;{simp only[h,sT];refine (v2).trans (Iff.trans ?_ (v9).symm);simp only[qK,es,d,f,<-Vc,<-vD i,true_and]};{simp only[h,sF];refine (v1).trans (Iff.trans ?_ (v9).symm);simp only[uv,es,d,f,true_and]}}};{have:((r>>>12)&&&1)<2:=a1 _;have:=c5 q.2.1;have:=c5 q.2.2.2.2.2.1;exact j3 λ j i=>by{have ⟨f,_,h⟩:=T y9 j;have ⟨_,d⟩:=T u0 i;exact W u0 ⟨f,h.symm.trans d⟩}};{have j:((r>>>12)&&&1)<2:=a1 _;have:=c5 q.2.1;have:=c5 q.2.2.2.2.2.1;exact j3 λ n m=>by{have ⟨h,_,i⟩:=T x0 n;have ⟨_,f⟩:=T u0 m;have d:=congrArg Vg (i.symm.trans f);rw[Vh] at d;exact W u0 ⟨h,by rw[vD j,Vc];exact d⟩}};{apply AU;intro d f;rcases uS (T u5 d).symm with i|h;{exact absurd (W u3 i) f};{exact R (W u4 h)}};{have:((r>>>14)&&&1)<2:=a1 _;have:((r>>>15)&&&1)<2:=a1 _;have:=c5 q.2.2.2;exact j3 λ j i=>by{have d:=(T u0 j).2.symm.trans (T u0 i).2;have h:((r>>>14)&&&1)=0\/((r>>>14)&&&1)=1:=(by omega);have f:((r>>>15)&&&1)=0\/((r>>>15)&&&1)=1:=(by omega);rcases h with h|h<;>rcases f with f|f<;>simp only[h,f] at d ⊢;{exact W u3 (vg false d)};{exact W u4 (by simpa[Vb,Vg] using d)};{exact W u4 (by change Vb true _=Vb false _ at d;rw[A9,AO] at d;have h'':=congrArg Vg d;rwa[Vh] at h'')};{exact W u3 (vg true d)}}}
omit H A Q L M S in lemma z4 (_:64<=g)(_:g<80)(q:zC k I P g r=true):H0 D w e U X Y o (zA k I P g r):=by interval_cases g<;>(simp only[zA,zC,RP.zA,RP.zC,sA,sD,sN,sC] at q ⊢;first|exact nC q|(have q_:=q;repeat have ⟨_,q_⟩:=(q_:_/\_)));{apply Eg;intro d f;have a:(e (J _)).1≠(e (J _)).1:=λ i=>d (W u5 i);have b:¬(e (J _)).1<(e (J _)).1:=λ h=>f (W u6 h);exact R (W u6 (by unfold V4;omega))};{exact c3 u6 u6 u6 Nat.lt_trans};{have:((r>>>10)&&&1)<2:=a1 _;have:=c5 q.2.2.1;exact j3 λ i f=>W u6 (by have h:=(T u7 i).2;have d:=congrArg Prod.fst (T u0 f).2;rw[BW] at d;unfold V4;omega)}
omit Q S in lemma z5 (_:80<=g)(_:g<96)(q:zC k I P g r=true):H0 D w e U X Y o (zA k I P g r):=by have hE:=Le L;interval_cases g<;>(simp only[zA,zC,RP.zA,RP.zC,sA,sD,sN,sC] at q ⊢;first|exact nC q|(have q_:=q;repeat have ⟨_,q_⟩:=(q_:_/\_)));{apply G;intro h;have ⟨j,p,i,n,m⟩:=Er H.1 L (T u8 h);have f:j<kF k I (qG (r&&&15)):=by{rw[BJ k I (yH q),yU q];exact p};have d:i<kF k I (kZ (r&&&15)):=by{rw[BJ k I (yG q),yT q];exact n};exact⟨(zW (r&&&15) j i,true),vM.2 ⟨j,lR.2 f,Vo.2 ⟨i,lR.2 d,rfl⟩⟩,bt.2 ((u9 ⟨q,(c5 f),(c5 d)⟩).2 m)⟩};{apply jT;intro f;rcases P with _|_|_|_;{omega};{rcases Dc H A M hE (J _) with d|⟨z,h⟩;{exact absurd (W t2 d) f};{exact jG ⟨z.1,z.2,W t4 (by rw[vZ];exact h)⟩}};{exact M.elim};{exact M.elim}};{exact c3 u5 t2 t2 Ea};{exact c3 u5 t4 t4 Eb};{have:=c5 q.2.2.2;exact G λ d=>A3 (T t5 d).2};{apply AU;intro j f;have ⟨l,m,h⟩:=DY H A L (T t4 j) (λ i=>f (W u8 i));have d:=cN q.2.2 m;exact jG ⟨l,d,(t5 ⟨q.2.1,q.2.2,(c5 d)⟩).2 h⟩}
omit Q M S in lemma z6 (_:96<=g)(_:g<101)(q:wT k I P N U X Y g r=true):H0 D w e U X Y o (wQ k I U X Y g r):=by have hE:=Le L;have:=a4 r;interval_cases g<;>(simp only[wQ,wT,RP.wQ,RP.wT,sA,sD,sQ,sC] at q ⊢;first|exact nC q|(have q_:=q;repeat have ⟨_,q_⟩:=(q_:_/\_)));{have ⟨j,n,m,i⟩:=qT q.2;exact j3 λ h f=>W y2 (EO H A hE i (by{by_cases d:((r>>>4)&&&1)=1;{simp only[d,sT] at h f;exact Or.inr ⟨T (v9 (s:=0)) h,T (v9 (s:=1)) f⟩};{simp only[d,sF] at h f;exact Or.inl ⟨T (v9 (s:=0)) h,T (v9 (s:=1)) f⟩}}))};{have ⟨n,_,_,m⟩:=qT q.2.1;apply yY;intro p i j;rcases EM H A L m (T y2 p) (T t2 i) with hs|⟨z,h,f,d,l,v,u⟩;{exact absurd (W u8 hs) j};{exact jU n ⟨z,h,f,d,l,v,(t1 ⟨q.2.2,z.2,(DF v)⟩).2 (by rw[vZ];exact u)⟩}}
omit Q M S in lemma z7 (_:101<=g)(_:g<108)(q:wT k I P N U X Y g r=true):H0 D w e U X Y o (wQ k I U X Y g r):=by have:=a6 r;interval_cases g<;>(simp only[wQ,wT,RP.wQ,RP.wT,sA,sD,sN,sC] at q ⊢;first|exact nC q|(have q_:=q;repeat have ⟨_,q_⟩:=(q_:_/\_)));{have ⟨b8,h,j,a9,_,_,a3⟩:=qC q.2;apply CJ;intro b6 a2;rcases EN H A L a3 (T y2 b6) (T t4 a2) with hs|⟨z,a0,v,u,l,p,b7⟩|⟨b5,b4,a7⟩|⟨l,p,a8⟩|⟨n,a5,f⟩;{exact jL (jL (jL (jR (R (W u8 hs)))))};{exact jL (jL (jL (jL (jU a9 ⟨z,a0,v,u,l,p,(t1 ⟨h,z.2,(DF p)⟩).2 (by rw[vZ];exact b7)⟩))))};{apply jL;apply jL;apply jR;split_ifs with i;{exact R (W v7 a7)};{exact absurd ⟨λ m=>b5 (by rw[m]),λ m=>b4 (by rw[m])⟩ i}};{have d:=cN j p;have:=c5 d;exact jL (jR (Eh ⟨l,d,a8.imp (y5 ⟨(a6 r),(c5 d)⟩).2 (t0 ⟨h,j,(c5 d)⟩).2⟩))};{have hne':n.1≠(ug X (r&&&63)).2.1:=λ m=>a5 (by rw[<-Ab n,m]);exact jR ⟨(vJ (r&&&63) n.1,true),Vo.2 ⟨n.1,lF.2 ⟨lR.2 n.2,by simp[hne']⟩,rfl⟩,bt.2 (W y6 (by rw[Ab];exact f))⟩}};{have ⟨_,_,i,_,_,_,_⟩:=qC q.2.1;apply AU;intro h j;rcases (T y6 h).2.1 with f|d;{exact absurd (W (v9 (s:=0)) f) j};{exact R (W (v9 (s:=1)) d)}}
omit Q S in lemma z8 (_:108<=g)(_:g<115)(q:wT k I P N U X Y g r=true):H0 D w e U X Y o (wQ k I U X Y g r):=by interval_cases g<;>(simp only[wQ,wT,RP.wQ,RP.wT,sA,sD,sQ,sC] at q ⊢;try exact nC q);{have ⟨m1,hm⟩:=q;subst m1;have ⟨a6,h9,hb⟩:=qM hm;by_contra h0;have hs:¬Dq D e (J (vE Y (r&&&7)).1):=λ hs=>h0 ⟨_,wK,bt.2 (W (u8 h9) hs)⟩;have h1:∀e0:Ei,(vE Y (r&&&7)).2.1.testBit e0.1=true->¬Da D (10+(e e0).1):=λ e0 he0 hs=>h0 ⟨(AB e0.1,true),vA _ (Dn _ (vM.2 ⟨e0.1,lF.2 ⟨lR.2 e0.2,he0⟩,wK⟩)),bt.2 (W (t2 e0.2) (by rwa[Ab]))⟩;have h2:∀e0:Ei,(vE Y (r&&&7)).2.1.testBit e0.1=true->∀z:V,(vE Y (r&&&7)).2.2.testBit z.1=false->¬De D (10+(e e0).1) z:=λ e0 he0 z hz hp=>h0 ⟨(xI e0.1 z.1,true),vA _ (Dn _ (vM.2 ⟨e0.1,lF.2 ⟨lR.2 e0.2,he0⟩,vA _ (Vo.2 ⟨z.1,lF.2 ⟨lR.2 z.2,by simp[hz]⟩,rfl⟩)⟩)),bt.2 (W (t4 ⟨e0.2,z.2⟩) (by rwa[Ab,vZ]))⟩;have h3:∀z:V,(vE Y (r&&&7)).2.2.testBit z.1=true->∀l<ud k I z,¬CQ D w e z l:=λ z hz l hl hf=>by{have lN:l<kF k I z.1:=cN z.2 (by rwa[vZ]);exact h0 ⟨(uW z.1 l,true),vA _ (CF _ (vM.2 ⟨z.1,lF.2 ⟨lR.2 z.2,hz⟩,vM.2 ⟨l,lR.2 lN,wK⟩⟩)),bt.2 (W (u1 ⟨z.2,c5 lN⟩) (by rwa[vZ]))⟩};have h4:∀z:V,(vE Y (r&&&7)).2.2.testBit z.1=true->∀l<ud k I z,∀y:V,(vE Y (r&&&7)).2.2.testBit y.1=true->¬qK D w z l y:=λ z hz l hl y hy ho=>by{have lN:l<kF k I z.1:=cN z.2 (by rwa[vZ]);exact h0 ⟨(kB z.1 l y.1,true),vA _ (CF _ (vM.2 ⟨z.1,lF.2 ⟨lR.2 z.2,hz⟩,vM.2 ⟨l,lR.2 lN,vA _ (vA _ (Vo.2 ⟨y.1,lF.2 ⟨lR.2 y.2,hy⟩,rfl⟩))⟩⟩)),bt.2 (W (v2 ⟨z.2,c5 lN,y.2⟩) (by rwa[vZ,vZ]))⟩};have h5:∀z:V,(vE Y (r&&&7)).2.2.testBit z.1=true->∀l<ud k I z,¬uL D w e (J (vE Y (r&&&7)).1) (vE Y (r&&&7)).2.1 z l:=λ z hz l hl hm=>by{have lN:l<kF k I z.1:=cN z.2 (by rwa[vZ]);exact h0 ⟨(AC (r&&&7) z.1 l,true),vA _ (CF _ (vM.2 ⟨z.1,lF.2 ⟨lR.2 z.2,hz⟩,vM.2 ⟨l,lR.2 lN,vA _ wK⟩⟩)),bt.2 (W (y7 ⟨a6,z.2,c5 lN⟩) (by rwa[vZ]))⟩};exact Ec H A M L (by rwa[Fin.val_ofNat,mo h9]) hs h1 h2 h3 h4 h5};{have ⟨_,hm,hz,hl⟩:=q;have ⟨a6,_,_⟩:=qM hm;have l5:=c5 hl;apply G;intro hm;obtain⟨_,e',he',s,hra⟩:=T (y7 ⟨a6,hz,l5⟩) hm;cases s;{exact⟨(uC 0 e'.1 (wD ((r>>>3)&&&63)).1 (wD ((r>>>3)&&&63)).2,true),vM.2 ⟨e'.1,lF.2 ⟨lR.2 e'.2,he'⟩,by simp⟩,bt.2 (W (u0 ⟨by omega,e'.2,hz,l5⟩) (by simpa[Ab] using hra))⟩};{exact⟨(uC 1 e'.1 (wD ((r>>>3)&&&63)).1 (wD ((r>>>3)&&&63)).2,true),vM.2 ⟨e'.1,lF.2 ⟨lR.2 e'.2,he'⟩,by simp⟩,bt.2 (W (u0 ⟨by omega,e'.2,hz,l5⟩) (by simpa[Ab] using hra))⟩}}
omit Q M S in lemma za (_:115<=g)(_:g<128)(q:wT k I P N U X Y g r=true):H0 D w e U X Y o (wQ k I U X Y g r):=by interval_cases g<;>(simp only[wQ,wT,RP.wQ,RP.wT,sA,sD,sQ,sB,sC] at q ⊢;first|exact nC q|(have q_:=q;repeat have ⟨_,q_⟩:=(q_:_/\_)));{apply G;intro i;rcases EK H A L (T v4 i) with ⟨j,n,d⟩|⟨l,m,d⟩;{have h:=cN (by omega) n;exact jL (jG ⟨j,h,(v1 ⟨(by omega),(c5 h),q.2.1⟩).2 d⟩)};{have f:=cN q.2.1 m;exact jR (jG ⟨l,f,(v1 ⟨q.2.1,(c5 f),(by omega)⟩).2 d⟩)}};{have ⟨hx,hni,hp,hy1,hy2,hjc⟩:=q;have j5:=c5 hjc;have ht1:(if ((r>>>4)&&&3)=2 then 1 else 0)<3:=(by split_ifs<;>omega);have ht2:(if ((r>>>4)&&&3)=0 then 1 else 2)<3:=(by split_ifs<;>omega);exact jT λ hm=>G λ c1=>G λ c2=>G λ h1=>jT λ hn2=>G λ h2=>jT λ hn1=>G λ hj=>jT λ hr1=>jT λ hr2=>by{have h5:=DW H A L (T v3 c1) (T v3 c2) (T v3 h1) (λ u=>hn2 (W v3 u)) (T v3 h2) (λ u=>hn1 (W v3 u)) (λ u=>hm (W v7 u)) (T v0 hj) (λ u=>hr1 (W v8 u)) (λ u=>hr2 (W v8 u));split_ifs with hk;{exact R (W v0 (by show 4<fF D (F (r&&&15));omega))};{have hc:=L.2.2.2.2.2.1 (F (r&&&15));unfold ud at hc;rw[zx hx] at hc;dsimp only[R1.B,kJ] at hni;rw[hni] at hc;simp only[Bool.false_eq_true,ite_false] at hc;omega}}}
omit S in lemma zS(c:Nat)(q:AJ k I P N U X Y c=true):H0 D w e U X Y o (wP k I P U X Y c):=by unfold wP RP.wP RP.BF;unfold AJ RP.AJ RP.ur at q;dsimp only at q ⊢;simp only[RP.bR,RP.vo,RP.BX,Nat.blt_eq] at q;have d:c&&&127<128:=aM 7 c;generalize c&&&127=g at d q ⊢;split_ifs at q ⊢ with a b e;{exact if f:g<16 then z0 H A K Q L f q else z1 H A K L (by omega) b q};{exact if f:g<48 then z2 H A K Q L M (by omega) f q else z3 K (by omega) a q};{exact if f:g<80 then z4 K (by omega) f q else z5 H A K L M (by omega) e q};{exact if f:g<101 then z6 H A K L (by omega) f q else if f:g<108 then z7 H A K L (by omega) f q else if f:g<115 then z8 H A K L M (by omega) f q else za H A K L (by omega) d q}
omit [GI] H A K Q L M S in lemma xL {p q:Prop}(h:p↔q):bP p=bP q:=by simp only[bP];congr 1;exact propext h
omit M S in lemma vT:OK gV k I P U X Y (AN D w e U X Y o):=by have hE:=Le L;refine⟨K,(λ a ha=>bt.2 (W (v0 ⟨ha,by omega⟩) (CG H.1 A (F a)))),(λ a j ha hj h=>by have:=c5 hj;exact bt.2 (W v1 (DL L (T v0 (bt.1 h))))),(λ a j ha hj h=>by have:=c5 hj;exact bt.2 (W v0 (Nat.lt_of_succ_lt (T v0 (bt.1 h))))),(λ a j y ha hj hy h=>by have:=c5 hj;exact bt.2 (W v0 (Ed (T v1 (bt.1 h))))),(λ a j y ha hj hy h=>by have:=c5 hj;exact bt.2 (W v4 (Ee L (T v1 (bt.1 h))))),(λ a t0 ha hi ht=>bf.2 λ h=>En L Q (iB ha hi) (T v3 h)),(λ a y hay hy hi=>bf.2 λ h=>hi.elim (λ ha=>DE H.1 A (Br Q (by omega) ha) (yR (by omega) hy (by omega)) (T v4 h)) (λ hiy=>DE H.1 A (Br Q hy hiy) (yR hy (by omega) (by omega)) (let ⟨z,p,q⟩:=T v4 h;⟨z,q,p⟩))),(λ i y z hi hii hyz hz hiy hiz=>bt.2 (W v4 (ES H A (Br Q hi hii) ((AZ hi (by omega)).1 hiy) ((AZ hi hz).1 hiz)))),(λ t0 a y ht ha hy _ h=>by have hd:=T v5 (bt.1 h);exact⟨bt.2 (W v3 hd.1),bf.2 λ q=>hd.2 (T v3 q)⟩),(λ a c0 j ha hc hj h=>by have:=c5 hj;have hv:=T y4 (bt.1 h);exact⟨bt.2 (W v0 hv.1),fun y hy htb=>bf.2 λ q=>hv.2 (F y) (mF.2 ⟨mU _,by rw[zx hy];exact htb⟩) (T v1 q)⟩),(λ a ha hi=>bf.2 λ h=>BB H A (Br Q ha hi) (T v7 h)),(λ a ha _ h=>bf.2 λ q=>Ep H A L (F a) (T v7 (bt.1 h)) (T v0 q)),(λ t0 a j ht ha _ hj h=>by have:=c5 hj;have hr:=T v8 (bt.1 h);exact⟨bt.2 (W v0 hr.1),fun y hy hr'=>bt.2 (W v1 (hr.2 (F y) (T v3 (bt.1 hr'))))⟩),(λ a j ha hj=>by have:=c5 hj;exact bf.2 λ h=>Di H.1 L (F a) j (T v2 h)),(λ a j y ha hj hy h=>by have:=c5 hj;exact bt.2 (W v0 (T v2 (bt.1 h)).1)),(λ a j y ha hj hy hiy hne h=>by have j5:=c5 hj;have ho:=T v2 (bt.1 h);refine⟨bf.2 λ hf=>Ek H A L Q (yR ha hy hne) (iB hy hiy) ho (T u1 hf),fun d hd hdy=>bf.2 λ h2=>by have hi:=Cg uN H.1 A (Br Q hy hiy) ho.2;have h2':=(T v2 h2).2;rw[hi,Finset.mem_singleton] at h2';exact yR hd hy hdy h2',fun d hd=>xL (by have hbar:=V3 H A L Q (yR ha hy hne) (iB hy hiy) ho;have hd':=congrArg Vg hbar.symm;rw[Vh] at hd';have hl0:=CG H.1 A (F y);refine (v1 ⟨ha,j5,hd⟩).trans (Iff.trans ?_ (v2 ⟨hy,by omega,hd⟩).symm);simp only[uv,qK,ho.1,hl0,hd',true_and])⟩),(λ a y ha hi hy=>⟨fun had=>bt.2 (W v2 ⟨CG H.1 A (F a),(B2 H A L Q (iB ha hi)).2 (F y) ((AZ ha hy).1 had)⟩),fun hiy hne=>bf.2 λ h=>El H A L Q (iB ha hi) (iB hy hiy) (yR ha hy hne) (T v2 h)⟩),(λ s e hs he=>⟨bt.2 ((v9 ⟨hs,he,Dx he⟩).2 (by rw[Dw hs he];exact (Vi.1 (hE _ (J e)).1).2.1)),bf.2 λ h=>by have h':=(v9 ⟨hs,he,Dx he⟩).1 h;rw[Dw (by omega) he,vD hs] at h';exact (hE _ (J e)).2 h'⟩),(λ s e a j hs he ha hj h=>by have j5:=c5 hj;have hra:=T (u0 ⟨hs,he,ha,j5⟩) (bt.1 h);refine⟨bt.2 (W v0 hra.1),bt.2 (W (v9 ⟨hs,he,ha⟩) (by rw[es,<-hra.2];exact (Vi.1 (L.2.2.2.2.2.2.1 _ _)).2.1)),bf.2 (λ q=>by have i:=T (v9 ⟨by omega,he,ha⟩) q;rw[vD hs,es,Vc,<-hra.2] at i;exact Di H.1 L (F a) j ⟨hra.1,i⟩),bf.2 (λ hf=>(T u1 hf).2 (J e) _ hra.2),bf.2 (λ haf=>by have h1:=(T u7 haf).2;have h2:=congrArg Prod.fst hra.2;rw[BW] at h2;omega),fun y hy=>xL ((v1 ⟨ha,j5,hy⟩).trans (Iff.trans (by simp only[uv,es,hra.1,hra.2,true_and]) (v9 ⟨hs,he,hy⟩).symm)),fun y hy=>xL ((v2 ⟨ha,j5,hy⟩).trans (Iff.trans (by simp only[qK,es,hra.1,hra.2,<-Vc,<-vD hs,true_and]) (v9 (s:=1-s) ⟨by omega,he,hy⟩).symm))⟩),(λ a ha hni=>⟨fun h0 hh hhc=>by have:=c5 hhc;have d:h0<(V6 I e (F a)).length:=(by rw[D1 ha];exact hh);exact bt.2 (W v0 (Lp L (F a) (by rw[nB ha hni];decide) h0 d).1),fun h0 hh hhc=>by have:=c5 hhc;have ⟨hy,had,hl,hw⟩:=D2 L ha hni hh;have ⟨pe,ps,hj,hi⟩:=B4 ha hy had;exact⟨bt.2 (W v2 ⟨hl,by rw[hw];exact (Vi.1 (Bb hE had).2).2.1⟩),bt.2 (W (u0 ⟨ps,pe,ha,this⟩) ⟨hl,by rw[hw,V7,hj,hi]⟩)⟩,fun hne hhc=>by have:=c5 hhc;have ⟨hy,had,hl,hw⟩:=D3 L ha hni hne;have ⟨pe,ps,hj,hi⟩:=B4 ha hy had;exact bt.2 (W (u0 ⟨ps,pe,ha,this⟩) ⟨hl,by rw[hw,V7,hj,hi]⟩)⟩),(λ a j ha hj=>by have:=c5 hj;exact⟨fun h=>bt.2 (W v0 (T u1 (bt.1 h)).1),fun h=>by have he:=T u2 (bt.1 h);exact⟨bt.2 (W v0 he.1),fun y hy=>bf.2 λ ho=>by have d:=(T v2 ho).2;rw[he.2] at d;exact Finset.notMem_empty _ d⟩⟩),(λ b a hba ha=>⟨fun h=>by have hg:=T u3 (bt.1 h);exact⟨bt.2 (W u5 (congrArg Prod.fst hg)),fun y hy=>xL ((v9 (s:=0) ⟨by omega,by omega,hy⟩).trans (by unfold es;rw[hg];exact (v9 (s:=0) ⟨by omega,ha,hy⟩).symm)),fun y hy=>xL ((v9 (s:=1) ⟨by omega,by omega,hy⟩).trans (by unfold es;rw[hg];exact (v9 (s:=1) ⟨by omega,ha,hy⟩).symm))⟩,fun h=>by have hg:=T u4 (bt.1 h);exact⟨bt.2 (W u5 (by unfold up;rw[hg];rfl)),fun y hy=>xL ((v9 (s:=0) ⟨by omega,by omega,hy⟩).trans (by unfold es;rw[hg,C7];exact (v9 (s:=1) ⟨by omega,ha,hy⟩).symm)),fun y hy=>xL ((v9 (s:=1) ⟨by omega,by omega,hy⟩).trans (by unfold es;rw[hg,C7];exact (v9 (s:=0) ⟨by omega,ha,hy⟩).symm))⟩⟩),(λ b a hb ha hne=>⟨fun h=>bf.2 λ hlt=>by have h1:=T u5 (bt.1 h);have h2:=T u6 hlt;unfold up at h1;unfold V4 at h2;omega,fun h=>by have h1:=T u6 (bt.1 h);exact⟨bf.2 λ h2=>by have h2':=T u6 h2;unfold V4 at h1 h2';omega,bf.2 λ h2=>by have h2':=T u5 h2;unfold up at h2';unfold V4 at h1;omega⟩⟩),(λ e a j he ha hj=>by have:=c5 hj;exact⟨fun h=>by have ha':=T u7 (bt.1 h);exact⟨bt.2 (W v0 ha'.1),bf.2 λ hr=>by have d:=congrArg Prod.fst (T (u0 ⟨by omega,he,ha,this⟩) hr).2;rw[BW] at d;have:=ha'.2;omega,bf.2 λ hr=>by have d:=congrArg Prod.fst (T (u0 ⟨by omega,he,ha,this⟩) hr).2;rw[BW] at d;have:=ha'.2;omega⟩,fun h=>by have hf:=T t0 (bt.1 h);exact⟨bt.2 (W u7 hf.1),bt.2 (W u1 hf.2)⟩,fun h=>by have he':=T t1 (bt.1 h);exact⟨bt.2 (W u7 he'.1),bt.2 (W u2 he'.2)⟩⟩),(λ e b a he hb ha h=>by have b5:=c5 hb;have a5:=c5 ha;have hs:=T u9 (bt.1 h);exact⟨bt.2 ((v0 ⟨yH he,b5⟩).2 (by rw[yU he];exact hs.1)),bt.2 ((v0 ⟨yG he,a5⟩).2 (by rw[yT he];exact hs.2.1)),bf.2 λ hr=>D7 hs (by rw[<-yU he];exact (u0 ⟨by omega,he,yH he,b5⟩).1 hr),bf.2 λ hr=>D6 hs (by rw[<-yT he];exact (u0 ⟨by omega,he,yG he,a5⟩).1 hr),fun y hy=>xL ((v1 ⟨yH he,b5,hy⟩).trans (by rw[yU he,(C9 hs (F y)).2,<-yT he];exact (v2 ⟨yG he,a5,hy⟩).symm)),fun y hy=>xL ((v1 ⟨yG he,a5,hy⟩).trans (by rw[yT he,(C9 hs (F y)).1,<-yU he];exact (v2 ⟨yH he,b5,hy⟩).symm))⟩),(λ _=>⟨fun e z z2 he hz hz2 hne h=>bf.2 λ h2=>yR hz hz2 hne (DZ H.1 (T t4 (bt.1 h)) (T t4 h2)),fun e z l0 he hz hl h=>by have l5:=c5 hl;have hh:=T t5 (bt.1 h);exact⟨bt.2 (W u7 hh.1),hh.2.elim (λ h0=>Or.inl (bt.2 ((v2 ⟨hz,l5,yH he⟩).2 (by rw[yU he];exact h0)))) (λ h1=>Or.inr (bt.2 ((v2 ⟨hz,l5,yG he⟩).2 (by rw[yT he];exact h1))))⟩⟩),(λ _ u hu hvc=>by have ⟨u1',he1,hx2,r1,r2,r3,_⟩:=qC hvc;exact⟨fun l0 hl h=>by have l5:=c5 hl;have hf:=T (y5 ⟨hu,l5⟩) (bt.1 h);exact⟨bt.2 (W (u7 ⟨he1,hx2,l5⟩) hf.1),bf.2 λ ho=>hf.2.1 (T (v2 ⟨hx2,l5,r2⟩) ho),bf.2 λ ho=>hf.2.2.1 (T (v2 ⟨hx2,l5,r3⟩) ho),hf.2.2.2.elim (λ h0=>Or.inl (bt.2 ((v2 ⟨hx2,l5,yH r1⟩).2 (by rw[yU r1];exact h0)))) (λ h1=>Or.inr (bt.2 ((v2 ⟨hx2,l5,yG r1⟩).2 (by rw[yT r1];exact h1))))⟩,fun e2 he2 _ h=>by have hs:=T (y6 ⟨hu,he2⟩) (bt.1 h);exact⟨bt.2 (W (u6 ⟨he1,he2⟩) hs.1),bt.2 (W (y2 ⟨u1',he2⟩) hs.2.2),hs.2.1.elim (λ h0=>Or.inl (bt.2 (W (v9 ⟨by omega,he2,hx2⟩) h0))) (λ h1=>Or.inr (bt.2 (W (v9 ⟨by omega,he2,hx2⟩) h1)))⟩⟩),(λ _ a hm z l0 hz hl h=>by have ⟨a6,h9,_⟩:=qM hm;have l5:=c5 hl;have hm:=T (y7 ⟨a6,hz,l5⟩) (bt.1 h);exact hm.1.elim (λ h0=>Or.inl (bt.2 ((v2 ⟨hz,l5,yH h9⟩).2 (by rw[yU h9];exact h0)))) (λ h1=>Or.inr (bt.2 ((v2 ⟨hz,l5,yG h9⟩).2 (by rw[yT h9];exact h1))))),(λ a j y l0 ha hj hy _ _ hl=>by have j5:=c5 hj;have l5:=c5 hl;exact⟨fun h=>by have ⟨f1,f2,f3⟩:=T y9 (bt.1 h);exact⟨bt.2 (W v0 f2),fun d hd=>xL ((v1 ⟨ha,j5,hd⟩).trans (Iff.trans (by simp only[uv,f1,f2,f3,true_and]) (v1 ⟨hy,l5,hd⟩).symm)),fun d hd=>xL ((v2 ⟨ha,j5,hd⟩).trans (Iff.trans (by simp only[qK,f1,f2,f3,true_and]) (v2 ⟨hy,l5,hd⟩).symm))⟩,fun h=>by have ⟨f1,f2,f3⟩:=T x0 (bt.1 h);exact⟨bt.2 (W v0 f2),fun d hd=>xL ((v1 ⟨ha,j5,hd⟩).trans (Iff.trans (by simp only[uv,qK,f1,f2,f3,Vh,true_and]) (v2 ⟨hy,l5,hd⟩).symm)),fun d hd=>xL ((v2 ⟨ha,j5,hd⟩).trans (Iff.trans (by simp only[uv,qK,f1,f2,f3,true_and]) (v1 ⟨hy,l5,hd⟩).symm))⟩⟩),(λ _ i y n l0 hi _ hy _ _ hn3 nl hl h=>by have ⟨x0,had,_⟩:=Dj hi hn3 nl;have l5:=c5 hl;have hf:=T x1 (bt.1 h);exact⟨bt.2 ((t1 ⟨(B4 hi x0 had).1,x0,l5⟩).2 hf.1),bt.2 (W u1 hf.2.1),bf.2 λ q=>hf.2.2.1 (T v1 q),fun d hd had2=>bt.2 (W v1 (hf.2.2.2 (F d) ((AZ hi hd).1 had2)))⟩)⟩

end Sound
section K
variable {D:Dag} {k I mode sym:Nat} {b:V->Nat} {e:Es}
abbrev Gk D k I m b e:=Vd 10 D/\uH 10 ub D/\k<=3/\kR I=Ve 10 D/\Df 10 D b/\(Vf 10 D b).card<=k/\Ew D e/\C4 D m
lemma kC(p:CK k I mode sym)(g:Gk D k I mode b e)(_j:∀w o,V0 D k I w e b o->DH D e o sym):False:=by obtain⟨h,d,f,q,i,m,v,n⟩:=g;obtain⟨w,o,L⟩:=EJ h d q i m v;obtain⟨t,c,x,u⟩:=p;exact u (AN D w e t c x o) (zS h d f q L n) (vT h d f q L)
abbrev k0(hK:CK k I mode 0) (g:Gk D k I mode b e):=kC hK g λ _ _ _=>trivial
end K
end P3G
end P3
section MainSec
open DT P3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership
structure CD where
  p:Nat
  t:List Nat
  c:List Nat
  x:List Nat
  bw:List Nat
  dw:List Nat
  h:Nat
def c0 (p:Nat)(bw dw:List Nat)(h:Nat):CD:=⟨p,[],[],[],bw,dw,h⟩
def c2 (p:Nat)(bw:List Nat)(dw h:Nat):CD:=⟨p,[],[],[],bw,[dw],h⟩
def c5 (p b dw h:Nat):CD:=⟨p,[],[],[],[b],[dw],h⟩
def c6 (p b h:Nat):CD:=⟨p,[],[],[],[b],[],h⟩
def c7 (p:Nat)(bw:List Nat)(h:Nat):CD:=⟨p,[],[],[],bw,[],h⟩
def c1 (p:Nat)(t c x bw dw:List Nat)(h:Nat):CD:=⟨p,t,c,x,bw,dw,h⟩
def c4 (p:Nat)(t c x bw:List Nat)(dw h:Nat):CD:=⟨p,t,c,x,bw,[dw],h⟩
def DC (d:CD):=d.p&&&3
def DB (d:CD):=(d.p>>>2)&&&1
def EG (d:CD):=((d.p>>>3)&&&15)+1
def DD (d:CD):=(d.p>>>7)&&&1023
def EF (d:CD):=(d.p>>>17)&&&4095
def EE (d:CD):=d.p>>>29
def cdKey (d:CD):Nat×Nat×Nat:=(DC d,DD d,DB d)
def CX (n:Nat):Nat:=if n<=2 then 1 else if n<=4 then 2 else if n<=8 then 3 else if n<=16 then 4 else if n<=32 then 5 else if n<=64 then 6 else if n<=128 then 7 else if n<=256 then 8 else if n<=512 then 9 else 10
def BC (l:List Nat)(i:Nat):Nat:=i.rec (λ xs=>xs.rec 0 λ h _ _=>h) (λ _ ih xs=>xs.rec 0 λ _ t _=>ih t) l
def D8 (l:List Nat)(i:Nat):Nat:=BC l i
def D9 (ab:Nat)(l:List Nat):Nat->RP.q0:=RP.Eu ab 16 (BC l)
def BI (gi:Fin 4)(d:CD):Bool:=let nb:=EF d;let nd:=EE d;RP.qt gi (DC d) (DD d) (DB d) d.t d.c d.x (D8 d.bw) (D9 (EG d) d.dw) nb nd (CX (nb+nd)) d.h
def chkL (gi:Fin 4)(ds:List CD):Bool:=ds.all (BI gi)
lemma chkL_sound {gi:Fin 4}{ds:List CD}(h:chkL gi ds=true):∀e∈ds.map cdKey,CK0 gi e.1 e.2.1 e.2.2 0:=by intro e he;obtain⟨d,hd,rfl⟩:=List.mem_map.mp he;exact⟨d.t,d.c,d.x,RP.sc _ _ _ _ _ _ (List.all_eq_true.mp h d hd)⟩
def vS (I:Nat):Nat:=((List.finRange 10).filter (λ v:V=>I.testBit v.1)).length
lemma uU (I:Nat):vS I=(kR I).card:=by unfold vS kR;rw[<-List.toFinset_card_of_nodup ((List.nodup_finRange 10).filter _)];congr 1;ext v;simp
def ws (gi:Fin 4)(cells:List (Nat×Nat×Nat))(I:Nat):Bool:=let _:GI:=⟨⟨gi⟩⟩;let c:=vS I;decide (1<=c/\c<=4)&&(cells.elem (c-1,I,0)||(decide (c=1)&&cells.elem (0,I,1))||(decide (2<=c)&&(cells.elem (c-2,I,0)||(List.finRange 10).any (λ x:V=>!I.testBit x.1&&decide (2+(c-2)<b4 I x)))&&cells.elem (c-1,I,1)))
def coverOk (gi:Fin 4)(cells:List (Nat×Nat×Nat)):Bool:=(Cx gi).all (ws gi cells)
lemma main_of_coverOk (gi:Fin 4)(cells:List (Nat×Nat×Nat))(hcov:coverOk gi cells=true)(hkill:∀e∈cells,CK0 gi e.1 e.2.1 e.2.2 0):¬(∃C:Circuit,Monotone2 C/\C.size<=18/\(∀x:Fin 10->Bool,C.eval (List.ofFn x)=true↔∃u v:Fin 10,(u.1,v.1)∈k7T gi/\x u=true/\x v=true)):=by let _:GI:=⟨⟨gi⟩⟩;rintro⟨C,hM,h7,h3⟩;obtain⟨D0,d,h1,i⟩:=wJ C hM h3;have p:=le_trans h1 h7;obtain⟨b0,h5⟩:=DM uN d.1 i;have h8:=Db d p b0 h5;obtain⟨m,hm⟩:=vQ (kK 10 D0);have h4:m.1≠0:=λ h0=>(by have e:(kK 10 D0).card=0:=(by rw[<-hm,h0];decide +kernel);omega);obtain⟨a,z⟩:=uJ m h4 (by rw[hm];exact vI d i);let σ:=AY a;let D:=ux σ D0;let b:=uT σ b0;have h:C8 10 D:=DR σ d;have hc:uH 10 ub D:=Aj d i σ (vL a);have hb:Df 10 D b:=DU σ d.1 h5;have h6:(kU 10 D b).card+vO 10 D+1<=(kK 10 D).card:=Db h (by rw[xM];exact p) b hb;obtain⟨e,hE⟩:=vC h.1 hc;have j:kR (AT a m.1)=kK 10 D:=(by rw[uM a m,hm,DV σ d.1]);generalize AT a m.1=I at z j;rw[<-j] at h6;let R:=(kU 10 D b).card;have hco:=List.all_eq_true.mp hcov I z;unfold ws at hco;have hcard:(kR I).card=vS I:=(uU I).symm;simp only[Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.elem_eq_mem,List.any_eq_true,Bool.not_eq_true'] at hco;obtain⟨⟨hc1,hc4⟩,hbr⟩:=hco;have gm {k mode}(hk:k<=3)(hR:R<=k)(hMd:C4 D mode):Gk D k I mode b e:=⟨h,hc,hk,j,hb,hR,hE,hMd⟩;rcases hbr with (hbf|⟨hc_eq1,hk1⟩)|⟨⟨hc2,hlow⟩,hhi⟩;{exact k0 (hkill _ hbf) (gm (by omega) (by omega) trivial)};{exact k0 (hkill _ hk1) (gm (by omega) (by omega) (by omega:vO 10 D=0))};{by_cases hR:R<=vS I-2;{rcases hlow with hlowc|⟨x,_,hx0,hxb⟩;{exact k0 (hkill _ hlowc) (gm (by omega) hR trivial)};{exact xU h hc j hb hR x hx0 hxb}};{exact k0 (hkill _ hhi) (gm (by omega) (by omega) (by omega:vO 10 D=0))}}
def gE:List (Nat×Nat):=[(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),(4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]
lemma ui:∀(gi:Fin 4)(u v:Fin 10),(edgeGraph 11 gE).Adj (Fin.succAbove ⟨gi.1,by omega⟩ u) (Fin.succAbove ⟨gi.1,by omega⟩ v)↔(u.1,v.1)∈k7T gi\/(v.1,u.1)∈k7T gi:=by decide +kernel
lemma uO (gi:Fin 4)(x:Fin 10->Bool):graphFun (edgeGraph 11 gE) ∅ (Fin.insertNth ⟨gi.1,by omega⟩ Bool.false x)=true↔∃u v:Fin 10,(u.1,v.1)∈k7T gi/\x u=true/\x v=true:=by simp only[graphFun,Finset.notMem_empty,false_and,exists_false,decide_false,Bool.false_or,decide_eq_true_eq];constructor;{rintro⟨a,b,hab,ha,hb⟩;have ha1:a≠⟨gi.1,by omega⟩:=(by intro h;subst h;simp at ha);have hb1:b≠⟨gi.1,by omega⟩:=(by intro h;subst h;simp at hb);obtain⟨u,rfl⟩:=Fin.exists_succAbove_eq ha1;obtain⟨v,rfl⟩:=Fin.exists_succAbove_eq hb1;rw[Fin.insertNth_apply_succAbove] at ha hb;rcases (ui gi u v).1 hab with h|h;{exact⟨u,v,h,ha,hb⟩};{exact⟨v,u,h,hb,ha⟩}};{rintro⟨u,v,huv,hu,hv⟩;exact⟨Fin.succAbove ⟨gi.1,by omega⟩ u,Fin.succAbove ⟨gi.1,by omega⟩ v,(ui gi u v).2 (Or.inl huv),by simpa using hu,by simpa using hv⟩}
lemma g11_lb_of_all4 (h4:∀gi:Fin 4,¬(∃C:Circuit,Monotone2 C/\C.size<=18/\(∀x:Fin 10->Bool,C.eval (List.ofFn x)=true↔∃u v:Fin 10,(u.1,v.1)∈k7T gi/\x u=true/\x v=true))):∀(v:Fin 11)(C:Circuit),v.val<4->Monotone2 C->C.size<=18->∃x:Fin 10->Bool,C.eval (List.ofFn x)≠graphFun (edgeGraph 11 gE) ∅ (v.insertNth Bool.false x):=by intro v C hv hM hS;by_contra h;push Not at h;rcases v with ⟨vn,hvn⟩;apply h4 ⟨vn,hv⟩;exact⟨C,hM,hS,fun x=>by rw[h x];exact uO ⟨vn,hv⟩ x⟩
end MainSec

section DataSec
open DT P3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership
namespace DS
abbrev TLB (gi:Fin 4):=¬(∃C:Circuit,Monotone2 C/\C.size<=18/\(∀x:Fin 10->Bool,C.eval (List.ofFn x)=true↔∃u v:Fin 10,(u.1,v.1)∈k7T gi/\x u=true/\x v=true))
abbrev u:=c0
abbrev v:=c1
abbrev x:=c2
abbrev w:=c4
abbrev y:=c5
abbrev z:=c6
abbrev q:=c7
abbrev L:=List CD
abbrev G0:Fin 4:=⟨0,by decide⟩
abbrev G1:Fin 4:=⟨1,by decide⟩
abbrev G2:Fin 4:=⟨2,by decide⟩
abbrev G3:Fin 4:=⟨3,by decide⟩
abbrev Q0 (d:L):=chkL G0 d=true
abbrev Q1 (d:L):=chkL G1 d=true
abbrev Q2 (d:L):=chkL G2 d=true
abbrev Q3 (d:L):=chkL G3 d=true
def d20:L:=[v 0xcc3a203fe [2377,2441,2442,1883,1885,2444,2381] [144,1681,673,689,705,145] [135512077] [0x2c820ed5982c82fcc16e60a9890104104105658208208ad2c104104524c4,0x17937db41d4505035e2da0ea28368209b69b48ba8a0906a03a0f32664,0x14b58a0b06bc9165141d4526904516524909628b1ac516d04116541e40,0x3d51c7a02100fadf490b62822903c45042d8a1ac1362052d64cdb00628631371ef962180,0x14ace5b061b21ec166106608b33f600cf1412b4c1049696082082292783aeafbf4c095038,0x391804db4a9920d21ed9d417449cb093304632ca98a4b26f2809aa8fb04098db7bec,0xe41007c83c83eea286087280ba4869ca09a0d3c85b04634cda46983082cae13958,0x4c9041dba48432510b609268a4cf9140061ca981e41e40183eea0f22c6b2490,0x4d65f69b9ec9add7f2b8d5d710b6e14a9c00434c3ed79d37f7c94f721276212b6b74b7d2f36d6c2e7b09176f4152b2245096292284b1414410870b3cc,0x42940820822820824821468f7def4ad7f2757e7c7ba791db254388098f6d4fa9ce32112ef64fbd393ea75f4,0x109a230751f610d098a326e19931060ebc0c1d47d836c04da486b06aea408208268294a,0x248200e5215e54666c99f21cd5599b3464ea8cccda9b0750f630ccd9331c60aab33688c1d52760,0x34115534d14134134d1412414497412511413412415412419c,0x9fbf47dfa038a049a4d1618104144d34174d24104144d4450451595c,0x71658c7e1d89e14c8e0d48f1d5e37406c81041041cb0bc9b838a] [0x601362107780cea2dd6e2116c603420e896eb7108b6c00e11074b5badc422d9107535badc422d91003420e8d07575badc422db025f501a1075801b9add77211718161a21586b75dc845c60586a33478783eb7624845e28cd1e1e0fc02115203e73060961088833498783eb7624845e28e25e534668f00574,0x20fb0022201ae113add6eae108e6c09ad44e5f085b20ba2ccc842c98427084276007246084ec066cc213b028720a71c213b61000d946e7f084ec0a1cc1e85cff20844c068542aef0847c0fb8ec109c5804e4841de036e8a084e2,0x2109a1ff0bcbc0ef999e9b1bf6c0134c08882108d94a890859c0e4d10c4301b4083ac0cb5452171031083a47d5ec521b0042ba0ca4e10b640642103032dc01290dc08453d22a24211703a541bf6c012c8668b052107463345829083ac0b0d02ab73042060340e45700a59083f3,0x178f80508423e04229041de069d8025185e3e015c1074810a9825e108215096eb2908f6c012d16eae108f634289d6eae108f645bab8423db02f345bab8423db004345bab8423db02cbc010d50c57527d0bc7c410a8c601aa083b4b082e8ac2d2842108421091d6701aa12264e7955884134c210846141a4a75109668844f4423277cb457268bc7c831bf6c2f17004332f1091f7f3caac463e27c4c27094a31bde88464ef8844f4422ef3c9a2f12d61cf,0x645e054210300604aba2085631a06eae842c1882100970847c12e108f8c0b84c21504010a64059b802110008841f18ca4e276fc8823e30409c0185c506f5bab8528e0211b026b76042a101010a86014210880488210b03314,0x2dd5c211cd8135a0423e00944107580251042b0bfd168817e49090c47fa4d102fc921218810ad81d39042b600ae410b22340d8421901108442100908433c02b84210f03454114513bdaf3544686389d211478e4d2794d19a2c426cb8793e108182f68a78c2d6b7426a4d9a371a06c5e931484d22df50c7ac1ca7035a9,0x194a1005710847c015884e5848a083e3004a1] 0x8360d45336197f4db07610f47641f0e54fcaede0d74c043520d83514af62c1d843b1d907c3931f3fb7835d3010b59135c1f0e7f396ac19e20cd0ee5cea0840a6ec241b06a295f0bbfa0efa57144507fde8720198fa7dcc1ae9d21c84ae59ee0bfbb736ec83e04b9f0ac0323dee0e960d015137608392158b51c0ff3f01b969da2e6b95e0ffbb865ed0e5f5bbf834dd635d2c8945e8e074ef276bfd1e377962b74281def8d560231dbceb0e83664f5b95ab5f02cae000adfac9a3e5fa177d54b06c002002b862c2ab35bb6d9ab9aa9f9dd08dc8907f6861d37454b517c1d80d5f3fc95822bf6d3acd09ce45a1371daf64505a53323d81140911f5fdd88d058a02ac1c09d588be03c180106cd860d23823dcd72019947dbf551d3fe8b09bcc377e82fb2abda9a9ba2a7996bf46156c57145c097c6efe1980dbb60cd7201911f7fd7a22181ed5939c1b4ed17f970cb0605bcd4205c1c76bd9522080cd707c097b3e940e11de0d924e880808b3ccbf1fdb9a90f053ac21d0d519c095bcf304eb086c354675bcf34016e4cb2a4634240ff9b918c8820335c1f7ebf75c0ff0444febf6de6d09846602c9b8f77e6eb74f3099e23184718b5842f65e7c8a45a989b22ab66aba278043f3fdcf4b22d84066b86e0f91f743901dfbbd9000806f74d3144ceb103f238ad74c67222a1a2d0ccf059d6557d606eaf26473d9d8d26043139e65b628b6037248c18d35c4d08d0f9f4ce0fdce5b26b39ba0789c2ee34106ca2d60262f75e5c52f6a0dbcbfaaa899ca87003d9faefa3521e099c1acfd06e842a04709813584fa2bc9ea70c32f983622d627b266b84203be541c96470a5b508c8739d5206016e47f85440fd0c9935ac630fc2101c4faf2293fa433c1887754e9130a2add519708864c726dc60deb877a7d700d98450858028fe3490e748ca1db1637a0e90c3f734e93048719640e58fef0004a07d08101f205881db8c1806c88e1080420fd7ec9fb8986f64451005175cd5dff1c32490f018cade83a21fd9a014b5113a4655d59f015efa1cd877d9c1ae6aa2809ba0200c806421fdc8e3c900f7807b7ccf506d2d444d758fb37bddb54519404506403beeb0700a202fdf2006acf9e8d04205404dd084843c11d080a374d1da434c224eb19c3de28893ac676ec3d2013000909cf68d076c10bf2fb55f517c1bda743a55a55a5494b48446035c75c373d571bad69b230c2810020176486548584dd1740b3e6011fdbc8701a6f8a5ed71db35fce506632a9e203fc51084056009f3ebb89c44e748b426c00d5adf802738fa56b69d534f5210668dd61f5f4e025e09c60acf847fafa70384742183593594804c46de084dd285cfd11301e3035145973cdd6744bd8c8744c9184e38cc747034ca71f44c38ca7744481f4e31858dd01316400df693100c00d3f31a22629365dde7450281337b808c76bfa0d993d72dba6cfa5e7d41be16dbf59430c96c00b7ec9c1061800881f064d7357584e485076e2808b3761c0f5351c3e0971d8f5b54145c81d96778640bbbead013144cf90840792d6f1b22bf6d3acd09cd06c59147d01028004f08f0f6f0234160002ac1c09d608e6c20300041800001b360d6148e80d720005667e240e2c0a1f8a1062bb230a455dde7fe4775af67dca5092e51e1862062c722aba57d53d264d0a9855b9103d05707f3cc6305607d38c6159d950179f16435a3ca1308d954d3d46583174473ef484db56850b08dd7038474ff374930860d22018d5939c1b815af4dd153c42522080ced35c1f8095306dd53628400464934082201fc25864f705e0dd1ec59e28e31b54dd153c440ed0e28db516d08654d94116234efd51120059135c1f0afafa16c3942cdfd7054a9b325c53a20830b37f5c1104500fbf1dcc6ccdf811235fd1adb9b027a380cd707c2bebd2943c4835bda185374210c45500fbf294776cd5137df1865cb097c900f7808b6bc5108d01837e197b5b3094c3de8006863bd44df60d0d91975c5070e79940465ea60335d43f4456dbd6261972c25b3b36b403dcdb600f0c831dcdf14c01ef429c11036d8503c776ccdfc001608ef55ea6036f52b35fc865fd6955f3b42588dff4fd1b40ef36c9fa01102c6a4670878474d904d87bddb49c4d08e080cd707c09110727cdb6240f3f45341b3434dfd1f18642530f7004023c8d49f60ff49c02003dc01634249570d8622dbf60c014241078b16fc690060e5275b70040502de1e4e515c018245adb0db94c6b49190db8c0a40b056b4c5245c36e338cf6b46d66b4cf2dd8db245ad118074ca011b4db1258379c80cd707e0ac46b4db346f3a4412e0b926acd12ee1352937454233213431d32345ab1c5a49a136bde21b17af9aa679842876aaa777d,x 4302709089 [0x53b44508920ec0d983d47188303606407b1073ecd95079fa824aeb201c07f6ea240411410492004,0x1bb6f4d48836b7522d644f6b2255056e84384a99bb3719caa6f2e0f0b5814918346cbd9caa13376ac] 0x74c23a7c0444842c74e405514e5605524e56663c0aa7947ddf7a72b1fbe05e5edbf947e92fc21707605f6 0x7e37cbebc3a541681017485626529438cdf0ed8cbebc3da588da20867edf470b60020aaab122210d6ac0c72702086018ecc2bd520e2a31245b12cab5db306d899c05b036912faf0f516f40189d265245b62e80000b61af400cdda90ac60,x 4299592818 [0x3332a618d8651dd9c129d61c008403e1c60a7b0472a39044f69b0edc11489ed3e50670095e60b631412584,0x2961fc755897d4] 0x2608854110b6203442013f54d6eae1112180e95e7883064f5bab844697dc40173430a1 0x1556c3517ab2891ce99611d9a50a36a30104b0d0f32ad6c37a7aa2c505e2f75cf6b4a0c1e43ada6a27189c4edcfb2115d23c707c951d212624f1c1d2546c24352b9f5596e546426c0,x 0xa04e2459 [0x2d8c991851636fd746a2a9aefd28502a131f60ba68e30064e41a18f499220d051e43a80ea240411492084,0x1888305d8471aecc] 0x99c4060412c40dc610b0372 0xeaa8316d7028a8a5a65f4e2eb156eeaf712b606044b6818589fde355d80d2b6e4588f41615b648b51ddf65102c959868f297c90,x 0xa0438061 [0x20d6864a4ad16a672306cc91aaaf28b25880a0b1821ac85f20829024f75a0cbf50485601bdb2890104520c4,15180] 0x258a0f84483e29a268e0247160412 0x27073c315e3148bc85d647a19c14336c502b49f95955cd8dd91f52c092314464dc2fad3904241bd11798b693eb843d4c6c50,y 0xc0380eda 0x14b91e3e8c89580c61ae105de51dfb10094e38010807dc8034e6f0430f1c1ff7ca0f1c876018182dcc125c4 0x2114610c616c56ecf391c960ae4b7679f3933 0x1bdec613f5a315c375bdd65317d6e14f1ebd947574115f252b9d72ec693c5075b470ee61ae72efa45075b572556cd60,x 0x604f2166 [0x3ec51416451d76c0940ed47102108bd4f1922a406b60d780b45cf86b40d78db215c05f60ba89016162b5b14524c4,0x7441b6b3a19e9934d90] 0x213c40703a3c1 0x2e9dc4f0387db570ac1759aac00a792e44672754d158d371151548fac75b6dc9b21959707072f2,y 0x80330b62 0x1531f9351fc7d18b6dbdd26ca90210fb0d6aa415bd361ad035e42b800ba891758a2b5b14524c4 0x42988cec539434881 0x3c6b75931c3cae6ae78774c9cf5b4cfe6dac68ca9fbc59f7bcef6e3538aeef3a859755596192,y 0x803e0c71 0x3a77340b628730f68aa14d68603b5b9888d490500ae5157286b076eb490dedfda10fc86700104104d2044 0x6320441f09c4b1cb799c4b2 0x2f345b1b69b216552c1917e96b85706f44d7c514175195faf6dc93e7ffbdb76d636c78,x 0x80461c5e [0x350167ae15e3ecfd828835b6a5801f3eb741da491ded997e1ad3d8afec35a0d3c4590ce04c19011515960b632644,0x39be8ca150] 0x4eb0db185925bb3ae4b7675f3473 0x2d35464cf62d0d0789bd15319cb1e5e8b3839b56ac2994119eb8f71221adf60,y 0xc0321cf2 0xfa30bdc4ac020cc8a0332d803ee43d873f47db4900f7b665fea8c4f41e005f60b732644 0x3d0609488186f020d1c44eb0add13af83473 0x3cbde30ccaa88b58a1e75c6fe675acaba78cea6977ad4efb2a91ae910827aed60,y 0x603420d9 0x5b57620d24602b556b7306aea9ad0a5435aaca45036c799b2a42331d087e443810e240411412104 0x846104a13301 0x1cde16e4733472eeb36ceeaa3dcff57c4d05ba2cb5bea8fe276,y 0x40300ae1 0xa8d6c617b6a983064adb982b42948a03d8f3126ec42331c7590b003b0a240410412144 4441979553 0x3688cd3f977148ac95dd73471f6eb0d7edea78,y 538984625 0x26e604335589a79d0a1d5652280b63cd5a32119800134120c4 1521 0xb87adcce38311ee9dd61bad35e54,z 2097520 0x6b0e628c419ab371836dad9535b58057280b0e61ec608 0xb7559c19f27ab28e10,z 1835248 0xb63ad09a68c047aae504e3606d87324698c5c8 0x4f63ae1b73f31590,z 1605744 0x1cb0761ccdd9b8cdf6d4ce46019261ac148 0x1f5c36e4dd9510,z 526833 0x3e8c8158421c02204 366976,z 535665 0x3e8c83d8421c02204 366976,z 590705 0x14561cc8414c02144 366976,z 393968 0x706b631548 10592,z 491889 0x391444dc020c4 10592]
def d21:L:=[v 0xb41e20bff [1590] [] [] [0x31890504115658a28ad4c1041156982092f2c10410455a6082d8c10412984,0x7146541678a2e3e8368a6d21cc120e0005977d5760b20f2aec56417e6c664,0x90e602c5c490d6aa477b8a1fc10ffde45d6fd8220f39fbc8ac3b711604c6dc8bd4126941e00,0x5a609af2d55a6dcc104129b065d75d4f60a01281641e7d33c03c820210203ee7a08,0x3947d32982278ba08228c5e5d95211b1d076082aba082a82b0cf5820a228145c4f0,0x845041580b0866ecdc64e2989f79d49c43dc7b1376920da685b343040d5f22aca9b7b3bd8,0x30d2833f7de401fb282b06722582b8c6e8edc71a06a502882d467c0d1eeadcecb8dc41db4d4a836b75a3c7422d644f6b2142dc6cc,0x1ec39fae5d8e5cfd52ec70f69d88e64e8e61c3e1ec4c0fc910f370eb478c18a] [0x8209d0a2f5bab7570847b30a081f428bd6eadd5c211ece28207c48513add5bab8423da208274286d6eadd5c211ecc10b382f11288685e4e2005910421600b3213cd82f114249f0233add5bab84243b036e70ba3c216c8088421e0bc46176f842d12dd5ba13cf82f1600b2aff4fa208eb756e84f3e079f802b3bfc4eb756eb7108f85433bd6eadd09d5c013950cef5bab742757036c5,0x60ee10b3802b181908432bfb6d4215ce02c3e00d0840c06c540c842b606d86b756e84f3e00b28176d8421e00987934210f004c301bab42798c2e8be042c9addb4a10da6ff4fadd5ba13cf802baadd5ba13ab802622dd5ba13ab81ace0098a3413801084531c4ac509f08f73,0x1949c33bfb7210d980d03ab61949c21bc865230cb5c0680803421039aa00af23291d004e202103019d840b3d6eae122210c780ceb05f5f0d68022a0108b80ceca0586b756eae108b8c0675acc085bc0fbd068235bab7570847c6059b88010e16eae13e210d281642113004c34fa178f80102a1088a277abc4c3c39e446213a2f4769bf4fa34f3cc5b7113fce2194dc3aa3a93944dec0c10ade95474400863bec01a107f8135e006ca277abc4c3c39e446213a2f4769bf4fa34f3cc5b7113fce2194dc3aa3fc34e00069820efd2a7ac8400863fe18dbf0216700424,0x89270420ef01a07178012309465eadd029712855bab7570845e66a712da510012887ba1685e4e2086cc0ead8339310051042aac350bc9c507124109d81cfc9842350810aae329188400468f41db8e771079adb11081083bc0eaf0059a71cec521bf00930420e074aee39d8a437794068420e200577381dcd3eb2685c068010842c099de10870466012034210702cd7370c108381d2a85d0e0342114d5285e4e60854c0165680200d0840c12f301b17,0xfa10764153b843590422885ade10c7819de00488189f85d083bc008902e84219042b8809085720b4fc410aa6034210c96ed613043560340ccd804882108c2f2702bc084545c26a4068429e04cea0340a84209c2d0bc9d410cd85d03a36,0x268f490bffc068429a05ffe034214f003640840c0f488908495041d60716a108380269042d085b28add0a9d2086b1] 0x3a161b36b5f4aed6780e0eee81062b27d5c895031a045117390bdf778266fd59be71b73cf000a6b3c32048bae0454e93d020c510936b8ae4465ded34b587cedadb96a5dacf802a40dfb103a0418a8502119fdbe86b20383bf7ec0800c110a28ddde0abbaebdbf45b1b2fd3c0703823f10c34595c55fb2feef7994c08314420157870d10727b56c8344c43afb6970e286e981840813cd7c4dd6ac0d15673f80fa7c8c1de269728745a3238f2082981dd7028e10b022f60014d025ec7459d4b7e7f8bdbf1bc4410c014fa4ed990b3d543dd33bc0813cd7495af0244fd66e3aac9bc4d255a3d1e8c8644e2414c0feb81470858117b02a204bc8609d4b6e8b8edcb1fc4410c014fa4ed942475cf743da577e2c236f7055c880a2cc7b5e36089f3fb74308534896bbfad67b72dfed4a7ecf87c5b5c3ea70e28049a2d811b30ffe047035fbf816bca9120bf4d6085ddd63c7810628087756fa411453c523599c8fe31591880a02b3b8d5ff745bd37bb1fcbf3b07eb6ef028100514d77946474c0ae463039f532517218828aefa0578124d9f5f224702a9392d511018c0f3e09062897af45742a89d4ba8078336fd1f65abddaf7f81b2bdfeb81c7d5c9ac5f0376206b117b4e3ee5d10c10638138ef15994457fa028ab5458e40ac217e2eee17d800200428f2782b5581899687beda7d3400b19e2f88e86824a8359c21efb6975d002b0488c8b6f7bd839facc6a19118a9f60c45ca2bbe81598054b4591c0afbfc3e9df68428ed56062812687beda5d902f778d11a88e111e0d345d3dca31c1aefa81020c7a67eb346fc6b3f4888f8a6c7d822d56888bbc564380026326899fd490dae8d0a0c85eeb5aa1000882802e33d59c0651abe68411141191c10b1c9d9e8b18865dfd3b6d8ac21cbe67ae036f21c606080200029a44b583c236b9e0d700ddb517f2157a6f29f14fae0666ef1399e79440158e91f56dae96085faab443da9b2d2f885e3f1687cb023429e157b6fb63c18a57f485ef830cb152220a3dc1b1466c7a59cfdeb0b07a2cbe4b11f1e29b2d567eb31a8fc41699c62dcca1b811d0f95b89f9bb265c0821b0113c931602ab2157a6f6fa43a935b3d982d6c911e36cbdefb603eac95b96f2592d906b7ff16bda00c70fbac67c8b6a84ed6224dd6b47145d5668114071218fb8ce6030716a2cc0ffee4391e963916028ee6893995d8e37c3a86893995c6fb5cfea48420d1d9d0626eb538a0444714441401719eacc6a4132e049895b99f15d7c005478ca7619f3bef03bd560fd724c711e979b65881143c5b3ad057577200c7350f7db4bef03587e8d861d1cb619e03d76976aec520342c65035b60fa6caaeb0e00133f7b1cb6f7982712a81adb07d2e0364505215250f695db93670a6279db305206b6c1f48821c40e06b6d695da5ef1898adb4a9d0f0c1eec559fedade0835c2fe9c080ad1496a9b0148b3e0931211f6736ad44a51d9cfedc97da029b5d3d921f23496b642e657e0858a9feddb58313c4c88c72d98d90aa96ba7c69d68aeb20c54e5b3c4e1b6870af15a69f22031d2b681c0d7e2b6c1c12b0a1aa9edad302bd2e252aed2bb60,u 9137031934 [0xaa45fb666380b0d602ebdfa0e283c7f79e485801bd82c830a240410415c6282d6c11412544,0x6bee9b0f6282040daa6199b48a333692c741759a0d0dec96c1d5f6804a77d51c408403ee40986b0063edd88,0x1952387523cabf536a9536d64568b2a401883c499ad8c17d6090] [0x42208422605be460840201a1088434dfa820f8c216b00562440cc216b005630842c0eef005631a08c4008261747842d93c0de3411d4d1042ae065b8020386ed62003735c28f42160c2163004228225d6eae108f8c0b8546527085b2,34113] 0x4201fe6058efa15bba0854bb8a4016b0b5630028059474a3d056e01bfa2841601d294e49303658928106ea9b1811bcc00614f601c60c7c6d46bb9da7f70c32c9e78046cad1e820e2070a126818c61b77e0918efb8ffe6ab4214d13b586091d38ef99e8e98ccebea3e3898085976458038e4c760d1002d771f2405da445620e86cb960065ef6382463ac5880039b3edb8f1c1231d91000d658294d48a4c06392c0cebb43321857c5fa2fef866094f5bda9f42c6fe2a5ac2f35a42,u 9673903734 [0x18216c105057e04c1d7504858001db7b6760b20ba89011415c60820b5b0410412544,0x15346b6d6e601765476ac98d04be1804a75c7102100f8f58a1acdc457621a87e00c161d786b0490e75ef142240,0x6b0e622c018035b19c87bf6b988bd7d1510] [0x482cb2850d82cb210a78036211c582672009a2210b009a507cf14e780904ce8214b009a4610a5804d310b1804d2108d804d2458423e01350562e211f0120fe53bdaf0a272837804145ba275706db804c406d980562,5159552305] 0x1c67a102dd192514334b165b01dc7047732b1f62232e7a8c018e5a788c015163ef580314e3f3888204000e6a8bd802a2b890378d6de6ce069c5c05b9a2c002c2000069015c6fef87e20d6baf3977f2f955d871d5266d7890902c1890a38d91ed9564280c2ed5f9cad90977405f7e269401bf65d76b2bc0b5efe55b3a2b7592118731f89036ed9b35c65f8b6bd026d722e994f03311d5a7758860efa0cfddef88c0731becae4fbb15387fe5f608a0,x 6986934783 [0x790908101f7280c4db991043f6a1ff2c3c74f73ecd420f912e04ba917d820b735f60bf3057982dcc129c4,0x365adb4cad16b226c594dcc0f65ee458133c766cbd86087633b98160f5211b01055a151dedbd951803038] 0x110843508437084220842b0882108821686fe84ea9407c616ca410b221747842d900108452004e1 0x33b6ca0bcbe014cff1470100446116a2768b17e2d164b232f0ce8bb04236ff2c320480e1b3d8bf247a1a74d62fc91e664b232f0cc18884e4953821c6255162fd403522ab624f0e682329143360020d21ba4f62fc542c000410d5400077d3a00015542,x 0xe0564261 [0x2f6aa29ed02802614c058033d602e9175282390f71ac5f485a0a9cbd908c0430ec6240450410452044,0x7415a250c91166ecdc642ac39b6554] 0x1b8a11050898b3480822c1fc0825401b1651f15a0233 0x5e04f02f818d1fa1d5c0f0ec35b2338a9c08f7a0071430976c06d4705c442456ecaa8934b5d370eb02dc0012cc01df2c340dd49a1e10692d803c4ec8622b360a6329606938ecd07802ba0,x 0x60568366 [0x1283072d90530094e38810809da02f537239619f873b07ca0cfc110602c8630017e60b1890d156d82dcc12584,0xbac019bb37185ec3dcab04398035850] 0x137c2b7537e5a5a1 0x2d9bb489919790d6090f80848008463c1501cc7f5199b37580698954f97905a2d1bf555c00a620d4f10f589f07cc141c0,x 0x605b035e [0xde51d76c094a38810b1242d8aaa4346bd835faa2cbc35a06bc51b620c8360017e60b1890105818adac524c4,0x2873116d833df759823ec3986483a337d4] 0xa6a15bb3464b7668f25f3 0x17cdda44cb6465d098e51f8a4340484006704c20e70d9bac033c4aa7cba1714e1d43404840029148393b51213c0fb6d2,x 0xa06250de [0x292d840e004201f05b5651e66cd488ef6cc4f171462787b0e6814f220800f704241451565b2cec11452504,0x8c985ee45e4cc3d87bf410421f611192c2d95521fb0ddc0684630] 0x84016c819fc15bb3fa4b767f740d3 0x3e8e2df122f9a54bd7f304288e0e09ccb121c674cb721dcdf74a0265a9cc11c632ccc6765f268210412a629a02350484705f60,x 0x60514266 [0x7966fa8ebb604a076a38810893a602c319246406b60d786b459786b1f62a007c45906c002c62455698adac524c4,0x36d58667b2167ef118fb0090] 0x109c2b753465a501 0x278359cbd6692ba3c2b0e9b56aae08a451acfe28814563916fa6ed08a41410efac35b3e4472b660f6312,x 0x804619f2 [0x12360d248d57a1425717d981a207002100f8f98a3ada48e785fbca0f1c3590f204b99015f60b6b04125c4,0x187278981fc9954] 0x2750619e08359c02b1085b1 0x30672777169acf2d7e2552185a8ee3f862ce16c62e8eb794ba546ccf1c1c82f95bb75c9859cd40,y 0xc0402cff 0x278e8b6538e083342a3bda5182012a171c721210203ee4b9d4911cc78663f7b662783aa312037b5f700d79b732a44 0x215842b104211856eadd09fdc018d20d775bab7427f704215849cd6eadd09eb4 0x1f3c5a6da5a2ba1dc059d402312c7501073218be374b815dc47952879371b1215f4d675940,x 0x6046865e [0x1ef958d05b9805d9530094e38810807c80c718a1ec9c869dbb0edcc1e7be5067e20c87503ddba990d5d60b730412544,0x26e617b9610] 0x10a820982b766ff2f33 0x5b73dc9d3341b66c09898a98c7c5546fb174002ca435f0ae575fb29109172191960,x 0x40488459 [0x69aa8c7558756a0a8e3d838a071b216d09ca0add076e84902ad25cfb0f65ed007e42b80ea241410412412004,0x2463b590122c909b90c] 0x3c60fb00f2 0x42281675ccc2c0de37cdd1da31b49141a4c7129b45ad54653f200882f9cbe,y 0x603f2962 0x3e8c8569820b4b46114d950dbb263440e20421f7ab29056e7d80b1161ad035e41c00ea645d66b5b14524c4 0x25f8404834881 0x255cf4e1a2fadf15537b9d9acef9d2e56da5f46bd91c11796c916232,y 0x4033835a 0x84b9820cfb37d476ec4851804a71c40841cc419b11a8f3af60ea83380c624606dcc12584 0x85418421 0xb52caf79b55cd2354b7866d69ddccd9fc57edf54,y 538971761 0x137304da5b5b9899143f61ac3d87b4921197e83a80ea241452144 418465 0x23873766957736387b9fc7b74e8,z 2230384 0x16c51b60ec399bb37192ace9b4b3918006bafd34612c248 0x7fbcde91e6b16d6d71650,z 1982576 0x1accd8833566e30a9adb2b6b6f0b58761da212c248 0x36e3fead257ef3569d0,z 1708144 0x363ac11adb36184cfa59dcc127af904208 0x1951bb2d3f6c7950,y 538059249 0x32de260537a98421f910e043890121c4 507745 0x251edd4a8b7f66,z 530673 0x25463a08466002244 366976,z 545009 0x26363208466002244 366976,z 598385 0x14561cc8414c02144 366976,z 395888 0x306d831e08 10592,z 492145 0x57d4455802144 10592]
def d22:L:=[v 0x4c12e19ff [1597] [] [] [0x41c00087357620c16e60b909053415960a2d2c14565828bc3141356182dcc10412984,0x463ed488ef713c781e3f22f39ef9e17ef2c3c717110640f9907caa70c5409f9a12c9369219c0,0x54f9ba0c7a36c21863d411b94a6b374b54303846b2db9925360804a05d71c7208084080fb505650e648,0x2882d467c1b1eeadcf21afd975b4d4a8368418d315399b8cf74193e803b49046d9b692f8c4dda5ecd0810,0x72ec752ec724c3cdc4c0fe437eb43150c34befbe82b97d0060ac19c97de8fbc737836c1b4a] [0x407de2917add5ba13aaa2917add5ba13ab8198a882a84221dfdb6a10af8026a0806842b1add5ba13ce6b756e84f3e07768341985bb92dd5ba13cf802ca3fd3eb756e84f3e0776ab756e84fee00c690b6badd5ba13fb8210ae015d210878026a0801086625aa25bab65748421baddc02ba4210f03335,0x436084366077e4171b842d905d084420aa5c21130ba2b40681cee0034e8027805104212090117129b685defa086080aa5ec107180d039d501b40842e24800c2a009e71610c821330ba07db809dc09ddef107d102d11ffae17421130019b29a18df9826842260084c1742113004c30ba20842c0159110330bc9c2e88210942e8f00622,0x21344215042110421bc4c10d441717a89085b3] 0x2b9ab87530a3f8c52222c006005ba8e1d7ca58cd913d9cbcf8bb72183f0f610218e0eae05044e20041968405082be84da250592373c3d19042840860882cec28fa2e9b5b71ac72f0a3fc77dd5aa3d8477c7b5c21495da2e633245a2dd3e8e2301dfd59281b9d08f10f466147436a27134d7b92214169405cd76c3160b19ce98961b37022786853c2e0f78bc0efd2f59579dc10afd1c1f1f7e6a9befe788aa253e80d51dcf800481ae40cef8c080efd6f79531ebbd228280d2c2d83c47783b46cfa230865f81dfb7c957bd85b5d3bfc1f55733d5f684340821c517d43154f31c875ff2f1d6cdc4deac67515d306b548bc0ede324ae945c00b795707844f645ba68019b5bb187b7834373675d6c7d8ba68b79a96be548728c817b29f6d17f3858c625425417915f6d16f5125424c177098d00866fc38e2432b4555a34007f265493118c255596fec8e832edfeb1677603fdc43586f2c7d5a539dd446280eb276411a003a980002ac7c585121b58ea6cd3d581121c5aebad125b16a3568ae3b1222a8927aadeab435c4b99f252e80,u 0x320ac42f6 [0xebaf60f208630f62a08dc7580b211806f60b30a6404504105698a0820b4b0450412504,0x2aac1209ae0d9551185ac77d5f6d1a092570757da01281da8e204201f05b2441ea80c399b117ed998ec34746180,0x6548e5ec2991e42959ac824164684b44d27622cb19e4c2f768fd2f7a2fdf7d0c10] [0x42960158ac211f00ac623e300ac423e3012010cc47cfc6402b1c1d5c9d6e376b006e8200a2107045a8200a4107d822d5108d85d07578056411f3901e32015912a8853c80f1900aca00b87fa5623e0bfa5623e300866b75b888f8c1dca1417c0480433,0x108a2044422908411282f884121747885b2a922160aa49042a988020900561] 0x5b6f4e45a73cec8c1cdd961032e6c67ef41a122a9d653f6c0473d3b9c19236cfd01f455ac9c9680a31daa0525eff8938806ce1dcd69b3086157025b050cef5685a1288c6aa0936f7ea5754e037119f02597540bd837cf90d8f56067db0186153a0fcdb1a48c780a4040cfde5d4d5b1abc1cf2e80cfa77e6dc9199011af09396ce8611192d4ca2b2ebc0d3ba073aac0826e4918802040f67ec28eeb005138ff8d6bac046399569168b074af9f076aab037dc01ac0c336449339181fd8404106d78a8e2ae7fc4499d640103f2200e200474e29bc7dd3c053456c01c022039e23847374f1151bd0600574d06ad9c0ef4936275a7bfb0808d505f6a038c937df9efec00408758649bb080388ebcec6002ab5c76700511479698cf01151db59b1b91b7eff58080642,w 5386273525 [2326] [] [] [0x6c51eda08a20e9240187314318a1cfd262089f35ec01a10bd75902e04289010410410452044,0x3d0f73ac4587b0f61820812a496df34f2a2f504699c3381884d58350cada48a426aea5ac163a1ed3dbc28,0x1dce7c9e9d9fc70dd8f4f8dd9f1076d35b36af8c973696cc0d64196b2175b450e709a08c31a34a206c21d2292b1b18baa65c90,0x6a08fd0278833860e4985b0962cca9b9b306eedc2d84b16654dcd983476e5cc4de06a50a492746db73ec31c7bbadf4,0xc18a061805ea08d99c] 0x1c4b138979a06227518dda229098c002006e20b7f006e4712b008242113006e4309b006e5f6133733add2e8792a55 0x936f0f9f79390d976109860842e0274ab917123d5701821093f550da1108373e408800102102290c9b3a1c0f8a30030e159c94860821023658028309313eb060d38140080c01bb1f0003081411391f1228b74256040415d8218005320d00382d8569cd5400d9faec860f88737e22d0031388300fdd55436425d088424749463a1c0c969400f933da234805e20d0dd436425d8218819c0e21d74842e5e04d1903a7df51cae0d027389379c0946b513d056921225e80b12f69f80e60d94e24de497d972b4319143c4e24c941a65b44330204f1f9097608600169ec3f8932518e6e0ad998a92,u 0x2c09414f6 [0xe519450c7efb12476b15996e2e3fec05a0cff91486701ddbb090104d5960826b430452584,0x5d40597ba27e97b481034654cb982d4b134a934d80ba2cdd386ebe286d64c60edc129d7587002100fbdc8,0xc313c3b13e2a0833143988b6c1938a6] [0x5e5e215301a0fd51448793285758dfbc4231a890f2782e335121e4f00866668f5121e4cccd1e211b07567e6af3349da519018846c4b54165c1a79c5d162110c6fd60104bcd5e1e9b1004b434f18f12233478f13c42360ead0cd263c4f5ba27af0756a2f2f50840c2e80d07ead0ae780ac1b71add138780437,0x12844230c365c54ce21081832d5179a9cc06e52270096a2f2f108c42f2ff08463] 0xb25ad0d372578d5c01281d81750a6206240056018d06e44c22171076dda62072071b722213305a7954b720fcd8d96245943d50bd00bc33ad80f61becb558e47d60f2a200815c052878b7917747069010106b990d926bb27ad3dcb02fc80082059135e8676d5fb6de01c87c748c16e71ac0570d0028eec00278c87cbe9fd44875ea45844ac95efa2e41a9800450be250ed5d007b1bbf1e17e4507500388c5172560aab9419159431fdbd5388ca481296ed971e2dd3cf9c07b1439a2d77121c292ba49f3b760,u 0x2808b837f [0x13622273f690368dbb0cff51d60d7be4df5053e02c71906c03fb058c480b13dc64bdb057982dcc12984,0x330ba3cf01fa28a04f7304de51e1b218f679a1edefb29f005d6e6724a059058700c08589216d5c8,0x4ec1f989216b32d8593e0c8e10] [0xb756ebb908b84d28213cc06842092dda1210ac6b76608434181129a0fb87802a5341f7101dc8421085a283b9100220842be060c4b756e84c19c51e77f4260cd6eadd09d1c013d202f34317d6eadd09d15,0x218c421384215442eff08552] 0x27f6ca2b6cdb7e2d8227c08f843861d132cf1c83fca2fc46a9deb4ccaa0b3c2851c35204185b30bb9d33723134872e5ad763f7983442fe74d89aa2bcfc5076102e27a91cf875353836c5608816be28200273f0f7a99aa5be88a278775f0adbc50774a62313453a03bb186391b3bd88df7c31c8f48d6b2537a240e3cd972a2d24f06a54f8f504ca600371800083de031e7045b145115cfb88c638e83d0233ad605d145dc0ab3829ddc4a61ba295149a,w 0xa0e801e5 [2441] [] [] [0x39c43d803e45c80067ee7d9b28abb5047fcfa087304398a2904804389010410410412084,0xf7df7df420400d92b34b988b35610d50b67ec9e6011071cc69a4aa08b7becd7688a06d90327df5d08,0x9da9552811419a313d3b3e6b6bad54e9b42efa910f46aff19106d42a45ac89c16416c58415c210c9096c8220d24607bf7d5050,0x4862a186c7d00602c01f200f9f429cef7def16cde58d27794d41b552] 0x6d450882844c68a404b1a4ce04b2 0x857cdabdbc4e0ee47c2e133c1f9acbeaa3c1890ce801554011208446dd66b16e401ac42af1faf1ce00c06b802109f1301d584d41c0ac00a00ad5005fc4b21277bc0530c069d10865b028f3e9a5a2466d1c10c501a2826f07608b1007c02b5b3f602928cc8f5e2560026a1914a3fdfd88562d709997524f6020aa33d0ed0,x 4302243965 [0xc19bafa4ca02c90f78fa4c409b1d638e05813418fe204d299010003bd76c6240410450452004,0xa1cd1007c8833766c3151b53147e8a880b33a75ec9e60d9f9336d497680a3dc8] 0x8d008c62e00824108180111450d6108180111b8e76107c400a822140088820d300542 0x2745d5245578d2043a206301b879903d3b7e0822c866250e210cd0ae81150f00d7846bd683580ed6044f662302f215d8163041297161c27879c98200ce6cb0086f45d10de50cb55a8221068a2b780044da0,y 4299164914 0xa607e6448f041be8c30618c35bd0a0a68247001f73e8b376a48ef6ccc7075616fef941e00756182dac10552444 0x1c9883d21106d83d22108c3100700ae4522062070c4861 0x3bd2dae48700c4f08e8874b28af513c239379a4216c6983c7139e58acaba4a46a9f73cb149b395f4cb1446e8ae746e6564719c9a97d612c5a7676f7ac7c0,x 0xa04d0171 [0xea60e3279824e550e5b19da0283278ea02fdc49b5152200ddfb0a608d023e2906c01909050450452004,0x143988b2441ad0c] 0x43121066b8041201a01048a43088381 0x60bcfa66ef5a4721593078fd2b654358dd551a420b691c122b2d8b2c5b7e723af291d7ae456e6db4d5b52f653341a58458,x 0xa04e03d9 [0x70677300ca54c95f030366ca92d585ccd1712435aa908cc724c1a06bc54966906a07b263a9890514520c4,0x14a99260cdd9b8c7518] 0x4b127e183a183ac978a0eb0372 0x36b3de36d4f39c3355623e0ce1141a687778e0200738412685b835961079f5cf2438ce2c7321460af053808c512c72247c90,x 0x605c24f6 [0xa8d6f621a51219bb6c502b5b267001f0db05709337223bdb331f937eda0340a0014504559608ad6c525c4,0x110b64a7b4b9804f11278921ee899fb4810] 0x42b88846187f588462 0x2f4b786832019d93e5a0212d5a00e78c9175ae001570c709c4781a5191551292dd0c518f330e8ee5133e3f62960,y 0xa0309071 0x18b7666633599dcc57b47947c5038c12163acfde212427baf683b00c62414114120c4 0x10742012c42e8023282b422fabb805f3 0xd54eb9fb671e77d731c2cb6cae8d52707134b0ffdf3c3ad4f4bfdbadaa6dbcddff8b6b2658,y 0xa03a18fe 0x23667ba0c4ddab220f530f2da45007dc8a78e64866278b8883df683c721e407870c241579b730452584 0x9ea1e0423902108402085b1849a1 0x1d7d71c3ae36f3161669b65253e631c1317637c5f169475c4f168d6d5cef8c7e9cb475f5eb1ec0,x 0x4043825e [0x1eab2f69920eab0ad4b355476e094eb0e2042e441ea8e4739ec10163ad03501fdb1990d5c60b7304524c4,15180] 0x4200add9a92 0x153cbc41d53637967cd1eb99ae738c5f655d10ed99bba6324455b1c3bdcddebe74,y 0x40408261 0xc59333f66631d1baac64b305466ecd4398222fd0d620ed0266c4721eebd8fb411b912c031890504104120c4 4416813729 0x31750ddf2c55cfe6d950d6924391ae7ec1f7dd6324391ae7ed5351cef65a16c76,y 0x802c08f1 0x2da230d999d8c7a980411c1ea0208e0fb39f479d49000fcda107c8830012204 0x437611bcb88bc2272d8de5c45e1fbf61 0x1aa6965fe7b346bb57bd5d534b6a9979f5a35bff64de57ccf0cea967e216,y 0x602d2061 0x13ccd86223375dd7b065468505ee91f69ac1c8f5175e81a80ea240451492004 0xd040e81b8d01681b8d0604b3 0x3768fb7ddced14b06977acff82c8795fb9bbd2a56,y 0x402804f1 0x32de263d2c183b7692a86ee5140db0435c3b11235462400412492044 0xd030fb901 0x36b3fb1cae378596b7bccb3aaaceed62294,y 0xc02260f2 0x45dcee6035c20a06b842c1b61cea48441660fa20a306037b2604 0x3eaf0c4841890c3066060cb0840c1 0x2eaae6738f6fa95b56924f2691cbb949c16,z 2098288 0x1ad508628c4188b49187ec6d94b5b989a6296b04208 0xe1bb5262fdb7aa10,y 538450225 0x25e677b3b987b543f632474b41e790f204b890521c4 1505 0x12dbb6737554d14,y 538067697 0x8c989edaa60988421b910c04309052184 507585 0x146ddb52a2d3e6,z 531569 0x25463dc8465c02244 366976,z 557937 0x185615c8419c02184 366976,z 600177 0x15461e08416002144 366976,z 397680 0xb066e31a48 10592,z 329840 29465356 3392]
def d23:L:=[v 0x301ce21fe [1353,2441,2445] [1680,145] [] [0x41a3e85340a3f228c258241c009ec10e60c18ea66404114104158608228ad2c104d24c4,0x6b60824be0efa9ec1d941281dfa638810807c1ec55c2289b0791b61ec5c869e3803e512b73ecd420c0,0x7b0f7e8408202e920566a2aad999dcc17b041861044186b7454040988b0d6e8d80ec1d83b506c8a0145f0,0x115ec5e0021a46441b57be5f296ff0ad1e58d16b2270e81956416e9056e836e24ca08c9106fec500181ecbdd231f7ecfb2450,0x1b18a90c99a36d3b9460b906cd48504d3410a50208209a682146a339e6def95fbe4a8700131eead9fbd4be96e74,0x226834aa09a68200e36314e5933e51b362edb18a72fbd93323726e518a90c99a366cc060,0x7b3f65cfd01c50200c18674d341b4974d44544d34116564d44d26124b5c,0xc991c2991c2191e43fe81032da58a] [0xa242168972842192e50843c06d4c1c841d1621b0427607de800962a743885ce64b544a04227b942ed990022c1a6fc2f271042c6077f801133eb0ebca58d540a9c0681d5e0046e10b7802f109d4e1739842998d37e004840340eaf00603004c186c0c013082437004c2,0x3581085910859c0d1096e84ea92dd09d5c0d14c243455a8427903f76200233] 0xc296e580c2531f8ce06e1355ad914d9f815c3a83813dce240632a9146b413871459ad1427348cc48b4cac42d1da0ca845414364382b1c314f41885613123e9246f005c17eb1b94e2ef6340672fcd50e24f1d864168f1d101b0c5d8030a4ca502619b8aa83f0263f5c234d6609dd01f1947a0323bba73b479f5e9d68d8fe2e7c09d7287d32c53f746ea2f5454a9229619aa8ae2a5f90a3499de82ea137402e0aabc2c9ac295b830c487a18629f4096edd737026db080371532a90dae8efb659fc00ce4ef7aa0eb80c580e10e11e81410a34c03da03c4038e7f24d11989e4741ac8a28c024693b600823e84885a4cf5c80b24315065f08e5004381046daecfe52c02d9c405feb8b3956051e7a9145b9f7152bcdc0a0dfc57130ee59c7f475147d066ff49620168bc4472ba2b8a00268f58218ee499d8c4fb18c42d267e4e8560ec4ec555e5b9e001540055185212075,v 0x281100b76 [1590] [] [] [0xda5018240300fedbd82c822ed5982c62404104114957608208ad2c104104524c4,0x3e18608e3345a45242d8aaa40bdafc5b0edc50f61ce39803006080b1a640d007e686307121a00,0x1610866ed6d808cf790069cc15c63efd0f61a20a6f0dba14cca60bd8210f559b4a3349a1bd931840e2042,0x7b282b067235ff7bef6acffbdc7b1c7e0cf033d49e940a20b51b5034781e5971f883b68e4256d36501ace81b14398a6bd0c,0x60c5030d2833f7de51dc] [0x42a601508ca3e2b401198840110ac2044420901510818022318398856201a2108a0f86b757088e2401a210b00ac6669b40f0ad6e89e750a4422a1f1085804235bab8447b60b2d21446b757088f6406d980562,0x40110a008c94e29f108461084a55a27e2108c2108c9fe73777de9517b7c6ed8cf88341] 0x57e08d26cb7194db9691b2b40edc654240554189802a24d86fe07b3da0671e7d64873160a1638572fd6d96688dff3b6ee5a46dc76b3afa562fdf9b020c09dd356446b7ad9e85c450101044005fc7e0924404455e3a808090aa00802084297a1b680137ecb1e76b80ace59143c12d7c1cd4b1071d8f1347042130aab052bdf08d976edb07e852e10719c0ddca181c9b7addd88bb9fc063cfc434fe936edaaa67100454af60e43849c0a4db8ca6b48d96a180070e242c4a8adeb780aa3bc4c11449bd9883d07dc8b73e0f608035660a10730da04049608b78d61bc0005405531d389880a10710673b800dd44c24f85f98bd61bc762f42cb54498417f1c402f586f1d8bc0b19600636e176bc4801e478fd0a59110be0001536f11162bc061655b17b810a0,u 0x420aa0eff [0xd409ef307517541a3fb88a43380dec105b982ec24257982dac55d60beb0455d6dcc529c4,0xf4bdbbca526807b9b8329f0402502eb8e390908101f725cc5206ec477bef70cbfd401e83d7c5f2c3c746600,0xf9b976387b1e6a5d8e1d88f041be8c0f77cc458b6824ddb137e8c081236a98] [0x7fa4c2abf084235bb7b4216ccfa85100821054028110843c013110ddb0bc7f841042b35b1085a20845c015890def5bab7427570331500581084615bab7427f7006348492d0ddfbfa13ae8b756e84ebe06b688913add5ba13fb8206aadd5ba13af8027a4249e86f1add09d74,0x21544048421104340e0216c82b13036e20ba10824134c1082628207c48513add5bab8423db0040912144eb756eae108f6c0b2dc0c882108c2a882104c682b085a24289c6823147fcc0082a176d842c10559e108a434119ed105d08415,34225] 0xb78673a23ea236c6525cd6f5919800a8e9aeee7a6e78a6e8ec63408516114d428dd56c8c7dbc077be63408d1c05f5814242beabda4db8572a53c3c051a08318e4234c695f29d1735da102a3b6bf121cc9605583063386fd81a9656bfa6400c77a3c2977ea2de37077ab5543d77c0f243710930d6860cd9c3091a3838d1227e62ba2456df95b64f80009355f825ba721e797a36b1e4e02fd70032f3e2b5a89ce17aadc926ace1a79e7cde39676cbb293e40ed96ad0db9b82c59b697127fd6d5d50e56390b64cdd7be967d0a1d50670347016a01c7cd3c4f5d35e020e0a7b502e7ee834b02f28192a2ef68a60b8c114455372c63151d2066aad9296a8b426b9a910fd5a8f310ef17068ab8145b409e63fa8eaef5a7b7bfd912b6cdaec9efa0,u 0x2a0c40375 [0x2d017ca0b1f5071375369017a8fb04807001dafb747d9fb75fdb189010410410492004,0x17da40a07bf5fdba80a00d8c324d9431ab89216c50c628731720912788731f6c0c1d4142180,0x281b15508622c4585b1b789d30b1860a6f41e47d825edbd87b185003604c219531c684ebd85ac04b7014,52684] [0x8220e4011103506a0014c423609af006c7201a008ccc0f650cf84237eb1088a229838e16c5dfa085f6620f8c42fb3108c6210844b8448660cc4c0680412328f8efbdb8890ec1fbe0179a6c887ec19ae0129236981bc50c191b57805f6f65dc16bcd027084702620eb0653804a8,0x4a111ed832d20ba008c84220ae111f182e13] 0xd3311f49cfe5b5a01a8471e16e0210ddd8aa88c48714dcd0a115e3fbd96e4399c0460859fb743053b9ce48c8418c0558ec04077ad5f411304337cde9d88e94db9820600d1ee7e344f565b7348e4d36f43c1a6f500f6964b09d8bf06bbf4ddc33b7e14bab8b072abe1762f003bcc6203d47b9084c681e8ded74569d228f701f39ed8b42b06e901d2be020d37beabb8218b730a0501a5314bb4b4dcda44374779f66cba028e78e1f8747802638b08abd00747aa1512da3c479f4b18a3fc90316694142d389eba6156f0d8c0,u 0x2a08e1cff [0xd401e83d7c5f2c3c7075107a0f505078f88a433810c245e60b6b157582fac1157582dcc129c4,0x1a80bbe600c39837cc4dfa30205edde5017cd0bce01aeb4a3006071c8484080fb914b187b8923bdf7b86240,0x79b97638f352ec7820c89b1cc] [0x33af086cc0158c21184410b04108b802b15b1085ac013cc0c842192dd5ba13ce686edb210a9dc0a84222a1bc61348108890927db1085ac0d6d001605103b5bab74279d16eadd09fd3835cd6eadd09fd44486d6eadd09fd44488d6eadd09fd4,0x15842107005720ba1083802b9842d881908442] 0x19724b807f06105569f3cba281ee7025808f5800236c84b1bda72e0f5d380774f150d56712870e15dafd7347bac095823de062b6c84d19f9e5a369435faddd3c7fac0948f20617c89bc6b6c9b69267fa4cf9831cd2202a239dcb478399e3fde4f73d84780ded9bdf6314c0a1d459078139471c602e0ee454c15180a251f761805cb3cf929d39e79ee53038ef9d2cd92bd70992246d53402e7caf65a91861a057fd6be9c18c01408c000db59e3df55b2694e0286d17ddbb7804160,x 8062569086 [0x13c45ed6088b40d78b88228530441906c033b7417e6c6640410455b62b6304104524c4,0x305fa5ec32421fe72301acbd8437866fa8725881a093c1db8253aeb0e204236d0178823d7d0e64c434cbc1615c0,0x2873c411b60cf7d9a50] 0x21586468391104210839160674410a428085225042910a0be173d842a9add6e211c58195a21a26b75b8847160656b7a5410a46b75dc84726071e8b75dc8472600ae90847add77211c981d1aadd09a92 0x2ef5b1759811afe98fe302cc88062218c8a4b0c0d6ffc7944b1ed8e4cfade36f12042e72292011cdba3f940b3318e796c1aad0e9608630ad3a06c8a66efb362003865b0eab43ac1b1ef3cbee9d8c45cb385f7e72b5150de0513cb80be252c506f06e21c75276da0d7112c35262860d62631083040dc44f4dfd67890eddd3b45f1eb592,x 4837215218 [0x1d0a20129c71e808403ee5018830d60ab90c43f2073ef917541a390ec0030c2404d5a60824b530412584,0xa5c8e1cc8f041be8ceb6773054e57794] 0xe4c442160e4ca144eb757088f6c165ac3b5c0211009108842e8f10b646828454e6013481088402 0x186d515c241517961c86f7705e7b31d09bc3085f839d0886275a40a178c418962a8fb745dcecb737cb0db90c36b91e120ab211ac4438cfb0840ad12d9017a4f443dcd171d5ac8244c37345f1f0e452b95b9334d0,x 0xc0601175 [0x3a5d7b0b983a1444500cfd5431936a252c6082173acfd8281c72f60923200c017726240410490452004,0x74ee68280b143988b50709b8cf4bdc6bc3da7b005087d8] 0x2f0883ac02f117bac41d17b2fce25e505b05a3805551081805f2f65d87732 0x1590570ae921e52c0b12e7053bf00046084723c918df4225f0d708e77adf26bcc71c0cd08a263c616abd824683c688d8db621434a4138a86d533f33d54c1df28a8410,x 0x8054295e [0x276ded6d6159bb2a40e204201f2030e7c82d0432f1cc1c7300602c31a0b1d39907004c1eea243455a608ad8c125c4,0xb1bdb37185ee51fbb8cbd87b0d10] 0x85a19e615bb3ce4b7679f3bb3 0x1b44db84f22fd0b159560e39c385d60098da78ea2b1cc3c276eba531cc265abc85aba12be1750a01a832cb24e243a4860118718c10,x 0x804e8161 [0xeab098c2dba2a3a364828561f40997b171d43d81bb45c82b75ac0587b2f6803f21e400410410452004,0x2a96c398a6ac25950c] 0x2f8a0e0507c32061 0x39ae7b1b414695f1603ab3a215258f26b5b930df2de558c5258f27b7b92edb4716ad985b5fa1983356dbca174da,x 0x6055095e [0x1a20ded5e609da3b6054c0253ae38810bd159882b73ec0588b414f85b348630201b189010415d66b5b14524c4,0x398a36a98ebbebbeee31910] 0x2608662c2012dd9832 0x1a360e14244182b3c95157d52ee33c8bcd0dd654a2528d14241045486f1477f171e321aa628318e0b08712f2d2,y 0x803c09f6 0xb1be8cdc626cad9a18207731038810807dca03136e6434f1d878e0a7b9f7ca0f1d39907004b99155b6dcc125c4 0x215856e89e72881d8aaf21747885b2 0x3bb5f879d936f8c393ad711699573cbf6b4ed6104445dcd18ffa9573cbf6b4ed6105bcd5a740,x 0x604a915e [0x6a0283aac26b058f530094e38810807c12d5497c9831621a67ec33f4e760f94f60a00dc1590c60318909596dcc12584,0x37189eec981b5850] 0xa9915bb3a24b767473553 0x387934573963a66c0738c3a5d1a0188299611473aad6d702ca6504445db23121f91560,x 0x80482c5e [0xf355106f6b730d0a115c207102100f8fd8f3e414e6124350fd887e1cf818f34163913004c19010455c608ad8c125c4,0x137303de8b6510] 0x1988c2288118452a9c1 0xae1eecfd6cb4d4b6f0779e344d85bdb5d023ca6c550244cfb2bddb416ea3394f2510,y 0x6041817e 0x6a995cc1dfaa8a1ab7b57d87814c02538e2042f71e4bd8b90d39f2b762f537d414c0806c624057992d6c52544 0x8401889e108421 0x5cf271051945666338cb56b59fb59d315970d1db579d6195be477b6eb8b694,y 0xa0321471 0xb445b60c441d983ef656a908fb0f6c94b0823dff65ed029e44481302404104d2084 0x5c58110882ca449161034ca0c094861 0x148733d7b77999492c2adf3678e0d6195fdba795beb664f99b44ad2a96,y 0x602d607e 0x21620d36414f520710212d3047a8a901ad835e34fd186b40d406262b5324524c4 0x25108591863e1 0x18e6d6ce1c55a94572e35dee6b6b4d777ba9b1b2,y 0x602411f1 0x6217b69b7cad645dab20570bc4c3bd805727a932d85ce648f066a126049891520c4 0x4a704c050fdc21 0x2b14b3ccbf2ebbe3dac52fdf2285bd9b68,y 539429417 0x16d9b0c6f6a83036de59b2a22282f7e88b232045a06a03a890104520c4 561 0x6eef2becd56115b1fd7dd7f37468,z 2097776 0xd8eb04622ce59b0c2a64cfa99dac0131076803f4a08 0x3abaad067c9b74e10,z 1900656 0x1cf104626cdd9b0c786cd718d8d48da4b04188 0x1fb6af1dd975590,z 787312 0x1b99bb371928303ad148 0xb5b1c0,z 797170 0x2c46a44b6210e037b2604 0x7caf1c0,z 533745 0x25e63208466002244 366976,z 558705 0x1ca61d8841d8021c4 366976,z 606833 0xca6154840d4020c4 366976,z 461169 0x391444dc020c4 10592]
def d24:L:=[v 0x3413611fe [2438] [] [] [0x2684b04104846003da7b05905b9821ed9db18901041141056582092d2c10412584,0x34fa28e34475f25ec11623bdffb61e7e200c018eb1681934fa087b411f81b94114d21c80,0xdec218833bd844105099a32a6b4d255264b03d83c83b7441c02815b182092f860129d71c008403eb7a08,0x74ecf64d6d33549d885eda1439c210cd5a48cf47dfb3ecdb51e410a66e03f43dfa182052e944958237518,0xc393c3b13e30628186f7d007c81bb7d0060ac19c6cde93bc737836c0db52da502492d466dfbd886c7ba7734] [0xf70f80153a0f1981d2abdb8e832786ca7848bf86d8a01038bc015284108450103bdc96e6c3a18ae2913882a4f10427e08398102d85d07c0845c01352b088215302df40d95c211301203429944213b04033085b11a06c0684206009a8862380d0840c01350c10a8460854c1160e02f75baca423db034155ba13fa4b7427f704213,0x2e8854cd17af28e6e44107782cef1d4a6d19004ab08421085817fa2d103f09e73085711042b9019084020857c012c9e69f5e3bc50878421b51842c7805dc019da] 0x11e0dc83c398e6b5b445fec54ac7e50255dd1c5d0dbeae83798f5b379c02de74598c3fbf91a71541852a489d047c132cac347db98634729c0a2ae4405f596831636a3e1d57c1f57022ab689179f591000c181af80523da334a5bd94009b62203111dfa08192af82136ec1020b8485eaa5b487390c4cbd9e8c666df52c038e00f397043823630439081bf9e909099b52e635e46ec8919018c813f4f60b7bc581912004e54e3d283c10f079c3c8db3e977ab0f1382382b59b4676f19e00956b3b4001362ad5f4279e05122f2d3217240291f11ad5f017e3ed58c829d2e0dac18ad089ecc26ce4ebdd41e087822c3c4f9faa7028ac707878b0f7a959352e62ab26a27c3436ade81ade33f78911c7720324d5791bd19823dbc0d958b054a9637c7b1021c1ece7a192e2aab909119e0f0f17e0ab65e90a3a98446e70c113966234fe6b7e28bd9f8280a14f5122dd6582998bad13d667ecba890d2db6160,u 0x460f10b7f [0x75e4110641b00dec105f9b199015e608a2b5b1455b628af4c15e608a2b5b14528c4,0x164164164151c0302110bc510d6aa4446fcadd8be163ec35b06bf5c441cfb01618d10d681af220c0,0x192042c13416262ba354d951d75d049982cb6a8ed62b6b14a5c01759057982cba624a,0x7ae157ed967fea855f873178659fc75fd0733717499bedd77d7712739ebe87b0d10] [0x2e8421600986178f88c10cc8178f88c10cd81b6280101a1084619c39028842160098bf342e841f980270add5ba130661743842c9002ec70869395a034214ce1685e3e60866c068195b2dd5bab84238b01a0076d03ffadd5bab84238b027b60026183dcd6eadd09cb4,0x608662004c10867c0130821b3004c20ce1c21b3004c3086cc0d98a027b0c79c2148d410cc423043318421081908422121e4eb756ebb908e4c0e3dc2e842112dd5bab8422f301a150a97cc10cd8026a20fae11c580d00394,0x41f8842b080d08562] 0x305712a2cdab58d01971b8b076d5bd29f8e0fa4ae57f92ddec100015824e459fbaa8e1c5ec6b03f811e5bb7f218e4b1bf7b1c416a4e33a05ee583e322f72588c304582ed0aadbbf69026de3417f9454474d6b0b48044bfc425e75a98934ad792e7cb297d7f8c951d4409b69b3c28335bb92e65c094fa4861cdd3c3f89eb95408a06f70a5fa74dac481db2b4506b8e07d7070ee573758907b6568a19d34b71d1fad07591872ad7450ad12ad74408b8fa1b8703db03a2199aa08bea5b1861cafdccc94d718e3048ded07f014359d3f2c433fbc8cf222670faaa3b39cb2bb2a2a688ff81690f5618418ad5e40a3eb8aceaa0b3480c4988066e4415a98a3c3c4058cd3dced748210ffe4cbce86eee4d2bdf0c4cc3029f4daeb48b7dc56b9dafb487f7265e4050943bf631b812020085fd1536e1f522ddd10efd8c8617f454c8056baa416949d7adc4c5bc73d661c1113602007974a6d4,v 9145686366 [775] [] [] [0x13425926ca08f3f5d0662900e03a1efe1fae0240510455860920b4304104924c4,0x1650341ad4d124f0c0253ae38810807ce8a49cb1755425aac64346fd897e12d52b7ac2bb7541e40,0x2fb637e87b4f6b8c9f4319238fd0f6022066cd5f22cea9c200ee1816c08b0431b3a0ce953d19d365268,0xa4ddb7a938c684e71a9336d81c2a414a0550a33e008f52b8790d7ecbadc97434d4a877df4f7212f0d32b69b2ded60362873076ed2a0d6d808c,0x1418fe3862a186e40182b9790060afdf401c527d8e1c20] [0x10b582a142d60444814306830ac30ada0592a18562542046104d4c8a158ea778432542e84e3f42312dd5c321d999a3a1189d08d8db9add9cb2,34225] 0x55cbd51f74c9b056174e1dfcf80c68e27eb22618e28e0c7ab900004a06411e7abae871ef589901831098208062e00020089000860b12fc21ca41e9600c30aa200989d895dc16b9b63370f63b0000020e6aa5f803d1c1028016d8391b0178f1854c4cd3810f02ca7f0700eea86459aee08b0b076c0b80bceef014ec8005e5540048f9dda103ce0eb03af5c2970c41bf5709834c4dbf390962ccab21dd645e8c3a034871a48d56337c7b359465bc49a48e57ccbafa08774b17a30d7e80d8c6923950ee574089b6337cd020cbc65bc3f2c0ab62081cd84ba30d7c6c0649a48c734fe2c44230d31a4151b33d6b143861018c69053ec4ec8404469e53a94960,u 0x340d206fe [0x2e2087b0411d640c00cec1641e57d82ec2404104104958608209acec10412584,0x75c7002100fad6421821ac89a272c10e60e477b6627b0d3c1d4018baa03817693a88b1c680cf221c0,0xc0602c318382fdf7d1f6082008c658252d0da36c1ab845e3692a9125830d90439ca686e60824be1804a,0xa049f050e708436c181efd94d0] [0x3042010010845281add095f5ba1373816c2bfd2eb759484866074ea004211703a630856c2e80169e510854c0fd4e081f4289d6eae108f654289d6eae108f6c0b2d4216c5ee47532a1440f1981d3b06f860442104d6e84fe92dd09fdc1084f00a91084134286f00a9108414,0x108e210aa2009623347842a10801049ee4b19a3219a3c2140821104681b004b208561] 0x146cf0297009ec6c02796ec8640654e3a20cd11321b4267d6cc766b5c4740cb419c096cd1e01dcd0304dce04f098fa18eab851d12231c865600c65ddd645764d4744cdc2a5bd8019afe101dcd031082250701b12231c86519e562ec1dedfc454d9e6ad8d04d069aa5de878036008d4da0268d0c2ebf936d4b07cf000228c281ec6735ff81180d58c2bd1f34e6ec1dedfc47649c933e294415420dbe8ab03b0364282cdb3711d2d94006b45b765655b53f68f1db5c1d40c599741bf26ac0cc0d4282cdb37185770e02f86b53bd12125acf59e47d2acb1d94648d4a5fc56d12187155d94ef4f5ac401cbd490160,u 0x3009b297f [0xbdd0334e992c1af44adcfb01618c49a06bf50d61cc8380179820ba89095d6ded85be36066b5304d28c4,0xa2678c34405e5da5211b28543732a306e60a0128164171c030216a18c098e33823bdc507e083e6d28efb660c0,0x506bf2e7479a8137d18497b9c6eba28c95450] [0x153b8421e06b26290d85120421600acb0c97c212e87978bd3ba2f4268f00578bfb234213cc82879083b386c3c68375bab74279d468375bab74279f03a7583dfc522f5bbda4cc8422b2dded26642117038b55bab8422f301a148a3dd6eadd098345bb9441f8301ea45bb9441f8301a03aca8193add5c21179b0075982ddf08592086d1,0x210c421a8421104288422e00ac6674288422e07a28184c107c6034215c82a7708432] 0x63454636c0cfab0bb8a2d0cbb485033477eeaf17e30411b342a4fdc02f43ba16758aba7e0779da1c6cd92033d59065599ad05721d79ce81e0981df540b75d0695b460791dd04d0ef41be04ad2968c6ca5863cb16a6868885ddf583465ac41bf80aceefac4a9279d6d086eb0d6e282ef8d8269cdb01d6ba29c6a9439d441d0846d83eecec3b81e8a877890fdd59b38d17a0700348800adfc4f810e7c4c4b10dc58b3152fcc4c8296ea2571439667e55178eb195cad5b4,x 5913183857 [0xb30590f66f288bb145c4e0812778c7d8282c71b7e82090ae003bef6ea240410413412004,0x54ed68284b15109708431171ec2c650b296aad0c4db346682b1a8b258cec1dfac8a3d48] 0x13a81067c22110614309418c42210846111cd83f32180388442006e32006e4766f340bc211ba180555 0x12dbd75dfa922cab448f2b3709004b757c0d3dad9e32d7c1db502f45dd085f0169101615b16486389002f40019d28091e0190ab41dc3344800150b93204470f8e0d0c0eceb4481e331785337257901d0a30aba41c0f70405d1e2d129d05f05850574af374610a969b3b0870d0,x 0xc0540a5d [0x11acbd87b0d1095768ce461a451a4b1d74ddbe282f642f1144180b432045d7b10683afe486700104104520c4,0x12c51b608c459bb37181ef55910] 0x18383839820960e6096583bc20102a88850232 0x6b660e7a4b05ab61b721f1e03aba2b96527dcb47114427118571d880439ba4af6589bad6cb81c2b7caec969260f1e4909dd345018de08151d5fa44e25a764c87a6f55ca31cfb874d16a18d4377c730,x 0xa064187d [0xcf18a081b096281b287e84918803de649eb15036e4fbc97320a007f70c3b189010412412084,0x1b1790c608d95988c3f75ec018fbf52440c0602d89b6014692c] 0x10440154420eb005520844c0178a16c308442 0x2542af390f2450685e1d9efb473a46105392de85f20001ba327d81bc84bdf7fc56397000d2a8b42d0d0b06694632fac06c8523ae000ad5345a36d873cb8ab40df71112fb5e144b80,x 0xc0522871 [0x4060104707a8e83125948a015ca0cc10a618c099630e61246f304634c7da051d69903004c09012490412004,0x3a06c75933376b6c0461937a98] 0x8bc1240d88bc21068221187dfb083441 0x21adb638d41b51c13f10fae53f4c1d41b810c2c9c0f880332c11ce05ebe19d9869cfb34a1de586164e07c0e658233bf82d6ebc326c36483145208c98,y 4298647794 0x9b9864db1adcc0ab961a52586aca0d003ee43d8f3106f0400317f1b0f1c5461406060b6b04125c4 0x4d186ec221187ec9f11e33291827d4329588472c477827c2fae987f5c13e9fc5a1 0x2da55cdd94bbdb637ac6518506994bbdb6377663384546da4f6b695737578f8dc7bd62da55cdd96f2c516b9d132b693d9f266,x 0xa04e5071 [0x87f9dcc08bb072ac102665a865d81ee91426322608dd5469f2a81918cc5da073d259241b01263b1890114920c4,0x5b49db85419b8c97d8] 0x8845def7183b8041492222fb07de6017c5ac805f2 0x577c6dd586642d804757d91ddb8b28e0bcc2c7049ac5ea437a651c19d33d9d5fbc928649b717c16e028dc35ecf7321c0,x 0xc04d0271 [0xaa68ac6c24344958142560b1a14134fbc883f4318a1cc1c8ed6088b40d78242b80ea240451492004,0x642582bb56d9b0c] 0x2c350c286100a821c48612a094181 0x701ae92c344d0389dd88a388e5e6ea6451bdb2c715726ecaa7c0310548f036cfe364d2c3145cb3bd76967c58,x 0x60486061 [0x3766e32156019c2dce85019c2d62c2894558ebf4adfbc9a0a40db1f71cd01a071d7d903204c09012410412084,0x852b3590482c81dc40c] 0x4458405823f81 0x39a61f73df2cd440f29747065e96d5c1a65562fb8b4706948af6c5348cd2008c2ba1241,x 0xe04c10f1 [0x6919cb7b1a6d4b00aa66d7d8ad6a80abc9235f6d7d968ba973992005ef32469a0d3c9225000452184,0xdb5359080ac951465bbcc] 0x2a097a3e0c8d93c4876034199b735af4c871b3832d88d2c1039e5c7c19917373c2f7103aa1 0x7ef538915943e5f0c82be6adaf4d10a3ce88286d389ea4a0ee88c69412a378d339d294545a,y 0xa03f285e 0xeb7699e925ef4587b4d10327eace4620710210635262a477b6617e28bc712681af2c641c00ea2404d5a64b632604 0x9ac1341f102b0add9ad27e01 0x9cb71a91d33f0adf24395410aaf869dd10d5d7184d04414166e365a3745079b7252,x 541854045 [0x3d0f7e9fb5c63efd0f63ec04402d607dbfb2e6a0a878e94e61244fb421f8fbf4fd900e03a89011411492004,0x3587314634cad9b8c] 33761 0x2c8c5644d46c872a6584b1c1933d0b279d2439742aaaab487,y 0xa0274071 0x90ed5a18e0d12a6a7a89ec2987b0821183fea0a6031890504520c4 0x4d104cd209344c7b311344c7b4143941 0xaac6cc3cecc5bbdec1e5e766a4b333cb99b525c75e76aa16,y 0x402006f1 0xd8327dadec7b34dae5269b0499311e4d095e434812a242412144 546299233 0x199b5d7fb54c771b99b7afedfcb385ae54,y 539233097 0xd830d1fae530ed28ed585cc498f32621178e090ea03aea240412144 10145 0x157fafc4696bb309d6ad9476e56,z 1974384 0x6dd1564cce59b0c607d6ebd85ac3b2ec9b4248 0xbb8fdb24b777569d0,z 1840369 0x464caf6d4b12fa92873f5fd84918a313c8290152084 0xfd9f4b862d5d90,z 876657 0x8b79bcc362824520c4 28561856,z 797938 0x2c46a44b6210e037b2604 0x7caf1c0,z 534897 0x3e8c8158421c02204 366976,z 561521 0x185615c8419c02184 366976,z 393712 0x41be8c7518 10592,z 399472 0x306d830188 10592]
lemma b20:Q2 d20:=by decide +kernel
lemma b21:Q2 d21:=by decide +kernel
lemma b22:Q2 d22:=by decide +kernel
lemma b23:Q2 d23:=by decide +kernel
lemma b24:Q2 d24:=by decide +kernel
lemma c2_ok:coverOk G2 ((d20++d21++d22++d23++d24).map cdKey)=true:=by decide +kernel
lemma g2_ok:TLB G2:=main_of_coverOk G2 _ c2_ok fun e he=>by simp only[List.map_append,List.mem_append] at he;rcases he with ((((h|h)|h)|h)|h);{exact chkL_sound b20 e h};{exact chkL_sound b21 e h};{exact chkL_sound b22 e h};{exact chkL_sound b23 e h};{exact chkL_sound b24 e h}
end DS
lemma only_two (C : Circuit) (hm : Monotone2 C) (hs : C.size≤18) :
  ∃ x : Fin 10 → Bool, C.eval (List.ofFn x) ≠ graphFun (edgeGraph 11 gE) ∅ ((2 : Fin 11).insertNth false x) := by
  classical
  by_contra! good
  apply DS.g2_ok
  refine ⟨C,hm,hs,?_⟩
  intro x
  rw [good x]
  exact uO (2 : Fin 4) x
end DataSec
end PEqualNP.Outside.L_meta_18560_aux



namespace PEqualNP.Outside.L_meta_17397.Alias

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.TopForm PEqualNP.BlindGate

private def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i Bool.false)]

private lemma foldl_step_len (gs : List Gate) (init : List Bool) :
    (gs.foldl stepWire init).length = init.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, stepWire]
    simp [ih]
    omega

private lemma foldl_step_getD_lt (gs : List Gate) (init : List Bool) (w : ℕ) (hw : w < init.length) :
    (gs.foldl stepWire init).getD w Bool.false = init.getD w Bool.false := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, stepWire]
    have hlen : w < (gs.foldl stepWire init).length := by rw [foldl_step_len]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]
    exact ih

private lemma wires_eq_foldl (C : Circuit) (inp : List Bool) :
    C.wires inp = C.gates.foldl stepWire inp := rfl

private lemma wires_len (C : Circuit) (inp : List Bool) :
    (C.wires inp).length = inp.length + C.gates.length :=
  foldl_step_len C.gates inp

private lemma wires_getD_input (C : Circuit) (inp : List Bool) (w : ℕ) (hw : w < inp.length) :
    (C.wires inp).getD w Bool.false = inp.getD w Bool.false :=
  foldl_step_getD_lt C.gates inp w hw

private lemma wires_getD_gate (C : Circuit) (inp : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires inp).getD (inp.length + j) Bool.false =
      (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun i =>
        ((C.gates.take j).foldl stepWire inp).getD i Bool.false) := by
  have hsplit : C.gates = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) := by
    calc C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
      _ = C.gates.take j ++ (C.gates[j] :: C.gates.drop (j + 1)) := by rw [List.drop_eq_getElem_cons hj]
      _ = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) := by simp
  rw [wires_eq_foldl]
  conv_lhs => rw [hsplit]
  rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  set pref := (C.gates.take j).foldl stepWire inp
  have hplen : pref.length = inp.length + j := by
    simp only [pref, foldl_step_len, List.length_take]
    omega
  have hlt : inp.length + j < (stepWire pref C.gates[j]).length := by
    simp only [stepWire, List.length_append, List.length_singleton, hplen]; omega
  rw [foldl_step_getD_lt _ _ _ hlt]
  simp only [stepWire, List.getD_eq_getElem?_getD]
  rw [← hplen, List.getElem?_append_right (le_refl _)]
  simp

private lemma wires_getD_take_eq (C : Circuit) (inp : List Bool) (j i : ℕ)
    (hj : j ≤ C.gates.length) (hi : i < inp.length + j) :
    ((C.gates.take j).foldl stepWire inp).getD i Bool.false =
      (C.wires inp).getD i Bool.false := by
  have hsplit : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
  rw [wires_eq_foldl]
  conv_rhs => rw [hsplit]
  rw [List.foldl_append]
  have hplen : ((C.gates.take j).foldl stepWire inp).length = inp.length + j := by
    rw [foldl_step_len, List.length_take]; omega
  exact (foldl_step_getD_lt (C.gates.drop j) ((C.gates.take j).foldl stepWire inp) i (by omega)).symm

private lemma wires_getD_gate_full (C : Circuit) (inp : List Bool) (j : ℕ) (hj : j < C.gates.length)
    (hrb : ∀ i ∈ (C.gates[j]).inputs, i < inp.length + j) :
    (C.wires inp).getD (inp.length + j) Bool.false =
      (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun i => (C.wires inp).getD i Bool.false) := by
  rw [wires_getD_gate C inp j hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact wires_getD_take_eq C inp j i (le_of_lt hj) (hrb i hi)

private lemma wires_getD_ge (C : Circuit) (inp : List Bool) (w : ℕ)
    (hw : inp.length + C.gates.length ≤ w) :
    (C.wires inp).getD w Bool.false = Bool.false := by
  rw [List.getD_eq_getElem?_getD]
  have hlen : (C.wires inp).length ≤ w := by rw [wires_len]; exact hw
  rw [List.getElem?_eq_none hlen]
  rfl

private lemma getD_append_last (l : List Bool) (b : Bool) :
    (l ++ [b]).getD l.length Bool.false = b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp

private lemma isAO2_gate_props {n : ℕ} {C : Circuit} (hAO : IsAO2 n C)
    (j : ℕ) (hj : j < C.gates.length) :
    ((C.gates[j]).op = GateOp.and ∨ (C.gates[j]).op = GateOp.or) ∧
    (∃ a b : ℕ, (C.gates[j]).inputs = [a, b] ∧ a < n + j ∧ b < n + j) := by
  rcases hAO with ⟨hao, hrb, hlen⟩
  have hmem : C.gates[j] ∈ C.gates := List.getElem_mem hj
  have hop := hao C.gates[j] hmem
  have hl := hlen C.gates[j] hmem
  have hgat : gateAt C j = C.gates[j] := by simp [gateAt, List.getD_eq_getElem?_getD, hj]
  have hrbj := hrb j hj
  rw [hgat] at hrbj
  match hins : (C.gates[j]).inputs with
  | [a, b] =>
    exact ⟨hop, a, b, rfl, hrbj a (by simp [hins]), hrbj b (by simp [hins])⟩
  | [] => simp [hins] at hl
  | [_] => simp [hins] at hl
  | _ :: _ :: _ :: _ => simp [hins] at hl

private lemma build_prefix (n : ℕ) (v : Fin n) (C : Circuit) (S : Finset ℕ)
    (hAO : IsAO2 n C)
    (hS : ∀ j ∈ S, j < C.gates.length ∧ ∃ w < n + j,
      ∀ x : Fin n → Bool, x v = Bool.false →
        (C.wires (List.ofFn x)).getD (n + j) Bool.false =
        (C.wires (List.ofFn x)).getD w Bool.false) :
    ∀ k : ℕ, k ≤ C.gates.length →
      ∃ (gs : List Gate) (rep : ℕ → ℕ),
        (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
        (∀ (j : ℕ) (hj : j < gs.length), ∀ i ∈ (gs[j]'hj).inputs, i < n + j) ∧
        gs.length + (S.filter (· < k)).card ≤ k ∧
        (∀ w < n + k, rep w < n + gs.length ∧ ∀ x : Fin n → Bool, x v = Bool.false →
          (gs.foldl stepWire (List.ofFn x)).getD (rep w) Bool.false =
          (C.wires (List.ofFn x)).getD w Bool.false) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], id, ?_, ?_, ?_, ?_⟩
    · intro g hg; cases hg
    · intro j hj; exact absurd hj (Nat.not_lt_zero _)
    · simp
    · intro w hw
      have hwn : w < n := by omega
      refine ⟨by simpa using hwn, fun x _ => ?_⟩
      rw [List.foldl_nil, id]
      exact (wires_getD_input C (List.ofFn x) w (by rw [List.length_ofFn]; exact hwn)).symm
  | succ k ih =>
    intro hk_le
    have hk_lt : k < C.gates.length := by omega
    obtain ⟨gs, rep, hgs_ao, hgs_rb, hgs_len, hrep⟩ := ih (Nat.le_of_lt hk_lt)
    have hfilt_eq : (S.filter (· < k + 1)).card =
        (S.filter (· < k)).card + (if k ∈ S then 1 else 0) := by
      by_cases hkS : k ∈ S
      · have hsub : S.filter (· < k + 1) = insert k (S.filter (· < k)) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
          · rintro ⟨huS, hu⟩
            by_cases huk : u = k
            · left; exact huk
            · right; exact ⟨huS, by omega⟩
          · rintro (rfl | ⟨huS, hu⟩)
            · exact ⟨hkS, by omega⟩
            · exact ⟨huS, by omega⟩
        rw [hsub, Finset.card_insert_of_notMem (by simp), ite_eq_left hkS]
      · have hsub : S.filter (· < k + 1) = S.filter (· < k) := by
          ext u; simp only [Finset.mem_filter]; constructor
          · rintro ⟨huS, hu⟩
            have huk : u ≠ k := fun h => hkS (h ▸ huS)
            exact ⟨huS, by omega⟩
          · rintro ⟨huS, hu⟩; exact ⟨huS, by omega⟩
        rw [hsub, ite_eq_right hkS]; omega
    by_cases hkS : k ∈ S
    · obtain ⟨_, w0, hw0_lt, hw0_eq⟩ := hS k hkS
      let rep' : ℕ → ℕ := fun w => if w = n + k then rep w0 else rep w
      refine ⟨gs, rep', hgs_ao, hgs_rb, ?_, ?_⟩
      · rw [hfilt_eq, ite_eq_left hkS]; omega
      · intro w hw
        by_cases hwk : w = n + k
        · subst hwk
          simp only [rep', ↓reduceIte]
          have h0 := hrep w0 hw0_lt
          exact ⟨h0.1, fun x hxv => by rw [hw0_eq x hxv, h0.2 x hxv]⟩
        · simp only [rep', hwk, ↓reduceIte]
          exact hrep w (by omega)
    · obtain ⟨hop, a, b, hins, ha_lt, hb_lt⟩ := isAO2_gate_props hAO k hk_lt
      have ha_spec := hrep a ha_lt
      have hb_spec := hrep b hb_lt
      let gnew : Gate := ⟨(C.gates[k]).op, [rep a, rep b]⟩
      let gs' := gs ++ [gnew]
      let rep' : ℕ → ℕ := fun w => if w = n + k then n + gs.length else rep w
      refine ⟨gs', rep', ?_, ?_, ?_, ?_⟩
      · intro g hg
        simp only [gs', List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · exact hgs_ao g hg
        · exact ⟨hop, rfl⟩
      · intro j hj i hi
        by_cases hjl : j < gs.length
        · have hget : gs'[j]'hj = gs[j]'hjl := List.getElem_append_left hjl
          rw [hget] at hi
          exact hgs_rb j hjl i hi
        · have hjeq : j = gs.length := by
            simp only [gs', List.length_append, List.length_singleton] at hj; omega
          subst hjeq
          have hget : gs'[gs.length]'hj = gnew := by simp [gs']
          rw [hget] at hi
          simp only [gnew, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · exact ha_spec.1
          · exact hb_spec.1
      · simp only [gs', List.length_append, List.length_singleton]
        rw [hfilt_eq, ite_eq_right hkS]; omega
      · intro w hw
        by_cases hwk : w = n + k
        · subst hwk
          simp only [rep', ↓reduceIte]
          refine ⟨by simp [gs'], fun x hxv => ?_⟩
          have hlen_ofFn : (List.ofFn x).length = n := List.length_ofFn
          have hrbk : ∀ i ∈ (C.gates[k]).inputs, i < (List.ofFn x).length + k := by
            rw [hlen_ofFn, hins]
            intro i hi
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl <;> assumption
          have hgate := wires_getD_gate_full C (List.ofFn x) k hk_lt hrbk
          rw [hlen_ofFn, hins] at hgate
          rw [hgate]
          simp only [gs', List.foldl_append, List.foldl_cons, List.foldl_nil, stepWire]
          have hplen : (gs.foldl stepWire (List.ofFn x)).length = n + gs.length := by
            rw [foldl_step_len, List.length_ofFn]
          rw [← hplen, getD_append_last]
          simp only [gnew, List.map_cons, List.map_nil]
          rw [ha_spec.2 x hxv, hb_spec.2 x hxv]
        · simp only [rep', hwk, ↓reduceIte]
          have hw0 := hrep w (by omega)
          refine ⟨by simp only [gs', List.length_append, List.length_singleton]; omega, fun x hxv => ?_⟩
          simp only [gs', List.foldl_append, List.foldl_cons, List.foldl_nil, stepWire]
          have hplen : rep w < (gs.foldl stepWire (List.ofFn x)).length := by
            rw [foldl_step_len, List.length_ofFn]; exact hw0.1
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hplen, ← List.getD_eq_getElem?_getD]
          exact hw0.2 x hxv

theorem main : ∀ (x1 : ℕ) (x2 : Fin x1) (x3 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.TopForm.IsAO2 x1 x3 →     have x5 : Finset (Fin x3.size) := {x5 : Fin x3.size | ∃ (x6 : Fin (x1 + ↑x5)), ∀ (x7 : Fin x1 → Bool), x7 x2 = Bool.false → PEqualNP.BlindGate.wireValue x3 x1 x7 (x1 + ↑x5) = PEqualNP.BlindGate.wireValue x3 x1 x7 ↑x6};     ∃ (x6 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsAO2 x1 x6 ∧ x6.size + x5.card ≤ x3.size ∧ ∀ (x7 : Fin x1 → Bool), x7 x2 = Bool.false → x6.eval (List.ofFn x7) = x3.eval (List.ofFn x7) := by
  intro n v C hAO
  dsimp only
  let x5set : Finset (Fin C.size) :=
    Finset.univ.filter fun j : Fin C.size =>
      ∃ w : Fin (n + j.val), ∀ x : Fin n → Bool, x v = Bool.false →
        wireValue C n x (n + j.val) = wireValue C n x w.val
  let S : Finset ℕ := x5set.image Fin.val
  have hS_card : S.card = x5set.card := Finset.card_image_of_injective x5set Fin.val_injective
  have hS : ∀ j ∈ S, j < C.gates.length ∧ ∃ w < n + j,
      ∀ x : Fin n → Bool, x v = Bool.false →
        (C.wires (List.ofFn x)).getD (n + j) Bool.false =
        (C.wires (List.ofFn x)).getD w Bool.false := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨j', hj', rfl⟩
    have hj'f := (Finset.mem_filter.mp hj').2
    rcases hj'f with ⟨w, hw⟩
    exact ⟨j'.isLt, w.val, w.isLt, fun x hxv => hw x hxv⟩
  obtain ⟨gs, rep, hgs_ao, hgs_rb, hgs_len, hrep⟩ := build_prefix n v C S hAO hS C.gates.length (le_refl _)
  have hS_filt : S.filter (· < C.gates.length) = S := by
    ext j
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hj
    exact (hS j hj).1
  rw [hS_filt, hS_card] at hgs_len
  let out' : ℕ := if C.output < n + C.gates.length then rep C.output else n + gs.length
  let D : Circuit := ⟨gs, out'⟩
  refine ⟨D, ?_, hgs_len, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro g hg; exact (hgs_ao g hg).1
    · intro j hj i hi
      have hgat : gateAt D j = gs[j]'hj := by
        change gs.getD j ⟨GateOp.or, []⟩ = gs[j]'hj
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        rfl
      rw [hgat] at hi
      exact hgs_rb j hj i hi
    · intro g hg; exact (hgs_ao g hg).2
  · intro x hxv
    by_cases hout : C.output < n + C.gates.length
    · change (gs.foldl stepWire (List.ofFn x)).getD out' Bool.false =
        (C.wires (List.ofFn x)).getD C.output Bool.false
      simp only [out', ite_eq_left hout]
      exact (hrep C.output hout).2 x hxv
    · have hge : n + C.gates.length ≤ C.output := Nat.not_lt.mp hout
      change (D.wires (List.ofFn x)).getD out' Bool.false =
        (C.wires (List.ofFn x)).getD C.output Bool.false
      simp only [out', ite_eq_right hout]
      have hL : (D.wires (List.ofFn x)).getD (n + gs.length) Bool.false = Bool.false :=
        wires_getD_ge D (List.ofFn x) (n + gs.length) (by rw [List.length_ofFn])
      have hR : (C.wires (List.ofFn x)).getD C.output Bool.false = Bool.false :=
        wires_getD_ge C (List.ofFn x) C.output (by rw [List.length_ofFn]; exact hge)
      exact hL.trans hR.symm

end PEqualNP.Outside.L_meta_17397.Alias

theorem PEqualNP.Outside.L_meta_17397.Alias : ∀ (x1 : ℕ) (x2 : Fin x1) (x3 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.TopForm.IsAO2 x1 x3 →     have x5 : Finset (Fin x3.size) := {x5 : Fin x3.size | ∃ (x6 : Fin (x1 + ↑x5)), ∀ (x7 : Fin x1 → Bool), x7 x2 = Bool.false → PEqualNP.BlindGate.wireValue x3 x1 x7 (x1 + ↑x5) = PEqualNP.BlindGate.wireValue x3 x1 x7 ↑x6};     ∃ (x6 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsAO2 x1 x6 ∧ x6.size + x5.card ≤ x3.size ∧ ∀ (x7 : Fin x1 → Bool), x7 x2 = Bool.false → x6.eval (List.ofFn x7) = x3.eval (List.ofFn x7) := PEqualNP.Outside.L_meta_17397.Alias.main

namespace PEqualNP.Outside.L_meta_17397.Pin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm PEqualNP.EdgeOwnership
open PEqualNP.MetaComplexity.NestedCover
private def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map (fun j => w.getD j false))]
noncomputable def addr {n : ℕ} (v : Fin (n+1)) (big i : ℕ) : ℕ := by
  classical
  exact if i < n+1 then
    if h : ∃ t : Fin n, (v.succAbove t).val = i then h.choose.val else big
    else i-1
private theorem shortRead (a b : List Bool) (j : Nat) (h : j < a.length) :
    (a ++ b).getD j false = a.getD j false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
private theorem longRead (a b : List Bool) (j : Nat) (h : a.length ≤ j) :
    (a ++ b).getD j false = b.getD (j - a.length) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]
private theorem missingRead (a : List Bool) (j : Nat) (h : a.length ≤ j) :
    a.getD j false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
private theorem small {n m big i : ℕ} {v : Fin (n+1)} (hn : n≤m) (hi : i<m+1) :
    addr v big i < m ∨ addr v big i = big := by
  classical
  unfold addr
  split
  · split
    · exact Or.inl (lt_of_lt_of_le (Fin.isLt _) hn)
    · exact Or.inr rfl
  · left; omega
noncomputable def renameG {n : ℕ} (v : Fin (n+1)) (big : ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (addr v big)⟩
private lemma init {n : ℕ} (v : Fin (n+1)) (big : ℕ) (hb : n≤big) (x : Fin n → Bool) (i : ℕ) :
    (List.ofFn x).getD (addr v big i) false = (List.ofFn (v.insertNth false x)).getD i false := by
  classical
  by_cases hi : i<n+1
  · conv_rhs => rw [List.getD_eq_getElem?_getD]
    simp only [List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
    by_cases h : ∃ t : Fin n, (v.succAbove t).val = i
    · have he : v.succAbove h.choose = (⟨i,hi⟩ : Fin (n+1)) := Fin.ext h.choose_spec
      rw [← he, Fin.insertNth_apply_succAbove]
      simp [addr,hi,h,List.getD_eq_getElem?_getD,h.choose.isLt]
    · have he : (⟨i,hi⟩ : Fin (n+1)) = v := by
        by_contra ne
        obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq ne
        exact h ⟨t,congrArg Fin.val ht⟩
      rw [he,Fin.insertNth_apply_same]
      simp only [addr,hi,if_true,h,↓reduceDIte]
      exact missingRead _ _ (by simpa using hb)
  · rw [show addr v big i = i-1 by simp [addr,hi],missingRead, missingRead] <;> simp_all <;> omega
private lemma sim {n big : ℕ} (v : Fin (n+1)) (gs : List Gate) (w z : List Bool)
    (hl : z.length=w.length+1) (hn : n≤w.length) (hb : w.length+gs.length≤big)
    (he : ∀ i, w.getD (addr v big i) false = z.getD i false) :
    ∀ i, ((gs.map (renameG v big)).foldl step w).getD (addr v big i) false =
      (gs.foldl step z).getD i false := by
  induction gs generalizing w z with
  | nil => exact he
  | cons g gs ih =>
    let t := g.op.eval (g.inputs.map (fun j => z.getD j false))
    have hv : step w (renameG v big g) = w ++ [t] := by
      have hh : (g.inputs.map (addr v big)).map (fun i => w.getD i false) =
          g.inputs.map (fun j => z.getD j false) := by
        rw [List.map_map]
        exact List.map_congr_left (fun i _ => he i)
      change w ++ [g.op.eval ((g.inputs.map (addr v big)).map (fun i => w.getD i false))] =
        w ++ [g.op.eval (g.inputs.map (fun j => z.getD j false))]
      rw [hh]
    simp only [List.map_cons,List.foldl_cons,hv]
    change ∀ i, ((gs.map (renameG v big)).foldl step (w ++ [t])).getD (addr v big i) false =
      (gs.foldl step (z ++ [t])).getD i false
    apply ih
    · simp [hl]
    · simp; omega
    · simp at hb ⊢; omega
    · intro i
      by_cases hi : i<z.length
      · rw [shortRead z [t] i hi]
        rcases small (v:=v) (big:=big) hn (show i<w.length+1 by omega) with h|h
        · rw [shortRead w [t] _ h,he]
        · rw [←he i,h,missingRead,missingRead] <;> simp_all <;> omega
      · have hbig : ¬ i<n+1 := by omega
        rw [show addr v big i=i-1 by simp [addr,hbig],
          longRead w [t] _ (by omega),longRead z [t] _ (by omega)]
        congr 1 <;> omega

noncomputable def dropPin {n : ℕ} (v : Fin (n+1)) (C : Circuit) : Circuit :=
  ⟨C.gates.map (renameG v (n+C.size)), addr v (n+C.size) C.output⟩
theorem drop_size {n : ℕ} (v : Fin (n+1)) (C : Circuit) : (dropPin v C).size = C.size := by
  simp [dropPin,Circuit.size]
theorem drop_eval {n : ℕ} (v : Fin (n+1)) (C : Circuit) (x : Fin n → Bool) :
    (dropPin v C).eval (List.ofFn x) = C.eval (List.ofFn (v.insertNth false x)) :=
  sim v C.gates (List.ofFn x) _ (by simp) (by simp) (by simp [Circuit.size])
    (init v _ (by omega) x) C.output
theorem drop_mono {n : ℕ} (v : Fin (n+1)) (C : Circuit) (h : IsAO2 (n+1) C) :
    Monotone2 (dropPin v C) := by
  intro g hg
  change g ∈ C.gates.map _ at hg
  obtain ⟨k,mem,eq⟩ := List.mem_map.mp hg
  subst g
  exact ⟨by simpa [renameG] using h.1 k mem, by simp [renameG, h.2.2 k mem]⟩

abbrev G := edgeGraph 11 [(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),
  (4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]
def collapsed (C : Circuit) (v : Fin 11) := (Finset.univ : Finset (Fin C.size)).filter fun j =>
    ∃ w : Fin (11+j.val), ∀ x : Fin 11→Bool, x v=false →
    PEqualNP.BlindGate.wireValue C 11 x (11+j.val) = PEqualNP.BlindGate.wireValue C 11 x w.val
abbrev LowFloor := ∀ (v : Fin 11) (C : Circuit), v.val<4 → Monotone2 C → C.size≤18 →
    ∃ x : Fin 10→Bool, C.eval (List.ofFn x) ≠ graphFun G ∅ (v.insertNth false x)
theorem charge (floor : LowFloor) (C : Circuit) (h : IsLeastAO G C) (v : Fin 11) (hv : v.val<4) :
    19 + (collapsed C v).card ≤ C.size := by
  obtain ⟨D,hD,cost,ev⟩ := PEqualNP.Outside.L_meta_17397.Alias 11 v C h.1
  change D.size + (collapsed C v).card ≤ C.size at cost
  by_contra fail
  have cheap : (dropPin v D).size ≤ 18 := by rw [drop_size]; omega
  obtain ⟨x,bad⟩ := floor v _ hv (drop_mono v D hD) cheap
  apply bad
  rw [drop_eval, ev _ (Fin.insertNth_apply_same ..)]
  exact congrFun h.2.1 _
end PEqualNP.Outside.L_meta_17397.Pin



namespace RawArm18213

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.TopForm PEqualNP.ReadTwo

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

lemma foldl_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepWire]
    omega

lemma foldl_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlt]
    simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma foldl_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stepWire w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (gs.foldl stepWire w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [List.foldl_cons]
    cases j with
    | zero =>
      have h1 : w.length < (stepWire w g).length := by simp [stepWire]
      rw [Nat.add_zero, foldl_getD_lt gs (stepWire w g) w.length h1]
      simp only [List.getElem_cons_zero]
      have h2 : (stepWire w g).getD w.length false =
          g.op.eval (g.inputs.map fun i => w.getD i false) := by
        simp [stepWire, List.getD_eq_getElem?_getD]
      rw [h2]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [ite_eq_left hi, foldl_getD_lt gs (stepWire w g) i (by simp [stepWire]; omega)]
        simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [ite_eq_right hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (stepWire w g) j hj'
      have hl : (stepWire w g).length = w.length + 1 := by simp [stepWire]
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false
lemma gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

lemma val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := by
  unfold val; rw [wires_eq_foldl]; exact foldl_getD_lt _ _ _ (by omega)

lemma val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := by
  unfold val; apply getD_ge; rw [wires_eq_foldl, foldl_length]; omega

lemma val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact foldl_getD_gate C.gates x j hj

lemma wval_input {n : ℕ} (C : Circuit) (x : Fin n → Bool) (i : Fin n) :
    wval C x i.val = x i := by
  change val C (List.ofFn x) i.val = x i
  rw [val_input List.length_ofFn i.isLt]
  simp [List.getD_eq_getElem?_getD]

lemma wval_gate {n : ℕ} {C : Circuit} (h : ReadsBack n C)
    (x : Fin n → Bool) {g : ℕ} (hg : g < C.size) :
    wval C x (n + g) = (gateAt C g).op.eval ((gateAt C g).inputs.map (wval C x)) := by
  change val C (List.ofFn x) (n + g) = _
  rw [val_gate List.length_ofFn hg]
  congr 1
  apply List.map_congr_left
  intro u hu
  exact ite_eq_left (h g hg u hu)

def ZeroOnRestriction {n : ℕ} (C : Circuit) (i : Fin n) (u : ℕ) : Prop :=
  ∀ x : Fin n → Bool, x i = false → wval C x u = false

def Collapses {n : ℕ} (C : Circuit) (i : Fin n) (g : ℕ) : Prop :=
  ∃ u < n + g, ∀ x : Fin n → Bool, x i = false → wval C x (n + g) = wval C x u

lemma input_zero {n : ℕ} (C : Circuit) (i : Fin n) : ZeroOnRestriction C i i.val :=
  fun x hx => (wval_input C x i).trans hx

lemma collapse_from_zero {n : ℕ} {C : Circuit} {i : Fin n} (h : IsAO2 n C)
    {g u : ℕ} (hg : g < C.size) (hu : u ∈ (gateAt C g).inputs)
    (hz : ZeroOnRestriction C i u) :
    Collapses C i g ∧
      ((gateAt C g).op = GateOp.and ∨
        (∃ v ∈ (gateAt C g).inputs, v ≠ u ∧ ZeroOnRestriction C i v) →
        ZeroOnRestriction C i (n + g)) := by
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (h.2.2 _ (gateAt_mem hg))
  have hmem : u = a ∨ u = b := by simpa [hab] using hu
  obtain ⟨v, hv, hlist⟩ : ∃ v < n + g,
      (gateAt C g).inputs = [u, v] ∨ (gateAt C g).inputs = [v, u] := by
    rcases hmem with rfl | rfl
    · exact ⟨b, h.2.1 g hg b (by simp [hab]), Or.inl hab⟩
    · exact ⟨a, h.2.1 g hg a (by simp [hab]), Or.inr hab⟩
  have other_zero (hother : ∃ w ∈ (gateAt C g).inputs, w ≠ u ∧ ZeroOnRestriction C i w) :
      ZeroOnRestriction C i v := by
    obtain ⟨w, hw, hne, hwz⟩ := hother
    have hw' : w = v := by
      rcases hlist with hl | hl <;> simpa [hl, hne] using hw
    exact hw' ▸ hwz
  rcases h.1 _ (gateAt_mem hg) with hop | hop
  · have hzero : ZeroOnRestriction C i (n + g) := by
      intro x hx
      rw [wval_gate h.2.1 x hg, hop]
      rcases hlist with hl | hl <;> simp [hl, GateOp.eval, hz x hx]
    exact ⟨⟨i.val, by have := i.isLt; omega,
      fun x hx => (hzero x hx).trans (input_zero C i x hx).symm⟩, fun _ => hzero⟩
  · have heval : ∀ x : Fin n → Bool, x i = false → wval C x (n + g) = wval C x v := by
      intro x hx
      rw [wval_gate h.2.1 x hg, hop]
      rcases hlist with hl | hl <;> simp [hl, GateOp.eval, hz x hx]
    refine ⟨⟨v, hv, heval⟩, ?_⟩
    rintro (hand | hother) x hx
    · cases hop.symm.trans hand
    · exact (heval x hx).trans (other_zero hother x hx)

theorem and_reader_pair {n : ℕ} {C : Circuit} (h : IsAO2 n C) (v : Fin n)
    {i k : ℕ} (hik : i<k) (hk : k<C.size) (hand : (gateAt C i).op=GateOp.and)
    (read : v.val ∈ (gateAt C i).inputs) (next : n+i ∈ (gateAt C k).inputs) :
    Collapses C v i ∧ Collapses C v k := by
  obtain ⟨first, zero⟩ := collapse_from_zero h (lt_trans hik hk) read (input_zero C v)
  exact ⟨first, (collapse_from_zero h hk next (zero (Or.inl hand))).1⟩
end RawArm18213

namespace Extremal17631
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity
  PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership PEqualNP.ReadTwo
open PEqualNP.Outside.L_meta_17397.Pin
open RawArm18213 (Collapses)
theorem mem_iff {C : Circuit} {v : Fin 11} {j : Fin C.size} :
    j ∈ collapsed C v ↔ Collapses C v j.val := by
  simp only [collapsed, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, eq⟩
    exact ⟨w.val, w.isLt, eq⟩
  · rintro ⟨w, hw, eq⟩
    exact ⟨⟨w, hw⟩, eq⟩
theorem lower_pair {C : Circuit} {v : Fin 11} {i k : ℕ}
    (lt : i<k) (hk : k<C.size) (hiC : Collapses C v i) (hkC : Collapses C v k) :
    2 ≤ (collapsed C v).card := by
  let a : Fin C.size := ⟨i,lt_trans lt hk⟩
  let b : Fin C.size := ⟨k,hk⟩
  have ha : a ∈ collapsed C v := mem_iff.mpr hiC
  have hb : b ∈ collapsed C v := mem_iff.mpr hkC
  have ne : a ≠ b := fun h => (Nat.ne_of_lt lt) (congrArg Fin.val h)
  have sub : ({a,b} : Finset (Fin C.size)) ⊆ collapsed C v := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ha
    · have e := Finset.mem_singleton.mp hj
      rw [e]
      exact hb
  have bound := Finset.card_le_card sub
  simpa [ne] using bound

theorem forced_size {C : Circuit} (opt : IsLeastAO G C) {i k : ℕ}
    (ik : i<k) (ks : k<C.size) (opi : (gateAt C i).op=GateOp.and)
    (read : 2 ∈ (gateAt C i).inputs) (next : 11+i ∈ (gateAt C k).inputs) :
    21 ≤ C.size := by
  let v : Fin 11 := 2
  obtain ⟨A,B⟩ := RawArm18213.and_reader_pair opt.1 v ik ks opi read next
  have both := lower_pair ik ks A B
  obtain ⟨D,hD,cost,ev⟩ := PEqualNP.Outside.L_meta_17397.Alias 11 v C opt.1
  change D.size + (collapsed C v).card ≤ C.size at cost
  by_contra! cheap
  have small : (dropPin v D).size ≤ 18 := by rw [drop_size]; omega
  obtain ⟨x,bad⟩ := PEqualNP.Outside.L_meta_18560_aux.only_two _ (drop_mono v D hD) small
  apply bad
  rw [drop_eval, ev _ (Fin.insertNth_apply_same ..)]
  exact congrFun opt.2.1 _
end Extremal17631
