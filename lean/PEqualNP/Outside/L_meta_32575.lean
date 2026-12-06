import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_32575_aux
namespace P2
open Finset
abbrev F0:=Finset
abbrev G3(Z:Type*):=F0 (F0 Z)
abbrev FN(n:ℕ):=F0 (Fin n)
abbrev GN(n:ℕ):=F0 (F0 (Fin n))
abbrev DE:=DecidableEq
abbrev l6{Z}(C:G3 Z):=∀ R∈C,#R=3
abbrev E1{Z}(C M:G3 Z):=∀ e∈M,∃ R∈C,e⊆R
abbrev E2{Z}(C M:G3 Z):=∀ R∈C,∃ e∈M,e⊆R
abbrev E3{Z}(V:F0 Z)(H:G3 Z):=∀ R∈H,#R=3/\R⊆V
abbrev ip:=@ite_eq_left
abbrev iN:=@ite_eq_right
abbrev fP{Z}{s:F0 Z}{p:Z->Prop}[DecidablePred p]{a}(h:a∈s.filter p):=mem_filter.mp h
abbrev fR{Z}{s:F0 Z}{p:Z->Prop}[DecidablePred p]{a}(h1:a∈s)(h2:p a):=mem_filter.mpr ⟨h1,h2⟩
abbrev bP{Z β}[DE β]{s:F0 Z}{t:Z->F0 β}{b}(h:b∈s.biUnion t):=mem_biUnion.mp h
abbrev bR{Z β}[DE β]{s:F0 Z}{t:Z->F0 β}{b}(a:Z)(h1:a∈s)(h2:b∈t a):=mem_biUnion.mpr ⟨a,h1,h2⟩
abbrev sP{Z}{a b:Z}(h:a∈({b}:F0 Z)):=mem_singleton.mp h
abbrev gP{Z β}[DE β]{s:F0 Z}{f:Z->β}{b}(h:b∈s.image f):=mem_image.mp h
abbrev gR{Z β}[DE β]{s:F0 Z}{f:Z->β}{b}(a:Z)(h1:a∈s)(h2:f a=b):=mem_image.mpr ⟨a,h1,h2⟩
abbrev lP{Z}{s t:F0 Z}(h:Disjoint s t){a}(h1:a∈s):=disjoint_left.mp h h1
abbrev lR{Z}{s t:F0 Z}(h:∀ ⦃a⦄,a∈s->a∉t):=disjoint_left.mpr h
abbrev cP{Z}{s:F0 Z}(h:0<#s):=card_pos.mp h
abbrev cR{Z}{s:F0 Z}(h:s.Nonempty):=card_pos.mpr h
abbrev oS{Z}{a:Z}{s:F0 Z}(h:a∈s):=singleton_subset_iff.mpr h
abbrev e1{Z}{s:F0 Z}(h:#s=1):=card_eq_one.mp h
abbrev nD{Z}{s t:F0 Z}(h:¬Disjoint s t):=not_disjoint_iff.mp h
abbrev bF{b:Bool}(h:b≠true):=Bool.eq_false_iff.mpr h
section
variable {Z:Type*}[DE Z]
abbrev B0(s:G3 Z):=s.biUnion id
lemma bI(a:F0 Z)(s:G3 Z):B0 (insert a s)=a∪B0 s:=by simp[B0]
lemma bU(s t:G3 Z):B0 (s∪t)=B0 s∪B0 t:=union_biUnion
lemma bS{s t:G3 Z}(h:s⊆t):B0 s⊆B0 t:=biUnion_subset_biUnion_of_subset_left id h
lemma bE:B0 (∅:G3 Z)=∅:=biUnion_empty
lemma bO(a:F0 Z):B0 {a}=a:=by simp[B0]
abbrev I0(C:G3 Z)(x:Z):=C.filter (λ T=>x∈T)
abbrev E4(H C:G3 Z):=∀ R1∈C,∀ R2∈H\C,Disjoint R1 R2
abbrev l7(C:G3 Z):=∀ R1∈C,∀ R2∈C,R1≠R2->#(R1∩R2)<=1
abbrev l8(C:G3 Z):=∀ x,#(I0 C x)<=2
abbrev l9(C:G3 Z):=∀ S:G3 Z,S.Nonempty->S⊆C->S≠C->∃ R∈C\S,∃ T∈S,¬Disjoint R T
abbrev dP{s t:F0 Z}{a}(h:a∈s\t):=mem_sdiff.mp h
abbrev dR{s t:F0 Z}{a}(h1:a∈s)(h2:a∉t):=mem_sdiff.mpr ⟨h1,h2⟩
abbrev iP{s:F0 Z}{a b}(h:a∈insert b s):=mem_insert.mp h
abbrev nP{s t:F0 Z}{a}(h:a∈s∩t):=mem_inter.mp h
abbrev nR{s t:F0 Z}{a}(h1:a∈s)(h2:a∈t):=mem_inter.mpr ⟨h1,h2⟩
abbrev uP{s t:F0 Z}{a}(h:a∈s∪t):=mem_union.mp h
abbrev eR{s:F0 Z}{a b}(h:a≠b/\a∈s):=mem_erase.mpr h
abbrev eP{s:F0 Z}{a b}(h:a∈s.erase b):=mem_erase.mp h
abbrev sR{s t u:F0 Z}(h1:s⊆t)(h2:Disjoint s u):=subset_sdiff.mpr ⟨h1,h2⟩
abbrev sD{s t u:F0 Z}(h:s⊆t\u):=subset_sdiff.mp h
abbrev iR{a:Z}{s t:F0 Z}(h1:a∈t)(h2:s⊆t):=insert_subset_iff.mpr ⟨h1,h2⟩
end
abbrev mF:=@mem_filter
abbrev mI:=@mem_insert
abbrev mS:=@mem_singleton
abbrev mB:=@mem_biUnion
abbrev mD:=@mem_sdiff
abbrev mE:=@mem_erase
abbrev mU:=@mem_union
abbrev mN:=@mem_inter
abbrev mP:=@mem_powerset
abbrev m0:=@mem_sigma
abbrev m2:=@mem_union_left
abbrev m3:=@mem_union_right
abbrev dL:=@disjoint_left
abbrev n0:=@not_disjoint_iff
abbrev c2:=@card_eq_two
abbrev c0:=@card_eq_zero
abbrev c3:=@card_le_one
abbrev cL:=@card_le_card
abbrev c5:=@card_pair
abbrev cS:=@card_singleton
abbrev c7:=@card_filter
abbrev c8:=@card_image_of_injOn
abbrev sC:=@sum_congr
abbrev a1:=@prod_congr
abbrev iS:=@mem_insert_self
abbrev iM:=@mem_insert_of_mem
abbrev sS:=@mem_singleton_self
abbrev e0:=@eq_of_subset_of_card_le
abbrev a2:=@filter_subset_filter
abbrev a3:=@filter_subset
abbrev a4:=@sdiff_subset
abbrev a5:=@subset_biUnion_of_mem
abbrev dS:=@disjoint_sdiff
abbrev a6:=@card_sdiff_add_card_eq_card
abbrev a7:=@card_sdiff_add_card_inter
abbrev a8:=@card_union_add_card_inter
abbrev a9:=@card_union_of_disjoint
abbrev d0:=@card_erase_of_mem
abbrev d3:=@card_insert_of_notMem
abbrev m4:=@mem_of_mem_erase
abbrev n1:=@ne_of_mem_erase
abbrev s2:=@sum_eq_zero
abbrev d4:=@prod_eq_one
abbrev d5:=@prod_eq_zero
abbrev s3:=@single_le_sum
abbrev s4:=@sum_le_sum_of_subset
abbrev d7:=@pair_comm
abbrev i1:=@insert_erase
abbrev e2:=@erase_insert
abbrev s5:=@sum_bij
abbrev d8:=@card_biUnion
abbrev d9:=@filter_union_filter_not_eq
abbrev e3:=@disjoint_filter_filter_not
abbrev s6:=@sum_add_distrib
abbrev m5:=@mul_sum
abbrev t1:=@sum_le_sum
abbrev t6:=@prod_union
abbrev t8:=@sdiff_union_of_subset
abbrev u1:=@mul_prod_erase
abbrev u2:=@singleton_injective
abbrev e4:=@empty_subset
abbrev u3:=@subset_union_left
abbrev u4:=@subset_union_right
abbrev u5:=@union_subset
abbrev i3:=@inter_subset_left
abbrev i4:=@inter_subset_right
abbrev i5:=@subset_inter
abbrev n2:=@notMem_empty
abbrev r1:=@filter_true_of_mem
abbrev n4:=@nonempty_iff_ne_empty
abbrev e6:=@exists_of_ssubset
abbrev r2:=@Bool.false_eq_true
abbrev r3:=@Bool.false_ne_true
abbrev r4:=@Finset.ssubset_iff_subset_ne
abbrev ab:=@absurd
abbrev oL:=@Or.inl
abbrev oR:=@Or.inr
abbrev r6:=@decide_eq_true
abbrev r7:=@Function.iterate_succ_apply'
abbrev lE:=@le_of_eq
abbrev r8:=@List.mem_toFinset
abbrev r9:=@congrArg
abbrev l0:=@lt_or_gt_of_ne
abbrev cQ:=@Classical.choose_spec
abbrev nZ:=@Nat.zero_le
abbrev L0:=@List.finRange
abbrev fN:=@List.find?_eq_none
abbrev mL:=@Nat.mul_le_mul
abbrev eZ:=@Fin.elim0
abbrev nL:=@ne_of_lt
section PureNatReduction
variable {Z:Type*} [DE Z]
lemma h0 {M:G3 Z}{e:F0 Z}(h:e∈M):B0 M=e∪B0 (M.erase e):=by
 conv_lhs=>rw[<-i1 h]
 rw[bI]
lemma h1 (V:F0 Z){e:F0 Z}{M:G3 Z}(h:e∈M):V\B0 M=(V\e)\B0 (M.erase e):=by{rw[h0 h];ext x;simp;tauto}
lemma h2 {s:F0 Z}{f:Z->Z}(h:∀ x∈s,f x=x):s.image f=s:=by
 conv_rhs=>rw[<-image_id (s:=s)]
 exact image_congr h
lemma h5 (M:G3 Z)(P:F0 Z->Prop)[DecidablePred P]:#M=#(M.filter P)+#(M.filter (λ e=>¬P e)):=by
 conv_lhs=>rw[<-d9 P M]
 rw[a9 (e3 M M P)]
lemma h6 {A B:G3 Z}(P:F0 Z->Prop)[DecidablePred P](hA:∀ e∈A,P e)(hB:∀ e∈B,¬P e):(A∪B).filter P=A/\(A∪B).filter (λ e=>¬P e)=B:=⟨by ext e;simp only[mF,mU];exact⟨λ⟨h,hc⟩=>h.resolve_right (λ hb=>hB e hb hc),λ ha=>⟨oL ha,hA e ha⟩⟩,by ext e;simp only[mF,mU];exact⟨λ⟨h,hn⟩=>h.resolve_left (λ ha=>hn (hA e ha)),λ hb=>⟨oR hb,hB e hb⟩⟩⟩
lemma h7 {a b:Z}(h:b≠a):({a,b}:F0 Z).erase a={b}:=by{ext x;simp only[mE,mI,mS];exact⟨λ⟨hn,hx⟩=>hx.resolve_left hn,λ hx=>⟨hx▸h,oR hx⟩⟩}
lemma h8 (e s:F0 Z)(x:Z):x∈e↔x∈e∩s\/x∈e\s:=by{simp;tauto}
lemma h9 {a u v:Z}(hau:a≠u)(huv:u≠v):({a,u}:F0 Z)≠{a,v}:=λ h=>by{have hu:u∈({a,v}:F0 Z):=h▸iM (sS u);rcases iP hu with h1|h2;{exact hau h1.symm};{exact huv (sP h2)}}
lemma l1 {a b:Z}{s:F0 Z}(ha:a∈s)(hb:b∈s):({a,b}:F0 Z)⊆s:=iR ha (oS hb)
lemma l2 {C:G3 Z}{x:Z}{R1 R2:F0 Z}(hd:#(I0 C x)=1)(h1:R1∈C)(x1:x∈R1)(h2:R2∈C)(x2:x∈R2):R1=R2:=c3.mp (lE hd) R1 (fR h1 x1) R2 (fR h2 x2)
lemma l3 {C:G3 Z}{R1 R2:F0 Z}{x:Z}(h1:R1∈C)(x1:x∈R1)(h2:R2∈C)(x2:x∈R2)(hn:R1≠R2):2<=#(I0 C x):=by{have m1:R1∈I0 C x:=fR h1 x1;have m2:R2∈I0 C x:=fR h2 x2;have h:=cL (l1 m1 m2);rwa[c5 hn] at h}
lemma H5 {a b b' c d s:ℕ}{f g:ℕ->ℕ}(hb:b*c=b')(h:∀ t,f t=if t<d then 0 else c*g (t-d)):(if s<a then 0 else b*f (s-a))=if s<a+d then 0 else b'*g (s-(a+d)):=by{by_cases h1:s<a;{rw[ip h1,ip (by omega)]};{rw[iN h1,h];by_cases h2:s<a+d;{rw[ip h2,ip (by omega),mul_zero]};{rw[iN h2,iN (by omega),show s-a-d=s-(a+d) by omega,<-mul_assoc,hb]}}}
lemma H6 {k m:ℕ}(h1:m≠0)(h2:m<=2):2^k*m=2^(if m=2 then k+1 else k):=by{by_cases hm:m=2;{rw[hm];simp[pow_succ]};{rw[show m=1 by omega];simp}}
lemma l4 {R e₁ e₂:F0 Z}(hR:#R=3)(h1:#e₁=2)(h2:#e₂=2)(s1:e₁⊆R)(s2:e₂⊆R)(hd:Disjoint e₁ e₂):False:=by{have h:=cL (u5 s1 s2);rw[a9 hd,h1,h2,hR] at h;omega}
def z3 (V:F0 Z)(M:G3 Z):Prop:=(∀ e∈M,#e=2/\e⊆V)/\(∀ e₁∈M,∀ e₂∈M,e₁≠e₂->Disjoint e₁ e₂)
omit [DE Z] in
lemma l5 {V:F0 Z}{M:G3 Z}(h:z3 V M)(e:F0 Z)(he:e∈M):e.Nonempty:=cP (by rw[(h.1 e he).1];decide)
instance instDecidableIsMatch (V:F0 Z) (M:G3 Z):Decidable (z3 V M):=by{unfold z3;infer_instance}
def z4 (V:F0 Z):F0 (G3 Z):=(V.powerset.filter (λ e=>#e=2)).powerset.filter (λ M=>z3 V M)
lemma z0 {V:F0 Z}{M:G3 Z}:M∈z4 V↔z3 V M:=by{simp only[z4,mF,mP,and_iff_right_iff_imp];intro q e g;exact fR (mP.mpr (q.1 e g).2) ((q.1 e g).1)}
def z2 (V:F0 Z)(F2 H:G3 Z)(s:ℕ):F0 (G3 Z):=(z4 V).filter (λ M=>#M=s/\F2⊆M/\E2 H M)
lemma vM{V:F0 Z}{F2 H:G3 Z}{s:ℕ}{M:G3 Z}:M∈z2 V F2 H s<->z3 V M/\#M=s/\F2⊆M/\E2 H M:=by unfold z2;simp[z0]
def z1 (V:F0 Z)(F2 H:G3 Z)(vw:Z->ℕ)(ew:F0 Z->ℕ)(s:ℕ):ℕ:=(z2 V F2 H s).sum (λ M=>(V\B0 M).prod vw*M.prod ew)
lemma X1 {V:F0 Z}{M:G3 Z}(q:z3 V M):#(B0 M)=2*#M:=by{rw[B0,d8 (t:=id) (λ e₁ h1 e₂ h2 hne=>q.2 e₁ h1 e₂ h2 hne)];simp only[id_eq];rw[sC rfl (λ e he=>(q.1 e he).1)];simp[mul_comm]}
lemma Z9 {V:F0 Z}{M:G3 Z}(hM:z3 V M):B0 M⊆V:=biUnion_subset.mpr (λ e he=>(hM.1 e he).2)
lemma X2 (V:F0 Z)(F2 H:G3 Z)(vw:Z->ℕ)(ew:F0 Z->ℕ)(N:∀ f∈F2,#f=2/\f⊆V)(hH:E3 V H)(e:F0 Z)(G:e∈F2) :
 let V':=V\e;let Q:=(F2.erase e)∪(H.filter (λ R=>#(R∩e)=1)).image (λ R=>R\e);let H':=H.filter (λ R=>Disjoint R e)
 ∀ s:ℕ,z1 V F2 H vw ew s=if s<1 then 0 else ew e*z1 V' Q H' vw ew (s-1):=by
 intro V' Q H' s;have q:#e=2:=(N e G).1;have A:e⊆V:=(N e G).2;by_cases hs:s<1;{rw[ip hs];unfold z1;apply s2;intro M E;simp only[z2,mF] at E;have w0:0<#F2:=cR ⟨e,G⟩;have J:=cL E.2.2.1;omega};{rw[iN hs];unfold z1;rw[m5];refine s5 (λ M _=>M.erase e) ?_ ?_ ?_ ?_;{intro M E;simp only[z2,mF,z0] at E ⊢;obtain⟨r,C,k,z⟩:=E;have p:e∈M:=k G;have g:z3 V' (M.erase e):=⟨λ f w=>by{have u:=m4 w;exact⟨(r.1 f u).1,sR ((r.1 f u).2) (r.2 f u e p (n1 w))⟩},λ f1 h1 f2 h2 hne=>r.2 f1 (m4 h1) f2 (m4 h2) hne⟩;refine⟨g,?_,?_,?_⟩;{rw[d0 p,C]};{intro f w;rcases uP w with Y|q8;{exact eR ⟨n1 Y,k (m4 Y)⟩};{obtain⟨R,t,rfl⟩:=gP q8;rw[mF] at t;obtain⟨L,i,F⟩:=z R t.1;have c:L≠e:=by{intro h;have b:e⊆R:=h▸F;have J:#e<=#(R∩e):=cL (i5 b (subset_refl e));rw[q,t.2] at J;omega};have d:Disjoint L e:=r.2 L i e p c;have m:#(R\e)=2:=by{have h1:=a7 R e;rw[(hH R t.1).1,t.2] at h1;omega};have n:L=R\e:=e0 (sR F d) (by rw[(r.1 L i).1,m]);exact eR ⟨n▸c,n▸i⟩}};{intro R t;rw[mF] at t;obtain⟨f,u,B⟩:=z R t.1;have v:f≠e:=by{intro h;have b:e⊆R:=h▸B;obtain⟨x,W⟩:=cP (by rw[q];decide);exact lP t.2 (b W) W};exact⟨f,eR ⟨v,u⟩,B⟩}};{intro M1 S M2 T n;simp only[z2,mF] at S T;have h1:e∈M1:=S.2.2.1 G;have h2:e∈M2:=T.2.2.1 G;rw[<-i1 h1,<-i1 h2,n]};{intro M' U;rw[vM] at U;obtain⟨g,a,o,D⟩:=U;have y:e∉M':=λ h=>by{obtain⟨x,W⟩:=cP (by rw[q];decide);exact(dP ((g.1 e h).2 W)).2 W};have j:∀ f∈M',Disjoint f e:=λ f w=>(sD (g.1 f w).2).2;have q3:z3 V (insert e M'):=⟨λ f w=>by{rcases iP w with rfl|I;{exact⟨q,A⟩};{exact⟨(g.1 f I).1,(g.1 f I).2.trans a4⟩}},λ f1 h1 f2 h2 hne=>by{rcases iP h1 with rfl|P<;>rcases iP h2 with rfl|q0;{exact ab rfl hne};{exact(j f2 q0).symm};{exact j f1 P};{exact g.2 f1 P f2 q0 hne}}⟩;refine⟨insert e M',?_,e2 y⟩;simp only[z2,mF,z0];refine⟨q3,?_,?_,?_⟩;{rw[d3 y,a];omega};{intro f w;by_cases O:f=e;{subst O;exact iS _ _};{exact iM (o (m2 _ (eR ⟨O,w⟩)))}};{intro R t;have J:#(R∩e)<=2:=le_trans (cL i4) (lE q);by_cases q4:#(R∩e)=0;{obtain⟨f,X,B⟩:=D R (fR t (disjoint_iff_inter_eq_empty.mpr (c0.mp q4)));exact⟨f,iM X,B⟩};{by_cases q5:#(R∩e)=1;{exact⟨R\e,iM (o (m3 _ (gR R (fR t q5) rfl))),a4⟩};{have q6:#(R∩e)=2:=by{omega};have n:R∩e=e:=e0 i4 (by rw[q,q6]);exact⟨e,iS _ _,n▸i3⟩}}}};{intro M E;rw[vM] at E;have p:e∈M:=E.2.2.1 G;have K:M.prod ew=ew e*(M.erase e).prod ew:=by{rw[<-u1 M ew p]};rw[h1 V p,K];ring}}
lemma Y0 (V:F0 Z)(H:G3 Z)(vw:Z->ℕ)(ew:F0 Z->ℕ)(R1 R2 c:F0 Z)(a b u v x1 x2:Z)(f:c={a,b})(J:c⊆V)(m:R1={a,b,u})(n:R2={a,b,v})(X:a≠b)(Y:u≠v)(k9:a≠u)(j0:b≠u)(j1:a≠v)(j2:b≠v)(w5:u∈V\c)(w6:v∈V\c)(r:∀ R∈(H.erase R1).erase R2,Disjoint R c)(l:x1=u/\x2=v\/x1=v/\x2=u)(s:ℕ) :
 let W:=V\c;let H':=(H.erase R1).erase R2
 ((z2 V ∅ H s).filter (λ M=>{a,x1}∈M/\{b,x2}∈M)).sum
  (λ M=>(V\B0 M).prod vw*M.prod ew) =
 if s<2 then 0 else (ew {a,x1}*ew {b,x2})*((z4 (W\{u,v})).filter (λ E=>#E=s-2/\E2 H' E)).sum
  (λ E=>((W\{u,v})\B0 E).prod vw*E.prod ew):=by
 intro W H';have I:a∈c:=by{rw[f];simp};have P:b∈c:=by{rw[f];simp};have q0:a≠x1:=by{rcases l with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>assumption};have q1:b≠x2:=by{rcases l with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>assumption};have B:x1≠x2:=by{rcases l with⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact Y;exact Y.symm};have N:a≠x2:=by{rcases l with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>assumption};have q2:b≠x1:=by{rcases l with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>assumption};have w:({x1,x2}:F0 Z)={u,v}:=by{rcases l with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{rfl};{ext t;simp;tauto}};have j:({a,x1}:F0 Z)≠{b,x2}:=λ h=>by{have:a∈({b,x2}:F0 Z):=h▸iS a {x1};simp only[mI,mS] at this;rcases this with h1|h2;{exact X h1};{exact N h2}};have k:Disjoint ({a,x1}:F0 Z) {b,x2}:=by{rw[dL];intro t h1 h2;simp only[mI,mS] at h1 h2;rcases h1 with rfl|rfl<;>rcases h2 with h|h;{exact X h};{exact N h};{exact q2 h.symm};{exact B h}};have g:({a,x1}:F0 Z)∪{b,x2}=c∪{u,v}:=by{rw[f,<-w];ext t;simp;tauto};have C:({a,x1}:F0 Z)∪{b,x2}⊆V:=by{rw[g];exact u5 J (iR ((dP w5).1) (oS (dP w6).1))};by_cases q3:s<2;{rw[ip q3];apply s2;intro M U;have w7:=(fP (fP U).1).2.1;have ⟨h1,h2⟩:=(fP U).2;have j3:2<=#M:=by{have q4:({({a,x1}:F0 Z),{b,x2}}:G3 Z)⊆M:=iR h1 (oS h2);have hc:=cL q4;rwa[c5 j] at hc};omega};{rw[iN q3,m5];refine s5 (λ M _=>(M.erase {a,x1}).erase {b,x2}) ?_ ?_ ?_ ?_;{intro M U;have o:=(fP U).1;have ⟨h1,h2⟩:=(fP U).2;simp only[z2,mF,z0] at o ⊢;have y:=eR ⟨j.symm,h2⟩;have d:z3 (W\{u,v}) ((M.erase {a,x1}).erase {b,x2}):=⟨λ e he=>by{have q5:=m4 he;have A:=m4 q5;have w8:=o.1.2 e A {a,x1} h1 (n1 q5);have w9:=o.1.2 e A {b,x2} h2 (n1 he);refine⟨(o.1.1 e A).1,?_⟩;intro t ht;have p:t∉({a,x1}:F0 Z)∪{b,x2}:=by{simp only[mU,not_or];exact⟨lP w8 ht,lP w9 ht⟩};rw[g,mU,not_or] at p;exact dR (dR ((o.1.1 e A).2 ht) p.1) p.2},λ e₁ L e₂ y hne=>o.1.2 e₁ (m4 (m4 L)) e₂ (m4 (m4 y)) hne⟩;refine⟨d,?_,?_⟩;{rw[d0 y,d0 h1,o.2.1];omega};{intro R hR;obtain⟨e,A,F⟩:=o.2.2.2 R (m4 (m4 hR));have q6:e≠{a,x1}:=λ h=>lP (r R hR) (F (h▸iS a {x1})) I;have q7:e≠{b,x2}:=λ h=>lP (r R hR) (F (h▸iS b {x2})) P;exact⟨e,eR ⟨q7,eR ⟨q6,A⟩⟩,F⟩}};{intro M1 h1 M2 h2 k4;have ⟨h1a,h1b⟩:=(fP h1).2;have ⟨h2a,h2b⟩:=(fP h2).2;have Q:M1.erase {a,x1}=M2.erase {a,x1}:=by{rw[<-i1 (eR ⟨j.symm,h1b⟩),<-i1 (eR ⟨j.symm,h2b⟩),k4]};rw[<-i1 h1a,<-i1 h2a,Q]};{intro E w3;simp only[mF,z0] at w3;obtain⟨d,G,K⟩:=w3;have q:∀ e∈E,Disjoint e ({a,x1}:F0 Z)/\Disjoint e {b,x2}:=λ e he=>by{have w0:Disjoint e (({a,x1}:F0 Z)∪{b,x2}):=lR (λ t ht ht'=>by{have h1:=(d.1 e he).2 ht;rw[mD,mD] at h1;rcases uP (g▸ht')with h|h;exact h1.1.2 h;exact h1.2 h});exact⟨w0.mono_right u3,w0.mono_right u4⟩};have S:({a,x1}:F0 Z)∉E:=λ h=>lP (q _ h).1 (iS a {x1}) (iS a {x1});have D:({b,x2}:F0 Z)∉E:=λ h=>lP (q _ h).2 (iS b {x2}) (iS b {x2});let M:=insert {a,x1} (insert {b,x2} E);have k1:z3 V M:=⟨λ e he=>by{rcases iP he with rfl|k5;{exact⟨c5 q0,u3.trans C⟩};{rcases iP k5 with rfl|O;{exact⟨c5 q1,u4.trans C⟩};{exact⟨(d.1 e O).1,(d.1 e O).2.trans (a4.trans a4)⟩}}},λ e₁ h1 e₂ h2 hne=>by{rcases iP h1 with rfl|L<;>rcases iP h2 with rfl|y;{exact ab rfl hne};{rcases iP y with rfl|i;{exact k};{exact(q e₂ i).1.symm}};{rcases iP L with rfl|z;{exact k.symm};{exact(q e₁ z).1}};{rcases iP L with rfl|z<;>rcases iP y with rfl|i;{exact ab rfl hne};{exact(q e₂ i).2.symm};{exact(q e₁ z).2};{exact d.2 e₁ z e₂ i hne}}}⟩;have x:({a,x1}:F0 Z)∉insert ({b,x2}:F0 Z) E:=by{simp[j,S]};refine⟨M,fR (?_) ⟨iS _ _,iM (iS _ _)⟩,?_⟩;{simp only[z2,mF,z0];refine⟨k1,?_,e4 _,?_⟩;{simp only[M,d3 x,d3 D,G];omega};{intro R hR;by_cases h1:R=R1;{subst h1;rcases l with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact⟨{a,x1},iS _ _,by rw[m];exact l1 (by simp) (by simp)⟩};{exact⟨{b,x2},iM (iS _ _),by rw[m];exact l1 (by simp) (by simp)⟩}};{by_cases h2:R=R2;{subst h2;rcases l with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact⟨{b,x2},iM (iS _ _),by rw[n];exact l1 (by simp) (by simp)⟩};{exact⟨{a,x1},iS _ _,by rw[n];exact l1 (by simp) (by simp)⟩}};{obtain⟨e,w4,F⟩:=K R (eR ⟨h2,eR ⟨h1,hR⟩⟩);exact⟨e,iM (iM w4),F⟩}}}};{simp only[M,e2 x,e2 D]}};{intro M U;have ⟨h1,h2⟩:=(fP U).2;have y:=eR ⟨j.symm,h2⟩;have k2:V\B0 M=(W\{u,v})\B0 ((M.erase {a,x1}).erase {b,x2}):=by{have k3:B0 M=({a,x1}∪{b,x2})∪B0 ((M.erase {a,x1}).erase {b,x2}):=by{rw[h0 h1,h0 y,union_assoc]};rw[k3,g];ext t;simp[W];tauto};have T:M.prod ew=(ew {a,x1}*ew {b,x2})*((M.erase {a,x1}).erase {b,x2}).prod ew:=by{rw[<-u1 M ew h1,<-u1 (M.erase {a,x1}) ew y,mul_assoc]};rw[k2,T];ring}}
lemma Z2 (V:F0 Z)(H:G3 Z)(vw:Z->ℕ)(ew:F0 Z->ℕ)(R1 R2 c:F0 Z)(a b u v:Z)(k5:R1∈H)(k6:R2∈H)(q:c={a,b})(r:c⊆V)(g:R1={a,b,u})(j:R2={a,b,v})(S:a≠b)(L:u≠v)(N:a≠u)(T:b≠u)(X:a≠v)(Y:b≠v)(I:u∈V\c)(P:v∈V\c)(i:∀ R∈(H.erase R1).erase R2,Disjoint R c) :
 let V':=V\c;let H':=(H.erase R1).erase R2;let w:=ew {a,u}*ew {b,v}+ew {a,v}*ew {b,u}
 ∀ s:ℕ,z1 V ∅ H vw ew s=(if s<1 then 0 else ew c*z1 V' ∅ H' vw ew (s-1))+(if s<2 then 0 else w*((z4 (V'\{u,v})).filter (λ Q=>#Q=s-2/\E2 H' Q)).sum (λ Q=>((V'\{u,v})\B0 Q).prod vw*Q.prod ew)):=by
 intro V' H' w s;have m:a∈c:=by{rw[q];simp};have q0:=(dP I).2;have q1:=(dP P).2
 have w0:∀ M∈z2 V ∅ H s,(c∈M)\/({a,u}∈M/\{b,v}∈M)\/({a,v}∈M/\{b,u}∈M):=by
  intro M A;rw[vM] at A;obtain⟨z,_,_,W⟩:=A;obtain⟨d,n,q6⟩:=W R1 k5;obtain⟨y,k,q7⟩:=W R2 k6
  have U:∀ e R x,#e=2->e⊆R->R={a,b,x}->a≠x->b≠x->e=c\/e={a,x}\/e={b,x}:=by
   intro e R x hc B hR j0 j1;rw[hR] at B;by_cases q2:a∈e;{by_cases w1:b∈e;{exact oL (q▸(e0 (l1 q2 w1) (by rw[hc,c5 S])).symm)};{have q3:x∈e:=by{by_contra q3;have w2:=cL (show e⊆{a} from λ t ht=>by{have:=B ht;simp only[mI,mS] at this ⊢;rcases this with rfl|rfl|rfl;rfl;exact ab ht w1;exact ab ht q3});rw[hc] at w2;simp at w2};exact oR (oL (e0 (l1 q2 q3) (by rw[hc,c5 j0])).symm)}}
   . exact oR (oR (e0 (λ t ht=>by
      have:=B ht;simp only[mI,mS] at this ⊢
      rcases this with rfl|rfl|rfl;exact ab ht q2;exact oL rfl;exact oR rfl) (by rw[hc,c5 j1])))
  have D:=U d R1 u (z.1 d n).1 q6 g N T;have l:=U y R2 v (z.1 y k).1 q7 j X Y;rcases D with rfl|rfl|rfl;{exact oL n};{rcases l with rfl|rfl|rfl;{exact oL k};{exfalso;exact lP (z.2 _ n _ k (h9 N L)) (iS a {u}) (iS a {v})};{exact oR (oL ⟨n,k⟩)}};{rcases l with rfl|rfl|rfl;{exact oL k};{exact oR (oR ⟨k,n⟩)};{exfalso;exact lP (z.2 _ n _ k (h9 T L)) (iS b {u}) (iS b {v})}}
 set E:=z2 V ∅ H s;set S0:=I0 E c;set S1:=E.filter (λ M=>{a,u}∈M/\{b,v}∈M);set S2:=E.filter (λ M=>{a,v}∈M/\{b,u}∈M);have q4:E=S0∪(S1∪S2):=by{ext M;simp only[S0,S1,S2,mU,mF];constructor;{intro A;rcases w0 M A with h|h|h;{exact oL ⟨A,h⟩};{exact oR (oL ⟨A,h⟩)};{exact oR (oR ⟨A,h⟩)}};{rintro(⟨A,_⟩|⟨A,_⟩|⟨A,_⟩)<;>exact A}};have J:c≠{a,u}:=λ h=>q0 (h▸by simp);have K:c≠{a,v}:=λ h=>q1 (h▸by simp);have F:=h9 N L;have q5:Disjoint S0 (S1∪S2):=by{rw[dL];intro M h0 j2;have z:=(fP (fP h0).1).1 |> z0.mp;have p:=(fP h0).2;rcases uP j2 with h1|h2;{exact lP (z.2 c p {a,u} (fP h1).2.1 J) m (iS a {u})};{exact lP (z.2 c p {a,v} (fP h2).2.1 K) m (iS a {v})}};have w3:Disjoint S1 S2:=by{rw[dL];intro M h1 h2;exact lP (((fP (fP h1).1).1 |> z0.mp).2 {a,u} (fP h1).2.1 {a,v} (fP h2).2.1 F) (iS a {u}) (iS a {v})};change E.sum (λ M=>(V\B0 M).prod vw*M.prod ew)=_;rw[q4,sum_union q5,sum_union w3];have k7:S0.sum (λ M=>(V\B0 M).prod vw*M.prod ew)=if s<1 then 0 else ew c*z1 V' ∅ H' vw ew (s-1):=by{by_cases w4:s<1;{rw[ip w4];apply s2;intro M A;have k8:=(fP (fP A).1).2.1;have p:=(fP A).2;have j5:=cR ⟨c,p⟩;omega};{rw[iN w4];unfold z1;rw[m5];refine s5 (λ M _=>M.erase c) ?_ ?_ ?_ ?_;{intro M A;have o:=(fP A).1;have p:=(fP A).2;simp only[E,z2,mF,z0] at o ⊢;refine⟨⟨λ e he=>⟨(o.1.1 e (m4 he)).1,sR ((o.1.1 e (m4 he)).2) (o.1.2 e (m4 he) c p (n1 he))⟩,λ d h1 y h2 f=>o.1.2 d (m4 h1) y (m4 h2) f⟩,by rw[d0 p,o.2.1],e4 _,?_⟩;intro R hR;obtain⟨e,j4,B⟩:=o.2.2.2 R (m4 (m4 hR));have f:e≠c:=λ h=>by{subst h;exact lP (i R hR) (B m) m};exact⟨e,eR ⟨f,j4⟩,B⟩};{intro M1 h1 M2 h2 j3;rw[<-i1 (fP h1).2,<-i1 (fP h2).2,j3]};{intro Q C;rw[vM] at C;have G:c∉Q:=λ h=>(dP ((C.1.1 c h).2 m)).2 m;have O:∀ e∈Q,Disjoint e c:=λ e he=>(sD (C.1.1 e he).2).2;have k9:z3 V (insert c Q):=⟨λ e he=>by{rcases iP he with rfl|w8;{exact⟨by rw[q,c5 S],r⟩};{exact⟨(C.1.1 e w8).1,(C.1.1 e w8).2.trans a4⟩}},λ d h1 y h2 f=>by{rcases iP h1 with rfl|w9<;>rcases iP h2 with rfl|k0;{exact ab rfl f};{exact(O y k0).symm};{exact O d w9};{exact C.1.2 d w9 y k0 f}}⟩;refine⟨insert c Q,fR (?_) (iS _ _),e2 G⟩;simp only[E,z2,mF,z0];refine⟨k9,by rw[d3 G,C.2.1];omega,e4 _,?_⟩;intro R hR;by_cases h1:R=R1;{subst h1;exact⟨c,iS _ _,by rw[q,g];exact l1 (by simp) (by simp)⟩};{by_cases h2:R=R2;{subst h2;exact⟨c,iS _ _,by rw[q,j];exact l1 (by simp) (by simp)⟩};{obtain⟨e,w7,B⟩:=C.2.2.2 R (eR ⟨h2,eR ⟨h1,hR⟩⟩);exact⟨e,iM w7,B⟩}}};{intro M A;have p:=(fP A).2;rw[h1 V p,<-u1 M ew p];ring}}};have h1:=Y0 V H vw ew R1 R2 c a b u v u v q r g j S L N T X Y I P i (oL ⟨rfl,rfl⟩) s;have h2:=Y0 V H vw ew R1 R2 c a b u v v u q r g j S L N T X Y I P i (oR ⟨rfl,rfl⟩) s;rw[k7,h1,h2];dsimp[V',H',w];by_cases w5:s<2;{simp[w5]};{simp[w5];ring}
lemma X3 (d:F0 Z)(s:G3 Z)(vw:Z->ℕ)(ew:F0 Z->ℕ)(u v:Z)(F:u≠v)(G:u∈d)(H:v∈d)(y:∀ R∈s,¬({u,v}⊆R))(δ:ℕ) :
 let l:=λ e=>if e={u,v} then ew {u,v}+δ else ew e
 ∀ t:ℕ,z1 d ∅ s vw l t=z1 d ∅ s vw ew t+if t<1 then 0 else δ*((z4 (d\{u,v})).filter (λ r=>#r=t-1/\E2 s r)).sum
  (λ r=>((d\{u,v})\B0 r).prod vw*r.prod ew):=by
 intro l t;set j:=z2 d ∅ s t;set z:=j.filter (λ M=>({u,v}:F0 Z)∈M);set a:=j.filter (λ M=>({u,v}:F0 Z)∉M);have p:∀ f:G3 Z->ℕ,j.sum f=a.sum f+z.sum f:=λ f=>by{have h1:=(sum_filter_add_sum_filter_not j (λ M=>({u,v}:F0 Z)∈M) f).symm;rwa[add_comm] at h1};unfold z1;change j.sum _=j.sum _+_;rw[p,p,add_assoc];congr 1
 . exact sC rfl (λ M n=>r9 _ (a1 rfl (λ e he=>by
    dsimp[l];rw[iN (λ h:e={u,v}=>(fP n).2 (h▸he))])))
 ·
  have g:∀ M∈z,(d\B0 M).prod vw*M.prod l=(d\B0 M).prod vw*M.prod ew+δ*((d\B0 M).prod vw*(M.erase {u,v}).prod ew):=by{intro M n;have b:=(fP n).2;have c:(M.erase {u,v}).prod l=(M.erase {u,v}).prod ew:=a1 rfl (λ e he=>by simp[l,n1 he]);rw[<-u1 M l b,<-u1 M ew b,c];simp[l];ring};rw[sC rfl g,s6];congr 1;by_cases w:t<1;{rw[ip w];apply s2;intro M n;have J:=(fP (fP n).1).2.1;have Q:=cR ⟨{u,v},(fP n).2⟩;omega};{rw[iN w,m5];refine s5 (λ M _=>M.erase {u,v}) ?_ ?_ ?_ ?_;{intro M n;have q:=(fP n).1;have b:=(fP n).2;simp only[j,z2,mF,z0] at q ⊢;refine⟨⟨λ e he=>⟨(q.1.1 e (m4 he)).1,sR ((q.1.1 e (m4 he)).2) (q.1.2 e (m4 he) {u,v} b (n1 he))⟩,λ e₁ h1 e₂ h2 k=>q.1.2 e₁ (m4 h1) e₂ (m4 h2) k⟩,by rw[d0 b,q.2.1],?_⟩;intro R E;obtain⟨e,O,x⟩:=q.2.2.2 R E;have k:e≠{u,v}:=λ h=>y R E (h▸x);exact⟨e,eR ⟨k,O⟩,x⟩};{intro S h1 T h2 N;rw[<-i1 (fP h1).2,<-i1 (fP h2).2,N]};{intro r o;simp only[mF,z0] at o;have i:({u,v}:F0 Z)∉r:=λ h=>(dP ((o.1.1 {u,v} h).2 (iS u {v}))).2 (iS u {v});have m:∀ e∈r,Disjoint e {u,v}:=λ e he=>(sD (o.1.1 e he).2).2;have K:z3 d (insert {u,v} r):=⟨λ e he=>by{rcases iP he with rfl|B;{exact⟨c5 F,iR G (oS H)⟩};{exact⟨(o.1.1 e B).1,(o.1.1 e B).2.trans a4⟩}},λ e₁ h1 e₂ h2 k=>by{rcases iP h1 with rfl|C<;>rcases iP h2 with rfl|D;{exact ab rfl k};{exact(m e₂ D).symm};{exact m e₁ C};{exact o.1.2 e₁ C e₂ D k}}⟩;refine⟨insert {u,v} r,fR (?_) (iS _ _),e2 i⟩;simp only[j,z2,mF,z0];refine⟨K,by rw[d3 i,o.2.1];omega,e4 _,?_⟩;intro R E;obtain⟨e,A,x⟩:=o.2.2 R E;exact⟨e,iM A,x⟩};{intro M n;rw[h1 d ((fP n).2)]}}
lemma Y1 (V:F0 Z)(H:G3 Z)(vw:Z->ℕ)(ew:F0 Z->ℕ)(X:E3 V H)(R1 R2 c:F0 Z)(a b u v:Z)(F:R1∈H)(G:R2∈H)(r:c={a,b})(y:c⊆V)(k:R1={a,b,u})(f:R2={a,b,v})(J:a≠b)(t:u≠v)(K:a≠u)(L:b≠u)(M:a≠v)(N:b≠v)(O:u∈V\c)(Q:v∈V\c)(p:∀ R∈(H.erase R1).erase R2,Disjoint R c)(x:ew c=0)(o:∀ R∈(H.erase R1).erase R2,¬({u,v}⊆R)) :
 let A:=(V\c)\{u,v};let W:=(H.erase R1).erase R2;let m:=(W.filter (λ R=>#(R∩{u,v})=1)).image (λ R=>R\{u,v});let B:=W.filter (λ R=>Disjoint R {u,v});let l:=ew {a,u}*ew {b,v}+ew {a,v}*ew {b,u}
 ∀ s:ℕ,z1 V ∅ H vw ew s=if s<2 then 0 else l*z1 A m B vw ew (s-2):=by
 intro A W m B l s;rw[Z2 V H vw ew R1 R2 c a b u v F G r y k f J t K L M N O Q p s,x];simp only[zero_mul,ite_self,zero_add];by_cases z:s<2;{simp[z]};{simp only[z,↓reduceIte];congr 1;unfold z1 z2;refine sC ?_ (λ _ _=>rfl);ext M';simp only[mF,z0];constructor;{rintro⟨q,g,n⟩;refine⟨q,g,?_,?_⟩;{intro e P;obtain⟨R,d,rfl⟩:=gP P;rw[mF] at d;obtain⟨D,j,E⟩:=n R d.1;have h:Disjoint D {u,v}:=(sD (q.1 D j).2).2;have Y:#(R\{u,v})=2:=by{have h1:=a7 R {u,v};have h2:=(X R (m4 (m4 d.1))).1;have h3:=d.2;omega};have i:D=R\{u,v}:=e0 (sR E h) (by rw[(q.1 D j).1,Y]);exact i▸j};{intro R d;exact n R (fP d).1}};{rintro⟨q,g,hF,C⟩;refine⟨q,g,λ R d=>?_⟩;have I:#(R∩{u,v})<=2:=le_trans (cL i4) (by rw[c5 t]);by_cases S:#(R∩{u,v})=0;{exact C R (fR d (disjoint_iff_inter_eq_empty.mpr (c0.mp S)))};{by_cases T:#(R∩{u,v})=1;{exact⟨R\{u,v},hF (gR R (fR d T) rfl),a4⟩};{exfalso;have U:#(R∩{u,v})=2:=by{omega};have i:R∩{u,v}={u,v}:=e0 i4 (by rw[c5 t,U]);exact o R d (i▸i3)}}}}
lemma X4 (V:F0 Z)(H:G3 Z)(vw:Z->ℕ)(ew:F0 Z->ℕ)(M:E3 V H)(R1 R2 c:F0 Z)(a b u v:Z)(z:R1∈H)(w:R2∈H)(d:c={a,b})(q:c⊆V)(g:R1={a,b,u})(j:R2={a,b,v})(A:a≠b)(m:u≠v)(B:a≠u)(C:b≠u)(D:a≠v)(E:b≠v)(F:u∈V\c)(G:v∈V\c)(l:∀ R∈(H.erase R1).erase R2,Disjoint R c)(y:ew c=0)(p:F0 Z)(n:p∈(H.erase R1).erase R2)(k:{u,v}⊆p)(s:ℕ):z1 V ∅ H vw ew s=0:=by{rw[Z2 V H vw ew R1 R2 c a b u v z w d q g j A m B C D E F G l s,y];simp only[zero_mul,ite_self,zero_add];by_cases r:s<2;{simp[r]};{rw[iN r];have t:(z4 ((V\c)\{u,v})).filter (λ M'=>#M'=s-2/\∀ R∈(H.erase R1).erase R2,∃ e∈M',e⊆R)=∅:=by{ext M';simp only[mF,n2,iff_false,not_and];intro K _ i;have x:=z0.mp K;obtain⟨e,o,L⟩:=i p n;have f:Disjoint e {u,v}:=(sD (x.1 e o).2).2;have N:#(p\{u,v})=1:=by{have h1:=a6 k;have h2:=c5 m;have O:=(M p (m4 (m4 n))).1;omega};have J:=cL (sR L f);rw[(x.1 e o).1,N] at J;omega};rw[t];simp}}
lemma X5 (V:F0 Z)(H:G3 Z)(vw:Z->ℕ)(ew:F0 Z->ℕ)(P:E3 V H)(R1 R2 c:F0 Z)(a b u v:Z)(N:R1∈H)(O:R2∈H)(i:c={a,b})(y:c⊆V)(k:R1={a,b,u})(f:R2={a,b,v})(Q:a≠b)(z:u≠v)(S:a≠u)(T:b≠u)(U:a≠v)(W:b≠v)(E:u∈V\c)(F:v∈V\c)(p:∀ R∈(H.erase R1).erase R2,Disjoint R c)(w:ew c=1) :
 let D:=V\c;let r:=(H.erase R1).erase R2;let q:=ew {a,u}*ew {b,v}+ew {a,v}*ew {b,u};let d:=λ e=>if (∀ R∈r,¬({u,v}⊆R))/\e={u,v} then ew {u,v}+q else ew e
 ∀ s:ℕ,z1 V ∅ H vw ew s=if s<1 then 0 else z1 D ∅ r vw d (s-1):=by
 intro D r q d s;rw[Z2 V H vw ew R1 R2 c a b u v N O i y k f Q z S T U W E F p s,w];by_cases j:∀ R∈r,¬({u,v}⊆R);{have g:d=λ e=>if e={u,v} then ew {u,v}+q else ew e:=by{funext e;dsimp[d];exact if_congr (and_iff_right j) rfl rfl};rw[g];by_cases m:s<1;{have o:s<2:=by{omega};simp[m,o]};{simp only[m,↓reduceIte,one_mul];rw[X3 D r vw ew u v z E F j q (s-1)];by_cases o:s<2;{have A:s-1<1:=by{omega};simp only[o,A,↓reduceIte,add_zero];rfl};{have A:¬(s-1<1):=by{omega};have l:s-1-1=s-2:=by{omega};simp only[o,A,↓reduceIte,l];rfl}}};{have g:d=ew:=by{funext e;dsimp[d];by_cases he:e={u,v}<;>simp[j,he]};rw[g];have n:∃ R∈r,{u,v}⊆R:=by{by_contra h;exact j (λ R hR l=>h ⟨R,hR,l⟩)};obtain⟨M,L,C⟩:=n;have G:∀ t:ℕ,(z4 (D\{u,v})).filter (λ M'=>#M'=t/\E2 r M')=∅:=by{intro t;ext M';simp only[mF,n2,iff_false,not_and];intro Y _ K;have J:=z0.mp Y;obtain⟨e,x,I⟩:=K M L;have B:Disjoint e {u,v}:=(sD (J.1 e x).2).2;have hc:#(M\{u,v})=1:=by{have h1:=a6 C;have h2:=c5 z;have h3:=(P M (m4 (m4 L))).1;omega};have X:=cL (sR I B);rw[(J.1 e x).1,hc] at X;omega};by_cases o:s<2;{simp[o,D,r]};{have m:¬s<1:=by{omega};simp[m,o,G,D,r]}}
lemma X6 (V:F0 Z)(vw:Z->ℕ)(ew:F0 Z->ℕ)(k:ℕ)(q:Fin k ↪ Z)(D:univ.map q=V) :
 let a:Fin k->ℕ:=λ i=>vw (q i);let w:Fin k->Fin k->ℕ:=λ i j=>if i=j then 0 else ew {q i,q j};let C:=(L0 k).flatMap (λ i=>(L0 k).map (λ j=>(i,j)));let p:=C.toFinset.filter (λ z=>z.1<z.2);let d:=λ z:Fin k×Fin k=>({z.1,z.2}:F0 (Fin k));let A:=p.powerset.filter (λ Q=>∀ g∈Q,∀ h∈Q,g≠h->Disjoint (d g) (d h))
 ∀ t:ℕ,z1 V ∅ ∅ vw ew t=(A.filter (λ Q=>#Q=t)).sum (λ Q=>((univ\Q.biUnion d).prod a)*Q.prod (λ z=>w z.1 z.2)):=by
 intro a w C p d A t;have l:∀ z:Fin k×Fin k,z∈p↔z.1<z.2:=by{intro z;simp only[p,C,mF,r8,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and,and_iff_right_iff_imp];intro _;exact⟨z.1,z.2,rfl⟩}
 let m:F0 (Fin k×Fin k)->G3 Z:=λ Q=>
  Q.image (λ z=>{q z.1,q z.2})
 have f:∀ b o:Fin k×Fin k,b.1<b.2->o.1<o.2->({q b.1,q b.2}:F0 Z)={q o.1,q o.2}->b=o:=by
  intro b o q8 j5 hp;have q2:q b.1∈({q o.1,q o.2}:F0 Z):=hp▸iS _ _
  have q3:q b.2∈({q o.1,q o.2}:F0 Z):=hp▸by simp
  simp only[mI,mS] at q2 q3;rcases q2 with ha|ha<;>rcases q3 with hb|hb;{exact ab ((q.injective ha).trans (q.injective hb).symm) (nL q8)};{exact Prod.ext (q.injective ha) (q.injective hb)};{have h1:=q.injective ha;have h2:=q.injective hb;omega};{exact ab ((q.injective ha).trans (q.injective hb).symm) (nL q8)}
 have n:∀ Q⊆p,Set.InjOn (λ z:Fin k×Fin k=>({q z.1,q z.2}:F0 Z)) Q:=λ Q P b h1 o h2 r=>f b o ((l b).mp (P h1)) ((l o).mp (P h2)) r;unfold z1;symm;refine s5 (λ Q _=>m Q) ?_ ?_ ?_ ?_;{intro Q P;simp only[A,mF,mP] at P;obtain⟨⟨u,F⟩,c⟩:=P;have G:∀ z∈Q,z.1<z.2:=λ z v=>(l z).mp (u v);simp only[z2,mF,z0];refine⟨⟨λ e he=>?_,λ e₁ h1 e₂ h2 q1=>?_⟩,?_,e4 _,by simp[E2]⟩;{obtain⟨z,v,rfl⟩:=gP he;refine⟨c5 (λ h=>nL (G z v) (q.injective h)),?_⟩;intro x hx;simp only[mI,mS] at hx;rcases hx with rfl|rfl<;>rw[<-D]<;>exact mem_map.mpr ⟨_,mem_univ _,rfl⟩};{obtain⟨b,k6,rfl⟩:=gP h1;obtain⟨o,k7,rfl⟩:=gP h2;have q4:b≠o:=λ h=>q1 (by rw[h]);have S:=F b k6 o k7 q4;rw[dL];intro x w0 w1;simp only[mI,mS] at w0 w1;rcases w0 with rfl|rfl<;>rcases w1 with h|h;{exact lP S (iS b.1 {b.2}) (q.injective h▸iS o.1 {o.2})};{exact lP S (iS b.1 {b.2}) (q.injective h▸iM (sS o.2))};{exact lP S (iM (sS b.2)) (q.injective h▸iS o.1 {o.2})};{exact lP S (iM (sS b.2)) (q.injective h▸iM (sS o.2))}};{rw[c8 (n Q u),c]}};{intro Q1 h1 Q2 h2 r;simp only[A,mF,mP] at h1 h2;have X:∀ z∈Q1,z.1<z.2:=λ z v=>(l z).mp (h1.1.1 v);have Y:∀ z∈Q2,z.1<z.2:=λ z v=>(l z).mp (h2.1.1 v);ext z;constructor<;>intro v;{have q0:({q z.1,q z.2}:F0 Z)∈m Q2:=r▸gR z v rfl;obtain⟨z',N,O⟩:=gP q0;exact(f z z' (X z v) (Y z' N) O.symm)▸N};{have q0:({q z.1,q z.2}:F0 Z)∈m Q1:=r.symm▸gR z v rfl;obtain⟨z',N,O⟩:=gP q0;exact(f z z' (Y z v) (X z' N) O.symm)▸N}};{intro M hM;rw[vM] at hM;obtain⟨U,W,_,_⟩:=hM;let Q:=p.filter (λ z=>({q z.1,q z.2}:F0 Z)∈M);have E:Q⊆p:=a3 _ _;have I:m Q=M:=by{ext e;simp only[m,Q,mem_image,mF];constructor;{rintro⟨z,⟨_,k4⟩,rfl⟩;exact k4};{intro L;obtain⟨x,y,k5,r⟩:=c2.mp (U.1 e L).1;have w8:x∈univ.map q:=D.symm▸(U.1 e L).2 (r▸by simp);have w9:y∈univ.map q:=D.symm▸(U.1 e L).2 (r▸by simp);obtain⟨i,_,rfl⟩:=mem_map.mp w8;obtain⟨j,_,rfl⟩:=mem_map.mp w9;have k0:i≠j:=λ h=>k5 (r9 q h);rcases l0 k0 with G|k8;{exact⟨(i,j),⟨(l (i,j)).mpr G,r▸L⟩,r.symm⟩};{exact⟨(j,i),⟨(l (j,i)).mpr k8,(r.trans (d7 _ _))▸L⟩,(r.trans (d7 _ _)).symm⟩}}};have H:∀ g∈Q,∀ h∈Q,g≠h->Disjoint (d g) (d h):=by{intro g hg h hh q1;have q7:({q g.1,q g.2}:F0 Z)≠{q h.1,q h.2}:=λ hp=>q1 (f g h ((l g).mp (fP hg).1) ((l h).mp (fP hh).1) hp);have S:=U.2 _ ((fP hg).2) _ ((fP hh).2) q7;rw[dL];intro x w2 w3;simp only[d,mI,mS] at w2 w3;rcases w2 with rfl|rfl<;>rcases w3 with R|R;{exact lP S (iS (q g.1) {q g.2}) (r9 q R.symm▸iS (q h.1) {q h.2})};{exact lP S (iS (q g.1) {q g.2}) (r9 q R.symm▸iM (sS (q h.2)))};{exact lP S (iM (sS (q g.2))) (r9 q R.symm▸iS (q h.1) {q h.2})};{exact lP S (iM (sS (q g.2))) (r9 q R.symm▸iM (sS (q h.2)))}};have c:#Q=t:=by{have hc:=c8 (n Q E);change #(m Q)=#Q at hc;rw[I,W] at hc;exact hc.symm};exact⟨Q,fR (fR (mP.mpr E) H) c,I⟩};{intro Q P;simp only[A,mF,mP] at P;obtain⟨⟨u,F⟩,_⟩:=P;have G:∀ z∈Q,z.1<z.2:=λ z v=>(l z).mp (u v);have J:(m Q).prod ew=Q.prod (λ z=>w z.1 z.2):=by{rw[prod_image (n Q u)];refine a1 rfl (λ z v=>?_);simp[w,nL (G z v)]};have T:B0 (m Q)=(Q.biUnion d).map q:=by{ext x;simp only[m,d,B0,mB,mem_image,mem_map,id_eq];constructor;{rintro⟨_,⟨z,v,rfl⟩,hx⟩;simp only[mI,mS] at hx;rcases hx with rfl|rfl;{exact⟨z.1,⟨z,v,iS z.1 {z.2}⟩,rfl⟩};{exact⟨z.2,⟨z,v,iM (sS z.2)⟩,rfl⟩}};{rintro⟨i,⟨z,v,hi⟩,rfl⟩;simp only[mI,mS] at hi;rcases hi with rfl|rfl;{exact⟨{q z.1,q z.2},⟨z,v,rfl⟩,iS _ _⟩};{exact⟨{q z.1,q z.2},⟨z,v,rfl⟩,iM (sS _)⟩}}};have B:V\B0 (m Q)=(univ\Q.biUnion d).map q:=by{rw[<-D,T,Finset.map_sdiff]};have K:(V\B0 (m Q)).prod vw=(univ\Q.biUnion d).prod a:=by{rw[B,prod_map]};rw[K,J]}
lemma z7 (V:F0 Z)(C:G3 Z)(z:l6 C)(c:l7 C)(M:G3 Z)(l:z3 V M)(j:E2 C M) :
 let t:=M.filter (λ e=>∃ R∈C,e⊆R);
 #t=#C/\B0 t⊆B0 C/\#(B0 t)=2*#C:=by
 intro t;have d:∀ R∈C,∀ q∈M,∀ g∈M,q⊆R->g⊆R->q=g:=by{intro R b q h1 g h2 o p;by_contra y;have D:=l.2 q h1 g h2 y;have r:=cL (u5 o p);rw[a9 D,(l.1 q h1).1,(l.1 g h2).1,z R b] at r;omega};have k:∀ e∈M,∀ m∈C,∀ n∈C,e⊆m->e⊆n->m=n:=by{intro e u m h1 n h2 o p;by_contra y;have r:=cL (i5 o p);have a:=c m h1 n h2 y;rw[(l.1 e u).1] at r;omega};have f:#t=#C:=by{symm;refine card_bij (λ R b=>Classical.choose (j R b)) ?_ ?_ ?_;{intro R b;have h:=cQ (j R b);exact fR h.1 ⟨R,b,h.2⟩};{intro m h1 n h2 w;have o:=cQ (j m h1);have p:=cQ (j n h2);exact k _ o.1 m h1 n h2 o.2 (w▸p.2)};{intro e u;obtain⟨A,R,b,v⟩:=fP u;have h:=cQ (j R b);exact⟨R,b,d R b _ h.1 e A h.2 v⟩}};have i:B0 t⊆B0 C:=by{intro x F;obtain⟨e,u,B⟩:=bP F;obtain⟨R,b,v⟩:=(fP u).2;exact bR R b (v B)};have s:z3 V t:=⟨λ e u=>l.1 e (fP u).1,λ q h1 g h2 y=>l.2 q (fP h1).1 g (fP h2).1 y⟩;exact⟨f,i,by rw[X1 s,f]⟩
lemma Y2 (V:F0 Z) (H C:G3 Z) (vw:Z->ℕ) (ew:F0 Z->ℕ) (l:C⊆H) (n:E4 H C) (i:B0 C⊆V) (q:∀ M,z3 V M->(E2 C M)->
 let b:=M.filter (λ e=>∃ R∈C,e⊆R);
 #b=#C/\B0 b⊆B0 C/\#(B0 b)=2*#C)
 (o:#(B0 C)=2*#C) :
 let J:=B0 C;let K:=(z4 J).filter (λ b=>(E1 C b)/\E2 C b);let cC:=K.sum (λ b=>b.prod ew)
 ∀ s:ℕ,z1 V ∅ H vw ew s=if s<#C then 0 else cC*z1 (V\J) ∅ (H\C) vw ew (s-#C):=by
 intro J K cC s;by_cases hs:s<#C;{rw[ip hs];unfold z1;apply s2;intro M A;rw[vM] at A;have c:=q M A.1 (λ R k=>A.2.2.2 R (l k));have q8:#(M.filter (λ e=>∃ R∈C,e⊆R))=#C:=c.1;have w0:#M=s:=A.2.1;have w2:#(M.filter (λ e=>∃ R∈C,e⊆R))<=#M:=card_filter_le _ _;omega}
 . simp[hs]
   unfold z1
   rw[show cC*_=(K ×ˢ z2 (V\J) ∅ (H\C) (s-#C)).sum (λ p=>p.1.prod ew*(((V\J)\B0 p.2).prod vw*p.2.prod ew)) by
    rw[sum_product];simp only[cC,sum_mul,m5];rw[sum_comm]]
   refine s5 (λ M _=>(M.filter (λ e=>∃ R∈C,e⊆R),M.filter (λ e=>¬∃ R∈C,e⊆R))) ?_ ?_ ?_ ?_;{intro M A;rw[vM] at A;obtain⟨f,q7,_,B⟩:=A;have c:=q M f (λ R k=>B R (l k));set b:=M.filter (λ e=>∃ R∈C,e⊆R);set N:=M.filter (λ e=>¬∃ R∈C,e⊆R);have g:B0 b=J:=e0 c.2.1 (by rw[c.2.2,o]);have F:b∈K:=fR (z0.mpr ⟨λ e he=>⟨(f.1 e (fP he).1).1,(a5 id he).trans c.2.1⟩,λ e₁ h1 e₂ h2 y=>f.2 e₁ (fP h1).1 e₂ (fP h2).1 y⟩) ⟨λ e he=>(fP he).2,λ R k=>by{obtain⟨e,d,j⟩:=B R (l k);exact⟨e,fR d ⟨R,k,j⟩,j⟩}⟩;have S:z3 (V\J) N:=⟨λ e he=>by{have d:=(fP he).1;refine⟨(f.1 e d).1,sR ((f.1 e d).2) (?_)⟩;rw[<-g,disjoint_biUnion_right];intro e' q3;have y:e≠e':=λ h=>((fP he).2) (h▸(fP q3).2);exact f.2 e d e' (fP q3).1 y},λ e₁ h1 e₂ h2 y=>f.2 e₁ (fP h1).1 e₂ (fP h2).1 y⟩;have O:#M=#b+#N:=h5 M _;have P:#b=#C:=c.1;refine mem_product.mpr ⟨F,fR (z0.mpr S) ⟨by change #N=s-#C;omega,e4 _,?_⟩⟩;intro R k;obtain⟨e,d,j⟩:=B R (dP k).1;have z:¬∃ R'∈C,e⊆R':=λ⟨R',hR',heR'⟩=>by{obtain⟨x,Q⟩:=l5 f e d;exact lP (n R' hR' R k) (heR' Q) (j Q)};exact⟨e,fR d z,j⟩};{intro M1 _ M2 _ q4;have h1:=r9 Prod.fst q4;have h2:=r9 Prod.snd q4;dsimp at h1 h2;rw[<-d9 (λ e=>∃ R∈C,e⊆R) M1,<-d9 (λ e=>∃ R∈C,e⊆R) M2,h1,h2]};{intro p hp;obtain⟨Y,q5⟩:=mem_product.mp hp;have r:=z0.mp (fP Y).1;have q0:=(fP Y).2.1;have a:=(fP Y).2.2;rw[vM] at q5;obtain⟨m,L,_,I⟩:=q5;have t:Disjoint p.1 p.2:=by{rw[dL];intro e v X;obtain⟨x,Q⟩:=l5 r e v;exact(dP ((m.1 e X).2 Q)).2 ((r.1 e v).2 Q)};have q1:z3 V (p.1∪p.2):=⟨λ e he=>by{rcases uP he with h1|h2;{exact⟨(r.1 e h1).1,(r.1 e h1).2.trans i⟩};{exact⟨(m.1 e h2).1,(m.1 e h2).2.trans a4⟩}},λ e₁ h1 e₂ h2 y=>by{rcases uP h1 with D|D<;>rcases uP h2 with E|E;{exact r.2 e₁ D e₂ E y};{exact(sD (m.1 e₂ E).2).2.symm.mono_left (r.1 e₁ D).2};{exact(sD (m.1 e₁ D).2).2.mono_right (r.1 e₂ E).2};{exact m.2 e₁ D e₂ E y}}⟩;have T:∀ e∈p.2,¬∃ R∈C,e⊆R:=λ e h2 ⟨R,k,j⟩=>by{obtain⟨x,Q⟩:=l5 m e h2;exact(dP ((m.1 e h2).2 Q)).2 (bR R k (j Q))};have U:=h6 (λ e=>∃ R∈C,e⊆R) q0 T;have u:#p.1=#C:=by{have c:=q (p.1∪p.2) q1 (λ R k=>by{obtain⟨e,v,j⟩:=a R k;exact⟨e,m2 _ v,j⟩});rw[U.1] at c;exact c.1};refine⟨p.1∪p.2,fR (z0.mpr q1) ⟨by rw[a9 t,u,L];omega,e4 _,?_⟩,Prod.ext U.1 U.2⟩;intro R k;by_cases q2:R∈C;{obtain⟨e,v,j⟩:=a R q2;exact⟨e,m2 _ v,j⟩};{obtain⟨e,X,j⟩:=I R (dR k q2);exact⟨e,m3 _ X,j⟩}};{intro M A;rw[vM] at A;have c:=q M A.1 (λ R k=>A.2.2.2 R (l k));set b:=M.filter (λ e=>∃ R∈C,e⊆R);set N:=M.filter (λ e=>¬∃ R∈C,e⊆R);have g:B0 b=J:=e0 c.2.1 (by rw[c.2.2,o]);have w:M=b∪N:=(d9 _ M).symm;have t:Disjoint b N:=e3 M M _;have G:V\B0 M=(V\J)\B0 N:=by{rw[w,bU,g];ext x;simp;tauto};have W:M.prod ew=b.prod ew*N.prod ew:=by{rw[w,t6 t]};rw[G,W];ring}
lemma Z3 (C D:G3 Z)(c:l6 C)(e:D⊆C)(b:∀ S:G3 Z,D⊆S->S⊆C->S≠C->∃ R∈C\S,∃ T∈S,¬Disjoint R T):#(B0 C)+2*#D<=#(B0 D)+2*#C:=by
 suffices h:∀ k:ℕ,∀ S:G3 Z,D⊆S->S⊆C->#(C\S)<=k->#(B0 C)+2*#S<=#(B0 S)+2*#C by
  exact h #(C\D) D (subset_refl D) e (le_refl _)
 intro k
 induction k with
 | zero=>
  intro S _ l h0;have f:C\S=∅:=c0.mp (Nat.le_zero.mp h0);have i:S=C:=Subset.antisymm l (sdiff_eq_empty_iff_subset.mp f);rw[i]
 | succ k ih=>
  intro S u l B;by_cases p:S=C;{rw[p]};{obtain⟨R,g,T,z,v⟩:=b S u l p;have m:=(dP g).1;have j:=(dP g).2;let o:=insert R S;have n:D⊆o:=u.trans (subset_insert R S);have r:o⊆C:=iR m l;have q:#(C\o)<=k:=by{have t:C\o=(C\S).erase R:=by{ext X;simp[o,not_or];tauto};rw[t,d0 g];omega};have A:=ih o n r q;have d:#o=#S+1:=d3 j;have y:#(B0 o)<=#(B0 S)+2:=by{rw[bI];rw[n0] at v;obtain⟨x,a,w⟩:=v;have s:x∈B0 S:=bR T z w;have h1:=a8 R (B0 S);have h2:1<=#(R∩B0 S):=cR ⟨x,nR a s⟩;rw[c R m] at h1;omega};omega}
lemma X7 (C:G3 Z)(u:Z)(a:l6 C)(A:l7 C)(q8:#(B0 C)=2*#C+1)(q0:l9 C)(M1 M2:G3 Z)(m:z3 (B0 C) M1)(B:z3 (B0 C) M2)(Y:E1 C M1)(q9:E1 C M2)(i:E2 C M1)(E:E2 C M2)(F:B0 C\B0 M1={u})(G:B0 C\B0 M2={u}):M1=M2:=by{by_contra k0;let VC:=B0 C;let f:=M1\M2;let Q:=M2\M1;let s:=M1∩M2;have H:B0 M1=B0 M2:=by{have h1:B0 M1=VC\{u}:=by{ext x;simp only[mD,mS];constructor;{intro hx;refine⟨(Z9 m) hx,λ z=>?_⟩;exact(dP (F▸sS u)).2 (z▸hx)};{rintro⟨M,z⟩;by_contra b;exact z (sP (F▸dR M b))}};have h2:B0 M2=VC\{u}:=by{ext x;simp only[mD,mS];constructor;{intro hx;refine⟨(Z9 B) hx,λ z=>?_⟩;exact(dP (G▸sS u)).2 (z▸hx)};{rintro⟨M,z⟩;by_contra b;exact z (sP (G▸dR M b))}};exact h1.trans h2.symm};have q1:B0 f=B0 Q:=by{have h1:B0 f=B0 M1\B0 s:=by{ext x;simp only[f,s,B0,mB,mD,mN,id_eq];constructor;{rintro⟨e,⟨j,o⟩,d⟩;refine⟨⟨e,j,d⟩,?_⟩;rintro⟨W,⟨p,c⟩,N⟩;have r:e=W:=by{by_contra t;exact lP (m.2 e j W p t) d N};exact o (r▸c)};{rintro⟨⟨e,j,d⟩,b⟩;exact⟨e,⟨j,λ o=>b ⟨e,⟨j,o⟩,d⟩⟩,d⟩}};have h2:B0 Q=B0 M2\B0 s:=by{ext x;simp only[Q,s,B0,mB,mD,mN,id_eq];constructor;{rintro⟨e,⟨o,j⟩,d⟩;refine⟨⟨e,o,d⟩,?_⟩;rintro⟨W,⟨p,c⟩,N⟩;have r:e=W:=by{by_contra t;exact lP (B.2 e o W c t) d N};exact j (r▸p)};{rintro⟨⟨e,o,d⟩,b⟩;exact⟨e,⟨o,λ j=>b ⟨e,⟨j,o⟩,d⟩⟩,d⟩}};rw[h1,h2,H]};let D:=C.filter (λ R=>¬∃ e∈s,e⊆R);have l:D⊆C:=a3 _ _;have J:f=M1.filter (λ e=>∃ R∈D,e⊆R):=by{ext e;simp only[f,D,s,mD,mF,mN];constructor;{rintro⟨j,o⟩;obtain⟨R,w,X⟩:=Y e j;refine⟨j,R,⟨w,?_⟩,X⟩;rintro⟨W,⟨p,c⟩,w6⟩;have r:e=W:=by{by_contra t;have hd:=m.2 e j W p t;have k1:=cL (u5 X w6);rw[a9 hd,(m.1 e j).1,(m.1 W p).1,a R w] at k1;omega};exact o (r▸c)};{rintro⟨j,R,⟨_,L⟩,X⟩;exact⟨j,λ o=>L ⟨e,⟨j,o⟩,X⟩⟩}};have v:#f=#D/\#(B0 f)=2*#D:=by{have k2:l6 D:=λ R hR=>a R (l hR);have q2:l7 D:=λ R1 h1 R2 h2=>A R1 (l h1) R2 (l h2);have q3:E2 D M1:=λ R hR=>i R (l hR);have U:=z7 VC D k2 q2 M1 m q3;rw[<-J] at U;exact⟨U.1,U.2.2⟩};have q6:#M1=#C:=by{have U:=z7 VC C a A M1 m i;have hf:M1.filter (λ e=>∃ R∈C,e⊆R)=M1:=r1 (λ e he=>Y e he);rw[hf] at U;exact U.1};have q7:#M2=#C:=by{have U:=z7 VC C a A M2 B E;have hf:M2.filter (λ e=>∃ R∈C,e⊆R)=M2:=r1 (λ e he=>q9 e he);rw[hf] at U;exact U.1};have q4:D.Nonempty:=by{rw[<-card_pos,<-v.1];by_contra h0;have k4:#(M1\M2)=0:=by{change #f=0;omega};have n:M1⊆M2:=sdiff_eq_empty_iff_subset.mp (c0.mp k4);exact k0 (e0 n (by omega))};have K:B0 D⊆B0 f:=by{intro x hx;obtain⟨R,w7,w8⟩:=bP hx;have w:R∈C:=l w7;have L:=(fP w7).2;obtain⟨q,y,O⟩:=i R w;obtain⟨g,k,P⟩:=E R w;have w1:q∈f:=dR y (λ h=>L ⟨q,nR y h,O⟩);have w2:g∈Q:=dR k (λ h=>L ⟨g,nR h k,P⟩);have w3:q≠g:=λ h=>L ⟨q,nR y (h▸k),O⟩;have V:q∪g=R:=by{apply e0 (u5 O P);have h1:=a8 q g;have k9:#(q∩g)<2:=by{by_contra j0;have I:2<=#(q∩g):=by{omega};have w4:q∩g=q:=e0 i3 (by rw[(m.1 q y).1];exact I);have w5:q∩g=g:=e0 i4 (by rw[(B.1 g k).1];exact I);exact w3 (w4.symm.trans w5)};rw[(m.1 q y).1,(B.1 g k).1] at h1;rw[a R w];omega};rw[<-V] at w8;rcases uP w8 with k6|k7;{exact bR q w1 k6};{rw[q1];exact bR g w2 k7}};have w9:#(B0 D)<=2*#D:=by{rw[<-v.2];exact cL K};have k5:=Z3 C D a l (λ S hDS hSC hneC=>q0 S (q4.mono hDS) hSC hneC);omega}
lemma X8 (V VC:F0 Z)(j:Z)(vw:Z->ℕ)(ew:F0 Z->ℕ)(f:Z->ℕ)(A:j∈VC)(b:VC⊆V)(n:∀ u∈VC,vw u=1)(i:∀ u∈VC,f u<=1)(r:∀ x∈V,∀ y∈V,x≠y->ew {x,y}<=5*vw x*vw y) :
 let D:=insert j (V\VC);let g:Z->ℕ:=λ x=>if x=j then VC.sum (λ u=>f u*vw u) else vw x
 let k:F0 Z->ℕ:=λ e=>
  if j∈e then
   if h:#(e.erase j)=1 then
    let w:=Classical.choose (e1 h)
    VC.sum (λ u=>f u*ew {u,w})
   else ew e
  else ew e
 g j<=#VC/\(∀ x∈D,∀ y∈D,x≠y->k {x,y}<=5*g x*g y):=by
 intro D g k;have d:g j=VC.sum f:=by{simp only[g,↓reduceIte];exact sC rfl (λ u hu=>by rw[n u hu,mul_one])};have l:g j<=#VC:=by{rw[d];exact(t1 i).trans (by simp)};have q:∀ w∈V\VC,k {j,w}=VC.sum (λ u=>f u*ew {u,w}):=by{intro w E;have B:w≠j:=λ h=>(dP E).2 (h▸A);have s:=h7 B;have v:#(({j,w}:F0 Z).erase j)=1:=by{rw[s,cS]};have C:Classical.choose (e1 v)=w:=by{have c:=cQ (e1 v);exact(u2 (s.symm.trans c)).symm};simp only[k,iS,↓reduceIte,v,↓reduceDIte,C]}
 have a:∀ z∈V\VC,VC.sum (λ u=>f u*ew {u,z})<=5*VC.sum f*vw z:=λ z t=>by
  have h1:VC.sum (λ u=>f u*ew {u,z})<=VC.sum (λ u=>f u*(5*1*vw z)):=t1 (λ u hu=>Nat.mul_le_mul_left (f u) (by
   have h:=r u (b hu) z (dP t).1 (λ h=>(dP t).2 (h▸hu));rwa[n u hu] at h))
  rw[<-sum_mul] at h1;linarith
 refine⟨l,λ x hx y hy hxy=>?_⟩;by_cases o:x=j;{subst o;have t:=(iP hy).resolve_left hxy.symm;rw[q y t,d];simp only[g,hxy.symm,↓reduceIte];exact a y t};{by_cases p:y=j;{subst p;have t:=(iP hx).resolve_left o;rw[d7,q x t,d];simp only[g,o,↓reduceIte];have:=a x t;linarith};{have m:j∉({x,y}:F0 Z):=by{simp only[mI,mS,not_or];exact⟨Ne.symm o,Ne.symm p⟩};simp only[k,m,↓reduceIte,g,o,p];exact r x (dP ((iP hx).resolve_left o)).1 y (dP ((iP hy).resolve_left p)).1 hxy}}
lemma Y3 (V:F0 Z) (H C:G3 Z) (vw:Z->ℕ) (ew:F0 Z->ℕ) (q3:C⊆H) (k7:E4 H C) (q4:B0 C⊆V) (k:∀ M,z3 V M->(E2 C M)->
 let W:=M.filter (λ e=>∃ R∈C,e⊆R);
 #W=#C/\B0 W⊆B0 C/\#(B0 W)=2*#C)
 (v1:#(B0 C)=2*#C+1)
 (N:Z) (k3:N∈B0 C) :
 let c:=B0 C
 let v9:=λ u:Z=>(z4 c).filter (λ W=>
  (E1 C W)/\(E2 C W)/\c\B0 W={u})
 let cu:Z->ℕ:=λ u=>(v9 u).sum (λ W=>W.prod ew);let V':=insert N (V\c);let H':=H\C;let f7:Z->ℕ:=λ x=>if x=N then c.sum (λ u=>cu u*vw u) else vw x
 let f8:F0 Z->ℕ:=λ e=>
  if N∈e then
   if h:#(e.erase N)=1 then
    let w:=Classical.choose (e1 h)
    c.sum (λ u=>cu u*ew {u,w})
   else ew e
  else ew e
 ∀ s:ℕ,z1 V ∅ H vw ew s=if s<#C then 0 else z1 V' ∅ H' f7 f8 (s-#C):=by
 intro c v9 cu V' H' f7 f8 s;let j:F0 Z->Prop:=λ e=>∃ R∈C,e⊆R;have g5:∀ w∈V\c,f8 {N,w}=c.sum (λ u=>cu u*ew {u,w}):=by{intro w hw;have F:w≠N:=λ h=>(dP hw).2 (h▸k3);have qy:=h7 F;have g6:#(({N,w}:F0 Z).erase N)=1:=by{rw[qy,cS]};have wn:Classical.choose (e1 g6)=w:=by{have P:=cQ (e1 g6);exact(u2 (qy.symm.trans P)).symm};simp only[f8,iS,↓reduceIte,g6,↓reduceDIte,wn]};have k1:∀ e,N∉e->f8 e=ew e:=λ e h=>by{simp[f8,h]};by_cases hs:s<#C;{rw[ip hs];unfold z1;apply s2;intro M hM;rw[vM] at hM;have hC:=k M hM.1 (λ R hR=>hM.2.2.2 R (q3 hR));have qe:#(M.filter j)=#C:=hC.1;have wv:#M=s:=hM.2.1;have ww:#(M.filter j)<=#M:=card_filter_le _ _;omega}
 . simp[hs]
   unfold z1;set p4:=z2 V ∅ H s;set qc:=z2 V' ∅ H' (s-#C)
   let Q:G3 Z->G3 Z:=λ M=>
    (M.filter (λ e=>¬j e)).image (λ e=>if Disjoint e c then e else insert N (e\c))
   have q:∀ M∈p4,Q M∈qc/\∃ u∈c,(M.filter j)∈v9 u:=by
    intro M hM;simp only[p4,vM] at hM;obtain⟨S,wm,_,j1⟩:=hM;have hC:=k M S (λ R hR=>j1 R (q3 hR));set W:=M.filter j;set z:=M.filter (λ e=>¬j e);have g7:#(c\B0 W)=1:=by{have h1:#(c\B0 W)+#(B0 W)=#c:=a6 hC.2.1;have h2:#(B0 W)=2*#C:=hC.2.2;have h3:#c=2*#C+1:=v1;omega};obtain⟨u,b4⟩:=e1 g7;have qf:u∈c:=(dP (b4▸sS u)).1
    have x9:W∈v9 u:=fR (z0.mpr ⟨λ e d=>⟨(S.1 e (fP d).1).1,(a5 id d).trans hC.2.1⟩,λ n h1 r h2 F=>S.2 n (fP h1).1 r (fP h2).1 F⟩) ⟨λ e d=>(fP d).2,λ R hR=>by
     obtain⟨e,y8,J⟩:=j1 R (q3 hR);exact⟨e,fR y8 ⟨R,hR,J⟩,J⟩,b4⟩
    have f4:∀ e∈z,e∩c⊆{u}:=by{intro e d x Y;rw[<-b4,mD];refine⟨(nP Y).2,λ hx_in=>?_⟩;obtain⟨e',x2,x3⟩:=bP hx_in;have F:e≠e':=λ h=>(fP d).2 (h▸(fP x2).2);exact lP (S.2 e (fP d).1 e' (fP x2).1 F) (nP Y).1 x3};have A:∀ e∈z,(Disjoint e c/\(if Disjoint e c then e else insert N (e\c))=e)\/(∃ w∈V\c,e={u,w}/\(if Disjoint e c then e else insert N (e\c))={N,w}):=by{intro e d;by_cases hd:Disjoint e c;{left;exact⟨hd,ip hd⟩};{right;have g8:(e∩c).Nonempty:=nD hd |> λ⟨x,h1,h2⟩=>⟨x,nR h1 h2⟩;have k8:e∩c={u}:=e0 (f4 e d) (by rw[cS];exact g8.card_pos);have f5:#(e\c)=1:=by{have h1:=a7 e c;have h2:=(S.1 e (fP d).1).1;rw[k8,cS] at h1;omega};obtain⟨w,b5⟩:=e1 f5;have b8:w∈e\c:=b5▸sS w;have qg:e={u,w}:=by{ext x;rw[h8 e c,k8,b5];simp};exact⟨w,dR ((S.1 e (fP d).1).2 (dP b8).1) ((dP b8).2),qg,by rw[iN hd,b5]⟩}};have g9:Set.InjOn (λ e=>if Disjoint e c then e else insert N (e\c)) z:=by{intro n h1 r h2 I;dsimp at I;by_contra F;rcases A n h1 with⟨qs,y9⟩|⟨w1,wr,k4,y9⟩<;>rcases A r h2 with⟨qt,qa⟩|⟨w2,ws,k5,qa⟩;{rw[y9,qa] at I;exact F I};{rw[y9,qa] at I;exact lP qs (I▸iS N {w2}) k3};{rw[y9,qa] at I;exact lP qt (I.symm▸iS N {w1}) k3};{exact lP (S.2 n (fP h1).1 r (fP h2).1 F) (k4▸iS u {w1}) (k5▸iS u {w2})}};have v2:z3 V' (Q M):=by{refine⟨λ e' f1=>?_,λ e1' h1 e2' h2 F=>?_⟩;{obtain⟨e,d,rfl⟩:=gP f1;rcases A e d with⟨hd,I⟩|⟨w,hw,_,I⟩;{rw[I];exact⟨(S.1 e (fP d).1).1,(sR ((S.1 e (fP d).1).2) hd).trans (subset_insert _ _)⟩};{rw[I];have wa:N≠w:=λ h=>(dP hw).2 (h▸k3);exact⟨c5 wa,λ x Y=>by{rcases iP Y with rfl|Y;{exact iS _ _};{rw[sP Y];exact iM hw}}⟩}};{obtain⟨n,x4,rfl⟩:=gP h1;obtain⟨r,x5,rfl⟩:=gP h2;have wb:n≠r:=λ h=>F (by rw[h]);have f3:=S.2 n (fP x4).1 r (fP x5).1 wb;rcases A n x4 with⟨qs,p1⟩|⟨w1,wr,k4,p1⟩<;>rcases A r x5 with⟨qt,p2⟩|⟨w2,ws,k5,p2⟩;{rw[p1,p2];exact f3};{rw[p1,p2];exact lR (λ x j9 f0=>(iP f0).elim (λ h=>lP qs j9 (h▸k3)) (λ h=>lP f3 (sP h▸j9) (k5▸iM (sS w2))))};{rw[p1,p2];exact(lR (λ x f0 j9=>(iP j9).elim (λ h=>lP qt f0 (h▸k3)) (λ h=>lP f3 (k4▸iM (sS w1)) (sP h▸f0)))).symm};{exact ab (lP f3 (k4▸iS u {w1}) (k5▸iS u {w2})) id}}};have qd:#M=#W+#z:=h5 M _;have qe:#W=#C:=hC.1;have f9:#(Q M)=s-#C:=by{unfold Q;rw[c8 g9];omega};refine⟨fR (z0.mpr v2) ⟨f9,e4 _,?_⟩,u,qf,x9⟩;intro R hR;obtain⟨e,y8,J⟩:=j1 R (dP hR).1;have y0:Disjoint R c:=lR (λ x hxR j5=>by{obtain⟨R1,x6,wk⟩:=bP j5;exact lP (k7 R1 x6 R hR) wk hxR});have b9:Disjoint e c:=y0.mono_left J;have qh:¬∃ R1∈C,e⊆R1:=λ⟨R1,x6,heR1⟩=>by{obtain⟨x,Y⟩:=l5 S e y8;exact lP b9 Y (bR R1 x6 (heR1 Y))};exact⟨e,gR e (fR y8 qh) (ip b9),J⟩
   rw[<-sum_fiberwise_of_maps_to (λ M hM=>(q M hM).1)];refine sC rfl (λ M' hM'=>?_);simp only[qc,vM] at hM';obtain⟨D,g3,_,p3⟩:=hM';have g0:∀(M:G3 Z) (hM:M∈p4) (u:Z),c\B0 (M.filter j)={u}->Classical.choose (q M hM).2=u:=λ M hM u hu=>u2 ((fP (cQ (q M hM).2).2).2.2.2.symm.trans hu);have q5:∀(W:G3 Z) (u:Z),c\B0 W={u}->∀ y∈c,y∈B0 W\/y=u:=λ W u hu y hy=>by{by_cases h:y∈B0 W;exact oL h;exact oR (sP (hu▸dR hy h))};let v3:=c.sigma (λ u=>v9 u);by_cases X:N∈B0 M'
   . obtain⟨l,i,qu⟩:=bP X
     obtain⟨a,b,wh,w3⟩:=c2.mp (D.1 l i).1;have qi:∃ w∈V\c,l={N,w}:=by{rcases iP (w3▸qu)with rfl|hb;{exact⟨b,(iP ((D.1 l i).2 (w3▸iM (sS b)))).resolve_left wh.symm,w3⟩};{obtain rfl:N=b:=sP hb;exact⟨a,(iP ((D.1 l i).2 (w3▸iS a {N}))).resolve_left wh,w3.trans (d7 _ _)⟩}};obtain⟨w,hw,t⟩:=qi;have q6:∀ u:Z,({u,w}:F0 Z)∉M'.erase l:=λ u h=>lP (D.2 {u,w} (m4 h) l i (n1 h)) (iM (sS w)) (t▸iM (sS w))
     trans (v3.sum (λ p=>(V'\B0 M').prod vw*((M'.erase l).prod ew*ew {p.1,w}*p.2.prod ew)))
     ·
      have L:∀ u M (w7:M∈p4) (q2:Q M=M') (qq:c\B0 (M.filter j)={u}),M.filter (λ e=>¬j e)=insert {u,w} (M'.erase l):=by{intro u M w7 q2 qq;have T:∀ e∈M.filter (λ e=>¬j e),(Disjoint e c/\e∈M'.erase l)\/e={u,w}:=by{intro e d;have y1:(if Disjoint e c then e else insert N (e\c))∈M':=q2▸gR e d rfl;by_cases hd:Disjoint e c;{rw[ip hd] at y1;exact oL ⟨hd,eR ⟨λ h=>lP hd (h▸t▸iS N {w}) k3,y1⟩⟩};{right;rw[iN hd] at y1;have y2:insert N (e\c)=l:=by{by_contra F;exact lP (D.2 _ y1 l i F) (iS _ _) (t▸iS N {w})};have p5:e\c={w}:=by{have h1:=r9 (·.erase N) y2;rw[e2 (λ h=>(dP h).2 k3),t] at h1;exact h1.trans (h7 (λ h=>(dP hw).2 (h▸k3)))};have p6:e∩c={u}:=by{have wc:e∩c⊆{u}:=λ x Y=>by{rw[<-qq,mD];refine⟨(nP Y).2,λ hxin=>?_⟩;obtain⟨e',f1,x3⟩:=bP hxin;have F:e≠e':=λ h=>(fP d).2 (h▸(fP f1).2);exact lP ((z0.mp (fP w7).1).2 e (fP d).1 e' (fP f1).1 F) (nP Y).1 x3};have qj:(e∩c).Nonempty:=nD hd |> λ⟨x,h1,h2⟩=>⟨x,nR h1 h2⟩;exact e0 wc (by rw[cS];exact qj.card_pos)};ext x;rw[h8 e c,p6,p5];simp}};ext e;simp only[mI];constructor;{intro d;rcases T e d with⟨_,g2⟩|rfl;exact oR g2;exact oL rfl};{rintro(rfl|d);{obtain⟨e',f1,j6⟩:=gP (q2.symm▸i);rcases T e' f1 with⟨hd,g2⟩|rfl;{rw[ip hd] at j6;exact ab j6 (n1 g2)};{exact f1}};{obtain⟨e',f1,j6⟩:=gP (q2.symm▸m4 d);rcases T e' f1 with⟨hd,_⟩|rfl;{rw[ip hd] at j6;exact j6▸f1};{exfalso;have v4:¬Disjoint ({u,w}:F0 Z) c:=λ hd=>lP hd (iS u {w}) (dP (qq▸sS u)).1;rw[iN v4] at j6;exact lP (D.2 e (m4 d) l i (n1 d)) (j6▸iS _ _) (t▸iS N {w})}}}}
      refine s5 (λ M hM=>
       let hu:=(q M (fP hM).1).2
       ⟨Classical.choose hu,M.filter j⟩) ?_ ?_ ?_ ?_
      {intro M hM;have P:=cQ (q M (fP hM).1).2;exact m0.mpr ⟨P.1,P.2⟩};{intro M1 h1 M2 h2 I;have y3:=(fP h1).1;have ql:=(fP h2).1;have b0:M1.filter j=M2.filter j:=by{have:=r9 Sigma.snd I;simpa using this};have wd:Classical.choose (q M1 y3).2=Classical.choose (q M2 ql).2:=r9 Sigma.fst I;set u:=Classical.choose (q M1 y3).2;have wo:=(fP (cQ (q M1 y3).2).2).2.2.2;have we:=(fP (cQ (q M2 ql).2).2).2.2.2;rw[<-wd] at we;rw[<-d9 j M1,<-d9 j M2,b0,L u M1 y3 ((fP h1).2) wo,L u M2 ql ((fP h2).2) we]}
      . intro p hp
        obtain⟨j7,qv⟩:=m0.mp hp;obtain⟨b6,b7,w4,k6⟩:=fP qv;have O:=z0.mp b6;let M:=p.2∪insert {p.1,w} (M'.erase l);have b1:p.1∉B0 p.2:=(dP (k6▸sS p.1)).2;have v5:p.1≠w:=λ h=>(dP hw).2 (h▸j7);have K:∀ e∈M'.erase l,e⊆V\c:=λ e d x Y=>by{rcases iP ((D.1 e (m4 d)).2 Y)with rfl|qw;{exact ab (lP (D.2 e (m4 d) l i (n1 d)) Y (t▸iS x {w})) id};{exact qw}}
        have g1:z3 V M:=⟨λ e d=>by{rcases uP d with h1|h2;{exact⟨(O.1 e h1).1,(O.1 e h1).2.trans q4⟩};{rcases iP h2 with rfl|w5;{exact⟨c5 v5,λ x Y=>by{rcases iP Y with rfl|Y;{exact q4 j7};{rw[sP Y];exact(dP hw).1}}⟩};{exact⟨(D.1 e (m4 w5)).1,(K e w5).trans a4⟩}}},λ n h1 r h2 F=>by
         have E:∀ e∈M'.erase l,Disjoint e c:=λ e d=>(sD (K e d)).2;have k2:∀ e∈M'.erase l,w∉e:=λ e d hwe=>lP (D.2 e (m4 d) l i (n1 d)) hwe (t▸iM (sS w));have q7:∀ e∈p.2,Disjoint e {p.1,w}:=λ e d=>by{rw[dL];intro x qr x0;rcases iP x0 with rfl|x0;{exact b1 (bR e d qr)};{rw[sP x0] at qr;exact(dP hw).2 ((O.1 e d).2 qr)}};rcases uP h1 with h1|h1<;>rcases uP h2 with h2|h2;{exact O.2 n h1 r h2 F};{rcases iP h2 with rfl|w5;{exact q7 n h1};{exact(E r w5).symm.mono_left (O.1 n h1).2}};{rcases iP h1 with rfl|j8;{exact(q7 r h2).symm};{exact(E n j8).mono_right (O.1 r h2).2}}
         . rcases iP h1 with rfl|j8<;>rcases iP h2 with rfl|w5
           {exact ab rfl F};{exact lR (λ x j9 f0=>by{rcases iP j9 with rfl|j9;{exact lP (E r w5) f0 j7};{exact k2 r w5 (sP j9▸f0)}})}
           . exact(lR (λ x f0 j9=>by
              rcases iP f0 with rfl|f0;{exact lP (E n j8) j9 j7}
              . exact k2 n j8 (sP f0▸j9))).symm
           {exact D.2 n (m4 j8) r (m4 w5) F}⟩
        have q0:∀ e∈insert {p.1,w} (M'.erase l),¬∃ R∈C,e⊆R:=λ e d ⟨R,hR,J⟩=>by{rcases iP d with rfl|h2;{exact(dP hw).2 (bR R hR (J (iM (sS w))))};{obtain⟨x,Y⟩:=l5 D e (m4 h2);exact(dP (K e h2 Y)).2 (bR R hR (J Y))}};have v6:=h6 j b7 q0;have m:M.filter j=p.2:=v6.1;have B:M.filter (λ e=>¬j e)=insert {p.1,w} (M'.erase l):=v6.2;have k9:#M=s:=by{have hC:=k M g1 (λ R hR=>by{obtain⟨e,d,J⟩:=w4 R hR;exact⟨e,m2 _ d,J⟩});rw[m] at hC;have q1:Disjoint p.2 (insert {p.1,w} (M'.erase l)):=by{rw[<-m,<-B];exact e3 M M _};have j0:=q6 p.1;have g6:#M=#p.2+#(insert {p.1,w} (M'.erase l)):=a9 q1;rw[d3 j0,card_erase_add_one i,hC.1,g3] at g6;omega};have v:M∈p4:=fR (z0.mpr g1) ⟨k9,e4 _,λ R hR=>by{by_cases p7:R∈C;{obtain⟨e,d,J⟩:=w4 R p7;exact⟨e,m2 _ d,J⟩};{obtain⟨e,d,J⟩:=p3 R (dR hR p7);have F:e≠l:=λ h=>by{have wf:N∈R:=J (h▸t▸iS N {w});obtain⟨R1,x6,qx⟩:=bP k3;exact lP (k7 R1 x6 R (dR hR p7)) qx wf};exact⟨e,m3 _ (iM (eR ⟨F,d⟩)),J⟩}}⟩;have w6:Q M=M':=by{unfold Q;rw[B,image_insert];have v4:¬Disjoint ({p.1,w}:F0 Z) c:=λ hd=>lP hd (iS p.1 {w}) j7;have q8:({p.1,w}:F0 Z)\c={w}:=by{ext x;simp only[mD,mI,mS];constructor;{rintro⟨rfl|rfl,Y⟩;exact ab j7 Y;rfl};{rintro rfl;exact⟨oR rfl,(dP hw).2⟩}};rw[iN v4,q8,h2 (λ e d=>ip (sD (K e d)).2),<-t,i1 i]};refine⟨M,fR v w6,?_⟩;have f6:Classical.choose (q M v).2=p.1:=g0 M v p.1 (by rw[m];exact k6);apply Sigma.ext f6;simp[m]
      {intro M hM;have w7:=(fP hM).1;have hC:=k M (z0.mp (fP w7).1) (λ R hR=>((fP w7).2.2.2) R (q3 hR));set u:=Classical.choose (q M w7).2;have G:=cQ (q M w7).2;have q9:=(fP G.2).2.2.2;set W:=M.filter j;set z:=M.filter (λ e=>¬j e);have o:z=insert {u,w} (M'.erase l):=L u M w7 ((fP hM).2) q9;have j2:M=W∪z:=(d9 _ M).symm;have q1:Disjoint W z:=e3 M M _;have q8:V\B0 M=V'\B0 M':=by{have y4:B0 M'=({N,w}:F0 Z)∪B0 (M'.erase l):=t▸h0 i;rw[j2,o,bU,bI,y4];ext x;simp only[V',mD,mU,mI,mS];have j3:=q5 W u q9;constructor;{rintro⟨b3,k0⟩;push Not at k0;have w0:x∉c:=λ j5=>by{rcases j3 x j5 with h1|rfl;{exact k0.1 h1};{exact k0.2.1.1 rfl}};refine⟨oR ⟨b3,w0⟩,?_⟩;rintro((rfl|rfl)|h3);{exact w0 k3};{exact k0.2.1.2 rfl};{exact k0.2.2 h3}};{rintro⟨rfl|⟨b3,w0⟩,k0⟩;{exact ab (oL (oL rfl)) k0};{refine⟨b3,?_⟩;rintro(h1|(rfl|rfl)|h3);{exact w0 (hC.2.1 h1)};{exact w0 G.1};{exact k0 (oL (oR rfl))};{exact k0 (oR h3)}}}};have qo:M.prod ew=(M'.erase l).prod ew*ew {u,w}*W.prod ew:=by{rw[j2,t6 q1,o,prod_insert (q6 u)];ring};rw[q8,qo]}
     rw[sum_sigma];rw[a1 (f:=f7) (g:=vw) rfl (λ x Y=>by dsimp[f7];rw[iN (λ h:x=N=>(dP Y).2 (h▸X))]),<-u1 M' f8 i,a1 (f:=f8) (g:=ew) rfl (λ e d=>k1 e (λ hv0e=>lP (D.2 e (m4 d) l i (n1 d)) hv0e (t▸iS N {w}))),t,g5 w hw];simp only[cu,sum_mul,m5];refine sC rfl (λ u _=>sC rfl (λ W _=>by ring))
   . trans (v3.sum (λ p=>((V'\B0 M').erase N).prod vw*vw p.1*(M'.prod ew*p.2.prod ew)))
     ·
      have j4:∀ M,Q M=M'->∀ e∈M.filter (λ e=>¬j e),Disjoint e c:=λ M q2 e d=>by{by_contra v4;have y5:insert N (e\c)∈M':=q2▸gR e d (iN v4);exact X (bR _ y5 (iS _ _))};have o:∀ M (q2:Q M=M'),M.filter (λ e=>¬j e)=M':=λ M q2=>by{rw[<-q2];exact(h2 (λ e d=>ip (j4 M q2 e d))).symm}
      refine s5 (λ M hM=>
       let hu:=(q M (fP hM).1).2
       ⟨Classical.choose hu,M.filter j⟩) ?_ ?_ ?_ ?_
      {intro M hM;have P:=cQ (q M (fP hM).1).2;exact m0.mpr ⟨P.1,P.2⟩};{intro M1 h1 M2 h2 I;have b0:M1.filter j=M2.filter j:=by{have:=r9 Sigma.snd I;simpa using this};rw[<-d9 j M1,<-d9 j M2,b0,o M1 ((fP h1).2),o M2 ((fP h2).2)]};{intro p hp;obtain⟨j7,qv⟩:=m0.mp hp;obtain⟨b6,b7,w4,k6⟩:=fP qv;have O:=z0.mp b6;have U:∀ e∈M',e⊆V\c:=λ e d x Y=>by{rcases iP ((D.1 e d).2 Y)with rfl|qw;{exact ab (bR e d Y) X};{exact qw}};let M:=p.2∪M';have g1:z3 V M:=⟨λ e d=>by{rcases uP d with h1|h2;{exact⟨(O.1 e h1).1,(O.1 e h1).2.trans q4⟩};{exact⟨(D.1 e h2).1,(U e h2).trans a4⟩}},λ n h1 r h2 F=>by{rcases uP h1 with j8|j8<;>rcases uP h2 with w5|w5;{exact O.2 n j8 r w5 F};{exact(sD (U r w5)).2.symm.mono_left (O.1 n j8).2};{exact(sD (U n j8)).2.mono_right (O.1 r w5).2};{exact D.2 n j8 r w5 F}}⟩;have q0:∀ e∈M',¬∃ R∈C,e⊆R:=λ e h2 ⟨R,hR,J⟩=>by{obtain⟨x,Y⟩:=l5 D e h2;exact(dP (U e h2 Y)).2 (bR R hR (J Y))};have v6:=h6 j b7 q0;have m:M.filter j=p.2:=v6.1;have B:M.filter (λ e=>¬j e)=M':=v6.2;have k9:#M=s:=by{have hC:=k M g1 (λ R hR=>by{obtain⟨e,d,J⟩:=w4 R hR;exact⟨e,m2 _ d,J⟩});rw[m] at hC;have q1:Disjoint p.2 M':=by{rw[<-m,<-B];exact e3 M M _};have g6:#M=#p.2+#M':=a9 q1;rw[hC.1,g3] at g6;omega};have v:M∈p4:=fR (z0.mpr g1) ⟨k9,e4 _,λ R hR=>by{by_cases p7:R∈C;{obtain⟨e,d,J⟩:=w4 R p7;exact⟨e,m2 _ d,J⟩};{obtain⟨e,d,J⟩:=p3 R (dR hR p7);exact⟨e,m3 _ d,J⟩}}⟩;have w6:Q M=M':=by{unfold Q;rw[B];exact h2 (λ e d=>ip (sD (U e d)).2)};refine⟨M,fR v w6,?_⟩;have f6:Classical.choose (q M v).2=p.1:=g0 M v p.1 (by rw[m];exact k6);apply Sigma.ext f6;simp[m]};{intro M hM;have w7:=(fP hM).1;have q2:=(fP hM).2;have hC:=k M (z0.mp (fP w7).1) (λ R hR=>((fP w7).2.2.2) R (q3 hR));set u:=Classical.choose (q M w7).2;have G:=cQ (q M w7).2;have q9:=(fP G.2).2.2.2;set W:=M.filter j;set z:=M.filter (λ e=>¬j e);have o:z=M':=o M q2;have j2:M=W∪z:=(d9 _ M).symm;have q1:Disjoint W z:=e3 M M _;have q8:V\B0 M=insert u ((V'\B0 M').erase N):=by{rw[j2,o,bU];ext x;simp only[V',mD,mU,mI,mE];constructor;{rintro⟨b3,k0⟩;push Not at k0;by_cases j5:x∈c;{left;exact((q5 W u q9) x j5).resolve_left k0.1};{right;exact⟨λ h=>j5 (h▸k3),oR ⟨b3,j5⟩,k0.2⟩}};{rintro(rfl|⟨wg,rfl|⟨b3,x1⟩,y7⟩);{refine⟨q4 G.1,λ h=>?_⟩;rcases h with h1|h2;{exact(dP (q9▸sS u)).2 h1};{obtain⟨e,d,wt⟩:=bP h2;have v7:Disjoint e c:=j4 M q2 e (by change e∈z;rw[o];exact d);exact lP v7 wt G.1}};{exact ab rfl wg};{refine⟨b3,λ h=>?_⟩;rcases h with h1|h2;{exact x1 (hC.2.1 h1)};{exact y7 h2}}}};have b2:u∉(V'\B0 M').erase N:=λ h=>by{have g2:=(eP h).2;rcases iP (dP g2).1 with h1|h2;{exact(eP h).1 h1};{exact(dP h2).2 G.1}};have p8:(V\B0 M).prod vw=((V'\B0 M').erase N).prod vw*vw u:=by{rw[q8,prod_insert b2,mul_comm]};have p9:M.prod ew=M'.prod ew*W.prod ew:=by{rw[j2,t6 q1,o,mul_comm]};rw[p8,p9]}
     rw[sum_sigma];have v8:N∈V'\B0 M':=dR (iS _ _) X;rw[<-u1 (V'\B0 M') f7 v8,show f7 N=c.sum (λ u=>cu u*vw u) by dsimp[f7];rw[ip rfl],a1 (f:=f7) (g:=vw) rfl (λ x Y=>by dsimp[f7];rw[iN (n1 Y)]),a1 (f:=f8) (g:=ew) rfl (λ e d=>k1 e (λ h=>X (bR e d h)))];simp only[cu,sum_mul];refine sC rfl (λ u _=>sC rfl (λ W _=>by ring))
def peelStep (ok:F0 Z->Bool)(st:G3 Z×F0 Z):G3 Z×F0 Z:=
 let ready:=st.1.filter (λ R=>#(R∩st.2)=1/\ok (R\st.2)=true)
 (st.1\ready,st.2∪B0 ready)
def treeRootOK (C:G3 Z)(ok:F0 Z->Bool)(r:Z):Bool:=
 decide (((peelStep ok)^[#C] (C,{r})).1=∅)
lemma X9 (C:G3 Z)(ok:F0 Z->Bool)(r:Z):∀ k:ℕ,r∈((peelStep ok)^[k] (C,{r})).2:=by
 intro k
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[r7];exact m2 _ ih
lemma W0 (C:G3 Z)(ok:F0 Z->Bool)(r:Z)(N:l6 C)(q3:l7 C)(Y:l9 C)(J:G3 Z)(f:z3 (B0 C) J)(_hMCin:E1 C J)(B:E2 C J)(D:B0 C\B0 J={r})(I:∀ e∈J,ok e=true):treeRootOK C ok r=true:=by
 have q4:∀ R∈C,∀ e₁∈J,∀ e₂∈J,e₁⊆R->e₂⊆R->e₁=e₂:=λ R t e₁ h1 e₂ h2 s1 s2=>by{by_contra w6;exact l4 (N R t) (f.1 e₁ h1).1 (f.1 e₂ h2).1 s1 s2 (f.2 e₁ h1 e₂ h2 w6)}
 have q5:∀ k:ℕ,
  let q:=(peelStep ok)^[k] (C,{r})
  q.1⊆C/\(∀ x∈q.2,x=r\/∃ R∈C\q.1,∃ e∈J,e⊆R/\x∈e)/\(∀ R∈C\q.1,R⊆q.2)/\(∀ R∈q.1,∀ x∈R∩q.2,∀ e∈J,e⊆R->x∉e):=by
  intro k
  induction k with
  | zero=>
   simp only[Function.iterate_zero_apply];refine⟨subset_refl C,λ x M=>oL (sP M),by simp,?_⟩;intro R _ x M e he _ c;have w7:=sP (nP M).2;subst w7;exact(dP (D▸sS x)).2 (bR e he c)
  | succ k ih=>
   rw[r7];set q:=(peelStep ok)^[k] (C,{r});obtain⟨d,w3,A,i⟩:=ih;set g:=q.1.filter (λ R=>#(R∩q.2)=1/\ok (R\q.2)=true);have l:g⊆q.1:=a3 _ _;have o:∀ R∈g,R\q.2∈J:=by{intro R t;have b:R∈q.1:=l t;have n:R∈C:=d b;have O:=(fP t).2.1;obtain⟨e,j,u⟩:=B R n;have a:Disjoint e q.2:=lR (λ x c s=>i R b x (nR (u c) s) e j u c);have F:#(R\q.2)=2:=by{have h1:=a7 R q.2;rw[N R n,O] at h1;omega};have K:e=R\q.2:=e0 (sR u a) (by rw[(f.1 e j).1,F]);exact K▸j};refine⟨a4.trans d,?_,?_,?_⟩;{intro x M;simp only[peelStep,mU,mB,id_eq] at M;by_cases s:x∈q.2;{rcases w3 x s with rfl|⟨H,G,e,j,w4,c⟩;{exact oL rfl};{exact oR ⟨H,dR ((dP G).1) (λ h=>(dP G).2 (dP h).1),e,j,w4,c⟩}};{obtain⟨R,t,q2⟩:=M.resolve_left s;exact oR ⟨R,dR (d (l t)) (λ h=>(dP h).2 t),R\q.2,o R t,a4,dR q2 s⟩}};{intro R t;simp only[peelStep,mD] at t ⊢;by_cases b:R∈q.1;{have q6:R∈g:=by{by_contra L;exact t.2 ⟨b,L⟩};exact(a5 id q6).trans u4};{exact(A R (dR t.1 b)).trans u3}};{intro R t x M e j u c;simp only[peelStep,mD] at t;have b:R∈q.1:=t.1;have P:R∉g:=t.2;have s:=(nP M).2;simp only[peelStep,mU,mB,id_eq] at s;by_cases v:x∈q.2;{exact i R b x (nR ((nP M).1) v) e j u c};{obtain⟨H,G,w5⟩:=s.resolve_left v;have E:H\q.2∈J:=o H G;have q0:e=H\q.2:=by{by_contra q8;exact lP (f.2 e j (H\q.2) E q8) c (dR w5 v)};have q9:R≠H:=λ h=>P (h▸G);have z:H\q.2⊆R∩H:=i5 (q0▸u) a4;have w8:=cL z;have w9:=q3 R (d b) H (d (l G)) q9;rw[(f.1 (H\q.2) E).1] at w8;omega}}
 have w0:∀ k:ℕ,((peelStep ok)^[k] (C,{r})).1.card<=#C-k:=by
  intro k
  induction k with
  | zero=>simp
  | succ k ih=>
   rw[r7];set q:=(peelStep ok)^[k] (C,{r});by_cases W:q.1=∅;{simp[peelStep,W]}
   . obtain⟨d,_,A,i⟩:=q5 k
     set g:=q.1.filter (λ R=>#(R∩q.2)=1/\ok (R\q.2)=true)
     have w:g.Nonempty:=by
      have k0:∃ R∈q.1,(R∩q.2).Nonempty:=by{by_cases m:(C\q.1)=∅;{have K:q.1=C:=Subset.antisymm d (sdiff_eq_empty_iff_subset.mp m);have w1:r∈B0 C:=(dP (D▸sS r)).1;obtain⟨R,n,k3⟩:=bP w1;exact⟨R,K▸n,⟨r,nR k3 (X9 C ok r k)⟩⟩};{have U:C\q.1≠C:=λ h=>by{have hd:Disjoint q.1 (C\q.1):=dS;rw[h] at hd;obtain⟨R,t⟩:=n4.mpr W;exact lP hd t (d t)};obtain⟨R,X,T,k2,w2⟩:=Y (C\q.1) (n4.mpr m) a4 U;have b:R∈q.1:=by{by_contra L;exact((dP X).2) (dR ((dP X).1) L)};rw[n0] at w2;obtain⟨x,q2,k4⟩:=w2;exact⟨R,b,⟨x,nR q2 (A T k2 k4)⟩⟩}};obtain⟨R,b,⟨x,M⟩⟩:=k0;have n:R∈C:=d b;obtain⟨e,j,u⟩:=B R n;have a:Disjoint e q.2:=lR (λ y hye hy2=>i R b y (nR (u hye) hy2) e j u hye);have p:=sR u a;have O:#(R∩q.2)=1:=by{have h1:=a7 R q.2;have h2:=cL p;have h3:1<=#(R∩q.2):=cR ⟨x,M⟩;rw[(f.1 e j).1] at h2;rw[N R n] at h1;omega}
      have K:e=R\q.2:=e0 p (by
       have h1:=a7 R q.2;rw[N R n,O] at h1;rw[(f.1 e j).1];omega)
      exact⟨R,fR b ⟨O,K▸I e j⟩⟩
     have k6:#(q.1\g)<#q.1:=by{obtain⟨R,t⟩:=w;have V:g⊆q.1:=a3 _ q.1;have h1:=a6 V;have h2:1<=#g:=cR ⟨R,t⟩;omega};change #(q.1\g)<=#C-(k+1);omega
 unfold treeRootOK;rw[decide_eq_true_eq,<-c0];have h:=w0 #C;omega
lemma W1 (C:G3 Z)(ok:F0 Z->Bool)(r:Z)(q2:l6 C)(k1:l7 C)(k2:#(B0 C)=2*#C+1)(q7:l9 C)(k3:r∈B0 C)(k4:treeRootOK C ok r=true):∃ MC:G3 Z,z3 (B0 C) MC/\(E1 C MC)/\(E2 C MC)/\B0 C\B0 MC={r}/\(∀ e∈MC,ok e=true):=by
 have k5:∀ k:ℕ,
  let j:=(peelStep ok)^[k] (C,{r})
  j.1⊆C/\j.2=insert r (B0 (C\j.1))/\((C\j.1).Nonempty->r∈B0 (C\j.1))/\#j.2<=2*#(C\j.1)+1/\∃ M:G3 Z,z3 j.2 M/\(E1 (C\j.1) M)/\(E2 (C\j.1) M)/\j.2\B0 M={r}/\(∀ e∈M,ok e=true):=by
  intro k
  induction k with
  | zero=>
   simp only[Function.iterate_zero_apply,sdiff_self,cS];exact⟨subset_refl C,rfl,by simp,le_refl 1,∅,⟨by simp,by simp⟩,by simp[E1],by simp[E2],by simp,by simp⟩
  | succ k ih=>
   rw[r7];set j:=(peelStep ok)^[k] (C,{r});obtain⟨G,o,n,w7,M,H,L,E,d,q0⟩:=ih;set q:=j.1.filter (λ R=>#(R∩j.2)=1/\ok (R\j.2)=true);have g:q⊆j.1:=a3 _ _;have l:C\(j.1\q)=(C\j.1)∪q:=by{ext R;simp only[mD,mU];constructor;{intro ⟨w5,i⟩;by_cases k6:R∈j.1;{right;by_contra f0;exact i ⟨k6,f0⟩};{left;exact⟨w5,k6⟩}};{rintro(⟨w5,j5⟩|A);{exact⟨w5,λ h=>j5 h.1⟩};{exact⟨G (g A),λ h=>h.2 A⟩}}};have N:Disjoint (C\j.1) q:=lR (λ R h1 h2=>(dP h1).2 (g h2));have O:j.2∪B0 q=insert r (B0 (C\(j.1\q))):=by{rw[l,bU,o,insert_union]};have J:(C\(j.1\q)).Nonempty->r∈B0 (C\(j.1\q)):=by{intro a;rw[l,bU];by_cases h1:(C\j.1).Nonempty;{exact m2 _ (n h1)};{rw[not_nonempty_iff_eq_empty] at h1;have q8:q.Nonempty:=by{rwa[l,h1,empty_union] at a};obtain⟨R,t⟩:=q8;have f:j.2={r}:=by{rw[o,h1,bE];rfl};have g1:=(fP t).2.1;obtain⟨x,hx⟩:=cP (by omega:0<#(R∩j.2));have q9:x=r:=sP (f▸(nP hx).2);exact m3 _ (bR R t (q9▸(nP hx).1))}};have p:∀ z∈q,∀ B∈q,z≠B->Disjoint (z\j.2) (B\j.2):=by{intro z h1 B h2 a;by_contra k7;rw[n0] at k7;obtain⟨y,w8,j8⟩:=k7;have F:=(dP w8).2;have V:z∈C:=G (g h1);have W:B∈C:=G (g h2);have w0:=(fP h1).2.1;have f1:=(fP h2).2.1;obtain⟨x1,j7⟩:=cP (by omega:0<#(z∩j.2));obtain⟨x2,s⟩:=cP (by omega:0<#(B∩j.2));by_cases u:C\j.1=∅;{have f:j.2={r}:=by{rw[o,u,bE];rfl};have k8:x1=r:=sP (f▸(nP j7).2);have k9:x2=r:=sP (f▸(nP s).2);have f2:r≠y:=λ h=>F (f▸h▸sS r);have w1:=cL (l1 (nR (k8▸(nP j7).1) (k9▸(nP s).1)) (nR ((dP w8).1) ((dP j8).1)));have f3:=k1 z V B W a;rw[c5 f2] at w1;omega};{have Q:=n4.mpr u;have m:j.2=B0 (C\j.1):=by{rw[o,insert_eq_of_mem (n Q)]};let D:G3 Z:=insert B (insert z (C\j.1));have q3:D⊆C:=iR W (iR V a4);have X:z∉C\j.1:=λ h=>(dP h).2 (g h1);have Y:B∉insert z (C\j.1):=by{simp only[mI,mD,not_or];exact⟨a.symm,λ h=>h.2 (g h2)⟩};have j0:#D=#(C\j.1)+2:=by{simp only[D,d3 Y,d3 X]};have f8:#(B0 (insert z (C\j.1)))<=#j.2+2:=by{rw[bI,<-m];have v:=a8 z j.2;rw[q2 z V,w0] at v;omega};have f9:#(B0 D)<=#(B0 (insert z (C\j.1)))+1:=by{simp only[D,bI];have v:=a8 B (z∪B0 (C\j.1));have j1:x2≠y:=λ h=>F (h▸(nP s).2);have w1:=cL (l1 (nR ((nP s).1) (m3 _ (m▸(nP s).2))) (nR ((dP j8).1) (m2 _ (dP w8).1)));rw[c5 j1] at w1;rw[q2 B W] at v;omega};have w2:D.Nonempty:=⟨B,iS _ _⟩;have f4:=Z3 C D q2 q3 (λ S hDS hSC hneC=>q7 S (w2.mono hDS) hSC hneC);omega}};have b:∀ R∈q,#(R\j.2)=2:=by{intro R t;have h1:=a7 R j.2;rw[q2 R (G (g t)),(fP t).2.1] at h1;omega};have c:#(j.2∪B0 q)<=2*#(C\(j.1\q))+1:=by{have f5:j.2∪B0 q=j.2∪q.biUnion (λ R=>R\j.2):=by{ext x;simp only[mU,B0,mB,mD,id_eq];constructor;{rintro(h|⟨R,t,U⟩);{exact oL h};{by_cases I:x∈j.2;{exact oL I};{exact oR ⟨R,t,U,I⟩}}};{rintro(h|⟨R,t,U,_⟩);{exact oL h};{exact oR ⟨R,t,U⟩}}};rw[f5];have w3:Disjoint j.2 (q.biUnion (λ R=>R\j.2)):=lR (λ x hx hbi=>by{obtain⟨R,_,t⟩:=bP hbi;exact(dP t).2 hx});have w4:#(q.biUnion (λ R=>R\j.2))=2*#q:=by{rw[d8 (λ z h1 B h2 a=>p z h1 B h2 a)];rw[sC rfl b];simp[mul_comm]};rw[a9 w3,w4,l,a9 N];omega};let q6:=M∪q.image (λ R=>R\j.2);refine⟨a4.trans G,O,J,c,q6,?_,?_,?_,?_,?_⟩;{refine⟨λ e he=>?_,λ e₁ h1 e₂ h2 a=>?_⟩;{rcases uP he with hM|t;{exact⟨(H.1 e hM).1,(H.1 e hM).2.trans u3⟩};{obtain⟨R,A,rfl⟩:=gP t;exact⟨b R A,a4.trans ((a5 id A).trans u4)⟩}};{rcases uP h1 with q1|q1<;>rcases uP h2 with K|K;{exact H.2 e₁ q1 e₂ K a};{obtain⟨R,_,rfl⟩:=gP K;exact dS.mono_left (H.1 e₁ q1).2};{obtain⟨R,_,rfl⟩:=gP q1;exact dS.symm.mono_right (H.1 e₂ K).2};{obtain⟨z,w9,rfl⟩:=gP q1;obtain⟨B,f7,rfl⟩:=gP K;exact p z w9 B f7 (λ h=>a (by rw[h]))}}};{intro e he;dsimp[peelStep];rw[l];rcases uP he with hM|t;{obtain⟨R,t,w6⟩:=L e hM;exact⟨R,m2 _ t,w6⟩};{obtain⟨R,A,rfl⟩:=gP t;exact⟨R,m3 _ A,a4⟩}};{intro R t;dsimp[peelStep] at t;rw[l] at t;rcases uP t with h1|h2;{obtain⟨e,f6,w6⟩:=E R h1;exact⟨e,m2 _ f6,w6⟩};{exact⟨R\j.2,m3 _ (gR R h2 rfl),a4⟩}};{simp only[peelStep,q6,bU];have q4:B0 (q.image (λ R=>R\j.2))=q.biUnion (λ R=>R\j.2):=by{ext x;simp};rw[q4];ext x;simp only[mD,mU,mS];constructor;{rintro⟨h1|h2,i⟩;{push Not at i;exact sP (d▸dR h1 i.1)};{push Not at i;obtain⟨R,t,U⟩:=bP h2;simp only[id_eq] at U;by_cases I:x∈j.2;{exact sP (d▸dR I i.1)};{have j2:x∈q.biUnion (λ R=>R\j.2):=bR R t (dR U I);exact ab j2 i.2}}};{intro q9;subst q9;have j3:x∈j.2:=(dP (d▸sS x)).1;have q5:x∉B0 M:=(dP (d▸sS x)).2;refine⟨oL j3,?_⟩;rintro(h1|h2);{exact q5 h1};{obtain⟨R,_,K⟩:=bP h2;exact(dP K).2 j3}}};{intro e he;rcases uP he with hM|t;{exact q0 e hM};{obtain⟨R,A,rfl⟩:=gP t;exact(fP A).2.2}}
 have j4:((peelStep ok)^[#C] (C,{r})).1=∅:=by{unfold treeRootOK at k4;exact decide_eq_true_eq.mp k4};obtain⟨_,o,_,_,M,H,L,E,d,q0⟩:=k5 #C;rw[j4,sdiff_empty] at o L E;have P:((peelStep ok)^[#C] (C,{r})).2=B0 C:=by{rw[o,insert_eq_of_mem k3]};rw[P] at H d;exact⟨M,H,L,E,d,q0⟩
lemma Y4 (C:G3 Z)(ok:F0 Z->Bool)(ew:F0 Z->ℕ)(r:Z)(x:l6 C)(k:l7 C)(g:#(B0 C)=2*#C+1)(o:l9 C)(s:r∈B0 C)(q:∀ R∈C,∀ e:F0 Z,e⊆R->ew e=if ok e then 1 else 0) :
 let B:=B0 C
 let j:=(z4 B).filter (λ y=>
  (E1 C y)/\(E2 C y)/\B\B0 y={r})
 j.sum (λ y=>y.prod ew)=if treeRootOK C ok r then 1 else 0:=by
 intro B j
 have D:j.sum (λ y=>y.prod ew)<=1:=by
  have n:#j<=1:=c3.mpr (λ M1 h1 M2 h2=>by{simp only[j,mF,z0] at h1 h2;exact X7 C r x k g o M1 M2 h1.1 h2.1 h1.2.1 h2.2.1 h1.2.2.1 h2.2.2.1 h1.2.2.2 h2.2.2.2})
  exact(t1 (λ y c=>prod_le_one (λ e h=>by
   obtain⟨R,p,m⟩:=(fP c).2.1 e h;rw[q R p e m];split_ifs<;>decide))).trans (by simpa using n)
 by_cases t:treeRootOK C ok r=true
 . simp[t]
   obtain⟨y,i,l,b,d,w⟩:=W1 C ok r x k g o s t;have u:y∈j:=fR (z0.mpr i) ⟨l,b,d⟩
   have v:y.prod ew=1:=d4 (λ e h=>by
    obtain⟨R,p,m⟩:=l e h;rw[q R p e m,w e h];rfl)
   have E:1<=j.sum (λ MC'=>MC'.prod ew):=by{rw[<-v];exact s3 (f:=λ MC'=>MC'.prod ew) (λ _ _=>nZ _) u};omega
 {simp only[t];apply s2;intro y c;simp only[j,mF,z0] at c;obtain⟨i,l,b,d⟩:=c;by_contra z;have a:∀ e∈y,ok e=true:=by{intro e h;obtain⟨R,p,m⟩:=l e h;by_contra A;have h0:ew e=0:=by{rw[q R p e m];simp[A]};exact z (d5 h h0)};exact t (W0 C ok r x k o y i l b d a)}
def deg1 (C:G3 Z)(R:F0 Z):F0 Z:=R.filter (λ x=>#(I0 C x)=1)
lemma H1 (C:G3 Z)(R:F0 Z):#(R\deg1 C R)+#(deg1 C R)=#R:=a6 (a3 _ R)
lemma H2 {C:G3 Z}{R:F0 Z}{x:Z}(hRC:R∈C)(hxR:x∈R)(hn:x∉deg1 C R):∃ T∈C,T≠R/\x∈T:=by{have hne1:#(I0 C x)≠1:=λ h=>hn (fR hxR h);have hpos:0<#(I0 C x):=cR ⟨R,fR hRC hxR⟩;obtain⟨T1,h1,T2,h2,hne⟩:=one_lt_card.mp (by omega:1<#(I0 C x));by_cases h1R:T1=R;{exact⟨T2,(fP h2).1,λ h=>hne (h1R.trans h.symm),(fP h2).2⟩};{exact⟨T1,(fP h1).1,h1R,(fP h1).2⟩}}
lemma H3 {C MC:G3 Z}(hC3:l6 C)(hlin:l7 C)(hev:#(B0 C)=2*#C)(hM:z3 (B0 C) MC)(hin:E1 C MC)(hhit:E2 C MC):B0 MC=B0 C:=by{have h:=z7 (B0 C) C hC3 hlin MC hM hhit;rw[r1 hin] at h;exact e0 h.2.1 (by rw[h.2.2,hev])}
def leafPeelStep (ok:F0 Z->Bool)(st:G3 Z×Bool):G3 Z×Bool:=
 let leaves:=st.1.filter (λ R=>#(deg1 st.1 R)=2)
 (st.1\leaves,st.2&&decide (∀ R∈leaves,ok (deg1 st.1 R)=true))
abbrev lS(o:F0 Z->Bool):=leafPeelStep o
def coreWays (C:G3 Z)(ok:F0 Z->Bool)(R0:F0 Z):ℕ:=#((R0\deg1 C R0).filter (λ p=>ok (insert p (deg1 C R0))&&treeRootOK (C.erase R0) ok p))
lemma Z0 (C:G3 Z)(q:l6 C):(B0 C).sum (λ x=>#(I0 C x))=3*#C:=by
 calc (B0 C).sum (λ x=>#(I0 C x))=(B0 C).sum (λ x=>C.sum (λ T=>if x∈T then 1 else 0)):=by simp only[c7]
  _=C.sum (λ T=>(B0 C).sum (λ x=>if x∈T then 1 else 0)):=sum_comm
  _=C.sum (λ T=>#T):=sC rfl (λ T hT=>by
   rw[<-c7,filter_mem_eq_inter,inter_eq_right.mpr (by simpa using a5 id hT)])
  _=C.sum (λ _=>3):=sC rfl q
  _=3*#C:=by simp[mul_comm]
lemma W2 (C:G3 Z)(g:l6 C)(j:l9 C)(q:#(B0 C)=2*#C):∀ R∈C,#(deg1 C R)<=2:=by{intro R b;have n:#(deg1 C R)<=3:=(cL (a3 _ R)).trans (by rw[g R b]);by_contra t;have u:#(deg1 C R)=3:=by{omega};have k:deg1 C R=R:=e0 (a3 _ R) (by rw[u,g R b]);have o:({R}:G3 Z)=C:=by{by_contra f;obtain⟨A,r,B,v,d⟩:=j {R} (singleton_nonempty R) (oS b) f;rw[sP v] at d;obtain⟨x,m,y⟩:=nD d;have l:x∈deg1 C R:=k.symm▸y;have p:=(fP l).2;have:=l3 (dP r).1 m b y (λ h=>(dP r).2 (mS.mpr h));omega};rw[<-o] at q;simp only[bO,cS,g R b] at q;omega}
lemma W3 (C:G3 Z)(t:l6 C)(i:l7 C)(u:l8 C)(v:l9 C)(d:#(B0 C)=2*#C) :
 let j:=C.filter (λ R=>#(deg1 C R)=2)
 ∀ q∈j,∀ g∈j,q≠g->Disjoint q g:=by
 intro j q h1 g h2 n;by_contra F;obtain⟨x,a,w⟩:=nD F;have k:=(fP h1).1;have f:=(fP h2).1;have G:=(fP h1).2;have H:=(fP h2).2;have l:I0 C x={q,g}:=(e0 (l1 (fR k a) (fR f w)) (by rw[c5 n];exact u x)).symm;have c:∀ R,x∉deg1 C R:=λ R hx=>by{have h:=(fP hx).2;rw[l,c5 n] at h;omega};have r:({q,g}:G3 Z)=C:=by{by_contra s;have o:=l1 k f;obtain⟨A,Q,B,L,M⟩:=v {q,g} (insert_nonempty q {g}) o s;obtain⟨y,D,e⟩:=nD M;have z:=(dP Q).1;have p:=(dP Q).2;have E:=l3 z D (o L) e (λ h=>p (h▸L));have b:∀ R∈C,#(deg1 C R)=2->x∈R->y∈R->False:=λ R hRC hdR hxR hyR=>by{have J:#(R\deg1 C R)=1:=by{have:=H1 C R;rw[hdR,t R hRC] at this;omega};have K:y=x:=c3.mp (lE J) y (dR hyR (λ hy=>by have:=(fP hy).2;omega)) x (dR hxR (c R));subst K;exact p (l▸fR z D)};rcases iP L with N|O;{exact b q k G a (N▸e)};{exact b g f H w (sP O▸e)}};have m:B0 C=q∪g:=by{rw[<-r];simp[B0,biUnion_insert]};have U:#(q∪g)+#(q∩g)=#q+#g:=a8 q g;have V:=i q k g f n;rw[m,<-r,c5 n] at d;rw[t q k,t g f] at U;omega
lemma W4 (C:G3 Z)(ok:F0 Z->Bool)(ew:F0 Z->ℕ)(j7:C.Nonempty)(Y:l6 C)(w1:l7 C)(J:l8 C)(w2:l9 C)(c:#(B0 C)=2*#C)(q6:∀ R∈C,∀ e:F0 Z,e⊆R->ew e=if ok e then 1 else 0) :
 let q:=C.filter (λ R=>#(deg1 C R)=2);let p:=C\q
 p.Nonempty/\(l6 p)/\(l7 p)/\(l8 p)/\(l9 p)/\#(B0 p)=2*#p/\((z4 (B0 C)).filter (λ a=>(E1 C a)/\E2 C a)).sum (λ a=>a.prod ew)=(if ∀ R∈q,ok (deg1 C R)=true then 1 else 0)*((z4 (B0 p)).filter (λ a=>(E1 p a)/\E2 p a)).sum (λ a=>a.prod ew):=by
 intro q p;have D:=W3 C Y w1 J w2 c;have G:∀ R∈q,∀ z∈R\deg1 C R,z∈B0 p:=by{intro R hR z hz;have g7:=(dP hz).1;obtain⟨T,M,g1,b7⟩:=H2 ((fP hR).1) g7 ((dP hz).2);have m:T∉q:=λ g6=>lP (D R hR T g6 g1.symm) g7 b7;exact bR T (dR M m) b7};have k3:p.Nonempty:=by{obtain⟨R,d⟩:=j7;by_cases o:R∈q;{have x1:#(R\deg1 C R)=1:=by{have:=H1 C R;rw[(fP o).2,Y R d] at this;omega};obtain⟨z,hz⟩:=cP (by omega:0<#(R\deg1 C R));obtain⟨T,H,_⟩:=bP (G R o z hz);exact⟨T,H⟩};{exact⟨R,dR d o⟩}};have j:p⊆C:=a4;have k:B0 p=B0 C\q.biUnion (deg1 C):=by{ext x;simp only[p,B0,mB,mD,id_eq];constructor;{rintro⟨T,⟨M,m⟩,k9⟩;refine⟨⟨T,M,k9⟩,?_⟩;rintro⟨R,o,N⟩;exact m ((l2 ((fP N).2) M k9 ((fP o).1) (fP N).1)▸o)};{rintro⟨⟨R,d,N⟩,b4⟩;by_cases o:R∈q;{have f0:x∉deg1 C R:=λ h=>b4 ⟨R,o,h⟩;obtain⟨T,H,k9⟩:=bP (G R o x (dR N f0));exact⟨T,dP H,k9⟩};{exact⟨R,⟨d,o⟩,N⟩}}};have q8:q.biUnion (deg1 C)⊆B0 C:=by{intro x hx;obtain⟨R,o,N⟩:=bP hx;exact bR R ((fP o).1) ((fP N).1)};have I:#(q.biUnion (deg1 C))=2*#q:=by{rw[d8 (t:=deg1 C) (λ R1 h1 R2 h2 r=>(D R1 h1 R2 h2 r).mono (a3 _ R1) (a3 _ R2))];rw[sC rfl (λ R hR=>(fP hR).2)];simp[mul_comm];rfl};have P:#(B0 p)=2*#p:=by{rw[k];have h1:=a6 q8;have h2:=a6 (a3 (λ R=>#(deg1 C R)=2) C);change #p+#q=#C at h2;rw[I,c] at h1;omega};have q9:l9 p:=by{intro S b5 q7 j0;let i:=S∪q.filter (λ R=>¬Disjoint R (B0 S));have Q:i⊆C:=u5 (q7.trans j) ((a3 _ q).trans (a3 _ C));have k4:i.Nonempty:=b5.mono u3;have w3:i≠C:=by{have p6:S ⊂ p:=r4.mpr ⟨q7,j0⟩;obtain⟨T,H,j2⟩:=e6 p6;intro v2;have g8:T∈i:=v2▸j H;rcases uP g8 with k1|g6;{exact j2 k1};{exact(dP H).2 (fP g6).1}};obtain⟨A,hA,B,hB,b8⟩:=w2 i k4 Q w3;obtain⟨x,g2,g3⟩:=nD b8;have f1:=(dP hA).1;have K:=(dP hA).2;have k5:B∈C:=Q hB;have w4:A≠B:=λ h=>K (h▸hB);have p2:#(I0 C x)=2:=by{have:=l3 f1 g2 k5 g3 w4;have:=J x;omega};have V:B∈S:=by{rcases uP hB with v5|p0;{exact v5};{have j3:=(fP p0).1;have f2:=(fP p0).2;obtain⟨y,g4,v4⟩:=nD f2;obtain⟨T,k1,p1⟩:=bP v4;have M:T∈C:=j (q7 k1);have m:=(dP (q7 k1)).2;have w5:T≠B:=λ h=>m (h▸j3);have p3:#(I0 C y)=2:=by{have:=l3 M p1 k5 g4 w5;have:=J y;omega};have g9:#(B\deg1 C B)=1:=by{have:=H1 C B;rw[(fP j3).2,Y B k5] at this;omega};have p7:y=x:=c3.mp (lE g9) y (dR g4 (λ h=>by have:=(fP h).2;omega)) x (dR g3 (λ h=>by have:=(fP h).2;omega));subst p7;have f3:({A,B,T}:G3 Z)⊆I0 C y:=by{intro U hU;rcases iP hU with rfl|hU;{exact fR f1 g2};{rcases iP hU with rfl|hU;{exact fR k5 g4};{rw[sP hU];exact fR M p1}}};have f4:A≠T:=λ h=>K (m2 _ (h▸k1));have p8:#({A,B,T}:G3 Z)=3:=by{rw[d3 (by simp[w4,f4]),c5 w5.symm]};have h3:=cL f3;rw[p8] at h3;omega}};have w6:A∉q:=λ hAL=>K (m3 _ (fR hAL (n0.mpr ⟨x,g2,bR B V g3⟩)));exact⟨A,dR (dR f1 w6) (λ hAS=>K (m2 _ hAS)),B,V,b8⟩};refine⟨k3,λ R hR=>Y R (j hR),λ R1 h1 R2 h2 r=>w1 R1 (j h1) R2 (j h2) r,λ x=>(cL (a2 _ j)).trans (J x),q9,P,?_⟩;set f5:=(z4 (B0 C)).filter (λ a=>(E1 C a)/\E2 C a);set b0:=(z4 (B0 p)).filter (λ a=>(E1 p a)/\E2 p a);let g:=q.image (deg1 C);have q0:Set.InjOn (deg1 C) q:=by{intro R1 h1 R2 h2 w8;by_contra r;have f6:deg1 C R1⊆R1:=a3 _ R1;have f7:deg1 C R2⊆R2:=a3 _ R2;obtain⟨x,hx⟩:=cP (by rw[(fP h1).2];decide);exact lP ((D R1 h1 R2 h2 r).mono f6 f7) hx (w8▸hx)};have l:∀ a∈f5,g⊆a:=by{intro a b e he;obtain⟨R,o,rfl⟩:=gP he;have d:=(fP o).1;simp only[f5,mF,z0] at b;have f8:B0 a=B0 C:=H3 Y w1 c b.1 b.2.1 b.2.2;obtain⟨eR,E,g5⟩:=b.2.2 R d;have b1:deg1 C R⊆eR:=by{intro x hx;have w7:x∈B0 C:=bR R d ((fP hx).1);rw[<-f8] at w7;obtain⟨e',q5,j6⟩:=bP w7;obtain⟨T,M,j5⟩:=b.2.1 e' q5;have j9:=l2 ((fP hx).2) M (j5 j6) d (fP hx).1;subst j9;have f9:e'=eR:=by{by_contra r;exact l4 (Y T d) (b.1.1 e' q5).1 (b.1.1 eR E).1 j5 g5 (b.1.2 e' q5 eR E r)};exact f9▸j6};have w8:deg1 C R=eR:=e0 b1 (by rw[(b.1.1 eR E).1,(fP o).2]);exact w8▸E}
 have W:g.prod ew=if ∀ R∈q,ok (deg1 C R)=true then 1 else 0:=by
  rw[prod_image q0];split_ifs with k2
  . exact d4 (λ R hR=>by
     rw[q6 R (fP hR).1 (deg1 C R) (a3 _ R),k2 R hR];rfl)
  {push Not at k2;obtain⟨R,o,b9⟩:=k2;refine d5 o ?_;rw[q6 R (fP o).1 (deg1 C R) (a3 _ R)];simp[b9]}
 rw[<-W,m5];refine s5 (λ a _=>a\g) ?_ ?_ ?_ ?_;{intro a b;have w9:=l a b;simp only[f5,mF,z0] at b;have k6:z3 (B0 p) (a\g):=by{refine⟨λ e he=>?_,λ e₁ h1 e₂ h2 r=>b.1.2 e₁ (dP h1).1 e₂ (dP h2).1 r⟩;have u:=(dP he).1;refine⟨(b.1.1 e u).1,?_⟩;rw[k];refine sR ((b.1.1 e u).2) (lR (λ x hxe hxbi=>?_));obtain⟨R,o,N⟩:=bP hxbi;have v:deg1 C R∈g:=gR R o rfl;have r:e≠deg1 C R:=λ h=>((dP he).2) (h▸v);exact lP (b.1.2 e u (deg1 C R) (w9 v) r) hxe N};refine fR (z0.mpr k6) ⟨λ e he=>?_,λ R X=>?_⟩;{have u:=(dP he).1;obtain⟨R,d,O⟩:=b.2.1 e u;have k7:R∉q:=λ o=>by{have v:deg1 C R∈g:=gR R o rfl;exact l4 (Y R d) (b.1.1 e u).1 (fP o).2 O (a3 _ R) (b.1.2 e u _ (w9 v) (λ h=>((dP he).2) (h▸v)))};exact⟨R,dR d k7,O⟩};{obtain⟨e,u,O⟩:=b.2.2 R (j X);have F:e∉g:=λ heL=>by{obtain⟨L,s,rfl⟩:=gP heL;obtain⟨x,hx⟩:=cP (by rw[(fP s).2];decide);exact(dP X).2 ((l2 ((fP hx).2) (fP s).1 (fP hx).1 (j X) (O hx))▸s)};exact⟨e,dR u F,O⟩}};{intro M1 h1 M2 h2 w8;rw[<-t8 (l M1 h1),<-t8 (l M2 h2),w8]};{intro j1 w;simp only[b0,mF,z0] at w;have k0:Disjoint j1 g:=lR (λ e heMC' heL=>by{obtain⟨L,s,rfl⟩:=gP heL;obtain⟨x,hx⟩:=cP (by rw[(fP s).2];decide);have j4:x∈B0 p:=(w.1.1 _ heMC').2 hx;rw[k] at j4;exact(dP j4).2 (bR L s hx)});have g0:z3 (B0 C) (j1∪g):=by{refine⟨λ e he=>?_,λ e₁ h1 e₂ h2 r=>?_⟩;{rcases uP he with h1|h2;{exact⟨(w.1.1 e h1).1,(w.1.1 e h1).2.trans (k▸a4)⟩};{obtain⟨L,s,rfl⟩:=gP h2;exact⟨(fP s).2,(a3 _ L).trans (a5 id (fP s).1)⟩}};{have b2:∀ e∈j1,∀ f∈g,Disjoint e f:=λ e he f hf=>by{obtain⟨L,s,rfl⟩:=gP hf;exact lR (λ x hx1 hx2=>(dP (k▸(w.1.1 e he).2 hx1)).2 (bR L s hx2))};rcases uP h1 with h1|h1<;>rcases uP h2 with h2|h2;{exact w.1.2 e₁ h1 e₂ h2 r};{exact b2 e₁ h1 e₂ h2};{exact(b2 e₂ h2 e₁ h1).symm};{obtain⟨L1,v7,rfl⟩:=gP h1;obtain⟨L2,v9,rfl⟩:=gP h2;have b3:L1≠L2:=λ h=>r (by rw[h]);exact(D L1 v7 L2 v9 b3).mono (a3 _ L1) (a3 _ L2)}}};refine⟨j1∪g,fR (z0.mpr g0) ⟨λ e he=>?_,λ R d=>?_⟩,?_⟩;{rcases uP he with h1|h2;{obtain⟨R,X,O⟩:=w.2.1 e h1;exact⟨R,j X,O⟩};{obtain⟨L,s,rfl⟩:=gP h2;exact⟨L,(fP s).1,a3 _ L⟩}};{by_cases o:R∈q;{exact⟨deg1 C R,m3 _ (gR R o rfl),a3 _ R⟩};{obtain⟨e,he,O⟩:=w.2.2 R (dR d o);exact⟨e,m2 _ he,O⟩}};{rw[union_sdiff_cancel_right k0]}};{intro a b;rw[<-t6 dS,union_sdiff_of_subset (l a b)]}
lemma Z4 (C:G3 Z)(g:l8 C) :
 let V:=B0 C
 V.sum (λ x=>#(I0 C x))+#(V.filter (λ x=>#(I0 C x)=1))=2*#V:=by
 intro V;set D:=V.filter (λ x=>#(I0 C x)=1);have h1:V.sum (λ x=>#(I0 C x)+if x∈D then 1 else 0)=V.sum (λ _=>2):=sC rfl (λ x hx=>by{obtain⟨R,j,l⟩:=bP hx;have o:0<#(I0 C x):=cR ⟨R,fR j l⟩;have b:=g x;by_cases q:x∈D;{have:=(fP q).2;rw[ip q];omega};{have:#(I0 C x)≠1:=λ h=>q (fR hx h);rw[iN q];omega}});rw[s6] at h1;have h2:V.sum (λ x=>if x∈D then 1 else 0)=#D:=by{rw[<-c7,filter_mem_eq_inter,inter_eq_right.mpr (a3 _ V)]};rw[h2] at h1;simpa[mul_comm] using h1
lemma W5 (C:G3 Z)(ok:F0 Z->Bool)(ew:F0 Z->ℕ)(l:F0 Z)(r:l∈C)(q0:l6 C)(f7:l7 C)(w3:l8 C)(w4:l9 C)(t:#(B0 C)=2*#C)(j2:∀ R∈C,#(deg1 C R)≠2)(k0:∀ R∈C,∀ e:F0 Z,e⊆R->ew e=if ok e then 1 else 0) :
 let VC:=B0 C;let f6:=(z4 VC).filter (λ N=>(E1 C N)/\E2 C N)
 f6.sum (λ N=>N.prod ew)=coreWays C ok l/\coreWays C ok l<=2:=by
 intro VC f6;have O:∀ R∈C,#(deg1 C R)<=1:=λ R hR=>by{have qv:=W2 C q0 w4 t R hR;have qw:=j2 R hR;omega};let D1:=VC.filter (λ x=>#(I0 C x)=1);have b3:D1=C.biUnion (deg1 C):=by{ext x;simp only[D1,VC,deg1,mF,B0,mB,id_eq];constructor;{rintro⟨⟨R,w0,x4⟩,x5⟩;exact⟨R,w0,x4,x5⟩};{rintro⟨R,w0,x4,x5⟩;exact⟨⟨R,w0,x4⟩,x5⟩}};have L:∀ R1∈C,∀ R2∈C,R1≠R2->Disjoint (deg1 C R1) (deg1 C R2):=by{intro R1 h1 R2 h2 i;refine lR (λ x D K=>?_);have:=(fP D).2;have:=l3 h1 (fP D).1 h2 (fP K).1 i;omega};have x8:#D1=C.sum (λ R=>#(deg1 C R)):=by{rw[b3,d8 L]};have x9:#D1=#C:=by{have y2:=Z0 C q0;have ql:VC.sum (λ x=>#(I0 C x))+#D1=2*#VC:=Z4 C w3;change VC.sum (λ x=>#(I0 C x))=3*#C at y2;have b4:#VC=2*#C:=t;omega};have s:∀ R∈C,#(deg1 C R)=1:=by{intro R hR;by_contra qx;have h0:#(deg1 C R)=0:=by{have:=O R hR;omega};have qm:C.sum (λ T=>#(deg1 C T))<C.sum (λ _=>1):=sum_lt_sum (λ T hT=>O T hT) ⟨R,hR,by omega⟩;simp only[sum_const,smul_eq_mul,mul_one] at qm;omega};obtain⟨J,v⟩:=e1 (s l r);have m:J∈deg1 C l:=v▸sS J;have E:=(fP m).1;have G:=(fP m).2;set c:=C.erase l;have b:c⊆C:=erase_subset l C;have d:B0 c=VC\{J}:=by{ext x;simp only[c,VC,B0,mB,mE,mD,mS,id_eq];constructor;{rintro⟨T,⟨g3,q6⟩,H⟩;refine⟨⟨T,q6,H⟩,λ f2=>?_⟩;subst f2;exact g3 (l2 G q6 H r E)};{rintro⟨⟨T,q6,H⟩,qa⟩;by_cases j3:T=l;{subst j3;obtain⟨U,qt,g6,w⟩:=H2 q6 H (by rw[v,mS];exact qa);exact⟨U,⟨g6,qt⟩,w⟩};{exact⟨T,⟨j3,q6⟩,H⟩}}};have k1:J∈VC:=bR l r E;have j4:#(B0 c)=2*#c+1:=by{rw[d];have h1:=a6 (oS k1);have h2:#c=#C-1:=d0 r;have b4:#VC=2*#C:=t;have qn:1<=#C:=cR ⟨l,r⟩;rw[cS] at h1;omega};have j5:l9 c:=by{intro S qb q4 p6;by_contra f8;push Not at f8;have q1:S⊆C:=q4.trans b;have v5:S≠C:=λ h=>(eP (q4 (h.symm▸r))).1 rfl;obtain⟨A,hA,B,hB,x6⟩:=w4 S qb q1 v5;have v6:A=l:=by{by_contra i;exact x6 (f8 A (dR (eR ⟨i,(dP hA).1⟩) ((dP hA).2)) B hB)};rw[v6] at x6;have b5:(c\S).Nonempty:=by{obtain⟨T,g4,p8⟩:=e6 (r4.mpr ⟨q4,p6⟩);exact⟨T,dR g4 p8⟩};have f9:c\S⊆C:=a4.trans b;have g0:c\S≠C:=λ h=>(eP (dP (h.symm▸r)).1).1 rfl;obtain⟨A',qd,B',qe,w8⟩:=w4 (c\S) b5 f9 g0;have b6:A'=l:=by{by_contra i;have y4:A'∈S:=by{by_contra v7;exact(dP qd).2 (dR (eR ⟨i,(dP qd).1⟩) v7)};exact w8 (f8 B' qe A' y4).symm};rw[b6] at w8;have g1:(l∩B0 S).Nonempty:=by{obtain⟨x,D,K⟩:=nD x6;exact⟨x,nR D (bR B hB K)⟩};have j6:(l∩B0 (c\S)).Nonempty:=by{obtain⟨x,D,K⟩:=nD w8;exact⟨x,nR D (bR B' qe K)⟩};have q8:∀ X⊆c,J∉B0 X:=λ X hX h=>(dP (d▸bS hX h)).2 (sS J);have j7:=q8 S q4;have w5:=q8 (c\S) a4;have b7:Disjoint (B0 S) (B0 (c\S)):=by{refine lR (λ x D K=>?_);obtain⟨U,M,w⟩:=bP D;obtain⟨T,qf,H⟩:=bP K;exact lP (f8 T qf U M) H w};have w6:#(l∩B0 S)=1:=by{have y5:(l∩B0 S)∪(l∩B0 (c\S))⊆l.erase J:=by{intro x hx;rcases uP hx with h1|h2;{exact eR ⟨λ h=>j7 (h▸(nP h1).2),(nP h1).1⟩};{exact eR ⟨λ h=>w5 (h▸(nP h2).2),(nP h2).1⟩}};have hd:Disjoint (l∩B0 S) (l∩B0 (c\S)):=b7.mono i4 i4;have b8:=cL y5;rw[a9 hd,d0 E,q0 l r] at b8;have h1:=g1.card_pos;have h2:=j6.card_pos;omega};let VS:=B0 S;let b9:=VS.filter (λ x=>#(I0 S x)=1);have g2:b9=S.biUnion (deg1 C)∪(l∩VS):=by{ext x;simp only[b9,mF,mU,mB,mN];constructor;{rintro⟨Q,p7⟩;by_cases k2:x∈l;{exact oR ⟨k2,Q⟩};{left;obtain⟨U,M,w⟩:=bP Q;have j8:I0 C x=I0 S x:=by{ext T;simp only[mF];constructor;{rintro⟨q6,H⟩;have g3:T≠l:=λ h=>k2 (h▸H);by_cases p0:T∈S;{exact⟨p0,H⟩};{exact ab w (lP (f8 T (dR (eR ⟨g3,q6⟩) p0) U M) H)}};{rintro⟨p0,H⟩;exact⟨q1 p0,H⟩}};exact⟨U,M,fR w (j8▸p7)⟩}};{rintro(⟨U,M,w⟩|⟨k2,Q⟩);{have Q:x∈VS:=bR U M ((fP w).1);have y6:0<#(I0 S x):=cR ⟨U,fR M ((fP w).1)⟩;have b8:#(I0 S x)<=1:=(cL (a2 _ q1)).trans (lE (fP w).2);exact⟨Q,by omega⟩};{refine⟨Q,?_⟩;obtain⟨U,M,w⟩:=bP Q;have y6:0<#(I0 S x):=cR ⟨U,fR M w⟩;have g5:l∉S:=λ h=>(eP (q4 h)).1 rfl;have j9:insert l (I0 S x)⊆I0 C x:=by{intro T hT;rcases iP hT with rfl|hT;{exact fR r k2};{exact fR (q1 (fP hT).1) ((fP hT).2)}};have b8:=cL j9;rw[d3 (λ h=>g5 (fP h).1)] at b8;have h2:=w3 x;dsimp[I0] at*;omega}}};have y7:Disjoint (S.biUnion (deg1 C)) (l∩VS):=by{refine lR (λ x D K=>?_);obtain⟨U,M,w⟩:=bP D;have g6:=(eP (q4 M)).1;have:=(fP w).2;have:=l3 (q1 M) (fP w).1 r (nP K).1 g6;omega};have v9:#b9=#S+1:=by{rw[g2,a9 y7,w6,d8 (λ U₁ h1 U₂ h2 i=>L U₁ (q1 h1) U₂ (q1 h2) i)];have qo:S.sum (λ U=>#(deg1 C U))=#S:=by{rw[sC rfl (λ U hU=>s U (q1 hU))];simp};omega};have x0:=Z0 S (λ U hU=>q0 U (q1 hU));have qg:VS.sum (λ x=>#(I0 S x))+#b9=2*#VS:=Z4 S (λ x=>(cL (a2 _ q1)).trans (w3 x));change VS.sum (λ x=>#(I0 S x))=3*#S at x0;omega};have f0:#(l\deg1 C l)=2:=by{have:=H1 C l;rw[s l r,q0 l r] at this;omega};have g7:coreWays C ok l<=2:=by{unfold coreWays;exact(cL (a3 _ _)).trans (lE f0)};refine⟨?_,g7⟩
 let V:Z->F0 (G3 Z):=λ p=>
  (z4 (B0 c)).filter (λ u=>(E1 c u)/\(E2 c u)/\B0 c\B0 u={p})
 symm;trans ((l\deg1 C l).sigma V).sum (λ z=>ew (insert z.1 (deg1 C l))*z.2.prod ew);{unfold coreWays;rw[c7,sum_sigma];refine sC rfl (λ p hp=>?_);dsimp;rw[<-m5];have q3:=(dP hp).1;have W:p≠J:=λ h=>(dP hp).2 (h▸m);have g8:=Y4 c ok ew p (λ R hR=>q0 R (b hR)) (λ R1 h1 R2 h2 i=>f7 R1 (b h1) R2 (b h2) i) j4 j5 (d▸dR (bR l r q3) (λ h=>W (sP h))) (λ R hR e he=>k0 R (b hR) e he);change (V p).sum (λ u=>u.prod ew)=_ at g8;rw[g8,k0 l r (insert p (deg1 C l)) (iR q3 (a3 _ l))];cases ok (insert p (deg1 C l))<;>cases treeRootOK c ok p<;>rfl};symm;have j:∀ N∈f6,∃ p∈l\deg1 C l,insert p (deg1 C l)∈N:=by{intro N o;simp only[f6,mF,z0] at o;have w7:B0 N=VC:=H3 q0 f7 t o.1 o.2.1 o.2.2;obtain⟨g,k,j0⟩:=o.2.2 l r;have Y:J∈g:=by{have p1:J∈B0 N:=w7▸k1;obtain⟨e',w9,j1⟩:=bP p1;obtain⟨T,q6,v4⟩:=o.2.1 e' w9;have j3:=l2 G q6 (v4 j1) r E;subst j3;have x1:e'=g:=by{by_contra i;exact l4 (q0 T r) (o.1.1 e' w9).1 (o.1.1 g k).1 v4 j0 (o.1.2 e' w9 g k i)};exact x1▸j1};have f1:#(g.erase J)=1:=by{rw[d0 Y,(o.1.1 g k).1]};obtain⟨p,b2⟩:=e1 f1;have k3:p∈g.erase J:=b2▸sS p;have p9:=(eP k3).2;have y:g=insert p (deg1 C l):=by{rw[v];ext x;simp only[mI,mS];constructor;{intro hx;by_cases f2:x=J;{exact oR f2};{exact oL (sP (b2▸eR ⟨f2,hx⟩))}};{rintro(rfl|rfl);exact p9;exact Y}};exact⟨p,dR (j0 p9) (by rw[v,mS];exact((eP k3).1)),y▸k⟩}
 refine s5 (λ N o=>
  let p:=Classical.choose (j N o)
  ⟨p,N.erase (insert p (deg1 C l))⟩) ?_ ?_ ?_ ?_
 {intro N o;set p:=Classical.choose (j N o);have q9:=cQ (j N o);have a:p∈l\deg1 C l:=q9.1;have k:insert p (deg1 C l)∈N:=q9.2;have W:p≠J:=λ h=>(dP a).2 (h▸m);set g:=insert p (deg1 C l);simp only[f6,mF,z0] at o;have w7:B0 N=VC:=H3 q0 f7 t o.1 o.2.1 o.2.2;have y:g={p,J}:=by{simp only[g,v]};have p2:z3 (B0 c) (N.erase g):=by{refine⟨λ e he=>?_,λ e₁ h1 e₂ h2 i=>o.1.2 e₁ (eP h1).2 e₂ (eP h2).2 i⟩;have n:=(eP he).2;refine⟨(o.1.1 e n).1,?_⟩;rw[d];exact sR ((o.1.1 e n).2) (disjoint_singleton_right.mpr (λ hr=>lP (o.1.2 e n g k ((eP he).1)) hr (y▸iM (sS J))))};have g9:∀ e∈N.erase g,∃ R∈c,e⊆R:=by{intro e he;have n:=(eP he).2;obtain⟨R,w0,q7⟩:=o.2.1 e n;have y8:R≠l:=λ h=>by{subst h;exact l4 (q0 R w0) (o.1.1 e n).1 (o.1.1 g k).1 q7 (iR ((dP a).1) (a3 _ R)) (o.1.2 e n g k ((eP he).1))};exact⟨R,eR ⟨y8,w0⟩,q7⟩};have f3:∀ R∈c,∃ e∈N.erase g,e⊆R:=by{intro R w1;obtain⟨e,n,q7⟩:=o.2.2 R (b w1);have I:e≠g:=λ h=>by{subst h;have x2:J∈R:=q7 (y▸iM (sS J));exact(eP w1).1 (l2 G (b w1) x2 r E)};exact⟨e,eR ⟨I,n⟩,q7⟩};have f4:B0 c\B0 (N.erase g)={p}:=by{have p3:B0 (N.erase g)=VC\g:=by{ext x;simp only[B0,mB,mE,mD,id_eq];constructor;{rintro⟨e,⟨I,n⟩,b0⟩;exact⟨(o.1.1 e n).2 b0,λ hxe0=>lP (o.1.2 e n g k I) b0 hxe0⟩};{rintro⟨k8,b1⟩;rw[<-w7] at k8;obtain⟨e,n,b0⟩:=bP k8;exact⟨e,⟨λ h=>b1 (h▸b0),n⟩,b0⟩}};rw[d,p3,y];ext x;simp only[mD,mI,mS];constructor;{rintro⟨⟨k8,f2⟩,k9⟩;push Not at k9;have:=k9 k8;rcases this with rfl|rfl;{rfl};{exact ab rfl f2}};{rintro rfl;refine⟨⟨bR l r ((dP a).1),W⟩,?_⟩;rintro⟨_,k9⟩;exact k9 (oL rfl)}};exact m0.mpr ⟨a,fR (z0.mpr p2) ⟨g9,f3,f4⟩⟩};{intro M1 h1 M2 h2 qc;have qp:=(cQ (j M1 h1)).2;have qq:=(cQ (j M2 h2)).2;have v0:Classical.choose (j M1 h1)=Classical.choose (j M2 h2):=r9 Sigma.fst qc;have y9:M1.erase (insert (Classical.choose (j M1 h1)) (deg1 C l))=M2.erase (insert (Classical.choose (j M2 h2)) (deg1 C l)):=by{have:=r9 Sigma.snd qc;simpa[v0] using this};rw[<-i1 qp,y9,v0,i1 qq]};{intro z hz;obtain⟨a,F⟩:=m0.mp hz;set p:=z.1;set u:=z.2;simp only[V,mF,z0] at F;have q3:=(dP a).1;have W:p≠J:=λ h=>(dP a).2 (h▸m);set g:=insert p (deg1 C l);have y:g={p,J}:=by{simp only[g,v]};have P:p∉B0 u:=(dP (F.2.2.2▸sS p)).2;have q5:g∉u:=λ h=>P (bR g h (iS p _));have p4:z3 VC (insert g u):=by{refine⟨λ e he=>?_,λ e₁ h1 e₂ h2 i=>?_⟩;{rcases iP he with rfl|he;{exact⟨by rw[y];exact c5 W,(iR q3 (a3 _ l)).trans (a5 id r)⟩};{exact⟨(F.1.1 e he).1,(F.1.1 e he).2.trans (d▸a4)⟩}};{have v1:∀ e∈u,Disjoint g e:=λ e he=>lR (λ x D K=>by{rw[y] at D;rcases iP D with rfl|D;{exact P (bR e he K)};{rw[sP D] at K;exact(dP (d▸(F.1.1 e he).2 K)).2 (sS J)}});rcases iP h1 with rfl|h1<;>rcases iP h2 with rfl|h2;{exact ab rfl i};{exact v1 e₂ h2};{exact(v1 e₁ h1).symm};{exact F.1.2 e₁ h1 e₂ h2 i}}};have f:insert g u∈f6:=by{refine fR (z0.mpr p4) ⟨λ e he=>?_,λ R w0=>?_⟩;{rcases iP he with rfl|he;{exact⟨l,r,iR q3 (a3 _ l)⟩};{obtain⟨R,w1,q7⟩:=F.2.1 e he;exact⟨R,b w1,q7⟩}};{by_cases k4:R=l;{subst k4;exact⟨g,iS _ _,iR q3 (a3 _ R)⟩};{obtain⟨e,he,q7⟩:=F.2.2.1 R (eR ⟨k4,w0⟩);exact⟨e,iM he,q7⟩}}};refine⟨insert g u,f,?_⟩;have k5:Classical.choose (j (insert g u) f)=p:=by{set q:=Classical.choose (j (insert g u) f);have x3:insert q (deg1 C l)∈insert g u:=(cQ (j (insert g u) f)).2;rcases iP x3 with qu|x7;{have k6:q∈g:=qu▸iS q _;rw[y] at k6;rcases iP k6 with h|h;{exact h};{have f5:q∉deg1 C l:=(dP (cQ (j (insert g u) f)).1).2;exact ab ((sP h).symm▸m) f5}};{have k7:J∈B0 c:=(F.1.1 _ x7).2 (iM m);rw[d] at k7;exact ab (sS J) (dP k7).2}};have h2:(insert g u).erase (insert (Classical.choose (j (insert g u) f)) (deg1 C l))=u:=by{rw[k5];exact e2 q5};exact Sigma.ext k5 (by dsimp;exact heq_of_eq h2)};{intro N o;exact(u1 N ew (cQ (j N o)).2).symm}
lemma W6 (C:G3 Z)(ok:F0 Z->Bool)(ew:F0 Z->ℕ)(v:C.Nonempty)(M:l6 C)(A:l7 C)(c:l8 C)(h:l9 C)(f:#(B0 C)=2*#C)(d:∀ R∈C,∀ e:F0 Z,e⊆R->ew e=if ok e then 1 else 0) :
 let q:=(lS ok)^[#C] (C,true)
 (q.1.Nonempty/\(∀ R∈q.1,#R=3)/\(∀ x,#(I0 q.1 x)<=2)/\#(B0 q.1)=2*#q.1)/\(∀ R0∈q.1,
  let VC:=B0 C;let MCs:=(z4 VC).filter (λ MC=>(E1 C MC)/\E2 C MC)
  MCs.sum (λ MC=>MC.prod ew)=(if q.2 then coreWays q.1 ok R0 else 0)/\coreWays q.1 ok R0<=2):=by
 have B:∀ k:ℕ,
  let q:=(lS ok)^[k] (C,true)
  q.1⊆C/\q.1.Nonempty/\(∀ R∈q.1,#R=3)/\(∀ R1∈q.1,∀ R2∈q.1,R1≠R2->#(R1∩R2)<=1)/\(∀ x,#(I0 q.1 x)<=2)/\(∀ S:G3 Z,S.Nonempty->S⊆q.1->S≠q.1->∃ R∈q.1\S,∃ T∈S,¬Disjoint R T)/\#(B0 q.1)=2*#q.1/\((z4 (B0 C)).filter (λ MC=>(E1 C MC)/\E2 C MC)).sum (λ MC=>MC.prod ew)=(if q.2 then 1 else 0)*((z4 (B0 q.1)).filter (λ MC=>(E1 q.1 MC)/\E2 q.1 MC)).sum (λ MC=>MC.prod ew)/\(#q.1+k<=#C\/(q.1.filter (λ R=>#(deg1 q.1 R)=2))=∅):=by
  intro k
  induction k with
  | zero=>
   simp only[Function.iterate_zero,id_eq,↓reduceIte,one_mul,add_zero];exact⟨Subset.rfl,v,M,A,c,h,f,rfl,oL le_rfl⟩
  | succ k ih=>
   rw[r7];set q:=(lS ok)^[k] (C,true);obtain⟨y,r,L,N,t,O,u,m,b⟩:=ih;have i:=W4 q.1 ok ew r L N t O u (λ R hR e he=>d R (y hR) e he);obtain⟨H,Q,U,J,V,K,a⟩:=i;set g:=q.1.filter (λ R=>#(deg1 q.1 R)=2);have j:(lS ok q).1=q.1\g:=rfl;have D:(lS ok q).2=(q.2&&decide (∀ R∈g,ok (deg1 q.1 R)=true)):=rfl;refine⟨by rw[j];exact a4.trans y,by rw[j];exact H,by rw[j];exact Q,by rw[j];exact U,by rw[j];exact J,by rw[j];exact V,by rw[j];exact K,?_,?_⟩;{rw[j,D,m,a,<-mul_assoc];congr 1;by_cases n:q.2=true<;>by_cases E:∀ R∈g,ok (deg1 q.1 R)=true<;>simp[n,E]};{rw[j];by_cases l:g=∅;{right;have s:q.1\g=q.1:=by{rw[l,sdiff_empty]};rw[s];exact l};{rcases b with W|w;{left;have F:0<#g:=cR (n4.mpr l);have s:=a6 (a3 (λ R=>#(deg1 q.1 R)=2) q.1);change #(q.1\g)+#g=#q.1 at s;omega};{exact ab w l}}}
 obtain⟨y,r,L,N,t,O,u,m,b⟩:=B #C;set q:=(lS ok)^[#C] (C,true);have o:q.1.filter (λ R=>#(deg1 q.1 R)=2)=∅:=by{rcases b with W|l;{have F:0<#q.1:=r.card_pos;omega};{exact l}};refine⟨⟨r,L,t,u⟩,λ R0 hR0=>?_⟩;have p:∀ R∈q.1,#(deg1 q.1 R)≠2:=λ R hR h2=>by{have:R∈q.1.filter (λ T=>#(deg1 q.1 T)=2):=fR hR h2;rw[o] at this;exact n2 R this};obtain⟨z,G⟩:=W5 q.1 ok ew R0 hR0 L N t O u p (λ R hR e he=>d R (y hR) e he);refine⟨?_,G⟩;rw[m,z]
 cases q.2<;>simp
end PureNatReduction
section CompileDriver
def allPairs (n:ℕ):List (Fin n×Fin n):=(L0 n).flatMap (λ i=>(L0 n).filterMap (λ j=>if i<j then some (i,j) else none))
lemma z6 {n:ℕ}(p:Fin n×Fin n):p∈allPairs n↔p.1<p.2:=by{unfold allPairs;simp only[List.mem_flatMap,List.mem_finRange,true_and,List.mem_filterMap];constructor;{rintro⟨i,j,g⟩;by_cases q:i<j;{simp only[q,↓reduceIte,Option.some.injEq] at g;rw[<-g];exact q};{simp[q] at g}};{intro q;exact⟨p.1,p.2,by simp[q]⟩}}
def firstVert {n:ℕ}(S:FN n):Option (Fin n):=(L0 n).find? (λ i=>decide (i∈S))
lemma Y5 {n:ℕ}{S:FN n}{v:Fin n}(h:firstVert S=some v):v∈S:=by{unfold firstVert at h;have q:=List.find?_some h;exact decide_eq_true_eq.mp q}
lemma Z5 {n:ℕ}{S:FN n}(g:S.Nonempty):∃ v,firstVert S=some v/\v∈S:=by
 cases h:firstVert S with
 | none=>
  obtain⟨x,j⟩:=g;have q:=fN.mp h x (List.mem_finRange x);exact ab (r6 j) q
 | some v=>exact⟨v,rfl,Y5 h⟩
lemma Z1 {n:ℕ}{S:FN n}(g:S.Nonempty)(d:Fin n):(firstVert S).getD d∈S:=by{obtain⟨v,j,q⟩:=Z5 g;rw[j];exact q}
def firstPair {n:ℕ}(F:GN n):Option (Fin n×Fin n):=(allPairs n).find? (λ p=>decide (({p.1,p.2}:FN n)∈F))
lemma W7 {n:ℕ}{F:GN n}{p:Fin n×Fin n}(h:firstPair F=some p):p.1<p.2/\({p.1,p.2}:FN n)∈F:=by{unfold firstPair at h;have q:=List.find?_some h;exact⟨(z6 p).mp (List.mem_of_find?_eq_some h),decide_eq_true_eq.mp q⟩}
lemma Y6 {n:ℕ}{F:GN n}(l:∀ e∈F,#e=2):firstPair F=none↔F=∅:=by{constructor;{intro g;by_contra o;obtain⟨e,f⟩:=n4.mpr o;obtain⟨a,b,d,rfl⟩:=c2.mp (l e f);rcases l0 d with y|k;{exact(fN.mp g (a,b) ((z6 (a,b)).mpr y)) (r6 f)};{exact(fN.mp g (b,a) ((z6 (b,a)).mpr k)) (r6 (by rwa[d7]))}};{intro j;subst j;unfold firstPair;exact fN.mpr (λ p _=>by simp)}}
def twinCore {n:ℕ}(H:GN n)(pred:Fin n×Fin n->Bool):Option (Fin n×Fin n):=(allPairs n).find? (λ p=>decide (#(H.filter (λ R=>p.1∈R/\p.2∈R))=2)&&pred p)
lemma Y7 {n:ℕ}{H:GN n}{pred:Fin n×Fin n->Bool}{p:Fin n×Fin n}(h:twinCore H pred=some p):p.1<p.2/\#(H.filter (λ R=>p.1∈R/\p.2∈R))=2/\pred p=true:=by{unfold twinCore at h;have q:=List.find?_some h;rw[Bool.and_eq_true,decide_eq_true_eq] at q;exact⟨(z6 p).mp (List.mem_of_find?_eq_some h),q.1,q.2⟩}
lemma Y8 {n:ℕ}(V:FN n)(H:GN n)(hH:E3 V H)(X:l8 H)(a b:Fin n)(q1:a≠b)(k2:#(H.filter (λ R=>a∈R/\b∈R))=2) :
 let c:FN n:={a,b};let J:=H.filter (λ R=>a∈R/\b∈R);let j:=B0 J\c;let u:=(firstVert j).getD a;let v:=(firstVert (j.erase u)).getD b
 ∃ R1 R2:FN n,R1∈H/\R2∈H/\R1≠R2/\J={R1,R2}/\H\J=(H.erase R1).erase R2/\c⊆V/\R1={a,b,u}/\R2={a,b,v}/\j={u,v}/\u≠v/\a≠u/\b≠u/\a≠v/\b≠v/\u∈V\c/\v∈V\c/\(∀ R∈(H.erase R1).erase R2,Disjoint R c):=by
 intro c J j u v;obtain⟨o,d,G,q⟩:=c2.mp k2;change J={o,d} at q;have y:o∈J:=q▸iS o {d};have k:d∈J:=q▸iM (sS d);have p:=(fP y).1;have i:=(fP k).1;have q2:=(fP y).2.1;have q3:=(fP y).2.2;have q4:=(fP k).2.1;have q5:=(fP k).2.2;have D:c⊆o:=iR q2 (oS q3);have K:c⊆d:=iR q4 (oS q5);have q6:c⊆V:=D.trans (hH o p).2;have q7:#(o\c)=1:=by{have h1:=a6 D;rw[c5 q1,(hH o p).1] at h1;omega};have q8:#(d\c)=1:=by{have h1:=a6 K;rw[c5 q1,(hH d i).1] at h1;omega};obtain⟨S,A⟩:=e1 q7;obtain⟨U,B⟩:=e1 q8;have q9:S∈o\c:=A▸sS S;have w0:U∈d\c:=B▸sS U;have s:o={a,b,S}:=by{ext t;have h1:t∈o↔t∈c\/t∈o\c:=by{simp only[mD];exact⟨λ ht=>by by_cases h:t∈c<;>simp[ht,h],λ h=>by rcases h with h|⟨h,_⟩;exact D h;exact h⟩};rw[h1,A];simp[c];tauto};have z:d={a,b,U}:=by{ext t;have h1:t∈d↔t∈c\/t∈d\c:=by{simp only[mD];exact⟨λ ht=>by by_cases h:t∈c<;>simp[ht,h],λ h=>by rcases h with h|⟨h,_⟩;exact K h;exact h⟩};rw[h1,B];simp[c];tauto};have W:S≠U:=λ h=>G (by rw[s,z,h]);have g:j={S,U}:=by{have k3:B0 J=o∪d:=by{rw[q];simp[B0,biUnion_insert]};have h1:(o∪d)\c=(o\c)∪(d\c):=union_sdiff_distrib o d c;dsimp[j];rw[k3,h1,A,B];rfl};have f:u∈j:=Z1 (by rw[g];exact insert_nonempty _ _) a;have w:(j.erase u).Nonempty:=by{have hc:#(j.erase u)=1:=by{rw[d0 f,g,c5 W]};exact cP (by omega)};have E:v∈j.erase u:=Z1 w b;have L:=(eP E).1.symm;have m:=(eP E).2;have e:j={u,v}:=by{refine(e0 ?_ ?_).symm;{exact iR f (oS m)};{rw[c5 L,g,c5 W]}};have F:∀ R∈H\J,Disjoint R c:=by{intro R hR;have k4:=(dP hR).1;have M:=(dP hR).2;have Y:R≠o:=λ h=>M (h▸y);have I:R≠d:=λ h=>M (h▸k);refine disjoint_right.mpr (λ x hxc q0=>?_);have P:({R,o,d}:GN n)⊆I0 H x:=by{intro T hT;rcases iP hT with rfl|hT;{exact fR k4 q0};{rcases iP hT with rfl|hT;{exact fR p (D hxc)};{rw[sP hT];exact fR i (K hxc)}}};have k5:#({R,o,d}:GN n)=3:=by{rw[d3 (by simp[Y,I]),c5 G]};have k6:=cL P;rw[k5] at k6;have:=X x;omega};have l:∀ R1 R2,J={R1,R2}->H\J=(H.erase R1).erase R2:=λ R1 R2 h=>by{rw[h];ext R;simp;tauto};have C:j⊆V\c:=by{intro x hx;have w1:=(dP hx).1;obtain⟨R,hR,q0⟩:=bP w1;exact dR ((hH R (fP hR).1).2 q0) ((dP hx).2)};have N:u∈V\c:=C f;have O:v∈V\c:=C m;have w3:a≠u:=λ h=>(dP N).2 (h▸iS a {b});have w4:b≠u:=λ h=>(dP N).2 (h▸iM (sS b));have w5:a≠v:=λ h=>(dP O).2 (h▸iS a {b});have w6:b≠v:=λ h=>(dP O).2 (h▸iM (sS b));have Q:(u=S/\v=U)\/(u=U/\v=S):=by{have w7:u∈({S,U}:FN n):=g▸f;have w8:v∈({S,U}:FN n):=g▸m;simp only[mI,mS] at w7 w8;rcases w7 with rfl|rfl<;>rcases w8 with h|h;{exact ab h.symm L};{exact oL ⟨rfl,h⟩};{exact oR ⟨rfl,h⟩};{exact ab h.symm L}};rcases Q with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{refine⟨o,d,p,i,G,q,l o d q,q6,s,z,e,L,w3,w4,w5,w6,N,O,?_⟩;rw[<-l o d q];exact F};{have r:J={d,o}:=by{rw[q,d7]};refine⟨d,o,i,p,G.symm,r,l d o r,q6,z,s,e,L,w3,w4,w5,w6,N,O,?_⟩;rw[<-l d o r];exact F}
def reachStep {n:ℕ}(H:GN n)(C:GN n):GN n:=H.filter (λ R=>R∈C\/¬Disjoint R (B0 C))
def compOf {n:ℕ}(H:GN n)(v:Fin n):GN n:=(reachStep H)^[n] (I0 H v)
lemma Y9 {n:ℕ}(H:GN n)(j:l6 H)(q:l8 H):#H<=n:=by{have o:=Z0 H j;have l:(B0 H).sum (λ x=>#(I0 H x))<=(B0 H).sum (λ _=>2):=t1 (λ x _=>q x);have g:#(B0 H)<=n:=(cL (subset_univ _)).trans_eq (Fintype.card_fin n);simp only[sum_const,smul_eq_mul] at l;omega}
lemma W8 {n:ℕ}(H:GN n)(B:l6 H)(D:l8 H)(v:Fin n)(hv:v∈B0 H) :
 let C:=compOf H v
 C.Nonempty/\C⊆H/\(E4 H C)/\(l9 C)/\#(B0 C)<=2*#C+1:=by
 set I:=I0 H v;have p:I.Nonempty:=by{obtain⟨R,q2,q3⟩:=bP hv;exact⟨R,fR q2 q3⟩}
 have O:∀ k:ℕ,
  let C:=(reachStep H)^[k] I
  C.Nonempty/\C⊆H/\(l9 C)/\(k+1<=#C\/reachStep H C=C):=by
  intro k
  induction k with
  | zero=>
   simp only[Function.iterate_zero,id_eq,zero_add];refine⟨p,a3 _ H,λ S i hSC0 hSneC0=>?_,oL p.card_pos⟩;obtain⟨R,A,q⟩:=e6 (r4.mpr ⟨hSC0,hSneC0⟩);obtain⟨T,t⟩:=i;exact⟨R,dR A q,T,t,n0.mpr ⟨v,(fP A).2,(fP (hSC0 t)).2⟩⟩
  | succ k ih=>
   rw[r7];set C:=(reachStep H)^[k] I;obtain⟨w,l,b,f⟩:=ih;have g:C⊆reachStep H C:=λ R X=>fR (l X) (oL X);have s:reachStep H C⊆H:=a3 _ H;have E:(reachStep H C).Nonempty:=w.mono g;have u:∀ S:GN n,S.Nonempty->S⊆reachStep H C->S≠reachStep H C->∃ R∈reachStep H C\S,∃ T∈S,¬Disjoint R T:=by{intro S i Q J;by_cases F:C⊆S;{obtain⟨R,W,q⟩:=e6 (r4.mpr ⟨Q,J⟩);have z:R∉C:=λ h=>q (F h);have y:¬Disjoint R (B0 C):=((fP W).2).resolve_left z;obtain⟨x,K,L⟩:=nD y;obtain⟨T,q4,M⟩:=bP L;exact⟨R,dR W q,T,F q4,n0.mpr ⟨x,K,M⟩⟩};{by_cases o:(S∩C).Nonempty;{have c:S∩C≠C:=λ h=>F (by rw[<-h];exact i3);obtain⟨R,X,T,P,y⟩:=b (S∩C) o i4 c;have d:=(dP X).1;have q:R∉S:=λ h=>(dP X).2 (nR h d);exact⟨R,dR (g d) q,T,(nP P).1,y⟩};{obtain⟨T,t⟩:=i;have a:T∉C:=λ h=>o ⟨T,nR t h⟩;have y:¬Disjoint T (B0 C):=((fP (Q t)).2).resolve_left a;obtain⟨x,M,L⟩:=nD y;obtain⟨R,d,K⟩:=bP L;have q:R∉S:=λ h=>o ⟨R,nR h d⟩;exact⟨R,dR (g d) q,T,t,n0.mpr ⟨x,K,M⟩⟩}}};refine⟨E,s,u,?_⟩;by_cases j:reachStep H C=C;{right;rw[j,j]};{rcases f with Y|N;{left;have q7:#C<#(reachStep H C):=card_lt_card (r4.mpr ⟨g,λ h=>j h.symm⟩);omega};{exact ab N j}}
 obtain⟨w,l,b,f⟩:=O n;set C:=compOf H v;have j:reachStep H C=C:=by{rcases f with Y|j;{change n+1<=#C at Y;have q5:#C<=#H:=cL l;have q8:#H<=n:=Y9 H B D;omega};{exact j}}
 have e:E4 H C:=by
  intro U h1 V h2;by_contra y
  have m:V∈reachStep H C:=fR ((dP h2).1) (oR (by
   obtain⟨x,q0,q1⟩:=nD y;exact n0.mpr ⟨x,q1,bR U h1 q0⟩))
  rw[j] at m;exact(dP h2).2 m
 have r:#(B0 C)<=2*#C+1:=by{obtain⟨R,d⟩:=w;have G:=Z3 C {R} (λ T P=>B T (l P)) (oS d) (λ S hRS hSC hneC=>b S ⟨R,hRS (sS R)⟩ hSC hneC);simp only[bO,cS,B R (l d)] at G;omega};exact⟨w,l,e,b,r⟩
def treeEw {n:ℕ}(VC:FN n)(v0:Fin n)(cu:Fin n->ℕ)(ew:FN n->ℕ)(e:FN n):ℕ:=if v0∈e then if #(e.erase v0)=1 then match firstVert (e.erase v0)with
 | some w=>VC.sum (λ u=>cu u*ew {u,w})
 | none=>ew e
 else ew e
 else ew e
lemma X0 {n:ℕ}(b:FN n)(o:Fin n)(d:Fin n->ℕ)(ew:FN n->ℕ):treeEw b o d ew=(λ e=>if o∈e then if h:#(e.erase o)=1 then
 let w:=Classical.choose (e1 h)
 b.sum (λ u=>d u*ew {u,w})
 else ew e
 else ew e):=by
 funext e;unfold treeEw;split_ifs with y h1;{obtain⟨w,q,g⟩:=Z5 (cP (by omega:0<#(e.erase o)));rw[q];have j:=cQ (e1 h1);have l:w=Classical.choose (e1 h1):=sP (j▸g);rw[l]};{rfl};{rfl}
structure RedState (n:ℕ) where
 unsat:Bool
 V:FN n
 F2:GN n
 H:GN n
 vw:Fin n->ℕ
 ew:FN n->ℕ
 shift:ℕ
 multExp:ℕ
abbrev RS:=RedState
def unsatState (n:ℕ):RS n:=
 {unsat:=true,V:=∅,F2:=∅,H:=∅,vw:=λ _=>1,ew:=λ _=>0,shift:=0,multExp:=0}
abbrev uS:=unsatState
def ok0 {n:ℕ}(neg:List (FN n×FN n))(e:FN n):Bool:=
 decide (∀ z∈neg,¬(e⊆z.1)/\¬(e⊆z.2))
def initState (n:ℕ)(pos:List (FN n))(neg:List (FN n×FN n)):RS n:=if (∃ R∈pos,#R<=1)\/(∃ z∈neg,¬Disjoint z.1 z.2) then uS n else
 {unsat:=false
  V:=univ
  F2:=pos.toFinset.filter (λ R=>#R=2)
  H:=pos.toFinset.filter (λ R=>#R=3)
  vw:=λ _=>1
  ew:=λ e=>if ok0 neg e then 1 else 0
  shift:=0
  multExp:=0}
def phase1Step {n:ℕ}(st:RS n):RS n:=if st.unsat then st else match firstPair st.F2 with
 | some (u,v)=>
  let e:FN n:={u,v}
  if (∃ e'∈st.F2.erase e,¬Disjoint e e')\/st.ew e=0 then
   uS n
  else
   {unsat:=false
    V:=st.V\e
    F2:=(st.F2.erase e)∪(st.H.filter (λ R=>#(R∩e)=1)).image (λ R=>R\e)
    H:=st.H.filter (λ R=>Disjoint R e)
    vw:=st.vw
    ew:=st.ew
    shift:=st.shift+1
    multExp:=st.multExp}
 | none=>
  match twinCore st.H (λ p=>decide (st.ew {p.1,p.2}=0))with
  | some (a,b)=>
   let c:FN n:={a,b};let tw:=st.H.filter (λ R=>a∈R/\b∈R);let H':=st.H\tw;let tips:=B0 tw\c;let u:=(firstVert tips).getD a;let v:=(firstVert (tips.erase u)).getD b;let m_sw:=st.ew {a,u}*st.ew {b,v}+st.ew {a,v}*st.ew {b,u}
   if (∃ R∈H',({u,v}:FN n)⊆R)\/m_sw=0 then
    uS n
   else
    {unsat:=false
     V:=(st.V\c)\tips
     F2:=(H'.filter (λ R=>#(R∩tips)=1)).image (λ R=>R\tips)
     H:=H'.filter (λ R=>Disjoint R tips)
     vw:=st.vw
     ew:=st.ew
     shift:=st.shift+2
     multExp:=if m_sw=2 then st.multExp+1 else st.multExp}
  | none=>st
def phase2Step {n:ℕ}(st:RS n):RS n:=if st.unsat then st else match twinCore st.H (λ _=>true)with
 | some (a,b)=>
  let c:FN n:={a,b};let tw:=st.H.filter (λ R=>a∈R/\b∈R);let H':=st.H\tw;let tips:=B0 tw\c;let u:=(firstVert tips).getD a;let v:=(firstVert (tips.erase u)).getD b;let wcross:=st.ew {a,u}*st.ew {b,v}+st.ew {a,v}*st.ew {b,u}
  {unsat:=false
   V:=st.V\c
   F2:=∅
   H:=H'
   vw:=st.vw
   ew:=λ e=>if (∀ R∈H',¬(({u,v}:FN n)⊆R))/\e={u,v}
    then st.ew {u,v}+wcross else st.ew e
   shift:=st.shift+1
   multExp:=st.multExp}
 | none=>st
def phase3Step {n:ℕ}(ok:FN n->Bool)(st:RS n):RS n:=if st.unsat then st else match firstVert (B0 st.H)with
 | none=>st
 | some v=>
  let C:=compOf st.H v;let VC:=B0 C
  if #VC<2*#C then
   uS n
  else if #VC=2*#C then
   let stL:=(lS ok)^[#C] (C,true);let D1:=(B0 stL.1).filter (λ x=>#(I0 stL.1 x)=1);let r0:=(firstVert D1).getD v;let R0:=B0 (I0 stL.1 r0);let ways:=if stL.2 then coreWays stL.1 ok R0 else 0
   if ways=0 then
    uS n
   else
    {unsat:=false
     V:=st.V\VC
     F2:=∅
     H:=st.H\C
     vw:=st.vw
     ew:=st.ew
     shift:=st.shift+#C
     multExp:=if ways=2 then st.multExp+1 else st.multExp}
  else
   let v0:=(firstVert VC).getD v;let cu:Fin n->ℕ:=λ u=>if u∈VC/\treeRootOK C ok u then 1 else 0;let a0:=VC.sum cu
   if a0=0 then
    uS n
   else
    {unsat:=false
     V:=insert v0 (st.V\VC)
     F2:=∅
     H:=st.H\C
     vw:=λ x=>if x=v0 then a0 else st.vw x
     ew:=treeEw VC v0 cu st.ew
     shift:=st.shift+#C
     multExp:=st.multExp}
structure Compiled (n:ℕ) where
 k:ℕ
 shift:ℕ
 unsat:Bool
 multExp:ℕ
 a:Fin k->ℕ
 w:Fin k->Fin k->ℕ
def Compiled.mult {n:ℕ}(c:Compiled n):ℕ:=if c.unsat then 0 else 2^c.multExp
def compileGraph (n:ℕ)(pos:List (FN n))(neg:List (FN n×FN n)):Compiled n:=
 let st1:=phase1Step^[n] (initState n pos neg);let st2:=phase2Step^[n] st1;let st3:=(phase3Step (ok0 neg))^[n] st2
 if st3.unsat then
  {k:=0,shift:=0,unsat:=true,multExp:=0,a:=eZ,w:=λ i=>eZ i}
 else
  let verts:=(L0 n).filter (λ i=>decide (i∈st3.V))
  {k:=verts.length
   shift:=st3.shift
   unsat:=false
   multExp:=st3.multExp
   a:=λ i=>st3.vw (verts.get i)
   w:=λ i j=>if i=j then 0 else st3.ew {verts.get i,verts.get j}}
def histM (n:ℕ)(pos:List (FN n))(neg:List (FN n×FN n))(s:ℕ):ℕ:=((z4 (univ:FN n)).filter (λ M=>M.card=s/\(∀ R∈pos,∃ e∈M,e⊆R)/\(∀ z∈neg,Disjoint z.1 z.2/\∀ e∈M,¬(e⊆z.1)/\¬(e⊆z.2)))).card
def z8 {n:ℕ}(orig:ℕ->ℕ)(ok:FN n->Bool)(st:RS n):Prop:=(∀ s,orig s=if st.unsat then 0 else if s<st.shift then 0 else 2^st.multExp*z1 st.V st.F2 st.H st.vw st.ew (s-st.shift))/\(st.unsat=false->2*st.shift+#st.V<=n/\(∀ e∈st.F2,#e=2/\e⊆st.V)/\(E3 st.V st.H)/\(∀ x,#(I0 st.H x)<=2)/\(∀ x,st.vw x=1)/\(∀ e,st.ew e=if ok e then 1 else 0))
lemma Z6 {n:ℕ}(orig:ℕ->ℕ)(ok:FN n->Bool)(h0:∀ s,orig s=0):z8 orig ok (uS n):=⟨λ s=>by simp[unsatState,h0 s],λ h=>by simp[unsatState] at h⟩
lemma W9 (n:ℕ)(pos:List (FN n))(neg:List (FN n×FN n))(y:∀ R∈pos,R.card<=3)(m:∀ i:Fin n,(pos.toFinset.filter (λ R=>R.card=3/\i∈R)).card<=2):z8 (histM n pos neg) (ok0 neg) (initState n pos neg):=by{unfold initState;split_ifs with q;{apply Z6;intro s;unfold histM;rw[c0];ext M;simp only[mF,n2,iff_false,not_and];intro j _ r t;rcases q with⟨R,l,D⟩|⟨z,c,h⟩;{obtain⟨e,o,k⟩:=r R l;have h2:=((z0.mp j).1 e o).1;have A:=cL k;omega};{exact h (t z c).1}};{push Not at q;obtain⟨f,p⟩:=q;refine⟨λ s=>?_,λ _=>?_⟩;{simp only[r2,↓reduceIte,Nat.not_lt_zero,pow_zero,one_mul,Nat.sub_zero];unfold histM z1 z2;rw[card_eq_sum_ones];symm;have h1:∀ M∈z4 (univ:FN n),((pos.toFinset.filter (λ R=>R.card=2)⊆M/\∀ R∈pos.toFinset.filter (λ R=>R.card=3),∃ e∈M,e⊆R)↔(∀ R∈pos,∃ e∈M,e⊆R)):=by{intro M j;have B:=z0.mp j;constructor;{rintro⟨h2,C⟩ R l;have w:=y R l;have:=f R l;by_cases u:R.card=2;{exact⟨R,h2 (fR (r8.mpr l) u),Subset.rfl⟩};{exact C R (fR (r8.mpr l) (by omega))}};{intro g;refine⟨λ R b=>?_,λ R b=>g R (r8.mp (fP b).1)⟩;obtain⟨e,o,k⟩:=g R (r8.mp (fP b).1);exact e0 k (by rw[(B.1 e o).1,(fP b).2])▸o}};rw[sum_filter,sum_filter];refine sC rfl (λ M j=>?_);simp only[prod_const_one,one_mul];split_ifs with a b b;{exact d4 (λ e he=>by{have v:ok0 neg e=true:=r6 (λ z hz=>(b.2.2 z hz).2 e he);rw[v];rfl})};{have d:¬(∀ e∈M,ok0 neg e=true):=λ g=>b ⟨a.1,(h1 M j).mp a.2,λ z hz=>⟨p z hz,λ e he=>(decide_eq_true_eq.mp (g e he)) z hz⟩⟩;push Not at d;obtain⟨e,o,q⟩:=d;exact d5 o (by simp[q])};{exact ab ⟨b.1,(h1 M j).mpr b.2.1⟩ a};{rfl}};{refine⟨by simp,λ e he=>⟨(fP he).2,subset_univ _⟩,λ R b=>⟨(fP b).2,subset_univ _⟩,λ x=>?_,λ _=>rfl,λ _=>rfl⟩;rw[I0,filter_filter];exact m x}}}
lemma V0 {n:ℕ}(z:ℕ->ℕ)(ok:FN n->Bool)(q:RS n)(w0:z8 z ok q):z8 z ok (phase1Step q)/\(q.unsat=false->(phase1Step q).unsat=true\/(phase1Step q).V.card+2<=#q.V\/(phase1Step q=q/\q.F2=∅/\twinCore q.H (λ p=>decide (q.ew {p.1,p.2}=0))=none)):=by
 obtain⟨l,q7⟩:=w0;unfold phase1Step;by_cases w:q.unsat=true;{simp only[w,↓reduceIte];exact⟨⟨l,q7⟩,λ h=>ab h.symm r3⟩}
 . have r:=bF w
   simp only[r,r2,↓reduceIte];obtain⟨k6,S,T,G,q3,o⟩:=q7 r
   cases hfp:firstPair q.F2 with
   | some p=>
    obtain⟨u,v⟩:=p;obtain⟨k9,m⟩:=W7 hfp;set e:FN n:={u,v};dsimp;split_ifs with j;{refine⟨Z6 z ok (λ s=>?_),λ _=>oL rfl⟩;rw[l s,iN w];split_ifs with hs;{rfl};{have w9:z1 q.V q.F2 q.H q.vw q.ew (s-q.shift)=0:=by{unfold z1;apply s2;intro M hM;rw[vM] at hM;rcases j with⟨e',w6,k2⟩|w7;{exact ab (hM.1.2 e (hM.2.2.1 m) e' (hM.2.2.1 (m4 w6)) (n1 w6).symm) k2};{rw[d5 (hM.2.2.1 m) w7,mul_zero]}};rw[w9,mul_zero]}};{push Not at j;obtain⟨U,I⟩:=j;have w1:q.ew e=1:=by{rw[o e] at I ⊢;cases hok:ok e<;>simp_all};have w2:#e=2:=(S e m).1;have P:e⊆q.V:=(S e m).2;have q9:#(q.V\e)+2=#q.V:=by{have:=a6 P;omega};refine⟨⟨λ s=>?_,λ _=>⟨by dsimp[e] at *;omega,?_,?_,?_,q3,o⟩⟩,λ _=>oR (oL (by dsimp[e] at *;omega))⟩;{rw[l s,iN w];exact H5 (mul_one _) (λ t=>by rw[X2 q.V q.F2 q.H q.vw q.ew S T e m t,w1])};{intro f hf;rcases uP hf with h1|h2;{exact⟨(S f (m4 h1)).1,sR ((S f (m4 h1)).2) ((U f h1).symm)⟩};{obtain⟨R,N,rfl⟩:=gP h2;have A:=(fP N).1;have k0:=(fP N).2;have q4:=a7 R e;rw[(T R A).1,k0] at q4;exact⟨by change #(R\e)=2;omega,sdiff_subset_sdiff (T R A).2 Subset.rfl⟩}};{intro R N;exact⟨(T R (fP N).1).1,sR ((T R (fP N).1).2) ((fP N).2)⟩};{intro x;exact(cL (a2 _ (a3 _ q.H))).trans (G x)}}
   | none=>
    have d:q.F2=∅:=(Y6 (λ e he=>(S e he).1)).mp hfp
    cases htc:twinCore q.H (λ p=>decide (q.ew {p.1,p.2}=0))with
    | none=>
     exact⟨⟨l,q7⟩,λ _=>oR (oR ⟨rfl,d,rfl⟩)⟩
    | some p=>
     obtain⟨a,b⟩:=p;obtain⟨q1,Q,Y⟩:=Y7 htc;have W:a≠b:=nL q1;have D:q.ew {a,b}=0:=decide_eq_true_eq.mp Y;obtain⟨R1,R2,hR1,hR2,hRne,htw_eq,hH'_eq,hcV,hR1_eq,hR2_eq,htips_eq,huv,hau,hbu,hav,hbv,huV,hvV,hno_ab⟩:=Y8 q.V q.H T G a b W Q;set c:FN n:={a,b};set tw:=q.H.filter (λ R=>a∈R/\b∈R);set H':=q.H\tw;set g:=B0 tw\c;set u:=(firstVert g).getD a;set v:=(firstVert (g.erase u)).getD b;set K:=q.ew {a,u}*q.ew {b,v}+q.ew {a,v}*q.ew {b,u};have q0:K<=2:=by{have L:∀ f,q.ew f<=1:=λ f=>by{rw[o f];split_ifs<;>decide};have k7:=mL (L {a,u}) (L {b,v});have k8:=mL (L {a,v}) (L {b,u});omega};dsimp;set y:=(∃ R∈H',({u,v}:FN n)⊆R)\/K=0
     set X:RS n:={
      unsat:=false,V:=(q.V\c)\g,
      F2:=(H'.filter (λ R=>#(R∩g)=1)).image (λ R=>R\g),
      H:=H'.filter (λ R=>Disjoint R g),
      vw:=q.vw,ew:=q.ew,shift:=q.shift+2,
      multExp:=if K=2 then q.multExp+1 else q.multExp}
     change z8 z ok (if y then uS n else X)/\(True->(if y then uS n else X).unsat=true\/(if y then uS n else X).V.card+2<=#q.V\/((if y then uS n else X)=q/\q.F2=∅/\some (a,b)=none));by_cases j:y;{rw[ip j];dsimp[y] at j;refine⟨Z6 z ok (λ s=>?_),λ _=>oL rfl⟩;rw[l s];simp only[r,r2,↓reduceIte,d];split_ifs with hs;{rfl};{have hz:=X4 q.V q.H q.vw q.ew T R1 R2 c a b u v hR1 hR2 rfl hcV hR1_eq hR2_eq W huv hau hbu hav hbv huV hvV hno_ab D;rcases j with⟨R3,q8,J⟩|k3;{rw[hz R3 (hH'_eq▸q8) J,mul_zero]};{by_cases E:∃ R3∈(q.H.erase R1).erase R2,({u,v}:FN n)⊆R3;{obtain⟨R3,q8,J⟩:=E;rw[hz R3 q8 J,mul_zero]};{push Not at E;rw[Y1 q.V q.H q.vw q.ew T R1 R2 c a b u v hR1 hR2 rfl hcV hR1_eq hR2_eq W huv hau hbu hav hbv huV hvV hno_ab D E];change 2^q.multExp*(if s-q.shift<2 then 0 else K*_)=0;rw[k3];simp}}}};{rw[iN j];dsimp[y] at j;dsimp[X];push Not at j;obtain⟨i,q2⟩:=j;have O:∀ R∈(q.H.erase R1).erase R2,¬(({u,v}:FN n)⊆R):=λ R N=>i R (hH'_eq.symm▸N);have F:g⊆q.V\c:=htips_eq▸l1 huV hvV;have B:#g=2:=by{rw[htips_eq,c5 huv]};have q5:#((q.V\c)\g)+4=#q.V:=by{have h1:=a6 hcV;have h2:=a6 F;rw[c5 W] at h1;rw[B] at h2;omega};have w4:=H6 (k:=q.multExp) q2 q0;refine⟨⟨λ s=>?_,λ _=>⟨by change 2*(q.shift+2)+#((q.V\c)\g)<=n;omega,?_,?_,?_,q3,o⟩⟩,λ _=>oR (oL (by change #((q.V\c)\g)+2<=#q.V;omega))⟩;{rw[l s,iN w,d];exact H5 w4 (λ t=>by rw[Y1 q.V q.H q.vw q.ew T R1 R2 c a b u v hR1 hR2 rfl hcV hR1_eq hR2_eq W huv hau hbu hav hbv huV hvV hno_ab D O t,<-hH'_eq,<-htips_eq])};{intro f hf;obtain⟨R,N,rfl⟩:=gP hf;have C:=(fP N).1;have A:=(dP C).1;have q4:=a7 R g;rw[(T R A).1,(fP N).2] at q4;exact⟨by change #(R\g)=2;omega,sdiff_subset_sdiff (sR ((T R A).2) (hno_ab R (hH'_eq▸C))) Subset.rfl⟩};{intro R N;have C:=(fP N).1;have A:=(dP C).1;exact⟨(T R A).1,sR (sR ((T R A).2) (hno_ab R (hH'_eq▸C))) ((fP N).2)⟩};{intro x;have q6:H'.filter (λ R=>Disjoint R g)⊆q.H:=(a3 _ H').trans a4;exact(cL (a2 _ q6)).trans (G x)}}
def z9 {n:ℕ}(orig:ℕ->ℕ)(ok:FN n->Bool)(st:RS n):Prop:=(∀ s,orig s=if st.unsat then 0 else if s<st.shift then 0 else 2^st.multExp*z1 st.V ∅ st.H st.vw st.ew (s-st.shift))/\(st.unsat=false->2*st.shift+#st.V<=n/\(E3 st.V st.H)/\(∀ x,#(I0 st.H x)<=2)/\(∀ x,st.vw x=1)/\(∀ R∈st.H,∀ e,e⊆R->st.ew e=if ok e then 1 else 0)/\(∀ R1∈st.H,∀ R2∈st.H,R1≠R2->#(R1∩R2)=2->st.ew (R1∩R2)=1)/\∃ pairSw:FN n->ℕ,(∀ x∈st.V,(st.V.filter (λ y=>y≠x)).sum (λ y=>pairSw {x,y})+#(I0 st.H x)<=2)/\(∀ x∈st.V,∀ y∈st.V,x≠y->st.ew {x,y}<=1+2*pairSw {x,y}))
lemma H4 {n:ℕ}{H:GN n}{R1 R2:FN n}{a b:Fin n}(hdeg2:l8 H)(h1:R1∈H)(h2:R2∈H)(hne:R1≠R2)(hab_eq:R1∩R2={a,b}):#(H.filter (λ R=>a∈R/\b∈R))=2:=by{have ha:a∈R1∩R2:=hab_eq▸iS a {b};have hb:b∈R1∩R2:=hab_eq▸iM (sS b);have m1:R1∈H.filter (λ R=>a∈R/\b∈R):=fR h1 ⟨(nP ha).1,(nP hb).1⟩;have m2:R2∈H.filter (λ R=>a∈R/\b∈R):=fR h2 ⟨(nP ha).2,(nP hb).2⟩;have hge:=cL (l1 m1 m2);rw[c5 hne] at hge;have hle:#(H.filter (λ R=>a∈R/\b∈R))<=#(I0 H a):=cL (λ R hR=>fR ((fP hR).1) ((fP hR).2.1));have:=hdeg2 a;omega}
lemma V1 {n:ℕ}(t:ℕ->ℕ)(ok:FN n->Bool)(m:RS n)(d:z8 t ok m)(k:m.unsat=false->m.F2=∅/\twinCore m.H (λ p=>decide (m.ew {p.1,p.2}=0))=none):z9 t ok m:=by{refine⟨λ s=>?_,λ r=>?_⟩;{rw[d.1 s];by_cases E:m.unsat=true;{simp[E]};{rw[(k (bF E)).1]}};{obtain⟨c,_,F,j,i,g⟩:=d.2 r;have u:=(k r).2;refine⟨c,F,j,i,λ R _ e _=>g e,?_,⟨λ _=>0,λ x _=>by simpa using j x,λ x _ y _ _=>by rw[g];split_ifs<;>omega⟩⟩;intro G h1 J h2 w A;obtain⟨a,b,B,l⟩:=c2.mp A;have q:=H4 j h1 h2 w l;have v:m.ew {a,b}≠0:=by{intro h0;rcases l0 B with C|D;{exact(fN.mp u (a,b) ((z6 (a,b)).mpr C)) (by simp[q,h0])};{have o:#(m.H.filter (λ R=>b∈R/\a∈R))=2:=by{convert q using 2;ext R;simp[and_comm]};have z:m.ew {b,a}=0:=by{rwa[d7]};exact(fN.mp u (b,a) ((z6 (b,a)).mpr D)) (by simp[o,z])}};rw[l];have h:=g {a,b};rw[h] at v ⊢;cases hok:ok {a,b}<;>simp_all}}
set_option maxHeartbeats 800000 in
lemma V2 {n:ℕ}(I:ℕ->ℕ)(ok:FN n->Bool)(g:RS n)(w2:z9 I ok g):z9 I ok (phase2Step g)/\(g.unsat=false->(phase2Step g).V.card+2<=#g.V\/(phase2Step g=g/\twinCore g.H (λ _=>true)=none)):=by
 obtain⟨w,q7⟩:=w2;unfold phase2Step;by_cases D:g.unsat=true;{simp only[D,↓reduceIte];exact⟨⟨w,q7⟩,λ h=>ab h.symm r3⟩}
 . have A:=bF D
   simp only[A,r2,↓reduceIte];obtain⟨j6,hH,L,k4,M,q1,q,i,z⟩:=q7 A
   cases htc:twinCore g.H (λ _=>true)with
   | none=>exact⟨⟨w,q7⟩,λ _=>oR ⟨rfl,rfl⟩⟩
   | some p=>
    obtain⟨a,b⟩:=p;obtain⟨Y,B,_⟩:=Y7 htc;have O:a≠b:=nL Y;obtain⟨R1,R2,hR1,hR2,hRne,htw_eq,hH'_eq,hcV,hR1_eq,hR2_eq,htips_eq,huv,hau,hbu,hav,hbv,huV,hvV,hno_ab⟩:=Y8 g.V g.H hH L a b O B;set c:FN n:={a,b};set tw:=g.H.filter (λ R=>a∈R/\b∈R);set C:=g.H\tw;set E:=B0 tw\c;set u:=(firstVert E).getD a;set v:=(firstVert (E.erase u)).getD b;set k:=g.ew {a,u}*g.ew {b,v}+g.ew {a,v}*g.ew {b,u};have l:R1∩R2=c:=by{rw[hR1_eq,hR2_eq];ext x;simp only[c,mN,mI,mS];constructor;{rintro⟨j1,j2⟩;rcases j1 with h1|h1|h1<;>rcases j2 with h2|h2|h2<;>simp_all};{rintro(h|h)<;>simp[h]}};have q2:g.ew c=1:=by{rw[<-l];exact q1 R1 hR1 R2 hR2 hRne (by rw[l,c5 O])};have Q:k<=2:=by{have S:∀ R∈g.H,∀ x y,x∈R->y∈R->g.ew {x,y}<=1:=λ R hR x y hx hy=>by{rw[M R hR _ (l1 hx hy)];split_ifs<;>decide};have j7:=mL (S R1 hR1 a u (by rw[hR1_eq];simp) (by rw[hR1_eq];simp)) (S R2 hR2 b v (by rw[hR2_eq];simp) (by rw[hR2_eq];simp));have j8:=mL (S R2 hR2 a v (by rw[hR2_eq];simp) (by rw[hR2_eq];simp)) (S R1 hR1 b u (by rw[hR1_eq];simp) (by rw[hR1_eq];simp));omega};have q8:#(g.V\c)+2=#g.V:=by{have:=a6 hcV;rw[c5 O] at this;omega};set m:FN n->ℕ:=λ e=>if (∀ R∈C,¬(({u,v}:FN n)⊆R))/\e={u,v} then g.ew {u,v}+k else g.ew e;refine⟨⟨λ s=>?_,λ _=>⟨by dsimp[c] at *;omega,?_,?_,k4,?_,?_,?_⟩⟩,λ _=>oL (by dsimp[c] at *;omega)⟩
    . rw[w s,iN D];dsimp
      exact H5 (mul_one _) (λ t=>by
       rw[X5 g.V g.H g.vw g.ew hH R1 R2 c a b u v hR1 hR2 rfl hcV hR1_eq hR2_eq O huv hau hbu hav hbv huV hvV hno_ab q2 t,<-hH'_eq];split_ifs;{rfl}
       . rw[one_mul];congr 1;funext e;dsimp[c,tw,C,E,u,v,k];split_ifs<;>rfl)
    {intro R d;exact⟨(hH R (dP d).1).1,sR ((hH R (dP d).1).2) (hno_ab R (hH'_eq▸d))⟩};{intro x;exact(cL (a2 _ a4)).trans (L x)};{intro R d e w7;have r:¬((∀ N∈C,¬(({u,v}:FN n)⊆N))/\e={u,v}):=by{rintro⟨J,rfl⟩;exact J R d w7};dsimp;change m e=if ok e then 1 else 0;simp only[m,r,↓reduceIte];exact M R (dP d).1 e w7};{intro S1 w8 S2 j4 w9 j5;have r:¬((∀ N∈C,¬(({u,v}:FN n)⊆N))/\S1∩S2={u,v}):=by{rintro⟨J,X⟩;exact J S1 w8 (X▸i3)};dsimp;change m (S1∩S2)=1;simp only[m,r,↓reduceIte];exact q1 S1 (dP w8).1 S2 (dP j4).1 w9 j5};{have P:∀ x∈g.V\c,((g.V\c).filter (λ y=>y≠x)).sum (λ y=>q {x,y})+#(I0 C x)<=2:=λ x hx=>by{have h1:=s4 (f:=λ y=>q {x,y}) (a2 (λ y=>y≠x) (a4:g.V\c⊆g.V));have h2:#(I0 C x)<=#(I0 g.H x):=cL (a2 _ a4);have q3:=i x (dP hx).1;omega};by_cases o:∀ R∈C,¬(({u,v}:FN n)⊆R);{refine⟨λ e=>if e={u,v} then q e+1 else q e,λ x hx=>?_,λ x hx y hy hxy=>?_⟩;{dsimp at hx ⊢;change x∈g.V\c at hx;have T:=(dP hx).1;have k9:(g.V\c).filter (λ y=>y≠x)⊆g.V.filter (λ y=>y≠x):=a2 _ a4;set U:FN n->ℕ:=λ e=>if e={u,v} then q e+1 else q e;have F:∀(j b':Fin n) (N:FN n),j∈g.V->j≠b'->b'∈g.V\c->({j,b'}:FN n)={u,v}->N∈g.H->N∈tw->j∈N->((g.V\c).filter (λ y=>y≠j)).sum (λ y=>U {j,y})+#(I0 C j)<=2:=by{intro j b' N k0 q0 k1 K k2 q5 q6;set Sx:=(g.V\c).filter (λ y=>y≠j);have k6:Sx.sum (λ y=>U {j,y})=Sx.sum (λ y=>q {j,y})+Sx.sum (λ y=>if ({j,y}:FN n)={u,v} then 1 else 0):=by{rw[<-s6];exact sC rfl (λ y _=>by dsimp[U];split_ifs<;>ring)};have h1:Sx.sum (λ y=>q {j,y})<=(g.V.filter (λ y=>y≠j)).sum (λ y=>q {j,y}):=s4 (a2 (λ y=>y≠j) (a4:g.V\c⊆g.V));have h2:Sx.sum (λ y=>if ({j,y}:FN n)={u,v} then 1 else 0)<=1:=by{have W:b'∈Sx:=fR k1 q0.symm;rw[sum_eq_single b'];{rw[K];simp};{intro y _ k3;have j0:({j,y}:FN n)≠{u,v}:=λ h=>h9 q0 k3.symm (K.trans h.symm);simp[j0]};{exact ab W}};have q4:#(I0 C j)+1<=#(I0 g.H j):=by{have w3:insert N (I0 C j)⊆I0 g.H j:=λ R hR=>by{rcases iP hR with rfl|hR;{exact fR k2 q6};{exact fR ((dP (fP hR).1).1) ((fP hR).2)}};have r:N∉I0 C j:=λ h=>(dP (fP h).1).2 q5;have w4:=cL w3;rwa[d3 r] at w4};have q3:=i j k0;omega};by_cases w5:x=u;{rw[w5] at T ⊢;exact F u v R1 T huv hvV rfl hR1 (htw_eq▸iS R1 {R2}) (by rw[hR1_eq];simp)};{by_cases w6:x=v;{rw[w6] at T ⊢;exact F v u R2 T huv.symm huV (d7 v u) hR2 (htw_eq▸iM (sS R2)) (by rw[hR2_eq];simp)};{have G:((g.V\c).filter (λ y=>y≠x)).sum (λ y=>U {x,y})=((g.V\c).filter (λ y=>y≠x)).sum (λ y=>q {x,y}):=sC rfl (λ y _=>iN (λ h=>(iP (h▸iS x {y})).elim w5 (λ h1=>w6 (sP h1))));change _+#(I0 C x)<=2;rw[G];exact P x hx}}};{have h0:=z x (dP hx).1 y (dP hy).1 hxy;dsimp;change m {x,y}<=_;dsimp[m];by_cases X:({x,y}:FN n)={u,v};{rw[X] at h0 ⊢;simp only[and_true,↓reduceIte];rw[ite_eq_left_iff.mpr (λ h=>ab o h)];omega};{simp only[X,and_false,↓reduceIte];exact h0}}};{refine⟨q,λ x hx=>?_,λ x hx y hy hxy=>?_⟩;{exact P x hx};{dsimp;change m {x,y}<=_;simp only[m,o,false_and,↓reduceIte];exact z x (dP hx).1 y (dP hy).1 hxy}}}
def z5 {n:ℕ}(orig:ℕ->ℕ)(ok:FN n->Bool)(st:RS n):Prop:=(∀ s,orig s=if st.unsat then 0 else if s<st.shift then 0 else 2^st.multExp*z1 st.V ∅ st.H st.vw st.ew (s-st.shift))/\(st.unsat=false->2*st.shift+#st.V<=n/\st.V.sum st.vw<=n/\(∀ x∈st.V,1<=st.vw x)/\(E3 st.V st.H)/\(∀ R1∈st.H,∀ R2∈st.H,R1≠R2->#(R1∩R2)<=1)/\(∀ x,#(I0 st.H x)<=2)/\(∀ x∈B0 st.H,st.vw x=1)/\(∀ R∈st.H,∀ e,e⊆R->st.ew e=if ok e then 1 else 0)/\(∀ x∈st.V,∀ y∈st.V,x≠y->st.ew {x,y}<=5*st.vw x*st.vw y))
lemma Z7 {n:ℕ}(orig:ℕ->ℕ)(ok:FN n->Bool)(h0:∀ s,orig s=0):z5 orig ok (uS n):=⟨λ s=>by simp[unsatState,h0 s],λ h=>by simp[unsatState] at h⟩
lemma V3 {n:ℕ}(c:ℕ->ℕ)(ok:FN n->Bool)(l:RS n)(d:z9 c ok l)(e:l.unsat=false->twinCore l.H (λ _=>true)=none):z5 c ok l:=by{refine⟨d.1,λ huf=>?_⟩;obtain⟨E,G,m,g,i,_,j,r,t⟩:=d.2 huf;have s:=e huf;have w:∀ p∈l.H,∀ u∈l.H,p≠u->#(p∩u)<=1:=by{intro p h1 u h2 D;by_contra O;have M:#(p∩u)<=3:=(cL i3).trans (lE (G p h1).1);have N:#(p∩u)≠3:=λ h3=>by{have A:p∩u=p:=e0 i3 (by rw[h3,(G p h1).1]);have B:p∩u=u:=e0 i4 (by rw[h3,(G u h2).1]);exact D (A.symm.trans B)};have J:#(p∩u)=2:=by{omega};obtain⟨a,b,K,v⟩:=c2.mp J;have q:=H4 m h1 h2 D v;rcases l0 K with L|F;{exact fN.mp s (a,b) ((z6 (a,b)).mpr L) (by simp[q])};{have o:#(l.H.filter (λ R=>b∈R/\a∈R))=2:=by{convert q using 2;ext R;simp[and_comm]};exact fN.mp s (b,a) ((z6 (b,a)).mpr F) (by simp[o])}};have k:l.V.sum l.vw<=n:=by{have Q:l.V.sum l.vw=#l.V:=by{rw[sC rfl (λ x _=>g x)];simp};omega};refine⟨E,k,λ x _=>by rw[g x],G,w,m,λ x _=>g x,i,λ x hx y hy hxy=>?_⟩;have C:j {x,y}<=2:=by{have h:y∈l.V.filter (λ z=>z≠x):=fR hy hxy.symm;have h1:=s3 (f:=λ z=>j {x,z}) (λ _ _=>nZ _) h;have h2:=r x hx;omega};have S:=t x hx y hy hxy;rw[g x,g y];omega}
lemma V4 {n:ℕ}(i:ℕ->ℕ)(ok:FN n->Bool)(g:RS n)(f8:z5 i ok g):z5 i ok (phase3Step ok g)/\(g.unsat=false->(phase3Step ok g).unsat=true\/(phase3Step ok g).H.card+1<=#g.H\/(phase3Step ok g=g/\g.H=∅)):=by
 obtain⟨B,f5⟩:=f8;unfold phase3Step;by_cases Q:g.unsat=true;{simp only[Q,↓reduceIte];exact⟨⟨B,f5⟩,λ h=>ab h.symm r3⟩}
 . have q6:=bF Q
   simp only[q6,r2,↓reduceIte];obtain⟨b8,w7,q0,hH,q9,L,N,O,w8⟩:=f5 q6
   cases hfv:firstVert (B0 g.H)with
   | none=>
    have k3:g.H=∅:=by{by_contra c;obtain⟨R,g7⟩:=n4.mpr c;obtain⟨x,F⟩:=cP (by rw[(hH R g7).1];decide);have f9:x∈B0 g.H:=bR R g7 F;obtain⟨v,hv,_⟩:=Z5 ⟨x,f9⟩;rw[hfv] at hv;exact ab hv (by simp)};exact⟨⟨B,f5⟩,λ _=>oR (oR ⟨rfl,k3⟩)⟩
   | some v=>
    have j8:v∈B0 g.H:=Y5 hfv;obtain⟨q5,q,j,P,b1⟩:=W8 g.H (λ R p=>(hH R p).1) L v j8;set C:=compOf g.H v;set o:=B0 C;have l:o⊆g.V:=λ x J=>by{obtain⟨R,j4,F⟩:=bP J;exact(hH R (q j4)).2 F}
    have m:∀ M,z3 g.V M->(E2 C M)->
     let MC:=M.filter (λ e=>∃ R∈C,e⊆R);
     #MC=#C/\B0 MC⊆o/\#(B0 MC)=2*#C:=
     λ M hMm hhit=>z7 g.V C (λ R p=>(hH R (q p)).1)
      (λ R1 h1 R2 h2 c=>q9 R1 (q h1) R2 (q h2) c) M hMm hhit
    have w3:l7 C:=λ R1 h1 R2 h2 c=>q9 R1 (q h1) R2 (q h2) c;have S:∀ R∈g.H\C,R⊆g.V\o:=λ R p=>sR ((hH R (dP p).1).2) (disjoint_right.mpr (λ x hxVC F=>by{obtain⟨T,w9,k0⟩:=bP hxVC;exact lP (j T w9 R p) k0 F}));have U:#(g.H\C)+1<=#g.H:=by{have b9:=a6 q;have b7:=q5.card_pos;omega};dsimp;have w:(∀ s,¬s<g.shift->z1 g.V ∅ g.H g.vw g.ew (s-g.shift)=0)->z5 i ok (uS n)/\(True->(uS n).unsat=true\/(uS n).H.card+1<=#g.H\/(uS n=g/\g.H=∅)):=λ hz=>⟨Z7 i ok (λ s=>by rw[B s,iN Q];split_ifs with hs;rfl;rw[hz s hs,mul_zero]),λ _=>oL rfl⟩;by_cases g0:#o<2*#C
    ·
     have W:=g0;dsimp[o,C] at W;rw[ip W];refine w (λ s _=>?_);unfold z1;apply s2;intro M hM;rw[vM] at hM;have h:=m M hM.1 (λ R p=>hM.2.2.2 R (q p));have p0:=cL h.2.1;omega
    . have W:=g0;dsimp[o,C] at W;rw[iN W]
      by_cases w4:#o=2*#C;{have X:=w4;dsimp[o,C] at X;rw[ip X];have k4:l8 C:=λ x=>(cL (a2 _ q)).trans (L x);have Y:=W6 C ok g.ew q5 (λ R p=>(hH R (q p)).1) w3 k4 P w4 (λ R p e he=>O R (q p) e he);set D:=(lS ok)^[#C] (C,true);set D1:=(B0 D.1).filter (λ x=>#(I0 D.1 x)=1);set r0:=(firstVert D1).getD v;set R0:=B0 (I0 D.1 r0);set G:=if D.2 then coreWays D.1 ok R0 else 0;have k5:D1.Nonempty:=by{have h1:=Z0 D.1 Y.1.2.1;have h2:=Z4 D.1 Y.1.2.2.1;dsimp at h2;have j9:#D1=#D.1:=by{dsimp[D1];have:=Y.1.2.2.2;omega};exact cP (by rw[j9];exact Y.1.1.card_pos)};have k6:r0∈D1:=Z1 k5 v;have k7:=(fP k6).2;obtain⟨g8,q7⟩:=e1 k7;have k8:R0=g8:=by{simp only[R0,q7,bO]};have k9:R0∈D.1:=by{rw[k8];exact(fP (q7▸sS g8)).1};obtain⟨q8,g9⟩:=Y.2 R0 k9;have q1:G<=2:=by{dsimp[G];split_ifs<;>omega};by_cases j0:G=0;{change z5 i ok (if G=0 then uS n else _)/\_;simp only[j0,↓reduceIte];refine w (λ s _=>?_);rw[Y2 g.V g.H C g.vw g.ew q j l m w4 (s-g.shift),q8];change (if s-g.shift<#C then 0 else G*_)=0;rw[j0];simp};{change z5 i ok (if G=0 then uS n else _)/\_;simp only[j0,↓reduceIte];have g3:=H6 (k:=g.multExp) j0 q1;have w0:#(g.V\o)+2*#C=#g.V:=by{have:=a6 l;omega};have f0:(g.V\o).sum g.vw<=n:=(s4 (f:=g.vw) a4).trans w7;refine⟨⟨λ s=>?_,λ _=>⟨by dsimp[o,C] at *;omega,f0,λ x J=>q0 x (dP J).1,?_,λ R1 h1 R2 h2 c=>q9 R1 (dP h1).1 R2 (dP h2).1 c,λ x=>(cL (a2 _ a4)).trans (L x),λ x J=>N x (bS a4 J),λ R p e he=>O R (dP p).1 e he,λ x J y hy f4=>w8 x (dP J).1 y (dP hy).1 f4⟩⟩,λ _=>oR (oL U)⟩;{rw[B s,iN Q];exact H5 g3 (λ t=>by rw[Y2 g.V g.H C g.vw g.ew q j l m w4 t,q8])};{exact λ R p=>⟨(hH R (dP p).1).1,S R p⟩}}}
      ·
       have X:=w4;dsimp[o,C] at X;rw[iN X];have A:#o=2*#C+1:=by{omega};have j1:o.Nonempty:=by{obtain⟨R,j4⟩:=q5;obtain⟨x,F⟩:=cP (by rw[(hH R (q j4)).1];decide);exact⟨x,bR R j4 F⟩};set a:=(firstVert o).getD v;have q2:a∈o:=Z1 j1 v;set cu:Fin n->ℕ:=λ u=>if u∈o/\treeRootOK C ok u then 1 else 0;set b:Fin n->ℕ:=λ u=>((z4 o).filter (λ MC=>(E1 C MC)/\(E2 C MC)/\o\B0 MC={u})).sum (λ MC=>MC.prod g.ew);have K:∀ u∈o,b u=cu u:=λ u hu=>by{have h:=Y4 C ok g.ew u (λ R p=>(hH R (q p)).1) w3 A P hu (λ R p e he=>O R (q p) e he);have b3:b u=if treeRootOK C ok u then 1 else 0:=by{convert h};rw[b3];simp[cu,hu]};have r:∀ u∈o,g.vw u=1:=λ u hu=>N u (bS q hu);set a0:=o.sum cu;have j2:o.sum (λ u=>b u*g.vw u)=a0:=sC rfl (λ u hu=>by rw[K u hu,r u hu,mul_one]);have I:o.sum b=a0:=sC rfl K;by_cases q3:a0=0;{change z5 i ok (if a0=0 then uS n else _)/\_;simp only[q3,↓reduceIte];refine w (λ s _=>?_);rw[Y3 g.V g.H C g.vw g.ew q j l m A a q2 (s-g.shift)];split_ifs with p2;{rfl};{have j6:∀ u∈o,b u=0:=sum_eq_zero_iff.mp (I.trans q3);refine s2 (λ M hM=>?_);rw[vM] at hM;by_cases g4:a∈B0 M;{obtain⟨e,b0,k1⟩:=bP g4;simp only[id_eq] at k1;have b4:#(e.erase a)=1:=by{rw[d0 k1,(hM.1.1 e b0).1]};refine mul_eq_zero_of_right _ (d5 b0 ?_);simp only[k1,↓reduceIte,b4,↓reduceDIte];exact s2 (λ u hu=>mul_eq_zero_of_left (by convert j6 u hu) _)};{refine mul_eq_zero_of_left (d5 (dR (iS a _) g4) ?_) _;simp only[↓reduceIte];exact s2 (λ u hu=>mul_eq_zero_of_left (by convert j6 u hu) _)}}}
       . change z5 i ok (if a0=0 then uS n else _)/\_
         simp only[q3,↓reduceIte];have d:a∉g.V\o:=λ h=>(dP h).2 q2;have w0:#(insert a (g.V\o))+2*#C=#g.V:=by{rw[d3 d];have:=a6 l;omega};have w5:∀ u∈o,cu u<=1:=λ u _=>by{dsimp[cu];split_ifs<;>decide};have g5:=X8 g.V o a g.vw g.ew cu q2 l r w5 w8;have z:o.sum (λ u=>cu u*g.vw u)=a0:=sC rfl (λ u hu=>by rw[r u hu,mul_one]);have w6:(λ x=>if x=a then o.sum (λ u=>cu u*g.vw u) else g.vw x)=(λ x=>if x=a then a0 else g.vw x):=by{funext x;simp only[z]};have E:(λ x=>if x=a then o.sum (λ u=>b u*g.vw u) else g.vw x)=(λ x=>if x=a then a0 else g.vw x):=by{funext x;simp only[j2]};have f1:a0<=#o:=by{have h1:=g5.1;dsimp at h1;rwa[ip rfl,z] at h1};have w1:(insert a (g.V\o)).sum (λ x=>if x=a then a0 else g.vw x)<=n:=by{rw[sum_insert d];simp only[↓reduceIte];have j3:(g.V\o).sum (λ x=>if x=a then a0 else g.vw x)=(g.V\o).sum g.vw:=sC rfl (λ x J=>by{have c:x≠a:=λ h=>(dP J).2 (h▸q2);simp[c]});rw[j3];have f6:g.V.sum g.vw=(g.V\o).sum g.vw+o.sum g.vw:=by{rw[<-sum_union sdiff_disjoint,t8 l]};have g6:o.sum g.vw=#o:=by{rw[sC rfl r];simp};omega};refine⟨⟨λ s=>?_,λ _=>⟨by dsimp[a,o,C] at *;omega,w1,?_,?_,λ R1 h1 R2 h2 c=>q9 R1 (dP h1).1 R2 (dP h2).1 c,λ x=>(cL (a2 _ a4)).trans (L x),?_,?_,?_⟩⟩,λ _=>oR (oL U)⟩
         . rw[B s,iN Q]
           exact H5 (mul_one _) (λ t=>by
            rw[Y3 g.V g.H C g.vw g.ew q j l m A a q2 t];split_ifs;{rfl};{rw[one_mul];dsimp;rw[<-E,X0];have f2:∀ vw1 vw2 ew1 ew2,vw1=vw2->ew1=ew2->z1 (insert a (g.V\o)) ∅ (g.H\C) vw1 ew1 (t-#C)=z1 (insert a (g.V\o)) ∅ (g.H\C) vw2 ew2 (t-#C):=λ _ _ _ _ h1 h2=>h1▸h2▸rfl;apply f2;{funext x;by_cases J:x=a;{rw[ip J,ip J];exact sC rfl (λ u _=>r9 (·*g.vw u) (sC (by ext MC;simp[o]) (λ _ _=>rfl)))};{rw[iN J,iN J]}};{funext e;split_ifs with hv h1;{exact sC rfl (λ u hu=>by rw[<-K u hu];exact r9 (·*g.ew _) (sC (by ext MC;simp[o]) (λ _ _=>rfl)))};{rfl};{rfl}}})
         {intro x J;by_cases f3:x=a;{simp[f3];omega};{simp only[f3,↓reduceIte];exact q0 x (dP ((iP J).resolve_left f3)).1}};{exact λ R p=>⟨(hH R (dP p).1).1,(S R p).trans (subset_insert _ _)⟩};{intro x J;obtain⟨R,p,F⟩:=bP J;have c:x≠a:=λ h=>by{obtain⟨T,w9,k0⟩:=bP q2;exact lP (j T w9 R p) k0 (h▸F)};dsimp;rw[iN c];exact N x (bR R ((dP p).1) F)};{intro R p e he;have q4:a∉e:=λ h=>by{obtain⟨T,w9,k0⟩:=bP q2;exact lP (j T w9 R p) k0 (he h)};simp only[treeEw,q4,↓reduceIte];exact O R (dP p).1 e he};{intro x J y hy f4;have h:=g5.2 x J y hy f4;rw[w6] at h;rw[X0];exact h}
lemma Z8 {n:ℕ}(g:RS n->RS n)(Inv Done:RS n->Prop)(m:RS n->ℕ)(d:ℕ)(j:RS n)(p:Inv j)(h0:j.unsat=false->m j<=n)(c:∀ q,q.unsat=true->(g q).unsat=true)(x:∀ q,Inv q->q.unsat=false->Done q->g q=q)(r:∀ q,Inv q->Inv (g q)/\(q.unsat=false->(g q).unsat=true\/m (g q)+d<=m q\/(g q=q/\Done q)))(e:∀ q,q.unsat=false->m q+d*n<=n->Done q) :
 let q:=g^[n] j
 Inv q/\(q.unsat=false->Done q):=by
 have t:∀ k:ℕ,let q:=g^[k] j;Inv q/\(q.unsat=true\/m q+d*k<=n\/Done q):=by
  intro k;induction k with
  | zero=>
   simp only[Function.iterate_zero,id_eq,mul_zero,add_zero];refine⟨p,?_⟩;by_cases f:j.unsat=true;exact oL f;exact oR (oL (h0 (bF f)))
  | succ k ih=>
   rw[r7];set q:=g^[k] j;obtain⟨o,l⟩:=ih;obtain⟨u,z⟩:=r q o;refine⟨u,?_⟩;by_cases f:q.unsat=true;exact oL (c q f);have y:=bF f;rcases z y with v|i|⟨s,b⟩;{exact oL v};{rcases l with v|h|b;{exact ab v f};{exact oR (oL (by rw[Nat.mul_succ];omega))};{exact oR (oR (by rw[x q o y b];exact b))}};{exact oR (oR (by rw[s];exact b))}
 obtain⟨o,l⟩:=t n;refine⟨o,λ y=>?_⟩;rcases l with f|h|b;{rw[y] at f;exact ab f r3};{exact e _ y h};{exact b}
theorem compileGraph_spec (n:ℕ)(hn:2<=n)(pos:List (FN n))(neg:List (FN n×FN n))(hpos3:∀ R∈pos,#R<=3)(hdeg:∀ i:Fin n,#(pos.toFinset.filter (λ R=>#R=3/\i∈R))<=2) :
 let c:=compileGraph n pos neg
 c.k<=n/\c.shift<=n / 2/\(∀ i,1<=c.a i/\c.a i<=n)/\(∀ i,c.w i i=0)/\(∀ i j,c.w i j=c.w j i/\c.w i j<=5*c.a i*c.a j)/\
 let cells:=(L0 c.k).flatMap (λ i=>(L0 c.k).map (λ j=>(i,j)));let edges:=cells.toFinset.filter (λ z=>z.1<z.2);let verts:=λ z:Fin c.k×Fin c.k=>({z.1,z.2}:F0 (Fin c.k));let good:=edges.powerset.filter (λ Q=>∀ g∈Q,∀ h∈Q,g≠h->Disjoint (verts g) (verts h))
 ∀ s:ℕ,histM n pos neg s=if s<c.shift then 0 else
  c.mult*(good.filter (λ Q=>#Q=s-c.shift)).sum (λ Q=>((univ\Q.biUnion verts).prod c.a)*Q.prod (λ z=>c.w z.1 z.2)):=by
 set d:=histM n pos neg;set ok:=ok0 neg;have h0:=W9 n pos neg hpos3 hdeg
 obtain⟨h1,u⟩:=Z8 phase1Step (z8 d ok) (λ st=>st.F2=∅/\twinCore st.H (λ p=>decide (st.ew {p.1,p.2}=0))=none) (λ st=>#st.V) 2 (initState n pos neg) h0 (λ o=>by have:=(h0.2 o).1;omega) (λ st hu=>by simp[phase1Step,hu]) (λ st hi o ⟨hF2,htc⟩=>by
  have M:=(Y6 (λ e he=>((hi.2 o).2.1 e he).1)).mpr hF2;simp[phase1Step,o,M,htc])
  (V0 d ok)
  (λ _ _ h=>by omega)
 have G:=V1 d ok _ h1 u;obtain⟨h2,v⟩:=Z8 phase2Step (z9 d ok) (λ st=>twinCore st.H (λ _=>true)=none) (λ st=>#st.V) 2 _ G (λ o=>by have:=(G.2 o).1;omega) (λ st hu=>by simp[phase2Step,hu]) (λ st _ o htc=>by simp[phase2Step,o,htc]) (λ st hi=>let ⟨h',U⟩:=V2 d ok st hi;⟨h',λ o=>oR (U o)⟩) (λ _ _ h=>by omega);have J:=V3 d ok _ h2 v
 obtain⟨S,A⟩:=Z8 (phase3Step ok) (z5 d ok) (λ st=>st.H=∅) (λ st=>#st.H) 1 _ J (λ o=>by obtain⟨_,_,_,W,_,X,_,_,_⟩:=J.2 o;exact Y9 _ (λ R hR=>(W R hR).1) X) (λ st hu=>by simp[phase3Step,hu]) (λ st _ o he=>by
  have N:firstVert (B0 st.H)=none:=by{rw[he];unfold firstVert;exact fN.mpr (λ _ _=>by simp)};simp[phase3Step,o,N])
  (V4 d ok)
  (λ _ _ h=>c0.mp (by omega))
 set l:=(phase3Step (ok0 neg))^[n] (phase2Step^[n] (phase1Step^[n] (initState n pos neg)));dsimp;by_cases r:l.unsat=true
 . have y:compileGraph n pos neg =
    {k:=0,shift:=0,unsat:=true,multExp:=0,a:=eZ,w:=λ i=>eZ i}:=by
    unfold compileGraph;change (if l.unsat=true then _ else _)=_;simp[r]
   rw[y];refine⟨nZ n,nZ _,λ i=>eZ i,λ i=>eZ i,λ i=>eZ i,λ s=>?_⟩;rw[S.1 s];simp[r,Compiled.mult]
 . have o:=bF r
   have D:l.H=∅:=A o;obtain⟨T,B,C,_,_,_,_,_,L⟩:=S.2 o;set q:=(L0 n).filter (λ i=>decide (i∈l.V));have y:compileGraph n pos neg=Compiled.mk q.length l.shift false l.multExp (λ i=>l.vw (q.get i)) (λ i j=>if i=j then 0 else l.ew {q.get i,q.get j}):=by{unfold compileGraph;dsimp;rw[iN r]};rw[y];dsimp;have E:q.Nodup:=(List.nodup_finRange n).filter _;have t:∀ x:Fin n,x∈q↔x∈l.V:=λ x=>by simp[q]
   let F:Fin q.length ↪ Fin n:=
    ⟨λ i=>q.get i,λ i j h=>E.get_inj_iff.mp h⟩
   have K:univ.map F=l.V:=by{ext x;simp only[mem_map,mem_univ,true_and,F];rw[<-t x,List.mem_iff_get];rfl};have O:q.length=#l.V:=by{have:=r9 Finset.card K;simpa using this};have b:∀ i:Fin q.length,q.get i∈l.V:=λ i=>(t _).mp (List.get_mem q i);refine⟨by omega,by omega,λ i=>⟨C _ (b i),?_⟩,λ i=>by simp,λ i j=>⟨?_,?_⟩,λ s=>?_⟩;{exact(s3 (f:=l.vw) (λ _ _=>nZ _) (b i)).trans B};{by_cases m:i=j;{subst m;simp};{simp[m,Ne.symm m,d7]}};{by_cases m:i=j;{subst m;simp};{simp only[m,↓reduceIte];exact L (q.get i) (b i) (q.get j) (b j) (λ h=>m (F.injective h))}};{rw[S.1 s];simp only[o,r2,↓reduceIte,Compiled.mult,D];split_ifs with U;{rfl};{congr 1;exact X6 l.V l.vw l.ew q.length F K (s-l.shift)}}
end CompileDriver
end P2
open P2 (FN GN Compiled RedState allPairs compOf compileGraph compileGraph_spec coreWays deg1 firstPair firstVert histM initState leafPeelStep ok0 peelStep phase1Step phase2Step phase3Step reachStep treeEw treeRootOK twinCore unsatState z0)
abbrev z57:=@P2.z4
abbrev z58:=@P2.z3
lemma z47 {n:ℕ} (_:2<=n) (l:ℕ->ℕ) (ok:FN n->Bool) (b:RedState n) (d:P2.z8 l ok b):P2.z8 l ok (phase1Step^[n] b)/\((phase1Step^[n] b).unsat=false->(phase1Step^[n] b).F2=∅/\twinCore (phase1Step^[n] b).H (λ p=>decide ((phase1Step^[n] b).ew {p.1,p.2}=0))=none):=P2.Z8 phase1Step (P2.z8 l ok) (λ s=>s.F2=∅/\twinCore s.H (λ p=>decide (s.ew {p.1,p.2}=0))=none) (λ s=>s.V.card) 2 b d (λ o=>by have:=(d.2 o).1;omega) (λ s u=>by simp[phase1Step,u]) (λ s i o ⟨F,t⟩=>by have L:=(P2.Y6 (λ e h=>((i.2 o).2.1 e h).1)).mpr F;simp[phase1Step,o,L,t]) (P2.V0 l ok) (λ _ _ h=>by omega)
lemma z50 {n:ℕ} (_:2<=n) (l:ℕ->ℕ) (ok:FN n->Bool) (b:RedState n) (d:P2.z9 l ok b):P2.z9 l ok (phase2Step^[n] b)/\((phase2Step^[n] b).unsat=false->twinCore (phase2Step^[n] b).H (λ _=>true)=none):=P2.Z8 phase2Step (P2.z9 l ok) (λ s=>twinCore s.H (λ _=>true)=none) (λ s=>s.V.card) 2 b d (λ o=>by have:=(d.2 o).1;omega) (λ s u=>by simp[phase2Step,u]) (λ s _ o t=>by simp[phase2Step,o,t]) (λ q h=>let ⟨a,b⟩:=P2.V2 l ok q h;⟨a,λ u=>Or.inr (b u)⟩) (λ _ _ h=>by omega)
lemma z53 {n:ℕ} (C:GN n) (h3:∀ R∈C,R.card=3) (hd:∀ x,(C.filter (λ T=>x∈T)).card<=2) (he:(C.biUnion id).card=2*C.card):((C.biUnion id).filter (λ x=>(C.filter (λ T=>x∈T)).card=1)).card=C.card:=by have a:=P2.Z0 C h3;have b:=P2.Z4 C hd;dsimp[P2.B0,P2.I0] at a b;omega
namespace Circuits
section
open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open Function (Involutive)
open Equiv (Perm)
open List (ofFn)
open Fin (addCases)
private abbrev Bs:=List Bool
private abbrev Fs (n:ℕ):=Finset (Fin n)
private abbrev Bv (n:ℕ):=Fin n->Bool
private abbrev Bf (n:ℕ):=Bv n->Bool
alias Y0:=mem_union_left
alias Y1:=mem_union_right
alias Y2:=disjoint_left
alias Y4:=mem_erase
alias Y5:=mem_insert
alias Y6:=mem_singleton
alias Y8:=mem_univ
alias Y9:=mem_image
alias Ya:=mem_union
alias Yb:=mem_singleton_self
alias Ye:=subset_union_left
alias Yf:=List.getD_eq_default
alias Yh:=List.ofFn_fin_append
alias Yj:=Fin.append_left
alias Yk:=Fin.append_right
alias Yl:=Bool.or_eq_false_iff
alias Ym:=Bool.and_eq_true
alias Yn:=Bool.or_eq_true
alias Yo:=Bool.eq_iff_iff
alias Yp:=decide_eq_true_eq
alias Yq:=union_comm
alias Yr:=Bool.and_comm
alias Ys:=Bool.or_comm
alias Yt:=List.mem_cons_self
alias Yu:=List.mem_cons_of_mem
alias Yv:=List.length_append
alias Yw:=List.length_singleton
def a3 (gs:List Gate) (w:Bs):Bs:=gs.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i false)]) w
lemma c0 (gs gs':List Gate) (w:Bs):a3 (gs++gs') w=a3 gs' (a3 gs w):=by simp[a3,List.foldl_append]
lemma c1 (gs:List Gate):∀ w:Bs,∃ t:Bs,a3 gs w=w++t/\t.length=gs.length:=by induction gs with| nil=>intro w;exact ⟨[],by simp[a3],rfl⟩| cons g gs ih=>intro w;obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map λ i=>w.getD i false)]);exact ⟨g.op.eval (g.inputs.map λ i=>w.getD i false)::t,by change a3 gs _=_;rw[ht];simp,by simp[hl]⟩
lemma c2 (gs:List Gate) (w:Bs):(a3 gs w).length=w.length+gs.length:=by obtain ⟨t,ht,hl⟩:=c1 gs w;rw[ht];simp[hl]
lemma c3 (gs:List Gate) (w:Bs) (i:ℕ) (h:i<w.length):(a3 gs w).getD i false=w.getD i false:=by obtain ⟨t,ht,_⟩:=c1 gs w;rw[ht,List.getD_append _ _ _ _ h]
lemma a8 {α:Type} (L:List α) (S d:α) (j:ℕ) (h:j≠L.length):(L++[S]).getD j d=L.getD j d:=by by_cases hj:j<L.length;{exact List.getD_append _ _ _ _ hj};{rw[Yf _ _ (by simp;omega),Yf _ _ (by omega)]}
lemma a7 {α:Type} (L:List α) (S d:α):(L++[S]).getD L.length d=S:=by simp
def c4 (g:Gate):List ℕ:=match g.op with| .not=>g.inputs.take 1| _=>g.inputs
lemma c5 (g:Gate):(c4 g).length<= g.inputs.length:=by cases h:g.op<;>simp[c4,h]
section NSec
variable {n:ℕ}
def a9 (L:List (Fs n)) (g:Gate):Fs n:=((c4 g).map λ a=>L.getD a ∅).foldr (·∪·) ∅
lemma c6 (L:List (Fs n)) (g:Gate) (i:Fin n):i∈a9 L g↔∃ a∈c4 g,i∈L.getD a ∅:=by unfold a9;generalize c4 g=l;induction l with| nil=>simp| cons _ _ ih=>simp only[List.map_cons,List.foldr_cons,Ya,List.mem_cons,exists_eq_or_imp,ih]
def c7 (gs:List Gate) (L:List (Fs n)):List (Fs n):=gs.foldl (λ L g=>L++[a9 L g]) L
def a6 (n:ℕ):List (Fs n):=ofFn λ i:Fin n=>{i}
def c8 (x y:Bv n) (L:List (Fs n)) (w w':Bs):Prop:=L.length=w.length/\w.length=w'.length/\∀ j:ℕ,(∀ i∈L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma c9 (g:Gate) (w w':Bs) (h:∀ a∈c4 g,w.getD a false=w'.getD a false):g.op.eval (g.inputs.map λ a=>w.getD a false)=g.op.eval (g.inputs.map λ a=>w'.getD a false):=by
 by_cases hn:g.op=.not
 . rw[hn];cases hi:g.inputs with
   | nil=>simp[GateOp.eval]
   | cons a l=>change (!w.getD a false)=!w'.getD a false;rw[h a (by simp[c4,hn,hi])]
 {rw[List.map_congr_left λ a ha=>h a (by cases ho:g.op<;>simp_all [c4])]}
lemma ca (x y:Bv n) (gs:List Gate):∀(L:List (Fs n)) (w w':Bs),c8 x y L w w'->c8 x y (c7 gs L) (a3 gs w) (a3 gs w'):=by induction gs with| nil=>exact λ _ _ _ h=>h| cons g gs ih=>intro L w w' ⟨h1,h2,h3⟩;refine ih (L++[a9 L g]) _ _ ⟨by simp[h1],by simp[h2],λ j hj=>?_⟩;by_cases h0:j=L.length;{subst h0;rw[a7] at hj;rw[h1,a7,h2,a7];exact c9 g w w' λ a ha=>h3 a λ i hi=>hj i ((c6 L g i).2 ⟨a,ha,hi⟩)};{rw[a8 _ _ _ _ h0] at hj;rw[a8 _ _ _ _ (by omega),a8 _ _ _ _ (by omega)];exact h3 j hj}
lemma cb (x y:Bv n):c8 x y (a6 n) (ofFn x) (ofFn y):=by refine ⟨by simp[a6],by simp,λ j hj=>?_⟩;by_cases h0:j<n;{simp[h0,hj ⟨j,h0⟩ (by simp[a6,h0])]};{rw[Yf _ _ (by simp;omega),Yf _ _ (by simp;omega)]}
lemma cc (L:List (Fs n)) (g:Gate) (W:Finset ℕ) (hW:L.length∈W):(W.biUnion λ j=>(L++[a9 L g]).getD j ∅)=((W.erase L.length∪(c4 g).toFinset).biUnion λ j=>L.getD j ∅):=by ext i;simp only[mem_biUnion,Ya,Y4,List.mem_toFinset];constructor;{rintro ⟨j,h2,h1⟩;by_cases h3:j=L.length;{subst h3;rw[a7] at h1;obtain ⟨a,ha,h0⟩:=(c6 L g i).1 h1;exact ⟨a,Or.inr ha,h0⟩};{rw[a8 _ _ _ _ h3] at h1;exact ⟨j,Or.inl ⟨h3,h2⟩,h1⟩}};{rintro ⟨j,⟨h4,h2⟩| hj,hi⟩;{exact ⟨j,h2,by rwa[a8 _ _ _ _ h4]⟩};{exact ⟨L.length,hW,by rw[a7];exact (c6 L g i).2 ⟨j,hj,hi⟩⟩}}
def cd (t:ℕ) (L:List (Fs n)):Prop:=∀ W:Finset ℕ,(W.biUnion λ j=>L.getD j ∅).card<= t+W.card
lemma ce:cd 0 (a6 n):=λ W=>by
 refine le_trans card_biUnion_le ?_;rw[zero_add,card_eq_sum_ones]
 refine sum_le_sum λ j _=>?_
 by_cases h0:j<n;{simp[a6,h0]};{rw[Yf _ _ (by simp[a6];omega)];simp}
lemma cf (t:ℕ) (L:List (Fs n)) (g:Gate) (hg:g.inputs.length<=2) (h:cd t L):cd (t+1) (L++[a9 L g]):=λ W=>by
 by_cases hW:L.length∈W
 . rw[cc L g W hW]
   have:=h (W.erase L.length∪(c4 g).toFinset)
   have:=card_union_le (W.erase L.length) (c4 g).toFinset
   have:=card_erase_add_one hW
   have:=le_trans (List.toFinset_card_le _) (le_trans (c5 g) hg)
   omega
 {rw[biUnion_congr rfl λ j hj=>a8 _ _ _ _ λ e=>hW (e▸hj)];have:=h W;omega}
lemma cg (gs:List Gate):∀(t:ℕ) (L:List (Fs n)),(∀ g∈gs,g.inputs.length<=2)->cd t L->cd (t+gs.length) (c7 gs L):=by induction gs with| nil=>exact λ _ _ _ h=>h| cons g gs ih=>intro t L h0 h;rw[List.length_cons,show t+(gs.length+1)=t+1+gs.length by omega];exact ih (t+1) (L++[a9 L g]) (λ g' hg'=>h0 g' (Yu _ hg')) (cf t L g (h0 g Yt) h)
lemma ch (C:Circuit) (n k w:Nat) (hk:k<= C.gates.length) (hw:w<n+k) (x:Bv n):(C.wires (ofFn x)).getD w false=(a3 (C.gates.take k) (ofFn x)).getD w false:=by
 change (a3 C.gates (ofFn x)).getD w false=_
 conv_lhs=>rw[<-List.take_append_drop k C.gates]
 rw[c0];exact c3 _ _ _ (by rw[c2];simpa[List.length_take,Nat.min_eq_left hk] using hw)
def RO (S:Fs n) (f:Bf n):Prop:=∀ Q:Fs n->(Bf n)->Prop,(∀ i:Fin n,Q {i} (λ x=>x i))->(∀ A B a b,Disjoint A B->Q A a->Q B b->Q (A∪B) (λ x=>a x&&b x)/\Q (A∪B) (λ x=>a x||b x))->Q S f
lemma ci (i:Fin n):RO {i} (λ x=>x i):=λ _ hl _=>hl i
lemma cj {A B:Fs n} {a b:Bf n} (hd:Disjoint A B) (ha:RO A a) (hb:RO B b):RO (A∪B) (λ x=>a x&&b x):=λ Q hl hj=>(hj A B a b hd (ha Q hl hj) (hb Q hl hj)).1
lemma ck {A B:Fs n} {a b:Bf n} (hd:Disjoint A B) (ha:RO A a) (hb:RO B b):RO (A∪B) (λ x=>a x||b x):=λ Q hl hj=>(hj A B a b hd (ha Q hl hj) (hb Q hl hj)).2
def cl (L:List (Fs n)) (F:ℕ->Bf n) (W:Finset ℕ):Prop:=(∀ w∈W,RO (L.getD w ∅) (F w))/\(∀ w∈W,∀ v∈W,w≠v->Disjoint (L.getD w ∅) (L.getD v ∅))
def cm (t:ℕ) (L:List (Fs n)) (F:ℕ->Bf n):Prop:=∀ W:Finset ℕ,(W.biUnion λ j=>L.getD j ∅).card=t+W.card->cl L F W
lemma cn:cm 0 (a6 n) (λ j x=>(ofFn x).getD j false):=λ W heq=>by
 have h0:∀ j∈W,j<n:=λ j hj=>by
  by_contra hn;have hz:(a6 n).getD j ∅=∅:=Yf _ _ (by simp[a6];omega);have he:=heq;rw[<-insert_erase hj,biUnion_insert,hz,empty_union,insert_erase hj] at he
  have:=ce (n:=n) (W.erase j);have:=card_erase_add_one hj;omega
 refine ⟨λ j hj=>?_,λ j hj k hk hne=>by simpa[a6,h0 j hj,h0 k hk,Fin.ext_iff] using hne⟩;have hv:=h0 j hj;dsimp only;rw[show (a6 n).getD j ∅={⟨j,hv⟩} by simp[a6,hv],show (λ x:Bv n=>(ofFn x).getD j false)=(λ x=>x ⟨j,hv⟩) by funext x;simp[hv]]
 exact ci _
lemma co (g:Gate) (ho:g.op=.and\/g.op=.or\/g.op=.not) (h1:g.inputs.length<=2) (h0:(c4 g).toFinset.card=2):∃ a b,g.inputs=[a,b]/\a≠b/\(g.op=.and\/g.op=.or):=by
 have h2:g.op=.and\/g.op=.or:=by
  rcases ho with h| h| h;{exact Or.inl h};{exact Or.inr h}
  . have:=List.toFinset_card_le (c4 g)
    have:(c4 g).length<=1:=by simp[c4,h]
    omega
 rw[show c4 g=g.inputs by rcases h2 with h| h<;>simp[c4,h]] at h0
 rcases hi:g.inputs with _| ⟨a,_| ⟨b,_| ⟨c,l⟩⟩⟩;{simp[hi] at h0};{simp[hi] at h0};{exact ⟨a,b,rfl,λ hab=>by simp[hi,hab] at h0,h2⟩};{simp[hi] at h1}
def cp (L:List (Fs n)) (F:ℕ->Bf n) (g:Gate) (j:ℕ) (x:Bv n):Bool:=if j=L.length then g.op.eval (g.inputs.map λ a=>F a x) else F j x
lemma cq (t:ℕ) (L:List (Fs n)) (F:ℕ->Bf n) (g:Gate) (ho:g.op=.and\/g.op=.or\/g.op=.not) (hg:g.inputs.length<=2) (hc:cd t L) (ht:cm t L F):cm (t+1) (L++[a9 L g]) (cp L F g):=λ W heq=>by
 have hW:L.length∈W:=by
  by_contra hn;rw[biUnion_congr rfl λ j hj=>a8 _ _ _ _ λ h=>hn (h▸hj)] at heq
  have:=hc W;omega
 let E:=W.erase L.length;let B:=(c4 g).toFinset;let P:=E∪B;have h3:E.card+1=W.card:=card_erase_add_one hW;have h1:B.card<=2:=le_trans (List.toFinset_card_le _) (le_trans (c5 g) hg);have h4:P.card<= E.card+B.card:=card_union_le E B;have hU:(W.biUnion λ j=>(L++[a9 L g]).getD j ∅)=(P.biUnion λ j=>L.getD j ∅):=cc L g W hW;rw[hU] at heq;have he:=hc P
 have h0:B.card=2:=by omega
 have h5:P.card=E.card+B.card:=by omega
 have h6:(P.biUnion λ j=>L.getD j ∅).card=t+P.card:=by omega
 have h2:Disjoint E B:=card_union_eq_card_add_card.mp h5;obtain ⟨a,b,hf,h9,hk⟩:=co g ho hg h0
 have hm:c4 g=[a,b]:=by rcases hk with h| h<;>simp[c4,h,hf]
 have h7:a∈B:=by simp[B,hm]
 have ha:b∈B:=by simp[B,hm]
 have h8:a∈P:=Y1 _ h7;have hb:b∈P:=Y1 _ ha;have hF:=ht P h6
 have hS:a9 L g=L.getD a ∅∪L.getD b ∅:=by simp[a9,hm]
 have hi:RO (a9 L g) (cp L F g L.length):=by
  rw[hS];have hd:=hF.2 a h8 b hb h9;rcases hk with hk| hk
  {rw[show cp L F g L.length=(λ x=>F a x&&F b x) by funext x;simp[cp,hf,hk,GateOp.eval]];exact cj hd (hF.1 a h8) (hF.1 b hb)};{rw[show cp L F g L.length=(λ x=>F a x||F b x) by funext x;simp[cp,hf,hk,GateOp.eval]];exact ck hd (hF.1 a h8) (hF.1 b hb)}
 have hl:∀ w∈E,(L++[a9 L g]).getD w ∅=L.getD w ∅:=λ w hw=>a8 _ _ _ _ (ne_of_mem_erase hw)
 have hh:∀ w∈E,Disjoint (a9 L g) (L.getD w ∅):=λ w hw=>by
  rw[hS,disjoint_union_left];exact ⟨hF.2 a h8 w (Ye hw) λ e=>Y2.mp h2 (e▸hw) h7,hF.2 b hb w (Ye hw) λ e=>Y2.mp h2 (e▸hw) ha⟩
 refine ⟨λ w hw=>?_,λ w hw v hv hne=>?_⟩
 . by_cases hs:w=L.length
   {subst w;rw[a7];exact hi};{have hr:w∈E:=Y4.mpr ⟨hs,hw⟩;rw[hl w hr,show cp L F g w=F w by funext x;simp[cp,hs]];exact hF.1 w (Ye hr)}
 . by_cases hs:w=L.length
   {subst w;have hp:v∈E:=Y4.mpr ⟨hne.symm,hv⟩;rw[a7,hl v hp];exact hh v hp};{have hr:w∈E:=Y4.mpr ⟨hs,hw⟩;rw[hl w hr];by_cases hq:v=L.length;{subst v;rw[a7];exact (hh w hr).symm};{have hp:v∈E:=Y4.mpr ⟨hq,hv⟩;rw[hl v hp];exact hF.2 w (Ye hr) v (Ye hp) hne}}
lemma cr (gs:List Gate):∀(t:ℕ) (L:List (Fs n)) (v:(Bv n)->Bs),(∀ x,(v x).length=L.length)->(∀ g∈gs,(g.op=.and\/g.op=.or\/g.op=.not)/\g.inputs.length<=2)->cd t L->cm t L (λ j x=>(v x).getD j false)->cm (t+gs.length) (c7 gs L) (λ j x=>(a3 gs (v x)).getD j false):=by
 induction gs with
 | nil=>exact λ _ _ _ _ _ _ ht=>ht
 | cons g gs ih=>
  intro t L v hv hg hc ht;let v':=λ x:Bv n=>v x++[g.op.eval (g.inputs.map λ a=>(v x).getD a false)]
  have hf:(λ j x=>(v' x).getD j false)=cp L (λ j x=>(v x).getD j false) g:=by funext j x;by_cases hj:j=L.length;{subst j;simp only[cp,ite_true];dsimp only[v'];rw[<-hv x,a7]};{simp only[cp,hj,ite_false];exact a8 _ _ _ _ (by rw[hv x];exact hj)}
  have h0:=hg g Yt;simpa only[List.length_cons,show t+(gs.length+1)=t+1+gs.length by omega,c7,a3,List.foldl_cons,v'] using ih (t+1) (L++[a9 L g]) v' (λ x=>by simp[v',hv x]) (λ g' h=>hg g' (Yu g h)) (cf t L g h0.2 hc) (hf▸cq t L _ g h0.1 h0.2 hc ht)
lemma cs (C:Circuit) (n k w:Nat) (hk:k<= C.gates.length) (hw:w<n+k) (h0:∀ g∈C.gates,g.inputs.length<=2) (E:Fs n) (h2:∀ i∈E,∃ x y:Bv n,(∀ j,j≠i->x j=y j)/\(C.wires (ofFn x)).getD w false≠(C.wires (ofFn y)).getD w false) :
 let S:=(c7 (C.gates.take k) (a6 n)).getD w ∅
 E⊆S/\S.card<= k+1:=by
 let gs:=C.gates.take k;let S:=(c7 gs (a6 n)).getD w ∅
 refine ⟨λ i hi=>by
  by_contra hni;obtain ⟨x,y,h3,h1⟩:=h2 i hi
  exact h1 (by rw[ch C n k w hk hw x,ch C n k w hk hw y];exact (ca x y gs _ _ _ (cb x y)).2.2 w λ j hj=>h3 j λ e=>hni (e▸hj)),?_⟩
 have:=cg gs 0 (a6 n) (λ g hg=>h0 g (List.mem_of_mem_take hg)) ce {w}
 simpa only[singleton_biUnion,card_singleton,zero_add,gs,List.length_take,Nat.min_eq_left hk] using this
lemma ct (C:Circuit) (n k w:Nat) (hk:k<= C.gates.length) (hw:w<n+k) (h2:∀ g∈C.gates,(g.op=.and\/g.op=.or\/g.op=.not)/\g.inputs.length<=2) (E:Fs n) (hE:E.card=k+1) (h4:∀ i∈E,∃ x y:Bv n,(∀ j,j≠i->x j=y j)/\(C.wires (ofFn x)).getD w false≠(C.wires (ofFn y)).getD w false):RO E (λ x=>(C.wires (ofFn x)).getD w false):=by
 let gs:=C.gates.take k;let L:=c7 gs (a6 n);obtain ⟨h5,h1⟩:=cs C n k w hk hw (λ g hg=>(h2 g hg).2) E h4;have hSc':(L.getD w ∅).card<= k+1:=h1;have h0:E=L.getD w ∅:=eq_of_subset_of_card_le h5 (by omega)
 have h3:gs.length=k:=by simp[gs,List.length_take,Nat.min_eq_left hk]
 have hT:=cr gs 0 (a6 n) (λ x=>ofFn x) (λ _=>by simp[a6]) (λ g hg=>h2 g (List.mem_of_mem_take hg)) ce cn;have hS':(L.getD w ∅).card=k+1:=h0▸hE;have hR:=(hT {w} (by simpa only[singleton_biUnion,card_singleton,zero_add,h3] using hS')).1 w (Yb w);dsimp only at hR
 rw[<-h0,show (λ x:Bv n=>(a3 gs (ofFn x)).getD w false)=(λ x=>(C.wires (ofFn x)).getD w false) by
  funext x;exact (ch C n k w hk hw x).symm] at hR
 exact hR
lemma cu {S:Fs n} {f:Bf n} (h:RO S f) (x:Bv n) (hx:∀ i∈S,x i=false):f x=false:=h (λ S f=>∀ x,(∀ i∈S,x i=false)->f x=false) (λ _ _ hx=>hx _ (Yb _)) (λ _ _ _ _ _ ha hb=>⟨λ x hx=>by dsimp only;rw[ha x λ i hi=>hx i (Y0 _ hi),hb x λ i hi=>hx i (Y1 _ hi)];rfl,λ x hx=>by dsimp only;rw[ha x λ i hi=>hx i (Y0 _ hi),hb x λ i hi=>hx i (Y1 _ hi)];rfl⟩) x hx
lemma cv {S:Fs n} {f:Bf n} (h:RO S f) (x y:Bv n) (hx:∀ i∈S,x i=y i):f x=f y:=h (λ S f=>∀ x y,(∀ i∈S,x i=y i)->f x=f y) (λ _ _ _ hx=>hx _ (Yb _)) (λ _ _ _ _ _ ha hb=>⟨λ x y hx=>by dsimp only;rw[ha x y λ i hi=>hx i (Y0 _ hi),hb x y λ i hi=>hx i (Y1 _ hi)],λ x y hx=>by dsimp only;rw[ha x y λ i hi=>hx i (Y0 _ hi),hb x y λ i hi=>hx i (Y1 _ hi)]⟩) x y hx
lemma cw {S:Fs n} {f:Bf n} (h:RO S f) (x y:Bv n) (hxy:∀ i,x i=true->y i=true) (hf:f x=true):f y=true:=h (λ _ f=>∀ x y,(∀ i,x i=true->y i=true)->f x=true->f y=true) (λ i _ _ hxy hf=>hxy i hf) (λ _ _ _ _ _ ha hb=>⟨λ x y hxy hf=>by simp only[Ym] at hf ⊢;exact ⟨ha x y hxy hf.1,hb x y hxy hf.2⟩,λ x y hxy hf=>by simp only[Yn] at hf ⊢;exact hf.elim (λ h=>Or.inl (ha x y hxy h)) (λ h=>Or.inr (hb x y hxy h))⟩) x y hxy hf
def cx (i j:Fin n):Bv n:=λ k=>decide (k=i\/k=j)
def cy (i:Fin n):Bv n:=λ k=>decide (k=i)
lemma cz (i j:Fin n):cx i j=cx j i:=by funext k;simp[cx,or_comm]
lemma d0 {S:Fs n} {f:Bf n} (h:RO S f) (i j:Fin n) (hi:i∉S) (hj:j∉S):f (cx i j)=false:=cu h _ λ _ hk=>by simp only[cx,decide_eq_false_iff_not,not_or];exact ⟨λ e=>hi (e▸hk),λ e=>hj (e▸hk)⟩
lemma d1 {S:Fs n} {f:Bf n} (h:RO S f) (i j:Fin n) (hj:j∉S):f (cx i j)=f (cy i):=cv h _ _ λ _ hk=>by simp[cx,cy,show _≠j from λ e=>hj (e▸hk)]
lemma d2 {S:Fs n} {f:Bf n} (h:RO S f) (i j:Fin n) (hi:i∉S):f (cx i j)=f (cy j):=by rw[cz];exact d1 h j i hi
def d3 (f:Bf n):Prop:=∀ i,f (cy i)=false
def d4 (S:Fs n) (f:Bf n):Prop:=∀ i∈S,∃ j∈S,f (cx i j)=true
def d5 (S:Fs n) (f:Bf n):Prop:=∀ x,f x=true↔∃ i∈S,∃ j∈S,f (cx i j)=true/\x i=true/\x j=true
lemma d6 {i j:Fin n} {x:Bv n} (hi:x i=true) (hj:x j=true):∀ t,cx i j t=true->x t=true:=by intro t ht;rcases (by simpa[cx] using ht:t=i\/t=j) with rfl| rfl<;>assumption
lemma d7 {S:Fs n} {f:Bf n} (hf:RO S f) (x:Bv n) (hx:f x=true):∃ i∈S,x i=true:=by by_contra hn;have h:=cu hf x λ i hi=>Bool.eq_false_iff.mpr λ ht=>hn ⟨i,hi,ht⟩;rw[hx] at h;contradiction
lemma d8 {A B:Fs n} {a b:Bf n} (hd:Disjoint A B) (ha:RO A a) (hb:RO B b) (hc:d4 (A∪B) (λ x=>a x&&b x)):(∀ i∈A,a (cy i)=true)/\(∀ j∈B,b (cy j)=true):=by
 have h0:∀ {A' B':Fs n} {a' b':Bf n},Disjoint A' B'->RO A' a'->RO B' b'->d4 (A'∪B') (λ x=>a' x&&b' x)->∀ i∈A',a' (cy i)=true:=λ {A' _ a' _} hd ha hb hc i hi=>by
  obtain ⟨j,_,hp⟩:=hc i (Y0 _ hi)
  have h1:j∉A':=λ hjA=>by
   have hz:=d0 hb i j (Y2.mp hd hi) (Y2.mp hd hjA);simp[hz] at hp
  have h2:a' (cx i j)=true:=(Ym _ _ |>.mp hp).1;rwa[d1 ha i j h1] at h2
 exact ⟨h0 hd ha hb hc,h0 hd.symm hb ha (by simpa only[Yq,Yr] using hc)⟩
lemma a4 {A B:Fs n} {a b:Bf n} (hd:Disjoint A B) (ha:RO A a) (hb:RO B b) (hs:d3 (λ x=>a x||b x)) {i j:Fin n} (hi:i∈A) (hp:(a (cx i j)||b (cx i j))=true):j∈A/\a (cx i j)=true:=by
 have h0:a (cx i j)=true:=(Bool.or_eq_true_iff.mp hp).resolve_right λ h=>by
  rw[d2 hb i j (Y2.mp hd hi),(Yl.mp (hs j)).2] at h;contradiction
 exact ⟨by by_contra hjA;rw[d1 ha i j hjA,(Yl.mp (hs i)).1] at h0;contradiction,h0⟩
lemma d9 {S:Fs n} {f:Bf n} (hf:RO S f) (hs:d3 f) (hc:d4 S f):d5 S f:=(hf (λ S f=>RO S f/\(d3 f->d4 S f->d5 S f)) (λ i=>⟨ci i,λ hs _=>by have:=hs i;simp[cy] at this⟩) (λ A B a b hd ha hb=>⟨⟨cj hd ha.1 hb.1,λ _ hc x=>⟨λ hx=>by
 obtain ⟨hi,hj⟩:=d8 hd ha.1 hb.1 hc;obtain ⟨i,h2,h6⟩:=d7 ha.1 x (Ym _ _ |>.mp hx).1;obtain ⟨j,h3,h7⟩:=d7 hb.1 x (Ym _ _ |>.mp hx).2;refine ⟨i,Y0 _ h2,j,Y1 _ h3,?_,h6,h7⟩
 dsimp only;rw[d1 ha.1 i j (disjoint_right.mp hd h3),d2 hb.1 i j (Y2.mp hd h2),hi i h2,hj j h3];rfl,
 λ⟨_,_,_,_,hp,h6,h7⟩=>cw (cj hd ha.1 hb.1) _ _ (d6 h6 h7) hp⟩⟩,
 ⟨ck hd ha.1 hb.1,λ hs hc x=>⟨λ hx=>by
  have h4:d3 a:=λ t=>(Yl.mp (hs t)).1;have h5:d3 b:=λ t=>(Yl.mp (hs t)).2
  have h0:d4 A a:=λ i hi=>by obtain ⟨j,_,hp⟩:=hc i (Y0 _ hi);exact ⟨j,a4 hd ha.1 hb.1 hs hi hp⟩
  have h1:d4 B b:=λ i hi=>by
   obtain ⟨j,_,hp⟩:=hc i (Y1 _ hi);exact ⟨j,a4 hd.symm hb.1 ha.1 (by simpa only[Ys] using hs) hi (by simpa only[Ys] using hp)⟩
  rcases Yn _ _ |>.mp hx with h| h;{obtain ⟨i,hi,j,hj,hp,h6,h7⟩:=(ha.2 h4 h0 x).mp h;exact ⟨i,Y0 _ hi,j,Y0 _ hj,by simp[hp],h6,h7⟩}
  . obtain ⟨i,hi,j,hj,hp,h6,h7⟩:=(hb.2 h5 h1 x).mp h
    exact ⟨i,Y1 _ hi,j,Y1 _ hj,by simp[hp],h6,h7⟩,
  λ⟨_,_,_,_,hp,h6,h7⟩=>cw (ck hd ha.1 hb.1) _ _ (d6 h6 h7) hp⟩⟩⟩)).2 hs hc
lemma da {A B:Fs n} {a b:Bf n} (hd:Disjoint A B) (ha:RO A a) (hb:RO B b) (hc:d4 (A∪B) (λ x=>a x&&b x)) {i j:Fin n} (hi:i∈A) (hj:j∈B):(a (cx i j)&&b (cx i j))=true:=by obtain ⟨h0,h1⟩:=d8 hd ha hb hc;rw[d1 ha i j (disjoint_right.mp hd hj),d2 hb i j (Y2.mp hd hi),h0 i hi,h1 j hj];rfl
lemma a0 {A B:Fs n} {a b:Bf n} (hd:Disjoint A B) (hb:RO B b) {i j:Fin n} (hi:i∈A) (hp:(a (cx i j)&&b (cx i j))=true):j∈B:=by by_contra hjB;rw[d0 hb i j (Y2.mp hd hi) hjB,Bool.and_false] at hp;contradiction
def db (ds:Fin n->Fin n) (dt:Bv n) (S:Fs n) (f:Bf n):Prop:=d3 f/\(∀ i∈S,ds i∈S)/\(∀ i∈S,f (cx i (ds i))=true)/\(∀ i j,dt i≠dt j->j≠ds i->f (cx i j)=false)
lemma dc {ds:Fin n->Fin n} {dt:Bv n} {S:Fs n} {f:Bf n} (h:db ds dt S f):d4 S f:=λ i hi=>⟨ds i,h.2.1 i hi,h.2.2.1 i hi⟩
lemma dd {ds:Fin n->Fin n} {dt:Bv n} {A B:Fs n} {a b:Bf n} (hd:Disjoint A B) (ha:RO A a) (hb:RO B b) (hm:db ds dt (A∪B) (λ x=>a x||b x)):db ds dt A a:=⟨λ i=>(Yl.mp (hm.1 i)).1,λ i hi=>(a4 hd ha hb hm.1 hi (hm.2.2.1 i (Y0 _ hi))).1,λ i hi=>(a4 hd ha hb hm.1 hi (hm.2.2.1 i (Y0 _ hi))).2,λ i j hc hj=>(Yl.mp (hm.2.2.2 i j hc hj)).1⟩
lemma de {ds:Fin n->Fin n} {dt:Bv n} (hmi:Involutive ds) (h0:∀ i,dt (ds i)≠dt i) {A B:Fs n} {a b:Bf n} (hd:Disjoint A B) (ha:RO A a) (hb:RO B b) (hm:db ds dt (A∪B) (λ x=>a x&&b x)):∀ i∈A,∀ j∈A,dt i=dt j->i=j:=λ i hi j hj hij=>by
 have ht:=da hd ha hb (dc hm) hi (a0 hd hb hj (hm.2.2.1 j (Y0 _ hj)))
 have h1:ds j=ds i:=by by_contra hne;have hf:=hm.2.2.2 i (ds j) (λ h=>h0 j (h.symm.trans hij)) hne;dsimp only at hf;rw[hf] at ht;contradiction
 exact (hmi.injective h1).symm
lemma df {ds:Fin n->Fin n} {dt:Bv n} (hmi:Involutive ds) (h0:∀ i,dt (ds i)≠dt i) {S:Fs n} {f:Bf n} (hf:RO S f) (hm:db ds dt S f):∀ i∈S,∀ j∈S,∀ l∈S,dt i=dt j->dt i=dt l->f (cx i j)=true->f (cx i l)=true->j=l:=(hf (λ S f=>RO S f/\(db ds dt S f->∀ i∈S,∀ j∈S,∀ l∈S,dt i=dt j->dt i=dt l->f (cx i j)=true->f (cx i l)=true->j=l)) (λ i=>⟨ci i,λ hm=>by have:=hm.1 i;simp[cy] at this⟩) (λ A B a b hd ha hb=>⟨⟨cj hd ha.1 hb.1,λ hm i hi j _ l _ hij hil hpj hpl=>by
 have hm':db ds dt (B∪A) (λ x=>b x&&a x):=by simpa only[Yq,Yr] using hm
 rcases Ya.mp hi with hi| hi;{exact de hmi h0 hd.symm hb.1 ha.1 hm' j (a0 hd hb.1 hi hpj) l (a0 hd hb.1 hi hpl) (hij.symm.trans hil)}
 . exact de hmi h0 hd ha.1 hb.1 hm j (a0 hd.symm ha.1 hi (by simpa only[Yr] using hpj)) l (a0 hd.symm ha.1 hi (by simpa only[Yr] using hpl)) (hij.symm.trans hil)⟩,
 ⟨ck hd ha.1 hb.1,λ hm i hi j _ l _ hij hil hpj hpl=>by
  rcases Ya.mp hi with hi| hi;{obtain ⟨h1,h5⟩:=a4 hd ha.1 hb.1 hm.1 hi hpj;obtain ⟨h3,h7⟩:=a4 hd ha.1 hb.1 hm.1 hi hpl;exact ha.2 (dd hd ha.1 hb.1 hm) i hi j h1 l h3 hij hil h5 h7}
  . have hm':db ds dt (B∪A) (λ x=>b x||a x):=by simpa only[Yq,Ys] using hm
    obtain ⟨h2,h6⟩:=a4 hd.symm hb.1 ha.1 hm'.1 hi (by simpa only[Ys] using hpj);obtain ⟨h4,h8⟩:=a4 hd.symm hb.1 ha.1 hm'.1 hi (by simpa only[Ys] using hpl)
    exact hb.2 (dd hd.symm hb.1 ha.1 hm') i hi j h2 l h4 hij hil h6 h8⟩⟩)).2 hm
lemma dg {ds:Fin n->Fin n} {dt:Bv n} {S:Fs n} {f:Bf n} (hf:RO S f) (hm:db ds dt S f):∀ i∈S,∀ j∈S,f (cx i j)=true->f (cx (ds i) (ds j))=true:=(hf (λ S f=>RO S f/\(db ds dt S f->∀ i∈S,∀ j∈S,f (cx i j)=true->f (cx (ds i) (ds j))=true)) (λ i=>⟨ci i,λ hm=>by have:=hm.1 i;simp[cy] at this⟩) (λ A B a b hd ha hb=>⟨⟨cj hd ha.1 hb.1,λ hm i hi j _ hp=>by
 have hm':db ds dt (B∪A) (λ x=>b x&&a x):=by simpa only[Yq,Yr] using hm
 rcases Ya.mp hi with hi| hi;{have h1:=a0 hd hb.1 hi hp;simpa only[Yr] using da hd.symm hb.1 ha.1 (dc hm') (a0 hd hb.1 hi (hm.2.2.1 i (Y0 _ hi))) (a0 hd.symm ha.1 h1 (hm'.2.2.1 j (Y0 _ h1)))}
 . have h0:=a0 hd.symm ha.1 hi (by simpa only[Yr] using hp)
   exact da hd ha.1 hb.1 (dc hm) (a0 hd.symm ha.1 hi (hm'.2.2.1 i (Y0 _ hi))) (a0 hd hb.1 h0 (hm.2.2.1 j (Y0 _ h0)))⟩,
 ⟨ck hd ha.1 hb.1,λ hm i hi j _ hp=>by
  rcases Ya.mp hi with hi| hi;{obtain ⟨h0,h2⟩:=a4 hd ha.1 hb.1 hm.1 hi hp;dsimp only;rw[ha.2 (dd hd ha.1 hb.1 hm) i hi j h0 h2,Bool.true_or]}
  . have hm':db ds dt (B∪A) (λ x=>b x||a x):=by simpa only[Yq,Ys] using hm
    obtain ⟨h1,h3⟩:=a4 hd.symm hb.1 ha.1 hm'.1 hi (by simpa only[Ys] using hp)
    dsimp only;rw[hb.2 (dd hd.symm hb.1 ha.1 hm') i hi j h1 h3,Bool.or_true]⟩⟩)).2 hm
lemma dh {α:Type*} (R:α->α->Prop) (hs:∀ {a b},R a b->R b a) (hi:∀ a,¬R a a) (hu:∀ a b c,R a b->R a c->b=c):∃ p:Perm α,Involutive p/\∀ a b,R a b↔p a=b/\b≠a:=by
 classical
 let p:α->α:=λ a=>if h:∃ b,R a b then Classical.choose h else a
 have h0:∀ a b,R a b->p a=b:=λ a b h=>by
  have he:∃ b,R a b:=⟨b,h⟩;dsimp only[p];rw[dite_eq_left he];exact hu a _ b (Classical.choose_spec he) h
 have hp:∀ a,p a=a\/R a (p a):=λ a=>by
  by_cases he:∃ b,R a b;{right;dsimp only[p];rw[dite_eq_left he];exact Classical.choose_spec he};{left;simp[p,he]}
 have h1:Involutive p:=λ a=>(hp a).elim (λ h=>by rw[h,h]) (λ h=>h0 _ _ (hs h));exact ⟨h1.toPerm p,h1,λ a b=>⟨λ h=>⟨h0 a b h,λ hab=>hi a (hab▸h)⟩,λ⟨hab,hn⟩=>(hp a).elim (λ h=>False.elim (hn (hab.symm.trans h))) (λ h=>hab▸h)⟩⟩
lemma di {α:Type*} {R:α->α->Prop} {p:Perm α} (hp:∀ a b,R a b↔p a=b/\b≠a) (σ:α->α) (hσ:Involutive σ) (hR:∀ a b,R a b->R (σ a) (σ b)):∀ a,p (σ a)=σ (p a):=λ a=>by
 by_cases he:p a=a
 . by_cases he':p (σ a)=σ a
   {rw[he,he']};{have h:=hR (σ a) (p (σ a)) ((hp _ _).2 ⟨rfl,he'⟩);rw[hσ a] at h;obtain ⟨h1,h0⟩:=(hp _ _).1 h;exact False.elim (h0 (h1.symm.trans he))}
 {exact ((hp _ _).1 (hR a (p a) ((hp _ _).2 ⟨rfl,he⟩))).1}
lemma dj:∀ a b c d:Bool,a≠c->b≠d->c=d->a=b:=by decide
lemma dk {ds:Fin n->Fin n} {dt:Bv n} (hmi:Involutive ds) (h0:∀ i,dt (ds i)≠dt i) {S:Fs n} {f:Bf n} (hf:RO S f) (hm:db ds dt S f):∃ p:Perm (Fin n),Involutive p/\(∀ i,dt (p i)=dt i)/\(∀ i,p (ds i)=ds (p i))/\∀ x,f x=true↔∃ i∈S,(x i=true/\x (ds i)=true)\/(p i≠i/\x i=true/\x (p i)=true):=by
 classical
 let R:Fin n->Fin n->Prop:=λ i j=>i∈S/\j∈S/\dt i=dt j/\f (cx i j)=true;obtain ⟨p,h6,hp⟩:=dh R (λ h=>⟨h.2.1,h.1,h.2.2.1.symm,by rw[cz];exact h.2.2.2⟩) (λ i h=>by have:=h.2.2.2;rw[show cx i i=cy i by funext j;simp[cx,cy],hm.1 i] at this;contradiction) (λ i j l h1 h2=>df hmi h0 hf hm i h1.1 j h1.2.1 l h2.2.1 h1.2.2.1 h2.2.2.1 h1.2.2.2 h2.2.2.2);refine ⟨p,h6,?_,di hp ds hmi λ i j h=>⟨hm.2.1 i h.1,hm.2.1 j h.2.1,dj _ _ _ _ (h0 i) (h0 j) h.2.2.1,dg hf hm i h.1 j h.2.1 h.2.2.2⟩,λ x=>⟨λ hfx=>?_,?_⟩⟩;{intro i;by_cases he:p i=i;{rw[he]};{exact ((hp i (p i)).2 ⟨rfl,he⟩).2.2.1.symm}}
 . obtain ⟨i,hi,j,hj,h5,h8,h9⟩:=(d9 hf hm.1 (dc hm) x).1 hfx
   by_cases hc:dt i=dt j;{obtain ⟨h7,h3⟩:=(hp i j).1 ⟨hi,hj,hc,h5⟩;exact ⟨i,hi,Or.inr ⟨by simpa only[h7] using h3,h8,by simpa only[h7] using h9⟩⟩}
   . have h4:j=ds i:=by by_contra hne;rw[hm.2.2.2 i j hc hne] at h5;contradiction
     exact ⟨i,hi,Or.inl ⟨h8,h4▸h9⟩⟩
 {rintro ⟨i,hi,h| h⟩;{exact cw hf _ _ (d6 h.1 h.2) (hm.2.2.1 i hi)};{exact cw hf _ _ (d6 h.2.1 h.2.2) ((hp i (p i)).2 ⟨rfl,h.1⟩).2.2.2}}
def dl (g:Gate):Prop:=(g.op=GateOp.and\/g.op=GateOp.or)/\g.inputs.length<=2
def dm (S:Fs n) (f:Bf n):Prop:=∀ m:ℕ,n<= m->∃(gs:List Gate) (out:ℕ),(∀ g∈gs,dl g)/\gs.length+1=S.card/\out< m+gs.length/\∀ w:Bs,w.length=m->(a3 gs w).getD out false=f (λ i:Fin n=>w.getD i.val false)
lemma dn {A B:Fs n} {a b:Bf n} (hd:Disjoint A B) (ha:dm A a) (hb:dm B b) (op:GateOp) (h0:op=GateOp.and\/op=GateOp.or):dm (A∪B) (λ x=>op.eval [a x,b x]):=λ m hm=>by
 obtain ⟨ga,oa,oka,lena,ra,eva⟩:=ha m hm;obtain ⟨gb,ob,okb,lenb,rb,evb⟩:=hb (m+ga.length) (by omega);let M:=m+ga.length+gb.length;refine ⟨ga++gb++[⟨op,[oa,ob]⟩],M,λ g hg=>?_,by rw[card_union_of_disjoint hd];simp only[Yv,Yw];omega,by simp only[Yv,Yw];dsimp[M];omega,λ w hw=>?_⟩
 . simp only[List.mem_append,List.mem_singleton] at hg;rcases hg with (hg| hg)| rfl;exact oka g hg;exact okb g hg;exact ⟨h0,by simp⟩
 . rw[c0,c0];let wa:=a3 ga w;let wb:=a3 gb wa
   have h1:wa.length=m+ga.length:=by dsimp[wa];rw[c2,hw]
   have h2:wb.length=M:=by dsimp[wb];rw[c2,h1]
   have u0:wb.getD oa false=a (λ i:Fin n=>w.getD i.val false):=by rw[c3 gb wa oa (by omega)];exact eva w hw
   have u1:wb.getD ob false=b (λ i:Fin n=>w.getD i.val false):=by rw[evb wa h1];congr 1;funext i;exact c3 ga w i.val (by have:=i.isLt;omega)
   change (wb++[op.eval [wb.getD oa false,wb.getD ob false]]).getD M false=_
   rw[<-h2,a7,u0,u1]
lemma dp {S:Fs n} {f:Bf n} (h:RO S f):∃ C:Circuit,Monotone2 C/\C.size+1=S.card/\∀ x:Bv n,C.eval (ofFn x)=f x:=by have h0:dm S f:=h dm (λ i m hm=>⟨[],i.val,by simp,by simp,by have:=i.isLt;simp;omega,λ _ _=>rfl⟩) (λ _ _ _ _ hd ha hb=>⟨by simpa only[GateOp.eval,List.all_cons,List.all_nil,Bool.and_true,id_eq] using dn hd ha hb GateOp.and (Or.inl rfl),by simpa only[GateOp.eval,List.any_cons,List.any_nil,Bool.or_false,id_eq] using dn hd ha hb GateOp.or (Or.inr rfl)⟩);obtain ⟨gs,out,h3,h2,_,h1⟩:=h0 n (le_refl n);exact ⟨⟨gs,out⟩,λ g hg=>⟨by simpa only[Set.mem_insert_iff,Set.mem_singleton_iff] using (h3 g hg).1,(h3 g hg).2⟩,h2,λ x=>by change (a3 gs (ofFn x)).getD out false=f x;rw[h1 (ofFn x) (by simp)];congr 1;funext i;simp⟩
end NSec
section KSec
variable {k:ℕ}
abbrev dq (i:Fin k):Fin (k+k):=Fin.castAdd k i
abbrev dr (i:Fin k):Fin (k+k):=Fin.natAdd k i
def ds:Fin (k+k)->Fin (k+k):=Fin.append dr dq
def dt:Bv (k+k):=Fin.append (λ _=>false) (λ _=>true)
lemma du (i:Fin k):ds (dq i)=dr i:=Yj _ _ i
lemma dv (i:Fin k):ds (dr i)=dq i:=Yk _ _ i
lemma dw (i:Fin k):dt (dq i)=false:=Yj _ _ i
lemma dx (i:Fin k):dt (dr i)=true:=Yk _ _ i
lemma dy:Function.Injective (dq (k:=k)):=Fin.castAdd_injective k k
lemma dz:Function.Injective (dr (k:=k)):=Fin.natAdd_injective k k
lemma e0 (i j:Fin k):dq i≠dr j:=λ h=>by have e:=congrArg Fin.val h;change i.val=k+j.val at e;omega
lemma e1 (i j:Fin k):dr i≠dq j:=(e0 j i).symm
lemma e2:Involutive (ds (k:=k)):=λ i=>by
 induction i using addCases with| left j=>exact (congrArg ds (du j)).trans (dv j)| right j=>exact (congrArg ds (dv j)).trans (du j)
lemma e3 (i:Fin (k+k)):dt (ds i)≠dt i:=by induction i using addCases with| left j=>change dt (ds (dq j))≠dt (dq j);rw[du,dx,dw];decide| right j=>change dt (ds (dr j))≠dt (dr j);rw[dv,dw,dx];decide
def a5 (p:Perm (Fin k)) (x y:Bv k):Bool:=
 decide (∃ i:Fin k,(x i=true/\y i=true)\/(p i≠i/\((x i=true/\x (p i)=true)\/(y i=true/\y (p i)=true))))
lemma e4 (f:Bf (k+k)) (hf:RO univ f) (hm:db ds dt univ f):∃ p:Perm (Fin k),Involutive p/\∀ x y,f (Fin.append x y)=a5 p x y:=by
 classical
 obtain ⟨p,h8,h0,h3,h4⟩:=dk e2 e3 hf hm
 have hb:∀ i:Fin k,∃ j,p (dq i)=dq j:=λ i=>by
  have hc:=h0 (dq i);generalize p (dq i)=v at hc ⊢;induction v using addCases with| left j=>exact ⟨j,rfl⟩| right j=>rw[dw] at hc;change dt (dr j)=false at hc;rw[dx] at hc;contradiction
 choose q hq using hb
 have ha:Involutive q:=λ i=>dy (by rw[<-hq (q i),<-hq i,h8 (dq i)]);let e:Perm (Fin k):=ha.toPerm q;have h9:∀ i,p (dq i)=dq (e i):=hq
 have h7:∀ i,p (dr i)=dr (e i):=λ i=>by rw[<-du i,h3,h9,du]
 have h6:∀ i,p (dq i)≠dq i↔e i≠i:=λ i=>by rw[h9];exact not_congr dy.eq_iff
 have h5:∀ i,p (dr i)≠dr i↔e i≠i:=λ i=>by rw[h7];exact not_congr dz.eq_iff
 refine ⟨e,ha,λ x y=>Yo.mpr ?_⟩;rw[h4];simp only[a5,Yp];constructor
 . rintro ⟨v,_,h⟩;induction v using addCases with
   | left i=>rcases h with h| ⟨hn,h1,h2⟩;{exact ⟨i,Or.inl (by simpa only[du,Yj,Yk] using h)⟩};{exact ⟨i,Or.inr ⟨(h6 i).mp hn,Or.inl ⟨by simpa only[Yj] using h1,by simpa only[h9,Yj] using h2⟩⟩⟩}
   | right i=>rcases h with h| ⟨hn,h1,h2⟩;{exact ⟨i,Or.inl (by simpa only[dv,Yj,Yk] using h.symm)⟩};{exact ⟨i,Or.inr ⟨(h5 i).mp hn,Or.inr ⟨by simpa only[Yk] using h1,by simpa only[h7,Yk] using h2⟩⟩⟩}
 {rintro ⟨i,h| ⟨hn,h| h⟩⟩;{exact ⟨dq i,Y8 _,Or.inl (by simpa only[du,Yj,Yk] using h)⟩};{exact ⟨dq i,Y8 _,Or.inr ⟨(h6 i).mpr hn,by simpa only[Yj] using h.1,by simpa only[h9,Yj] using h.2⟩⟩};{exact ⟨dr i,Y8 _,Or.inr ⟨(h5 i).mpr hn,by simpa only[Yk] using h.1,by simpa only[h7,Yk] using h.2⟩⟩}}
lemma e5 (p:Perm (Fin k)) (hp:Involutive p) (i j:Fin k):a5 p (cx i j) (λ _=>false)=true↔p i=j/\j≠i:=by
 simp only[a5,Yp,Bool.false_eq_true,and_false,or_false,false_or,cx];constructor
 . rintro ⟨a,hn,ha,h2⟩;rcases (by simpa using ha:a=i\/a=j) with hai| haj
   . subst a;rcases (by simpa using h2:p i=i\/p i=j) with h| h
     {exact False.elim (hn h)};{exact ⟨h,λ h1=>hn (h.trans h1)⟩}
   . subst a;rcases (by simpa using h2:p j=i\/p j=j) with h| h
     {exact ⟨by rw[<-h,hp j],λ h1=>hn (h.trans h1.symm)⟩};{exact False.elim (hn h)}
 {rintro ⟨h0,h1⟩;exact ⟨i,λ h=>h1 (h0.symm.trans h),by simp,by simp[h0]⟩}
lemma e6 (p q:Perm (Fin k)) (hp:Involutive p) (hq:Involutive q) (he:∀ x y,a5 p x y=a5 q x y):p=q:=by
 have hr:∀ i j,(p i=j/\j≠i)↔(q i=j/\j≠i):=λ i j=>by rw[<-e5 p hp i j,<-e5 q hq i j,he]
 refine Equiv.ext λ i=>?_
 by_cases hn:p i=i
 . by_cases h0:q i=i
   {exact hn.trans h0.symm};{exact False.elim (h0 (((hr i (q i)).2 ⟨rfl,h0⟩).1.symm.trans hn))}
 {exact ((hr i (p i)).1 ⟨rfl,hn⟩).1.symm}
lemma e7 (hk:2<= k) (f:Bf (k+k)) (h1:∀ x y,(∀ i,x i=true->y i=true)->f x=true->f y=true) (h3:∀ i j:Fin k,f (cx (dq i) (dr j))=decide (i=j)):db ds dt univ f:=by
 have h2:∀ i:Fin k,∃ j:Fin k,j≠i:=λ i=>by
  by_cases hi:i=⟨0,by omega⟩;{exact ⟨⟨1,by omega⟩,λ h=>by have:=congrArg Fin.val (h.trans hi);change 1=0 at this;omega⟩};{exact ⟨⟨0,by omega⟩,Ne.symm hi⟩}
 refine ⟨λ v=>Bool.eq_false_iff.mpr λ ht=>by
  induction v using addCases with
  | left i=>obtain ⟨j,h0⟩:=h2 i;have hx:=h1 (cy (dq i)) (cx (dq i) (dr j)) (λ t h=>by simp[cx,show t=dq i by simpa[cy] using h]) ht;rw[h3,decide_eq_false (Ne.symm h0)] at hx;contradiction
  | right i=>
   obtain ⟨j,h0⟩:=h2 i;have hx:=h1 (cy (dr i)) (cx (dq j) (dr i)) (λ t h=>by simp[cx,show t=dr i by simpa[cy] using h]) ht
   rw[h3,decide_eq_false h0] at hx;contradiction,
  by simp,λ v _=>by
   induction v using addCases with| left i=>change f (cx (dq i) (ds (dq i)))=true;rw[du,h3];simp| right i=>change f (cx (dr i) (ds (dr i)))=true;rw[dv,cz,h3];simp,
  λ v w hc hne=>by
   induction v using addCases with
   | left i=>induction w using addCases with
    | left j=>exact False.elim (hc ((dw i).trans (dw j).symm))
    | right j=>change dr j≠ds (dq i) at hne;rw[du] at hne;rw[h3,decide_eq_false λ h=>hne (congrArg dr h.symm)]
   | right i=>induction w using addCases with
    | left j=>change dq j≠ds (dr i) at hne;rw[dv] at hne;rw[cz,h3,decide_eq_false λ h=>hne (congrArg dq h)]
    | right j=>exact False.elim (hc ((dx i).trans (dx j).symm))⟩
lemma e8 (gs:List Gate) (hm:∀ g∈gs,g.op=GateOp.and\/g.op=GateOp.or):∀ w w':Bs,w.length=w'.length->(∀ i,w.getD i false=true->w'.getD i false=true)->∀ i,(a3 gs w).getD i false=true->(a3 gs w').getD i false=true:=by
 induction gs with
 | nil=>exact λ _ _ _ h=>h
 | cons g gs ih=>
  intro w w' hl h i hi;refine ih (λ g' hg'=>hm g' (Yu _ hg')) _ _ (by simp[hl]) (λ j hj=>?_) i hi
  by_cases he:j=w.length
  . rw[he,a7] at hj;rw[he,hl,a7];rcases hm g Yt with hg| hg<;>rw[hg] at hj ⊢<;>simp[GateOp.eval] at hj ⊢
    {exact λ a ha=>h a (hj a ha)};{obtain ⟨a,ha,hv⟩:=hj;exact ⟨a,ha,h a hv⟩}
  {rw[a8 _ _ _ _ he] at hj;rw[a8 _ _ _ _ (by omega)];exact h j hj}
lemma e9 {n:ℕ} (C:Circuit) (hm:Monotone2 C) (x y:Bv n) (h:∀ i,x i=true->y i=true) (he:C.eval (ofFn x)=true):C.eval (ofFn y)=true:=e8 C.gates (λ g hg=>(hm g hg).1) (ofFn x) (ofFn y) (by simp) (λ j hj=>by
 by_cases h0:j<n;{simpa[h0] using h ⟨j,h0⟩ (by simpa[h0] using hj)}
 . rw[Yf _ _ (by simp;omega)] at hj;contradiction) C.output he
lemma ea (i j:Fin k):ofFn (cx (dq i) (dr j))=oneEach i j:=by
 have h:cx (dq i) (dr j)=Fin.append (cy i) (cy j):=by
  funext v;induction v using addCases with
  | left t=>simp only[cx,cy,Yj,e0 t j,or_false];exact Yo.mpr (by simpa only[Yp] using dy.eq_iff)
  | right t=>simp only[cx,cy,Yk,e1 t i,false_or];exact Yo.mpr (by simpa only[Yp] using dz.eq_iff)
 rw[h,Yh];rfl
lemma eb (hk:2<= k) (C:Circuit) (hm:Monotone2 C) (h5:C.size+1<=2*k) (h2:Represents (λ i j:Fin k=>decide (i=j)) C):∃! p:Perm (Fin k),Involutive p/\∀ x y,C.eval (ofFn x++ofFn y)=a5 p x y:=by
 let f:Bf (k+k):=λ x=>C.eval (ofFn x);have hrep':∀ i j:Fin k,f (cx (dq i) (dr j))=decide (i=j):=λ i j=>(congrArg C.eval (ea i j)).trans (h2 i j);have hm':=e7 hk f (e9 C hm) hrep'
 have h4:∀ i∈(univ:Fs (k+k)),∃ x y:Bv (k+k),(∀ j,j≠i->x j=y j)/\(C.wires (ofFn x)).getD C.output false≠(C.wires (ofFn y)).getD C.output false:=λ i hi=>⟨cx i (ds i),cy (ds i),λ j hji=>by simp[cx,cy,hji],by
  change f (cx i (ds i))≠f (cy (ds i));rw[hm'.2.2.1 i hi,hm'.1 (ds i)];decide⟩
 have h7:C.output<(k+k)+C.gates.length:=by
  let z:Fin k:=⟨0,by omega⟩
  have ht':(C.wires (ofFn (cx (dq z) (dr z)))).getD C.output false=true:=by change f (cx (dq z) (dr z))=true;simpa only[decide_true] using hrep' z z
  by_contra hn;have hl:(C.wires (ofFn (cx (dq z) (dr z)))).length=(k+k)+C.gates.length:=by change (a3 C.gates _).length=_;rw[c2];simp
  rw[Yf _ _ (by omega)] at ht';contradiction
 obtain ⟨h6,h0⟩:=cs C (k+k) C.gates.length C.output le_rfl h7 (λ g hg=>(hm g hg).2) univ h4
 have h1:(univ:Fs (k+k)).card=C.gates.length+1:=by
  have:=le_trans (card_le_card h6) h0;simp only[card_univ,Fintype.card_fin] at this ⊢
  change C.gates.length+1<=2*k at h5;omega
 have h3:RO univ f:=ct C (k+k) C.gates.length C.output le_rfl h7 (λ g hg=>⟨by have h:=(hm g hg).1;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at h;tauto,(hm g hg).2⟩) univ h1 h4;obtain ⟨p,hp,he⟩:=e4 f h3 hm'
 have he':∀ x y,C.eval (ofFn x++ofFn y)=a5 p x y:=λ x y=>by simpa only[f,Yh] using he x y
 exact ⟨p,⟨hp,he'⟩,λ q hq=>e6 q p hq.1 hp λ x y=>(hq.2 x y).symm.trans (he' x y)⟩
def ec (S:Fs k):Fs (k+k):=S.image dq∪S.image dr
def ed (p:Perm (Fin k)) (i:Fin k) (x:Bv (k+k)):Prop:=(x (dq i)=true/\x (dr i)=true)\/(p i≠i/\((x (dq i)=true/\x (dq (p i))=true)\/(x (dr i)=true/\x (dr (p i))=true)))
noncomputable def ee (p:Perm (Fin k)) (S:Fs k) (x:Bv (k+k)):Bool:=by classical exact decide (∃ i∈S,ed p i x)
lemma ef (p:Perm (Fin k)) (S T:Fs k) (hd:Disjoint S T) (hS:RO (ec S) (ee p S)) (hT:RO (ec T) (ee p T)):RO (ec (S∪T)) (ee p (S∪T)):=by
 classical
 rw[show ec (S∪T)=ec S∪ec T by ext i;simp only[ec,Ya,Y9];aesop,show ee p (S∪T)=λ x=>ee p S x||ee p T x by funext x;apply Yo.mpr;simp only[ee,Yp,Yn,Ya];aesop];refine ck ?_ hS hT
 rw[Y2] at hd ⊢;intro v hv hw;simp only[ec,Ya,Y9] at hv hw;rcases hv with ⟨i,hi,rfl⟩| ⟨i,hi,rfl⟩<;>rcases hw with ⟨j,hj,he⟩| ⟨j,hj,he⟩
 {exact hd hi ((dy he)▸hj)};{exact e1 j i he};{exact e0 j i he};{exact hd hi ((dz he)▸hj)}
lemma eg (p:Perm (Fin k)) (hp:Involutive p) (i j:Fin k) (hij:i≠j) (h0:p i=j):RO (ec {i,j}) (ee p {i,j}):=by
 have h1:p j=i:=by rw[<-h0,hp i]
 have hr:=cj (by
  rw[Y2];intro v hv hw;simp only[Ya,Y6] at hv hw;rcases hv with rfl| rfl<;>rcases hw with he| he
  {exact e0 i i he};{exact hij (dy he)};{exact hij.symm (dz he)}
  . exact e1 j j he)
  (ck (by simpa using e0 i j) (ci (dq i)) (ci (dr j)))
  (ck (by simpa using e1 i j) (ci (dr i)) (ci (dq j)))
 convert hr using 1
 {ext v;simp only[ec,image_insert,image_singleton,Ya,Y5,Y6];tauto};{funext x;apply Yo.mpr;simp only[ee,Yp,Y5,Y6,exists_eq_or_imp,exists_eq_left,ed,h0,h1,Ym,Yn];tauto}
lemma eh (p:Perm (Fin k)) (hp:Involutive p) (S:Fs k) (hS:∀ i∈S,p i∈S) (hne:S.Nonempty):RO (ec S) (ee p S):=by
 classical
 revert hS hne;refine Finset.strongInductionOn S λ S ih hS ⟨i,hi⟩=>?_
 have step:∀(O:Fs k),O⊆S->i∈O->(∀ a∈O,p a∈O)->RO (ec O) (ee p O)->RO (ec S) (ee p S):=λ O hOS hiO hOcl hRO=>by
  let T:=S \ O;have h0:S=O∪T:=(union_sdiff_of_subset hOS).symm;by_cases h1:T=∅;{rwa[h0,h1,union_empty]};{rw[h0];refine ef p O T disjoint_sdiff_self_right hRO (ih T ?_ ?_ (nonempty_iff_ne_empty.mpr h1));{exact Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,λ h=>(mem_sdiff.mp (h▸hi)).2 hiO⟩};{exact λ a ha=>mem_sdiff.mpr ⟨hS a (mem_sdiff.mp ha).1,λ hpO=>(mem_sdiff.mp ha).2 (hp a▸hOcl (p a) hpO)⟩}}
 by_cases h2:p i=i
 . refine step {i} (singleton_subset_iff.mpr hi) (Yb i) (λ a ha=>by rw[Y6.mp ha,h2];exact Yb _) ?_
   convert cj (by simpa using e0 i i) (ci (dq i)) (ci (dr i)) using 1
   {simp[ec]};{funext x;simp[ee,ed,h2]}
 {exact step {i,p i} (insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr (hS i hi)⟩) (mem_insert_self _ _) (λ a ha=>(Y5.mp ha).elim (λ h=>h▸mem_insert_of_mem (Yb _)) (λ h=>by rw[Y6.mp h,hp i];exact mem_insert_self _ _)) (eg p hp i (p i) (Ne.symm h2) rfl)}
lemma ei (hk:0<k) (p:Perm (Fin k)) (hp:Involutive p):RO univ (λ x:Bv (k+k)=>a5 p (λ i=>x (dq i)) (λ i=>x (dr i))):=by
 have h:=eh p hp univ (by simp) ⟨⟨0,hk⟩,Y8 _⟩
 rw[show ec (univ:Fs k)=univ by
  ext v;simp only[Y8,iff_true];induction v using addCases with
  | left i=>exact Y0 _ (Y9.mpr ⟨i,Y8 _,rfl⟩)
  | right i=>exact Y1 _ (Y9.mpr ⟨i,Y8 _,rfl⟩),
  show ee p univ=(λ x:Bv (k+k)=>a5 p (λ i=>x (dq i)) (λ i=>x (dr i))) by
   funext x;exact Yo.mpr (by simp[ee,ed,a5])] at h
 exact h
end KSec
theorem L8_thm :
∀ (k:Nat),2 <= k->∀ f:(Fin k->Bool)->(Fin k->Bool)->Bool,(∃ C:PEqualNP.CircuitLowerBounds.Circuit,PEqualNP.MetaComplexity.Monotone2 C/\C.size+1 <= 2*k/\PEqualNP.Represents.Represents (λ i j:Fin k=>decide (i=j)) C/\∀ x y,f x y=C.eval (List.ofFn x++List.ofFn y))↔∃! p:Equiv.Perm (Fin k),Function.Involutive p/\∀ x y,f x y=decide (∃ i:Fin k,(x i=true/\y i=true)\/(p i≠i/\((x i=true/\x (p i)=true)\/(y i=true/\y (p i)=true)))):=λ k hk f=>
 ⟨λ⟨C,hm,hs,hr,he⟩=>by
  obtain ⟨p,hp,hu⟩:=eb hk C hm hs hr
  exact ⟨p,⟨hp.1,λ x y=>(he x y).trans (hp.2 x y)⟩,λ q hq=>hu q ⟨hq.1,λ x y=>(he x y).symm.trans (hq.2 x y)⟩⟩,
  λ⟨p,⟨hp,hf⟩,_⟩=>by
   obtain ⟨C,hm,hs,he⟩:=dp (ei (by omega:0<k) p hp)
   have hfull:∀ x y,C.eval (List.ofFn x++List.ofFn y)=a5 p x y:=λ x y=>by
    simpa only[List.ofFn_fin_append,Fin.append_left,Fin.append_right] using he (Fin.append x y)
   refine ⟨C,hm,by simp only[card_univ,Fintype.card_fin] at hs;omega,λ i j=>?_,λ x y=>(hf x y).trans (hfull x y).symm⟩;change C.eval (List.ofFn (cy i)++List.ofFn (cy j))=decide (i=j);rw[hfull];apply Bool.eq_iff_iff.mpr;simp only[a5,cy,decide_eq_true_eq];refine ⟨?_,λ hij=>⟨i,Or.inl ⟨rfl,hij⟩⟩⟩;rintro ⟨a,⟨hai,haj⟩| ⟨hne,h| h⟩⟩;{exact hai.symm.trans haj};{exact False.elim (hne (h.2.trans h.1.symm))}
   . exact False.elim (hne (h.2.trans h.1.symm))⟩
end
end Circuits
namespace P0B
section Part0Bridge
open Finset
open Function (Involutive)
open Equiv (Perm)
open Classical (choose)
alias B9:=Classical.choose_spec
alias B0:=mem_insert_self
alias B1:=mem_insert_of_mem
alias B2:=mem_singleton_self
alias B3:=mem_insert
alias B4:=mem_singleton
alias B6:=mem_filter
alias B7:=insert_subset_iff
alias B8:=singleton_subset_iff
alias Ba:=decide_eq_true_eq
alias Bb:=eq_of_subset_of_card_le
alias Bd:=pair_comm
alias Be:=disjoint_left
def b1 {n:ℕ} (p:Perm (Fin n)):(Fin n->Bool)->(Fin n->Bool)->Bool:= λ x y=>decide (∃ i:Fin n,(x i=true/\y i=true)\/(p i≠i/\((x i=true/\x (p i)=true)\/(y i=true/\y (p i)=true))))
def b0 {n:ℕ} (p:Perm (Fin n)):GN n:=(univ.filter (λ i:Fin n=>p i≠i)).image (λ i=>{i,p i})
lemma b5 {n:ℕ} (p:Perm (Fin n)) (hp:Involutive p):z58 (univ:FN n) (b0 p):= ⟨λ e he=>by rcases mem_image.mp he with ⟨i,hi,rfl⟩;exact ⟨card_pair (Ne.symm (B6.mp hi).2),subset_univ _⟩,λ _ h1 _ h2 hne=>by
 rcases mem_image.mp h1 with ⟨i,_,rfl⟩;rcases mem_image.mp h2 with ⟨j,_,rfl⟩;rw[Be];intro x h0 h3;simp only[B3,B4] at h0 h3;rcases h0 with rfl|rfl<;>rcases h3 with h|h;{exact hne (by rw[h])};{exact hne (by rw[h,hp j,Bd])};{exact hne (by rw[<-h,hp i,Bd])}
 . exact hne (by rw[p.injective h])⟩
lemma b6 {n:ℕ} (p:Perm (Fin n)) (e:FN n):e∈b0 p↔∃ i:Fin n,p i≠i/\e={i,p i}:=by simp[b0,eq_comm]
lemma b7 {n:ℕ} {p q:Perm (Fin n)} (hp:Involutive p) (hq:Involutive q) (h:b0 p=b0 q):p=q:=by
 apply Equiv.ext;intro i;by_cases h3:p i=i
 . by_contra hne;have h4:q i≠i:=λ hq0=>hne (h3.trans hq0.symm)
   rcases (b6 p _).mp (h▸(b6 q _).mpr ⟨i,h4,rfl⟩) with ⟨j,hj,h0⟩;have hi:i∈({j,p j}:FN n):=h0▸B0 i _;simp only[B3,B4] at hi;rcases hi with rfl|rfl;{exact hj h3};{rw[hp j] at h3;exact hj h3.symm}
 . rcases (b6 q _).mp (h.symm▸(b6 p _).mpr ⟨i,h3,rfl⟩) with ⟨j,hj,h0⟩;have h1:i∈({j,q j}:FN n):=h0▸B0 i _;have h2:p i∈({j,q j}:FN n):=h0▸B1 (B2 _);simp only[B3,B4] at h1 h2;rcases h1 with rfl|rfl<;>rcases h2 with ha|ha
   {exact absurd ha h3};{exact ha};{rw[hq j];exact ha};{rw[hq j];exact absurd ha h3}
lemma b8 {n:ℕ} (M:GN n) (hM:z58 (univ:FN n) M):∃ p:Perm (Fin n),Involutive p/\b0 p=M:=by
 classical
 let f:Fin n->Fin n:=λ i=>if h:∃ e∈M,i∈e then choose (card_eq_one.mp (by rw[card_erase_of_mem (B9 h).2,(hM.1 _ (B9 h).1).1])) else i
 have h7:∀ e∈M,∀ i∈e,f i∈e/\f i≠i/\e={i,f i}:=λ e h3 i hi=>by
  have h5:∃ e'∈M,i∈e':=⟨e,h3,hi⟩
  have h0:choose h5=e:=by by_contra hb;exact Be.mp (hM.2 _ (B9 h5).1 e h3 hb) (B9 h5).2 hi
  dsimp only[f];rw[dite_eq_left h5];set e0:=choose h5;have h8:i∈e0:=(B9 h5).2
  have h1:(e0.erase i).card=1:=by rw[card_erase_of_mem h8,(hM.1 e0 (B9 h5).1).1]
  set j:=choose (card_eq_one.mp h1);have h9:e0.erase i={j}:=B9 (card_eq_one.mp h1);have ha:j∈e0.erase i:=h9▸B2 j;rw[<-h0];exact ⟨(mem_erase.mp ha).2,(mem_erase.mp ha).1,by rw[<-insert_erase h8,h9]⟩
 have h6:Involutive f:=λ i=>by
  by_cases h:∃ e∈M,i∈e
  . rcases h with ⟨e,h3,hi⟩;obtain ⟨h1,_,h4⟩:=h7 e h3 i hi;obtain ⟨h2,hb,_⟩:=h7 e h3 (f i) h1;rw[h4] at h2;simp only[B3,B4] at h2;rcases h2 with h2|h2;exact h2;exact absurd h2 hb
  {simp[f,dite_eq_right h]}
 refine ⟨Equiv.ofBijective f h6.bijective,h6,?_⟩;ext e;rw[b6]
 refine ⟨λ⟨i,hi,h4⟩=>by
  subst h4;by_cases h5:∃ e'∈M,i∈e'
  . rcases h5 with ⟨e',he',hi'⟩;obtain ⟨_,_,hq⟩:=h7 e' he' i hi';change ({i,f i}:FN n)∈M;rw[<-hq];exact he'
  . exact absurd (by simp[f,dite_eq_right h5]:f i=i) hi,
  λ h3=>by obtain ⟨i,hi⟩:=card_pos.mp (by rw[(hM.1 e h3).1];decide);obtain ⟨_,hb,hq⟩:=h7 e h3 i hi;exact ⟨i,hb,hq⟩⟩
lemma b4 {n:ℕ} (p:Perm (Fin n)) (R:FN n):b1 p (λ i=>decide (i∈R)) (λ _=>false)=true↔∃ e∈b0 p,e⊆R:=by simp only[b1,Ba,Bool.false_eq_true,and_false,false_or,or_false];refine ⟨λ⟨i,h0,hi,hpi⟩=>⟨{i,p i},(b6 p _).mpr ⟨i,h0,rfl⟩,B7.mpr ⟨hi,B8.mpr hpi⟩⟩,λ⟨e,he,hs⟩=>by rcases (b6 p e).mp he with ⟨i,h0,rfl⟩;exact ⟨i,h0,hs (B0 _ _),hs (B1 (B2 _))⟩⟩
lemma b3 {n:ℕ} (p:Perm (Fin n)) (A B:FN n):b1 p (λ i=>decide (i∈A)) (λ j=>decide (j∈B))=false↔Disjoint A B/\∀ e∈b0 p,¬(e⊆A)/\¬(e⊆B):=by simp only[b1,decide_eq_false_iff_not,not_exists,not_or,not_and,Ba];refine ⟨λ h=>⟨Be.mpr (λ i h1 h2=>(h i).1 h1 h2),λ e he=>by rcases (b6 p e).mp he with ⟨i,h0,rfl⟩;exact ⟨λ hs=>((h i).2 h0).1 (hs (B0 _ _)) (hs (B1 (B2 _))),λ hs=>((h i).2 h0).2 (hs (B0 _ _)) (hs (B1 (B2 _)))⟩⟩,λ⟨hd,ha⟩ i=>⟨λ h1 h2=>Be.mp hd h1 h2,λ h0=>by have hm:({i,p i}:FN n)∈b0 p:=(b6 p _).mpr ⟨i,h0,rfl⟩;exact ⟨λ h1 h2=>(ha _ hm).1 (B7.mpr ⟨h1,B8.mpr h2⟩),λ h1 h2=>(ha _ hm).2 (B7.mpr ⟨h1,B8.mpr h2⟩)⟩⟩⟩
lemma b2 {n:ℕ} (p:Perm (Fin n)) (hp:Involutive p): (univ.filter (λ z:Fin n×Fin n=>z.1<z.2/\b1 p (λ i=>decide (i∈({z.1,z.2}:FN n))) (λ _=>false)=true)).card=(b0 p).card:=by
 refine card_bij (λ z _=>({z.1,z.2}:FN n)) (λ z hz=>by simp only[B6,mem_univ,true_and] at hz;rcases (b4 p _).mp hz.2 with ⟨e,he,hs⟩;exact (Bb hs (by rw[((b5 p hp).1 e he).1,card_pair (ne_of_lt hz.1)]))▸he) (λ z1 h1 z2 h2 heq=>by
  simp only[B6,mem_univ,true_and] at h1 h2;have ha:z1.1∈({z2.1,z2.2}:FN n):=heq▸B0 _ _;have hb:z1.2∈({z2.1,z2.2}:FN n):=heq▸B1 (B2 _);simp only[B3,B4] at ha hb;rcases ha with ha|ha<;>rcases hb with hb|hb
  {exact absurd (ha.trans hb.symm) (ne_of_lt h1.1)};{exact Prod.ext ha hb};{exfalso;have:=h1.1;have:=h2.1;rw[ha,hb] at *;exact lt_asymm ‹_› ‹_›}
  . exact absurd (ha.trans hb.symm) (ne_of_lt h1.1))
  (λ e he=>by
   rcases (b6 p e).mp he with ⟨i,h0,rfl⟩;by_cases hl:i<p i;{exact ⟨(i,p i),B6.mpr ⟨mem_univ _,hl,(b4 p _).mpr ⟨{i,p i},he,Subset.rfl⟩⟩,rfl⟩}
   . exact ⟨(p i,i),B6.mpr ⟨mem_univ _,lt_of_le_of_ne (le_of_not_gt hl) h0,(b4 p _).mpr ⟨{i,p i},he,by rw[Bd]⟩⟩,Bd _ _⟩)
lemma b9 {n:ℕ} {p q:Perm (Fin n)} (hp:Involutive p) (hq:Involutive q) (hf:b1 p=b1 q):b0 p=b0 q:=by
 ext e;have h0:∀ a b:Perm (Fin n),Involutive a->Involutive b->b1 a=b1 b->e∈b0 a->e∈b0 b:=λ a b _ hb hfn he=>by
  rcases (b6 a e).mp he with ⟨i,h1,rfl⟩
  have ho:b1 b (λ x=>decide (x∈({i,a i}:FN n))) (λ _=>false)=true:=by rw[<-hfn];exact (b4 a _).mpr ⟨{i,a i},he,Subset.rfl⟩
  rcases (b4 b _).mp ho with ⟨e',he',hs⟩;exact (Bb hs (by rw[((b5 b hb).1 e' he').1,card_pair (Ne.symm h1)]))▸he'
 exact ⟨h0 p q hp hq hf,h0 q p hq hp hf.symm⟩
theorem hist_eq_histM (n:ℕ) (hn:2<=n) (pos:List (FN n)) (neg:List (FN n×FN n)) (s:ℕ):
 let Fn:=(Fin n->Bool)->(Fin n->Bool)->Bool;let obs:=λ (f:Fn) (R S:FN n)=>f (λ i=>decide (i∈R)) (λ j=>decide (j∈S))
 let fits:=λ f:Fn=>(∃ C:PEqualNP.CircuitLowerBounds.Circuit,PEqualNP.MetaComplexity.Monotone2 C/\C.size+1<=2*n/\
  PEqualNP.Represents.Represents (λ i j:Fin n=>decide (i=j)) C/\∀ x y,f x y=C.eval (List.ofFn x++List.ofFn y))/\
  (∀ R∈pos,obs f R ∅=true)/\(∀ z∈neg,obs f z.1 z.2=false)
 let size:=λ f:Fn=>(univ.filter (λ z:Fin n×Fin n=>z.1<z.2/\obs f {z.1,z.2} ∅=true)).card
 Nat.card {f:Fn // fits f/\size f=s}=histM n pos neg s:=by
 intro Fn obs fits size;set SM:=(z57 (univ:FN n)).filter (λ M=>M.card=s/\(∀ R∈pos,∃ e∈M,e⊆R)/\(∀ z∈neg,Disjoint z.1 z.2/\∀ e∈M,¬(e⊆z.1)/\¬(e⊆z.2)))
 have hmS:∀ M,M∈SM↔M∈z57 (univ:FN n)/\M.card=s/\(∀ R∈pos,∃ e∈M,e⊆R)/\(∀ z∈neg,Disjoint z.1 z.2/\∀ e∈M,¬(e⊆z.1)/\¬(e⊆z.2)):=λ _=>by simp[SM]
 have hoE:∀(f:Fn) (R:FN n),obs f R ∅=f (λ i=>decide (i∈R)) (λ _=>false):=λ _ _=>by simp[obs]
 have heqF:∀ f:Fn,(fits f/\size f=s)↔∃ p:Perm (Fin n),Involutive p/\f=b1 p/\b0 p∈SM:=λ f=>
  ⟨λ⟨⟨hC,hp,hn'⟩,hs⟩=>by
   rcases (Circuits.L8_thm n hn f).mp hC with ⟨p,⟨hi,hf⟩,_⟩;have:f=b1 p:=funext λ x=>funext λ y=>hf x y;subst this
   exact ⟨p,hi,rfl,(hmS _).mpr ⟨z0.mpr (b5 p hi),by rw[<-b2 p hi];simpa only[size,hoE] using hs,λ R hR=>(b4 p R).mp (by simpa only[hoE] using hp R hR),λ z hz=>(b3 p z.1 z.2).mp (hn' z hz)⟩⟩,
   λ⟨p,hi,hfp,hm⟩=>by
    subst hfp;rcases (hmS _).mp hm with ⟨_,hc,hp,hn'⟩;have hC:=(Circuits.L8_thm n hn (b1 p)).mpr ⟨p,⟨hi,λ _ _=>rfl⟩,λ q ⟨hq,hfq⟩=>b7 hq hi (b9 hq hi (funext λ x=>funext λ y=>(hfq x y).symm))⟩
    exact ⟨⟨hC,λ R hR=>by simpa only[hoE] using (b4 p R).mpr (hp R hR),λ z hz=>(b3 p z.1 z.2).mpr (hn' z hz)⟩,by simpa only[size,hoE,b2 p hi] using hc⟩⟩
 classical
 have hbij:Function.Bijective (λ M:{M // M∈SM}=>let p:=choose (b8 M.1 (z0.mp ((hmS M.1).mp M.2).1))
  (⟨b1 p,(heqF _).mpr ⟨p,(B9 (b8 M.1 (z0.mp ((hmS M.1).mp M.2).1))).1,rfl,(B9 (b8 M.1 (z0.mp ((hmS M.1).mp M.2).1))).2.symm▸M.2⟩⟩:{f:Fn // fits f/\size f=s})):=
  ⟨λ M1 M2 h=>by
   have s1:=B9 (b8 M1.1 (z0.mp ((hmS M1.1).mp M1.2).1));have s2:=B9 (b8 M2.1 (z0.mp ((hmS M2.1).mp M2.2).1))
   exact Subtype.ext (s1.2.symm.trans ((b9 s1.1 s2.1 (congrArg Subtype.val h)).trans s2.2)),
   λ⟨f,hf⟩=>by
    rcases (heqF f).mp hf with ⟨p,hi,rfl,hm⟩;refine ⟨⟨b0 p,hm⟩,Subtype.ext ?_⟩;have s1:=B9 (b8 (b0 p) (z0.mp ((hmS _).mp hm).1))
    dsimp only;rw[b7 s1.1 hi s1.2]⟩
 rw[<-Nat.card_congr (Equiv.ofBijective _ hbij),Nat.card_eq_fintype_card,Fintype.card_coe];rfl
end Part0Bridge
end P0B
open P0B (hist_eq_histM)
def mvBoolStep (k:ℕ) (a:Fin k->Bool) (w:Fin k->Fin k->Bool) (p:Fin k->Fin k->ℕ->Bool):Fin k->Fin k->ℕ->Bool:=λ h u d=>xor (if h<u then (List.finRange k).foldl (λ c v=>xor c (if v=u then (p h v d&&a v) else if d=0 then false else (p h v (d-1)&&w v u))) false else false) (if h=u then (List.finRange k).foldl (λ c q=>if q<h then (List.finRange k).foldl (λ e v=>xor e (if v=q then (p q v d&&a v) else if d=0 then false else (p q v (d-1)&&w v q))) c else c) false else false)
def mvBoolDP (k:ℕ) (a:Fin k->Bool) (w:Fin k->Fin k->Bool):ℕ->Fin k->Fin k->ℕ->Bool
 | 0=>λ h u d=>decide (h=u/\d=0)
 | t+1=>mvBoolStep k a w (mvBoolDP k a w t)
def mvBoolDet (k:ℕ) (a:Fin k->Bool) (w:Fin k->Fin k->Bool) (d:ℕ):Bool:=if k=0 then decide (d=0) else (List.finRange k).foldl (λ c h=>(List.finRange k).foldl (λ e v=>xor e (if v=h then (mvBoolDP k a w (k-1) h v d&&a v) else if d=0 then false else (mvBoolDP k a w (k-1) h v (d-1)&&w v h))) c) false
namespace P1
alias L0:=Finset.mem_filter
alias L1:=List.mem_cons_self
alias L2:=List.mem_cons_of_mem
alias L3:=List.mem_cons
alias L4:=List.flatten_cons
alias L5:=List.nodup_append
alias L6:=Finset.mem_univ
alias L7:=Finset.sum_congr
alias L9:=List.mem_flatten
alias La:=List.flatMap_cons
alias Lb:=List.filterMap_cons
alias Lc:=List.cons_append
alias Ld:=List.mem_map
alias Le:=List.map_cons
alias Lg:=List.append_assoc
alias Lh:=Polynomial.lcoeff_apply
alias Li:=List.pairwise_cons
alias Lj:=Function.iterate_add_apply
alias Lk:=Option.some.injEq
alias Ll:=List.mem_append
alias Lq:=List.length_append
alias Lu:=List.mem_filterMap
alias Lv:=List.filterMap_append
alias Lw:=List.pairwise_append
alias Lx:=List.nodup_cons
open Matrix Polynomial Finset
open List (ofFn)
open Equiv (Perm)
private abbrev Z2:=ZMod 2
private abbrev PZ:=Polynomial Z2
private abbrev Pk (k:ℕ):=Fin k×Fin k
private abbrev Lf (k:ℕ):=List (Fin k)
private abbrev LL (k:ℕ):=List (Lf k)
private abbrev LP (k:ℕ):=List (Pk k)
private abbrev Bk (k:ℕ):=Fin k->Bool
private abbrev fr:=List.finRange
alias J0:=mem_filter
alias J1:=mem_univ
alias J2:=sum_congr
alias J3:=prod_congr
alias J4:=mem_insert
alias J5:=mem_singleton
alias J6:=mem_biUnion
alias J8:=mem_powerset
alias J9:=mem_erase
alias Ja:=Option.some.inj
alias Jb:=List.Perm.append_left
alias Jc:=List.Perm.append_right
alias Jd:=List.length_map
alias Jf:=List.getElem_map
alias Jg:=List.mem_range
alias Ji:=List.reverse_cons
alias Jj:=List.getElem_append_left
alias Jk:=List.getElem_append_right
alias Jl:=ite_eq_left
alias Jm:=ite_eq_right
alias Ly:=Nat.mod_lt
alias Lz:=List.nil_append
alias K0:=Nat.succ_pos
alias K1:=List.getElem_idxOf
alias K2:=Nat.mod_eq_of_lt
alias K3:=List.getElem?_eq_getElem
alias K4:=List.idxOf_lt_length_iff
alias K5:=List.mem_reverse
alias K6:=List.ofFn_succ
alias K8:=List.flatten_append
alias K9:=List.perm_ext_iff_of_nodup
alias Ka:=Function.iterate_succ_apply'
alias Kb:=List.nodup_flatten
def v0 (b:Bool):ZMod 2:=if b then 1 else 0
lemma v1 (x y:Bool):v0 (xor x y)=v0 x+v0 y:=by cases x<;>cases y<;>decide
lemma v2 (x y:Bool):v0 (x&&y)=v0 x*v0 y:=by cases x<;>cases y<;>decide
lemma v3 {α:Type*} (l:List α) (f:α->Bool) (init:Bool):v0 (l.foldl (λ acc x=>xor acc (f x)) init)=v0 init+(l.map (λ x=>v0 (f x))).sum:=by induction l generalizing init with| nil=>simp| cons _ _ ih=>simp only[List.foldl_cons,Le,List.sum_cons,ih,v1,add_assoc]
noncomputable section
private abbrev J:=Bool
private abbrev O:=Option
private abbrev G:=List
private abbrev W:=Finset
open Fin (last)
open List (Perm Pairwise head?)
alias Pr:=List.Perm.refl
alias Fa0:=List.flatMap_append
lemma v4 {α R:Type*} [DecidableEq α] [AddCommMonoid R] (h2:∀ x:R,x+x=0) (S:W α) (f:α->R) (g:α->α) (h1:∀ x∈S,g x∈S) (h0:∀ x∈S,g (g x)=x) (hne:∀ x∈S,g x≠x) (hwt:∀ x∈S,f (g x)=f x):∑ x∈S,f x=0:=by
 induction S using strongInduction with
 | H S ih=>
  by_cases he:S=∅;{subst he;simp}
  . obtain ⟨a,ha⟩:=nonempty_iff_ne_empty.mpr he
    let S':=(S.erase a).erase (g a);have h3:S'⊂S:=Finset.ssubset_iff_subset_ne.mpr ⟨(erase_subset _ _).trans (erase_subset _ _),λ e=>(J9.mp (J9.mp (e.symm▸ha)).2).1 rfl⟩
    have hs':∑ x∈S',f x=0:=ih S' h3 (λ x hx=>by
     have hx1:=J9.mp hx;have hx2:=J9.mp hx1.2
     exact J9.mpr ⟨λ h=>hx2.1 (by rw[<-h0 x hx2.2,h,h0 a ha]),J9.mpr ⟨λ h=>hx1.1 (by rw[<-h0 x hx2.2,h]),h1 x hx2.2⟩⟩)
     (λ x hx=>h0 x (J9.mp (J9.mp hx).2).2)
     (λ x hx=>hne x (J9.mp (J9.mp hx).2).2)
     (λ x hx=>hwt x (J9.mp (J9.mp hx).2).2)
    rw[<-add_sum_erase S f ha,<-add_sum_erase (S.erase a) f (J9.mpr ⟨hne a ha,h1 a ha⟩),hs',add_zero,hwt a ha,h2]
lemma v5 (p:PZ):p+p=0:=by ext n;simp only[coeff_add,coeff_zero];exact (by decide:∀ c:Z2,c+c=0) _
lemma v6 (c:Z2):c*c=c:=by revert c;decide
lemma v7 {k:ℕ} {R:Type*} [Ring R] (h2:∀ x:R,x+x=0) (σ:Perm (Fin k)) (x:R):Equiv.Perm.sign σ•x=x:=by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h| h;{simp[h]};{rw[h,Units.smul_def,Units.val_neg,Units.val_one,neg_smul,one_smul];exact neg_eq_iff_add_eq_zero.mpr (h2 x)}
def v8 {k:ℕ} (a:Fin k->Z2) (w:Fin k->Fin k->Z2):Matrix (Fin k) (Fin k) (PZ):=λ i j=>if i=j then C (a i) else C (w i j)*X
lemma v9 {k:ℕ} (a:Fin k->Z2) (w:Fin k->Fin k->Z2) (h0:∀ i j,w i j=w j i) (i j:Fin k):v8 a w i j=v8 a w j i:=by unfold v8;by_cases h:i=j;{subst h;rfl};{simp[h,Ne.symm h,h0 i j]}
def va (k:ℕ):W (Pk k):=(univ ×ˢ univ).filter (λ z=>z.1<z.2)
def edgeVerts {k:ℕ} (z:Pk k):Finset (Fin k):={z.1,z.2}
def goodMatchings (k:ℕ):Finset (Finset (Pk k)):=(va k).powerset.filter (λ Q=>∀ g∈Q,∀ h∈Q,g≠h->Disjoint (edgeVerts g) (edgeVerts h))
lemma vb {k:ℕ} (a:Fin k->Z2) (w:Fin k->Fin k->Z2) (hl:∀ i j,w i j=w j i):det (v8 a w)=∑ Q∈goodMatchings k,C ((∏ i∈univ \ Q.biUnion edgeVerts,a i)*(∏ z∈Q,w z.1 z.2))*X ^ (2*Q.card):=by
 classical
 rw[det_apply,J2 rfl λ σ _=>v7 v5 σ _];let Invol:=(univ:W (Perm (Fin k))).filter (λ σ=>σ*σ=1);let NonInvol:=(univ:W (Perm (Fin k))).filter (λ σ=>¬σ*σ=1);rw[<-sum_filter_add_sum_filter_not univ (λ σ:Perm (Fin k)=>σ*σ=1)];have hf:∑ σ∈NonInvol,∏ i:Fin k,v8 a w (σ i) i=0:=v4 v5 NonInvol _ Inv.inv (λ σ hσ=>J0.mpr ⟨J1 _,λ h=>(J0.mp hσ).2 (by simpa[mul_assoc] using congrArg (σ*·*σ) h.symm)⟩) (λ σ _=>inv_inv σ) (λ σ hσ e=>(J0.mp hσ).2 ((congrArg (·*σ) e.symm).trans (inv_mul_cancel σ))) (λ σ _=>(Equiv.prod_comp σ _).symm.trans (J3 rfl λ j _=>by simp[v9 a w hl j (σ j)]));change (∑ σ∈Invol,_)+(∑ σ∈NonInvol,_)=_;rw[hf,add_zero];let toQ:Perm (Fin k)->W (Pk k):=λ σ=>(va k).filter (λ z=>σ z.1=z.2)
 have hd:∀ σ∈Invol,∀ x,σ (σ x)=x:=λ σ hσ x=>by simpa using Equiv.Perm.ext_iff.mp (J0.mp hσ).2 x
 have hn:∀ σ∈Invol,toQ σ∈goodMatchings k:=λ σ hσ=>by
  refine J0.mpr ⟨J8.mpr (filter_subset _ _),λ g hg h hh hne=>?_⟩
  rcases J0.mp hg with ⟨hgE,hgσ⟩;rcases J0.mp hh with ⟨hhE,hhσ⟩;have hb:=(J0.mp hgE).2;have hc:=(J0.mp hhE).2;rw[disjoint_left];intro x hxg hxh;simp only[edgeVerts,J4,J5] at hxg hxh;rcases hxg with rfl| rfl<;>rcases hxh with h1| h2;{exact hne (Prod.ext h1 (by rw[<-hgσ,<-hhσ,h1]))};{exact lt_irrefl _ (lt_trans (h2▸hc) ((hgσ.symm.trans (by rw[h2,<-hhσ,hd σ hσ]))▸hb))};{exact lt_irrefl _ (lt_trans (h1▸hb) ((hhσ.symm.trans (by rw[<-h1,<-hgσ,hd σ hσ]))▸hc))};{exact hne (Prod.ext (by rw[<-hd σ hσ g.1,hgσ,h2,<-hhσ,hd σ hσ]) h2)}
 refine sum_bij (λ σ _=>toQ σ) hn (λ σ₁ h1 σ₂ h2 heq=>?_) (λ Q hQ=>?_) (λ σ hσ=>?_)
 . have hlt:∀ a b:Fin k,a<b->(σ₁ a=b↔σ₂ a=b):=λ a b hab=>by
    have ha:(a,b)∈va k:=J0.mpr ⟨mem_product.mpr ⟨J1 _,J1 _⟩,hab⟩;simpa[toQ,ha] using Finset.ext_iff.mp heq (a,b)
   refine Equiv.Perm.ext λ x=>?_
   rcases lt_trichotomy x (σ₁ x) with h| h| h;{exact ((hlt _ _ h).mp rfl).symm}
   . rcases lt_trichotomy x (σ₂ x) with h2'| h2'| h2'
     {exact absurd ((hlt _ _ h2').mpr rfl) (h▸ne_of_lt h2')};{exact h.symm.trans h2'};{exact (by rw[<-hd σ₁ h1 (σ₂ x),(hlt _ _ h2').mpr (hd σ₂ h2 x)]:σ₂ x=σ₁ x).symm}
   {have h2':σ₂ (σ₁ x)=x:=(hlt _ _ h).mp (hd σ₁ h1 x);exact ((congrArg σ₂ h2'.symm).trans (hd σ₂ h2 (σ₁ x))).symm}
 . rcases J0.mp hQ with ⟨h3,h0⟩
   let f:Fin k->Fin k:=λ x=>
    if h:∃ z∈Q,z.1=x then (Classical.choose h).2
    else if h2:∃ z∈Q,z.2=x then (Classical.choose h2).1 else x
   have h7:∀ z∈Q,f z.1=z.2/\f z.2=z.1:=λ z hz=>by
    have h1:∃ w∈Q,w.1=z.1:=⟨z,hz,rfl⟩;have hc1:=Classical.choose_spec h1
    have h4:Classical.choose h1=z:=by by_contra hne;exact disjoint_left.mp (h0 _ hc1.1 _ hz hne) (by simp[edgeVerts,hc1.2]:z.1∈edgeVerts _) (by simp[edgeVerts])
    have hj:¬∃ w∈Q,w.1=z.2:=λ⟨w,hw,hw1⟩=>by
     by_cases heq:w=z;{exact ne_of_lt (J0.mp (J8.mp h3 hz)).2 (heq▸hw1)};{exact disjoint_left.mp (h0 w hw z hz heq) (by simp[edgeVerts,hw1]:z.2∈edgeVerts _) (by simp[edgeVerts])}
    have h2:∃ w∈Q,w.2=z.2:=⟨z,hz,rfl⟩;have hc2:=Classical.choose_spec h2
    have h5:Classical.choose h2=z:=by by_contra hne;exact disjoint_left.mp (h0 _ hc2.1 _ hz hne) (by simp[edgeVerts,hc2.2]:z.2∈edgeVerts _) (by simp[edgeVerts])
    exact ⟨by simp only[f,h1,↓reduceDIte,h4],by simp only[f,hj,h2,↓reduceDIte,h5]⟩
   have h6:∀ x,x∉Q.biUnion edgeVerts->f x=x:=λ x hx=>by
    have h1:¬∃ z∈Q,z.1=x:=λ⟨z,hz,e⟩=>hx (J6.mpr ⟨z,hz,by simp[edgeVerts,e]⟩);have h2:¬∃ z∈Q,z.2=x:=λ⟨z,hz,e⟩=>hx (J6.mpr ⟨z,hz,by simp[edgeVerts,e]⟩);simp only[f,h1,h2,↓reduceDIte]
   have h8:Function.Involutive f:=λ x=>by
    by_cases hx:x∈Q.biUnion edgeVerts
    . rcases J6.mp hx with ⟨z,hz,hxz⟩;simp only[edgeVerts,J4,J5] at hxz;rcases hxz with rfl| rfl
      {rw[(h7 z hz).1,(h7 z hz).2]};{rw[(h7 z hz).2,(h7 z hz).1]}
    {rw[h6 x hx,h6 x hx]}
   refine ⟨h8.toPerm f,J0.mpr ⟨J1 _,Equiv.Perm.ext λ x=>h8 x⟩,?_⟩;ext z;simp only[toQ,J0];refine ⟨λ⟨hzE,hzσ⟩=>?_,λ hz=>⟨J8.mp h3 hz,(h7 z hz).1⟩⟩;have hlt:=(J0.mp hzE).2
   by_cases hx:z.1∈Q.biUnion edgeVerts
   . rcases J6.mp hx with ⟨w,hw,hxw⟩;simp only[edgeVerts,J4,J5] at hxw;rcases hxw with h1| h2
     {exact (Prod.ext h1 (hzσ.symm.trans (h1▸(h7 w hw).1)))▸hw};{exact absurd (lt_trans hlt (by rw[<-hzσ,h2];change f w.2<w.2;rw[(h7 w hw).2];exact (J0.mp (J8.mp h3 hw)).2)) (lt_irrefl _)}
   {exact absurd (h6 z.1 hx▸hzσ) (ne_of_lt hlt)}
 . let Q:=toQ σ;let V:=Q.biUnion edgeVerts
   rw[show (∏ i:Fin k,v8 a w (σ i) i)=(∏ i∈univ \ V,v8 a w (σ i) i)*(∏ i∈V,v8 a w (σ i) i) by
    rw[<-prod_union sdiff_disjoint,sdiff_union_of_subset (subset_univ V)]]
   have h9:∏ i∈univ \ V,v8 a w (σ i) i=C (∏ i∈univ \ V,a i):=by
    rw[map_prod];refine J3 rfl λ i hi=>?_
    have hk:i∉V:=(mem_sdiff.mp hi).2
    have hσi:σ i=i:=by rcases lt_trichotomy i (σ i) with hlt| heq| hgt;{exfalso;have hz:(i,σ i)∈Q:=J0.mpr ⟨J0.mpr ⟨mem_product.mpr ⟨J1 _,J1 _⟩,hlt⟩,rfl⟩;exact hk (J6.mpr ⟨(i,σ i),hz,by simp[edgeVerts]⟩)};{exact heq.symm};{exfalso;have hz:(σ i,i)∈Q:=J0.mpr ⟨J0.mpr ⟨mem_product.mpr ⟨J1 _,J1 _⟩,hgt⟩,hd σ hσ i⟩;exact hk (J6.mpr ⟨(σ i,i),hz,by simp[edgeVerts]⟩)}
    simp[v8,hσi]
   have he:∏ i∈V,v8 a w (σ i) i=C (∏ z∈Q,w z.1 z.2)*X ^ (2*Q.card):=by
    rw[prod_biUnion (λ g hg h hh hne=>(J0.mp (hn σ hσ)).2 g hg h hh hne)]
    have hm:∀ z∈Q,∏ i∈edgeVerts z,v8 a w (σ i) i=C (w z.1 z.2)*X ^ 2:=λ z hz=>by
     rcases J0.mp hz with ⟨hzE,hzσ⟩;have hne:=ne_of_lt (J0.mp hzE).2
     have hσ2:σ z.2=z.1:=by rw[<-hzσ,hd σ hσ]
     rw[edgeVerts,prod_pair hne];simp only[v8,hzσ,hσ2,hne,hne.symm,↓reduceIte,hl z.2 z.1];rw[show C (w z.1 z.2)*X*(C (w z.1 z.2)*X)=C (w z.1 z.2*w z.1 z.2)*X ^ 2 by rw[map_mul];ring,v6]
    rw[J3 rfl hm,prod_mul_distrib,<-map_prod,prod_const,<-pow_mul]
   rw[h9,he,map_mul];ring
lemma vc {k:ℕ} (a:Fin k->Z2) (w:Fin k->Fin k->Z2) (h0:∀ i j,w i j=w j i) (m:ℕ):(det (v8 a w)).coeff (2*m)=∑ Q∈(goodMatchings k).filter (λ Q=>Q.card=m),(∏ i∈univ \ Q.biUnion edgeVerts,a i)*(∏ z∈Q,w z.1 z.2):=by
 rw[vb a w h0,<-lcoeff_apply,map_sum];simp only[lcoeff_apply];rw[sum_filter]
 refine J2 rfl λ Q _=>?_
 rw[coeff_C_mul,coeff_X_pow];by_cases h:Q.card=m<;>simp[h,show (2*m=2*Q.card)↔Q.card=m by omega]
def vd {k:ℕ} {R:Type*} [CommRing R] (M:Matrix (Fin k) (Fin k) R) (dp:Fin k->Fin k->R):Fin k->Fin k->R:=λ h u=>
 (if h<u then ∑ v:Fin k,dp h v*M v u else 0) +
 (if h=u then ∑ h'∈univ.filter (·<h),∑ v:Fin k,dp h' v*M v h' else 0)
def ve {k:ℕ} {R:Type*} [CommRing R] (M:Matrix (Fin k) (Fin k) R):ℕ->Fin k->Fin k->R
 | 0=>λ h u=>if h=u then 1 else 0
 | t+1=>vd M (ve M t)
def vf {k:ℕ} {R:Type*} [CommRing R] (M:Matrix (Fin k) (Fin k) R):R:=if k=0 then 1 else ∑ h:Fin k,∑ v:Fin k,ve M (k-1) h v*M v h
def vg {k t:ℕ} (s:Fin (t+1)->Pk k):Prop:=(s 0).2=(s 0).1/\∀ i:Fin t,((s i.succ).1=(s i.castSucc).1/\(s i.castSucc).1<(s i.succ).2)\/((s i.castSucc).1<(s i.succ).1/\(s i.succ).2=(s i.succ).1)
instance {k t:ℕ} (s:Fin (t+1)->Pk k):Decidable (vg s):=by unfold vg;infer_instance
def vh {k t:ℕ} (s:Fin (t+1)->Pk k) (i:Fin t):Pk k:=if (s i.succ).1=(s i.castSucc).1 then ((s i.castSucc).2,(s i.succ).2) else ((s i.castSucc).2,(s i.castSucc).1)
def vi {k t:ℕ} {R:Type*} [CommRing R] (M:Matrix (Fin k) (Fin k) R) (s:Fin (t+1)->Pk k):R:=∏ i:Fin t,M (vh s i).1 (vh s i).2
def vj {k:ℕ} {R:Type*} [CommRing R] (M:Matrix (Fin (k+1)) (Fin (k+1)) R) (s:Fin (k+1)->Fin (k+1)×Fin (k+1)):R:=vi M s*M (s (last k)).2 (s (last k)).1
def vk {α:Type*} {t:ℕ} (f:Fin (t+1)->α) (x:α):Fin (t+2)->α:=λ i=>if h:i.val<t+1 then f ⟨i.val,h⟩ else x
lemma vl {α:Type*} {t:ℕ} (f:Fin (t+1)->α) (x:α) (j:Fin (t+1)):vk f x j.castSucc=f j:=by simp[vk,j.isLt]
lemma vm {α:Type*} {t:ℕ} (f:Fin (t+1)->α) (x:α):vk f x (last (t+1))=x:=by simp[vk]
lemma vn {α:Type*} {t:ℕ} (f:Fin (t+1)->α) (x:α):vk f x 0=f 0:=by simp[vk]
lemma vo {α:Type*} {t:ℕ} (f:Fin (t+1)->α) (x:α) (j:Fin t):vk f x j.castSucc.succ=f j.succ:=by rw[show (j.castSucc:Fin (t+1)).succ=j.succ.castSucc by ext;simp,vl]
lemma vp {α:Type*} {t:ℕ} (f:Fin (t+1)->α) (x:α):vk f x (last t).succ=x:=by rw[show (last t).succ=last (t+1) by ext;simp,vm]
lemma vq {α:Type*} {t:ℕ} (s:Fin (t+2)->α):vk (λ j:Fin (t+1)=>s j.castSucc) (s (last (t+1)))=s:=by ext i;simp only[vk];split_ifs with h;rfl;congr 1;ext;simp;omega
lemma vr {k t:ℕ} (f:Fin (t+1)->Pk k) (p:Pk k):vg (vk f p)↔vg f/\((p.1=(f (last t)).1/\(f (last t)).1<p.2)\/((f (last t)).1<p.1/\p.2=p.1)):=by unfold vg;rw[vn];refine ⟨λ⟨h0,hall⟩=>⟨⟨h0,λ i=>by simpa only[vl,vo] using hall i.castSucc⟩,by simpa only[vl,vp] using hall (last t)⟩,λ⟨⟨h0,hall⟩,hl⟩=>⟨h0,λ i=>Fin.lastCases (by simpa only[vl,vp] using hl) (λ j=>by simpa only[vl,vo] using hall j) i⟩⟩
lemma vs {k t:ℕ} {R:Type*} [CommRing R] (M:Matrix (Fin k) (Fin k) R) (f:Fin (t+1)->Pk k) (p:Pk k):vi M (vk f p)=vi M f*(if p.1=(f (last t)).1 then M (f (last t)).2 p.2 else M (f (last t)).2 (f (last t)).1):=by
 unfold vi;rw[Fin.prod_univ_castSucc];congr 1
 . exact J3 rfl λ j _=>by simp only[vh,vl,vo]
 {simp only[vh,vl,vp];split_ifs<;>rfl}
lemma vt {k:ℕ} {R:Type*} [CommRing R] (M:Matrix (Fin k) (Fin k) R):∀(t:ℕ) (h u:Fin k),ve M t h u=∑ s∈univ.filter (λ s:Fin (t+1)->Pk k=>vg s/\s (last t)=(h,u)),vi M s:=by
 intro t;induction t with
 | zero=>
  intro h u;simp only[ve,vi,Fin.prod_univ_zero]
  by_cases hhu:h=u
  . subst hhu
    rw[show univ.filter (λ s:Fin 1->Pk k=>vg s/\s (last 0)=(h,h))={λ _=>(h,h)} by
     ext s;rw[J0,J5]
     exact ⟨λ⟨_,_,hs⟩=>funext λ i=>by rw[Fin.eq_zero i];exact hs,λ e=>e▸⟨J1 _,⟨rfl,λ i=>Fin.elim0 i⟩,rfl⟩⟩];simp
  . rw[show univ.filter (λ s:Fin 1->Pk k=>vg s/\s (last 0)=(h,u))=∅ by
     ext s;rw[J0];simp only[notMem_empty,iff_false]
     rintro ⟨_,⟨h0,_⟩,hs0⟩;exact hhu (by rw[show s 0=(h,u) from hs0] at h0;exact h0.symm)];simp[hhu]
 | succ t ih=>
  intro h u;simp only[ve,vd];let S:=univ.filter (λ s:Fin (t+2)->Pk k=>vg s/\s (last (t+1))=(h,u))
  let F:=univ.filter (λ f:Fin (t+1)->Pk k=>
   vg f/\((h=(f (last t)).1/\(f (last t)).1<u)\/((f (last t)).1<h/\u=h)))
  have h3:∑ s∈S,vi M s=∑ f∈F,vi M f*(if h=(f (last t)).1 then M (f (last t)).2 u else M (f (last t)).2 (f (last t)).1):=sum_bij (λ s _=>λ j:Fin (t+1)=>s j.castSucc) (λ s hs=>by
   rcases J0.mp hs with ⟨_,h6,hl⟩
   have hs':vk (λ j:Fin (t+1)=>s j.castSucc) (h,u)=s:=by rw[<-hl];exact vq s
   rw[<-hs',vr] at h6;exact J0.mpr ⟨J1 _,h6⟩)
   (λ s₁ h1 s₂ h2 e=>by rw[<-vq s₁,<-vq s₂,e,(J0.mp h1).2.2,(J0.mp h2).2.2])
   (λ f hf=>⟨vk f (h,u),J0.mpr ⟨J1 _,(vr f (h,u)).mpr (J0.mp hf).2,vm f (h,u)⟩,funext λ j=>vl f (h,u) j⟩)
   (λ s hs=>by
    have hs':vk (λ j:Fin (t+1)=>s j.castSucc) (h,u)=s:=by rw[<-(J0.mp hs).2.2];exact vq s
    conv_lhs=>rw[<-hs']
    exact vs M _ (h,u))
  rw[h3,<-sum_filter_add_sum_filter_not F (λ f=>h=(f (last t)).1)];congr 1
  . by_cases hlt:h<u
    . rw[Jl hlt]
      rw[J2 rfl λ v _=>by rw[ih h v,sum_mul]]
      conv_rhs=>rw[<-sum_fiberwise_of_maps_to (g:=λ f:Fin (t+1)->Pk k=>(f (last t)).2) (s:=F.filter (λ f=>h=(f (last t)).1)) (t:=univ) (λ _ _=>J1 _)]
      refine J2 rfl λ v _=>?_
      rw[show (F.filter (λ f=>h=(f (last t)).1)).filter (λ f=>(f (last t)).2=v)=univ.filter (λ f:Fin (t+1)->Pk k=>vg f/\f (last t)=(h,v)) by
       ext f;simp only[F,J0,J1,true_and]
       exact ⟨λ⟨⟨⟨hvf,_⟩,hh⟩,hv⟩=>⟨hvf,Prod.ext hh.symm hv⟩,λ⟨hvf,hfv⟩=>⟨⟨⟨hvf,Or.inl ⟨(congrArg Prod.fst hfv).symm,(congrArg Prod.fst hfv).symm▸hlt⟩⟩,(congrArg Prod.fst hfv).symm⟩,congrArg Prod.snd hfv⟩⟩]
      exact J2 rfl λ f hf=>by
       have hfv:=(J0.mp hf).2.2;have h1:h=(f (last t)).1:=(congrArg Prod.fst hfv).symm;have h2:(f (last t)).2=v:=congrArg Prod.snd hfv;simp[h1,h2]
    . rw[Jm hlt,show F.filter (λ f=>h=(f (last t)).1)=∅ by
       ext f;simp only[F,J0,J1,true_and,notMem_empty,iff_false]
       rintro ⟨⟨_,hd⟩,hh⟩;rcases hd with ⟨_,h1⟩| ⟨h1,_⟩;exact hlt (hh.symm▸h1);exact lt_irrefl h (hh.symm▸h1)];simp
  . by_cases heq:h=u
    . rw[Jl heq]
      rw[J2 rfl λ h' _=>J2 rfl λ v _=>by rw[ih h' v,sum_mul]]
      have h5:∀ f∈F.filter (λ f=>¬h=(f (last t)).1),(f (last t)).1∈univ.filter (·<h):=λ f hf=>by
       simp only[F,J0,J1,true_and] at hf ⊢;rcases hf.1.2 with ⟨hh,_⟩| ⟨hlt,_⟩;exact absurd hh hf.2;exact hlt
      conv_rhs=>rw[<-sum_fiberwise_of_maps_to (g:=λ f:Fin (t+1)->Pk k=>(f (last t)).1) h5]
      refine J2 rfl λ h' hh'=>?_
      have h4:=(J0.mp hh').2
      conv_rhs=>rw[<-sum_fiberwise_of_maps_to (g:=λ f:Fin (t+1)->Pk k=>(f (last t)).2) (s:=(F.filter (λ f=>¬h=(f (last t)).1)).filter (λ f=>(f (last t)).1=h')) (t:=univ) (λ _ _=>J1 _)]
      refine J2 rfl λ v _=>?_
      rw[show ((F.filter (λ f=>¬h=(f (last t)).1)).filter (λ f=>(f (last t)).1=h')).filter (λ f=>(f (last t)).2=v)=univ.filter (λ f:Fin (t+1)->Pk k=>vg f/\f (last t)=(h',v)) by
       ext f;simp only[F,J0,J1,true_and]
       exact ⟨λ⟨⟨⟨⟨hvf,_⟩,_⟩,h1⟩,h2⟩=>⟨hvf,Prod.ext h1 h2⟩,λ⟨hvf,hfv⟩=>⟨⟨⟨⟨hvf,Or.inr ⟨(congrArg Prod.fst hfv).symm▸h4,heq.symm⟩⟩,by rw[congrArg Prod.fst hfv];exact ne_of_gt h4⟩,congrArg Prod.fst hfv⟩,congrArg Prod.snd hfv⟩⟩]
      exact J2 rfl λ f hf=>by
       have hfv:=(J0.mp hf).2.2;have h1:(f (last t)).1=h':=congrArg Prod.fst hfv;have h2:(f (last t)).2=v:=congrArg Prod.snd hfv;have hne':h≠h':=ne_of_gt h4;simp[h1,h2,hne']
    . rw[Jm heq,show F.filter (λ f=>¬h=(f (last t)).1)=∅ by
       ext f;simp only[F,J0,J1,true_and,notMem_empty,iff_false]
       rintro ⟨⟨_,hd⟩,hne⟩;rcases hd with ⟨hh,_⟩| ⟨_,huh⟩;exact hne hh;exact heq huh.symm];simp
lemma vu {m:ℕ} {R:Type*} [CommRing R] (M:Matrix (Fin (m+1)) (Fin (m+1)) R):vf M=∑ s∈univ.filter (λ s:Fin (m+1)->Fin (m+1)×Fin (m+1)=>vg s),vj M s:=by
 unfold vf;simp only[Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,Nat.add_sub_cancel]
 have h1:∑ h:Fin (m+1),∑ v:Fin (m+1),ve M m h v*M v h=∑ h:Fin (m+1),∑ v:Fin (m+1),∑ s∈univ.filter (λ s:Fin (m+1)->Fin (m+1)×Fin (m+1)=>vg s/\s (last m)=(h,v)),vj M s:=J2 rfl λ h _=>J2 rfl λ v _=>by
  rw[vt M m h v,sum_mul]
  exact J2 rfl λ s hs=>by simp only[vj,(J0.mp hs).2.2]
 rw[h1]
 conv_rhs=>rw[<-sum_fiberwise_of_maps_to (g:=λ s:Fin (m+1)->Fin (m+1)×Fin (m+1)=>(s (last m)).1) (t:=univ) (λ _ _=>J1 _)]
 refine J2 rfl λ h _=>?_
 conv_rhs=>rw[<-sum_fiberwise_of_maps_to (g:=λ s:Fin (m+1)->Fin (m+1)×Fin (m+1)=>(s (last m)).2) (t:=univ) (λ _ _=>J1 _)]
 refine J2 rfl λ v _=>?_
 congr 1;ext s;simp only[J0,J1,true_and];exact ⟨λ⟨hvs,ha⟩=>⟨⟨hvs,congrArg Prod.fst ha⟩,congrArg Prod.snd ha⟩,λ⟨⟨hvs,h1⟩,h2⟩=>⟨hvs,Prod.ext h1 h2⟩⟩
def vv {k:ℕ} (a:Bk k) (w:Fin k->Bk k):Matrix (Fin k) (Fin k) (PZ):=λ i j=>if i=j then C (v0 (a i)) else C (v0 (w i j))*X
lemma vw {α β:Type*} (l1:G α) (l2:G β) (p:α->J) (f:α->β->J) (init:J):v0 (l1.foldl (λ acc x=>if p x then l2.foldl (λ acc2 y=>xor acc2 (f x y)) acc else acc) init)=v0 init+(l1.map (λ x=>if p x then (l2.map (λ y=>v0 (f x y))).sum else 0)).sum:=by
 induction l1 generalizing init with
 | nil=>simp
 | cons a _ ih=>
  simp only[List.foldl_cons,Le,List.sum_cons,ih]
  cases hp:p a<;>simp[v3,add_assoc]
lemma vx {k:ℕ} (a:Bk k) (w:Fin k->Bk k) (dp:Fin k->Fin k->ℕ->J) (dpP:Fin k->Fin k->PZ) (hih:∀ h v d,v0 (dp h v d)=(dpP h v).coeff d) (h u:Fin k) (d:ℕ):((fr k).map (λ v=>v0 (if v=u then (dp h v d&&a v) else if d=0 then false else (dp h v (d-1)&&w v u)))).sum=(∑ v:Fin k,dpP h v*vv a w v u).coeff d:=by
 rw[<-Fin.sum_univ_def,<-Lh,map_sum];simp only[Lh]
 refine L7 rfl λ v _=>?_
 unfold vv;by_cases hvu:v=u;{simp[hvu,v2,hih,coeff_mul_C]};{simp only[hvu,↓reduceIte];rw[show dpP h v*(C (v0 (w v u))*X)=(dpP h v*C (v0 (w v u)))*X by ring];cases d with| zero=>simp;rfl| succ d'=>simp[v2,hih,coeff_mul_X,coeff_mul_C]}
lemma vy (k:ℕ) (a:Bk k) (w:Fin k->Bk k):∀(t:ℕ) (h u:Fin k) (d:ℕ),v0 (mvBoolDP k a w t h u d)=(ve (vv a w) t h u).coeff d:=by
 intro t;induction t with
 | zero=>intro h u d;simp only[mvBoolDP,ve];by_cases hhu:h=u<;>by_cases hd:d=0<;>simp[hhu,hd,v0,coeff_one]
 | succ t ih=>
  intro h u d;simp only[mvBoolDP,mvBoolStep,ve,vd];rw[v1,coeff_add];congr 1
  . by_cases hlt:h<u
    {simp only[hlt,↓reduceIte];rw[v3,show v0 false=0 from rfl,zero_add];exact vx a w _ _ ih h u d};{simp[hlt,v0]}
  . by_cases heq:h=u
    . simp only[heq,↓reduceIte];have hf:=vw (fr k) (fr k) (λ h'=>decide (h'<u)) (λ h' v=>if v=h' then (mvBoolDP k a w t h' v d&&a v) else if d=0 then false else (mvBoolDP k a w t h' v (d-1)&&w v h')) false;simp only[decide_eq_true_eq] at hf;rw[hf,show v0 false=0 from rfl,zero_add,<-Fin.sum_univ_def,<-Lh,map_sum];simp only[Lh];rw[sum_filter]
      refine L7 rfl λ h' _=>?_
      by_cases hh':h'<u;{simp only[hh',↓reduceIte];exact vx a w _ _ ih h' h' d};{simp[hh']}
    {simp[heq,v0]}
lemma vz (k:ℕ) (a:Bk k) (w:Fin k->Bk k) (d:ℕ):v0 (mvBoolDet k a w d)=(vf (vv a w)).coeff d:=by unfold mvBoolDet vf;by_cases hk:k=0;{subst hk;by_cases hd:d=0<;>simp[hd,v0,coeff_one]};{simp only[hk,↓reduceIte];have hf:=vw (fr k) (fr k) (λ _=>true) (λ h v=>if v=h then (mvBoolDP k a w (k-1) h v d&&a v) else if d=0 then false else (mvBoolDP k a w (k-1) h v (d-1)&&w v h)) false;simp only[↓reduceIte] at hf;rw[hf,show v0 false=0 from rfl,zero_add,<-Fin.sum_univ_def,<-Lh,map_sum];simp only[Lh];exact L7 rfl λ h _=>vx a w _ _ (vy k a w (k-1)) h h d}
def y0 {k:ℕ}:Lf k->Prop
 | []=>False
 | h::r=>∀ v∈r,h<v
def y1 {k:ℕ}:Lf k->LP k
 | []=>[]
 | h::r=>(h::r).map (h,·)
def y2 {k:ℕ}:Lf k->LP k
 | []=>[]
 | h::r=>(h::r).zip (r++[h])
lemma y3 {k:ℕ} (c:Lf k):Perm (y2 (c.rotate 1)) (y2 c):=by
 cases c with
 | nil=>simp[y2]
 | cons h r=>
  cases r with
  | nil=>simp[y2]
  | cons x t=>
   rw[show (h::x::t).rotate 1=x::(t++[h]) by simp[List.rotate_cons_succ]];simp only[y2]
   rw[show (x::(t++[h])).zip ((t++[h])++[x])=(x::t).zip (t++[h])++[(h,x)] by
    rw[show x::(t++[h])=(x::t)++[h] by rfl,List.zip_append (by simp)];rfl]
   exact List.perm_append_singleton (h,x) _
lemma y4 {k:ℕ} (c:Lf k) (n:ℕ):Perm (y2 (c.rotate n)) (y2 c):=by induction n with| zero=>simp| succ n ih=>rw[<-List.rotate_rotate];exact (y3 _).trans ih
lemma y5 {k:ℕ} (a b d:Lf k) (x:Fin k) (ha:a≠[]):Perm (y2 (a++[x]++b++[x]++d)) (y2 (a++[x]++d)++y2 (x::b)):=by
 cases a with
 | nil=>exact absurd rfl ha
 | cons h a'=>
  have h1:(h::a').length=(a'++[x]).length:=by simp
  have h2:(x::b).length=(b++[x]).length:=by simp
  rw[show (h::a')++[x]++b++[x]++d=h::(a'++[x]++b++[x]++d) by simp,show (h::a')++[x]++d=h::(a'++[x]++d) by simp];simp only[y2];rw[show h::(a'++[x]++b++[x]++d)=(h::a')++((x::b)++(x::d)) by simp,show (a'++[x]++b++[x]++d)++[h]=(a'++[x])++((b++[x])++(d++[h])) by simp,show h::(a'++[x]++d)=(h::a')++(x::d) by simp,show (a'++[x]++d)++[h]=(a'++[x])++(d++[h]) by simp,List.zip_append h1,List.zip_append h2,List.zip_append h1];simpa[Lg] using Jb ((h::a').zip (a'++[x])) (List.perm_append_comm (l₁:=(x::b).zip (b++[x])) (l₂:=(x::d).zip (d++[h])))
lemma y6 {α:Type*} (l:G α):l.head?=l[0]?:=by cases l<;>rfl
lemma y7 {α:Type*} [DecidableEq α] {l:G α} (hnd:l.Nodup) {n m:ℕ} (hh:(l.rotate n).head?=(l.rotate m).head?):l.rotate n=l.rotate m:=by
 cases l with
 | nil=>simp
 | cons a t=>
  have h0:0<(a::t).length:=K0 _
  rw[<-List.rotate_mod (a::t) n,<-List.rotate_mod (a::t) m] at hh ⊢;have hn:n % (a::t).length<(a::t).length:=Ly n h0;have hm:m % (a::t).length<(a::t).length:=Ly m h0;rw[y6,y6,List.getElem?_rotate (by omega),List.getElem?_rotate (by omega)] at hh;simp only[Nat.zero_add,K2 hn,K2 hm,K3 hn,K3 hm,Lk] at hh;rw[(List.Nodup.getElem_inj_iff hnd).mp hh]
def y8 {α:Type*} [DecidableEq α] (x:α) (l:G α):G α:=l.rotate (l.idxOf x)
lemma y9 {α:Type*} [DecidableEq α] {x:α} {l:G α} (hx:x∈l):(y8 x l).head?=some x:=by have hlt:=K4.mpr hx;rw[y8,y6,List.getElem?_rotate (by omega)];simp[K2 hlt,K3 hlt,K1 hlt]
lemma ya {α:Type*} [DecidableEq α] {l:G α} (hnd:l.Nodup) {x y:α} (hy:y∈l):y8 y (y8 x l)=y8 y l:=by
 unfold y8;rw[List.rotate_rotate]
 refine y7 hnd ?_
 rw[<-List.rotate_rotate];exact (y9 (List.mem_rotate.mpr hy)).trans (y9 hy).symm
def yb {k:ℕ}:Lf k->O (Fin k)
 | []=>none
 | a::t=>some (t.foldl min a)
lemma yc {k:ℕ} (l:Lf k) (a:Fin k):(l.foldl min a=a\/l.foldl min a∈l)/\l.foldl min a<= a/\∀ u∈l,l.foldl min a<= u:=by
 induction l generalizing a with
 | nil=>exact ⟨Or.inl rfl,le_refl _,λ _ h=>by simp at h⟩
 | cons b l ih=>
  obtain ⟨h1,h2,h3⟩:=ih (min a b);refine ⟨?_,le_trans h2 (min_le_left _ _),λ u hu=>?_⟩
  . rcases h1 with h1| h1
    . rcases min_choice a b with hm| hm
      {exact Or.inl (h1.trans hm)};{exact Or.inr (by show l.foldl min (min a b)∈b::l;rw[h1,hm];exact L1)}
    {exact Or.inr (L2 _ h1)}
  . rcases L3.mp hu with rfl| hu'
    {exact le_trans h2 (min_le_right _ _)};{exact h3 u hu'}
lemma yd {k:ℕ}:∀ {l:Lf k} {m:Fin k},yb l=some m->m∈l
 | [],_,h=>by simp[yb] at h
 | a::t,m,h=>by
  cases Ja h
  rcases (yc t a).1 with h1| h1;{rw[h1];exact L1};{exact L2 _ h1}
lemma ye {k:ℕ}:∀ {l:Lf k} {m:Fin k},yb l=some m->∀ v∈l,m<= v
 | [],_,_,_,hv=>by simp at hv
 | a::t,m,h,v,hv=>by
  cases Ja h
  rcases L3.mp hv with rfl| hv';{exact (yc t v).2.1};{exact (yc t a).2.2 v hv'}
def yf {k:ℕ} (l:Lf k):Lf k:=
 match yb l with| none=>[]| some m=>y8 m l
lemma yg {k:ℕ} {l:Lf k} (hne:l≠[]) (hnd:l.Nodup):y0 (yf l):=by cases l with| nil=>exact absurd rfl hne| cons a t=>set m:=t.foldl min a;have hh:(y8 m (a::t)).head?=some m:=y9 (yd (l:=a::t) rfl);change y0 (y8 m (a::t));cases hr:y8 m (a::t) with| nil=>rw[hr] at hh;simp at hh| cons h r=>rw[hr] at hh;have hhm:h=m:=Ja hh;subst hhm;intro v hv;have hne':v≠m:=λ e=>(Lx.mp (hr▸List.nodup_rotate.mpr hnd)).1 (e▸hv);exact lt_of_le_of_ne (ye (l:=a::t) rfl v (List.mem_rotate.mp (hr▸L2 _ hv))) hne'.symm
lemma yh {k:ℕ} {c:Lf k} (hc:y0 c) (hnd:c.Nodup) (x:Fin k):yf (y8 x c)=c:=by
 cases c with
 | nil=>exact False.elim hc
 | cons h r=>
  cases hm:yb (y8 x (h::r)) with
  | none=>cases hr:y8 x (h::r) with| nil=>have:=congrArg List.length hr;simp[y8] at this| cons _ _=>rw[hr] at hm;simp[yb] at hm
  | some m=>
   have h1:m<= h:=ye hm h (List.mem_rotate.mpr L1)
   have h2:h<= m:=by
    rcases L3.mp (List.mem_rotate.mp (yd hm)) with rfl| hmr
    . exact le_refl _
    {exact le_of_lt (hc m hmr)}
   have:=le_antisymm h1 h2;subst this
   simp only[yf,hm];rw[ya hnd L1];simp[y8]
lemma yi {k:ℕ} {l:Lf k} (hnd:l.Nodup) {x:Fin k} (hx:x∈l):y8 x (yf l)=y8 x l:=by cases l with| nil=>simp at hx| cons _ _=>exact ya hnd hx
lemma yj {k:ℕ} (l:Lf k):Perm (yf l) l:=by cases l with| nil=>exact Pr _| cons _ _=>exact List.rotate_perm _ _
lemma yk {k:ℕ} (l:Lf k):Perm (y2 (yf l)) (y2 l):=by cases l with| nil=>exact Pr _| cons _ _=>exact y4 _ _
def yl {k:ℕ} (cs:LL k):Prop:=(∀ c∈cs,y0 c)/\Pairwise (·<·) (cs.filterMap head?)
lemma ym {k:ℕ} {c:Lf k} (hc:y0 c):∃ h,c.head?=some h:=by cases c with| nil=>exact False.elim hc| cons h _=>exact ⟨h,rfl⟩
lemma yn {k:ℕ} {c:Lf k} (hc:y0 c) {h:Fin k} (hh:c.head?=some h):∀ v∈c,h<= v:=by
 cases c with
 | nil=>exact False.elim hc
 | cons h' r=>
  cases Ja hh;intro v hv
  rcases L3.mp hv with rfl| hvr;exact le_refl _;exact le_of_lt (hc v hvr)
def yo {k:ℕ} (K:Lf k):LL k->LL k
 | []=>[K]
 | c::cs=>match K.head?,c.head? with
  | some hK,some hc=>if hK<hc then K::c::cs else c::yo K cs
  | _,_=>K::c::cs
lemma yp {k:ℕ} (K:Lf k) (cs:LL k):Perm (yo K cs) (K::cs):=by
 induction cs with
 | nil=>exact Pr _
 | cons c cs ih=>
  unfold yo;cases K.head?<;>cases c.head?<;>try exact Pr _
  dsimp only;split_ifs;exact Pr _;exact (List.Perm.cons c ih).trans (List.Perm.swap K c cs)
lemma yq {k:ℕ} {K:Lf k} {hK:Fin k} (hKh:K.head?=some hK) {cs:LL k} (hcs:∀ c∈cs,∃ h,c.head?=some h) (hpw:Pairwise (·<·) (cs.filterMap head?)) (hne:∀ h∈cs.filterMap head?,hK≠h):Pairwise (·<·) ((yo K cs).filterMap head?):=by
 induction cs with
 | nil=>simp[yo,hKh]
 | cons c cs ih=>
  obtain ⟨hc,hch⟩:=hcs c L1;unfold yo;rw[hKh,hch];dsimp only;simp only[Lb,hch] at hpw hne;rcases Li.mp hpw with ⟨hca,hpw'⟩
  split_ifs with hlt
  . simp only[Lb,hKh,hch]
    refine Li.mpr ⟨λ y hy=>?_,Li.mpr ⟨hca,hpw'⟩⟩
    rcases L3.mp hy with rfl| hy';exact hlt;exact lt_trans hlt (hca y hy')
  . simp only[Lb,hch]
    refine Li.mpr ⟨λ y hy=>?_,ih (λ d hd=>hcs d (L2 _ hd)) hpw' (λ h hh=>hne h (L2 _ hh))⟩
    have hp:Perm ((yo K cs).filterMap head?) (hK::cs.filterMap head?):=by simpa[Lb,hKh] using (yp K cs).filterMap head?
    rcases L3.mp (hp.subset hy) with rfl| hy';{exact lt_of_le_of_ne (not_lt.mp hlt) (hne hc L1).symm};{exact hca y hy'}
lemma yr {k:ℕ} {K:Lf k} {cs:LL k} (h0:K∉cs):(yo K cs).erase K=cs:=by
 induction cs with
 | nil=>simp[yo]
 | cons c cs ih=>
  unfold yo
  cases K.head?<;>cases c.head?;{simp};{simp};{simp};{dsimp only;split_ifs;{simp};{simp[show c≠K from λ h=>h0 (h▸L1),ih (λ h=>h0 (L2 _ h))]}}
lemma yt {k:ℕ} {K:Lf k} {hK:Fin k} (hKh:K.head?=some hK) {cs:LL k} (hcs:∀ c∈cs,∃ h,c.head?=some h) (hpw:Pairwise (·<·) (cs.filterMap head?)) (h0:K∈cs):yo K (cs.erase K)=cs:=by
 induction cs with
 | nil=>simp at h0
 | cons c cs ih=>
  obtain ⟨hc,hch⟩:=hcs c L1;simp only[Lb,hch] at hpw;rcases Li.mp hpw with ⟨hca,hpw'⟩
  by_cases hKc:K=c;{subst hKc;cases Ja (hKh.symm.trans hch);simp only[List.erase_cons_head];cases cs with| nil=>simp[yo]| cons d ds=>obtain ⟨hd,hdh⟩:=hcs d (L2 _ L1);simp[yo,hKh,hdh,hca hd (by simp[hdh])]};{have hm':=(L3.mp h0).resolve_left hKc;rw[List.erase_cons_tail (by simp[Ne.symm hKc])];unfold yo;rw[hKh,hch];have hnl:¬hK<hc:=not_lt.mpr (le_of_lt (hca hK (Lu.mpr ⟨K,hm',hKh⟩)));simp only[hnl,↓reduceIte,ih (λ d hd=>hcs d (L2 _ hd)) hpw' hm']}
def yu {k:ℕ}:LL k->O (LL k×Lf k×LL k)
 | []=>none
 | c::cs=>match yu cs with
  | some (pre,c',suf)=>some (c::pre,c',suf)
  | none=>if (c::cs).flatten.Nodup then none else some ([],c,cs)
lemma yv {k:ℕ} (cs:LL k):yu cs=none↔cs.flatten.Nodup:=by
 induction cs with
 | nil=>simp[yu]
 | cons c cs ih=>
  unfold yu;cases h:yu cs with
  | some _=>simp only[reduceCtorEq,false_iff];intro hnd;rw[L4,L5] at hnd;rw[ih.mpr hnd.2.1] at h;simp at h
  | none=>by_cases hnd:(c::cs).flatten.Nodup;{simp only[Jl hnd,true_iff];exact hnd};{simp only[Jm hnd,reduceCtorEq,false_iff];exact hnd}
lemma yw {k:ℕ} (pre:LL k) (c:Lf k) (suf:LL k) (h1:suf.flatten.Nodup) (h0:¬(c::suf).flatten.Nodup):yu (pre++c::suf)=some (pre,c,suf):=by induction pre with| nil=>simp only[Lz,yu];rw[(yv suf).mpr h1];dsimp only;rw[Jm h0]| cons a pre ih=>simp[yu,ih]
lemma yx {k:ℕ} {cs pre suf:LL k} {c:Lf k} (h:yu cs=some (pre,c,suf)):cs=pre++c::suf/\suf.flatten.Nodup/\¬(c::suf).flatten.Nodup:=by
 induction cs generalizing pre with
 | nil=>simp[yu] at h
 | cons a cs ih=>
  unfold yu at h;cases hs:yu cs with
  | some val=>rw[hs] at h;rcases val with ⟨pre',c',suf'⟩;simp only[Lk,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl,rfl⟩;obtain ⟨e,h1,h2⟩:=ih hs;exact ⟨by simp[e],h1,h2⟩
  | none=>
   rw[hs] at h;dsimp only at h;by_cases hnd:(a::cs).flatten.Nodup;{rw[Jl hnd] at h;simp at h}
   . rw[Jm hnd] at h;simp only[Lk,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl,rfl⟩;exact ⟨rfl,(yv cs).mp hs,hnd⟩
def yy {k:ℕ} (sufFlat seenRev:Lf k):Lf k->O (Lf k×Fin k×Lf k)
 | []=>none
 | x::d=>if x∈seenRev\/x∈sufFlat then some (seenRev.reverse,x,d)
  else yy sufFlat (x::seenRev) d
lemma yz {k:ℕ} (sufFlat seenRev a d:Lf k) (x:Fin k) (hnd:(seenRev.reverse++a).Nodup) (h1:∀ y∈a,y∉sufFlat) (h0:x∈seenRev.reverse++a\/x∈sufFlat):yy sufFlat seenRev (a++x::d)=some (seenRev.reverse++a,x,d):=by
 induction a generalizing seenRev with
 | nil=>simp only[Lz,List.append_nil,yy] at h0 ⊢;simp[show x∈seenRev\/x∈sufFlat by simpa[K5] using h0]
 | cons y a ih=>
  simp only[Lc,yy]
  have hny:y∉seenRev:=λ hm=>
   (L5.mp hnd).2.2 y (K5.mpr hm) y L1 rfl
  simp only[hny,h1 y L1,or_self,↓reduceIte]
  have h2:(y::seenRev).reverse++a=seenRev.reverse++y::a:=by simp
  rw[<-h2];exact ih (y::seenRev) (by rwa[h2]) (λ z hz=>h1 z (L2 _ hz)) (by rwa[h2])
lemma z0 {k:ℕ} (sufFlat seenRev c a d:Lf k) (x:Fin k) (hsn:seenRev.Nodup) (hsd:∀ y∈seenRev,y∉sufFlat) (h:yy sufFlat seenRev c=some (a,x,d)):seenRev.reverse++c=a++x::d/\a.Nodup/\(∀ y∈a,y∉sufFlat)/\(x∈a\/x∈sufFlat):=by
 induction c generalizing seenRev with
 | nil=>simp[yy] at h
 | cons y r ih=>
  unfold yy at h;split_ifs at h with hb
  . simp only[Lk,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl,rfl⟩;exact ⟨by simp,List.nodup_reverse.mpr hsn,λ z hz=>hsd z (K5.mp hz),by simpa[K5] using hb⟩
  . rcases not_or.mp hb with ⟨h1,h2⟩
    simpa[Ji,Lg] using
     ih (y::seenRev) (Lx.mpr ⟨h1,hsn⟩) (λ z hz=>by rcases L3.mp hz with rfl| hz';exact h2;exact hsd z hz') h
lemma z1 {k:ℕ} (sufFlat seenRev c:Lf k) (hsn:seenRev.Nodup) (hsd:∀ y∈seenRev,y∉sufFlat):yy sufFlat seenRev c=none↔(seenRev.reverse++c).Nodup/\∀ y∈c,y∉sufFlat:=by
 induction c generalizing seenRev with
 | nil=>simp[yy,List.nodup_reverse.mpr hsn]
 | cons y r ih=>
  unfold yy;split_ifs with hb
  . simp only[false_iff,not_and];intro hnd hd;rcases hb with h1| h2
    {exact (L5.mp hnd).2.2 y (K5.mpr h1) y L1 rfl};{exact hd y L1 h2}
  . rcases not_or.mp hb with ⟨h1,h2⟩
    rw[ih (y::seenRev) (Lx.mpr ⟨h1,hsn⟩) (λ z hz=>by rcases L3.mp hz with rfl| hz';exact h2;exact hsd z hz')];simp only[Ji,Lg,List.singleton_append];exact ⟨λ⟨a,b⟩=>⟨a,λ z hz=>by rcases L3.mp hz with rfl| hz';exact h2;exact b z hz'⟩,λ⟨a,b⟩=>⟨a,λ z hz=>b z (L2 _ hz)⟩⟩
def z2 {α:Type*} [DecidableEq α] (x:α):G α->G α×G α
 | []=>([],[])
 | y::ys=>if y=x then ([],ys) else let p:=z2 x ys;(y::p.1,p.2)
lemma z3 {α:Type*} [DecidableEq α] (x:α) (l:G α) (hx:x∈l) :
 let p:=z2 x l;l=p.1++x::p.2/\x∉p.1:=by
 induction l with
 | nil=>simp at hx
 | cons y ys ih=>
  unfold z2;split_ifs with hy
  {subst hy;simp};{obtain ⟨e,hn⟩:=ih ((L3.mp hx).resolve_left (Ne.symm hy));exact ⟨by dsimp only;rw[Lc,<-e],by simp[Ne.symm hy,hn]⟩}
lemma z4 {α:Type*} [DecidableEq α] (x:α) (a b:G α) (h0:x∉a):z2 x (a++x::b)=(a,b):=by induction a with| nil=>simp[z2]| cons y a ih=>simp[z2,show y≠x from λ h=>h0 (h▸L1),ih (λ h=>h0 (L2 _ h))]
def z5 {k:ℕ} (cs:LL k):LL k:=
 match yu cs with
 | none=>cs
 | some (pre,c,suf)=>match yy suf.flatten [] c with
  | none=>cs
  | some (a,x,d)=>
   if x∈a then let p:=z2 x a;pre++(p.1++x::d)::yo (yf (x::p.2)) suf
   else match suf.find? (λ K=>decide (x∈K)) with
    | none=>cs
    | some K=>pre++(a++y8 x K++x::d)::suf.erase K
lemma z6 {α:Type*} [DecidableEq α] {cs:G (G α)} (hnd:cs.flatten.Nodup) {K:G α} (hK:K∈cs) {x:α} (hx:x∈K):cs.find? (λ L=>decide (x∈L))=some K:=by
 induction cs with
 | nil=>simp at hK
 | cons a cs ih=>
  simp only[L4,L5] at hnd;unfold List.find?;rcases L3.mp hK with rfl| hK'
  {simp[hx]};{have hna:x∉a:=λ h=>hnd.2.2 x h x (L9.mpr ⟨K,hK',hx⟩) rfl;simp[hna,ih hnd.2.1 hK']}
lemma z7 {α:Type*} [DecidableEq α] {cs:G (G α)} (hnd:cs.flatten.Nodup) (K:G α):(cs.erase K).flatten.Nodup:=by
 induction cs with
 | nil=>simp
 | cons a cs ih=>
  simp only[L4,L5] at hnd;by_cases h:a=K;{subst h;simp[hnd.2.1]}
  . rw[List.erase_cons_tail (by simp[h]),L4,L5]
    exact ⟨hnd.1,ih hnd.2.1,λ u hu v hv=>hnd.2.2 u hu v (by
     rcases L9.mp hv with ⟨L,hL,hvL⟩
     exact L9.mpr ⟨L,List.mem_of_mem_erase hL,hvL⟩)⟩
lemma z8 {α:Type*} {l₁ l₂:G (G α)} (h:Perm l₁ l₂):Perm l₁.flatten l₂.flatten:=by induction h with| nil=>exact Pr _| cons a _ ih=>exact Jb a ih| swap a b l=>simp only[L4,<-Lg];exact Jc _ List.perm_append_comm| trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma z9 {α β:Type*} (f:α->G β) {l₁ l₂:G α} (h:Perm l₁ l₂):Perm (l₁.flatMap f) (l₂.flatMap f):=by induction h with| nil=>exact Pr _| cons a _ ih=>exact Jb (f a) ih| swap a b l=>simp only[La,<-Lg];exact Jc _ List.perm_append_comm| trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma za {k:ℕ} (cs:LL k) (rv:yl cs) (re:¬cs.flatten.Nodup):yl (z5 cs)/\¬(z5 cs).flatten.Nodup/\(z5 cs).length≠cs.length/\(z5 cs).flatten.length=cs.flatten.length/\Perm ((z5 cs).flatMap y2) (cs.flatMap y2)/\z5 (z5 cs)=cs:=by
 cases hsp:yu cs with
 | none=>exact absurd ((yv cs).mp hsp) re
 | some val=>
  rcases val with ⟨pre,c,suf⟩;obtain ⟨hw,ru,hz⟩:=yx hsp;have hr:y0 c:=rv.1 c (by rw[hw];simp);have rt:∀ L∈suf,y0 L:=λ L hL=>rv.1 L (by rw[hw];simp[hL]);have rh:∀ L∈pre,y0 L:=λ L hL=>rv.1 L (by rw[hw];simp[hL]);obtain ⟨hh,ra⟩:=ym hr
  have hs:∀ v∈c.tail,hh<v:=by cases c with| nil=>exact False.elim hr| cons h r=>cases Ja ra;exact hr
  have rj:Pairwise (·<·) ((pre++c::suf).filterMap head?):=hw▸rv.2;rw[Lv,Lb,ra] at rj;obtain ⟨rm,rl,rk⟩:=Lw.mp rj;rcases Li.mp rl with ⟨ht,rn⟩
  have rb:∀ v∈suf.flatten,hh<v:=λ v hv=>by
   rcases L9.mp hv with ⟨L,hL,hvL⟩;obtain ⟨hb,ha⟩:=ym (rt L hL);exact lt_of_lt_of_le (ht hb (Lu.mpr ⟨L,hL,ha⟩)) (yn (rt L hL) ha v hvL)
  cases hsc:yy suf.flatten [] c with
  | none=>obtain ⟨h1,h2⟩:=(z1 suf.flatten [] c List.nodup_nil (by simp)).mp hsc;exact absurd (by rw[L4,L5];exact ⟨by simpa using h1,ru,λ u hu v hv e=>h2 u hu (e▸hv)⟩) hz
  | some val2=>
   rcases val2 with ⟨a,x,d⟩;obtain ⟨hq,hf,hc,rx⟩:=z0 suf.flatten [] c a d x List.nodup_nil (by simp) hsc;simp only[List.reverse_nil,Lz] at hq
   have hg:a≠[]:=by
    rintro rfl;simp only[Lz] at hq
    have hx:x=hh:=by rw[hq] at ra;simpa using ra
    exact rx.elim (by simp) (λ h=>lt_irrefl hh (hx▸rb x h))
   have hd:a.head?=some hh:=by cases a with| nil=>exact absurd rfl hg| cons _ _=>rw[hq] at ra;simpa using ra
   have rc:z5 cs=if x∈a then
    let p:=z2 x a;pre++(p.1++x::d)::yo (yf (x::p.2)) suf
    else match suf.find? (λ K=>decide (x∈K)) with
     | none=>cs| some K=>pre++(a++y8 x K++x::d)::suf.erase K:=by
    unfold z5;rw[hsp];dsimp only;rw[hsc]
   by_cases hxa:x∈a
   . rw[Jl hxa] at rc;dsimp only at rc;set p:=z2 x a;obtain ⟨hi,ry⟩:=z3 x a hxa;change a=p.1++x::p.2 at hi;change x∉p.1 at ry;set c':=p.1++x::d;set K:=yf (x::p.2);set suf':=yo K suf;change z5 cs=pre++c'::suf' at rc
     have rg:p.1≠[]:=λ hp0=>by
      have hx:x=hh:=by rw[hi,hp0] at hd;simpa using hd
      have hxt:x∈c.tail:=by rw[hq];cases a with| nil=>exact absurd rfl hg| cons _ _=>simp
      exact lt_irrefl x (hx▸hs x hxt)
     have hl:c'.head?=some hh:=by cases hp1:p.1 with| nil=>exact absurd hp1 rg| cons _ _=>rw[hi,hp1] at hd;simpa[c',hp1] using hd
     have hn:y0 c':=by
      cases hp1:p.1 with
      | nil=>exact absurd hp1 rg
      | cons y ys=>
       have hy:y=hh:=by have h1:=hl;simp[c',hp1] at h1;exact h1
       subst hy;rw[show c'=y::(ys++x::d) by simp[c',hp1]];intro v hv;exact hs v (by rw[hq,hi,hp1];simp only[Lc,List.tail_cons,Ll,L3] at hv ⊢;tauto)
     have r0:(x::p.2).Nodup:=(L5.mp (hi▸hf)).2.1;have h6:y0 K:=yg (by simp) r0;obtain ⟨hKh,h9⟩:=ym h6;have hKp:=yj (x::p.2);have h0:∀ v∈K,v∉suf.flatten:=λ v hv=>hc v (by rw[hi];exact List.mem_append_right _ (hKp.subset hv))
     have h5:hh<hKh:=hs hKh (by
      rw[hq,hi];cases hp1:p.1 with
      | nil=>exact absurd hp1 rg
      | cons _ _=>simp only[Lc,List.tail_cons,Ll];exact Or.inl (Or.inr (hKp.subset (List.mem_of_head? h9))))
     have hpf:Perm suf'.flatten (K::suf).flatten:=z8 (yp K suf)
     have rs:suf'.flatten.Nodup:=by rw[hpf.nodup_iff,L4,L5];exact ⟨hKp.nodup_iff.mpr r0,ru,λ u hu v hv e=>h0 u hu (e▸hv)⟩
     have hxK:x∈K:=hKp.symm.subset L1;have hKs:K∈suf':=(yp K suf).symm.subset L1;have hxs':x∈suf'.flatten:=L9.mpr ⟨K,hKs,hxK⟩
     have hp:¬(c'::suf').flatten.Nodup:=λ h=>
      (L5.mp (by rwa[L4] at h)).2.2 x (by simp[c']) x hxs' rfl
     refine ⟨?_,?_,?_,?_,?_,?_⟩
     . rw[rc];refine ⟨λ L hL=>?_,?_⟩
       . simp only[Ll,L3] at hL;rcases hL with h1| rfl| h2
         {exact rh L h1};{exact hn}
         . rcases L3.mp ((yp K suf).subset h2) with rfl| h2'
           {exact h6};{exact rt L h2'}
       . rw[Lv,Lb,hl]
         have h8:∀ h∈suf.filterMap head?,hKh≠h:=λ h hh' e=>by
          rcases Lu.mp hh' with ⟨L,hL,hLh⟩;exact h0 hKh (List.mem_of_head? h9) (e▸L9.mpr ⟨L,hL,List.mem_of_head? hLh⟩)
         have hph:Perm (suf'.filterMap head?) (hKh::suf.filterMap head?):=by simpa[Lb,h9] using (yp K suf).filterMap head?
         refine Lw.mpr ⟨rm,Li.mpr ⟨λ h hh'=>?_,yq h9 (λ L hL=>ym (rt L hL)) rn h8⟩,λ h₁ h1 h₂ h2=>?_⟩
         . rcases L3.mp (hph.subset hh') with rfl| hh'';exact h5;exact ht h hh''
         . rcases L3.mp h2 with he| h2'
           {exact he▸rk h₁ h1 hh L1}
           . rcases L3.mp (hph.subset h2') with he| h2''
             {exact he▸lt_trans (rk h₁ h1 hh L1) h5};{exact rk h₁ h1 h₂ (L2 _ h2'')}
     {rw[rc,K8,L5];exact λ h=>hp h.2.1}
     . rw[rc,hw]
       have h1:suf'.length=suf.length+1:=by simpa using (yp K suf).length_eq
       simp only[Lq,List.length_cons,h1];omega
     . rw[rc,hw]
       have h1:suf'.flatten.length=K.length+suf.flatten.length:=by simpa[L4] using hpf.length_eq
       have h2:K.length=(x::p.2).length:=hKp.length_eq
       have h3:c.length=p.1.length+(x::p.2).length+(x::d).length:=by rw[hq,hi];simp;omega
       have h4:c'.length=p.1.length+(x::d).length:=by simp[c']
       simp only[K8,L4,Lq,h1,h2,h3,h4];omega
     . rw[rc,hw];simp only[Fa0,La]
       refine Jb _ ?_
       have h1:Perm (suf'.flatMap y2) (y2 K++suf.flatMap y2):=by simpa[La] using z9 y2 (yp K suf)
       have h3:Perm (y2 c) (y2 c'++y2 (x::p.2)):=by rw[show c=p.1++[x]++p.2++[x]++d by rw[hq,hi];simp,show c'=p.1++[x]++d by simp[c']];exact y5 p.1 p.2 d x rg
       exact ((Jb _ h1).trans (Jb _ (Jc _ (yk _)))).trans (by rw[<-Lg];exact Jc _ h3.symm)
     . rw[rc]
       have rf:∀ y∈p.1,y∉suf'.flatten:=λ y hy hm=>by
        rw[hpf.mem_iff,L4,Ll] at hm;rcases hm with hyK| hyS
        {exact (L5.mp (hi▸hf)).2.2 y hy y (hKp.subset hyK) rfl};{exact hc y (by rw[hi];exact List.mem_append_left _ hy) hyS}
       have hsc':yy suf'.flatten [] c'=some (p.1,x,d):=by simpa[c'] using yz suf'.flatten [] p.1 d x (by simpa using (L5.mp (hi▸hf)).1) rf (Or.inr hxs')
       unfold z5;rw[yw pre c' suf' rs hp];dsimp only;rw[hsc'];dsimp only;rw[Jm ry,z6 rs hKs hxK];dsimp only;rw[show y8 x K=x::p.2 by simpa[K,y8] using yi r0 L1,yr (λ hm=>h0 x hxK (L9.mpr ⟨K,hm,hxK⟩)),hw];congr 2;rw[hq,hi]
   . have hxs:x∈suf.flatten:=rx.resolve_left hxa;rcases L9.mp hxs with ⟨K,hKs,hxK⟩;rw[Jm hxa,z6 ru hKs hxK] at rc;dsimp only at rc;set z10:=y8 x K;set c':=a++z10++x::d;set suf':=suf.erase K;change z5 cs=pre++c'::suf' at rc;have h6:=rt K hKs;obtain ⟨hKh,h9⟩:=ym h6;have h7:K.Nodup:=(Kb.mp ru).1 K hKs;have rp:z10.head?=some x:=y9 hxK
     obtain ⟨b,ro⟩:∃ b,z10=x::b:=by cases h:z10 with| nil=>rw[h] at rp;simp at rp| cons y b=>rw[h] at rp;exact ⟨b,by rw[Ja rp]⟩
     have rq:Perm z10 K:=List.rotate_perm K _
     have hl:c'.head?=some hh:=by cases ha0:a with| nil=>exact absurd ha0 hg| cons _ _=>rw[ha0] at hd;simpa[c',ha0] using hd
     have hn:y0 c':=by
      cases ha0:a with
      | nil=>exact absurd ha0 hg
      | cons y ys=>
       have hy:y=hh:=by rw[ha0] at hd;simpa using hd
       subst hy;rw[show c'=y::(ys++z10++x::d) by simp[c',ha0]];intro v hv
       simp only[Ll,L3] at hv;rcases hv with (h1| h2)| hvx| h3
       {exact hs v (by rw[hq,ha0];simp[h1])};{exact rb v (L9.mpr ⟨K,hKs,rq.subset h2⟩)};{exact hvx▸rb x hxs};{exact hs v (by rw[hq,ha0];simp[h3])}
     have rs:=z7 ru K
     have hp:¬(c'::suf').flatten.Nodup:=λ h=>by
      have ho:=(L5.mp (by rwa[L4] at h)).1;exact (L5.mp (show ((a++z10)++x::d).Nodup from ho)).2.2 x (List.mem_append_right _ (by rw[ro];exact L1)) x L1 rfl
     have ri:Perm suf (K::suf'):=List.perm_cons_erase hKs;refine ⟨?_,?_,?_,?_,?_,?_⟩
     . rw[rc];refine ⟨λ L hL=>?_,?_⟩
       . simp only[Ll,L3] at hL;rcases hL with h1| rfl| h2
         {exact rh L h1};{exact hn};{exact rt L (List.mem_of_mem_erase h2)}
       . rw[Lv,Lb,hl];have rr:=List.erase_sublist (l:=suf) (a:=K) |>.filterMap head?
         refine Lw.mpr ⟨rm,Li.mpr ⟨λ h hh'=>ht h (rr.subset hh'),rn.sublist rr⟩,λ h₁ h1 h₂ h2=>?_⟩
         rcases L3.mp h2 with he| h2';{exact he▸rk h₁ h1 hh L1};{exact rk h₁ h1 h₂ (L2 _ (rr.subset h2'))}
     {rw[rc,K8,L5];exact λ h=>hp h.2.1}
     . rw[rc,hw]
       have h1:suf.length=suf'.length+1:=by simpa using ri.length_eq
       simp only[Lq,List.length_cons,h1];omega
     . rw[rc,hw]
       have h1:suf.flatten.length=K.length+suf'.flatten.length:=by simpa[L4] using (z8 ri).length_eq
       simp only[K8,L4,Lq,h1,c',hq,rq.length_eq];simp;omega
     . rw[rc,hw];simp only[Fa0,La]
       refine Jb _ ?_
       have h1:Perm (suf.flatMap y2) (y2 K++suf'.flatMap y2):=by simpa[La] using z9 y2 ri
       have h3:Perm (y2 c') (y2 c++y2 z10):=by rw[show c'=a++[x]++b++[x]++d by simp[c',ro],show c=a++[x]++d by simp[hq],ro];exact y5 a b d x hg
       exact (Jc _ h3).trans (by
        rw[Lg]
        exact (Jb _ (Jc _ (y4 K _))).trans (Jb _ h1.symm))
     . rw[rc];have hk:(a++z10).Nodup:=L5.mpr ⟨hf,rq.nodup_iff.mpr h7,λ u hu v hv e=>hc u hu (e▸L9.mpr ⟨K,hKs,rq.subset hv⟩)⟩
       have hj:∀ y∈a++z10,y∉suf'.flatten:=λ y hy hm=>by
        rcases Ll.mp hy with hya| hyr;{exact hc y hya ((z8 ri).symm.subset (by simp[hm]))}
        . have rd:(K++suf'.flatten).Nodup:=by simpa[L4] using (z8 ri).nodup_iff.mp ru
          exact (L5.mp rd).2.2 y (rq.subset hyr) y hm rfl
       have rz:x∈a++z10:=List.mem_append_right _ (by rw[ro];exact L1)
       have hsc':yy suf'.flatten [] c'=some (a++z10,x,d):=by simpa[c'] using yz suf'.flatten [] (a++z10) d x (by simpa using hk) hj (Or.inl rz)
       unfold z5;rw[yw pre c' suf' rs hp];dsimp only;rw[hsc'];dsimp only;rw[Jl rz];rw[show z2 x (a++z10)=(a,b) by rw[ro];exact z4 x a b hxa];dsimp only;rw[show yf (x::b)=K by rw[<-ro];exact yh h6 h7 x,yt h9 (λ L hL=>ym (rt L hL)) rn hKs,<-hq,<-hw]
lemma zb {k:ℕ} (c:Lf k):(y1 c).length=c.length:=by cases c<;>simp[y1]
lemma zc {k:ℕ} (cs:LL k):(cs.flatMap y1).length=cs.flatten.length:=by induction cs with| nil=>simp| cons _ _ ih=>simp[zb,ih]
def zd {k:ℕ}:LP k->LP k
 | []=>[]
 | [(h,u)]=>[(u,h)]
 | (h,u)::(h',u')::rest=>(if h'=h then (u,u') else (u,h))::zd ((h',u')::rest)
def ze {k:ℕ} (h:Fin k):LP k->Prop
 | []=>True
 | (h',u')::rest=>((h'=h/\h<u')\/(h<h'/\u'=h'))/\ze h' rest
def zf {k:ℕ}:LP k->Prop
 | []=>True
 | (h,u)::rest=>u=h/\ze h rest
def zg {k:ℕ} (h:Fin k) (cur:Lf k):LP k->LL k
 | []=>[cur.reverse]
 | (h',u')::rest=>if h'=h then zg h (u'::cur) rest else cur.reverse::zg h' [u'] rest
def zh {k:ℕ}:LP k->LL k
 | []=>[]
 | (h,u)::rest=>zg h [u] rest
lemma zi {k:ℕ} (h:Fin k) (cur:Lf k) (hne:cur≠[]) (tail:LP k) (h0:match tail with| []=>True| (h',_)::_=>h'≠h):zd (cur.map (λ u=>(h,u))++tail)=(cur.zip (cur.tail++[h]))++zd tail:=by induction cur with| nil=>exact absurd rfl hne| cons a rest ih=>cases rest with| nil=>{cases tail with| nil=>simp[zd]| cons p _=>rcases p with ⟨h',u'⟩;simp[zd,show h'≠h from h0]}| cons _ _=>have hih:=ih (by simp);simp only[Le,Lc,zd,↓reduceIte,List.tail_cons,List.zip_cons_cons] at hih ⊢;rw[hih]
lemma zj {k:ℕ} {c:Lf k} {h:Fin k} (hh:c.head?=some h):c≠[]/\y1 c=c.map (λ u=>(h,u))/\y2 c=c.zip (c.tail++[h]):=by cases c with| nil=>simp at hh| cons x xs=>cases Ja hh;exact ⟨by simp,rfl,rfl⟩
lemma zk {k:ℕ} (h:Fin k) (cur:Lf k) (l:LP k) (hg:y0 cur.reverse) (hf:cur.reverse.head?=some h) (hl:ze h l) :
 let cs:=zg h cur l
 yl cs/\cs.head?.bind head?=some h /\
 cs.flatMap y1=cur.reverse.map (λ u=>(h,u))++l /\
 cs.flatten=cur.reverse++l.map Prod.snd /\
 cs.flatMap y2=zd (cur.reverse.map (λ u=>(h,u))++l):=by
 induction l generalizing h cur with
 | nil=>dsimp only[zg];obtain ⟨hne,hi,hh⟩:=zj hf;refine ⟨⟨by simp[hg],by simp[hf]⟩,by simp[hf],by simp[hi],by simp,?_⟩;simp only[La,List.flatMap_nil,List.append_nil,hh];simpa[zd] using (zi h cur.reverse hne [] trivial).symm
 | cons p rest ih=>
  rcases p with ⟨h',u'⟩;rcases hl with ⟨hk,hm⟩;dsimp only[zg]
  by_cases heq:h'=h
  . subst h';rw[Jl rfl];have hlt:h<u':=hk.elim And.right (λ h=>absurd h.1 (lt_irrefl _))
    have hj:(u'::cur).reverse=cur.reverse++[u']:=by simp
    have hd:(u'::cur).reverse.head?=some h:=by cases hrc:cur.reverse with| nil=>rw[hrc] at hf;simp at hf| cons _ _=>rw[hj,hrc];rw[hrc] at hf;simpa using hf
    have he:y0 (u'::cur).reverse:=by cases hrc:cur.reverse with| nil=>rw[hrc] at hf;simp at hf| cons x xs=>rw[hrc] at hf hg;cases Ja hf;rw[hj,hrc,Lc];intro v hv;rcases Ll.mp hv with h1| h2;exact hg v h1;exact (List.mem_singleton.mp h2)▸hlt
    obtain ⟨h1,h2,h3,h4,h5⟩:=ih h (u'::cur) he hd hm;exact ⟨h1,h2,by simpa[hj,Lg] using h3,by simpa[hj,Lg] using h4,by simpa[hj,Lg] using h5⟩
  . rw[Jm heq];rcases hk.resolve_left (λ h=>heq h.1) with ⟨hlt,hu'⟩;subst u'
    obtain ⟨⟨h6,hb⟩,h9,ha,h8,h7⟩:=ih h' [h'] (λ _ hv=>by simp at hv) rfl hm;obtain ⟨hne,hi,hh⟩:=zj hf;refine ⟨⟨λ c hc=>(L3.mp hc).elim (·▸hg) (h6 c),?_⟩,by simp[hf],by simp[hi,ha],by simp[h8],?_⟩;{simp only[Lb,hf];refine Li.mpr ⟨?_,hb⟩;cases hsub:zg h' [h'] rest with| nil=>simp| cons c₁ cs₁=>rw[hsub] at h9 hb;simp only[List.head?_cons,Option.bind_some] at h9;simp only[Lb,h9] at hb ⊢;rcases Li.mp hb with ⟨h0,_⟩;intro y hy;rcases L3.mp hy with rfl| hy';exact hlt;exact lt_trans hlt (h0 y hy')};{simp only[La,hh,h7];simpa[Lg] using (zi h cur.reverse hne ((h',h')::rest) heq).symm}
lemma zl {k:ℕ} (l:LP k) (hl:zf l) :
 let cs:=zh l
 yl cs/\cs.flatMap y1=l/\cs.flatten=l.map Prod.snd/\cs.flatMap y2=zd l:=by
 cases l with
 | nil=>simp[zh,yl,zd]
 | cons p rest=>
  rcases p with ⟨h,u⟩;rcases hl with ⟨hu,h0⟩;subst u
  obtain ⟨h1,_,h3,h4,h5⟩:=zk h [h] rest (λ _ hv=>by simp at hv) rfl h0;exact ⟨h1,by simpa[zh] using h3,by simpa[zh] using h4,by simpa[zh] using h5⟩
lemma zm {k:ℕ} (h:Fin k) (cur rest:Lf k) (tail:LP k) (h0:match tail with| []=>True| (h',_)::_=>h'≠h):zg h cur (rest.map (λ u=>(h,u))++tail)=(cur.reverse++rest)::zh tail:=by induction rest generalizing cur with| nil=>{cases tail with| nil=>simp[zg,zh]| cons p _=>rcases p with ⟨h',u'⟩;simp[zg,zh,show h'≠h from h0]}| cons u _ ih=>simp only[Le,Lc,zg,↓reduceIte];simpa[Ji,Lg] using ih (u::cur)
lemma zn {k:ℕ} (cs:LL k) (h:yl cs):zh (cs.flatMap y1)=cs:=by
 induction cs with
 | nil=>simp[zh]
 | cons c cs ih=>
  have hc:=h.1 c L1
  cases c with
  | nil=>exact False.elim hc
  | cons h0 rest=>
   have hpw:Pairwise (·<·) (h0::cs.filterMap head?):=by simpa[Lb] using h.2
   rcases Li.mp hpw with ⟨h2,hpw'⟩;have hv':yl cs:=⟨λ d hd=>h.1 d (L2 _ hd),hpw'⟩
   have h3:match cs.flatMap y1 with| []=>True| (h',_)::_=>h'≠h0:=by cases cs with| nil=>simp| cons c₁ _=>cases c₁ with| nil=>exact False.elim (hv'.1 [] L1)| cons h1 _=>exact ne_of_gt (h2 h1 (by simp))
   simp only[La,y1,Le,Lc,zh];rw[zm h0 [h0] rest (cs.flatMap y1) h3];simp[ih hv']
lemma zo {k:ℕ} (h:Fin k) (z10:Lf k) (hlt:∀ v∈z10,h<v) (tail:LP k) (h0:zf tail) (hgt:∀ p,tail.head?=some p->h<p.1):ze h (z10.map (λ u=>(h,u))++tail):=by induction z10 with| nil=>{cases tail with| nil=>trivial| cons p _=>rcases p with ⟨h',u'⟩;rcases h0 with ⟨hu',ht⟩;subst u';exact ⟨Or.inr ⟨hgt (h',h') rfl,rfl⟩,ht⟩}| cons u _ ih=>exact ⟨Or.inl ⟨rfl,hlt u L1⟩,ih (λ v hv=>hlt v (L2 _ hv))⟩
lemma zp {k:ℕ} (cs:LL k) (h:yl cs):zf (cs.flatMap y1):=by
 induction cs with
 | nil=>trivial
 | cons c cs ih=>
  have hc:=h.1 c L1
  cases c with
  | nil=>exact False.elim hc
  | cons h0 rest=>
   have hpw:Pairwise (·<·) (h0::cs.filterMap head?):=by simpa[Lb] using h.2
   rcases Li.mp hpw with ⟨h2,hpw'⟩;have hv':yl cs:=⟨λ d hd=>h.1 d (L2 _ hd),hpw'⟩
   have hgt:∀ p,(cs.flatMap y1).head?=some p->h0<p.1:=λ p hp=>by
    cases cs with| nil=>simp at hp| cons c₁ _=>cases c₁ with| nil=>exact False.elim (hv'.1 [] L1)| cons h1 _=>simp only[La,y1,Le,Lc,List.head?_cons,Lk] at hp;subst hp;exact h2 h1 (by simp)
   simp only[La,y1,Le,Lc];exact ⟨rfl,zo h0 rest hc (cs.flatMap y1) (ih hv') hgt⟩
lemma zq {k:ℕ} (c:Lf k):(y2 c).map Prod.fst=c:=by cases c with| nil=>rfl| cons _ _=>simp only[y2];rw[List.map_fst_zip (by simp)]
lemma zr {k:ℕ} (c:Lf k):Perm ((y2 c).map Prod.snd) c:=by cases c with| nil=>exact Pr _| cons h r=>simp only[y2];rw[List.map_snd_zip (by simp)];exact List.perm_append_singleton h r
lemma zs {k:ℕ} (cs:LL k):(cs.flatMap y2).map Prod.fst=cs.flatten:=by induction cs with| nil=>rfl| cons c cs ih=>simp[zq,ih]
lemma zt {k:ℕ} (cs:LL k):Perm ((cs.flatMap y2).map Prod.snd) cs.flatten:=by induction cs with| nil=>exact Pr _| cons c cs ih=>simp only[La,List.map_append,L4];exact List.Perm.append (zr c) ih
def zu {k:ℕ} (E:LP k) (u:Fin k):Fin k:=
 match E.find? (λ e=>decide (e.1=u)) with| some e=>e.2| none=>u
lemma zv {k:ℕ} {E:LP k} (hnd:(E.map Prod.fst).Nodup) {e:Pk k} (he:e∈E):E.find? (λ p=>decide (p.1=e.1))=some e:=by
 induction E with
 | nil=>simp at he
 | cons p E ih=>
  simp only[Le,Lx] at hnd;unfold List.find?;rcases L3.mp he with rfl| he'
  {simp};{simp[show p.1≠e.1 from λ h=>hnd.1 (h▸Ld.mpr ⟨e,he',rfl⟩),ih hnd.2 he']}
lemma zw {k:ℕ} {E:LP k} (hnd:(E.map Prod.fst).Nodup) {e:Pk k} (he:e∈E):zu E e.1=e.2:=by unfold zu;rw[zv hnd he]
lemma zx {k:ℕ} {l:Lf k} (hnd:l.Nodup) (h0:l.length=k) (u:Fin k):u∈l:=by have heq:l.toFinset=univ:=eq_univ_of_card _ (by rw[List.toFinset_card_of_nodup hnd,h0];simp);exact List.mem_toFinset.mp (heq.symm▸J1 u)
def zy {k:ℕ} (cs:LL k) (hnd:cs.flatten.Nodup) (h3:cs.flatten.length=k):Perm (Fin k):=
 let E:=cs.flatMap y2
 have h0:(E.map Prod.fst).Nodup:=by rwa[zs]
 have h4:(E.map Prod.snd).Nodup:=(zt cs).nodup_iff.mpr hnd
 Equiv.ofBijective (zu E) (Finite.injective_iff_bijective.mp λ u₁ u₂ heq=>by
  rcases Ld.mp (zs cs▸zx hnd h3 u₁) with ⟨e₁,he1,rfl⟩;rcases Ld.mp (zs cs▸zx hnd h3 u₂) with ⟨e₂,he2,rfl⟩;rw[zw h0 he1,zw h0 he2] at heq;have h1:E.idxOf e₁<E.length:=K4.mpr he1;have h2:E.idxOf e₂<E.length:=K4.mpr he2
  have hg1:(E.map Prod.snd)[E.idxOf e₁]'(by rw[Jd];exact h1)=e₁.2:=by simp only[Jf,K1 h1]
  have hg2:(E.map Prod.snd)[E.idxOf e₂]'(by rw[Jd];exact h2)=e₂.2:=by simp only[Jf,K1 h2]
  have hidx:E.idxOf e₁=E.idxOf e₂:=(List.Nodup.getElem_inj_iff h4).mp (hg1.trans (heq.trans hg2.symm))
  exact congrArg Prod.fst (by rw[<-K1 h1,<-K1 h2];congr 1))
lemma zz {k:ℕ} (cs:LL k) (hnd:cs.flatten.Nodup) (h0:cs.flatten.length=k) {e:Pk k} (he:e∈cs.flatMap y2):zy cs hnd h0 e.1=e.2:=zw (by rwa[zs]) he
lemma q1 {k:ℕ} {R:Type*} [CommRing R] (M:Matrix (Fin k) (Fin k) R) (cs:LL k) (hnd:cs.flatten.Nodup) (h0:cs.flatten.length=k):((cs.flatMap y2).map (λ e=>M e.1 e.2)).prod=∏ u:Fin k,M u (zy cs hnd h0 u):=by
 have hm:(cs.flatMap y2).map (λ e=>M e.1 e.2)=((cs.flatMap y2).map Prod.fst).map (λ u=>M u (zy cs hnd h0 u)):=by rw[List.map_map];exact List.map_congr_left λ e he=>by simp[zz cs hnd h0 he]
 rw[hm,zs,(((K9 hnd (List.nodup_finRange k)).mpr λ u=>by simp[zx hnd h0 u]).map _).prod_eq];exact (Fin.prod_univ_def _).symm
lemma q2 {k:ℕ} (σ:Perm (Fin k)) (x:Fin k):∃ r:ℕ,1<= r/\r<= k/\(σ^[r]) x=x:=by
 have hni:¬Function.Injective (λ j:Fin (k+1)=>(σ^[j.val]) x):=λ h=>by
  have:=Fintype.card_le_of_injective _ h;simp at this
 rcases Function.not_injective_iff.mp hni with ⟨i,j,heq,hne⟩
 wlog hlt:i.val<j.val generalizing i j
 {exact this j i heq.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) λ h=>hne (Fin.ext h.symm))}
 exact ⟨j.val-i.val,by omega,by omega,(σ.injective.iterate i.val) (by
  rw[<-Lj,show i.val+(j.val-i.val)=j.val by omega];exact heq.symm)⟩
def q3 {k:ℕ} (σ:Perm (Fin k)) (x:Fin k):ℕ:=Nat.find (q2 σ x)
lemma q4 {k:ℕ} (σ:Perm (Fin k)) (x:Fin k):1<= q3 σ x/\q3 σ x<= k/\(σ^[q3 σ x]) x=x/\∀ j,1<= j->j<q3 σ x->(σ^[j]) x≠x:=by have h:=Nat.find_spec (q2 σ x);exact ⟨h.1,h.2.1,h.2.2,λ j h1 h2 e=>Nat.find_min (q2 σ x) h2 ⟨h1,le_trans (le_of_lt h2) h.2.1,e⟩⟩
lemma q5 {k:ℕ} (σ:Perm (Fin k)) (x:Fin k) (n:ℕ):(σ^[n]) x=(σ^[n % q3 σ x]) x:=by
 have h0:∀ q,(σ^[q*q3 σ x]) x=x:=λ q=>by
  induction q with| zero=>simp| succ q ih=>rw[Nat.succ_mul,Lj,(q4 σ x).2.2.1,ih]
 conv_lhs=>rw[<-Nat.div_add_mod n (q3 σ x)]
 rw[Nat.add_comm,Lj,Nat.mul_comm,h0]
def q6 {k:ℕ} (σ:Perm (Fin k)) (h:Fin k):Lf k:=(List.range (q3 σ h)).map (λ j=>(σ^[j]) h)
lemma q8 {k:ℕ} (σ:Perm (Fin k)) (h:Fin k):(q6 σ h).head?=some h:=by unfold q6;have:=(q4 σ h).1;cases hr:q3 σ h with| zero=>omega| succ _=>rw[List.range_succ_eq_map];simp
lemma q9 {k:ℕ} (σ:Perm (Fin k)) (h:Fin k):(q6 σ h).Nodup:=by
 rw[q6,List.nodup_map_iff_inj_on List.nodup_range];intro i hi j hj heq;rw[Jg] at hi hj;by_contra hne
 wlog hlt:i<j generalizing i j
 {exact this j hj i hi heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))}
 exact (q4 σ h).2.2.2 (j-i) (by omega) (by omega) ((σ.injective.iterate i) (by
  rw[<-Lj,show i+(j-i)=j by omega];exact heq.symm))
lemma qa {k:ℕ} (σ:Perm (Fin k)) (h:Fin k):y2 (q6 σ h)=(q6 σ h).map (λ u=>(u,σ u)):=by
 have hp:=q4 σ h;set r:=q3 σ h
 cases hr:r with
 | zero=>have:=hp.1;omega
 | succ r'=>
  have h0:q6 σ h=h::(List.range r').map (λ j=>(σ^[j+1]) h):=by unfold q6;change (List.range r).map _=_;rw[hr,List.range_succ_eq_map];simp[List.map_map,Function.comp_def]
  rw[h0];simp only[y2];apply List.ext_getElem;{simp}
  . intro i hi1 _;simp at hi1;simp only[List.getElem_zip,Jf]
    have hf:(h::(List.range r').map (λ j=>(σ^[j+1]) h))[i]'(by simpa using hi1)=(σ^[i]) h:=by cases i<;>simp
    refine Prod.ext rfl (Eq.trans ?_ (congrArg σ hf.symm));by_cases hlt:i<r';{rw[Jj (by simp[hlt])];simp[Ka]}
    . have h1:i=r':=by omega
      subst i;rw[Jk (by simp)];simp only[Jd,List.length_range,Nat.sub_self,List.getElem_singleton];rw[<-Ka σ r' h];exact (hr▸hp.2.2.1).symm
def qb {k:ℕ} (σ:Perm (Fin k)) (h:Fin k):Prop:=∀ j:ℕ,h<=(σ^[j]) h
instance {k:ℕ} (σ:Perm (Fin k)) (h:Fin k):Decidable (qb σ h):=decidable_of_iff (∀ j:Fin k,h<=(σ^[j.val]) h) ⟨λ hall j=>by
 rw[q5 σ h j]
 exact hall ⟨j % q3 σ h,lt_of_lt_of_le (Ly j (by have:=(q4 σ h).1;omega)) (q4 σ h).2.1⟩,
 λ hall j=>hall j.val⟩
def qc {k:ℕ} (σ:Perm (Fin k)):LL k:=((fr k).filter (λ h=>decide (qb σ h))).map (q6 σ)
lemma qd {k:ℕ} (σ:Perm (Fin k)) {h:Fin k} (h0:qb σ h):y0 (q6 σ h):=by
 have hp:=q4 σ h
 cases hr:q3 σ h with
 | zero=>have:=hp.1;omega
 | succ r'=>
  rw[show q6 σ h=h::(List.range r').map (λ j=>(σ^[j+1]) h) by
   unfold q6;rw[hr,List.range_succ_eq_map];simp[List.map_map,Function.comp_def]]
  intro v hv;rcases Ld.mp hv with ⟨j,hj,rfl⟩;rw[Jg] at hj;exact lt_of_le_of_ne (h0 (j+1)) (hp.2.2.2 (j+1) (by omega) (by omega)).symm
lemma qe {k:ℕ} (σ:Perm (Fin k)) (x y:Fin k):(∃ j:ℕ,(σ^[j]) x=y)↔(∃ j:ℕ,(σ^[j]) y=x):=by
 have h0:∀ a b:Fin k,(∃ j,(σ^[j]) a=b)->∃ m,(σ^[m]) b=a:=λ a b ⟨j,hj⟩=>by
  subst hj;set r:=q3 σ a;have hr:=(q4 σ a).1;refine ⟨(j / r+1)*r-j,?_⟩
  rw[<-Lj,show (j / r+1)*r-j+j=(j / r+1)*r by
   have h1:=Nat.div_add_mod j r;have h2:=Ly j (by omega:0<r)
   have h3:(j / r+1)*r=r*(j / r)+r:=by rw[Nat.add_mul,Nat.one_mul,Nat.mul_comm]
   omega,q5,Nat.mul_mod_left];rfl
 exact ⟨h0 x y,h0 y x⟩
lemma qf (k:ℕ):Pairwise (·<·) (fr k):=by rw[List.pairwise_iff_getElem];intro _ _ _ _ h;simp[Fin.lt_def,h]
lemma qg {k:ℕ} (σ:Perm (Fin k)) :
 let cs:=qc σ
 yl cs/\cs.flatten.Nodup/\cs.flatten.length=k /\
 ∀(hnd:cs.flatten.Nodup) (h3:cs.flatten.length=k),zy cs hnd h3=σ:=by
 set z10:=(fr k).filter (λ h=>decide (qb σ h));have hpw:Pairwise (·<·) z10:=(qf k).sublist List.filter_sublist
 have hfm:(qc σ).filterMap head?=z10:=by unfold qc;change (z10.map (q6 σ)).filterMap head?=z10;induction z10 with| nil=>rfl| cons _ _ ih=>simp[q8,ih]
 have h0:yl (qc σ):=⟨λ c hc=>by
  rcases Ld.mp hc with ⟨h,hh,rfl⟩
  exact qd σ (of_decide_eq_true (List.mem_filter.mp hh).2),by rw[hfm];exact hpw⟩
 have h2:∀ h₁∈z10,∀ h₂∈z10,h₁≠h₂->∀ v,v∈q6 σ h₁->v∉q6 σ h₂:=λ h₁ hm1 h₂ hm2 hne v hv1 hv2=>by
  rcases Ld.mp hv1 with ⟨j1,_,hj1⟩;rcases Ld.mp hv2 with ⟨j2,_,hj2⟩;obtain ⟨m1,hm1'⟩:=(qe σ h₁ v).mp ⟨j1,hj1⟩;obtain ⟨m2,hm2'⟩:=(qe σ h₂ v).mp ⟨j2,hj2⟩;exact hne (le_antisymm ((by rw[Lj,hj1,hm2']:(σ^[m2+j1]) h₁=h₂)▸of_decide_eq_true (List.mem_filter.mp hm1).2 (m2+j1)) ((by rw[Lj,hj2,hm1']:(σ^[m1+j2]) h₂=h₁)▸of_decide_eq_true (List.mem_filter.mp hm2).2 (m1+j2)))
 have hnd:(qc σ).flatten.Nodup:=by
  unfold qc;change (z10.map (q6 σ)).flatten.Nodup;rw[Kb];refine ⟨λ l hl=>by rcases Ld.mp hl with ⟨h,_,rfl⟩;exact q9 σ h,?_⟩;rw[List.pairwise_map]
  exact (hpw.imp λ h=>ne_of_lt h).imp_of_mem λ {a b} ha hb hne=>
   List.disjoint_left.mpr λ v hv=>h2 a ha b hb hne v hv
 have h1:∀ v:Fin k,v∈(qc σ).flatten:=λ v=>by
  let orb:=(range k).image (λ j=>(σ^[j]) v);have hne:orb.Nonempty:=⟨v,mem_image.mpr ⟨0,mem_range.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt),rfl⟩⟩;let h:=orb.min' hne
  rcases mem_image.mp (min'_mem orb hne) with ⟨j0,_,hj0⟩
  have h4:qb σ h:=λ j=>min'_le orb _ (by
   rw[show (σ^[j]) h=(σ^[j+j0]) v by dsimp only[h];rw[<-hj0,<-Lj],q5 σ v (j+j0)]
   exact mem_image.mpr ⟨_,mem_range.mpr (lt_of_lt_of_le (Ly _ (by have:=(q4 σ v).1;omega)) (q4 σ v).2.1),rfl⟩)
  obtain ⟨j1,hj1⟩:=(qe σ v h).mp ⟨j0,hj0⟩;refine L9.mpr ⟨q6 σ h,Ld.mpr ⟨h,List.mem_filter.mpr ⟨List.mem_finRange h,decide_eq_true h4⟩,rfl⟩,Ld.mpr ⟨j1 % q3 σ h,Jg.mpr (Ly j1 (by have:=(q4 σ h).1;omega)),by rw[<-q5,hj1]⟩⟩
 have h3:(qc σ).flatten.length=k:=by simpa using ((K9 hnd (List.nodup_finRange k)).mpr λ u=>by simp[h1 u]).length_eq
 refine ⟨h0,hnd,h3,λ hnd' hlen'=>Equiv.Perm.ext λ u=>?_⟩
 rcases L9.mp (h1 u) with ⟨c,hc,huc⟩;rcases Ld.mp hc with ⟨h,hh,rfl⟩;exact zz _ hnd' hlen' (List.mem_flatMap.mpr ⟨q6 σ h,Ld.mpr ⟨h,hh,rfl⟩,by rw[qa];exact Ld.mpr ⟨u,huc,rfl⟩⟩)
lemma qh {k:ℕ} (cs:LL k) (hg:yl cs) (hnd:cs.flatten.Nodup) (h9:cs.flatten.length=k):qc (zy cs hnd h9)=cs:=by
 set σ:=zy cs hnd h9
 have h4:∀ c∈cs,∃ h,c.head?=some h/\qb σ h/\c=q6 σ h:=λ c hc=>by
  have h5:=hg.1 c hc
  cases c with
  | nil=>exact False.elim h5
  | cons h r=>
   have h3:(h::r).Nodup:=(Kb.mp hnd).1 (h::r) hc
   have hf:∀ i (hi:i<(h::r).length),σ ((h::r)[i]'hi)=(h::r)[(i+1) % (h::r).length]'(Ly _ (K0 _)):=λ i hi=>by
    have he:((h::r)[i]'hi,(r++[h])[i]'(by simpa using hi))∈y2 (h::r):=by
     unfold y2
     have hzi:i<((h::r).zip (r++[h])).length:=by simp at hi ⊢;omega
     simpa[List.getElem_zip] using List.getElem_mem hzi
    rw[zz cs hnd h9 (List.mem_flatMap.mpr ⟨h::r,hc,he⟩)];by_cases hlt:i<r.length;{rw[Jj hlt];simp[K2 (show i+1<r.length+1 by omega)]}
    . have:i=r.length:=by simp at hi;omega
      subst this;rw[Jk (le_refl _)];simp
   have h8:∀ j,(σ^[j]) h=(h::r)[j % (h::r).length]'(Ly _ (K0 _)):=λ j=>by
    induction j with| zero=>simp| succ j ih=>rw[Ka,ih,hf];congr 1;rw[Nat.mod_add_mod]
   have ha:q3 σ h=(h::r).length:=le_antisymm (Nat.find_min' (q2 σ h) ⟨K0 _,by rw[<-List.toFinset_card_of_nodup h3];simpa using card_le_univ (h::r).toFinset,by rw[h8];simp only[Nat.mod_self];rfl⟩) (by
    by_contra hlt;have hlt':=Nat.lt_of_not_ge hlt;have heq:=(q4 σ h).2.2.1;rw[h8] at heq;simp only[K2 hlt'] at heq
    have:=(List.Nodup.getElem_inj_iff h3).mp (heq.trans (rfl:(h::r)[0]'(K0 _)=h).symm)
    have:=(q4 σ h).1;omega)
   refine ⟨h,rfl,λ j=>?_,?_⟩
   . rw[h8];rcases L3.mp (List.getElem_mem (n:=j % (h::r).length) (Ly _ (K0 _))) with e| hr
     {exact le_of_eq e.symm};{exact le_of_lt (h5 _ hr)}
   {unfold q6;rw[ha];apply List.ext_getElem;{simp};{intro i hi1 _;simp only[Jf,List.getElem_range];rw[h8];simp only[K2 hi1]}}
 have hhs:∀ h:Fin k,h∈cs.filterMap head?↔qb σ h:=λ h=>
  ⟨λ hh=>by rcases Lu.mp hh with ⟨c,hc,hch⟩;obtain ⟨h',hh',hm,_⟩:=h4 c hc;exact Ja (hh'.symm.trans hch)▸hm,λ hm=>by
   rcases L9.mp (zx hnd h9 h) with ⟨c,hc,hhc⟩;obtain ⟨h0,hh0,hm0,h6⟩:=h4 c hc;rw[h6] at hhc;rcases Ld.mp hhc with ⟨j,_,hj⟩;obtain ⟨m,hmj⟩:=(qe σ h0 h).mp ⟨j,hj⟩
   exact Lu.mpr ⟨c,hc,le_antisymm (hj▸hm0 j) (hmj▸hm m)▸hh0⟩⟩
 have hb:=(qf k).sublist (List.filter_sublist (p:=λ h=>decide (qb σ h)));have h7:(fr k).filter (λ h=>decide (qb σ h))=cs.filterMap head?:=((K9 (hb.imp λ h=>ne_of_lt h) (hg.2.imp λ h=>ne_of_lt h)).mpr λ h=>by simp[hhs h]).eq_of_pairwise (λ _ _ _ _ h1 h2=>absurd (lt_trans h1 h2) (lt_irrefl _)) hb hg.2;unfold qc;rw[h7]
 have hmb:∀ l:LL k,(∀ c∈l,∃ h,c.head?=some h/\c=q6 σ h)->(l.filterMap head?).map (q6 σ)=l:=λ l hl=>by
  induction l with| nil=>rfl| cons c l ih=>
   obtain ⟨h,hh,ec⟩:=hl c L1;simp only[Lb,hh,Le];rw[<-ec,ih λ d hd=>hl d (L2 _ hd)]
 exact hmb cs λ c hc=>let ⟨h,hh,_,ec⟩:=h4 c hc;⟨h,hh,ec⟩
lemma qi {k:ℕ}:∀ {m:ℕ} (s:Fin (m+1)->Pk k),ze (s 0).1 (ofFn (λ i:Fin m=>s i.succ))↔∀ i:Fin m,((s i.succ).1=(s i.castSucc).1/\(s i.castSucc).1<(s i.succ).2)\/((s i.castSucc).1<(s i.succ).1/\(s i.succ).2=(s i.succ).1)
 | 0,_=>by simp[ze]
 | m+1,s=>by
  rw[K6];simp only[ze];rw[qi (λ i:Fin (m+1)=>s i.succ)];exact ⟨λ⟨h0,hr⟩ i=>Fin.cases h0 hr i,λ h=>⟨h 0,λ j=>h j.succ⟩⟩
lemma qj {k m:ℕ} (s:Fin (m+1)->Pk k):zf (ofFn s)↔vg s:=by rw[K6];simp only[zf,vg];rw[qi s]
lemma qk {k:ℕ} {R:Type*} [CommRing R] (M:Matrix (Fin k) (Fin k) R):∀ {m:ℕ} (s:Fin (m+1)->Pk k),vi M s*M (s (last m)).2 (s (last m)).1=((zd (ofFn s)).map (λ e=>M e.1 e.2)).prod
 | 0,s=>by simp[vi,zd]
 | m+1,s=>by
  have hih:=qk M (λ i:Fin (m+1)=>s i.succ);unfold vi at hih ⊢;simp only[show ∀ i:Fin m,vh (λ j=>s j.succ) i=vh s i.succ from λ _=>rfl,show (last m).succ=last (m+1) by ext;simp] at hih;rw[Fin.prod_univ_succ,mul_assoc,hih];have h1:ofFn s=s 0::ofFn (λ i:Fin (m+1)=>s i.succ):=K6;have h2:ofFn (λ i:Fin (m+1)=>s i.succ)=s (Fin.succ 0)::ofFn (λ i:Fin m=>s i.succ.succ):=K6;rw[h1,h2];simp only[zd,Le,List.prod_cons,vh];congr 1
lemma ql {α:Type*} [Inhabited α] {n:ℕ} (l:G α) (hl:l.length=n):ofFn (λ i:Fin n=>l.getD i.val default)=l:=List.ext_getElem (by simp[hl]) λ i _ hi2=>by simp[List.getD_eq_getElem?_getD,K3 hi2]
lemma qm {k:ℕ} {R:Type*} [CommRing R] (h2:∀ x:R,x+x=0) (M:Matrix (Fin k) (Fin k) R):vf M=Matrix.det M:=by
 classical
 cases k with
 | zero=>simp[vf,det_isEmpty]
 | succ m=>
  rw[vu M,det_apply,L7 rfl (λ σ _=>v7 h2 σ _)];let V:=univ.filter (λ s:Fin (m+1)->Fin (m+1)×Fin (m+1)=>vg s);let Good:=V.filter (λ s=>(zh (ofFn s)).flatten.Nodup);let Bad:=V.filter (λ s=>¬(zh (ofFn s)).flatten.Nodup)
  change ∑ s∈V,vj M s=_
  rw[<-sum_filter_add_sum_filter_not V (λ s=>(zh (ofFn s)).flatten.Nodup)]
  change (∑ s∈Good,vj M s)+(∑ s∈Bad,vj M s)=_
  have h4:∑ s∈Bad,vj M s=0:=by
   let z10:(Fin (m+1)->Fin (m+1)×Fin (m+1))->(Fin (m+1)->Fin (m+1)×Fin (m+1)):=
    λ s i=>((z5 (zh (ofFn s))).flatMap y1).getD i.val (0,0)
   have hbp:∀ s∈Bad,
    let cs:=zh (ofFn s)
    yl cs/\¬cs.flatten.Nodup/\cs.flatMap y1=ofFn s/\cs.flatMap y2=zd (ofFn s) /\
    ofFn (z10 s)=(z5 cs).flatMap y1/\zh (ofFn (z10 s))=z5 cs/\vg (z10 s):=λ s hs=>by
    rcases L0.mp hs with ⟨hsV,h8⟩;obtain ⟨hv,hp,hf,he⟩:=zl (ofFn s) ((qj s).mpr (L0.mp hsV).2);obtain ⟨hv',_,_,hfl,_,_⟩:=za _ hv h8;have hof:ofFn (z10 s)=(z5 (zh (ofFn s))).flatMap y1:=ql _ (by rw[zc,hfl,hf];simp);exact ⟨hv,h8,hp,he,hof,by rw[hof];exact zn _ hv',by rw[<-qj,hof];exact zp _ hv'⟩
   refine v4 h2 Bad (vj M) z10 (λ s hs=>?_) (λ s hs=>?_) (λ s hs heq=>?_) (λ s hs=>?_);{obtain ⟨hv,hb,_,_,_,hto,hvp'⟩:=hbp s hs;exact L0.mpr ⟨L0.mpr ⟨L6 _,hvp'⟩,hto▸(za _ hv hb).2.1⟩};{obtain ⟨hv,hb,hp,_,_,hto,hvp'⟩:=hbp s hs;have hmp:=za _ hv hb;obtain ⟨_,_,_,_,h7,_,_⟩:=hbp (z10 s) (L0.mpr ⟨L0.mpr ⟨L6 _,hvp'⟩,hto▸hmp.2.1⟩);exact List.ofFn_injective (by rw[h7,hto,hmp.2.2.2.2.2,hp])};{obtain ⟨hv,hb,_,_,_,hto,_⟩:=hbp s hs;rw[heq] at hto;exact (za _ hv hb).2.2.1 (congrArg List.length hto.symm)};{obtain ⟨hv,hb,_,he,_,hto,hvp'⟩:=hbp s hs;have he1:=(zl (ofFn (z10 s)) ((qj _).mpr hvp')).2.2.2;unfold vj;rw[qk M (z10 s),qk M s,<-he1,<-he,hto];exact ((za _ hv hb).2.2.2.2.1.map (λ e=>M e.1 e.2)).prod_eq}
  rw[h4,add_zero]
  have hgp:∀ s∈Good,yl (zh (ofFn s))/\(zh (ofFn s)).flatten.Nodup/\(zh (ofFn s)).flatten.length=m+1:=λ s hs=>by
   rcases L0.mp hs with ⟨hsV,hnd⟩;obtain ⟨h1,_,h3,_⟩:=zl (ofFn s) ((qj s).mpr (L0.mp hsV).2);exact ⟨h1,hnd,by rw[h3];simp⟩
  let toP:∀ s,s∈Good->Perm (Fin (m+1)):=λ s hs=>
   (zy (zh (ofFn s)) (hgp s hs).2.1 (hgp s hs).2.2)⁻¹
  refine sum_bij toP (λ _ _=>L6 _) (λ s₁ h1 s₂ h2 heq=>?_) (λ τ _=>?_) (λ s hs=>?_)
  . have hcs:zh (ofFn s₁)=zh (ofFn s₂):=by rw[<-qh _ (hgp s₁ h1).1 (hgp s₁ h1).2.1 (hgp s₁ h1).2.2,<-qh _ (hgp s₂ h2).1 (hgp s₂ h2).2.1 (hgp s₂ h2).2.2,inv_injective heq]
    have h9:=(qj s₁).mpr (L0.mp (L0.mp h1).1).2;have ha:=(qj s₂).mpr (L0.mp (L0.mp h2).1).2;exact List.ofFn_injective (by rw[<-(zl _ h9).2.1,<-(zl _ ha).2.1,hcs])
  . set σ:=τ⁻¹;obtain ⟨hv,hnd,h6,h0⟩:=qg σ
    let ps:=(qc σ).flatMap y1;let s:Fin (m+1)->Fin (m+1)×Fin (m+1):=λ i=>ps.getD i.val (0,0);have hof:ofFn s=ps:=ql ps (by rw[zc,h6])
    have hto:zh (ofFn s)=qc σ:=by rw[hof];exact zn _ hv
    have hsG:s∈Good:=L0.mpr ⟨L0.mpr ⟨L6 _,by rw[<-qj,hof];exact zp _ hv⟩,hto▸hnd⟩;refine ⟨s,hsG,?_⟩;change (zy (zh (ofFn s)) _ _)⁻¹=τ
    have hpe:zy (zh (ofFn s)) (hgp s hsG).2.1 (hgp s hsG).2.2=σ:=by
     have h1:=h0 hnd h6;clear h0;generalize_proofs h1' h2'
     exact (show ∀ cs₁ cs₂ h1a h1b h2a h2b,cs₁=cs₂->zy cs₁ h1a h1b=zy cs₂ h2a h2b by
      rintro _ _ _ _ _ _ rfl;rfl) _ _ _ _ hnd h6 hto |>.trans h1
    rw[hpe,inv_inv]
  {have h5:=(zl (ofFn s) ((qj s).mpr (L0.mp (L0.mp hs).1).2)).2.2.2;unfold vj;rw[qk M s,<-h5,q1 M (zh (ofFn s)) (hgp s hs).2.1 (hgp s hs).2.2];set σ:=zy (zh (ofFn s)) (hgp s hs).2.1 (hgp s hs).2.2;change ∏ u:Fin (m+1),M u (σ u)=∏ i:Fin (m+1),M (σ⁻¹ i) i;exact (J3 rfl λ u _=>by simp).trans (Equiv.prod_comp σ λ i=>M (σ⁻¹ i) i)}
lemma qn (n:ℕ):(n:Z2)=v0 (n.testBit 0):=by
 rw[Nat.testBit_zero];conv_lhs=>rw[(Nat.div_add_mod n 2).symm]
 push_cast;rw[show (2:Z2)=0 from rfl,zero_mul,zero_add]
 rcases Nat.mod_two_eq_zero_or_one n with h| h<;>simp[h,v0]
lemma qo {x y:J} (h:v0 x=v0 y):x=y:=by cases x<;>cases y<;>first| rfl| exact absurd h (by decide)
theorem mvBoolDet_eq_matching_parity {k:ℕ} (a:Fin k->Nat) (w:Fin k->Fin k->Nat) (h0:∀ i j,w i j=w j i) (m:ℕ):mvBoolDet k (λ i=>(a i).testBit 0) (λ i j=>(w i j).testBit 0) (2*m)=(((goodMatchings k).filter (λ Q=>Q.card=m)).sum (λ Q=>((univ \ Q.biUnion edgeVerts).prod a)*Q.prod (λ z=>w z.1 z.2))).testBit 0:=by
 apply qo;rw[vz,<-qn,qm v5,show vv (λ i=>(a i).testBit 0) (λ i j=>(w i j).testBit 0)=v8 (λ i=>(a i:ZMod 2)) (λ i j=>(w i j:ZMod 2)) by ext i j;simp[vv,v8,qn],vc _ _ (λ i j=>by rw[h0 i j]) m]
 push_cast;rfl
end
end P1
open P1 (mvBoolDet_eq_matching_parity)
abbrev Bits:=List Bool
namespace Lib
abbrev CPTs (f:List Bool->List Bool):Prop:=PEqualNP.Library.ComputableInPolyTime (λ x:List Bool=>x) (λ x:List Bool=>x) f
end Lib
section
namespace Lib.Machines
abbrev J:=Bool
abbrev Z:=Option
abbrev G:=List
abbrev Y:=Bits
abbrev CP {α β αΓ βΓ:Type}:=@PEqualNP.Library.ComputableInPolyTime α β αΓ βΓ
abbrev V0 {α β αΓ βΓ:Type}:=@Turing.TM2ComputableInPolyTime α β αΓ βΓ
abbrev EP:=PEqualNP.Library.encodePair
abbrev ST {K:Type}:=@Turing.TM2.Stmt K
abbrev CF {K:Type}:=@Turing.TM2.Cfg K
alias V1:=Function.iterate_succ_apply'
alias V2:=Function.update_eq_self_iff
alias V3:=Classical.choose_spec
alias V4:=Classical.choose
alias V5:=Option.some.inj
abbrev LC:=Lib.CPTs
abbrev PN:=Polynomial ℕ
abbrev G0 (M:Turing.FinTM2):=M.Γ M.k₀
abbrev G1 (M:Turing.FinTM2):=M.Γ M.k₁
abbrev I0 (M:Turing.FinTM2):=M.initialState
alias V8:=Equiv.refl
alias V9:=Fintype.ofList
alias Va:=Nat.mul_le_mul_left
alias Vb:=Nat.bits_append_bit
alias Vc:=Option.some.injEq
alias Vd:=List.map_id
alias Ve:=List.reverse_reverse
alias Vf:=List.map_congr_left
alias Vg:=List.map_map
alias Vi:=Subtype.val
abbrev SB {K:Type} [DecidableEq K] {Γ:K->Type} {Λ σ:Type} (m:Λ->Turing.TM2.Stmt Γ Λ σ):=flip bind (Turing.TM2.step m)
alias Um:=List.filterMap_cons
alias Un:=List.filterMap_append
alias Uo:=List.length_map
alias Ux:=List.length_replicate
alias Uz:=List.length_reverse
alias U0:=Function.update_of_ne
alias U1:=Function.update_self
alias U2:=Function.iterate_succ_apply
alias U3:=Function.iterate_add_apply
alias U4:=List.length_cons
alias U5:=List.append_nil
alias U7:=List.nil_append
alias Ua:=List.length_append
alias Uf:=Nat.add_le_add_right
alias Ug:=Polynomial.eval_add
alias Uh:=Polynomial.eval_mul
alias Ui:=Polynomial.eval_C
alias Uj:=Polynomial.eval_X
open Function (update)
open Turing.TM2 (step stepAux)
open Turing
lemma j0 {σ:Type} (f:σ->Z σ) (n:ℕ):(flip bind f)^[n] none=none:=by induction n with| zero=>rfl| succ n ih=>rw[U2];exact ih
lemma j1 {σ τ:Type} (f:σ->Z σ) (g:τ->Z τ) (emb:σ->τ) (h:∀ c c',f c=some c'-> g (emb c)=some (emb c')):∀(n:ℕ) (a b:σ),(flip bind f)^[n] (some a)=some b->(flip bind g)^[n] (some (emb a))=some (emb b):=by
 intro n
 induction n with
 | zero=>
  intro a b hab
  have:a=b:=V5 hab
  rw[this];rfl
 | succ n ih=>intro a b hab;rw[U2] at hab ⊢;cases hfa:f a with| none=>have e:flip bind f (some a)=none:=hfa;rw[e,j0] at hab;exact absurd hab (by simp)| some c=>have e:flip bind f (some a)=some c:=hfa;have e':flip bind g (some (emb a))=some (emb c):=h a c hfa;rw[e] at hab;rw[e'];exact ih c b hab
section me
variable {K:Type} [DecidableEq K] {Γ:K->Type} {Λ σ:Type}
def me:ST Γ Λ σ->ℕ
 | .push _ _ q=>me q+1
 | .peek _ _ q=>me q
 | .pop _ _ q=>me q
 | .load _ q=>me q
 | .branch _ q₁ q₂=>max (me q₁) (me q₂)
 | .goto _=>0
 | .halt=>0
lemma j2 (q:ST Γ Λ σ) (v:σ) (S:∀ k,G (Γ k)) (k:K):((stepAux q v S).stk k).length<=(S k).length+me q:=by
 induction q generalizing v S with
 | push k' f q ih=>
  simp only[stepAux,me]
  refine (ih _ _).trans ?_
  by_cases h:k=k';{subst h;rw[U1,U4];omega};{rw[U0 h];omega}
 | peek k' f q ih=>exact ih _ _
 | pop k' f q ih=>
  simp only[stepAux,me]
  refine (ih _ _).trans ?_
  by_cases h:k=k';{subst h;rw[U1,List.length_tail];omega};{rw[U0 h]}
 | load a q ih=>exact ih _ _
 | branch f q₁ q₂ ih₁ ih₂=>
  simp only[stepAux,me]
  cases f v;{exact (ih₂ v S).trans (by have:=le_max_right (me q₁) (me q₂);omega)};{exact (ih₁ v S).trans (by have:=le_max_left (me q₁) (me q₂);omega)}
 | goto f=>simp[stepAux,me]
 | halt=>simp[stepAux,me]
end me
noncomputable def ml (tm:FinTM2):ℕ:=(@Finset.univ tm.Λ tm.ΛFin).sup λ l=>me (tm.m l)
lemma j3 (tm:FinTM2) (c c':CF tm.Γ tm.Λ tm.σ) (h:step tm.m c=some c') (k:tm.K):(c'.stk k).length<=(c.stk k).length+ml tm:=by
 obtain ⟨l,v,S⟩:=c
 cases l with
 | none=>simp[step] at h
 | some l=>
  simp only[step,Vc] at h;subst h
  refine (j2 _ _ _ _).trans ?_
  have:me (tm.m l)<= ml tm:=Finset.le_sup (f:=λ l=>me (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)
  simpa using this
lemma j4 (tm:FinTM2) (k:tm.K):∀(n:ℕ) (a b:CF tm.Γ tm.Λ tm.σ),(SB tm.m)^[n] (some a)=some b->(b.stk k).length<=(a.stk k).length+ml tm*n:=by
 intro n
 induction n with
 | zero=>
  intro a b hab
  have:a=b:=V5 hab
  rw[this];simp
 | succ n ih=>intro a b hab;rw[U2] at hab;cases hfa:step tm.m a with| none=>have e:SB tm.m (some a)=none:=hfa;rw[e,j0] at hab;exact absurd hab (by simp)| some c=>have e:SB tm.m (some a)=some c:=hfa;rw[e] at hab;have h1:=ih c b hab;have h2:=j3 tm a c hfa k;rw[Nat.mul_succ];omega
lemma d4 (tm:FinTM2) (s:G (tm.Γ tm.k₀)):initList tm s=(⟨some tm.main,tm.initialState,update (λ _=>[]) tm.k₀ s⟩:CF tm.Γ tm.Λ tm.σ):=by unfold initList;congr 1;funext k;by_cases h:k=tm.k₀;{subst h;simp};{simp[h]}
lemma d5 (tm:FinTM2) (s:G (tm.Γ tm.k₁)):haltList tm s=(⟨none,tm.initialState,update (λ _=>[]) tm.k₁ s⟩:CF tm.Γ tm.Λ tm.σ):=by unfold haltList;congr 1;funext k;by_cases h:k=tm.k₁;{subst h;simp};{simp[h]}
lemma j5 (p:PN) {x y:ℕ} (h:x<= y):p.eval x<= p.eval y:=by induction p using Polynomial.induction_on' with| add p q hp hq=>rw[Ug,Ug];exact add_le_add hp hq| monomial d c=>rw[Polynomial.eval_monomial,Polynomial.eval_monomial];exact Va _ (Nat.pow_le_pow_left h _)
end Lib.Machines
end
section
namespace Lib.Machines
open Sum (inl inr)
open Function (update)
open Turing.TM2 (step stepAux)
open Turing
section update
variable {ι:Type} [DecidableEq ι] {β:ι->Type}
lemma j6 (E:∀ i,β i) {a b c:ι} (hab:a≠b) (hac:a≠c) (x x':β a) (y:β b) (z:β c):update (update (update (update E a x) b y) c z) a x'=update (update (update E a x') b y) c z:=by rw[Function.update_comm hac.symm,Function.update_comm hab.symm,Function.update_idem]
lemma j7 (E:∀ i,β i) {a b c:ι} (hbc:b≠c) (x:β a) (y y':β b) (z:β c):update (update (update (update E a x) b y) c z) b y'=update (update (update E a x) b y') c z:=by rw[Function.update_comm hbc.symm,Function.update_idem]
end update
variable (M1 M2:FinTM2)
abbrev CK:Type:=Z (M1.K⊕M2.K)
abbrev CΓ:CK M1 M2->Type
 | none=>G0 M2
 | some (inl k)=>M1.Γ k
 | some (inr k)=>M2.Γ k
abbrev CΛ:Type:=M1.Λ⊕M2.Λ⊕J
abbrev Cσ:Type:=M1.σ×M2.σ×Z (G0 M2)
variable {M1 M2}
def mau:ST M1.Γ M1.Λ M1.σ->ST (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
 | .push k f q=>.push (some (inl k)) (λ s=>f s.1) (mau q)
 | .peek k f q=>.peek (some (inl k)) (λ s o=>(f s.1 o,s.2)) (mau q)
 | .pop k f q=>.pop (some (inl k)) (λ s o=>(f s.1 o,s.2)) (mau q)
 | .load a q=>.load (λ s=>(a s.1,s.2)) (mau q)
 | .branch f q₁ q₂=>.branch (λ s=>f s.1) (mau q₁) (mau q₂)
 | .goto f=>.goto (λ s=>inl (f s.1))
 | .halt=>.goto (λ _=>inr (inr false))
def mav:ST M2.Γ M2.Λ M2.σ->ST (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
 | .push k f q=>.push (some (inr k)) (λ s=>f s.2.1) (mav q)
 | .peek k f q=>.peek (some (inr k)) (λ s o=>(s.1,f s.2.1 o,s.2.2)) (mav q)
 | .pop k f q=>.pop (some (inr k)) (λ s o=>(s.1,f s.2.1 o,s.2.2)) (mav q)
 | .load a q=>.load (λ s=>(s.1,a s.2.1,s.2.2)) (mav q)
 | .branch f q₁ q₂=>.branch (λ s=>f s.2.1) (mav q₁) (mav q₂)
 | .goto f=>.goto (λ s=>inr (inl (f s.2.1)))
 | .halt=>.halt
variable (M1 M2)
def tA (φ:G1 M1->G0 M2):Z (G0 M2)->ST (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
 | none=>.goto (λ _=>inr (inl M2.main))
 | some d=>.pop (some (inl M1.k₁)) (λ s o=>(s.1,s.2.1,o.map φ)) (.branch (λ s=>s.2.2.isSome) (.push none (λ s=>s.2.2.getD d) (.goto λ _=>inr (inr false))) (.goto λ _=>inr (inr true)))
def tB:Z (G0 M2)->ST (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
 | none=>.goto (λ _=>inr (inl M2.main))
 | some d=>.pop none (λ s o=>(s.1,s.2.1,o)) (.branch (λ s=>s.2.2.isSome) (.push (some (inr M2.k₀)) (λ s=>s.2.2.getD d) (.goto λ _=>inr (inr true))) (.goto λ _=>inr (inl M2.main)))
def prog (φ:G1 M1->G0 M2) (d:Z (G0 M2)):CΛ M1 M2->ST (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
 | inl l=>mau (M1.m l)
 | inr (inl l)=>mav (M2.m l)
 | inr (inr false)=>tA M1 M2 φ d
 | inr (inr true)=>tB M1 M2 d
def comp (φ:G1 M1->G0 M2) (d:Z (G0 M2)):FinTM2:=haveI:=M1.kFin
 haveI:=M2.kFin
 haveI:=M1.ΛFin
 haveI:=M2.ΛFin
 haveI:=M1.σFin
 haveI:=M2.σFin
 haveI:=M2.Γk₀Fin
 {K:=CK M1 M2,k₀:=some (inl M1.k₀),k₁:=some (inr M2.k₁),Γ:=CΓ M1 M2,Λ:=CΛ M1 M2,main:=inl M1.main,σ:=Cσ M1 M2,initialState:=((I0 M1),(I0 M2),none),Γk₀Fin:=M1.Γk₀Fin,m:=prog M1 M2 φ d}
variable {M1 M2}
def j8 (S:∀ k,G (M1.Γ k)):∀ k,G (CΓ M1 M2 k)
 | none=>[]
 | some (inl k)=>S k
 | some (inr _)=>[]
def j9 (S:∀ k,G (M2.Γ k)):∀ k,G (CΓ M1 M2 k)
 | none=>[]
 | some (inl _)=>[]
 | some (inr k)=>S k
lemma ja (S:∀ k,G (M1.Γ k)) (k:M1.K) (x:G (M1.Γ k)):(j8 (update S k x):∀ k,G (CΓ M1 M2 k))=update (j8 S) (some (inl k)) x:=by
 funext j;rcases j with _| j| j
 {rw[U0 (by simp)];rfl}
 . by_cases h:j=k
   {subst h;rw[U1];show update S j x j=x;rw[U1]};{rw[U0 (by simpa using h)];show update S k x j=S j;rw[U0 h]}
 {rw[U0 (by simp)];rfl}
lemma jb (S:∀ k,G (M2.Γ k)) (k:M2.K) (x:G (M2.Γ k)):(j9 (update S k x):∀ k,G (CΓ M1 M2 k))=update (j9 S) (some (inr k)) x:=by
 funext j;rcases j with _| j| j
 {rw[U0 (by simp)];rfl};{rw[U0 (by simp)];rfl}
 . by_cases h:j=k
   {subst h;rw[U1];show update S j x j=x;rw[U1]};{rw[U0 (by simpa using h)];show update S k x j=S j;rw[U0 h]}
lemma jc:(j8 (λ _=>[]):∀ k,G (CΓ M1 M2 k))=λ _=>[]:=by funext j;rcases j with _| j| j<;>rfl
lemma jd:(j9 (λ _=>[]):∀ k,G (CΓ M1 M2 k))=λ _=>[]:=by funext j;rcases j with _| j| j<;>rfl
def mah (w:M2.σ×Z (G0 M2)) (c:CF M1.Γ M1.Λ M1.σ):CF (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2):=⟨some (c.l.elim (inr (inr false)) inl),(c.var,w),j8 c.stk⟩
def mai (u:M1.σ) (b:Z (G0 M2)) (c:CF M2.Γ M2.Λ M2.σ):CF (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2):=⟨c.l.map (λ l=>inr (inl l)),(u,c.var,b),j9 c.stk⟩
lemma mal (w:M2.σ×Z (G0 M2)) (q:ST M1.Γ M1.Λ M1.σ) (v:M1.σ) (S:∀ k,G (M1.Γ k)):stepAux (mau q) ((v,w):Cσ M1 M2) (j8 S)=mah w (stepAux q v S):=by
 induction q generalizing v S with
 | push k f q ih=>
  have:=ih v (update S k (f v::S k))
  rw[ja] at this;exact this
 | peek k f q ih=>exact ih _ _
 | pop k f q ih=>
  have:=ih (f v (S k).head?) (update S k (S k).tail)
  rw[ja] at this;exact this
 | load a q ih=>exact ih _ _
 | branch f q₁ q₂ ih₁ ih₂=>
  simp only[mau,stepAux]
  cases f v;{exact ih₂ v S};{exact ih₁ v S}
 | goto f=>rfl
 | halt=>rfl
lemma mam (u:M1.σ) (b:Z (G0 M2)) (q:ST M2.Γ M2.Λ M2.σ) (v:M2.σ) (S:∀ k,G (M2.Γ k)):stepAux (mav q) ((u,v,b):Cσ M1 M2) (j9 S)=mai u b (stepAux q v S):=by
 induction q generalizing v S with
 | push k f q ih=>
  have:=ih v (update S k (f v::S k))
  rw[jb] at this;exact this
 | peek k f q ih=>exact ih _ _
 | pop k f q ih=>
  have:=ih (f v (S k).head?) (update S k (S k).tail)
  rw[jb] at this;exact this
 | load a q ih=>exact ih _ _
 | branch f q₁ q₂ ih₁ ih₂=>
  simp only[mav,stepAux]
  cases f v;{exact ih₂ v S};{exact ih₁ v S}
 | goto f=>rfl
 | halt=>rfl
variable (φ:G1 M1->G0 M2) (d:Z (G0 M2))
lemma maq (w:M2.σ×Z (G0 M2)) (c c':CF M1.Γ M1.Λ M1.σ) (h:step M1.m c=some c'):step (prog M1 M2 φ d) (mah w c)=some (mah w c'):=by obtain ⟨l,v,S⟩:=c;cases l with| none=>simp[step] at h| some l=>simp only[step,Vc] at h;subst h;exact congrArg some (mal w (M1.m l) v S)
lemma mar (u:M1.σ) (b:Z (G0 M2)) (c c':CF M2.Γ M2.Λ M2.σ) (h:step M2.m c=some c'):step (prog M1 M2 φ d) (mai u b c)=some (mai u b c'):=by obtain ⟨l,v,S⟩:=c;cases l with| none=>simp[step] at h| some l=>simp only[step,Vc] at h;subst h;exact congrArg some (mam u b (M2.m l) v S)
def st (l:G (G1 M1)) (t u:G (G0 M2)):∀ k,G (CΓ M1 M2 k):=update (update (update (λ _=>[]) (some (inl M1.k₁)) l) none t) (some (inr M2.k₀)) u
lemma st_fst (l:G (G1 M1)) (t u:G (G0 M2)):(st l t u:∀ k,G (CΓ M1 M2 k)) (some (inl M1.k₁))=l:=by unfold st;rw[U0 (by simp),U0 (by simp),U1]
lemma st_snd (l:G (G1 M1)) (t u:G (G0 M2)):(st l t u:∀ k,G (CΓ M1 M2 k)) none=t:=by unfold st;rw[U0 (by simp),U1]
lemma st_thd (l:G (G1 M1)) (t u:G (G0 M2)):(st l t u:∀ k,G (CΓ M1 M2 k)) (some (inr M2.k₀))=u:=by unfold st;rw[U1]
lemma je (l l':G (G1 M1)) (t u:G (G0 M2)):update (st l t u:∀ k,G (CΓ M1 M2 k)) (some (inl M1.k₁)) l'=st l' t u:=j6 _ (by simp) (by simp) _ _ _ _
lemma jf (l:G (G1 M1)) (t t' u:G (G0 M2)):update (st l t u:∀ k,G (CΓ M1 M2 k)) none t'=st l t' u:=j7 _ (by simp) _ _ _ _
lemma jg (l:G (G1 M1)) (t u u':G (G0 M2)):update (st l t u:∀ k,G (CΓ M1 M2 k)) (some (inr M2.k₀)) u'=st l t u':=Function.update_idem _ _ _
lemma jh (l:G (G1 M1)):(st l [] []:∀ k,G (CΓ M1 M2 k))=update (λ _=>[]:∀ k,G (CΓ M1 M2 k)) (some (inl M1.k₁)) l:=by unfold st;rw[Function.update_eq_self_iff.mpr,Function.update_eq_self_iff.mpr];{rw[U0 (by simp)]};{rw[U0 (by simp),U0 (by simp)]}
lemma ma2 (u:G (G0 M2)):(st [] [] u:∀ k,G (CΓ M1 M2 k))=update (λ _=>[]:∀ k,G (CΓ M1 M2 k)) (some (inr M2.k₀)) u:=by unfold st;congr 1;rw[Function.update_eq_self_iff.mpr,Function.update_eq_self_iff.mpr];{rfl};{rw[U0 (by simp)]}
end Lib.Machines
end
section
namespace Lib.Machines
open Sum (inl inr)
open Function (update)
open Turing.TM2 (step stepAux)
open Polynomial (C X eval)
open Turing
variable {M1 M2:FinTM2} (φ:G1 M1->G0 M2)
abbrev mr (M1 M2:FinTM2):Type:=CF (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
lemma ji (dd:G0 M2) (v1:M1.σ) (v2:M2.σ) (b:Z (G0 M2)) (x:G1 M1) (l:G (G1 M1)) (t u:G (G0 M2)):step (prog M1 M2 φ (some dd)) (⟨some (inr (inr false)),(v1,v2,b),st (x::l) t u⟩:mr M1 M2)=some ⟨some (inr (inr false)),(v1,v2,some (φ x)),st l (φ x::t) u⟩:=by simp only[step,prog,tA,stepAux];rw[st_fst];simp only[List.head?_cons,List.tail_cons,Option.map_some,Option.isSome_some,Bool.cond_true,Option.getD_some];rw[je,st_snd,jf]
lemma jj (dd:G0 M2) (v1:M1.σ) (v2:M2.σ) (b:Z (G0 M2)) (t u:G (G0 M2)):step (prog M1 M2 φ (some dd)) (⟨some (inr (inr false)),(v1,v2,b),st [] t u⟩:mr M1 M2)=some ⟨some (inr (inr true)),(v1,v2,none),st [] t u⟩:=by simp only[step,prog,tA,stepAux];rw[st_fst];simp only[List.head?_nil,List.tail_nil,Option.map_none,Option.isSome_none,Bool.cond_false];rw[je]
lemma jk (dd:G0 M2) (v1:M1.σ) (v2:M2.σ) (b:Z (G0 M2)) (x:G0 M2) (t u:G (G0 M2)):step (prog M1 M2 φ (some dd)) (⟨some (inr (inr true)),(v1,v2,b),st [] (x::t) u⟩:mr M1 M2)=some ⟨some (inr (inr true)),(v1,v2,some x),st [] t (x::u)⟩:=by simp only[step,prog,tB,stepAux];rw[st_snd];simp only[List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.getD_some];rw[jf,st_thd,jg]
lemma jl (dd:G0 M2) (v1:M1.σ) (v2:M2.σ) (b:Z (G0 M2)) (u:G (G0 M2)):step (prog M1 M2 φ (some dd)) (⟨some (inr (inr true)),(v1,v2,b),st [] [] u⟩:mr M1 M2)=some ⟨some (inr (inl M2.main)),(v1,v2,none),st [] [] u⟩:=by simp only[step,prog,tB,stepAux];rw[st_snd];simp only[List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false];rw[jf]
lemma ma9 (dd:G0 M2) (v1:M1.σ) (v2:M2.σ) (u:G (G0 M2)):∀(l:G (G1 M1)) (t:G (G0 M2)) (b:Z (G0 M2)),(SB (prog M1 M2 φ (some dd)))^[l.length+1] (some (⟨some (inr (inr false)),(v1,v2,b),st l t u⟩:mr M1 M2))=some ⟨some (inr (inr true)),(v1,v2,none),st [] ((l.map φ).reverse++t) u⟩:=by intro l;induction l with| nil=>intro t b;exact jj φ dd v1 v2 b t u| cons x l ih=>intro t b;rw[U4,U2];have e:SB (prog M1 M2 φ (some dd)) (some (⟨some (inr (inr false)),(v1,v2,b),st (x::l) t u⟩:mr M1 M2))=some ⟨some (inr (inr false)),(v1,v2,some (φ x)),st l (φ x::t) u⟩:=ji φ dd v1 v2 b x l t u;rw[e,ih];simp
lemma mba (dd:G0 M2) (v1:M1.σ) (v2:M2.σ):∀(t u:G (G0 M2)) (b:Z (G0 M2)),(SB (prog M1 M2 φ (some dd)))^[t.length+1] (some (⟨some (inr (inr true)),(v1,v2,b),st [] t u⟩:mr M1 M2))=some ⟨some (inr (inl M2.main)),(v1,v2,none),st [] [] (t.reverse++u)⟩:=by intro t;induction t with| nil=>intro u b;exact jl φ dd v1 v2 b u| cons x t ih=>intro u b;rw[U4,U2];have e:SB (prog M1 M2 φ (some dd)) (some (⟨some (inr (inr true)),(v1,v2,b),st [] (x::t) u⟩:mr M1 M2))=some ⟨some (inr (inr true)),(v1,v2,some x),st [] t (x::u)⟩:=jk φ dd v1 v2 b x t u;rw[e,ih];simp
lemma jm (d:Z (G0 M2)) (hd:d=none->IsEmpty (G0 M2)) (v1:M1.σ) (v2:M2.σ) (o:G (G1 M1)):∃ n,n<=2*o.length+2/\(SB (prog M1 M2 φ d))^[n] (some (⟨some (inr (inr false)),(v1,v2,none),update (λ _=>[]:∀ k,G (CΓ M1 M2 k)) (some (inl M1.k₁)) o⟩:mr M1 M2))=some ⟨some (inr (inl M2.main)),(v1,v2,none),update (λ _=>[]:∀ k,G (CΓ M1 M2 k)) (some (inr M2.k₀)) (o.map φ)⟩:=by
 cases d with
 | none=>
  have:=hd rfl
  have ho:o=[]:=by cases o with| nil=>rfl| cons x _=>exact (IsEmpty.false (φ x)).elim
  subst ho;refine ⟨1,by omega,?_⟩
  show some _=some _
  simp only[prog,tA,stepAux,List.map_nil];rw[Function.update_eq_self_iff.mpr rfl,Function.update_eq_self_iff.mpr rfl]
 | some dd=>refine ⟨((o.map φ).reverse++[]).length+1+(o.length+1),by simp;omega,?_⟩;rw[U3,<-jh,ma9,mba,<-ma2];simp
lemma jn (d:Z (G0 M2)) (i:G (G0 M1)):mah ((I0 M2),none) (initList M1 i)=initList (comp M1 M2 φ d) i:=by
 rw[d4];refine Eq.trans ?_ (d4 (comp M1 M2 φ d) i).symm
 show (⟨_,_,j8 _⟩:mr M1 M2)=_
 rw[ja,jc];rfl
lemma jo (w:M2.σ×Z (G0 M2)) (o:G (G1 M1)):mah w (haltList M1 o)=(⟨some (inr (inr false)),((I0 M1),w),update (λ _=>[]:∀ k,G (CΓ M1 M2 k)) (some (inl M1.k₁)) o⟩:mr M1 M2):=by
 rw[d5]
 show (⟨_,_,j8 _⟩:mr M1 M2)=_
 rw[ja,jc];rfl
lemma jp (u:M1.σ) (i:G (G0 M2)):mai u none (initList M2 i)=(⟨some (inr (inl M2.main)),(u,(I0 M2),none),update (λ _=>[]:∀ k,G (CΓ M1 M2 k)) (some (inr M2.k₀)) i⟩:mr M1 M2):=by
 rw[d4]
 show (⟨_,_,j9 _⟩:mr M1 M2)=_
 rw[jb,jd];rfl
lemma jq (d:Z (G0 M2)) (o:G (G1 M2)):mai (I0 M1) none (haltList M2 o)=haltList (comp M1 M2 φ d) o:=by
 rw[d5];refine Eq.trans ?_ (d5 (comp M1 M2 φ d) o).symm
 show (⟨_,_,j9 _⟩:mr M1 M2)=_
 rw[jb,jd];rfl
lemma jr (d:Z (G0 M2)) (hd:d=none->IsEmpty (G0 M2)) (i:G (G0 M1)) (o1:G (G1 M1)) (o2:G (G1 M2)) (s1 s2:ℕ) (h1:(SB M1.m)^[s1] (some (initList M1 i))=some (haltList M1 o1)) (h2:(SB M2.m)^[s2] (some (initList M2 (o1.map φ)))=some (haltList M2 o2)):∃ n,n<= s1+(2*o1.length+2)+s2/\o1.length<= i.length+ml M1*s1/\(SB (prog M1 M2 φ d))^[n] (some (initList (comp M1 M2 φ d) i))=some (haltList (comp M1 M2 φ d) o2):=by
 have p1:=j1 (step M1.m) (step (prog M1 M2 φ d)) (mah ((I0 M2),none)) (maq φ d _) s1 _ _ h1;rw[jn φ d,jo] at p1;obtain ⟨nt,hnt,pt⟩:=jm φ d hd (I0 M1) (I0 M2) o1;have p2:=j1 (step M2.m) (step (prog M1 M2 φ d)) (mai (I0 M1) none) (mar φ d _ _) s2 _ _ h2;rw[jp,jq φ d] at p2;refine ⟨s2+(nt+s1),by omega,?_,?_⟩
 . have:=j4 M1 M1.k₁ s1 _ _ h1
   rw[d5,d4] at this;simp only[U1] at this;refine this.trans (Uf ?_ _);by_cases h:M1.k₁=M1.k₀;{rw[h,U1]};{rw[U0 h];simp}
 {rw[U3,U3,p1,pt,p2];rfl}
lemma js {α β γ αΓ βΓ γΓ:Type} (ea:α->G αΓ) (eb:β->G βΓ) (ec:γ->G γΓ) (f:α->β) (g:β->γ) (c1:V0 ea eb f) (c2:V0 eb ec g):Nonempty (V0 ea ec (λ a=>g (f a))):=by
 classical
 let φ:G1 c1.tm->G0 c2.tm:=
  λ x=>c2.inputAlphabet.invFun (c1.outputAlphabet x)
 let d:Z (G0 c2.tm):=
  if h:Nonempty (G0 c2.tm) then some (Classical.choice h) else none
 have hd:d=none->IsEmpty (G0 c2.tm):=by intro h;by_cases hn:Nonempty (G0 c2.tm);{simp[d,hn] at h};{exact not_nonempty_iff.mp hn}
 let T:PN:=
  c1.time+(C 2*(X+C (ml c1.tm)*c1.time)+C 2)+c2.time.comp (X+C (ml c1.tm)*c1.time)
 have h4:∀ a,∃ n,n<= T.eval (ea a).length/\(SB (prog c1.tm c2.tm φ d))^[n] (some (initList (comp c1.tm c2.tm φ d) (List.map c1.inputAlphabet.invFun (ea a))))=some (haltList (comp c1.tm c2.tm φ d) (List.map c2.outputAlphabet.invFun (ec (g (f a))))):=by
  intro a;have r1:=c1.outputsFun a;have r2:=c2.outputsFun (f a)
  have hφ:(List.map c1.outputAlphabet.invFun (eb (f a))).map φ=List.map c2.inputAlphabet.invFun (eb (f a)):=by
   rw[Vg]
   refine Vf λ y _=>?_
   show c2.inputAlphabet.invFun (c1.outputAlphabet (c1.outputAlphabet.invFun y))=_
   exact congrArg _ (c1.outputAlphabet.right_inv y)
  have h2:(SB c2.tm.m)^[r2.steps] (some (initList c2.tm ((List.map c1.outputAlphabet.invFun (eb (f a))).map φ)))=some (haltList c2.tm (List.map c2.outputAlphabet.invFun (ec (g (f a))))):=by rw[hφ];exact r2.evals_in_steps
  obtain ⟨n,hn,h0,h3⟩:=jr φ d hd _ _ _ r1.steps r2.steps r1.evals_in_steps h2;refine ⟨n,hn.trans ?_,h3⟩;have b1:=r1.steps_le_m;have b2:=r2.steps_le_m;simp only[Uo] at h0;have h1:ml c1.tm*r1.steps<= ml c1.tm*eval (ea a).length c1.time:=Va _ b1
  have b3:eval (eb (f a)).length c2.time<= eval ((ea a).length+ml c1.tm*eval (ea a).length c1.time)
   c2.time:=j5 _ (by omega)
  simp only[T,Ug,Uh,Ui,Uj,Polynomial.eval_comp,Uo];omega
 exact ⟨{tm:=comp c1.tm c2.tm φ d,inputAlphabet:=c1.inputAlphabet,outputAlphabet:=c2.outputAlphabet,time:=T,outputsFun:=λ a=>⟨⟨V4 (h4 a),(V3 (h4 a)).2⟩,(V3 (h4 a)).1⟩}⟩
end Lib.Machines
end
section
namespace Lib.Machines
open Function (update)
open Turing.TM2 (step stepAux)
open Polynomial (C X eval)
open Turing
inductive TPK:Type
 | inp| t1| t2| t3| out
 deriving DecidableEq
instance:Fintype TPK:=V9 [.inp,.t1,.t2,.t3,.out] (λ x=>by cases x<;>simp)
inductive TPL:Type
 | a| b| c| e
 deriving DecidableEq
instance:Fintype TPL:=V9 [.a,.b,.c,.e] (λ x=>by cases x<;>simp)
variable {Γ₀ Γ₁:Type}
abbrev TPΓ (Γ₀ Γ₁:Type):TPK->Type
 | .inp=>Γ₀
 | .t1=>Z Γ₀
 | .t2=>Z Γ₀
 | .t3=>Z Γ₀
 | .out=>Γ₁
def jt (φ:Γ₀->Z Γ₁) (d:Z Γ₁) (lbl:TPL):ST (TPΓ Γ₀ Γ₁) TPL (Z Γ₀):=.branch (λ s=>(s.bind φ).isSome)
 (match d with
  | some dd=>.push .out (λ s=>(s.bind φ).getD dd) (.goto λ _=>lbl)
  | none=>.goto λ _=>lbl)
 (.goto λ _=>lbl)
def mc (φ₁ φ₂:Γ₀->Z Γ₁) (d:Z Γ₁):TPL->ST (TPΓ Γ₀ Γ₁) TPL (Z Γ₀)
 | .a=>.pop .inp (λ _ o=>o) (.branch (λ s=>s.isSome) (.push .t1 (λ s=>s) (.goto λ _=>.a)) (.goto λ _=>.b))
 | .b=>.pop .t1 (λ _ o=>o.join) (.branch (λ s=>s.isSome) (.push .t2 (λ s=>s) (jt φ₂ d .b)) (.goto λ _=>.c))
 | .c=>.pop .t2 (λ _ o=>o.join) (.branch (λ s=>s.isSome) (.push .t3 (λ s=>s) (.goto λ _=>.c)) (.goto λ _=>.e))
 | .e=>.pop .t3 (λ _ o=>o.join) (.branch (λ s=>s.isSome) (jt φ₁ d .e) .halt)
def tp [Fintype Γ₀] (φ₁ φ₂:Γ₀->Z Γ₁) (d:Z Γ₁):FinTM2 where
 K:=TPK
 k₀:=.inp
 k₁:=.out
 Γ:=TPΓ Γ₀ Γ₁
 Λ:=TPL
 main:=.a
 σ:=Z Γ₀
 initialState:=none
 Γk₀Fin:=inferInstanceAs (Fintype Γ₀)
 m:=mc φ₁ φ₂ d
def mh (l:G Γ₀) (a b c:G (Z Γ₀)) (u:G Γ₁):∀ k,G (TPΓ Γ₀ Γ₁ k)
 | .inp=>l
 | .t1=>a
 | .t2=>b
 | .t3=>c
 | .out=>u
lemma ju (l l':G Γ₀) (a b c:G (Z Γ₀)) (u:G Γ₁):update (mh l a b c u) .inp l'=mh l' a b c u:=by funext k;cases k<;>simp[mh]
lemma jv (l:G Γ₀) (a a' b c:G (Z Γ₀)) (u:G Γ₁):update (mh l a b c u) .t1 a'=mh l a' b c u:=by funext k;cases k<;>simp[mh]
lemma jw (l:G Γ₀) (a b b' c:G (Z Γ₀)) (u:G Γ₁):update (mh l a b c u) .t2 b'=mh l a b' c u:=by funext k;cases k<;>simp[mh]
lemma jx (l:G Γ₀) (a b c c':G (Z Γ₀)) (u:G Γ₁):update (mh l a b c u) .t3 c'=mh l a b c' u:=by funext k;cases k<;>simp[mh]
lemma jy (l:G Γ₀) (a b c:G (Z Γ₀)) (u u':G Γ₁):update (mh l a b c u) .out u'=mh l a b c u':=by funext k;cases k<;>simp[mh]
lemma jz (l:G Γ₀):(mh l [] [] [] []:∀ k,G (TPΓ Γ₀ Γ₁ k))=update (λ _=>[]:∀ k,G (TPΓ Γ₀ Γ₁ k)) .inp l:=by funext k;cases k<;>simp[mh]
lemma k0 (u:G Γ₁):(mh [] [] [] [] u:∀ k,G (TPΓ Γ₀ Γ₁ k))=update (λ _=>[]:∀ k,G (TPΓ Γ₀ Γ₁ k)) .out u:=by funext k;cases k<;>simp[mh]
abbrev mi (Γ₀ Γ₁:Type):Type:=CF (TPΓ Γ₀ Γ₁) TPL (Z Γ₀)
variable (φ₁ φ₂:Γ₀->Z Γ₁) (d:Z Γ₁)
lemma k1 (s:Z Γ₀) (x:Γ₀) (l:G Γ₀) (a b c:G (Z Γ₀)) (u:G Γ₁):step (mc φ₁ φ₂ d) (⟨some .a,s,mh (x::l) a b c u⟩:mi Γ₀ Γ₁)=some ⟨some .a,some x,mh l (some x::a) b c u⟩:=by simp[step,mc,stepAux,mh,ju,jv]
lemma k2 (s:Z Γ₀) (a b c:G (Z Γ₀)) (u:G Γ₁):step (mc φ₁ φ₂ d) (⟨some .a,s,mh [] a b c u⟩:mi Γ₀ Γ₁)=some ⟨some .b,none,mh [] a b c u⟩:=by simp[step,mc,stepAux,mh,ju]
lemma k3 (hd:d=none->∀ x,φ₂ x=none) (s:Z Γ₀) (x:Γ₀) (a b c:G (Z Γ₀)) (u:G Γ₁):step (mc φ₁ φ₂ d) (⟨some .b,s,mh [] (some x::a) b c u⟩:mi Γ₀ Γ₁)=some ⟨some .b,some x,mh [] a (some x::b) c ((φ₂ x).toList++u)⟩:=by
 cases hφ:φ₂ x with
 | none=>
  cases d <;>
   simp[step,mc,jt,stepAux,mh,jv,jw,hφ]
 | some y=>cases d with| none=>rw[hd rfl x] at hφ;exact absurd hφ (by simp)| some dd=>simp[step,mc,jt,stepAux,mh,jv,jw,jy,hφ]
lemma k4 (s:Z Γ₀) (b c:G (Z Γ₀)) (u:G Γ₁):step (mc φ₁ φ₂ d) (⟨some .b,s,mh [] [] b c u⟩:mi Γ₀ Γ₁)=some ⟨some .c,none,mh [] [] b c u⟩:=by simp[step,mc,stepAux,mh,jv]
lemma k5 (s:Z Γ₀) (x:Γ₀) (b c:G (Z Γ₀)) (u:G Γ₁):step (mc φ₁ φ₂ d) (⟨some .c,s,mh [] [] (some x::b) c u⟩:mi Γ₀ Γ₁)=some ⟨some .c,some x,mh [] [] b (some x::c) u⟩:=by simp[step,mc,stepAux,mh,jw,jx]
lemma k6 (s:Z Γ₀) (c:G (Z Γ₀)) (u:G Γ₁):step (mc φ₁ φ₂ d) (⟨some .c,s,mh [] [] [] c u⟩:mi Γ₀ Γ₁)=some ⟨some .e,none,mh [] [] [] c u⟩:=by simp[step,mc,stepAux,mh,jw]
lemma k7 (hd:d=none->∀ x,φ₁ x=none) (s:Z Γ₀) (x:Γ₀) (c:G (Z Γ₀)) (u:G Γ₁):step (mc φ₁ φ₂ d) (⟨some .e,s,mh [] [] [] (some x::c) u⟩:mi Γ₀ Γ₁)=some ⟨some .e,some x,mh [] [] [] c ((φ₁ x).toList++u)⟩:=by
 cases hφ:φ₁ x with
 | none=>
  cases d <;>
   simp[step,mc,jt,stepAux,mh,jx,hφ]
 | some y=>cases d with| none=>rw[hd rfl x] at hφ;exact absurd hφ (by simp)| some dd=>simp[step,mc,jt,stepAux,mh,jx,jy,hφ]
lemma k8 (s:Z Γ₀) (u:G Γ₁):step (mc φ₁ φ₂ d) (⟨some .e,s,mh [] [] [] [] u⟩:mi Γ₀ Γ₁)=some ⟨none,none,mh [] [] [] [] u⟩:=by simp[step,mc,stepAux,mh,jx]
lemma k9 (b c:G (Z Γ₀)) (u:G Γ₁):∀(l:G Γ₀) (a:G (Z Γ₀)) (s:Z Γ₀),(SB (mc φ₁ φ₂ d))^[l.length+1] (some (⟨some .a,s,mh l a b c u⟩:mi Γ₀ Γ₁))=some ⟨some .b,none,mh [] (l.reverse.map some++a) b c u⟩:=by intro l;induction l with| nil=>intro a s;exact k2 φ₁ φ₂ d s a b c u| cons x l ih=>intro a s;rw[U4,U2];have e:SB (mc φ₁ φ₂ d) (some (⟨some .a,s,mh (x::l) a b c u⟩:mi Γ₀ Γ₁))=some ⟨some .a,some x,mh l (some x::a) b c u⟩:=k1 φ₁ φ₂ d s x l a b c u;rw[e,ih];simp
lemma ka (hd:d=none->∀ x,φ₂ x=none) (c:G (Z Γ₀)):∀(t:G Γ₀) (b:G (Z Γ₀)) (u:G Γ₁) (s:Z Γ₀),(SB (mc φ₁ φ₂ d))^[t.length+1] (some (⟨some .b,s,mh [] (t.map some) b c u⟩:mi Γ₀ Γ₁))=some ⟨some .c,none,mh [] [] (t.reverse.map some++b) c ((t.filterMap φ₂).reverse++u)⟩:=by
 intro t
 induction t with
 | nil=>intro b u s;exact k4 φ₁ φ₂ d s b c u
 | cons x t ih=>
  intro b u s;rw[U4,U2];have e:SB (mc φ₁ φ₂ d) (some (⟨some .b,s,mh [] ((x::t).map some) b c u⟩:mi Γ₀ Γ₁))=some ⟨some .b,some x,mh [] (t.map some) (some x::b) c ((φ₂ x).toList++u)⟩:=k3 φ₁ φ₂ d hd s x (t.map some) b c u;rw[e,ih]
  cases hφ:φ₂ x<;>simp[hφ]
lemma kb (u:G Γ₁):∀(t:G Γ₀) (c:G (Z Γ₀)) (s:Z Γ₀),(SB (mc φ₁ φ₂ d))^[t.length+1] (some (⟨some .c,s,mh [] [] (t.map some) c u⟩:mi Γ₀ Γ₁))=some ⟨some .e,none,mh [] [] [] (t.reverse.map some++c) u⟩:=by intro t;induction t with| nil=>intro c s;exact k6 φ₁ φ₂ d s c u| cons x t ih=>intro c s;rw[U4,U2];have e:SB (mc φ₁ φ₂ d) (some (⟨some .c,s,mh [] [] ((x::t).map some) c u⟩:mi Γ₀ Γ₁))=some ⟨some .c,some x,mh [] [] (t.map some) (some x::c) u⟩:=k5 φ₁ φ₂ d s x (t.map some) c u;rw[e,ih];simp
lemma kc (hd:d=none->∀ x,φ₁ x=none):∀(t:G Γ₀) (u:G Γ₁) (s:Z Γ₀),(SB (mc φ₁ φ₂ d))^[t.length+1] (some (⟨some .e,s,mh [] [] [] (t.map some) u⟩:mi Γ₀ Γ₁))=some ⟨none,none,mh [] [] [] [] ((t.filterMap φ₁).reverse++u)⟩:=by
 intro t
 induction t with
 | nil=>intro u s;exact k8 φ₁ φ₂ d s u
 | cons x t ih=>
  intro u s;rw[U4,U2];have e:SB (mc φ₁ φ₂ d) (some (⟨some .e,s,mh [] [] [] ((x::t).map some) u⟩:mi Γ₀ Γ₁))=some ⟨some .e,some x,mh [] [] [] (t.map some) ((φ₁ x).toList++u)⟩:=k7 φ₁ φ₂ d hd s x (t.map some) u;rw[e,ih]
  cases hφ:φ₁ x<;>simp[hφ]
lemma ma3 [Fintype Γ₀] (hd₁:d=none->∀ x,φ₁ x=none) (hd₂:d=none->∀ x,φ₂ x=none) (l:G Γ₀):(SB (mc φ₁ φ₂ d))^[l.length+1+(l.length+1)+(l.length+1)+(l.length+1)] (some (initList (tp φ₁ φ₂ d) l))=some (haltList (tp φ₁ φ₂ d) (l.filterMap φ₁++l.filterMap φ₂)):=by
 refine (congrArg (λ c=>(SB (mc φ₁ φ₂ d))^[l.length+1+(l.length+1)+(l.length+1)+(l.length+1)] (some c)) (d4 (tp φ₁ φ₂ d) l)).trans (Eq.trans ?_ (congrArg some (d5 (tp φ₁ φ₂ d) (l.filterMap φ₁++l.filterMap φ₂))).symm);show (SB (mc φ₁ φ₂ d))^[l.length+1+(l.length+1)+(l.length+1)+(l.length+1)] (some (⟨some .a,none,update (λ _=>[]) .inp l⟩:mi Γ₀ Γ₁))=some (⟨none,none,update (λ _=>[]) .out (l.filterMap φ₁++l.filterMap φ₂)⟩:mi Γ₀ Γ₁)
 have hA:(SB (mc φ₁ φ₂ d))^[l.length+1] (some (⟨some .a,none,mh l [] [] [] []⟩:mi Γ₀ Γ₁))=some ⟨some .b,none,mh [] (l.reverse.map some) [] [] []⟩:=by simpa using k9 φ₁ φ₂ d [] [] [] l [] none
 have hB:(SB (mc φ₁ φ₂ d))^[l.length+1] (some (⟨some .b,none,mh [] (l.reverse.map some) [] [] []⟩:mi Γ₀ Γ₁))=some ⟨some .c,none,mh [] [] (l.map some) [] (l.filterMap φ₂)⟩:=by
  have:=ka φ₁ φ₂ d hd₂ [] l.reverse [] [] none
  rw[Uz] at this;simpa[List.filterMap_reverse] using this
 have hC:(SB (mc φ₁ φ₂ d))^[l.length+1] (some (⟨some .c,none,mh [] [] (l.map some) [] (l.filterMap φ₂)⟩:mi Γ₀ Γ₁))=some ⟨some .e,none,mh [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩:=by simpa using kb φ₁ φ₂ d (l.filterMap φ₂) l [] none
 have hE:(SB (mc φ₁ φ₂ d))^[l.length+1] (some (⟨some .e,none,mh [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩:mi Γ₀ Γ₁))=some ⟨none,none,mh [] [] [] [] (l.filterMap φ₁++l.filterMap φ₂)⟩:=by
  have:=kc φ₁ φ₂ d hd₁ l.reverse (l.filterMap φ₂) none
  rw[Uz] at this;simpa[List.filterMap_reverse] using this
 rw[U3,U3,U3,<-jz,hA,hB,hC,hE,k0]
lemma d10 {α β αΓ βΓ:Type} [Fintype αΓ] (ea:α->G αΓ) (eb:β->G βΓ) (f:α->β) (φ₁ φ₂:αΓ->Z βΓ) (h:∀ a,eb (f a)=(ea a).filterMap φ₁++(ea a).filterMap φ₂):Nonempty (V0 ea eb f):=by
 classical
 let d:Z βΓ:=if h:Nonempty βΓ then some (Classical.choice h) else none
 have hd:∀ φ:αΓ->Z βΓ,d=none->∀ x,φ x=none:=by
  intro φ hdn x;by_cases hn:Nonempty βΓ;{simp[d,hn] at hdn}
  . cases hφ:φ x with
    | none=>rfl
    | some y=>exact absurd ⟨y⟩ hn
 have ho:∀ a,TM2OutputsInTime (tp φ₁ φ₂ d) ((ea a).map (V8 _).invFun) (some ((eb (f a)).map (V8 _).invFun)) ((C 4*X+C 4).eval (ea a).length):=λ a=>{steps:=(ea a).length+1+((ea a).length+1)+((ea a).length+1)+((ea a).length+1),evals_in_steps:=(congrArg (λ l=>(SB (mc φ₁ φ₂ d))^[(ea a).length+1+((ea a).length+1)+((ea a).length+1)+((ea a).length+1)] (some (initList (tp φ₁ φ₂ d) l))) (Vd (ea a))).trans ((ma3 φ₁ φ₂ d (hd φ₁) (hd φ₂) (ea a)).trans (congrArg (λ l=>some (haltList (tp φ₁ φ₂ d) l)) ((h a).symm.trans (Vd (eb (f a))).symm))),steps_le_m:=by simp only[Ug,Uh,Ui,Uj];omega};exact ⟨{tm:=tp φ₁ φ₂ d,inputAlphabet:=V8 _,outputAlphabet:=V8 _,time:=C 4*X+C 4,outputsFun:=ho}⟩
lemma d7 {α β αΓ βΓ:Type} [Fintype αΓ] (ea:α->G αΓ) (eb:β->G βΓ) (f:α->β) (φ:αΓ->Z βΓ) (h:∀ a,eb (f a)=(ea a).filterMap φ):Nonempty (V0 ea eb f):=by
 refine d10 ea eb f φ (λ _=>none) λ a=>?_
 have h0:∀ l:G αΓ,l.filterMap (λ _:αΓ=>(none:Z βΓ))=[]:=λ l=>by induction l with| nil=>rfl| cons _ _ ih=>exact ih
 rw[h a,h0,U5]
end Lib.Machines
end
section
namespace Lib.Machines
open Sum (inl inr)
open Function (update)
open Turing.TM2 (step stepAux)
open Turing
inductive FX
 | I| W| T| O
 deriving DecidableEq
instance:Fintype FX:=V9 [FX.I,FX.W,FX.T,FX.O] (λ x=>by cases x<;>simp)
inductive FL
 | l1| l2| l3| l4| l5
 deriving DecidableEq
instance:Fintype FL:=V9 [FL.l1,FL.l2,FL.l3,FL.l4,FL.l5] (λ x=>by cases x<;>simp)
variable (M:FinTM2)
abbrev FstΓ:M.K⊕FX->Type
 | inl k=>M.Γ k
 | inr FX.I=>J⊕J
 | inr FX.W=>J
 | inr FX.T=>J
 | inr FX.O=>J⊕J
abbrev FstΛ:Type:=M.Λ⊕FL
abbrev Fstσ:Type:=M.σ×Z (J⊕J)
def bit:Z (J⊕J)->J
 | none=>false
 | some (inl b)=>b
 | some (inr b)=>b
def mbb:Z (J⊕J)->J
 | some (inl _)=>true
 | _=>false
variable {M}
def maw:ST M.Γ M.Λ M.σ->ST (FstΓ M) (FstΛ M) (Fstσ M)
 | .push k f q=>.push (inl k) (λ s=>f s.1) (maw q)
 | .peek k f q=>.peek (inl k) (λ s o=>(f s.1 o,s.2)) (maw q)
 | .pop k f q=>.pop (inl k) (λ s o=>(f s.1 o,s.2)) (maw q)
 | .load a q=>.load (λ s=>(a s.1,s.2)) (maw q)
 | .branch f q₁ q₂=>.branch (λ s=>f s.1) (maw q₁) (maw q₂)
 | .goto f=>.goto (λ s=>inl (f s.1))
 | .halt=>.goto (λ _=>inr FL.l3)
variable (M)
def d0 (e₀:J->G0 M) (e₁:G1 M->J):FstΛ M->ST (FstΓ M) (FstΛ M) (Fstσ M)
 | inl l=>maw (M.m l)
 | inr FL.l1=>.pop (inr FX.I) (λ s o=>(s.1,o)) (.branch (λ s=>s.2.isSome) (.branch (λ s=>mbb s.2) (.push (inr FX.T) (λ s=>bit s.2) (.goto λ _=>inr FL.l1)) (.push (inr FX.W) (λ s=>bit s.2) (.goto λ _=>inr FL.l1))) (.goto λ _=>inr FL.l2))
 | inr FL.l2=>.pop (inr FX.T) (λ s o=>(s.1,o.map inl)) (.branch (λ s=>s.2.isSome) (.push (inl M.k₀) (λ s=>e₀ (bit s.2)) (.goto λ _=>inr FL.l2)) (.goto λ _=>inl M.main))
 | inr FL.l3=>.pop (inr FX.W) (λ s o=>(s.1,o.map inl)) (.branch (λ s=>s.2.isSome) (.push (inr FX.O) (λ s=>inr (bit s.2)) (.goto λ _=>inr FL.l3)) (.goto λ _=>inr FL.l4))
 | inr FL.l4=>.pop (inl M.k₁) (λ s o=>(s.1,o.map λ y=>inl (e₁ y))) (.branch (λ s=>s.2.isSome) (.push (inr FX.T) (λ s=>bit s.2) (.goto λ _=>inr FL.l4)) (.goto λ _=>inr FL.l5))
 | inr FL.l5=>.pop (inr FX.T) (λ s o=>(s.1,o.map inl)) (.branch (λ s=>s.2.isSome) (.push (inr FX.O) (λ s=>inl (bit s.2)) (.goto λ _=>inr FL.l5)) .halt)
def mm (e₀:J->G0 M) (e₁:G1 M->J):FinTM2:=haveI:=M.kFin
 haveI:=M.ΛFin
 haveI:=M.σFin
 {K:=M.K⊕FX,k₀:=inr FX.I,k₁:=inr FX.O,Γ:=FstΓ M,Λ:=FstΛ M,main:=inr FL.l1,σ:=Fstσ M,initialState:=((I0 M),none),Γk₀Fin:=inferInstanceAs (Fintype (J⊕J)),m:=d0 M e₀ e₁}
variable {M}
def mb (S:∀ k,G (M.Γ k)) (i:G (J⊕J)) (w t:Y) (o:G (J⊕J)):∀ k,G (FstΓ M k)
 | inl k=>S k
 | inr FX.I=>i
 | inr FX.W=>w
 | inr FX.T=>t
 | inr FX.O=>o
section mb
variable (S:∀ k,G (M.Γ k)) (i:G (J⊕J)) (w t:Y) (o:G (J⊕J))
lemma kd (k:M.K) (x:G (M.Γ k)):update (mb S i w t o) (inl k) x=mb (update S k x) i w t o:=by
 funext j;rcases j with j| j
 . by_cases h:j=k
   {subst h;rw[U1];show x=update S j x j;rw[U1]};{rw[U0 (by simpa using h)];show S j=update S k x j;rw[U0 h]}
 {rw[U0 (by simp)];cases j<;>rfl}
lemma ke (i':G (J⊕J)):update (mb S i w t o) (inr FX.I) i'=mb S i' w t o:=by
 funext j;rcases j with j| (_| _| _| _)
 {rw[U0 (by simp)];rfl};{rw[U1];rfl};{rw[U0 (by simp)];rfl};{rw[U0 (by simp)];rfl};{rw[U0 (by simp)];rfl}
lemma kf (w':Y):update (mb S i w t o) (inr FX.W) w'=mb S i w' t o:=by
 funext j;rcases j with j| (_| _| _| _)
 {rw[U0 (by simp)];rfl};{rw[U0 (by simp)];rfl};{rw[U1];rfl};{rw[U0 (by simp)];rfl};{rw[U0 (by simp)];rfl}
lemma kg (t':Y):update (mb S i w t o) (inr FX.T) t'=mb S i w t' o:=by
 funext j;rcases j with j| (_| _| _| _)
 {rw[U0 (by simp)];rfl};{rw[U0 (by simp)];rfl};{rw[U0 (by simp)];rfl};{rw[U1];rfl};{rw[U0 (by simp)];rfl}
lemma kh (o':G (J⊕J)):update (mb S i w t o) (inr FX.O) o'=mb S i w t o':=by
 funext j;rcases j with j| (_| _| _| _)
 {rw[U0 (by simp)];rfl};{rw[U0 (by simp)];rfl};{rw[U0 (by simp)];rfl};{rw[U0 (by simp)];rfl};{rw[U1];rfl}
end mb
abbrev md (M:FinTM2):Type:=CF (FstΓ M) (FstΛ M) (Fstσ M)
def maj (b:Z (J⊕J)) (i:G (J⊕J)) (w t:Y) (o:G (J⊕J)) (c:CF M.Γ M.Λ M.σ):md M:=⟨some (c.l.elim (inr FL.l3) inl),(c.var,b),mb c.stk i w t o⟩
lemma man (b:Z (J⊕J)) (i:G (J⊕J)) (w t:Y) (o:G (J⊕J)) (q:ST M.Γ M.Λ M.σ) (v:M.σ) (S:∀ k,G (M.Γ k)):stepAux (maw q) ((v,b):Fstσ M) (mb S i w t o)=maj b i w t o (stepAux q v S):=by
 induction q generalizing v S with
 | push k f q ih=>
  have:=ih v (update S k (f v::S k))
  rw[<-kd] at this;exact this
 | peek k f q ih=>exact ih _ _
 | pop k f q ih=>
  have:=ih (f v (S k).head?) (update S k (S k).tail)
  rw[<-kd] at this;exact this
 | load a q ih=>exact ih _ _
 | branch f q₁ q₂ ih₁ ih₂=>
  simp only[maw,stepAux]
  cases f v;{exact ih₂ v S};{exact ih₁ v S}
 | goto f=>rfl
 | halt=>rfl
lemma mas (e₀:J->G0 M) (e₁:G1 M->J) (b:Z (J⊕J)) (i:G (J⊕J)) (w t:Y) (o:G (J⊕J)) (c c':CF M.Γ M.Λ M.σ) (h:step M.m c=some c'):step (d0 M e₀ e₁) (maj b i w t o c)=some (maj b i w t o c'):=by obtain ⟨l,v,S⟩:=c;cases l with| none=>simp[step] at h| some l=>simp only[step,Vc] at h;subst h;exact congrArg some (man b i w t o (M.m l) v S)
end Lib.Machines
end
section
namespace Lib.Machines
open Sum (inl inr)
open Function (update)
open Turing.TM2 (step stepAux)
open Turing
lemma d6 {σ:Type} (f:σ->Z σ) {a b:ℕ} {x y z:σ} (h₁:(flip bind f)^[a] (some x)=some y) (h₂:(flip bind f)^[b] (some y)=some z):(flip bind f)^[b+a] (some x)=some z:=by rw[U3,h₁,h₂]
variable {M:FinTM2} (e₀:J->G0 M) (e₁:G1 M->J)
section mb
variable (S:∀ k,G (M.Γ k)) (i:G (J⊕J)) (w t:Y) (o:G (J⊕J))
@[simp] lemma fstk_M (k:M.K):mb S i w t o (inl k)=S k:=rfl
@[simp] lemma fstk_I:mb S i w t o (inr FX.I)=i:=rfl
@[simp] lemma fstk_W:mb S i w t o (inr FX.W)=w:=rfl
@[simp] lemma fstk_T:mb S i w t o (inr FX.T)=t:=rfl
@[simp] lemma fstk_O:mb S i w t o (inr FX.O)=o:=rfl
end mb
variable (v:M.σ) (S:∀ k,G (M.Γ k)) (w:Y) (o:G (J⊕J))
lemma m2 (b:Z (J⊕J)) (a:J) (i:G (J⊕J)) (t:Y):step (d0 M e₀ e₁) (⟨some (inr FL.l1),(v,b),mb S (inl a::i) w t o⟩:md M)=some ⟨some (inr FL.l1),(v,some (inl a)),mb S i w (a::t) o⟩:=by simp[step,d0,stepAux,ke,kg,mbb,bit]
lemma m3 (b:Z (J⊕J)) (a:J) (i:G (J⊕J)) (t:Y):step (d0 M e₀ e₁) (⟨some (inr FL.l1),(v,b),mb S (inr a::i) w t o⟩:md M)=some ⟨some (inr FL.l1),(v,some (inr a)),mb S i (a::w) t o⟩:=by simp[step,d0,stepAux,ke,kf,mbb,bit]
lemma m4 (b:Z (J⊕J)) (t:Y):step (d0 M e₀ e₁) (⟨some (inr FL.l1),(v,b),mb S [] w t o⟩:md M)=some ⟨some (inr FL.l2),(v,none),mb S [] w t o⟩:=by simp[step,d0,stepAux,ke]
lemma ms:∀(i:G (J⊕J)) (w t:Y) (b:Z (J⊕J)),(SB (d0 M e₀ e₁))^[i.length+1] (some (⟨some (inr FL.l1),(v,b),mb S i w t o⟩:md M))=some ⟨some (inr FL.l2),(v,none),mb S [] ((i.filterMap Sum.getRight?).reverse++w) ((i.filterMap Sum.getLeft?).reverse++t) o⟩:=by intro i;induction i with| nil=>intro w t b;exact m4 e₀ e₁ v S w o b t| cons x i ih=>intro w t b;rw[U4,U2];cases x with| inl a=>have e:SB (d0 M e₀ e₁) (some (⟨some (inr FL.l1),(v,b),mb S (inl a::i) w t o⟩:md M))=some ⟨some (inr FL.l1),(v,some (inl a)),mb S i w (a::t) o⟩:=m2 e₀ e₁ v S w o b a i t;rw[e,ih];simp[Um]| inr a=>have e:SB (d0 M e₀ e₁) (some (⟨some (inr FL.l1),(v,b),mb S (inr a::i) w t o⟩:md M))=some ⟨some (inr FL.l1),(v,some (inr a)),mb S i (a::w) t o⟩:=m3 e₀ e₁ v S w o b a i t;rw[e,ih];simp[Um]
lemma ki (b:Z (J⊕J)) (a:J) (t:Y):step (d0 M e₀ e₁) (⟨some (inr FL.l2),(v,b),mb S [] w (a::t) o⟩:md M)=some ⟨some (inr FL.l2),(v,some (inl a)),mb (update S M.k₀ (e₀ a::S M.k₀)) [] w t o⟩:=by simp[step,d0,stepAux,kg,kd,bit]
lemma m5 (b:Z (J⊕J)):step (d0 M e₀ e₁) (⟨some (inr FL.l2),(v,b),mb S [] w [] o⟩:md M)=some ⟨some (inl M.main),(v,none),mb S [] w [] o⟩:=by simp[step,d0,stepAux,kg]
lemma mt:∀(t:Y) (S:∀ k,G (M.Γ k)) (b:Z (J⊕J)),(SB (d0 M e₀ e₁))^[t.length+1] (some (⟨some (inr FL.l2),(v,b),mb S [] w t o⟩:md M))=some ⟨some (inl M.main),(v,none),mb (update S M.k₀ (t.reverse.map e₀++S M.k₀)) [] w [] o⟩:=by
 intro t
 induction t with
 | nil=>
  intro S b
  have:update S M.k₀ (([]:Y).reverse.map e₀++S M.k₀)=S:=by simp
  rw[this];exact m5 e₀ e₁ v S w o b
 | cons a t ih=>intro S b;rw[U4,U2];have e:SB (d0 M e₀ e₁) (some (⟨some (inr FL.l2),(v,b),mb S [] w (a::t) o⟩:md M))=some ⟨some (inr FL.l2),(v,some (inl a)),mb (update S M.k₀ (e₀ a::S M.k₀)) [] w t o⟩:=ki e₀ e₁ v S w o b a t;rw[e,ih];simp
lemma kj (b:Z (J⊕J)) (a:J) (w:Y):step (d0 M e₀ e₁) (⟨some (inr FL.l3),(v,b),mb S [] (a::w) [] o⟩:md M)=some ⟨some (inr FL.l3),(v,some (inl a)),mb S [] w [] (inr a::o)⟩:=by simp[step,d0,stepAux,kf,kh,bit]
lemma m6 (b:Z (J⊕J)):step (d0 M e₀ e₁) (⟨some (inr FL.l3),(v,b),mb S [] [] [] o⟩:md M)=some ⟨some (inr FL.l4),(v,none),mb S [] [] [] o⟩:=by simp[step,d0,stepAux,kf]
lemma mu:∀(w:Y) (o:G (J⊕J)) (b:Z (J⊕J)),(SB (d0 M e₀ e₁))^[w.length+1] (some (⟨some (inr FL.l3),(v,b),mb S [] w [] o⟩:md M))=some ⟨some (inr FL.l4),(v,none),mb S [] [] [] (w.reverse.map inr++o)⟩:=by intro w;induction w with| nil=>intro o b;exact m6 e₀ e₁ v S o b| cons a w ih=>intro o b;rw[U4,U2];have e:SB (d0 M e₀ e₁) (some (⟨some (inr FL.l3),(v,b),mb S [] (a::w) [] o⟩:md M))=some ⟨some (inr FL.l3),(v,some (inl a)),mb S [] w [] (inr a::o)⟩:=kj e₀ e₁ v S o b a w;rw[e,ih];simp
lemma kk (b:Z (J⊕J)) (y:G1 M) (m:G (G1 M)) (t:Y):step (d0 M e₀ e₁) (⟨some (inr FL.l4),(v,b),mb (update S M.k₁ (y::m)) [] [] t o⟩:md M)=some ⟨some (inr FL.l4),(v,some (inl (e₁ y))),mb (update S M.k₁ m) [] [] (e₁ y::t) o⟩:=by simp[step,d0,stepAux,kg,kd,bit]
lemma m7 (b:Z (J⊕J)) (t:Y):step (d0 M e₀ e₁) (⟨some (inr FL.l4),(v,b),mb (update S M.k₁ []) [] [] t o⟩:md M)=some ⟨some (inr FL.l5),(v,none),mb (update S M.k₁ []) [] [] t o⟩:=by simp[step,d0,stepAux,kd]
lemma mv:∀(m:G (G1 M)) (t:Y) (b:Z (J⊕J)),(SB (d0 M e₀ e₁))^[m.length+1] (some (⟨some (inr FL.l4),(v,b),mb (update S M.k₁ m) [] [] t o⟩:md M))=some ⟨some (inr FL.l5),(v,none),mb (update S M.k₁ []) [] [] (m.reverse.map e₁++t) o⟩:=by intro m;induction m with| nil=>intro t b;exact m7 e₀ e₁ v S o b t| cons y m ih=>intro t b;rw[U4,U2];have e:SB (d0 M e₀ e₁) (some (⟨some (inr FL.l4),(v,b),mb (update S M.k₁ (y::m)) [] [] t o⟩:md M))=some ⟨some (inr FL.l4),(v,some (inl (e₁ y))),mb (update S M.k₁ m) [] [] (e₁ y::t) o⟩:=kk e₀ e₁ v S o b y m t;rw[e,ih];simp
lemma kl (b:Z (J⊕J)) (a:J) (t:Y):step (d0 M e₀ e₁) (⟨some (inr FL.l5),(v,b),mb S [] [] (a::t) o⟩:md M)=some ⟨some (inr FL.l5),(v,some (inl a)),mb S [] [] t (inl a::o)⟩:=by simp[step,d0,stepAux,kg,kh,bit]
lemma m8 (b:Z (J⊕J)):step (d0 M e₀ e₁) (⟨some (inr FL.l5),(v,b),mb S [] [] [] o⟩:md M)=some ⟨none,(v,none),mb S [] [] [] o⟩:=by simp[step,d0,stepAux,kg]
lemma mw:∀(t:Y) (o:G (J⊕J)) (b:Z (J⊕J)),(SB (d0 M e₀ e₁))^[t.length+1] (some (⟨some (inr FL.l5),(v,b),mb S [] [] t o⟩:md M))=some ⟨none,(v,none),mb S [] [] [] (t.reverse.map inl++o)⟩:=by intro t;induction t with| nil=>intro o b;exact m8 e₀ e₁ v S o b| cons a t ih=>intro o b;rw[U4,U2];have e:SB (d0 M e₀ e₁) (some (⟨some (inr FL.l5),(v,b),mb S [] [] (a::t) o⟩:md M))=some ⟨some (inr FL.l5),(v,some (inl a)),mb S [] [] t (inl a::o)⟩:=kl e₀ e₁ v S o b a t;rw[e,ih];simp
end Lib.Machines
end
section
namespace Lib.Machines
open Sum (inl inr)
open Function (update)
open Turing.TM2 (step stepAux)
open Polynomial (C X eval)
open Turing PEqualNP.Library
variable {M:FinTM2} (e₀:J->G0 M) (e₁:G1 M->J)
lemma km:(mb (λ _=>[]) [] [] [] []:∀ k,G (FstΓ M k))=λ _=>[]:=by funext j;rcases j with j| (_| _| _| _)<;>rfl
lemma kn (i:G (J⊕J)):(mb (λ _=>[]) i [] [] []:∀ k,G (FstΓ M k))=update (λ _=>[]:∀ k,G (FstΓ M k)) (inr FX.I) i:=(ke (λ _=>[]) [] [] [] [] i).symm.trans (by rw[km])
lemma ko (o:G (J⊕J)):(mb (λ _=>[]) [] [] [] o:∀ k,G (FstΓ M k))=update (λ _=>[]:∀ k,G (FstΓ M k)) (inr FX.O) o:=(kh (λ _=>[]) [] [] [] [] o).symm.trans (by rw[km])
lemma kp (b:Z (J⊕J)) (i:G (J⊕J)) (w t:Y) (o:G (J⊕J)) (l:G (G0 M)):maj b i w t o (initList M l)=(⟨some (inl M.main),((I0 M),b),mb (update (λ _=>[]) M.k₀ l) i w t o⟩:md M):=by rw[d4];rfl
lemma kq (b:Z (J⊕J)) (i:G (J⊕J)) (w t:Y) (o:G (J⊕J)) (m:G (G1 M)):maj b i w t o (haltList M m)=(⟨some (inr FL.l3),((I0 M),b),mb (update (λ _=>[]) M.k₁ m) i w t o⟩:md M):=by rw[d5];rfl
lemma kr {γ δ:Type} (l:G γ):l.filterMap (λ _=>(none:Z δ))=[]:=by induction l with| nil=>rfl| cons a l ih=>simp
lemma ks (x w:Y):(EP (x,w)).filterMap Sum.getLeft?=x:=by have h1:(Sum.getLeft?∘(inl:J->J⊕J):J->Z J)=some:=rfl;have h2:(Sum.getLeft?∘(inr:J->J⊕J):J->Z J)=λ _=>none:=rfl;simp only[encodePair,Un,List.filterMap_map,h1,h2,List.filterMap_some,kr,U5]
lemma kt (x w:Y):(EP (x,w)).filterMap Sum.getRight?=w:=by have h1:(Sum.getRight?∘(inl:J->J⊕J):J->Z J)=λ _=>none:=rfl;have h2:(Sum.getRight?∘(inr:J->J⊕J):J->Z J)=some:=rfl;simp only[encodePair,Un,List.filterMap_map,h1,h2,List.filterMap_some,kr,U7]
lemma d9 (x w:Y):(EP (x,w)).length=x.length+w.length:=by simp[encodePair]
lemma ku (x w0:Y) (m:G (G1 M)) (s:ℕ) (h:(SB M.m)^[s] (some (initList M (x.map e₀)))=some (haltList M m)):∃ n,n<= s+2*x.length+2*w0.length+2*m.length+5/\(SB (d0 M e₀ e₁))^[n] (some (initList (mm M e₀ e₁) (EP (x,w0))))=some (haltList (mm M e₀ e₁) (EP (m.map e₁,w0))):=by
 have q1:(SB (d0 M e₀ e₁))^[(encodePair (x,w0)).length+1] (some (initList (mm M e₀ e₁) (EP (x,w0))))=some (⟨some (inr FL.l2),((I0 M),none),mb (λ _=>[]) [] w0.reverse x.reverse []⟩:md M):=by
  have:=ms e₀ e₁ (I0 M) (λ _=>[]) [] (EP (x,w0)) [] [] none
  rw[ks,kt,U5,U5,kn] at this;exact (congrArg (λ c=>(SB (d0 M e₀ e₁))^[(encodePair (x,w0)).length+1] (some c)) (d4 (mm M e₀ e₁) (EP (x,w0)))).trans this
 have q2:(SB (d0 M e₀ e₁))^[x.reverse.length+1] (some (⟨some (inr FL.l2),((I0 M),none),mb (λ _=>[]) [] w0.reverse x.reverse []⟩:md M))=some (maj none [] w0.reverse [] [] (initList M (x.map e₀))):=by
  have:=mt e₀ e₁ (I0 M) w0.reverse [] x.reverse (λ _=>[]) none
  rw[kp];simpa using this
 have q3:=j1 (step M.m) (step (d0 M e₀ e₁)) (maj none [] w0.reverse [] []) (mas e₀ e₁ none [] w0.reverse [] []) s _ _ h;rw[kq] at q3
 have q4:(SB (d0 M e₀ e₁))^[w0.reverse.length+1] (some (⟨some (inr FL.l3),((I0 M),none),mb (update (λ _=>[]) M.k₁ m) [] w0.reverse [] []⟩:md M))=some (⟨some (inr FL.l4),((I0 M),none),mb (update (λ _=>[]) M.k₁ m) [] [] [] (w0.map inr)⟩:md M):=by
  have:=mu e₀ e₁ (I0 M) (update (λ _=>[]) M.k₁ m) w0.reverse [] none
  simpa using this
 have q5:(SB (d0 M e₀ e₁))^[m.length+1] (some (⟨some (inr FL.l4),((I0 M),none),mb (update (λ _=>[]) M.k₁ m) [] [] [] (w0.map inr)⟩:md M))=some (⟨some (inr FL.l5),((I0 M),none),mb (λ _=>[]) [] [] (m.reverse.map e₁) (w0.map inr)⟩:md M):=by
  have:=mv e₀ e₁ (I0 M) (λ _=>[]) (w0.map inr) m [] none
  simpa using this
 have q6:(SB (d0 M e₀ e₁))^[(m.reverse.map e₁).length+1] (some (⟨some (inr FL.l5),((I0 M),none),mb (λ _=>[]) [] [] (m.reverse.map e₁) (w0.map inr)⟩:md M))=some (haltList (mm M e₀ e₁) (EP (m.map e₁,w0))):=by
  have:=mw e₀ e₁ (I0 M) (λ _=>[]) (m.reverse.map e₁) (w0.map inr) none
  rw[ko] at this;refine this.trans (Eq.trans ?_ (congrArg some (d5 (mm M e₀ e₁) (EP (m.map e₁,w0)))).symm);simp[encodePair];rfl
 refine ⟨_,?_,d6 _ (d6 _ (d6 _ (d6 _ (d6 _ q1 q2) q3) q4) q5) q6⟩;simp only[d9,Uz,Uo];omega
lemma kv (f:Y->Y) (c:V0 (λ x:Y=>x) (λ x:Y=>x) f):Nonempty (V0 EP EP (λ p:Y×Y=>(f p.1,p.2))):=by
 let e₀:J->G0 c.tm:=c.inputAlphabet.invFun;let e₁:G1 c.tm->J:=c.outputAlphabet
 let T:PN:=
  c.time+C 2*(X+C (ml c.tm)*c.time)+C 2*X+C 5
 have h3:∀ p:Y×Y,∃ n,n<= T.eval (EP p).length/\(SB (d0 c.tm e₀ e₁))^[n] (some (initList (mm c.tm e₀ e₁) (EP p)))=some (haltList (mm c.tm e₀ e₁) (EP (f p.1,p.2))):=by
  rintro ⟨x,w⟩;have hs:∃ s,s<= eval x.length c.time/\(SB c.tm.m)^[s] (some (initList c.tm (x.map e₀)))=some (haltList c.tm (List.map c.outputAlphabet.invFun (f x))):=⟨(c.outputsFun x).steps,(c.outputsFun x).steps_le_m,(c.outputsFun x).evals_in_steps⟩;obtain ⟨s,b1,h⟩:=hs;obtain ⟨n,hn,h2⟩:=ku e₀ e₁ x w _ s h
  have hm:(List.map c.outputAlphabet.invFun (f x)).map e₁=f x:=by
   rw[Vg]
   conv_rhs=>rw[<-List.map_id (f x)]
   exact Vf λ y _=>c.outputAlphabet.right_inv y
  rw[hm] at h2;refine ⟨n,hn.trans ?_,h2⟩;have h':=h;rw[d5,d4] at h';have h0:=j4 c.tm c.tm.k₁ s _ _ h';simp only[U1,Uo] at h0
  have hin:((update (λ _=>[]:∀ k,G (c.tm.Γ k)) c.tm.k₀ (x.map e₀)) c.tm.k₁).length<= x.length:=by by_cases hk:c.tm.k₁=c.tm.k₀;{rw[hk,U1,Uo]};{rw[U0 hk];simp}
  have b2:eval x.length c.time<= eval (x.length+w.length) c.time:=j5 _ (by omega);have h1:ml c.tm*s<= ml c.tm*eval (x.length+w.length) c.time:=Va _ (b1.trans b2);simp only[T,Ug,Uh,Ui,Uj,d9,Uo];omega
 have ho:∀ p,TM2OutputsInTime (mm c.tm e₀ e₁) ((EP p).map (V8 _).invFun) (some ((EP (f p.1,p.2)).map (V8 _).invFun)) (T.eval (EP p).length):=λ p=>{steps:=V4 (h3 p),evals_in_steps:=(congrArg (λ l=>(SB (d0 c.tm e₀ e₁))^[V4 (h3 p)] (some (initList (mm c.tm e₀ e₁) l))) (Vd (EP p))).trans ((V3 (h3 p)).2.trans (congrArg (λ l=>some (haltList (mm c.tm e₀ e₁) l)) (Vd (EP (f p.1,p.2))).symm)),steps_le_m:=(V3 (h3 p)).1};exact ⟨{tm:=mm c.tm e₀ e₁,inputAlphabet:=V8 _,outputAlphabet:=V8 _,time:=T,outputsFun:=ho}⟩
end Lib.Machines
end
section
namespace Lib.Machines.Iter
open Sum (inl inr)
open Function (update)
open Turing.TM2 (step stepAux)
open Turing
inductive IX
 | I| C| T| O
 deriving DecidableEq
instance:Fintype IX:=V9 [IX.I,IX.C,IX.T,IX.O] (λ x=>by cases x<;>simp)
inductive IL
 | l1| l2| l3| l4| l5| l6
 deriving DecidableEq
instance:Fintype IL:=V9 [IL.l1,IL.l2,IL.l3,IL.l4,IL.l5,IL.l6] (λ x=>by cases x<;>simp)
variable (M:FinTM2)
abbrev ItΓ:M.K⊕IX->Type
 | inl k=>M.Γ k
 | inr IX.I=>J⊕J
 | inr IX.C=>J
 | inr IX.T=>J
 | inr IX.O=>J
abbrev ItΛ:Type:=M.Λ⊕IL
abbrev Itσ:Type:=M.σ×Z (J⊕J)
variable {M}
def may:ST M.Γ M.Λ M.σ->ST (ItΓ M) (ItΛ M) (Itσ M)
 | .push k f q=>.push (inl k) (λ s=>f s.1) (may q)
 | .peek k f q=>.peek (inl k) (λ s o=>(f s.1 o,s.2)) (may q)
 | .pop k f q=>.pop (inl k) (λ s o=>(f s.1 o,s.2)) (may q)
 | .load a q=>.load (λ s=>(a s.1,s.2)) (may q)
 | .branch f q₁ q₂=>.branch (λ s=>f s.1) (may q₁) (may q₂)
 | .goto f=>.goto (λ s=>inl (f s.1))
 | .halt=>.goto (λ _=>inr IL.l4)
variable (M)
def d1 (e₀:J->G0 M) (d₀:G0 M->J) (e₁:G1 M->J):ItΛ M->ST (ItΓ M) (ItΛ M) (Itσ M)
 | inl l=>may (M.m l)
 | inr IL.l1=>.pop (inr IX.I) (λ s o=>(s.1,o)) (.branch (λ s=>s.2.isSome) (.branch (λ s=>mbb s.2) (.push (inr IX.T) (λ s=>bit s.2) (.goto λ _=>inr IL.l1)) (.push (inr IX.C) (λ s=>bit s.2) (.goto λ _=>inr IL.l1))) (.goto λ _=>inr IL.l2))
 | inr IL.l2=>.pop (inr IX.T) (λ s o=>(s.1,o.map inl)) (.branch (λ s=>s.2.isSome) (.push (inl M.k₀) (λ s=>e₀ (bit s.2)) (.goto λ _=>inr IL.l2)) (.goto λ _=>inr IL.l3))
 | inr IL.l3=>.pop (inr IX.C) (λ s o=>(s.1,o.map inl)) (.branch (λ s=>s.2.isSome) (.goto λ _=>inl M.main) (.goto λ _=>inr IL.l5))
 | inr IL.l4=>.pop (inl M.k₁) (λ s o=>(s.1,o.map λ y=>inl (e₁ y))) (.branch (λ s=>s.2.isSome) (.push (inr IX.T) (λ s=>bit s.2) (.goto λ _=>inr IL.l4)) (.goto λ _=>inr IL.l2))
 | inr IL.l5=>.pop (inl M.k₀) (λ s o=>(s.1,o.map λ y=>inl (d₀ y))) (.branch (λ s=>s.2.isSome) (.push (inr IX.T) (λ s=>bit s.2) (.goto λ _=>inr IL.l5)) (.goto λ _=>inr IL.l6))
 | inr IL.l6=>.pop (inr IX.T) (λ s o=>(s.1,o.map inl)) (.branch (λ s=>s.2.isSome) (.push (inr IX.O) (λ s=>bit s.2) (.goto λ _=>inr IL.l6)) .halt)
def mq (e₀:J->G0 M) (d₀:G0 M->J) (e₁:G1 M->J):FinTM2:=haveI:=M.kFin
 haveI:=M.ΛFin
 haveI:=M.σFin
 {K:=M.K⊕IX,k₀:=inr IX.I,k₁:=inr IX.O,Γ:=ItΓ M,Λ:=ItΛ M,main:=inr IL.l1,σ:=Itσ M,initialState:=((I0 M),none),Γk₀Fin:=inferInstanceAs (Fintype (J⊕J)),m:=d1 M e₀ d₀ e₁}
variable {M}
def ma (S:∀ k,G (M.Γ k)) (i:G (J⊕J)) (cn t o:Y):∀ k,G (ItΓ M k)
 | inl k=>S k
 | inr IX.I=>i
 | inr IX.C=>cn
 | inr IX.T=>t
 | inr IX.O=>o
section ma
variable (S:∀ k,G (M.Γ k)) (i:G (J⊕J)) (cn t o:Y)
@[simp] lemma istk_M (k:M.K):ma S i cn t o (inl k)=S k:=rfl
@[simp] lemma istk_I:ma S i cn t o (inr IX.I)=i:=rfl
@[simp] lemma istk_C:ma S i cn t o (inr IX.C)=cn:=rfl
@[simp] lemma istk_T:ma S i cn t o (inr IX.T)=t:=rfl
@[simp] lemma istk_O:ma S i cn t o (inr IX.O)=o:=rfl
lemma kw (k:M.K) (x:G (M.Γ k)):update (ma S i cn t o) (inl k) x=ma (update S k x) i cn t o:=by
 funext j;rcases j with j| j
 . by_cases h:j=k
   {subst h;rw[U1];show x=update S j x j;rw[U1]};{rw[U0 (by simpa using h)];show S j=update S k x j;rw[U0 h]}
 {rw[U0 (by simp)];cases j<;>rfl}
lemma kx (i':G (J⊕J)):update (ma S i cn t o) (inr IX.I) i'=ma S i' cn t o:=by
 funext j;rcases j with j| (_| _| _| _)
 {rw[U0 (by simp)];rfl};{rw[U1];rfl};{rw[U0 (by simp)];rfl};{rw[U0 (by simp)];rfl};{rw[U0 (by simp)];rfl}
lemma ky (cn':Y):update (ma S i cn t o) (inr IX.C) cn'=ma S i cn' t o:=by
 funext j;rcases j with j| (_| _| _| _)
 {rw[U0 (by simp)];rfl};{rw[U0 (by simp)];rfl};{rw[U1];rfl};{rw[U0 (by simp)];rfl};{rw[U0 (by simp)];rfl}
lemma kz (t':Y):update (ma S i cn t o) (inr IX.T) t'=ma S i cn t' o:=by
 funext j;rcases j with j| (_| _| _| _)
 {rw[U0 (by simp)];rfl};{rw[U0 (by simp)];rfl};{rw[U0 (by simp)];rfl};{rw[U1];rfl};{rw[U0 (by simp)];rfl}
lemma r0 (o':Y):update (ma S i cn t o) (inr IX.O) o'=ma S i cn t o':=by
 funext j;rcases j with j| (_| _| _| _)
 {rw[U0 (by simp)];rfl};{rw[U0 (by simp)];rfl};{rw[U0 (by simp)];rfl};{rw[U0 (by simp)];rfl};{rw[U1];rfl}
end ma
abbrev mj (M:FinTM2):Type:=CF (ItΓ M) (ItΛ M) (Itσ M)
def mak (b:Z (J⊕J)) (i:G (J⊕J)) (cn t o:Y) (c:CF M.Γ M.Λ M.σ):mj M:=⟨some (c.l.elim (inr IL.l4) inl),(c.var,b),ma c.stk i cn t o⟩
lemma mao (b:Z (J⊕J)) (i:G (J⊕J)) (cn t o:Y) (q:ST M.Γ M.Λ M.σ) (v:M.σ) (S:∀ k,G (M.Γ k)):stepAux (may q) ((v,b):Itσ M) (ma S i cn t o)=mak b i cn t o (stepAux q v S):=by
 induction q generalizing v S with
 | push k f q ih=>
  have:=ih v (update S k (f v::S k))
  rw[<-kw] at this;exact this
 | peek k f q ih=>exact ih _ _
 | pop k f q ih=>
  have:=ih (f v (S k).head?) (update S k (S k).tail)
  rw[<-kw] at this;exact this
 | load a q ih=>exact ih _ _
 | branch f q₁ q₂ ih₁ ih₂=>
  simp only[may,stepAux]
  cases f v;{exact ih₂ v S};{exact ih₁ v S}
 | goto f=>rfl
 | halt=>rfl
lemma mat (e₀:J->G0 M) (d₀:G0 M->J) (e₁:G1 M->J) (b:Z (J⊕J)) (i:G (J⊕J)) (cn t o:Y) (c c':CF M.Γ M.Λ M.σ) (h:step M.m c=some c'):step (d1 M e₀ d₀ e₁) (mak b i cn t o c)=some (mak b i cn t o c'):=by obtain ⟨l,v,S⟩:=c;cases l with| none=>simp[step] at h| some l=>simp only[step,Vc] at h;subst h;exact congrArg some (mao b i cn t o (M.m l) v S)
lemma r3 (b:Z (J⊕J)) (i:G (J⊕J)) (cn t o:Y) (l:G (G0 M)):mak b i cn t o (initList M l)=(⟨some (inl M.main),((I0 M),b),ma (update (λ _=>[]) M.k₀ l) i cn t o⟩:mj M):=by rw[d4];rfl
lemma r4 (b:Z (J⊕J)) (i:G (J⊕J)) (cn t o:Y) (m:G (G1 M)):mak b i cn t o (haltList M m)=(⟨some (inr IL.l4),((I0 M),b),ma (update (λ _=>[]) M.k₁ m) i cn t o⟩:mj M):=by rw[d5];rfl
lemma r5:(ma (λ _=>[]) [] [] [] []:∀ k,G (ItΓ M k))=λ _=>[]:=by funext j;rcases j with j| (_| _| _| _)<;>rfl
lemma r6 (i:G (J⊕J)):(ma (λ _=>[]) i [] [] []:∀ k,G (ItΓ M k))=update (λ _=>[]:∀ k,G (ItΓ M k)) (inr IX.I) i:=(kx (λ _=>[]) [] [] [] [] i).symm.trans (by rw[r5])
lemma r7 (o:Y):(ma (λ _=>[]) [] [] [] o:∀ k,G (ItΓ M k))=update (λ _=>[]:∀ k,G (ItΓ M k)) (inr IX.O) o:=(r0 (λ _=>[]) [] [] [] [] o).symm.trans (by rw[r5])
end Lib.Machines.Iter
end
section
namespace Lib.Machines.Iter
open Sum (inl inr)
open Function (update)
open Turing.TM2 (step stepAux)
open Turing PEqualNP.Library
variable {M:FinTM2} (e₀:J->G0 M) (d₀:G0 M->J) (e₁:G1 M->J)
variable (v:M.σ) (S:∀ k,G (M.Γ k))
lemma m9 (b:Z (J⊕J)) (a:J) (i:G (J⊕J)) (cn t o:Y):step (d1 M e₀ d₀ e₁) (⟨some (inr IL.l1),(v,b),ma S (inl a::i) cn t o⟩:mj M)=some ⟨some (inr IL.l1),(v,some (inl a)),ma S i cn (a::t) o⟩:=by simp[step,d1,stepAux,kx,kz,mbb,bit]
lemma maa (b:Z (J⊕J)) (a:J) (i:G (J⊕J)) (cn t o:Y):step (d1 M e₀ d₀ e₁) (⟨some (inr IL.l1),(v,b),ma S (inr a::i) cn t o⟩:mj M)=some ⟨some (inr IL.l1),(v,some (inr a)),ma S i (a::cn) t o⟩:=by simp[step,d1,stepAux,kx,ky,mbb,bit]
lemma mab (b:Z (J⊕J)) (cn t o:Y):step (d1 M e₀ d₀ e₁) (⟨some (inr IL.l1),(v,b),ma S [] cn t o⟩:mj M)=some ⟨some (inr IL.l2),(v,none),ma S [] cn t o⟩:=by simp[step,d1,stepAux,kx]
lemma mx (o:Y):∀(i:G (J⊕J)) (cn t:Y) (b:Z (J⊕J)),(SB (d1 M e₀ d₀ e₁))^[i.length+1] (some (⟨some (inr IL.l1),(v,b),ma S i cn t o⟩:mj M))=some ⟨some (inr IL.l2),(v,none),ma S [] ((i.filterMap Sum.getRight?).reverse++cn) ((i.filterMap Sum.getLeft?).reverse++t) o⟩:=by intro i;induction i with| nil=>intro cn t b;exact mab e₀ d₀ e₁ v S b cn t o| cons x i ih=>intro cn t b;rw[U4,U2];cases x with| inl a=>have e:(SB (d1 M e₀ d₀ e₁)) (some (⟨some (inr IL.l1),(v,b),ma S (inl a::i) cn t o⟩:mj M))=some ⟨some (inr IL.l1),(v,some (inl a)),ma S i cn (a::t) o⟩:=m9 e₀ d₀ e₁ v S b a i cn t o;rw[e,ih];simp[Um]| inr a=>have e:(SB (d1 M e₀ d₀ e₁)) (some (⟨some (inr IL.l1),(v,b),ma S (inr a::i) cn t o⟩:mj M))=some ⟨some (inr IL.l1),(v,some (inr a)),ma S i (a::cn) t o⟩:=maa e₀ d₀ e₁ v S b a i cn t o;rw[e,ih];simp[Um]
lemma r8 (b:Z (J⊕J)) (a:J) (i:G (J⊕J)) (cn t o:Y):step (d1 M e₀ d₀ e₁) (⟨some (inr IL.l2),(v,b),ma S i cn (a::t) o⟩:mj M)=some ⟨some (inr IL.l2),(v,some (inl a)),ma (update S M.k₀ (e₀ a::S M.k₀)) i cn t o⟩:=by simp[step,d1,stepAux,kz,kw,bit]
lemma mac (b:Z (J⊕J)) (i:G (J⊕J)) (cn o:Y):step (d1 M e₀ d₀ e₁) (⟨some (inr IL.l2),(v,b),ma S i cn [] o⟩:mj M)=some ⟨some (inr IL.l3),(v,none),ma S i cn [] o⟩:=by simp[step,d1,stepAux,kz]
lemma my (i:G (J⊕J)) (cn o:Y):∀(t:Y) (S:∀ k,G (M.Γ k)) (b:Z (J⊕J)),(SB (d1 M e₀ d₀ e₁))^[t.length+1] (some (⟨some (inr IL.l2),(v,b),ma S i cn t o⟩:mj M))=some ⟨some (inr IL.l3),(v,none),ma (update S M.k₀ (t.reverse.map e₀++S M.k₀)) i cn [] o⟩:=by
 intro t
 induction t with
 | nil=>
  intro S b
  have:update S M.k₀ (([]:Y).reverse.map e₀++S M.k₀)=S:=by simp
  rw[this];exact mac e₀ d₀ e₁ v S b i cn o
 | cons a t ih=>intro S b;rw[U4,U2];have e:(SB (d1 M e₀ d₀ e₁)) (some (⟨some (inr IL.l2),(v,b),ma S i cn (a::t) o⟩:mj M))=some ⟨some (inr IL.l2),(v,some (inl a)),ma (update S M.k₀ (e₀ a::S M.k₀)) i cn t o⟩:=r8 e₀ d₀ e₁ v S b a i cn t o;rw[e,ih];simp
lemma r9 (b:Z (J⊕J)) (a:J) (i:G (J⊕J)) (cn t o:Y):step (d1 M e₀ d₀ e₁) (⟨some (inr IL.l3),(v,b),ma S i (a::cn) t o⟩:mj M)=some ⟨some (inl M.main),(v,some (inl a)),ma S i cn t o⟩:=by simp[step,d1,stepAux,ky]
lemma mad (b:Z (J⊕J)) (i:G (J⊕J)) (t o:Y):step (d1 M e₀ d₀ e₁) (⟨some (inr IL.l3),(v,b),ma S i [] t o⟩:mj M)=some ⟨some (inr IL.l5),(v,none),ma S i [] t o⟩:=by simp[step,d1,stepAux,ky]
lemma ra (b:Z (J⊕J)) (y:G1 M) (m:G (G1 M)) (i:G (J⊕J)) (cn t o:Y):step (d1 M e₀ d₀ e₁) (⟨some (inr IL.l4),(v,b),ma (update S M.k₁ (y::m)) i cn t o⟩:mj M)=some ⟨some (inr IL.l4),(v,some (inl (e₁ y))),ma (update S M.k₁ m) i cn (e₁ y::t) o⟩:=by simp[step,d1,stepAux,kz,kw,bit]
lemma mae (b:Z (J⊕J)) (i:G (J⊕J)) (cn t o:Y):step (d1 M e₀ d₀ e₁) (⟨some (inr IL.l4),(v,b),ma (update S M.k₁ []) i cn t o⟩:mj M)=some ⟨some (inr IL.l2),(v,none),ma (update S M.k₁ []) i cn t o⟩:=by simp[step,d1,stepAux,kw]
lemma mz (i:G (J⊕J)) (cn o:Y):∀(m:G (G1 M)) (t:Y) (b:Z (J⊕J)),(SB (d1 M e₀ d₀ e₁))^[m.length+1] (some (⟨some (inr IL.l4),(v,b),ma (update S M.k₁ m) i cn t o⟩:mj M))=some ⟨some (inr IL.l2),(v,none),ma (update S M.k₁ []) i cn (m.reverse.map e₁++t) o⟩:=by intro m;induction m with| nil=>intro t b;exact mae e₀ d₀ e₁ v S b i cn t o| cons y m ih=>intro t b;rw[U4,U2];have e:(SB (d1 M e₀ d₀ e₁)) (some (⟨some (inr IL.l4),(v,b),ma (update S M.k₁ (y::m)) i cn t o⟩:mj M))=some ⟨some (inr IL.l4),(v,some (inl (e₁ y))),ma (update S M.k₁ m) i cn (e₁ y::t) o⟩:=ra e₀ d₀ e₁ v S b y m i cn t o;rw[e,ih];simp
lemma rb (b:Z (J⊕J)) (y:G0 M) (m:G (G0 M)) (i:G (J⊕J)) (cn t o:Y):step (d1 M e₀ d₀ e₁) (⟨some (inr IL.l5),(v,b),ma (update S M.k₀ (y::m)) i cn t o⟩:mj M)=some ⟨some (inr IL.l5),(v,some (inl (d₀ y))),ma (update S M.k₀ m) i cn (d₀ y::t) o⟩:=by simp[step,d1,stepAux,kz,kw,bit]
lemma maf (b:Z (J⊕J)) (i:G (J⊕J)) (cn t o:Y):step (d1 M e₀ d₀ e₁) (⟨some (inr IL.l5),(v,b),ma (update S M.k₀ []) i cn t o⟩:mj M)=some ⟨some (inr IL.l6),(v,none),ma (update S M.k₀ []) i cn t o⟩:=by simp[step,d1,stepAux,kw]
lemma m0 (i:G (J⊕J)) (cn o:Y):∀(m:G (G0 M)) (t:Y) (b:Z (J⊕J)),(SB (d1 M e₀ d₀ e₁))^[m.length+1] (some (⟨some (inr IL.l5),(v,b),ma (update S M.k₀ m) i cn t o⟩:mj M))=some ⟨some (inr IL.l6),(v,none),ma (update S M.k₀ []) i cn (m.reverse.map d₀++t) o⟩:=by intro m;induction m with| nil=>intro t b;exact maf e₀ d₀ e₁ v S b i cn t o| cons y m ih=>intro t b;rw[U4,U2];have e:(SB (d1 M e₀ d₀ e₁)) (some (⟨some (inr IL.l5),(v,b),ma (update S M.k₀ (y::m)) i cn t o⟩:mj M))=some ⟨some (inr IL.l5),(v,some (inl (d₀ y))),ma (update S M.k₀ m) i cn (d₀ y::t) o⟩:=rb e₀ d₀ e₁ v S b y m i cn t o;rw[e,ih];simp
lemma rc (b:Z (J⊕J)) (a:J) (i:G (J⊕J)) (cn t o:Y):step (d1 M e₀ d₀ e₁) (⟨some (inr IL.l6),(v,b),ma S i cn (a::t) o⟩:mj M)=some ⟨some (inr IL.l6),(v,some (inl a)),ma S i cn t (a::o)⟩:=by simp[step,d1,stepAux,kz,r0,bit]
lemma mag (b:Z (J⊕J)) (i:G (J⊕J)) (cn o:Y):step (d1 M e₀ d₀ e₁) (⟨some (inr IL.l6),(v,b),ma S i cn [] o⟩:mj M)=some ⟨none,(v,none),ma S i cn [] o⟩:=by simp[step,d1,stepAux,kz]
lemma m1 (i:G (J⊕J)) (cn:Y):∀(t o:Y) (b:Z (J⊕J)),(SB (d1 M e₀ d₀ e₁))^[t.length+1] (some (⟨some (inr IL.l6),(v,b),ma S i cn t o⟩:mj M))=some ⟨none,(v,none),ma S i cn [] (t.reverse++o)⟩:=by intro t;induction t with| nil=>intro o b;exact mag e₀ d₀ e₁ v S b i cn o| cons a t ih=>intro o b;rw[U4,U2];have e:(SB (d1 M e₀ d₀ e₁)) (some (⟨some (inr IL.l6),(v,b),ma S i cn (a::t) o⟩:mj M))=some ⟨some (inr IL.l6),(v,some (inl a)),ma S i cn t (a::o)⟩:=rc e₀ d₀ e₁ v S b a i cn t o;rw[e,ih];simp
lemma rd (k:M.K):update (λ _=>[]:∀ k,G (M.Γ k)) k []=λ _=>[]:=Function.update_eq_self k (λ _=>[]:∀ k,G (M.Γ k))
end Lib.Machines.Iter
end
section
namespace Lib.Machines.Iter
open Sum (inl inr)
open Function (update)
open Turing.TM2 (step stepAux)
open Polynomial (C X eval)
open Turing PEqualNP.Library
variable {M:FinTM2} (e₀:J->G0 M) (d₀:G0 M->J) (e₁:G1 M->J)
lemma re (g:Y->Y) (p:PN) (hd:∀ a,d₀ (e₀ a)=a) (h0:∀ z:Y,∃(s:ℕ) (m:G (G1 M)),s<= p.eval z.length/\(SB M.m)^[s] (some (initList M (z.map e₀)))=some (haltList M m)/\m.map e₁=g z):∀(cn z:Y) (L:ℕ) (b:Z (J⊕J)),(∀ j≤ cn.length,(g^[j] z).length<= L)->∃ n,n<= cn.length*(p.eval L+2*L+3)+2*L+3/\(SB (d1 M e₀ d₀ e₁))^[n] (some (⟨some (inr IL.l3),((I0 M),b),ma (update (λ _=>[]) M.k₀ (z.map e₀)) [] cn [] []⟩:mj M))=some ⟨none,((I0 M),none),ma (λ _=>[]) [] [] [] (g^[cn.length] z)⟩:=by
 intro cn
 induction cn with
 | nil=>
  intro z L b hL
  have hz:((z.map e₀).reverse.map d₀).reverse=z:=by
   rw[List.map_reverse,Ve,Vg]
   conv_rhs=>rw[<-List.map_id z]
   exact Vf λ a _=>hd a
  have q1:(SB (d1 M e₀ d₀ e₁))^[1] (some (⟨some (inr IL.l3),((I0 M),b),ma (update (λ _=>[]) M.k₀ (z.map e₀)) [] [] [] []⟩:mj M))=some ⟨some (inr IL.l5),((I0 M),none),ma (update (λ _=>[]) M.k₀ (z.map e₀)) [] [] [] []⟩:=mad e₀ d₀ e₁ (I0 M) _ b [] [] [];have q2:=m0 e₀ d₀ e₁ (I0 M) (λ _=>[]) [] [] [] (z.map e₀) [] none;rw[rd,U5] at q2;have q3:=m1 e₀ d₀ e₁ (I0 M) (λ _=>[]) [] [] ((z.map e₀).reverse.map d₀) [] none;rw[U5,hz] at q3;refine ⟨_,?_,d6 _ (d6 _ q1 q2) q3⟩;have h1:z.length<= L:=hL 0 (Nat.zero_le _);simp only[Uz,Uo,List.length_nil] at h1 ⊢;omega
 | cons a cn ih=>
  intro z L b hL;obtain ⟨s,m,hs,hm,hmg⟩:=h0 z;rw[U4] at hL;have h1:z.length<= L:=hL 0 (Nat.zero_le _);have hgz:(g z).length<= L:=hL 1 (by omega)
  have hml:m.length=(g z).length:=by rw[<-hmg,Uo]
  have q1:(SB (d1 M e₀ d₀ e₁))^[1] (some (⟨some (inr IL.l3),((I0 M),b),ma (update (λ _=>[]) M.k₀ (z.map e₀)) [] (a::cn) [] []⟩:mj M))=some (mak (some (inl a)) [] cn [] [] (initList M (z.map e₀))):=by rw[r3];exact r9 e₀ d₀ e₁ (I0 M) _ b a [] cn [] []
  have q2:=j1 (step M.m) (step (d1 M e₀ d₀ e₁)) (mak (some (inl a)) [] cn [] []) (mat e₀ d₀ e₁ (some (inl a)) [] cn [] [])
   s _ _ hm
  rw[r4] at q2;have q3:=mz e₀ d₀ e₁ (I0 M) (λ _=>[]) [] cn [] m [] (some (inl a));rw[rd,U5,List.map_reverse,hmg] at q3;have q4:=my e₀ d₀ e₁ (I0 M) [] cn [] (g z).reverse (λ _=>[]) none;rw[U5,Ve] at q4
  obtain ⟨n,hn,q5⟩:=ih (g z) L none (λ j hj=>by
   have:=hL (j+1) (by omega)
   rwa[U2] at this)
  have e:g^[(a::cn).length] z=g^[cn.length] (g z):=U2 g _ z;rw[e];refine ⟨_,?_,d6 _ (d6 _ (d6 _ (d6 _ q1 q2) q3) q4) q5⟩;have hp:p.eval z.length<= p.eval L:=j5 p (by omega);rw[Uz,U4,Nat.succ_mul];generalize cn.length*(p.eval L+2*L+3)=A at hn ⊢;omega
lemma rf (g:Y->Y) (p:PN) (hd:∀ a,d₀ (e₀ a)=a) (h0:∀ z:Y,∃(s:ℕ) (m:G (G1 M)),s<= p.eval z.length/\(SB M.m)^[s] (some (initList M (z.map e₀)))=some (haltList M m)/\m.map e₁=g z) (y u:Y) (L:ℕ) (hL:∀ j≤ u.length,(g^[j] y).length<= L):∃ n,n<= u.length*(p.eval L+2*L+3)+2*L+2*y.length+u.length+5/\(SB (d1 M e₀ d₀ e₁))^[n] (some (initList (mq M e₀ d₀ e₁) (EP (y,u))))=some (haltList (mq M e₀ d₀ e₁) (g^[u.length] y)):=by
 have q1:(SB (d1 M e₀ d₀ e₁))^[(encodePair (y,u)).length+1] (some (initList (mq M e₀ d₀ e₁) (EP (y,u))))=some (⟨some (inr IL.l2),((I0 M),none),ma (λ _=>[]) [] u.reverse y.reverse []⟩:mj M):=by
  have:=mx e₀ d₀ e₁ (I0 M) (λ _=>[]) [] (EP (y,u)) [] [] none
  rw[ks,kt,U5,U5,r6] at this;exact (congrArg (λ c=>(SB (d1 M e₀ d₀ e₁))^[(encodePair (y,u)).length+1] (some c)) (d4 (mq M e₀ d₀ e₁) (EP (y,u)))).trans this
 have q2:=my e₀ d₀ e₁ (I0 M) [] u.reverse [] y.reverse (λ _=>[]) none;rw[U5,Ve] at q2;obtain ⟨n,hn,q3⟩:=re e₀ d₀ e₁ g p hd h0 u.reverse y L none (by rw[Uz];exact hL);rw[Uz] at hn q3;rw[r7] at q3;have h1:(SB (d1 M e₀ d₀ e₁))^[n] (some (⟨some (inr IL.l3),((I0 M),none),ma (update (λ _=>[]) M.k₀ (y.map e₀)) [] u.reverse [] []⟩:mj M))=some (haltList (mq M e₀ d₀ e₁) (g^[u.length] y)):=q3.trans (congrArg some (d5 (mq M e₀ d₀ e₁) (g^[u.length] y))).symm;refine ⟨_,?_,d6 _ (d6 _ q1 q2) h1⟩;rw[d9,Uz];omega
lemma rg (g:Y->Y) (m:Y->ℕ) (hm:∀ y:Y,m (g y)<= m y) (hg:∀ y:Y,(g y).length<= y.length+m y) (y:Y):∀ j:ℕ,m (g^[j] y)<= m y/\(g^[j] y).length<= y.length+j*m y:=by intro j;induction j with| zero=>simp| succ j ih=>rw[V1,Nat.succ_mul];have h1:=hm (g^[j] y);have h2:=hg (g^[j] y);obtain ⟨i1,i2⟩:=ih;generalize j*m y=A at i2 ⊢;exact ⟨by omega,by omega⟩
lemma rh (A B L V y u:ℕ) (hLV:L<= V) (hAB:A<= B):A+2*L+2*y+u+5<= B+2*V+3*(y+u)+5:=by omega
lemma iter_polyTime_measure (g:Y->Y) (c:V0 (λ x:Y=>x) (λ x:Y=>x) g) (m:Y->ℕ) (a:ℕ) (hm:∀ y:Y,m (g y)<= m y) (hg:∀ y:Y,(g y).length<= y.length+m y) (ha:∀ y:Y,m y<= a*y.length+a):Nonempty (V0 EP (λ x:Y=>x) (λ p:Y×Y=>g^[p.2.length] p.1)):=by
 let e₀:J->G0 c.tm:=c.inputAlphabet.invFun;let d₀:G0 c.tm->J:=c.inputAlphabet;let e₁:G1 c.tm->J:=c.outputAlphabet
 let W:PN:=
  X+X*(C a*X+C a)
 let T:PN:=
  X*(c.time.comp W+C 2*W+C 3)+C 2*W+C 3*X+C 5
 have hd:∀ a,d₀ (e₀ a)=a:=λ a=>c.inputAlphabet.right_inv a
 have h3:∀ z:Y,∃(s:ℕ) (m:G (G1 c.tm)),s<= c.time.eval z.length/\(SB c.tm.m)^[s] (some (initList c.tm (z.map e₀)))=some (haltList c.tm m)/\m.map e₁=g z:=by
  intro z;refine ⟨(c.outputsFun z).steps,List.map c.outputAlphabet.invFun (g z),(c.outputsFun z).steps_le_m,(c.outputsFun z).evals_in_steps,?_⟩;rw[Vg]
  conv_rhs=>rw[<-List.map_id (g z)]
  exact Vf λ y _=>c.outputAlphabet.right_inv y
 have h5:∀ q:Y×Y,∃ n,n<= T.eval (EP q).length/\(SB (d1 c.tm e₀ d₀ e₁))^[n] (some (initList (mq c.tm e₀ d₀ e₁) (EP q)))=some (haltList (mq c.tm e₀ d₀ e₁) (g^[q.2.length] q.1)):=by
  rintro ⟨y,u⟩
  have hL:∀ j≤ u.length,(g^[j] y).length<= y.length+u.length*(a*y.length+a):=by intro j hj;have h1:=(rg g m hm hg y j).2;have h2:j*m y<= u.length*(a*y.length+a):=Nat.mul_le_mul hj (ha y);omega
  obtain ⟨n,hn,hr⟩:=rf e₀ d₀ e₁ g c.time hd h3 y u (y.length+u.length*(a*y.length+a)) hL;have h4:y.length+u.length*(a*y.length+a)<=(y.length+u.length)+(y.length+u.length)*(a*(y.length+u.length)+a):=Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (Uf (Va _ (by omega)) _));have hp:=j5 c.time h4;have h0:u.length*(eval (y.length+u.length*(a*y.length+a)) c.time+2*(y.length+u.length*(a*y.length+a))+3)<=(y.length+u.length)*(eval ((y.length+u.length)+(y.length+u.length)*(a*(y.length+u.length)+a)) c.time+2*((y.length+u.length)+(y.length+u.length)*(a*(y.length+u.length)+a))+3):=Nat.mul_le_mul (by omega) (by omega);refine ⟨n,hn.trans ?_,hr⟩;simp only[T,W,Ug,Uh,Ui,Uj,Polynomial.eval_comp,d9];exact rh _ _ _ _ _ _ h4 h0
 have ho:∀ q,TM2OutputsInTime (mq c.tm e₀ d₀ e₁) ((EP q).map (V8 _).invFun) (some ((g^[q.2.length] q.1).map (V8 _).invFun)) (T.eval (EP q).length):=λ q=>{steps:=V4 (h5 q),evals_in_steps:=(congrArg (λ l=>(SB (d1 c.tm e₀ d₀ e₁))^[V4 (h5 q)] (some (initList (mq c.tm e₀ d₀ e₁) l))) (Vd (EP q))).trans ((V3 (h5 q)).2.trans (congrArg (λ l=>some (haltList (mq c.tm e₀ d₀ e₁) l)) (Vd (g^[q.2.length] q.1)).symm)),steps_le_m:=(V3 (h5 q)).1};exact ⟨{tm:=mq c.tm e₀ d₀ e₁,inputAlphabet:=V8 _,outputAlphabet:=V8 _,time:=T,outputsFun:=ho}⟩
lemma iter_polyTime (g:Y->Y) (c:V0 (λ x:Y=>x) (λ x:Y=>x) g) (k:ℕ) (hk:∀ y:Y,(g y).length<= y.length+k):CP EP (λ x:Y=>x) (λ p:Y×Y=>g^[p.2.length] p.1):=iter_polyTime_measure g c (λ _=>k) k (λ _=>le_rfl) hk (λ _=>Nat.le_add_left k _)
end Lib.Machines.Iter
end
section
namespace Lib.Machines
open Sum (inl inr)
open PEqualNP.Library
lemma d2 {α β γ:Type} (h:α->β) (φ:β->Z γ) (g:α->γ) (hφ:∀ a,φ (h a)=some (g a)) (l:G α):(l.map h).filterMap φ=l.map g:=by induction l with| nil=>rfl| cons a l ih=>simp[hφ,ih]
lemma d8 {α β γ:Type} (h:α->β) (φ:β->Z γ) (hφ:∀ a,φ (h a)=none) (l:G α):(l.map h).filterMap φ=[]:=by induction l with| nil=>rfl| cons a l ih=>simp[hφ,ih]
lemma cpt_comp {α β γ αΓ βΓ γΓ:Type} {ea:α->G αΓ} {eb:β->G βΓ}
 {ec:γ->G γΓ} {f:α->β} {g:β->γ}
 (hf:CP ea eb f)
 (hg:CP eb ec g) :
 CP ea ec (λ a=>g (f a)):=by
 obtain ⟨c1⟩:=hf;obtain ⟨c2⟩:=hg;exact js ea eb ec f g c1 c2
lemma d84:CP EP EP (λ p:Y×Y=>(p.2,p.1)):=by
 refine d10 _ _ _ (λ s:J⊕J=>Sum.elim (λ _=>none) (λ b=>some (inl b)) s) (λ s:J⊕J=>Sum.elim (λ b=>some (inr b)) (λ _=>none) s) ?_
 rintro ⟨x,w⟩;simp only[encodePair,Un];rw[d8 inl _ (λ _=>rfl) x,d2 inr _ inl (λ _=>rfl) w,d2 inl _ inr (λ _=>rfl) x,d8 inr _ (λ _=>rfl) w];simp
lemma ri:CP (λ x:Y=>x) EP (λ x:Y=>(x,x)):=by
 refine d10 _ _ _ (λ b:J=>some (inl b)) (λ b:J=>some (inr b)) ?_
 intro x
 have h1:=d2 (λ b:J=>b) (λ b:J=>some (inl (β:=J) b))
  inl (λ _=>rfl) x
 have h2:=d2 (λ b:J=>b) (λ b:J=>some (inr (α:=J) b))
  inr (λ _=>rfl) x
 simp only[List.map_id'] at h1 h2;simp only[encodePair,h1,h2]
lemma d170:CP EP (λ x:Y=>x) (λ p:Y×Y=>p.1):=by
 refine d7 _ _ _ (λ s:J⊕J=>Sum.elim (λ b=>some b) (λ _=>none) s) ?_
 rintro ⟨x,w⟩;simp only[encodePair,Un];rw[d2 inl _ (λ b=>b) (λ _=>rfl) x,d8 inr _ (λ _=>rfl) w];simp
lemma d169:CP EP (λ x:Y=>x) (λ p:Y×Y=>p.2):=by
 refine d7 _ _ _ (λ s:J⊕J=>Sum.elim (λ _=>none) (λ b=>some b) s) ?_
 rintro ⟨x,w⟩;simp only[encodePair,Un];rw[d8 inl _ (λ _=>rfl) x,d2 inr _ (λ b=>b) (λ _=>rfl) w];simp
lemma d74:CP EP (λ x:Y=>x) (λ p:Y×Y=>p.1++p.2):=by
 refine d7 _ _ _ (λ s:J⊕J=>Sum.elim (λ b=>some b) (λ b=>some b) s) ?_
 rintro ⟨x,w⟩;simp only[encodePair,Un];rw[d2 inl _ (λ b=>b) (λ _=>rfl) x,d2 inr _ (λ b=>b) (λ _=>rfl) w];simp
lemma d38 {f:Y->Y} (hf:LC f):CP EP EP (λ p:Y×Y=>(f p.1,p.2)):=by obtain ⟨c⟩:=hf;exact kv f c
lemma rj {g:Y->Y} (hg:LC g):CP EP EP (λ p:Y×Y=>(p.1,g p.2)):=cpt_comp (cpt_comp d84 (d38 hg)) d84
lemma cpt_pair {f g:Y->Y} (hf:LC f) (hg:LC g):CP (λ x:Y=>x) EP (λ x:Y=>(f x,g x)):=cpt_comp (cpt_comp ri (rj hg)) (d38 hf)
lemma cpt_id:LC (λ x:Y=>x):=by
 refine d7 _ _ _ (λ b:J=>some b) ?_
 intro x;have h:=d2 (λ b:J=>b) (λ b:J=>some b) (λ b=>b) (λ _=>rfl) x;simp only[List.map_id'] at h;exact h.symm
end Lib.Machines
end
section
namespace Lib.Machines
open Function (update)
open Turing.TM2 (step stepAux)
open Polynomial (C X eval)
open Turing
def fstRun {Γ₀ Γ₁ Q:Type} (δ:Q->Γ₀->Q×Z Γ₁) (fin:Q->Z Γ₁):Q->G Γ₀->G Γ₁
 | q,[]=>(fin q).toList
 | q,a::l=>(δ q a).2.toList++fstRun δ fin (δ q a).1 l
def fstRun2 {Γ₀ Γ₁ Q:Type} (δ:Q->Γ₀->Q×Z Γ₁×Z Γ₁) (fin:Q->Z Γ₁):Q->G Γ₀->G Γ₁
 | q,[]=>(fin q).toList
 | q,a::l=>(δ q a).2.1.toList++(δ q a).2.2.toList++fstRun2 δ fin (δ q a).1 l
lemma rk {Γ₀ Γ₁ Q:Type} (δ:Q->Γ₀->Q×Z Γ₁) (fin:Q->Z Γ₁) (q:Q) (l:G Γ₀):fstRun δ fin q l=fstRun2 (λ q a=>((δ q a).1,(δ q a).2,none)) fin q l:=by induction l generalizing q with| nil=>rfl| cons a l ih=>simp[fstRun,fstRun2,ih]
inductive TrK:Type
 | inp| tmp| out
 deriving DecidableEq
instance:Fintype TrK:=V9 [.inp,.tmp,.out] (λ x=>by cases x<;>simp)
variable {Γ₀ Γ₁ Q:Type}
abbrev TrΓ (Γ₀ Γ₁ Q:Type):TrK->Type
 | .inp=>Γ₀
 | .tmp=>Q×Z Γ₀
 | .out=>Γ₁
abbrev TrS (Γ₀ Q:Type):Type:=Q×Z Γ₀×J
def maz (δ:Q->Γ₀->Q×Z Γ₁×Z Γ₁) (fin:Q->Z Γ₁):Q×Z Γ₀->Z Γ₁
 | (q,some a)=>(δ q a).2.1
 | (q,none)=>fin q
def ma0 (δ:Q->Γ₀->Q×Z Γ₁×Z Γ₁):Q×Z Γ₀->Z Γ₁
 | (q,some a)=>(δ q a).2.2
 | (_,none)=>none
def ma1 (δ:Q->Γ₀->Q×Z Γ₁×Z Γ₁) (fin:Q->Z Γ₁) (e:Q×Z Γ₀):G Γ₁:=(maz δ fin e).toList++(ma0 δ e).toList
def rl (δ:Q->Γ₀->Q×Z Γ₁×Z Γ₁):Q->G Γ₀->G (Q×Z Γ₀)
 | q,[]=>[(q,none)]
 | q,a::l=>(q,some a)::rl δ (δ q a).1 l
lemma rm (δ:Q->Γ₀->Q×Z Γ₁×Z Γ₁) (q:Q) (l:G Γ₀):(rl δ q l).length=l.length+1:=by induction l generalizing q with| nil=>rfl| cons a l ih=>simp[rl,ih]
lemma rn (δ:Q->Γ₀->Q×Z Γ₁×Z Γ₁) (fin:Q->Z Γ₁) (q:Q) (l:G Γ₀):(rl δ q l).flatMap (ma1 δ fin)=fstRun2 δ fin q l:=by induction l generalizing q with| nil=>simp[rl,ma1,maz,ma0,fstRun2]| cons a l ih=>simp[rl,ma1,maz,ma0,fstRun2,ih]
def ro (o:TrS Γ₀ Q->Z Γ₁) (d:Z Γ₁) (next:ST (TrΓ Γ₀ Γ₁ Q) J (TrS Γ₀ Q)):ST (TrΓ Γ₀ Γ₁ Q) J (TrS Γ₀ Q):=.branch (λ s=>(o s).isSome)
 (match d with
  | some dd=>.push .out (λ s=>(o s).getD dd) next
  | none=>next)
 next
def mg (δ:Q->Γ₀->Q×Z Γ₁×Z Γ₁) (fin:Q->Z Γ₁) (q₀:Q) (d:Z Γ₁):J->ST (TrΓ Γ₀ Γ₁ Q) J (TrS Γ₀ Q)
 | false=>
  .pop .inp (λ s o=>(s.1,o,o.isSome))
   (.branch (λ s=>s.2.2) (.push .tmp (λ s=>(s.1,s.2.1)) (.load (λ s=>(match s.2.1 with
    | some a=>(δ s.1 a).1
    | none=>s.1,none,false))
    (.goto λ _=>false)))
    (.push .tmp (λ s=>(s.1,none)) (.load (λ _=>(q₀,none,false)) (.goto λ _=>true))))
 | true=>
  .pop .tmp (λ _ o=>match o with
   | some e=>(e.1,e.2,true)
   | none=>(q₀,none,false))
   (.branch (λ s=>s.2.2) (ro (λ s=>ma0 δ (s.1,s.2.1)) d (ro (λ s=>maz δ fin (s.1,s.2.1)) d (.goto λ _=>true))) .halt)
def trM [Fintype Γ₀] [Fintype Q] (δ:Q->Γ₀->Q×Z Γ₁×Z Γ₁) (fin:Q->Z Γ₁) (q₀:Q) (d:Z Γ₁):FinTM2 where
 K:=TrK
 k₀:=.inp
 k₁:=.out
 Γ:=TrΓ Γ₀ Γ₁ Q
 Λ:=J
 main:=false
 σ:=TrS Γ₀ Q
 initialState:=(q₀,none,false)
 Γk₀Fin:=inferInstanceAs (Fintype Γ₀)
 m:=mg δ fin q₀ d
def mf (l:G Γ₀) (t:G (Q×Z Γ₀)) (u:G Γ₁):∀ k,G (TrΓ Γ₀ Γ₁ Q k)
 | .inp=>l
 | .tmp=>t
 | .out=>u
lemma rp (l l':G Γ₀) (t:G (Q×Z Γ₀)) (u:G Γ₁):update (mf l t u) .inp l'=mf l' t u:=by funext k;cases k<;>simp[mf]
lemma rq (l:G Γ₀) (t t':G (Q×Z Γ₀)) (u:G Γ₁):update (mf l t u) .tmp t'=mf l t' u:=by funext k;cases k<;>simp[mf]
lemma rr (l:G Γ₀) (t:G (Q×Z Γ₀)) (u u':G Γ₁):update (mf l t u) .out u'=mf l t u':=by funext k;cases k<;>simp[mf]
lemma rs (l:G Γ₀):(mf l [] []:∀ k,G (TrΓ Γ₀ Γ₁ Q k))=update (λ _=>[]:∀ k,G (TrΓ Γ₀ Γ₁ Q k)) .inp l:=by funext k;cases k<;>simp[mf]
lemma rt (u:G Γ₁):(mf [] [] u:∀ k,G (TrΓ Γ₀ Γ₁ Q k))=update (λ _=>[]:∀ k,G (TrΓ Γ₀ Γ₁ Q k)) .out u:=by funext k;cases k<;>simp[mf]
abbrev mo (Γ₀ Γ₁ Q:Type):Type:=CF (TrΓ Γ₀ Γ₁ Q) J (TrS Γ₀ Q)
lemma ru (o:TrS Γ₀ Q->Z Γ₁) (d:Z Γ₁) (hd:∀ _:Γ₁,d≠none) (next:ST (TrΓ Γ₀ Γ₁ Q) J (TrS Γ₀ Q)) (s:TrS Γ₀ Q) (l:G Γ₀) (t:G (Q×Z Γ₀)) (u:G Γ₁):stepAux (ro o d next) s (mf l t u)=stepAux next s (mf l t ((o s).toList++u)):=by cases ho:o s with| none=>cases d<;>simp[ro,stepAux,ho]| some y=>cases d with| none=>exact absurd rfl (hd y)| some dd=>simp[ro,stepAux,ho,mf,rr]
variable (δ:Q->Γ₀->Q×Z Γ₁×Z Γ₁) (fin:Q->Z Γ₁) (q₀:Q) (d:Z Γ₁)
lemma rv (s:TrS Γ₀ Q) (a:Γ₀) (l:G Γ₀) (t:G (Q×Z Γ₀)) (u:G Γ₁):step (mg δ fin q₀ d) (⟨some false,s,mf (a::l) t u⟩:mo Γ₀ Γ₁ Q)=some ⟨some false,((δ s.1 a).1,none,false),mf l ((s.1,some a)::t) u⟩:=by simp[step,mg,stepAux,mf,rp,rq]
lemma rx (s:TrS Γ₀ Q) (t:G (Q×Z Γ₀)) (u:G Γ₁):step (mg δ fin q₀ d) (⟨some false,s,mf [] t u⟩:mo Γ₀ Γ₁ Q)=some ⟨some true,(q₀,none,false),mf [] ((s.1,none)::t) u⟩:=by simp[step,mg,stepAux,mf,rp,rq]
lemma ry (hd:∀ _:Γ₁,d≠none) (s:TrS Γ₀ Q) (e:Q×Z Γ₀) (t:G (Q×Z Γ₀)) (u:G Γ₁):step (mg δ fin q₀ d) (⟨some true,s,mf [] (e::t) u⟩:mo Γ₀ Γ₁ Q)=some ⟨some true,(e.1,e.2,true),mf [] t (ma1 δ fin e++u)⟩:=by simp only[step,mg,stepAux];have e1:(mf [] (e::t) u:∀ k,G (TrΓ Γ₀ Γ₁ Q k)) .tmp=e::t:=rfl;rw[e1];simp only[List.head?_cons,List.tail_cons,Bool.cond_true];rw[rq,ru _ _ hd,ru _ _ hd];simp[stepAux,ma1]
lemma rz (s:TrS Γ₀ Q) (u:G Γ₁):step (mg δ fin q₀ d) (⟨some true,s,mf [] [] u⟩:mo Γ₀ Γ₁ Q)=some ⟨none,(q₀,none,false),mf [] [] u⟩:=by simp[step,mg,stepAux,mf,rq]
lemma t0 (u:G Γ₁):∀(l:G Γ₀) (t:G (Q×Z Γ₀)) (s:TrS Γ₀ Q),(SB (mg δ fin q₀ d))^[l.length+1] (some (⟨some false,s,mf l t u⟩:mo Γ₀ Γ₁ Q))=some ⟨some true,(q₀,none,false),mf [] ((rl δ s.1 l).reverse++t) u⟩:=by intro l;induction l with| nil=>intro t s;exact rx δ fin q₀ d s t u| cons a l ih=>intro t s;rw[U4,U2];have e:SB (mg δ fin q₀ d) (some (⟨some false,s,mf (a::l) t u⟩:mo Γ₀ Γ₁ Q))=some ⟨some false,((δ s.1 a).1,none,false),mf l ((s.1,some a)::t) u⟩:=rv δ fin q₀ d s a l t u;rw[e,ih];simp[rl]
lemma t4 (hd:∀ _:Γ₁,d≠none):∀(t:G (Q×Z Γ₀)) (u:G Γ₁) (s:TrS Γ₀ Q),(SB (mg δ fin q₀ d))^[t.length+1] (some (⟨some true,s,mf [] t u⟩:mo Γ₀ Γ₁ Q))=some ⟨none,(q₀,none,false),mf [] [] (t.reverse.flatMap (ma1 δ fin)++u)⟩:=by intro t;induction t with| nil=>intro u s;exact rz δ fin q₀ d s u| cons e t ih=>intro u s;rw[U4,U2];have e':SB (mg δ fin q₀ d) (some (⟨some true,s,mf [] (e::t) u⟩:mo Γ₀ Γ₁ Q))=some ⟨some true,(e.1,e.2,true),mf [] t (ma1 δ fin e++u)⟩:=ry δ fin q₀ d hd s e t u;rw[e',ih];simp[List.flatMap_append]
lemma t5 [Fintype Γ₀] [Fintype Q] (hd:∀ _:Γ₁,d≠none) (l:G Γ₀):(SB (mg δ fin q₀ d))^[l.length+1+1+(l.length+1)] (some (initList (trM δ fin q₀ d) l))=some (haltList (trM δ fin q₀ d) (fstRun2 δ fin q₀ l)):=by
 refine (congrArg (λ c=>(SB (mg δ fin q₀ d))^[l.length+1+1+(l.length+1)] (some c)) (d4 (trM δ fin q₀ d) l)).trans (Eq.trans ?_ (congrArg some (d5 (trM δ fin q₀ d) (fstRun2 δ fin q₀ l))).symm);show (SB (mg δ fin q₀ d))^[l.length+1+1+(l.length+1)] (some (⟨some false,(q₀,none,false),update (λ _=>[]) .inp l⟩:mo Γ₀ Γ₁ Q))=some (⟨none,(q₀,none,false),update (λ _=>[]) .out (fstRun2 δ fin q₀ l)⟩:mo Γ₀ Γ₁ Q)
 have hA:(SB (mg δ fin q₀ d))^[l.length+1] (some (⟨some false,(q₀,none,false),mf l [] []⟩:mo Γ₀ Γ₁ Q))=some ⟨some true,(q₀,none,false),mf [] (rl δ q₀ l).reverse []⟩:=by
  have:=t0 δ fin q₀ d [] l [] (q₀,none,false)
  rw[U5] at this;exact this
 have hB:(SB (mg δ fin q₀ d))^[l.length+1+1] (some (⟨some true,(q₀,none,false),mf [] (rl δ q₀ l).reverse []⟩:mo Γ₀ Γ₁ Q))=some ⟨none,(q₀,none,false),mf [] [] (fstRun2 δ fin q₀ l)⟩:=by
  have:=t4 δ fin q₀ d hd (rl δ q₀ l).reverse [] (q₀,none,false)
  rw[Uz,rm,Ve,rn,U5] at this;exact this
 rw[U3,<-rs,hA,hB,rt]
lemma fst2_polyTime {α β αΓ βΓ Q:Type} [Fintype αΓ] [Fintype Q] (ea:α->G αΓ) (eb:β->G βΓ) (f:α->β) (δ:Q->αΓ->Q×Z βΓ×Z βΓ) (fin:Q->Z βΓ) (q₀:Q) (h:∀ a,eb (f a)=fstRun2 δ fin q₀ (ea a)):Nonempty (V0 ea eb f):=by
 classical
 let d:Z βΓ:=if h:Nonempty βΓ then some (Classical.choice h) else none
 have hd:∀ _:βΓ,d≠none:=by intro y;have hn:Nonempty βΓ:=⟨y⟩;simp[d,hn]
 have ho:∀ a,TM2OutputsInTime (trM δ fin q₀ d) ((ea a).map (V8 _).invFun) (some ((eb (f a)).map (V8 _).invFun)) ((C 2*X+C 3).eval (ea a).length):=λ a=>{steps:=(ea a).length+1+1+((ea a).length+1),evals_in_steps:=(congrArg (λ l=>(SB (mg δ fin q₀ d))^[(ea a).length+1+1+((ea a).length+1)] (some (initList (trM δ fin q₀ d) l))) (Vd (ea a))).trans ((t5 δ fin q₀ d hd (ea a)).trans (congrArg (λ l=>some (haltList (trM δ fin q₀ d) l)) ((h a).symm.trans (Vd (eb (f a))).symm))),steps_le_m:=by simp only[Ug,Uh,Ui,Uj];omega};exact ⟨{tm:=trM δ fin q₀ d,inputAlphabet:=V8 _,outputAlphabet:=V8 _,time:=C 2*X+C 3,outputsFun:=ho}⟩
lemma fst_polyTime {α β αΓ βΓ Q:Type} [Fintype αΓ] [Fintype Q] (ea:α->G αΓ) (eb:β->G βΓ) (f:α->β) (δ:Q->αΓ->Q×Z βΓ) (fin:Q->Z βΓ) (q₀:Q) (h:∀ a,eb (f a)=fstRun δ fin q₀ (ea a)):Nonempty (V0 ea eb f):=fst2_polyTime ea eb f (λ q a=>((δ q a).1,(δ q a).2,none)) fin q₀ (λ a=>(h a).trans (rk δ fin q₀ (ea a)))
lemma d11 (l:Y):Nonempty (V0 (λ x:Y=>x) (λ x:Y=>x) (λ _:Y=>l)):=by
 induction l with
 | nil=>
  refine fst_polyTime _ _ _ (λ(_:Unit) (_:J)=>((),none)) (λ _=>none) () λ s=>?_
  induction s with| nil=>rfl| cons _ _ ih=>exact ih
 | cons b l ih=>
  have hb:LC (λ _:Y=>[b]):=by
   refine fst_polyTime _ _ _ (λ(_:Unit) (_:J)=>((),none)) (λ _=>some b) () λ s=>?_
   induction s with| nil=>rfl| cons _ _ ih=>exact ih
  have h:=cpt_comp (cpt_pair hb ih) d74;exact h
end Lib.Machines
end
section
namespace Lib.Universal
def un (n:ℕ):Bits:=List.replicate n true
def pairB (a b:Bits):Bits:=un a.length++false::(a++b)
def unpairB (s:Bits):Bits×Bits:=(((s.dropWhile id).tail).take (s.takeWhile id).length,((s.dropWhile id).tail).drop (s.takeWhile id).length)
lemma unpairB_pairB (a b:Bits):unpairB (pairB a b)=(a,b):=by
 have h1:(pairB a b).takeWhile id=un a.length:=by simp[pairB,un]
 have h2:(pairB a b).dropWhile id=false::(a++b):=by simp[pairB,un]
 simp[unpairB,h1,h2,un]
end Lib.Universal
end
section
namespace Lib.Universal
@[simp] lemma un_zero:un 0=[]:=rfl
@[simp] lemma un_length (n:ℕ):(un n).length=n:=List.length_replicate
lemma un_succ (n:ℕ):un (n+1)=true::un n:=rfl
def hd (s:Bits):Bits:=s.takeWhile id
def dropN (s:Bits):Bits:=(s.dropWhile id).tail
def sel (f a b:Bits):Bits:=if f=[] then a else b
def mulU (u v:Bits):Bits:=un (u.length*v.length)
def blank (s:Bits):Bits:=s.map λ _=>false
end Lib.Universal
end
section
namespace Lib.Universal
open PEqualNP.Library Lib.Machines
lemma d39 {α β αΓ βΓ:Type} {ea:α->G αΓ} {eb:β->G βΓ}
 {f f':α->β} (h:CP ea eb f) (e:∀ a,f a=f' a) :
 CP ea eb f':=by
 obtain rfl:f=f':=funext e;exact h
lemma d119 {A B C:Type} (φl:A->Z C) (φr:B->Z C) (x:G A) (w:G B):(x.map Sum.inl++w.map Sum.inr).filterMap (Sum.elim φl φr)=x.filterMap φl++w.filterMap φr:=by
 have h1:∀ x:G A,(x.map Sum.inl).filterMap (Sum.elim φl φr)=x.filterMap φl:=by
  intro x;induction x with
  | nil=>rfl
  | cons a l ih=>simp[Um,ih]
 have h2:∀ w:G B,(w.map Sum.inr).filterMap (Sum.elim φl φr)=w.filterMap φr:=by
  intro w;induction w with
  | nil=>rfl
  | cons a l ih=>simp[Um,ih]
 rw[Un,h1,h2]
lemma d100 {A C:Type} (g:A->C) (l:G A):l.filterMap (λ a=>some (g a))=l.map g:=by induction l with| nil=>rfl| cons a l ih=>simp[ih]
lemma d160 {A C:Type} (l:G A):l.filterMap (λ _:A=>(none:Z C))=[]:=by induction l with| nil=>rfl| cons a l ih=>simp
lemma d117:CP EP (λ x:Y=>x) (λ p:Y×Y=>pairB p.1 p.2):=by
 have hA:CP EP EP (λ p:Y×Y=>(p.1,p.1++p.2)):=by
  refine d10 _ _ _ (Sum.elim (λ b:J=>some (Sum.inl b)) (λ _:J=>none)) (Sum.elim (λ b:J=>some (Sum.inr b)) (λ b:J=>some (Sum.inr b))) ?_
  rintro ⟨x,w⟩;simp only[encodePair];rw[d119,d119,d100,d100,d100,d160];simp
 have hU:LC (λ a:Y=>a.map (λ _=>true)++[false]):=by
  refine fst_polyTime _ _ _ (λ(_:Unit) (_:J)=>((),some true)) (λ _=>some false) () ?_
  intro a;induction a with| nil=>rfl| cons b l ih=>simp only[fstRun,List.map_cons,List.cons_append,Option.toList_some] at ih ⊢;rw[<-ih];rfl
 refine d39 (cpt_comp (cpt_comp hA (d38 hU)) d74) ?_
 rintro ⟨x,w⟩;simp[pairB,un]
lemma d35:CP EP (λ x:Y=>x) (λ p:Y×Y=>if p.1=[] then p.2 else []):=by
 obtain ⟨c⟩:=d11 [];have hI:=Iter.iter_polyTime (λ _:Y=>([]:Y)) c 0 (by simp)
 refine d39 (cpt_comp d84 hI) ?_
 rintro ⟨x,w⟩;cases x with| nil=>simp| cons b l=>simp[V1]
lemma d62:CP EP (λ x:Y=>x) (λ p:Y×Y=>if p.1=[] then [] else p.2):=by
 have h0:LC (λ x:Y=>if x=[] then [true] else []):=cpt_comp (cpt_pair cpt_id (d11 [true])) d35
 refine d39 (cpt_comp (d38 h0) d35) ?_
 rintro ⟨x,w⟩;cases x with| nil=>simp| cons b l=>simp
def ma4 (u:Y):Y:=u.flatMap (λ b=>[true,b])
def mn (v:Y):Y:=v.flatMap (λ b=>[false,b])
def twD:J->J->J×Z J
 | true,true=>(true,some true)
 | _,_=>(false,none)
lemma d137 (l:Y):fstRun twD (λ _=>none) false l=[]/\fstRun twD (λ _=>none) true l=l.takeWhile id:=by induction l with| nil=>exact ⟨rfl,rfl⟩| cons b l ih=>cases b<;>simp[fstRun,twD,ih.1,ih.2]
def e0D:J->J->J×Z J×Z J
 | false,true=>(false,none,none)
 | false,false=>(true,none,none)
 | true,b=>(true,some false,some b)
lemma d83 (l:Y):fstRun2 e0D (λ _=>none) true l=mn l:=by induction l with| nil=>rfl| cons b l ih=>simp[fstRun2,e0D,mn,ih]
lemma d73 (l:Y):fstRun2 e0D (λ _=>none) false l=mn (l.dropWhile id).tail:=by induction l with| nil=>rfl| cons b l ih=>cases b<;>simp[fstRun2,e0D,ih,d83]
def mkD:J×J->J->(J×J)×Z J
 | (d,false),t=>((d||!t,true),some (t||!d))
 | (d,true),b=>((d,false),some b)
def mk (l:Y):Y:=fstRun mkD (λ _=>none) (false,false) l
lemma d91 (q:J×J) (l:Y):(fstRun mkD (λ _=>none) q l).length=l.length:=by induction l generalizing q with| nil=>rfl| cons b l ih=>obtain ⟨d,ph⟩:=q;cases ph<;>simp[fstRun,mkD,ih]
lemma d130 (v:Y):fstRun mkD (λ _=>none) (true,false) (mn v)=mn v:=by induction v with| nil=>rfl| cons b v ih=>simp[fstRun,mkD,mn] at ih ⊢;exact ih
lemma d69 (u r:Y):fstRun mkD (λ _=>none) (false,false) (ma4 u++r)=ma4 u++fstRun mkD (λ _=>none) (false,false) r:=by induction u with| nil=>rfl| cons b u ih=>simp[fstRun,mkD,ma4] at ih ⊢;exact ih
lemma mk_nil (u:Y):mk (ma4 u++mn [])=ma4 u++mn []:=by unfold mk;rw[d69];rfl
lemma d153 (u:Y) (b:J) (v:Y):mk (ma4 u++mn (b::v))=ma4 (u++[b])++mn v:=by
 unfold mk;rw[d69]
 have h:fstRun mkD (λ _=>none) (false,false) (mn (b::v))=true::b::mn v:=by have h':=d130 v;simp[fstRun,mkD,mn] at h' ⊢;exact h'
 rw[h];simp[ma4]
lemma d152 (k:ℕ):∀ u t:Y,mk^[k] (ma4 u++mn t)=ma4 (u++t.take k)++mn (t.drop k):=by induction k with| zero=>intro u t;simp| succ k ih=>intro u t;rw[U2];cases t with| nil=>rw[mk_nil,ih];simp| cons b t=>rw[d153,ih];simp
def dcD:Z J->J->Z J×Z (J⊕J)
 | none,t=>(some t,none)
 | some t,b=>(none,some (if t then Sum.inl b else Sum.inr b))
lemma dcD_F (v:Y):fstRun dcD (λ _=>none) none (mn v)=v.map Sum.inr:=by induction v with| nil=>rfl| cons b v ih=>simp[fstRun,dcD,mn] at ih ⊢;exact ih
lemma dcD_T (u r:Y):fstRun dcD (λ _=>none) none (ma4 u++r)=u.map Sum.inl++fstRun dcD (λ _=>none) none r:=by induction u with| nil=>rfl| cons b u ih=>simp[fstRun,dcD,ma4] at ih ⊢;exact ih
def ma5 (l:G (J⊕J)):Y×Y:=(l.filterMap Sum.getLeft?,l.filterMap Sum.getRight?)
lemma d68 (u v:Y):ma5 (u.map Sum.inl++v.map Sum.inr)=(u,v):=by
 have h1:∀ x:Y,(x.map (Sum.inl (β:=J))).filterMap Sum.getLeft?=x:=by
  intro x;induction x with
  | nil=>rfl
  | cons a l ih=>exact congrArg (a::·) ih
 have h2:∀ x:Y,(x.map (Sum.inr (α:=J))).filterMap Sum.getLeft?=[]:=by
  intro x;induction x with
  | nil=>rfl
  | cons a l ih=>exact ih
 have h3:∀ x:Y,(x.map (Sum.inl (β:=J))).filterMap Sum.getRight?=[]:=by
  intro x;induction x with
  | nil=>rfl
  | cons a l ih=>exact ih
 have h4:∀ x:Y,(x.map (Sum.inr (α:=J))).filterMap Sum.getRight?=x:=by
  intro x;induction x with
  | nil=>rfl
  | cons a l ih=>exact congrArg (a::·) ih
 simp only[ma5,Un,h1,h2,h3,h4,U5,U7]
lemma d34:CP (λ x:Y=>x) EP unpairB:=by
 have h5:LC (λ s:Y=>s.takeWhile id):=fst_polyTime _ _ _ twD (λ _=>none) true (λ s=>(d137 s).2.symm);have h2:LC (λ s:Y=>mn (s.dropWhile id).tail):=fst2_polyTime _ _ _ e0D (λ _=>none) false (λ s=>(d73 s).symm);have h4:LC mk:=fst_polyTime _ _ _ mkD (λ _=>none) (false,false) (λ _=>rfl);obtain ⟨cMk⟩:=h4;have h3:=Iter.iter_polyTime mk cMk 0 (λ y=>by simp[mk,d91]);have h1:CP (λ x:Y=>x) (λ l:G (J⊕J)=>l) (λ l:Y=>fstRun dcD (λ _=>none) none l):=fst_polyTime _ _ _ dcD (λ _=>none) none (λ _=>rfl)
 have h0:CP (λ l:G (J⊕J)=>l) EP ma5:=by
  refine d10 _ _ _ (λ s:J⊕J=>(Sum.getLeft? s).map Sum.inl) (λ s:J⊕J=>(Sum.getRight? s).map Sum.inr) ?_
  intro l;simp only[ma5,encodePair,List.map_filterMap]
 refine d39 (cpt_comp (cpt_comp (cpt_comp (cpt_pair h2 h5) h3) h1) h0) ?_
 intro s;have h:=d152 (s.takeWhile id).length [] (s.dropWhile id).tail;have e:ma4 []++mn (s.dropWhile id).tail=mn (s.dropWhile id).tail:=rfl;rw[e] at h;simp only[h,U7];rw[dcD_T,dcD_F,d68];rfl
end Lib.Universal
end
section
namespace Lib.Universal
open PEqualNP.Library Lib.Machines
lemma ma8 {α β αΓ βΓ:Type} {ea:α->G αΓ} {eb:β->G βΓ}
 {f f':α->β} (h:CP ea eb f) (e:∀ a,f a=f' a) :
 CP ea eb f':=by
 obtain rfl:f=f':=funext e;exact h
def ma6:J->J->J×Z J
 | true,true=>(true,some true)
 | _,_=>(false,none)
lemma d159 (l:Y):fstRun ma6 (λ _=>none) false l=[]/\fstRun ma6 (λ _=>none) true l=l.takeWhile id:=by induction l with| nil=>exact ⟨rfl,rfl⟩| cons b l ih=>cases b<;>simp[fstRun,ma6,ih.1,ih.2]
lemma cpt_hd:LC hd:=fst_polyTime _ _ _ ma6 (λ _=>none) true (λ s=>(d159 s).2.symm)
def ma7:J->J->J×Z J
 | false,true=>(false,none)
 | false,false=>(true,none)
 | true,b=>(true,some b)
lemma d135 (l:Y):fstRun ma7 (λ _=>none) true l=l:=by induction l with| nil=>rfl| cons b l ih=>simp[fstRun,ma7,ih]
lemma d116 (l:Y):fstRun ma7 (λ _=>none) false l=(l.dropWhile id).tail:=by induction l with| nil=>rfl| cons b l ih=>cases b<;>simp[fstRun,ma7,ih,d135]
lemma cpt_dropN:LC dropN:=fst_polyTime _ _ _ ma7 (λ _=>none) false (λ s=>(d116 s).symm)
lemma d118 (l:Y):fstRun (λ(_:Unit) (_:J)=>((),some false)) (λ _=>none) () l=blank l:=by induction l with| nil=>rfl| cons b l ih=>simp[fstRun,blank] at ih ⊢;exact ih
lemma cpt_blank:LC blank:=fst_polyTime _ _ _ (λ(_:Unit) (_:J)=>((),some false)) (λ _=>none) () (λ s=>(d118 s).symm)
lemma cpt_const (l:Y):LC (λ _:Y=>l):=d11 l
lemma cpt_unpairB1:LC (λ s:Y=>(unpairB s).1):=ma8 (cpt_comp d34 d170) (λ _=>rfl)
lemma cpt_unpairB2:LC (λ s:Y=>(unpairB s).2):=ma8 (cpt_comp d34 d169) (λ _=>rfl)
lemma cpt_app2 {u v:Y->Y} (hu:LC u) (hv:LC v):LC (λ s=>u s++v s):=ma8 (cpt_comp (cpt_pair hu hv) d74) (λ _=>rfl)
lemma cpt_pairB2 {u v:Y->Y} (hu:LC u) (hv:LC v):LC (λ s=>pairB (u s) (v s)):=ma8 (cpt_comp (cpt_pair hu hv) d117) (λ _=>rfl)
lemma cpt_sel {f a b:Y->Y} (hf:LC f) (ha:LC a) (hb:LC b):LC (λ s=>sel (f s) (a s) (b s)):=by
 have h1:=cpt_comp (cpt_pair hf ha) d35;have h2:=cpt_comp (cpt_pair hf hb) d62
 refine ma8 (cpt_app2 h1 h2) ?_
 intro s;by_cases h:f s=[]<;>simp[sel,h]
end Lib.Universal
end
open Classical
open PEqualNP.Library Lib.Machines Lib.Universal Turing
open Function (update)
alias Q0:=cpt_comp
alias Q1:=cpt_const
alias Q2:=fst_polyTime
alias Q3:=cpt_unpairB1
alias Q4:=cpt_unpairB2
alias Q5:=cpt_pairB2
alias Q6:=cpt_app2
alias Q8:=unpairB_pairB
abbrev CPTs (f:Y->Y):Prop:=ComputableInPolyTime (λ x:Y=>x) (λ x:Y=>x) f
def q22 {K:Type} {Γ:K->Type} {Λ σ:Type}:ST Γ Λ σ->Set (Σ k,Γ k)
 | .push k g q=>Set.range (λ v=>(⟨k,g v⟩:Σ k,Γ k))∪q22 q
 | .peek _ _ q=>q22 q
 | .pop _ _ q=>q22 q
 | .load _ q=>q22 q
 | .branch _ q₁ q₂=>q22 q₁∪q22 q₂
 | .goto _=>∅
 | .halt=>∅
lemma q110 {K:Type} {Γ:K->Type} {Λ σ:Type} [Finite σ] (q:ST Γ Λ σ):(q22 q).Finite:=by induction q with| push _ _ _ ih=>exact (Set.finite_range _).union ih| peek _ _ _ ih=>exact ih| pop _ _ _ ih=>exact ih| load _ _ ih=>exact ih| branch _ _ _ ih₁ ih₂=>exact ih₁.union ih₂| goto _=>exact Set.finite_empty| halt=>exact Set.finite_empty
def q29 {K:Type} [DecidableEq K] {Γ:K->Type} {Λ σ:Type} (T:∀ k,Set (Γ k)):∀(q:ST Γ Λ σ),(∀ k s,(⟨k,s⟩:Σ j,Γ j)∈q22 q->s∈T k)->ST (λ k=>{s:Γ k // s∈T k}) Λ σ
 | .push k g q,h=>.push k (λ v=>⟨g v,h k (g v) (Or.inl ⟨v,rfl⟩)⟩) (q29 T q (λ j s hs=>h j s (Or.inr hs)))
 | .peek k f q,h=>.peek k (λ v o=>f v (o.map Vi)) (q29 T q h)
 | .pop k f q,h=>.pop k (λ v o=>f v (o.map Vi)) (q29 T q h)
 | .load a q,h=>.load a (q29 T q h)
 | .branch f q₁ q₂,h=>.branch f (q29 T q₁ (λ j s hs=>h j s (Or.inl hs))) (q29 T q₂ (λ j s hs=>h j s (Or.inr hs)))
 | .goto f,_=>.goto f
 | .halt,_=>.halt
def q67 {K:Type} {Γ:K->Type} {Λ σ:Type} (T:∀ k,Set (Γ k)) (cfg:CF (λ k=>{s:Γ k // s∈T k}) Λ σ):CF Γ Λ σ:=⟨cfg.l,cfg.var,λ k=>(cfg.stk k).map Vi⟩
lemma q181 {K:Type} {Γ:K->Type} {Λ σ:Type} (T:∀ k,Set (Γ k)):Function.Injective (q67 (Λ:=Λ) (σ:=σ) T):=by rintro ⟨l₁,v₁,S₁⟩ ⟨l₂,v₂,S₂⟩ h;simp only[q67,TM2.Cfg.mk.injEq] at h;obtain ⟨rfl,rfl,hS⟩:=h;congr 1;funext k;exact List.map_injective_iff.mpr Subtype.val_injective (congrFun hS k)
lemma q84 {K:Type} [DecidableEq K] {Γ:K->Type} (T:∀ k,Set (Γ k)) (S:∀ k,G {s:Γ k // s∈T k}) (k:K) (l:G {s:Γ k // s∈T k}) : (λ j=>(update S k l j).map Vi)=update (λ j=>(S j).map Vi) k (l.map Vi):=by funext j;by_cases h:j=k;{subst h;simp};{simp[h]}
lemma q125 {K:Type} [DecidableEq K] {Γ:K->Type} {Λ σ:Type} (T:∀ k,Set (Γ k)) (q:ST Γ Λ σ) (hq:∀ k s,(⟨k,s⟩:Σ j,Γ j)∈q22 q->s∈T k) (v:σ) (S:∀ k,G {s:Γ k // s∈T k}) : q67 T (TM2.stepAux (q29 T q hq) v S)=TM2.stepAux q v (λ k=>(S k).map Vi):=by
 induction q generalizing v S with
 | push k g q ih=>simp only[q29,TM2.stepAux];rw[ih,q84];rfl
 | peek k f q ih=>simp only[q29,TM2.stepAux];exact (ih hq _ _).trans (by rw[List.head?_map])
 | pop k f q ih=>simp only[q29,TM2.stepAux];exact (ih hq _ _).trans (by rw[q84,List.head?_map,List.map_tail])
 | load a q ih=>simp only[q29,TM2.stepAux];exact ih hq (a v) S
 | branch f q₁ q₂ ih₁ ih₂=>
  simp only[q29,TM2.stepAux]
  cases f v;{exact ih₂ _ v S};{exact ih₁ _ v S}
 | goto f=>rfl
 | halt=>rfl
lemma cpt_to_fast {f:Y->Y} (hf:CPTs f):∃ M:V0 (λ x:Y=>x) (λ x:Y=>x) f,∀ i,Finite (M.tm.Γ i):=by
 classical
 obtain ⟨c⟩:=hf;let _:DecidableEq c.tm.K:=c.tm.kDecidableEq;let _:Fintype c.tm.K:=c.tm.kFin;let _:Fintype c.tm.Λ:=c.tm.ΛFin;let _:Fintype c.tm.σ:=c.tm.σFin;let _:Fintype (G0 c.tm):=c.tm.Γk₀Fin;let T:∀ k:c.tm.K,Set (c.tm.Γ k):=λ k=>{s|k=c.tm.k₀\/k=c.tm.k₁\/(⟨k,s⟩:Σ j,c.tm.Γ j)∈⋃ l:c.tm.Λ,q22 (c.tm.m l)};let e₀:{s:G0 c.tm // s∈T c.tm.k₀} ≃ G0 c.tm:=⟨Vi,λ s=>⟨s,Or.inl rfl⟩,λ _=>rfl,λ _=>rfl⟩;let e₁:{s:G1 c.tm // s∈T c.tm.k₁} ≃ G1 c.tm:=⟨Vi,λ s=>⟨s,Or.inr (Or.inl rfl)⟩,λ _=>rfl,λ _=>rfl⟩;let h7:FinTM2:={K:=c.tm.K,kDecidableEq:=c.tm.kDecidableEq,kFin:=c.tm.kFin,k₀:=c.tm.k₀,k₁:=c.tm.k₁,Γ:=λ k=>{s:c.tm.Γ k // s∈T k},Λ:=c.tm.Λ,main:=c.tm.main,ΛFin:=c.tm.ΛFin,σ:=c.tm.σ,initialState:=c.tm.initialState,σFin:=c.tm.σFin,Γk₀Fin:=Fintype.ofEquiv _ e₀.symm,m:=λ l=>q29 T (c.tm.m l) (λ k s hs=>Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l,hs⟩)))}
 have h2:∀ j:h7.K,Finite (h7.Γ j):=λ j=>by
  by_cases h0:j=c.tm.k₀
  . subst h0;exact Finite.of_fintype _
  . by_cases h1:j=c.tm.k₁
    {subst h1;have:Finite (G1 c.tm):=Finite.of_equiv J c.outputAlphabet.symm;exact Finite.of_equiv _ e₁.symm}
    . have:Finite ↥(⋃ l:c.tm.Λ,q22 (c.tm.m l)):=(Set.finite_iUnion λ l=>q110 (c.tm.m l)).to_subtype
      refine Finite.of_injective (f:=λ x:h7.Γ j=>(⟨⟨j,x.1⟩,x.2.elim (λ h=>(h0 h).elim) (λ h=>h.elim (λ h=>(h1 h).elim) id)⟩:↥(⋃ l:c.tm.Λ,q22 (c.tm.m l)))) ?_
      intro x y hxy;exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Vi hxy)).2)
 have h8:∀ cfg:h7.Cfg,Option.map (q67 T) (h7.step cfg)=c.tm.step (q67 T cfg):=by rintro ⟨l,v,S⟩;cases l with| none=>rfl| some l=>exact congrArg some (q125 T (c.tm.m l) _ v S)
 have h6:∀(n:ℕ) (g:h7.Cfg),Option.map (q67 T) ((flip bind h7.step)^[n] (some g))=(flip bind c.tm.step)^[n] (some (q67 T g)):=λ n=>by
  induction n with| zero=>exact λ _=>rfl| succ n ih=>intro g;rw[V1,V1];cases hc:(flip bind h7.step)^[n] (some g) with| none=>have h:=ih g;rw[hc] at h;rw[<-h];rfl| some g'=>have h:=ih g;rw[hc] at h;rw[<-h];exact h8 g'
 have h3:∀ a,(flip bind h7.step)^[(c.outputsFun a).steps] (some (initList h7 (a.map (e₀.trans c.inputAlphabet).invFun)))=some (haltList h7 ((f a).map (e₁.trans c.outputAlphabet).invFun)):=λ a=>by
  have h5:q67 T (initList h7 (a.map (e₀.trans c.inputAlphabet).invFun))=initList c.tm (a.map c.inputAlphabet.invFun):=by simp only[q67,initList];congr 1;funext k;by_cases hk:k=c.tm.k₀;{subst hk;dsimp only[h7];simp only[↓reduceDIte,eq_mpr_eq_cast,cast_eq,Vg];rfl};{dsimp only[h7];simp only[hk,↓reduceDIte,List.map_nil]}
  have h4:q67 T (haltList h7 ((f a).map (e₁.trans c.outputAlphabet).invFun))=haltList c.tm ((f a).map c.outputAlphabet.invFun):=by simp only[q67,haltList];congr 1;funext k;by_cases hk:k=c.tm.k₁;{subst hk;dsimp only[h7];simp only[↓reduceDIte,eq_mpr_eq_cast,cast_eq,Vg];rfl};{dsimp only[h7];simp only[hk,↓reduceDIte,List.map_nil]}
  apply Option.map_injective (q181 T);rw[h6,h5,(c.outputsFun a).evals_in_steps];exact (congrArg some h4).symm
 exact ⟨{tm:=h7,inputAlphabet:=e₀.trans c.inputAlphabet,outputAlphabet:=e₁.trans c.outputAlphabet,time:=c.time,outputsFun:=λ a=>{steps:=(c.outputsFun a).steps,evals_in_steps:=h3 a,steps_le_m:=(c.outputsFun a).steps_le_m}},h2⟩
lemma q39 {f g:Y->Y} (hf:CPTs f) (h:∀ x,f x=g x):CPTs g:=by
 have:f=g:=funext h
 rwa[<-this]
lemma q121 {g cnt arg:Y->Y} (k:ℕ) (hg:CPTs g) (hgl:∀ s,(g s).length<= s.length+k) (h1:CPTs cnt) (h0:CPTs arg):CPTs (λ s=>g^[(cnt s).length] (arg s)):=by obtain ⟨c⟩:=hg;have hI:CP EP (λ x:Y=>x) (λ p:Y×Y=>g^[p.2.length] p.1):=Iter.iter_polyTime g c k hgl;exact q39 (Q0 (cpt_pair h0 h1) hI) (λ _=>rfl)
lemma q213 {g cnt arg:Y->Y} (m:Y->ℕ) (a:ℕ) (hg:CPTs g) (hm:∀ y,m (g y)<= m y) (hgl:∀ y,(g y).length<= y.length+m y) (ha:∀ y,m y<= a*y.length+a) (h1:CPTs cnt) (h0:CPTs arg):CPTs (λ s=>g^[(cnt s).length] (arg s)):=by obtain ⟨c⟩:=hg;have hI:CP EP (λ x:Y=>x) (λ p:Y×Y=>g^[p.2.length] p.1):=Iter.iter_polyTime_measure g c m a hm hgl ha;exact q39 (Q0 (cpt_pair h0 h1) hI) (λ _=>rfl)
lemma q7 (a b:Y):(pairB a b).length=2*a.length+b.length+1:=by simp[pairB,un];omega
lemma q0 (y:Y):2*(unpairB y).1.length+(unpairB y).2.length<= y.length:=by
 dsimp only[unpairB];have h1:y=y.takeWhile id++y.dropWhile id:=(List.takeWhile_append_dropWhile (p:=id) (l:=y)).symm
 have h4:y.length=(y.takeWhile id).length+(y.dropWhile id).length:=by
  conv_lhs=>rw[h1]
  exact Ua
 set a:=(y.takeWhile id).length;set t:=(y.dropWhile id).tail
 have h3:t.length<=(y.dropWhile id).length:=by dsimp only[t];cases y.dropWhile id<;>simp
 have h2:(t.take a).length=min a t.length:=List.length_take;have h0:(t.drop a).length=t.length-a:=List.length_drop;omega
lemma q18 {g cnt arg:Y->Y} (c:ℕ) (hg:CPTs g) (hw:∀ y,(unpairB (g y)).1=(unpairB y).1) (hgl:∀ y,(g y).length<= y.length+c*(unpairB y).1.length+c) (h3:CPTs cnt) (h0:CPTs arg):CPTs (λ s=>g^[(cnt s).length] (arg s)):=by
 refine q213 (λ y=>c*(unpairB y).1.length+c) c hg (λ y=>by rw[hw y]) (λ y=>by have:=hgl y;omega) (λ y=>by
  have h1:(unpairB y).1.length<= y.length:=by have:=q0 y;omega
  have h2:=Va c h1
  omega)
  h3 h0
def q47 (s:Y):Y:=List.replicate s.length true
lemma q152 (s:Y):(q47 s).length=s.length:=Ux
lemma q89:CPTs q47:=Q2 _ _ _ (λ(_:Unit) (_:J)=>((),some true)) (λ _=>none) () (λ s=>by
 induction s with
 | nil=>rfl
 | cons b l ih=>simp only[fstRun,q47,U4,List.replicate_succ];exact congrArg (true::·) ih)
def q79 (s:Y):Y:=pairB (unpairB s).1 ((unpairB s).2++(unpairB s).1)
lemma q169:CPTs q79:=Q5 Q3 (Q6 Q4 Q3)
lemma q99 (a:Y):∀ k b,q79^[k] (pairB (q47 a) b)=pairB (q47 a) (b++un (k*a.length))
 | 0,b=>by simp[un]
 | k+1,b=>by
  rw[U2,q79,Q8,q99 a k (b++q47 a)];congr 1;simp[q47,un,List.append_assoc,Nat.succ_mul,Nat.add_comm]
lemma q42 {u v:Y->Y} (hu:CPTs u) (hv:CPTs v):CPTs (λ s=>mulU (u s) (v s)):=by
 have h1:CPTs (λ s=>q79^[(u s).length] (pairB (q47 (v s)) [])):=q18 1 q169 (λ y=>by rw[q79,Q8]) (λ y=>by
  rw[q79,q7,Ua]
  have:=q0 y
  omega)
  hu (Q5 (Q0 hv q89) (Q1 []))
 have h2:=Q0 h1 Q4
 have h0:(λ s=>(unpairB (q79^[(u s).length] (pairB (q47 (v s)) []))).2)=(λ s=>mulU (u s) (v s)):=by funext s;rw[q99,Q8,U7];rfl
 rwa[h0] at h2
def q17 (s:Y):Y:=
 match s with
 | true::_=>[true]
 | _=>[]
lemma q35:CPTs q17:=Q2 _ _ _ (λ(st:J) (b:J)=>if st then (false,if b then some true else none) else (false,none)) (λ _=>none) true (λ s=>by
 have h0:∀ l,fstRun (λ(st:J) (b:J)=>if st then (false,if b then some true else none) else (false,none)) (λ _=>none) false l=[]:=by intro l;induction l with| nil=>rfl| cons b l ih=>simp[fstRun,ih]
 cases s with
 | nil=>rfl
 | cons b l=>cases b<;>simp[fstRun,q17,h0])
def q133 (s:Y):Y:=sel s [true] []
lemma q138:CPTs q133:=cpt_sel cpt_id (Q1 [true]) (Q1 [])
def takeN (lenU xs:Y):Y:=(unpairB (q47 lenU++false::xs)).1
def dropN' (lenU xs:Y):Y:=(unpairB (q47 lenU++false::xs)).2
lemma q12 (lenU xs:Y):takeN lenU xs=xs.take lenU.length:=by
 have h1:(q47 lenU++false::xs).takeWhile id=q47 lenU:=by simp[q47]
 have h2:(q47 lenU++false::xs).dropWhile id=false::xs:=by simp[q47]
 simp[takeN,unpairB,h1,h2,q152]
lemma q40 (lenU xs:Y):dropN' lenU xs=xs.drop lenU.length:=by
 have h1:(q47 lenU++false::xs).takeWhile id=q47 lenU:=by simp[q47]
 have h2:(q47 lenU++false::xs).dropWhile id=false::xs:=by simp[q47]
 simp[dropN',unpairB,h1,h2,q152]
lemma q24 {u v:Y->Y} (hu:CPTs u) (hv:CPTs v):CPTs (λ s=>takeN (u s) (v s)):=q39 (Q0 (Q6 (Q0 hu q89) (Q6 (Q1 [false]) hv)) Q3) (λ _=>rfl)
lemma cpt_dropN' {u v:Y->Y} (hu:CPTs u) (hv:CPTs v):CPTs (λ s=>dropN' (u s) (v s)):=q39 (Q0 (Q6 (Q0 hu q89) (Q6 (Q1 [false]) hv)) Q4) (λ _=>rfl)
lemma q175 (k:ℕ) (hk:0<k):k.bits.length=k.log2+1:=by
 induction k using Nat.strong_induction_on with
 | ind k ih=>
  by_cases h2:k<2
  . have h7:k=1:=by omega
    subst h7;decide
  . have h5:0<k / 2:=by omega
    have h4:k / 2<k:=Nat.div_lt_self hk (by omega)
    have h6:k.log2=(k / 2).log2+1:=by rw[Nat.log2_def];simp[show 2<= k by omega]
    have h1:k.bits=(decide (k % 2=1))::(k / 2).bits:=by
     have h3:k=Nat.bit (decide (k % 2=1)) (k / 2):=by
      cases hmod:k % 2 with
      | zero=>simp[Nat.bit];omega
      | succ r=>
       have hr:r=0:=by omega
       subst hr;simp[Nat.bit];omega
     conv_lhs=>rw[h3]
     rw[Vb (k / 2) (decide (k % 2=1)) (λ h0=>by omega)]
    rw[h1,U4,ih (k / 2) h4 h5,h6]
def q28:Y->Y
 | []=>[true]
 | false::l=>true::l
 | true::l=>false::q28 l
lemma q183 (l:Y):(q28 l).length<= l.length+1:=by induction l with| nil=>simp[q28]| cons b l ih=>cases b;simp[q28];(simp[q28];omega)
lemma q163 (n:ℕ):q28 n.bits=(n+1).bits:=by
 induction n using Nat.binaryRec with
 | zero=>decide
 | bit b m ih=>
  cases b with
  | false=>
   by_cases hm:m=0;{subst hm;decide}
   . have h1:(Nat.bit false m).bits=false::m.bits:=Vb m false (λ h=>(hm h).elim)
     have h2:Nat.bit false m+1=Nat.bit true m:=by simp[Nat.bit]
     have h3:(Nat.bit true m).bits=true::m.bits:=Vb m true (λ _=>by simp);rw[h1,h2,h3,q28]
  | true=>
   have h1:(Nat.bit true m).bits=true::m.bits:=Vb m true (λ _=>by simp)
   have h2:Nat.bit true m+1=Nat.bit false (m+1):=by simp[Nat.bit];omega
   have h3:(Nat.bit false (m+1)).bits=false::(m+1).bits:=Vb (m+1) false (λ h=>by omega);rw[h1,h2,h3,q28,ih]
lemma q139:CPTs q28:=by
 let δ:J->J->J×Z J:=λ c b=>
  match c,b with
  | false,b=>(false,some b)
  | true,false=>(false,some true)
  | true,true=>(true,some false)
 let h2:J->Z J:=λ c=>if c then some true else none
 refine Q2 _ _ _ δ h2 true λ s=>?_
 have h0:∀ l,fstRun δ h2 false l=l:=by intro l;induction l with| nil=>rfl| cons b r ih=>simp[fstRun,δ,h2,ih]
 have h1:∀ l,fstRun δ h2 true l=q28 l:=by intro l;induction l with| nil=>rfl| cons b r ih=>cases b<;>simp[fstRun,δ,h2,q28,h0,ih]
 exact (h1 s).symm
def q48 (u:Y):Y:=q28^[u.length] []
lemma q71 (u:Y):q48 u=u.length.bits:=by
 dsimp only[q48]
 have h:∀ k,q28^[k] []=k.bits:=by intro k;induction k with| zero=>rfl| succ k ih=>rw[V1,ih,q163]
 exact h u.length
lemma q41:CPTs q48:=q121 1 q139 q183 cpt_id (Q1 [])
def padW (wU x:Y):Y:=takeN wU (x++blank wU)
def mbc (f:Y->Y) (z:Y):Y:=
 let a:=unpairB z;let b:=unpairB a.2;let c:=unpairB b.2
 pairB a.1 (pairB b.1 (pairB (true::c.1) (c.2++takeN a.1 (f (pairB b.1 c.1)))))
def boundedMap (f:Y->Y) (cap env cnt:Y):Y:=
 let z:=(mbc f)^[cnt.length] (pairB cap (pairB env (pairB [] [])))
 (unpairB (unpairB (unpairB z).2).2).2
lemma boundedMap_cpt {f cap env cnt:Y->Y} (hf:CPTs f) (hc:CPTs cap) (he:CPTs env) (hn:CPTs cnt):CPTs (λ s=>boundedMap f (cap s) (env s) (cnt s)):=by
 have h1:=Q3;have h2:=Q4;have h0:=Q0 h2 h1;have hb:=Q0 h2 h2;have hi:=Q0 hb h1;have ha:=Q0 hb h2;have step:CPTs (mbc f):=Q5 h1 (Q5 h0 (Q5 (Q6 (Q1 [true]) hi) (Q6 ha (q24 h1 (Q0 (Q5 h0 hi) hf)))))
 have go:=q18 5 step (λ s=>by simp only[mbc,Q8]) (λ s=>by
  dsimp only[mbc];generalize ha:unpairB s=a;generalize hb:unpairB a.2=b;generalize hc:unpairB b.2=c;have h1:=q0 s;have h2:=q0 a.2;have h3:=q0 b.2;rw[ha] at h1;rw[hb] at h2;rw[hc] at h3
  have h4:(takeN a.1 (f (pairB b.1 c.1))).length<= a.1.length:=by
   rw[q12,List.length_take]
   exact Nat.min_le_left _ _
  rw[q7,q7,q7,U4,Ua]
  omega) hn (Q5 hc (Q5 he (Q1 (pairB [] []))))
 exact Q0 (Q0 (Q0 go h2) h2) h2
lemma boundedMap_spec (f:Y->Y) (cap env cnt:Y):boundedMap f cap env cnt=(List.range cnt.length).flatMap (λ i=>takeN cap (f (pairB env (un i)))):=by
 have run (k:ℕ):(mbc f)^[k] (pairB cap (pairB env (pairB [] [])))=pairB cap (pairB env (pairB (un k) ((List.range k).flatMap (λ i=>takeN cap (f (pairB env (un i))))))):=by induction k with| zero=>rfl| succ k ih=>rw[V1,ih];simp only[mbc,Q8,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,U5,un_succ]
 simp only[boundedMap,run,Q8]
abbrev cpt₂ (f:Y->Y->Y):=CPTs (λ z=>f (unpairB z).1 (unpairB z).2)
lemma call₂ {f:Y->Y->Y} {a b:Y->Y} (hf:cpt₂ f) (ha:CPTs a) (hb:CPTs b):CPTs (λ z=>f (a z) (b z)):=q39 (Q0 (Q5 ha hb) hf) (λ z=>by simp[Q8])
def flag (b:J):Y:=if b then [true] else []
def flagOr (a b:Y):Y:=sel a (sel b [] [true]) [true]
def flagAnd (a b:Y):Y:=sel a [] (sel b [] [true])
def flagNot (a:Y):Y:=sel a [true] []
def flagLt (a b:Y):Y:=flagNot (flagNot (dropN' a b))
def bitAt (a b:Y):Y:=q17 (dropN' a b)
lemma flagOr_cpt:cpt₂ flagOr:=cpt_sel Q3 (cpt_sel Q4 (Q1 []) (Q1 [true])) (Q1 [true])
lemma flagAnd_cpt:cpt₂ flagAnd:=cpt_sel Q3 (Q1 []) (cpt_sel Q4 (Q1 []) (Q1 [true]))
lemma flagLt_cpt:cpt₂ flagLt:=Q0 (Q0 (cpt_dropN' Q3 Q4) q138) q138
lemma bitAt_cpt:cpt₂ bitAt:=Q0 (cpt_dropN' Q3 Q4) q35
lemma flagOr_spec (a b:J):flagOr (flag a) (flag b)=flag (a||b):=by cases a<;>cases b<;>decide
lemma flagLt_spec (a b:Y):flagLt a b=flag (decide (a.length<b.length)):=by
 by_cases h:a.length<b.length
 . have ne:dropN' a b≠[]:=by simpa[q40,List.drop_eq_nil_iff] using h
   simp[flagLt,flagNot,sel,ne,flag,h]
 . have eq:dropN' a b=[]:=by simpa[q40,List.drop_eq_nil_iff] using Nat.le_of_not_gt h
   simp[flagLt,flagNot,sel,eq,flag,h]
lemma bitAt_spec (a b:Y):bitAt a b=flag (b.getD a.length false):=by rw[show b.getD a.length false=(b.drop a.length).getD 0 false by simp];unfold bitAt;rw[q40];cases b.drop a.length with| nil=>rfl| cons v l=>cases v<;>rfl
def flagAny (f:Y->Y) (env cnt:Y):Y:=flagNot (flagNot (boundedMap f [true] env cnt))
namespace P3A
private abbrev c1:=cpt_unpairB1
private abbrev c2:=cpt_unpairB2
private abbrev cc {f g:Y->Y} (hf:CPTs f) (hg:CPTs g):=cpt_comp hf hg
private abbrev cp {u v:Y->Y} (hu:CPTs u) (hv:CPTs v):=cpt_pairB2 hu hv
private abbrev ca {u v:Y->Y} (hu:CPTs u) (hv:CPTs v):=cpt_app2 hu hv
private abbrev ck:=cpt_const
private abbrev bm:=boundedMap
private abbrev bmc {f c e n:Y->Y} (hf:CPTs f) (hc:CPTs c) (he:CPTs e) (hn:CPTs n):=boundedMap_cpt hf hc he hn
private abbrev P:=pairB
private abbrev U:=unpairB
private lemma bms (f:Y->Y) (c e n:Y):bm f c e n=(List.range n.length).flatMap (λ i=>takeN c (f (P e (un i)))):=boundedMap_spec f c e n
private abbrev fr:=List.finRange
private abbrev up:=unpairB_pairB
alias M0:=List.flatMap_cons
alias M1:=List.length_append
alias M2:=List.length_replicate
alias M3:=List.take_of_length_le
alias M4:=List.length_flatMap
alias M5:=List.sum_replicate
alias M6:=List.foldl_cons
alias M7:=Bool.false_eq_true
alias M8:=flagLt_spec
alias Ma:=bitAt_spec
alias Mb:=un_length
def parityBit (l:Y):Y:=[l.foldl xor false]
lemma parityBit_cpt:CPTs parityBit:=by
 let δ:J->J->J×Option J:=λ st b=>(xor st b,none)
 refine fst_polyTime _ _ _ δ some false λ s=>?_
 have h:∀(l:List J) (st:J),fstRun δ some st l=[l.foldl xor st]:=λ l=>by
  induction l with| nil=>exact λ _=>rfl| cons b l ih=>exact λ st=>by simp[fstRun,δ,ih]
 exact (h s false).symm
def halfLen (l:Y):Y:=un (l.length / 2)
lemma halfLen_cpt:CPTs halfLen:=by
 let δ:J->J->J×Option J:=λ st _=>if st then (false,some true) else (true,none)
 refine fst_polyTime _ _ _ δ (λ _=>none) false λ s=>?_
 have h:∀(l:List J) (st:J),fstRun δ (λ _=>none) st l=un ((l.length+(if st then 1 else 0)) / 2):=λ l=>by
  induction l with
  | nil=>intro st;cases st<;>simp[fstRun,un]
  | cons b l ih=>
   intro st;cases st with
   | false=>simp only[fstRun,δ,M7,↓reduceIte,ih,List.length_cons,Nat.add_zero,Option.toList,List.nil_append]
   | true=>simp only[fstRun,δ,↓reduceIte,ih,List.length_cons,Option.toList,List.singleton_append,M7,Nat.add_zero];rw[show (l.length+1+1) / 2=l.length / 2+1 by omega,un_succ]
 simpa[halfLen] using (h s false).symm
def flagToBit (a:Y):Y:=sel a [false] [true]
lemma flagToBit_cpt {u:Y->Y} (hu:CPTs u):CPTs (λ s=>flagToBit (u s)):=cpt_sel hu (ck [false]) (ck [true])
lemma w0 (b:J):flagToBit (flag b)=[b]:=by cases b<;>decide
def flagEq (a b:Y):Y:=flagAnd (flagNot (flagLt a b)) (flagNot (flagLt b a))
lemma flagEq_cpt:cpt₂ flagEq:=by unfold flagEq;exact call₂ flagAnd_cpt (cc (call₂ flagLt_cpt c1 c2) q138) (cc (call₂ flagLt_cpt c2 c1) q138)
lemma flagEq_spec (a b:Y):flagEq a b=flag (decide (a.length=b.length)):=by
 unfold flagEq;rw[M8,M8];by_cases h1:a.length<b.length;{simp[h1,show a.length≠b.length by omega,flag,flagNot,flagAnd,sel]}
 . by_cases h2:b.length<a.length
   {simp[h2,show a.length≠b.length by omega,flag,flagNot,flagAnd,sel]};{simp[show a.length=b.length by omega,flag,flagNot,flagAnd,sel]}
def flagXor (a b:Y):Y:=flagOr (flagAnd a (flagNot b)) (flagAnd (flagNot a) b)
lemma flagXor_cpt:cpt₂ flagXor:=by unfold flagXor;exact call₂ flagOr_cpt (call₂ flagAnd_cpt c1 (cc c2 q138)) (call₂ flagAnd_cpt (cc c1 q138) c2)
lemma flagXor_spec (a b:J):flagXor (flag a) (flag b)=flag (xor a b):=by cases a<;>cases b<;>decide
lemma flagAnd_spec (a b:J):flagAnd (flag a) (flag b)=flag (a&&b):=by cases a<;>cases b<;>decide
lemma flagNot_spec (a:J):flagNot (flag a)=flag (!a):=by cases a<;>decide
def packGraph (k:ℕ) (a:Fin k->J) (w:Fin k->Fin k->J):Y:=P (un k) (P ((fr k).map a) ((fr k).flatMap (λ v=>(fr k).map (λ u=>w v u))))
def w1 (k:ℕ) (dp:Fin k->Fin k->ℕ->J):Y:=(fr k).flatMap (λ h=>(fr k).flatMap (λ u=>(List.range (k+1)).map (λ d=>dp h u d)))
lemma w2 {α β:Type*} (l:List α) (f:α->β):l.flatMap (λ x=>[f x])=l.map f:=by induction l with| nil=>rfl| cons _ _ ih=>simp[ih]
lemma w3 {α β:Type*} (l:List α) (f:α->List β) (g:ℕ->List β) (hfg:∀(i:ℕ) (hi:i<l.length),g i=f (l[i]'hi)):(List.range l.length).flatMap g=l.flatMap f:=by
 induction l generalizing g with
 | nil=>rfl
 | cons _ _ ih=>
  simp only[List.length_cons,List.range_succ_eq_map,M0,List.flatMap_map];rw[hfg 0 (Nat.zero_lt_succ _)];simp only[List.getElem_cons_zero]
  congr 1;exact ih (λ i=>g (i+1)) λ i hi=>by simpa using hfg (i+1) (Nat.succ_lt_succ hi)
lemma w4 {α β:Type*} (l:List α) (f:α->β) (g:ℕ->List β) (hfg:∀(i:ℕ) (hi:i<l.length),g i=[f (l[i]'hi)]):(List.range l.length).flatMap g=l.map f:=by rw[<-w2];exact w3 l (λ x=>[f x]) g hfg
lemma w5 {α:Type*} (k:ℕ) (f:Fin k->List α) (g:ℕ->List α) (hfg:∀(i:ℕ) (hi:i<k),g i=f ⟨i,hi⟩):(List.range k).flatMap g=(fr k).flatMap f:=by have h:=w3 (fr k) f g (λ i hi=>by simp only[List.getElem_finRange,Fin.cast_mk];exact hfg i (by simpa using hi));simpa using h
lemma w6 {α:Type*} (k:ℕ) (f:Fin k->α) (g:ℕ->List α) (hfg:∀(i:ℕ) (hi:i<k),g i=[f ⟨i,hi⟩]):(List.range k).flatMap g=(fr k).map f:=by rw[<-w2];exact w5 k (λ i=>[f i]) g hfg
lemma w7 {α β:Type*} (l:List α) (f:α->List β) (W:ℕ) (hW:∀ x∈l,(f x).length=W):(l.flatMap f).length=l.length*W:=by induction l with| nil=>simp| cons x l ih=>simp only[M0,M1,List.length_cons,hW x List.mem_cons_self,ih (λ y hy=>hW y (List.mem_cons_of_mem _ hy))];ring
lemma w8 {α β:Type*} (l:List α) (f:α->List β) (W:ℕ) (d0:β) (hW:∀ x∈l,(f x).length=W) (i r:ℕ) (hi:i<l.length) (hr:r<W):(l.flatMap f).getD (i*W+r) d0=(f (l[i]'hi)).getD r d0:=by induction l generalizing i with| nil=>simp at hi| cons x l ih=>have hx:=hW x List.mem_cons_self;cases i with| zero=>simp only[M0,Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero];rw[List.getD_append _ _ _ _ (hx.symm▸hr)]| succ i'=>simp only[M0,List.getElem_cons_succ];rw[List.getD_append_right _ _ _ _ (by rw[hx,Nat.succ_mul];omega),hx,show (i'+1)*W+r-W=i'*W+r by rw[Nat.succ_mul];omega];exact ih (λ y hy=>hW y (List.mem_cons_of_mem _ hy)) i' (by simpa using hi)
lemma w9 {k:ℕ} (a:Fin k->J) (v:Fin k):((fr k).map a).getD v.val false=a v:=by rw[List.getD_eq_getElem _ _ (by simp[v.isLt])];simp
lemma wa {k:ℕ} (w:Fin k->Fin k->J) (v u:Fin k):((fr k).flatMap (λ i=>(fr k).map (λ j=>w i j))).getD (v.val*k+u.val) false=w v u:=by rw[w8 (fr k) _ k false (λ _ _=>by simp) v.val u.val (by simp[v.isLt]) u.isLt];simp only[List.getElem_finRange,Fin.cast_mk,Fin.eta];exact w9 (w v) u
lemma wb (k:ℕ) (dp:Fin k->Fin k->ℕ->J):(w1 k dp).length=k*(k*(k+1)):=by unfold w1;rw[w7 _ _ (k*(k+1)) (λ h _=>by rw[w7 _ _ (k+1) (λ _ _=>by simp),List.length_finRange]),List.length_finRange]
lemma wc {k:ℕ} (dp:Fin k->Fin k->ℕ->J) (h u:Fin k) (d:ℕ) (hd:d<= k):(w1 k dp).getD (h.val*(k*(k+1))+u.val*(k+1)+d) false=dp h u d:=by
 unfold w1;rw[Nat.add_assoc]
 have hlt:u.val*(k+1)+d<k*(k+1):=by have:=Nat.mul_le_mul_right (k+1) u.isLt;rw[Nat.succ_mul] at this;omega
 rw[w8 (fr k) _ (k*(k+1)) false (λ _ _=>by rw[w7 _ _ (k+1) (λ _ _=>by simp),List.length_finRange]) h.val _ (by simp[h.isLt]) hlt,w8 (fr k) _ (k+1) false (λ _ _=>by simp) u.val d (by simp[u.isLt]) (by omega),List.getD_eq_getElem _ _ (by simp;omega)];simp
def wd (kU hU uU dU:Y):Y:=let k1:=kU++[true];mulU hU (mulU kU k1)++mulU uU k1++dU
def we (z:Y):Y:=
 let env:=(U z).1;flagToBit (flagAnd (flagEq (U env).1 (U env).2) (flagNot (U z).2))
lemma wf:CPTs we:=flagToBit_cpt (call₂ flagAnd_cpt (call₂ flagEq_cpt (cc c1 c1) (cc c1 c2)) (cc c2 q138))
def wg (z:Y):Y:=
 let env:=(U z).1;bm we [true] (P (U env).2 (U z).2) ((U env).1++[true])
lemma wh:CPTs wg:=bmc wf (ck [true]) (cp (cc c1 c2) c2) (ca (cc c1 c1) (ck [true]))
def wi (z:Y):Y:=bm wg ((U z).1++[true]) (P (U z).1 (U z).2) (U z).1
lemma wj:CPTs wi:=bmc wh (ca c1 (ck [true])) (cp c1 c2) c1
def wk (g:Y):Y:=let kU:=(U g).1;bm wi (mulU kU (kU++[true])) kU kU
lemma wl:CPTs wk:=bmc wj (q42 c1 (ca c1 (ck [true]))) c1 c1
lemma wm (k:ℕ) (a:Fin k->J) (w:Fin k->Fin k->J):wk (packGraph k a w)=w1 k (mvBoolDP k a w 0):=by
 unfold wk packGraph w1 mvBoolDP;dsimp only;simp only[up];rw[bms,Mb]
 refine w5 k _ _ λ h hh=>?_
 unfold wi;simp only[up];rw[bms,Mb]
 have h0:(List.range k).flatMap (λ u=>takeN (un k++[true]) (wg (P (P (un k) (un h)) (un u))))=(fr k).flatMap (λ u=>(List.range (k+1)).map (λ d=>decide ((⟨h,hh⟩:Fin k)=u/\d=0))):=by
  refine w5 k _ _ λ u hu=>?_
  unfold wg;dsimp only;simp only[up];rw[bms]
  have h1:(un k++[true]).length=k+1:=by simp[un]
  rw[h1,show (List.range (k+1)).flatMap (λ d=>takeN [true] (we (P (P (un h) (un u)) (un d))))=(List.range (k+1)).map (λ d=>decide ((⟨h,hh⟩:Fin k)=⟨u,hu⟩/\d=0)) by
   rw[<-w2];refine List.flatMap_congr λ d _=>?_
   unfold we;dsimp only;simp only[up,flagEq_spec,Mb,Fin.mk.injEq]
   rw[show flagNot (un d)=flag (decide (d=0)) by cases d with| zero=>rfl| succ _=>simp[un,flagNot,sel,flag],flagAnd_spec,w0,q12];simp,
   q12,h1,M3 (by simp)]
 rw[h0,q12,show (mulU (un k) (un k++[true])).length=k*(k+1) by simp[mulU,un],M3 (le_of_eq (by rw[w7 _ _ (k+1) (λ _ _=>by simp),List.length_finRange]))]
def wn (z:Y):Y:=
 let env:=(U z).1;let vU:=(U z).2;let gdp:=(U env).1;let hdd:=(U env).2;let g:=(U gdp).1;let dp:=(U gdp).2;let h'U:=(U hdd).1;let dd:=(U hdd).2;let z0:=(U dd).1;let dU:=(U dd).2;let kU:=(U g).1;let aw:=(U g).2
 flagToBit (sel (flagEq vU z0) (sel dU [] (flagAnd (bitAt (wd kU h'U vU (dropN' [true] dU)) dp) (bitAt (mulU vU kU++z0) (U aw).2))) (flagAnd (bitAt (wd kU h'U vU dU) dp) (bitAt vU (U aw).1)))
lemma wo:CPTs wn:=by unfold wn wd;have h1:=c1;have h2:=c2;have h4:=cc h1 h1;have h5:=cc h1 h2;have hG:=cc h4 h1;have hDP:=cc h4 h2;have hH':=cc h5 h1;have hDD:=cc h5 h2;have h3:=cc hDD h1;have hD:=cc hDD h2;have hK:=cc hG h1;have hAW:=cc hG h2;have hK1:=ca hK (ck [true]);have h0:=ca (q42 hH' (q42 hK hK1)) (q42 h2 hK1);exact flagToBit_cpt (cpt_sel (call₂ flagEq_cpt h2 h3) (cpt_sel hD (ck []) (call₂ flagAnd_cpt (call₂ bitAt_cpt (ca h0 (cpt_dropN' (ck [true]) hD)) hDP) (call₂ bitAt_cpt (ca (q42 h2 hK) h3) (cc hAW h2)))) (call₂ flagAnd_cpt (call₂ bitAt_cpt (ca h0 hD) hDP) (call₂ bitAt_cpt h2 (cc hAW h1))))
lemma wp {k:ℕ} (a:Fin k->J) (w:Fin k->Fin k->J) (dp:Fin k->Fin k->ℕ->J) (h' dst v:Fin k) (d:ℕ) (hd:d<= k):wn (P (P (P (packGraph k a w) (w1 k dp)) (P (un h'.val) (P (un dst.val) (un d)))) (un v.val))=[if v=dst then (dp h' v d&&a v) else if d=0 then false else (dp h' v (d-1)&&w v dst)]:=by
 unfold wn packGraph;dsimp only;simp only[up];rw[show dropN' [true] (un d)=un (d-1) by rw[q40];simp[un],Ma,Ma,Ma,Ma,flagEq_spec,show (wd (un k) (un h'.val) (un v.val) (un d)).length=h'.val*(k*(k+1))+v.val*(k+1)+d by simp[wd,mulU,un],show (wd (un k) (un h'.val) (un v.val) (un (d-1))).length=h'.val*(k*(k+1))+v.val*(k+1)+(d-1) by simp[wd,mulU,un],show (mulU (un v.val) (un k)++un dst.val).length=v.val*k+dst.val by simp[mulU,un],Mb,Mb,wc dp h' v d hd,wc dp h' v (d-1) (by omega),w9 a v,wa w v dst,flagAnd_spec,flagAnd_spec];by_cases hvd:v=dst;{subst v;simp only[↓reduceIte,decide_true,flag,sel,List.cons_ne_nil];cases dp h' dst d<;>cases a dst<;>rfl}
 . have h0:v.val≠dst.val:=λ h=>hvd (Fin.ext h)
   cases d with
   | zero=>simp[hvd,h0,flag,sel,un,flagToBit]
   | succ d'=>
    simp only[hvd,h0,decide_false,M7,↓reduceIte,flag,sel,un,List.replicate_succ,List.cons_ne_nil,Nat.add_eq_zero_iff,one_ne_zero,and_false,Nat.add_sub_cancel]
    cases dp h' v d'<;>cases w v dst<;>rfl
def wq (env:Y):Y:=parityBit (bm wn [true] env (U (U (U env).1).1).1)
lemma wr:CPTs wq:=q39 (cc (bmc wo (ck [true]) cpt_id (cc (cc c1 c1) c1)) parityBit_cpt) λ _=>rfl
lemma ws {k:ℕ} (a:Fin k->J) (w:Fin k->Fin k->J) (dp:Fin k->Fin k->ℕ->J) (h' dst:Fin k) (d:ℕ) (hd:d<= k):wq (P (P (packGraph k a w) (w1 k dp)) (P (un h'.val) (P (un dst.val) (un d))))=[(fr k).foldl (λ acc v=>xor acc (if v=dst then (dp h' v d&&a v) else if d=0 then false else (dp h' v (d-1)&&w v dst))) false]:=by unfold wq;rw[show (U (U (U (P (P (packGraph k a w) (w1 k dp)) (P (un h'.val) (P (un dst.val) (un d))))).1).1).1=un k by simp[packGraph,up],bms,Mb,show (List.range k).flatMap (λ v=>takeN [true] (wn (P (P (P (packGraph k a w) (w1 k dp)) (P (un h'.val) (P (un dst.val) (un d)))) (un v))))=(fr k).map (λ v=>if v=dst then (dp h' v d&&a v) else if d=0 then false else (dp h' v (d-1)&&w v dst)) from w6 k _ _ λ v hv=>by rw[wp a w dp h' dst ⟨v,hv⟩ d hd,q12];rfl,parityBit,List.foldl_map]
def wt (z:Y):Y:=
 let env:=(U z).1;let h'U:=(U z).2;let hdU:=(U env).2
 sel (flagLt h'U (U hdU).1) [false] (wq (P (U env).1 (P h'U (P h'U (U hdU).2))))
lemma wu:CPTs wt:=by unfold wt;have h1:=c1;have h2:=c2;have hHD:=cc h1 h2;exact cpt_sel (call₂ flagLt_cpt h2 (cc hHD h1)) (ck [false]) (cc (cp (cc h1 h1) (cp h2 (cp h2 (cc hHD h2)))) wr)
def wv (z:Y):Y:=
 let env:=(U z).1;let dU:=(U z).2;let gdp:=(U env).1;let hu:=(U env).2;let hU:=(U hu).1;let uU:=(U hu).2;let kU:=(U (U gdp).1).1
 flagToBit (flagXor (bitAt [] (sel (flagLt hU uU) [false] (wq (P gdp (P hU (P uU dU)))))) (bitAt [] (sel (flagEq hU uU) [false] (parityBit (bm wt [true] (P gdp (P hU dU)) kU)))))
lemma ww:CPTs wv:=by unfold wv;have h1:=c1;have h2:=c2;have h0:=cc h1 h1;have hHU:=cc h1 h2;have hH:=cc hHU h1;have hU:=cc hHU h2;exact flagToBit_cpt (call₂ flagXor_cpt (call₂ bitAt_cpt (ck []) (cpt_sel (call₂ flagLt_cpt hH hU) (ck [false]) (cc (cp h0 (cp hH (cp hU h2))) wr))) (call₂ bitAt_cpt (ck []) (cpt_sel (call₂ flagEq_cpt hH hU) (ck [false]) (cc (bmc wu (ck [true]) (cp h0 (cp hH h2)) (cc (cc h0 h1) h1)) parityBit_cpt))))
lemma wx {α β:Type*} (l1:List α) (l2:List β) (p:α->J) (f:α->β->J) (init:J):(l1.map (λ x=>if p x then l2.foldl (λ acc2 y=>xor acc2 (f x y)) false else false)).foldl xor init=l1.foldl (λ acc x=>if p x then l2.foldl (λ acc2 y=>xor acc2 (f x y)) acc else acc) init:=by
 have hsh:∀(l:List β) (g:β->J) (a b:J),l.foldl (λ acc y=>xor acc (g y)) (xor a b)=xor a (l.foldl (λ acc y=>xor acc (g y)) b):=λ l g=>by
  induction l with| nil=>exact λ _ _=>rfl| cons y l ih=>exact λ a b=>by simp only[M6,Bool.xor_assoc,ih]
 induction l1 generalizing init with
 | nil=>rfl
 | cons a l1 ih=>
  simp only[List.map_cons,M6]
  cases p a with| false=>simp only[M7,↓reduceIte,Bool.xor_false];exact ih init| true=>simp only[↓reduceIte];rw[<-hsh l2 (f a) init false,Bool.xor_false];exact ih _
lemma wy {k:ℕ} (a:Fin k->J) (w:Fin k->Fin k->J) (dp:Fin k->Fin k->ℕ->J) (h u:Fin k) (d:ℕ) (hd:d<= k):wv (P (P (P (packGraph k a w) (w1 k dp)) (P (un h.val) (un u.val))) (un d))=[mvBoolStep k a w dp h u d]:=by
 unfold wv;dsimp only;simp only[up];rw[show (U (packGraph k a w)).1=un k by simp[packGraph,up],M8,flagEq_spec,Mb,Mb]
 have hp1:bitAt [] (sel (flag (decide (h.val<u.val))) [false] (wq (P (P (packGraph k a w) (w1 k dp)) (P (un h.val) (P (un u.val) (un d))))))=flag (if h<u then (fr k).foldl (λ acc v=>xor acc (if v=u then (dp h v d&&a v) else if d=0 then false else (dp h v (d-1)&&w v u))) false else false):=by rw[ws a w dp h u d hd];by_cases hlt:h<u;{have hlt':h.val<u.val:=hlt;simp[hlt,hlt',flag,sel,Ma]};{have hlt':¬h.val<u.val:=hlt;simp[hlt,hlt',flag,sel,Ma]}
 have hp2:bitAt [] (sel (flag (decide (h.val=u.val))) [false] (parityBit (bm wt [true] (P (P (packGraph k a w) (w1 k dp)) (P (un h.val) (un d))) (un k))))=flag (if h=u then (fr k).foldl (λ acc h'=>if h'<h then (fr k).foldl (λ acc2 v=>xor acc2 (if v=h' then (dp h' v d&&a v) else if d=0 then false else (dp h' v (d-1)&&w v h'))) acc else acc) false else false):=by
  by_cases heq:h=u
  . subst u;simp only[decide_true,flag,↓reduceIte,sel,List.cons_ne_nil];rw[bms,Mb]
    rw[show (List.range k).flatMap (λ h'=>takeN [true] (wt (P (P (P (packGraph k a w) (w1 k dp)) (P (un h.val) (un d))) (un h'))))=(fr k).map (λ h'=>if h'<h then (fr k).foldl (λ acc2 v=>xor acc2 (if v=h' then (dp h' v d&&a v) else if d=0 then false else (dp h' v (d-1)&&w v h'))) false else false) from w6 k _ _ λ h' hh'=>by
     unfold wt;dsimp only;simp only[up,M8,Mb];by_cases hxh:h'<h.val;{have hxh':(⟨h',hh'⟩:Fin k)<h:=hxh;simp only[hxh,hxh',decide_true,flag,↓reduceIte,sel,List.cons_ne_nil];rw[ws a w dp ⟨h',hh'⟩ ⟨h',hh'⟩ d hd,q12];rfl}
     . have hxh':¬(⟨h',hh'⟩:Fin k)<h:=hxh;simp only[hxh,hxh',decide_false,flag,M7,↓reduceIte,sel,q12];rfl,
     parityBit,Ma];simp only[List.length_nil,List.getD_cons_zero];congr 1
    have hcn:=wx (fr k) (fr k) (λ h'=>decide (h'<h)) (λ h' v=>if v=h' then (dp h' v d&&a v) else if d=0 then false else (dp h' v (d-1)&&w v h')) false;simp only[decide_eq_true_eq] at hcn;exact hcn
  {have heq':h.val≠u.val:=λ h1=>heq (Fin.ext h1);simp[heq,heq',flag,sel,Ma]}
 rw[hp1,hp2,flagXor_spec,w0];rfl
def wz (z:Y):Y:=
 let env:=(U z).1;let gdp:=(U env).1
 bm wv [true] (P gdp (P (U env).2 (U z).2)) ((U (U gdp).1).1++[true])
lemma x0:CPTs wz:=by unfold wz;have h1:=c1;have h2:=c2;have h0:=cc h1 h1;exact bmc ww (ck [true]) (cp h0 (cp (cc h1 h2) h2)) (ca (cc (cc h0 h1) h1) (ck [true]))
def x1 (z:Y):Y:=
 let gdp:=(U z).1;let kU:=(U (U gdp).1).1
 bm wz (kU++[true]) (P gdp (U z).2) kU
lemma x2:CPTs x1:=by unfold x1;have h1:=c1;have hK:=cc (cc h1 h1) h1;exact bmc x0 (ca hK (ck [true])) (cp h1 c2) hK
def x3 (gdp:Y):Y:=let kU:=(U (U gdp).1).1;bm x1 (mulU kU (kU++[true])) gdp kU
lemma x4:CPTs x3:=by unfold x3;have hK:=cc c1 c1;exact bmc x2 (q42 hK (ca hK (ck [true]))) cpt_id hK
def x5 (st:Y):Y:=P (U st).1 (takeN (U st).2 (x3 st))
lemma x6:CPTs x5:=cp c1 (q24 c2 x4)
lemma x7 (st:Y):(x5 st).length<= st.length+1:=by
 unfold x5;rw[q7,q12,List.length_take]
 have h1:min (U st).2.length (x3 st).length<=(U st).2.length:=Nat.min_le_left _ _
 have h2:2*(U st).1.length+(U st).2.length<= st.length:=q0 st;omega
lemma x8 {k:ℕ} (a:Fin k->J) (w:Fin k->Fin k->J) (dp:Fin k->Fin k->ℕ->J):x3 (P (packGraph k a w) (w1 k dp))=w1 k (mvBoolStep k a w dp):=by
 unfold x3;dsimp only;rw[show (U (U (P (packGraph k a w) (w1 k dp))).1).1=un k by simp[packGraph,up],bms,Mb]
 conv_rhs=>unfold w1
 refine w5 k _ _ λ h hh=>?_
 unfold x1;dsimp only;simp only[up]
 have hk2:(U (packGraph k a w)).1=un k:=by simp[packGraph,up]
 rw[hk2,bms,Mb]
 have h0:(List.range k).flatMap (λ u=>takeN (un k++[true]) (wz (P (P (P (packGraph k a w) (w1 k dp)) (un h)) (un u))))=(fr k).flatMap (λ u=>(List.range (k+1)).map (λ d=>mvBoolStep k a w dp ⟨h,hh⟩ u d)):=by
  refine w5 k _ _ λ u hu=>?_
  unfold wz;dsimp only;simp only[up,hk2];rw[bms]
  have h1:(un k++[true]).length=k+1:=by simp[un]
  rw[h1,show (List.range (k+1)).flatMap (λ d=>takeN [true] (wv (P (P (P (packGraph k a w) (w1 k dp)) (P (un h) (un u))) (un d))))=(List.range (k+1)).map (λ d=>mvBoolStep k a w dp ⟨h,hh⟩ ⟨u,hu⟩ d) by
   rw[<-w2];refine List.flatMap_congr λ d hd=>?_
   rw[wy a w dp ⟨h,hh⟩ ⟨u,hu⟩ d (Nat.lt_succ_iff.mp (List.mem_range.mp hd)),q12];rfl,
   q12,h1,M3 (by simp)]
 rw[h0,q12,show (mulU (un k) (un k++[true])).length=k*(k+1) by simp[mulU,un],M3 (le_of_eq (by rw[w7 _ _ (k+1) (λ _ _=>by simp),List.length_finRange]))]
lemma x9 {k:ℕ} (a:Fin k->J) (w:Fin k->Fin k->J) (t:ℕ):x5^[t] (P (packGraph k a w) (w1 k (mvBoolDP k a w 0)))=P (packGraph k a w) (w1 k (mvBoolDP k a w t)):=by induction t with| zero=>rfl| succ t ih=>rw[Function.iterate_succ_apply',ih];unfold x5;simp only[up,x8,q12,wb];rw[M3 (by rw[wb])];rfl
def xa (g:Y):Y:=x5^[(dropN' [true] (U g).1).length] (P g (wk g))
lemma xb:CPTs xa:=q121 1 x6 x7 (cpt_dropN' (ck [true]) c1) (cp cpt_id wl)
lemma xc {k:ℕ} (a:Fin k->J) (w:Fin k->Fin k->J):xa (packGraph k a w)=P (packGraph k a w) (w1 k (mvBoolDP k a w (k-1))):=by unfold xa;rw[show (U (packGraph k a w)).1=un k by simp[packGraph,up],wm,q40,show ((un k).drop [true].length).length=k-1 by simp[un]];exact x9 a w (k-1)
def xd (z:Y):Y:=let env:=(U z).1;let hU:=(U z).2;wq (P (U env).1 (P hU (P hU (U env).2)))
lemma xe:CPTs xd:=by unfold xd;exact cc (cp (cc c1 c1) (cp c2 (cp c2 (cc c1 c2)))) wr
def xf (z:Y):Y:=
 let gdp:=(U z).1;let dU:=(U z).2;let kU:=(U (U gdp).1).1
 sel kU (flagToBit (flagNot dU)) (sel (flagLt kU dU) (parityBit (bm xd [true] (P gdp dU) kU)) [false])
lemma xg:CPTs xf:=by unfold xf;have h1:=c1;have h2:=c2;have hK:=cc (cc h1 h1) h1;exact cpt_sel hK (flagToBit_cpt (cc h2 q138)) (cpt_sel (call₂ flagLt_cpt hK h2) (cc (bmc xe (ck [true]) (cp h1 h2) hK) parityBit_cpt) (ck [false]))
lemma xh {α:Type*} (l:List α) (f:α->J) (hf:∀ x∈l,f x=false):l.foldl (λ acc x=>xor acc (f x)) false=false:=by induction l with| nil=>rfl| cons x l ih=>simp only[M6,hf x List.mem_cons_self,Bool.xor_false];exact ih λ y hy=>hf y (List.mem_cons_of_mem _ hy)
lemma xi {k:ℕ} (a:Fin k->J) (w:Fin k->Fin k->J):∀(t:ℕ) (h u:Fin k) (d:ℕ),t<d->mvBoolDP k a w t h u d=false:=by
 intro t;induction t with
 | zero=>intro h u d hd;simp[mvBoolDP,show d≠0 by omega]
 | succ t ih=>
  intro h u d hd;simp only[mvBoolDP,mvBoolStep]
  have h1:∀ h0 u0,(fr k).foldl (λ acc v=>xor acc (if v=u0 then (mvBoolDP k a w t h0 v d&&a v) else if d=0 then false else (mvBoolDP k a w t h0 v (d-1)&&w v u0))) false=false:=λ h0 u0=>xh _ _ λ v _=>by rw[ih h0 v d (by omega),ih h0 v (d-1) (by omega)];simp
  have h2:∀(l:List (Fin k)),l.foldl (λ acc h'=>if h'<h then (fr k).foldl (λ acc2 v=>xor acc2 (if v=h' then (mvBoolDP k a w t h' v d&&a v) else if d=0 then false else (mvBoolDP k a w t h' v (d-1)&&w v h'))) acc else acc) false=false:=λ l=>by
   induction l with| nil=>rfl| cons h' l ihl=>simp only[M6];by_cases hlt:h'<h<;>simp only[hlt,↓reduceIte,h1,ihl]
  by_cases hlt:h<u;{simp only[hlt,ne_of_lt hlt,↓reduceIte,h1,Bool.xor_false]}
  . by_cases heq:h=u
    {subst heq;simp only[lt_irrefl,↓reduceIte,h2,Bool.false_xor]};{simp only[hlt,heq,↓reduceIte,Bool.xor_false]}
lemma xj {k:ℕ} (a:Fin k->J) (w:Fin k->Fin k->J) (d:ℕ) (hd:k<d):mvBoolDet k a w d=false:=by
 unfold mvBoolDet;by_cases hk:k=0;{subst hk;simp[show d≠0 by omega]}
 . simp only[hk,↓reduceIte]
   have h1:∀ h0,(fr k).foldl (λ acc v=>xor acc (if v=h0 then (mvBoolDP k a w (k-1) h0 v d&&a v) else if d=0 then false else (mvBoolDP k a w (k-1) h0 v (d-1)&&w v h0))) false=false:=λ h0=>xh _ _ λ v _=>by rw[xi a w (k-1) h0 v d (by omega),xi a w (k-1) h0 v (d-1) (by omega)];simp
   have h2:∀(l:List (Fin k)),l.foldl (λ acc h=>(fr k).foldl (λ acc2 v=>xor acc2 (if v=h then (mvBoolDP k a w (k-1) h v d&&a v) else if d=0 then false else (mvBoolDP k a w (k-1) h v (d-1)&&w v h))) acc) false=false:=λ l=>by
    induction l with| nil=>rfl| cons h l ihl=>simp only[M6,h1 h,ihl]
   exact h2 (fr k)
lemma xk {k:ℕ} (a:Fin k->J) (w:Fin k->Fin k->J) (d:ℕ):xf (P (xa (packGraph k a w)) (un d))=[mvBoolDet k a w d]:=by rw[xc];unfold xf;dsimp only;simp only[up];rw[show (U (packGraph k a w)).1=un k by simp[packGraph,up]];cases k with| zero=>{simp only[un,List.replicate_zero,sel,mvBoolDet,↓reduceIte];cases d with| zero=>decide| succ _=>simp[flagNot,sel,flagToBit]}| succ k'=>simp only[sel,show un (k'+1)≠[] by simp[un],↓reduceIte,M8,Mb];by_cases hgt:k'+1<d;{simp only[hgt,decide_true,flag,↓reduceIte,List.cons_ne_nil];rw[xj a w d hgt]};{simp only[hgt,decide_false,flag,M7,↓reduceIte,Nat.add_sub_cancel];rw[bms,Mb];rw[show (List.range (k'+1)).flatMap (λ h=>takeN [true] (xd (P (P (P (packGraph (k'+1) a w) (w1 (k'+1) (mvBoolDP (k'+1) a w k'))) (un d)) (un h))))=(fr (k'+1)).map (λ h=>(fr (k'+1)).foldl (λ acc2 v=>xor acc2 (if v=h then (mvBoolDP (k'+1) a w k' h v d&&a v) else if d=0 then false else (mvBoolDP (k'+1) a w k' h v (d-1)&&w v h))) false) from w6 (k'+1) _ _ λ h hh=>by unfold xd;dsimp only;simp only[up];rw[ws a w _ ⟨h,hh⟩ ⟨h,hh⟩ d (Nat.le_of_not_lt hgt),q12];rfl,parityBit];unfold mvBoolDet;simp only[Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,Nat.add_sub_cancel];congr 1;have hcn:=wx (fr (k'+1)) (fr (k'+1)) (λ _=>true) (λ h v=>if v=h then (mvBoolDP (k'+1) a w k' h v d&&a v) else if d=0 then false else (mvBoolDP (k'+1) a w k' h v (d-1)&&w v h)) false;simp only[↓reduceIte] at hcn;exact hcn}
def xl (z:Y):Y:=
 let env:=(U z).1;let sU:=(U z).2;let shM:=(U env).1;let shU:=(U shM).1;let z0:=dropN' shU sU
 sel (U shM).2 [false] (sel (flagLt sU shU) (xf (P (U env).2 (z0++z0))) [false])
lemma xm:CPTs xl:=by unfold xl;have h1:=c1;have h2:=c2;have h3:=cc h1 h1;have hSh:=cc h3 h1;have h0:=cpt_dropN' hSh h2;exact cpt_sel (cc h3 h2) (ck [false]) (cpt_sel (call₂ flagLt_cpt h2 hSh) (cc (cp (cc h1 h2) (ca h0 h0)) xg) (ck [false]))
def mvParityFun (z:Y):Y:=
 let z0:=(U z).2;let z1:=(U z0).2
 bm xl [true] (P (P (U z0).1 (U z1).1) (xa (U z1).2)) (halfLen (U z).1++[true])
lemma mvParityFun_cpt:CPTs mvParityFun:=by unfold mvParityFun;have h1:=c1;have h2:=c2;have hR2:=cc h2 h2;exact bmc xm (ck [true]) (cp (cp (cc h2 h1) (cc hR2 h1)) (cc (cc hR2 h2) xb)) (ca (cc h1 halfLen_cpt) (ck [true]))
lemma mvParityFun_spec (n k shift:ℕ) (z0:J) (a:Fin k->J) (w:Fin k->Fin k->J):mvParityFun (P (un n) (P (un shift) (P (flag z0) (packGraph k a w))))=(List.range (n / 2+1)).map (λ s=>if !z0||s<shift then false else mvBoolDet k a w (2*(s-shift))):=by
 unfold mvParityFun;dsimp only;simp only[up];rw[bms,show (halfLen (un n)++[true]).length=n / 2+1 by simp[halfLen,un],<-w2]
 refine List.flatMap_congr λ s _=>?_
 unfold xl;dsimp only;simp only[up,M8,Mb];cases z0 with| false=>simp[flag,sel,q12]| true=>simp only[flag,↓reduceIte,sel,List.cons_ne_nil,Bool.not_true,Bool.false_or];by_cases hlt:s<shift;{simp[hlt,q12]};{simp only[hlt,decide_false,M7,↓reduceIte];rw[show dropN' (un shift) (un s)++dropN' (un shift) (un s)=un (2*(s-shift)) by rw[q40];simp only[un,M2,List.drop_replicate,<-List.replicate_add];congr 1;omega,xk a w (2*(s-shift)),q12];rfl}
def frameEnc (bs:Y):Y:=bs.flatMap (λ b=>[true,b])++[false]
lemma frameEnc_cpt:CPTs frameEnc:=by
 refine fst2_polyTime _ _ _ (λ(_:Unit) (b:J)=>((),some true,some b)) (λ _=>some false) () λ s=>?_
 induction s with| nil=>rfl| cons b l ih=>simp only[frameEnc,fstRun2,M0,List.cons_append,List.nil_append,Option.toList_some] at ih ⊢;rw[ih]
lemma xn (bs:Y):(frameEnc bs).length=2*bs.length+1:=by induction bs with| nil=>rfl| cons _ _ ih=>simp only[frameEnc,M0,List.cons_append,List.nil_append,List.length_cons] at ih ⊢;omega
lemma xo (x:ℕ):x.bits.length<= x:=by
 induction x using Nat.strong_induction_on with
 | ind x ih=>
  by_cases hx:x<2;{interval_cases x<;>decide}
  . have h1:=q175 x (by omega);have h3:=q175 (x / 2) (by omega);have h4:=ih (x / 2) (Nat.div_lt_self (by omega) (by omega))
    have hlog:x.log2=(x / 2).log2+1:=by rw[Nat.log2_def];simp[show 2<= x by omega]
    omega
lemma xp (p:ℕ):(2 ^ p).bits=List.replicate p false++[true]:=by induction p with| zero=>decide| succ p ih=>rw[show 2 ^ (p+1)=Nat.bit false (2 ^ p) by simp[Nat.bit,Nat.pow_succ,Nat.mul_comm],Nat.bits_append_bit (2 ^ p) false (λ h=>(pow_ne_zero p (by decide) h).elim),ih];rfl
lemma xq (x:ℕ):parityBit (un x)=[x.testBit 0]:=by
 have hf:∀(m:ℕ) (b:J),(List.replicate m true).foldl xor b=xor b (m.testBit 0):=λ m=>by
  induction m with
  | zero=>intro b;simp[Nat.testBit_zero]
  | succ m ih=>
   intro b;simp only[List.replicate_succ,M6,ih,Nat.testBit_zero,show (m+1) % 2=1-m % 2 by omega]
   rcases (by omega:m % 2=0\/m % 2=1) with hm| hm<;>(rw[hm];cases b<;>decide)
 unfold parityBit un;rw[hf x false,Bool.false_xor]
def padU (W x:ℕ):Y:=un x++List.replicate (W-x) false
lemma padU_length {W x:ℕ} (hx:x<= W):(padU W x).length=W:=by simp only[padU,un,M1,M2];omega
lemma hd_padU (W x:ℕ):hd (padU W x)=un x:=by unfold hd padU un;cases W-x with| zero=>simp| succ _=>simp[List.replicate_succ]
lemma xr {α:Type*} (l:List α) (f:α->Y) (W:ℕ) (hW:∀ x∈l,(f x).length=W) (i:ℕ) (hi:i<l.length):((l.flatMap f).drop (i*W)).take W=f (l[i]'hi):=by induction l generalizing i with| nil=>simp at hi| cons x l ih=>have hx:=hW x List.mem_cons_self;cases i with| zero=>simp only[M0,Nat.zero_mul,List.drop_zero,List.getElem_cons_zero];rw[List.take_append_of_le_length (le_of_eq hx.symm),M3 (le_of_eq hx)]| succ i'=>simp only[M0,List.getElem_cons_succ];rw[List.drop_append,List.drop_eq_nil_of_le (by rw[hx,Nat.succ_mul];omega),List.nil_append,show (i'+1)*W-(f x).length=i'*W by rw[hx,Nat.succ_mul];omega];exact ih (λ y hy=>hW y (List.mem_cons_of_mem _ hy)) i' (by simpa using hi)
def cellsList (k:ℕ):List (Fin k×Fin k):=(fr k).flatMap (λ i=>(fr k).map (λ j=>(i,j)))
lemma xs (k:ℕ):(cellsList k).length=k*k:=by unfold cellsList;rw[w7 _ _ k (λ _ _=>by simp),List.length_finRange]
lemma xt {α:Type*} (k:ℕ) (f:Fin k->Fin k->List α):(cellsList k).flatMap (λ z=>f z.1 z.2)=(fr k).flatMap (λ i=>(fr k).flatMap (λ j=>f i j)):=by
 unfold cellsList
 have h:∀ l:List (Fin k),(l.flatMap (λ i=>(fr k).map (λ j=>(i,j)))).flatMap (λ z=>f z.1 z.2)=l.flatMap (λ i=>(fr k).flatMap (λ j=>f i j)):=λ l=>by
  induction l with| nil=>rfl| cons _ _ ih=>simp only[M0,List.flatMap_append,List.flatMap_map,ih]
 exact h _
def packCompiled (n k shift:ℕ) (z1:J) (z0:ℕ) (a:Fin k->ℕ) (w:Fin k->Fin k->ℕ):Y:=P (un n) (P (flag z1) (P (un k) (P (un shift) (P (un z0) (P ((fr k).flatMap (λ i=>padU n (a i))) ((fr k).flatMap (λ i=>(fr k).flatMap (λ j=>padU (5*n*n) (w i j)))))))))
def xu (z:Y):Y:=
 let env:=(U z).1;let wU:=(U env).1
 frameEnc (q48 (hd (takeN wU (dropN' (mulU (U z).2 wU) (U env).2))))
lemma xv:CPTs xu:=by have h1:=c1;have hW:=cc h1 h1;exact q39 (cc (cc (cc (q24 hW (cpt_dropN' (q42 c2 hW) (cc h1 c2))) cpt_hd) q41) frameEnc_cpt) λ _=>rfl
lemma xw {α:Type*} (l:List α) (g:α->ℕ) (W:ℕ) (hg:∀ x∈l,g x<= W) (z0:Y) (h0:z0.length=l.length):bm xu (un W++un W++[true]) (P (un W) (l.flatMap (λ x=>padU W (g x)))) z0=l.flatMap (λ x=>(g x).bits.flatMap (λ b=>[true,b])++[false]):=by
 rw[bms,h0];refine w3 l _ _ λ i hi=>?_
 unfold xu;dsimp only;simp only[up];rw[q40,show (mulU (un i) (un W)).length=i*W by simp[mulU,un],q12,q12,Mb,xr l (λ x=>padU W (g x)) W (λ x hx=>padU_length (hg x hx)) i hi,hd_padU,q71,Mb]
 refine M3 ?_
 have h1:=xn (g (l[i]'hi)).bits;have h2:=xo (g (l[i]'hi));have h3:=hg _ (List.getElem_mem hi);simp only[un,M1,M2,List.length_singleton];omega
def writeFromCompiled (z:Y):Y:=
 let nU:=(U z).1;let r1:=(U z).2;let r2:=(U r1).2;let r3:=(U r2).2;let r4:=(U r3).2;let aw:=(U r4).2;let kU:=(U r2).1;let wwU:=mulU [true,true,true,true,true] (mulU nU nU)
 (kU++[false])++frameEnc (q48 (U r3).1)++sel (U r1).1 (frameEnc (blank (U r4).1++[true])) [false]++bm xu (nU++nU++[true]) (P nU (U aw).1) kU++bm xu (wwU++wwU++[true]) (P wwU (U aw).2) (mulU kU kU)
lemma writeFromCompiled_cpt:CPTs writeFromCompiled:=by unfold writeFromCompiled;have h1:=c1;have h2:=c2;have hR2:=cc h2 h2;have hK:=cc hR2 h1;have hR3:=cc hR2 h2;have hR4:=cc hR3 h2;have hAW:=cc hR4 h2;have hA:=cc hAW h1;have hW:=cc hAW h2;have hWW:=q42 (ck [true,true,true,true,true]) (q42 h1 h1);have hS:=cpt_sel (cc h2 h1) (cc (ca (cc (cc hR4 h1) cpt_blank) (ck [true])) frameEnc_cpt) (ck [false]);have hF1:=bmc xv (ca (ca h1 h1) (ck [true])) (cp h1 hA) hK;have hF2:=bmc xv (ca (ca hWW hWW) (ck [true])) (cp hWW hW) (q42 hK hK);exact ca (ca (ca (ca (ca hK (ck [false])) (cc (cc (cc hR3 h1) q41) frameEnc_cpt)) hS) hF1) hF2
lemma writeFromCompiled_spec (n k shift:ℕ) (z3:J) (z2:ℕ) (a:Fin k->ℕ) (w:Fin k->Fin k->ℕ) (ha:∀ i,a i<= n) (hw:∀ i j,w i j<=5*n*n) :
 let h0:=λ j:ℕ=>List.replicate j true++[false];let z0:=λ j:ℕ=>j.bits.flatMap (λ b=>[true,b])++[false];let z1:=if z3 then 0 else 2 ^ z2
 writeFromCompiled (packCompiled n k shift z3 z2 a w)=h0 k++z0 shift++z0 z1++(fr k).flatMap (λ i=>z0 (a i))++(cellsList k).flatMap (λ z=>z0 (w z.1 z.2)):=by
 dsimp only;unfold writeFromCompiled packCompiled;dsimp only;simp only[up]
 rw[<-xt,show mulU [true,true,true,true,true] (mulU (un n) (un n))=un (5*n*n) by simp[mulU,un,Nat.mul_assoc],q71,Mb,xw (fr k) a n (λ i _=>ha i) (un k) (by simp[un]),xw (cellsList k) (λ z=>w z.1 z.2) (5*n*n) (λ z _=>hw z.1 z.2) (mulU (un k) (un k)) (by rw[xs];simp[mulU,un]),show sel (flag z3) (frameEnc (blank (un z2)++[true])) [false]=(if z3 then 0 else 2 ^ z2).bits.flatMap (λ b=>[true,b])++[false] by
  cases z3 with| true=>simp[flag,sel]| false=>simp only[flag,M7,↓reduceIte,sel];rw[show blank (un z2)=List.replicate z2 false by simp[blank,un],<-xp];rfl]
 rfl
def xx (z:Y):Y:=
 let env:=(U z).1;let wU:=(U env).1
 parityBit (hd (takeN wU (dropN' (mulU (U z).2 wU) (U env).2)))
lemma xy:CPTs xx:=by unfold xx;have h1:=c1;have hW:=cc h1 h1;exact cc (cc (q24 hW (cpt_dropN' (q42 c2 hW) (cc h1 c2))) cpt_hd) parityBit_cpt
lemma xz {α:Type*} (l:List α) (g:α->ℕ) (W:ℕ) (hg:∀ x∈l,g x<= W) (z0:Y) (h0:z0.length=l.length):bm xx [true] (P (un W) (l.flatMap (λ x=>padU W (g x)))) z0=l.map (λ x=>(g x).testBit 0):=by
 rw[bms,h0];refine w4 l _ _ λ i hi=>?_
 unfold xx;dsimp only;simp only[up];rw[q40,show (mulU (un i) (un W)).length=i*W by simp[mulU,un],q12,q12,Mb,xr l (λ x=>padU W (g x)) W (λ x hx=>padU_length (hg x hx)) i hi,hd_padU,xq];rfl
def compiledToParityPack (z:Y):Y:=
 let nU:=(U z).1;let r1:=(U z).2;let r2:=(U r1).2;let r3:=(U r2).2;let r4:=(U r3).2;let aw:=(U r4).2;let kU:=(U r2).1;let wwU:=mulU [true,true,true,true,true] (mulU nU nU)
 P nU (P (U r3).1 (P (flagAnd (flagNot (U r1).1) (flagNot (U r4).1)) (P kU (P (bm xx [true] (P nU (U aw).1) kU) (bm xx [true] (P wwU (U aw).2) (mulU kU kU))))))
lemma compiledToParityPack_cpt:CPTs compiledToParityPack:=by unfold compiledToParityPack;have h1:=c1;have h2:=c2;have hR2:=cc h2 h2;have hK:=cc hR2 h1;have hR3:=cc hR2 h2;have hR4:=cc hR3 h2;have hAW:=cc hR4 h2;have hA:=cc hAW h1;have hW:=cc hAW h2;have hWW:=q42 (ck [true,true,true,true,true]) (q42 h1 h1);have hMO:=call₂ flagAnd_cpt (cc (cc h2 h1) q138) (cc (cc hR4 h1) q138);have hP1:=bmc xy (ck [true]) (cp h1 hA) hK;have hP2:=bmc xy (ck [true]) (cp hWW hW) (q42 hK hK);exact cp h1 (cp (cc hR3 h1) (cp hMO (cp hK (cp hP1 hP2))))
lemma compiledToParityPack_spec (n k shift:ℕ) (z1:J) (z0:ℕ) (a:Fin k->ℕ) (w:Fin k->Fin k->ℕ) (ha:∀ i,a i<= n) (hw:∀ i j,w i j<=5*n*n):compiledToParityPack (packCompiled n k shift z1 z0 a w)=P (un n) (P (un shift) (P (flag (!z1&&decide (z0=0))) (packGraph k (λ i=>(a i).testBit 0) (λ i j=>(w i j).testBit 0)))):=by unfold compiledToParityPack packCompiled packGraph;dsimp only;simp only[up];rw[<-xt,show mulU [true,true,true,true,true] (mulU (un n) (un n))=un (5*n*n) by simp[mulU,un,Nat.mul_assoc],flagNot_spec,show flagNot (un z0)=flag (decide (z0=0)) by cases z0 with| zero=>rfl| succ _=>simp[un,flagNot,sel,flag],flagAnd_spec,xz (fr k) a n (λ i _=>ha i) (un k) (by simp[un]),xz (cellsList k) (λ z=>w z.1 z.2) (5*n*n) (λ z _=>hw z.1 z.2) (mulU (un k) (un k)) (by rw[xs];simp[mulU,un]),show (cellsList k).map (λ z=>(w z.1 z.2).testBit 0)=(fr k).flatMap (λ i=>(fr k).map (λ j=>(w i j).testBit 0)) by unfold cellsList;rw[List.map_flatMap];exact List.flatMap_congr λ _ _=>by rw[List.map_map];rfl]
def parityFromCompiled (z:Y):Y:=mvParityFun (compiledToParityPack z)
lemma parityFromCompiled_cpt:CPTs parityFromCompiled:=q39 (cc compiledToParityPack_cpt mvParityFun_cpt) λ _=>rfl
lemma mult_mul_testBit_zero (z0:J) (multExp S:ℕ):((if z0 then 0 else 2 ^ multExp)*S).testBit 0=if !(!z0&&decide (multExp=0)) then false else S.testBit 0:=by
 cases z0 with
 | true=>simp
 | false=>cases multExp with
  | zero=>simp
  | succ m=>simp only[M7,↓reduceIte,Bool.not_false,Bool.true_and,Nat.add_eq_zero_iff,one_ne_zero,and_false,decide_false,Nat.testBit_zero];rw[show (2 ^ (m+1)*S) % 2=0 by rw[Nat.pow_succ,show 2 ^ m*2*S=2*(2 ^ m*S) by ring];exact Nat.mul_mod_right 2 _];rfl
lemma parityFromCompiled_spec (n k shift:ℕ) (z1:J) (z0:ℕ) (a:Fin k->ℕ) (w:Fin k->Fin k->ℕ) (ha:∀ i,a i<= n) (hw:∀ i j,w i j<=5*n*n):parityFromCompiled (packCompiled n k shift z1 z0 a w)=(List.range (n / 2+1)).map (λ s=>if !(!z1&&decide (z0=0))||s<shift then false else mvBoolDet k (λ i=>(a i).testBit 0) (λ i j=>(w i j).testBit 0) (2*(s-shift))):=by unfold parityFromCompiled;rw[compiledToParityPack_spec n k shift z1 z0 a w ha hw];exact mvParityFun_spec n k shift (!z1&&decide (z0=0)) (λ i=>(a i).testBit 0) (λ i j=>(w i j).testBit 0)
end P3A
open P3A (packCompiled writeFromCompiled writeFromCompiled_cpt writeFromCompiled_spec parityFromCompiled parityFromCompiled_cpt parityFromCompiled_spec mult_mul_testBit_zero)
namespace P3B2
open P3A (packCompiled flagToBit padU padU_length)
abbrev P:=pairB
abbrev U:=unpairB
abbrev fr:=List.finRange
abbrev wa:=P3A.w0
abbrev wg:=@P3A.wa
def flagEq (a b:Bits):Bits:=flagAnd (flagNot (flagLt a b)) (flagNot (flagLt b a))
def flagXor (a b:Bits):Bits:=flagOr (flagAnd a (flagNot b)) (flagAnd (flagNot a) b)
lemma flagNot_spec (a:Bool):flagNot (flag a)=flag (!a):=by cases a<;>rfl
lemma flagAnd_spec (a b:Bool):flagAnd (flag a) (flag b)=flag (a&&b):=by cases a<;>cases b<;>rfl
lemma flagEq_spec (a b:Bits):flagEq a b=flag (decide (a.length=b.length)):=by simp only[flagEq,flagLt_spec,flagNot_spec,flagAnd_spec];congr 1;apply Bool.eq_iff_iff.mpr;simp;omega
lemma flagXor_spec (a b:Bool):flagXor (flag a) (flag b)=flag (xor a b):=by cases a<;>cases b<;>rfl
open Finset List
abbrev B:=Bits
def fT (l:B):B:=l.filter id
lemma fTc:CPTs fT:=fst_polyTime _ _ _ (λ (_:Unit) b=>((),if b then some true else none)) (λ _=>none) () λ s=>by induction s with | nil=>rfl | cons b l ih=>cases b<;>simpa[fstRun,fT] using ih
def iB (l:B):B:=l.map (!·)
lemma iBc:CPTs iB:=fst_polyTime _ _ _ (λ (_:Unit) b=>((),some (!b))) (λ _=>none) () λ s=>by induction s with | nil=>rfl | cons b l ih=>simpa[fstRun,iB] using ih
lemma pTl (a b c:B) (h:2*a.length+b.length<=c.length) (x:B):(P a (takeN b x)).length<=c.length+1:=by rw[q7,q12,List.length_take];have:=Nat.min_le_left b.length x.length;omega
inductive E
  | id | q (b:B) | f (a:E) | s (a:E) | c (a b:E)
  | p (a b:E) | ap (a b:E) | S (c t f:E)
  | m (a b:E) | take (a b:E) | drop (a b:E)
  | hd (a:E) | r (a:E) | l (a:E) | v (a:E) | k (a:E)
  | get (a b:E) | map (cap sub cnt body:E) | I (cnt arg body:E)
def E.R:E->B->B | .id,z=>z | .q b,_=>b | .f a,z=>(U (a.R z)).1 | .s a,z=>(U (a.R z)).2 | .c a b,z=>b.R (a.R z) | .p a b,z=>P (a.R z) (b.R z) | .ap a b,z=>a.R z++b.R z | .S c_ t f_,z=>Lib.Universal.sel (c_.R z) (t.R z) (f_.R z) | .m a b,z=>mulU (a.R z) (b.R z) | .take a b,z=>takeN (a.R z) (b.R z) | .drop a b,z=>dropN' (a.R z) (b.R z) | .hd a,z=>Lib.Universal.hd (a.R z) | .r a,z=>dropN (a.R z) | .l a,z=>fT (a.R z) | .v a,z=>iB (a.R z) | .k a,z=>blank (a.R z) | .get a b,z=>bitAt (a.R z) (b.R z) | .map cap sub cnt body,z=>boundedMap body.R (cap.R z) (sub.R z) (cnt.R z) | .I cnt arg body,z=>(λ w=>P (U w).1 (takeN (U w).2 (body.R w)))^[(cnt.R z).length] (arg.R z)
theorem E.fast (e:E):CPTs e.R:=
  let C {f g h:B->B} (a:CPTs f) (b:CPTs g) (e:∀ x,g (f x)=h x):=q39 (Q0 a b) e
  match e with
  | .id=>cpt_id | .q b=>cpt_const b | .f a=>C a.fast cpt_unpairB1 (λ _=>rfl) | .s a=>C a.fast cpt_unpairB2 (λ _=>rfl)
  | .c a b=>C a.fast b.fast (λ _=>rfl) | .p a b=>cpt_pairB2 a.fast b.fast | .ap a b=>cpt_app2 a.fast b.fast
  | .S x t y=>cpt_sel x.fast t.fast y.fast | .m a b=>q42 a.fast b.fast | .take a b=>q24 a.fast b.fast
  | .drop a b=>cpt_dropN' a.fast b.fast | .hd a=>C a.fast cpt_hd (λ _=>rfl) | .r a=>C a.fast cpt_dropN (λ _=>rfl)
  | .l a=>C a.fast fTc (λ _=>rfl) | .v a=>C a.fast iBc (λ _=>rfl) | .k a=>C a.fast cpt_blank (λ _=>rfl)
  | .get a b=>call₂ bitAt_cpt a.fast b.fast | .map x y n b=>boundedMap_cpt b.fast x.fast y.fast n.fast
  | .I x a b=>q121 1 (cpt_pairB2 cpt_unpairB1 (q24 cpt_unpairB2 b.fast)) (λ w=>pTl _ _ w (q0 w) _) x.fast a.fast
abbrev k1:=E.q [true]
abbrev k0:=E.q [false]
abbrev ke:=E.q []
abbrev k2:=E.q [true,true]
def E.Zn (a:E):E:=.S a k1 ke
def E.Zo (a b:E):E:=.S a (.S b ke k1) k1
def E.Zb (a b:E):E:=.S a ke (.S b ke k1)
def E.lt (a b:E):E:=.Zn (.Zn (a.drop b))
def E.eq (a b:E):E:=.Zb (.Zn (a.lt b)) (.Zn (b.lt a))
def E.le (a b:E):E:=.Zn (b.lt a)
def E.Zx (a b:E):E:=.Zo (a.Zb b.Zn) (.Zb a.Zn b)
def E.Zf (a:E):E:=.S a k0 k1
def E.pad (w x:E):E:=.take w (x.ap w.k)
def E.any (sub cnt body:E):E:=.Zn (.Zn (.map k1 sub cnt body))
def E.a:E:=.f .id
def E.b:E:=.s .id
def E.Zl (v:E) (body:(E->E)->E->E):E:=.c (.p .id v) (body (E.c .a) .b)
def E.Zm (cap sub cnt:E) (body:E->E->E):E:=.map cap sub cnt (body .a .b)
def E.Za (sub cnt:E) (body:E->E->E):E:=.any sub cnt (body .a .b)
def E.Zi (cnt arg:E) (body:E->E->E):E:=.I cnt arg (body .a .b)
abbrev M1 (s n:E) (f:E->E->E):E:=E.Zm k1 s n f
def E.Zg (w i arr:E):E:=.take w (.drop (i.m w) arr)
def E.Zu (w i arr:E):E:=.l (.Zg w i arr)
def E.f5 (n:E):E:=.c (n.m n) (.ap (.ap (.ap (.ap .id .id) .id) .id) .id)
def E.ew (n e i j:E):E:=.Zu n.f5 (.ap (i.m n) j) e
def E.pb (n p r i:E):E:=.get (.ap (r.m n) i) p
def E.nA_ (n nb q i:E):E:=.get (.ap (q.m (n.ap n)) i) nb
def E.nB_ (n nb q i:E):E:=.get (.ap (.ap (q.m (n.ap n)) n) i) nb
def E.f1 (m:E):E:=m.v.hd
def E.e0 (e:E):E:=e.f
def E.e1 (e:E):E:=e.s.f
def E.e2 (e:E):E:=e.s.s.f
def E.e3 (e:E):E:=e.s.s.s
def E.s0 (s:E):E:=s.f
def E.s1 (s:E):E:=s.s.f
def E.s2 (s:E):E:=s.s.s.f
def E.s3 (s:E):E:=s.s.s.s.f
def E.s4 (s:E):E:=s.s.s.s.s.f
def E.s5 (s:E):E:=s.s.s.s.s.s.f
def E.s6 (s:E):E:=s.s.s.s.s.s.s.f
def E.s7 (s:E):E:=s.s.s.s.s.s.s.s
def Ds:E:=.Zl (.f1 .id) λ c u=>let m:=c .id;.Zl (u.ap k1) λ a b=>.p (a u) (.ap b (.hd (.v (b.drop (a m)))))
def Dt:E:=.Zl (.c .b Ds) λ g e=>let d:=g .a;.get (.ap (.m e.f d.f) e.s) d.s
def D0:E:=.Zl (M1 .id .a λ e i=>.Zf (.Zn (.Zn (.Zu e.f i e.s)))) λ j c=>let h:=j .id;.Zl c.f1 λ d g=>let b:=d h;.p g (.f1 (.Zg b.f g b.s))
def D5:E:=M1 (.p (.s .a) .b) (.f .a) λ c x=>.Zf (.Zb (x.get c.f) (.Zn (.Zo (x.eq c.s.f) (x.eq c.s.s))))
def D3:E:=M1 .b .a λ c x=>.Zf (.Zb (x.get c.f) (.Zn (x.get c.s)))
def Du:E:=M1 .b .a λ c x=>.Zf (.Zo (x.get c.f) (x.get c.s))
def Dv:E:=M1 .b .a λ c x=>.Zf (.Zb (x.get c.f) (x.get c.s))
def Dw:E:=M1 .b .a λ c x=>.Zf (.eq c x)
def D4:E:=M1 .id (.e0 .a) λ c x=>.Zf (E.Za (c.p x) c.f.e1 λ b r=>let e:=b.f.f;let d:=b.f.s;let g:=b.s;.Zb (r.get d) (.pb e.e0 e.e2 r g))
def D6:E:=M1 .id (.e1 (.f .a)) λ b r=>let e:=b.f.f;let d:=b.f.s;let c:=b.s;.Zf (.Zb (r.get d) (.Zn (.Zo (.pb e.e0 e.e2 r c.f) (.pb e.e0 e.e2 r c.s))))
def D2:E:=M1 .id (.e1 (.f .a)) λ b r=>let e:=b.f.f;let d:=b.f.s;let c:=b.s;.Zf (.Zb (r.get d) (.Zb (.pb e.e0 e.e2 r c.f) (.pb e.e0 e.e2 r c.s)))
def D1:E:=E.Zm (.e0 (.f .a)) .id (.e0 (.f .a)) λ n t=>M1 (n.p t) n.f.f.e0 λ o q=>let b:=o.f;let i:=o.s;let j:=b.f;let r:=b.s;let e:=j.f;.Zl (.l (.c (j.p (i.p q)) D2)) λ g h=>let k:=g i;let m:=g q;let d:=g r;let e2:=g e;.Zf (.Zb (k.lt m) (.Zb (h.eq k2) (.S d.f k1 (.Zn (.ew e2.e0 d.s k m)))))
def D7:E:=E.Za .id (.e1 (.f .a)) λ b r=>let e:=b.f.f;let d:=b.f.s;let c:=b.s;.Zb (r.get d) (.Zb (.pb e.e0 e.e2 r c.f) (.pb e.e0 e.e2 r c.s))
def D8:E:=E.Zm (.e0 (.f (.f .a))) .id (.e0 (.f (.f .a))) λ v z=>M1 (v.p z) v.f.f.f.e0 λ w g=>let b:=w.f;let d:=w.s;let t:=b.f.f;let u:=b.f.s;let n:=b.s;let e:=t.f;let o:=n.f;let q:=n.s;let c:=E.Zb (.Zn (.Zo (d.eq o) (d.eq q))) (.Zn (.Zo (.eq g o) (.eq g q)));let h:=E.Zb u.f (.Zb (.get (.ap (d.m e.e0) g) u.s) (.Zn (.Zb (d.eq o) (.eq g q))));let i:=E.Zb c (E.Za (.p t (n.p (d.p g))) e.e1 λ l r=>let e2:=l.f.f;let y:=l.f.s;let j:=l.s.f;let k:=l.s.s;.Zb (r.get y) (.Zb (.Zx (.pb e2.e0 e2.e2 r j.f) (.pb e2.e0 e2.e2 r j.s)) (.Zb (.pb e2.e0 e2.e2 r k.f) (.pb e2.e0 e2.e2 r k.s))));.Zf (.Zb (d.lt g) (.Zo h i))
def D9:E:=E.Zm .a .id .a λ j r=>M1 (j.p r) j.f λ k t=>let b:=k.f;let l:=k.s;let m:=b.f;let n:=b.s.f;let o:=b.s.s;.Zf (.Zn (E.Za (.p (.p m o) (l.p t)) n λ e q=>let d:=e.f.f;let c:=e.f.s;let g:=e.s.f;let h:=e.s.s;.Zo (.Zb (.nA_ d c q g) (.nA_ d c q h)) (.Zb (.nB_ d c q g) (.nB_ d c q h))))
def Da:E:=.Zl (.e0 .id) λ g e=>let d:=g .id;.Zl (.m e e) λ c f=>let a:=c e;let b:=c d;.p k1 (.p a.k (.p a.k (.p a.k (.p f.k (.p b.e1.k (.p (E.Zm a a a λ h _=>.pad h k1) (.k (f.m a.f5))))))))
def Db:E:=.Zn (E.Za .id (.f .a) λ b i=>let c:=b.f.f;let pb:=b.f.s;let d:=b.s;.Zx (.pb c pb d.f i) (.pb c pb d.s i))
def Dc:E:=.Zl (.hd .id) λ u1 a=>let r1:=E.r (u1 .id);.Zl r1.hd λ u2 e=>let a:=u2 a;let b:=E.r (u2 r1);.Zl (.m e a) λ u3 pn=>let a:=u3 a;let e:=u3 e;let b:=u3 b;.Zl (pn.take b) λ u4 pb=>let a:=u4 a;let e:=u4 e;let r2:=E.drop (u4 pn) (u4 b);.Zl r2.hd λ u5 j=>let a:=u5 a;let e:=u5 e;let pb:=u5 pb;let r2:=u5 r2;.Zl (.take (.m j (.ap a a)) r2.r) λ u6 u=>let a:=u6 a;let e:=u6 e;let pb:=u6 pb;let j:=u6 j;.Zl (.c (.p a (.p j u)) D9) λ u7 l=>let a:=u7 a;let e:=u7 e;let pb:=u7 pb;let j:=u7 j;let u:=u7 u;.Zl (.p a (.p e (pb.p l))) λ v env=>let a:=v a;let e:=v e;let pb:=v pb;let j:=v j;let u:=v u;let l:=v l;let x:=E.Za (.p a pb) e λ g r=>.le (.Zu g.f r g.s) k1;let y:=E.Za (.p a u) j λ g q=>E.Za (g.p q) g.f λ h i=>let n:=h.f.f;let z:=h.f.s;let q2:=h.s;.Zb (.nA_ n z q2 i) (.nB_ n z q2 i);let f2B:=E.Zm a (.p a (.p e pb)) a λ w iU=>M1 (w.p iU) w.f λ g jU=>let d:=g.f;let i':=g.s;let n:=d.f;let p2:=d.s.f;let o:=d.s.s;.Zf (.Zb (i'.lt jU) (E.Za (.p (n.p o) (i'.p jU)) p2 λ h r=>let n3:=h.f.f;let t:=h.f.s;let ij:=h.s;.Zb (.eq (.Zu n3 r t) k2) (.Zb (.pb n3 t r ij.f) (.pb n3 t r ij.s))));let hB:=M1 (.p a pb) e λ g r=>let n:=g.f;let o:=g.s;.Zf (.Zb (.eq (.Zu n r o) (.q [true,true,true])) (.Zn (E.Za (g.p r) r λ h r'=>.c (.p h.f (r'.p h.s)) Db)));let vW:=E.Zm a a a λ nW _=>.pad nW k1;let eW:=E.Zm (.m a a.f5) (.p a l) a λ w iU=>E.Zm w.f.f5 (w.p iU) w.f λ g jU=>let d:=g.f;let i':=g.s;let n:=d.f;let ok2:=d.s;.pad n.f5 (.S (i'.eq jU) (.get (.ap (i'.m n) jU) ok2) ke);let gSt:=E.p k0 (.p a.k (.p a.k (.p a (.p f2B (.p hB (.p vW eW))))));.p env (.S (.Zo x y) gSt (env.c Da))
def Dd0:E:=let e:=E.a.f;let k:=E.a.s;let g:=E.b;let h:=E.e0 e;E.Zo (E.Za (.p (.p h k.s4) g) h λ n x=>E.Za (n.p x) n.f.f λ o y=>let c:=o.f;let d:=o.s;let q:=c.f.f;let r:=c.f.s;let l:=c.s;let i:=l.f;let j:=l.s;.Zb (.get (.ap (d.m q) y) r) (.Zb (.Zn (.Zb (d.eq i) (y.eq j))) (.Zo (.Zo (d.eq i) (d.eq j)) (.Zo (y.eq i) (y.eq j))))) (.Zn (.ew h k.s7 g.f g.s))
def Dd:E:=let d:=E.a.f;let e:=E.a.s;let g:=E.b;let h:=E.e0 d;.S Dd0 (.p k0 (.p (.pad h (.ap e.s1.l k1)) (.p (.pad h e.s2.l) (.p (.c (.p (.p h e.s3) g) D5) (.p (.c (.p (.p (d.p e.s5) (k1.p e.s4)) g) D8) (.p (.c (.p (d.p e.s5) g) D6) (.p e.s6 e.s7))))))) (d.c Da)
def De:E:=.Zl (.c (.p (.e0 .a) (.c (.p (.p .a (.s5 .b)) (k1.p (.s7 .b))) D1)) D0) λ w h=>let d:=w .a;let g:=w .b;.S (.lt h.f d.e0) g (.Zl (.c (.p (d.p g.s5) h) D2) λ u j=>let d:=u d;let g:=u g;let h:=u h;.Zl (.c (.p d.e1 (.p g.s5 j)) D3) λ q i=>let d:=q d;let g:=q g;let h:=q h;let j:=q j;.Zl (.c (.c (.p (.p d.e0 (.c (d.p j) D4)) h) D5) Ds) λ r e=>let d:=r d;let g:=r g;let h:=r h;let i:=r i;let k:=E.e0 d;let n:=E.s7 g;let v:=E.ap (.m (.ew k n h.f e.f) (.ew k n h.s e.s)) (.m (.ew k n h.f e.s) (.ew k n h.s e.f));let t:=E.Zo (.c (.p (d.p i) e) D7) v.Zn;let o:=E.ap g.s2.l (.S (.eq v k2) ke k1);.S t (.p k0 (.p (.pad k (.ap g.s1.l k2)) (.p (.pad k o) (.p (.c (.p (.p k (.c (.p (.p k g.s3) h) D5)) e) D5) (.p (.c (.p (.p (d.p i) (ke.p g.s4)) e) D8) (.p (.c (.p (d.p i) e) D6) (.p g.s6 n))))))) (d.c Da))
def Df:E:=.S (ke.get (.s0 .b)) (.Zl (.c (.p (.e0 .a) (.s4 .b)) D0) λ d e=>.S (.lt e.f (.e0 (d .a))) (.c (d .id) De) (.c (.p (d .id) e) Dd)) .b
def Dg:E:=let e:=E.a.f;let g:=E.a.s;let h:=E.b;.Zl (.c (.p (e.p g.s5) h) D2) λ u3 o=>let e:=u3 e;let g:=u3 g;let h:=u3 h;.Zl (.c (.p e.e1 (.p g.s5 o)) D3) λ x q=>let e:=x e;let g:=x g;let h:=x h;let o:=x o;.Zl (.c (.c (.p (.p e.e0 (.c (e.p o) D4)) h) D5) Ds) λ y j=>let e:=y e;let g:=y g;let h:=y h;let q:=y q;let n:=E.e0 e;let t:=E.s7 g;let wc:=E.ap (.m (.ew n t h.f j.f) (.ew n t h.s j.s)) (.m (.ew n t h.f j.s) (.ew n t h.s j.f));let z:=E.Zn (.c (.p (e.p q) j) D7);let u:=E.Zm (.m n n.f5) (.p (.p n t) (j.p (.p z wc))) n λ dt iU=>E.Zm dt.f.f.f5 (dt.p iU) dt.f.f λ c_ jU=>let d:=c_.f;let i':=c_.s;let n2:=d.f.f;let v:=d.f.s;let r:=d.s.f;let nw:=d.s.s;let w5:=E.f5 n2;let w:=E.ap (i'.m n2) jU;let hit:=E.Zb nw.f (.Zo (.Zb (i'.eq r.f) (.eq jU r.s)) (.Zb (i'.eq r.s) (.eq jU r.f)));.S hit (.Zg w5 w v) (.pad w5 (.ap (.Zu w5 w v) nw.s));.p k0 (.p (.pad n (.ap g.s1.l k1)) (.p g.s2 (.p (.c (.p (.p n g.s3) h) D5) (.p (.k (.m n n)) (.p q (.p g.s6 u))))))
def Dh:E:=.S (ke.get (.s0 .b)) (.Zl (.c (.p (.e0 .a) (.c (.p (.p .a (.s5 .b)) (ke.p (.s7 .b))) D1)) D0) λ d e=>.S (.lt e.f (.e0 (d .a))) (d .b) (.c (.p (d .id) e) Dg)) .b
def Di0:E:=.Zl (.c (.p (.f .a) .b) D4) λ i q=>let h:=i .a;let j:=i .b;M1 (h.p (.p j q)) h.f.e1 λ d r=>let e:=d.f.f;let k:=d.f.s;let l:=d.s.f;let m:=d.s.s;.Zf (.Zb (r.get k) (.Zo (r.get l) (E.Za (.p (e.p m) r) e.e0 λ g x=>let e3:=g.f.f;let n:=g.f.s;let o:=g.s;.Zb (.pb e3.e0 e3.e2 o x) (x.get n))))
def Di:E:=.s (E.I (.e0 (.f .a)) (.p .a (M1 .id (.e1 (.f .a)) λ b r=>let e:=b.f.f;let c:=b.f.s;let d:=b.s;.Zf (.Zb (r.get c) (.pb e.e0 e.e2 r d)))) Di0)
def Dj:E:=.eq (.l (M1 .id (.e1 (.f .a)) λ b r=>let e:=b.f.f;let c:=b.f.s;let d:=b.s;.Zf (.Zb (r.get c) (.pb e.e0 e.e2 r d)))) k1
def Dk:E:=M1 .id (.e0 (.f .a)) λ d x=>let b:=d.f;let g:=d.s;let e:=b.f;.Zf (.Zb (.pb e.e0 e.e2 g x) (.c (b.p x) Dj))
def Dl0:E:=.Zl (M1 (.p .a (.f .b)) (.e1 .a) λ g r=>.Zf (.Zb (r.get g.s) (.eq (.l (.c (g.p r) Dk)) k2))) λ j h=>let d:=j .a;let i:=j .b;.p (.c (.p d.e1 (.p i.f h)) D3) (.Zf (.Zb (ke.get i.s) (.Zn (E.Za (.p (d.p i.f) h) d.e1 λ k r=>let g:=k.f;let m:=k.s;let e:=g.f;.Zb (r.get m) (.Zn (.c (.p (.p e.e0 e.e3) (.c (g.p r) Dk)) Dt))))))
def Dl:E:=.s (E.I (.l .b) (.p .a (.p .b k1)) Dl0)
def Dm0:E:=.Zl (M1 (.p .a .b) (.e1 .a) λ k r=>let e:=k.f;let q:=k.s.f;let m:=k.s.s;let i:=M1 (.p (e.p m) r) e.e0 λ d x=>.Zf (.Zb (.pb d.f.f.e0 d.f.f.e2 d.s x) (x.get d.f.s));let j:=M1 (.p (e.p m) r) e.e0 λ d x=>.Zf (.Zb (.pb d.f.f.e0 d.f.f.e2 d.s x) (.Zn (x.get d.f.s)));.Zf (.Zb (r.get q) (.Zb (.eq i.l k1) (.c (.p (.p e.e0 e.e3) j) Dt)))) λ o h=>let g:=o .a;let n:=o .b;.p (.c (.p g.e1 (.p n.f h)) D3) (.c (.p g.e0 (.p n.s (.c (g.p h) D4))) Du)
def Dm:E:=.Zn (.l (.f (.s (E.I (.l (.s .a)) (.p (.f .a) (.p (.s .a) (.c (.p (.e0 (.f .a)) .b) Dw))) Dm0))))
def Dn:E:=let es:=E.a.f;let d:=E.f es;let h:=E.s es;let o:=E.a.s;let i:=E.b.f;let g:=E.b.s;.Zl (.c (d.p i) Dl) λ w1 lp=>let d:=w1 d;let h:=w1 h;let o:=w1 o;let i:=w1 i;let g:=w1 g;let j:=E.f lp;let q:=E.get ke lp.s;.Zl (M1 (d.p j) d.e0 λ ec x=>.Zf (.c (ec.p x) Dj)) λ t v=>let d:=t d;let h:=t h;let o:=t o;let i:=t i;let g:=t g;let j:=t j;let q:=t q;.Zl v.f1 λ n r0C=>let d:=n d;let h:=n h;let o:=n o;let i:=n i;let g:=n g;let j:=n j;let q:=n q;let v:=n v;let r0U:=E.S (.lt r0C d.e0) o r0C;.Zl (M1 (.p (d.p j) r0U) d.e1 λ w r=>let e:=w.f.f;let cc:=w.f.s;let rv:=w.s;.Zf (.Zb (r.get cc) (.pb e.e0 e.e2 r rv))) λ u rT=>let d:=u d;let h:=u h;let i:=u i;let g:=u g;let j:=u j;let q:=u q;let v:=u v;let y:=E.c (d.p rT) D4;let cCM:=E.c (.p d.e1 (.p j rT)) D3;let z:=E.c (.p d.e0 (.p y v)) Dv;.Zl (.S q ke (.l (M1 (.p (d.p cCM) (.p y z)) d.e0 λ w pV=>let ec:=w.f;let rd:=w.s;let e:=ec.f;let rm:=rd.f;let d1:=rd.s;let inR:=E.Zb (.get pV rm) (.Zn (.get pV d1));let pM:=E.c (.p e.e0 (.p d1 (.c (.p e.e0 pV) Dw))) Du;.Zf (.Zb inR (.Zb (.c (.p (.p e.e0 e.e3) pM) Dt) (.c (ec.p pV) Dm)))))) λ w5 wy=>let d:=w5 d;let h:=w5 h;let i:=w5 i;let g:=w5 g;let nU:=E.e0 d;let meU:=E.ap h.s2.l (.S (wy.eq k2) ke k1);.S wy.Zn (.p k0 (.p (.pad nU (.ap h.s1.l i.l)) (.p (.pad nU meU) (.p (.c (.p nU (.p h.s3 g)) D3) (.p (.k (.m nU nU)) (.p (.c (.p d.e1 (.p h.s5 i)) D3) (.p h.s6 h.s7))))))) (d.c Da)
def Do1:E:=.S (.get .b (.f (.s .a))) ke (.ew (.f (.f .a)) (.s (.f .a)) .b (.s (.s .a)))
def Do0:E:=let c0:=E.f (E.f E.a.f);let es:=E.f c0;let h:=E.f es;let n:=E.s es;let vU:=E.s c0;let cv:=E.s (E.f E.a.f);let cM:=E.f cv;let vcM:=E.s cv;let q:=E.s E.a.f;let cuM:=E.a.s;let r:=E.b;let e:=E.e0 h;let j:=E.S (.lt q e) vU q;let vTr:=M1 (.p (.p n.s3 vcM) j) e λ g x=>.Zf (.Zo (x.eq g.s) (.Zb (x.get g.f.f) (.Zn (x.get g.f.s))));let t:=E.Zm e (.p (.p e n.s6) (.p j r)) e λ g x=>let nv:=g.f;let va:=g.s;.S (x.eq va.f) (.Zg nv.f x nv.s) (.pad nv.f va.s);let u:=E.Zm (.m e e.f5) (.p (.p e n.s7) (.p j cuM)) e λ dt iU=>E.Zm dt.f.f.f5 (dt.p iU) dt.f.f λ g jU=>let d:=g.f;let i':=g.s;let ne:=d.f;let vc:=d.s;let n2:=ne.f;let ew2:=ne.s;let v:=vc.f;let w:=vc.s;let o:=E.f5 n2;let y:=E.map o (ne.p (w.p jU)) n2 Do1;let z:=E.map o (ne.p (w.p i')) n2 Do1;.S (i'.eq jU) (.S (i'.eq v) (.S (.eq jU v) (.Zg o (.ap (i'.m n2) jU) ew2) (o.pad z)) (o.pad y)) o.k;.S r.Zn (.p k0 (.p (.pad e (.ap n.s1.l cM.l)) (.p (.pad e n.s2.l) (.p vTr (.p (.k (.m e e)) (.p (.c (.p h.e1 (.p n.s5 cM)) D3) (.p t u))))))) (h.c Da)
def Do:E:=let k:=E.a.f;let d:=E.f k;let g:=E.b.f;let e:=E.b.s;.Zl e.f1 λ h _=>let d:=h d;let g:=h g;let e:=h e;.Zl (M1 (.p (d.p g) e) d.e0 λ j u=>.Zf (.Zb (u.get j.s) (.c (.p j.f u) Dm))) λ m i=>.Zl i.l λ _ _=>Do0
def Dp0:E:=let d:=E.c .a .a;let g:=E.c .a .b;let h:=E.b;.S (.lt h d.e0) g (.Zl (.c (.p (d.p g.s5) h) Di) λ n i=>let d:=n d;let g:=n g;let h:=n h;.Zl (.c (d.p i) D4) λ m k=>let d:=m d;let g:=m g;let h:=m h;let i:=m i;let e:=E.l i;let f:=E.l k;let j:=E.p (.p (d.p g) h) (.p i k);.S (.lt f (.ap e e)) (.S (.eq f (.ap e e)) (j.c Do) (j.c Dn)) (d.c Da))
def Dp:E:=.S (ke.get (.s0 .b)) (.c (.p .id (.f1 (.c (.p .a (.s5 .b)) D4))) Dp0) .b
def Dq0:E:=let d:=E.a.f;let c:=E.a.s;.S (.get .b c.f) ke (.Zg d .b c.s)
def Dq2:E:=let d:=E.a.f;let g:=E.a.s;let c:=E.f d;let e:=E.s d;.S (.get .b e.f) ke (.Zg c.f5 (.ap (g.m c) .b) e.s)
def Dq1:E:=.S (.get .b (.f (.s .a))) ke (E.map (.f5 (.f .a)) (.p .a .b) (.f .a) Dq2)
def Dq:E:=let c:=E.a.e0;let d:=E.b;let f:=E.s3 d;let h:=E.s6 d;let i:=E.s7 d;let j:=E.map c (.p c (.p f h)) c Dq0;let k:=E.map (.m c c.f5) (.p c (.p f i)) c Dq1;let e:=E.p c (.q (P [true] (P [] (P [] (P [] (P [] []))))));let g:=E.p c (.p ke (.p f.l (.p d.s1.l (.p d.s2.l (.p j k)))));.S (ke.get d.s0) g e
def Dr:E:=.Zl (.hd .id) λ b a=>let s0:=E.c (b .id) Dc;let s1:=E.I a s0 Df;let s2:=E.I a s1 Dh;let s3:=E.I a s2 Dp;.c s3 Dq
def compileInputB:B->B:=Dr.R
theorem compileInputB_cpt:CPTs compileInputB:=Dr.fast

lemma uP (a b:B):U (P a b)=(a,b):=unpairB_pairB a b
lemma bS0 (f:B->B) (c e n:B):boundedMap f c e n=(List.range n.length).flatMap (λ i=>takeN c (f (P e (un i)))):=boundedMap_spec f c e n
lemma pL (a b:B):(P a b).length=2*a.length+b.length+1:=q7 a b
abbrev D:=@decide
lemma dD0 {p q:Prop} {dp:Decidable p} {dq:Decidable q}:(@D p dp=@D q dq)↔(p↔q):=by cases dp<;>cases dq<;>simp_all
alias uL:=un_length
alias fA:=flagAnd_spec
alias fO:=flagOr_spec
alias fN:=flagNot_spec
alias fE:=flagEq_spec
alias fL:=flagLt_spec
alias fX:=flagXor_spec
alias bF:=Bool.false_eq_true
alias bA:=bitAt_spec
abbrev mF0:=@Finset.mem_filter
abbrev mSS:=@Finset.mem_singleton_self
abbrev mS0:=@Finset.mem_singleton
abbrev mIM:=@Finset.mem_insert_of_mem
abbrev mIS:=@Finset.mem_insert_self
abbrev fS0:=@Finset.filter_subset
abbrev mI0:=@mem_insert
abbrev mD0:=@mem_sdiff
alias dT0:=decide_eq_true_eq
alias dF0:=decide_eq_false_iff_not
alias eI0:=Bool.eq_iff_iff
alias aT0:=Bool.and_eq_true
alias oT0:=Bool.or_eq_true
alias oF0:=Bool.or_eq_false_iff
alias nT0:=Bool.not_eq_true'
alias eF0:=Bool.eq_false_iff
alias fI0:=Fin.ext_iff
alias fNL:=Fin.ne_of_lt
abbrev rA0:=@replicate_add
abbrev rC0:=@replicate_succ
abbrev lR0:=@length_replicate
abbrev cN0:=@cons_ne_nil
abbrev iS0:=@Function.iterate_succ_apply'
abbrev tL0:=@take_of_length_le
abbrev fC0:=@flatMap_cons
abbrev lM0:=@length_map
abbrev mCL:=@List.map_congr_left
abbrev cSA:=@card_sdiff_add_card_eq_card
abbrev nDI:=@not_disjoint_iff
abbrev sS0:=@sdiff_subset
abbrev mBU:=@mem_biUnion
abbrev mER:=@mem_erase
abbrev mUV:=@mem_univ
abbrev cP0:=@card_pos
abbrev cPR:=@card_pair
abbrev cA0:=@congrArg
alias dTr:=decide_true
abbrev eSC:=@eq_of_subset_of_card_le
alias iSI:=insert_subset_iff
alias sSI:=singleton_subset_iff
alias gFR:=getElem_finRange
alias gC0:=getElem_cons_zero
abbrev mGT:=@mem_iff_get
alias nFR:=nodup_finRange
abbrev eGE:=@ext_getElem
alias tLN:=take_length
abbrev gDG:=@getD_eq_getElem
abbrev mMR:=@Nat.mul_le_mul_right
alias nSM:=Nat.succ_mul
abbrev nZL:=@Nat.zero_le
abbrev nOL:=@ne_of_lt
abbrev oDT:=@of_decide_eq_true
abbrev dET:=@decide_eq_true
abbrev dEF:=@decide_eq_false
abbrev RS:=@RedState
abbrev uS:=@unsatState
abbrev p1S:=@phase1Step
abbrev p2S:=@phase2Step
abbrev lP:=@leafPeelStep
abbrev pS_:=@peelStep
abbrev tR:=@treeRootOK
abbrev rS_:=@reachStep
abbrev hM0:=@histM
abbrev o0:=@ok0
abbrev iS:=@initState
abbrev pC:=@packCompiled
lemma mD1 {α} [DecidableEq α] {a:α} {s t:Finset α} (h:a∈s \ t):a∈s/\a∉t:=mD0.mp h
lemma mF1 {α} {p:α->Prop} [DecidablePred p] {a:α} {s:Finset α} (h:a∈s.filter p):a∈s/\p a:=mF0.mp h
abbrev m1 {α} [DecidableEq α] {a b:α}:a∈({a,b}:Finset α):=mIS a {b}
abbrev m2 {α} [DecidableEq α] {a b:α}:b∈({a,b}:Finset α):=mIM (mSS b)
abbrev LP (n:ℕ):=List (FN n)
abbrev LN (n:ℕ):=List (FN n×FN n)
abbrev P3 {n} (p:LP n):GN n:=p.toFinset.filter (λ R=>#R=3)
abbrev eV {n} (S:FN n):B:=(fr n).map (λ x=>D (x∈S))
abbrev eF {n} (G:GN n):B:=(fr n).flatMap (λ i=>(fr n).map (λ j=>D (i<j/\({i,j}:FN n)∈G)))
lemma uAd (a b:ℕ):un a++un b=un (a+b):=by simp only[un,<-rA0]
lemma uS1 (a:ℕ):un a++[true]=un (a+1):=by simp[un,List.replicate_succ']
lemma uS2 (a:ℕ):un a++[true,true]=un (a+2):=by simp[un,rA0]
lemma uM2 (m w:ℕ):un m++sel (flag (D (w=2))) [] [true]=un (if w=2 then m+1 else m):=by by_cases h:w=2<;>simp[h,flag,sel,un,List.replicate_succ']
lemma uSw (a b c d:ℕ):mulU (un a) (un b)++mulU (un c) (un d)=un (a*b+c*d):=by simp[mulU,un]
lemma mU_ (a b:ℕ):mulU (un a) (un b)=un (a*b):=by simp[mulU,un]
lemma fN0 (k:ℕ):flagNot (un k)=flag (D (k=0)):=by cases k<;>simp[un,flagNot,sel,flag]
lemma sFl (x y:B):sel (flag false) x y=x:=rfl
lemma oT {P Q:Prop} [Decidable P] [Decidable Q] (h:P\/Q):(D P||D Q)=true:=by rw[oT0,dT0,dT0];exact h
lemma oF {P Q:Prop} [Decidable P] [Decidable Q] (h:¬(P\/Q)):(D P||D Q)=false:=by rw[oF0,dF0,dF0];exact not_or.mp h
abbrev q1_ (z:B):=(E.s1 .id).R z
abbrev q2_ (z:B):=(E.s2 .id).R z
abbrev q3_ (z:B):=(E.s3 .id).R z
abbrev q4_ (z:B):=(E.s4 .id).R z
abbrev q5_ (z:B):=(E.s5 .id).R z
abbrev q6_ (z:B):=(E.s6 .id).R z
abbrev q7_ (z:B):=(E.s7 .id).R z
@[local simp] lemma _uP (a b):U (P a b)=(a,b):=uP a b
@[local simp] lemma _uL (n):(un n).length=n:=uL n
@[local simp] lemma _ea (z):E.a.R z=(U z).1:=rfl
@[local simp] lemma _eb (z):E.b.R z=(U z).2:=rfl
@[local simp] lemma _e0 (e:E) (z):(E.e0 e).R z=(U (e.R z)).1:=rfl
@[local simp] lemma _e1 (e:E) (z):(E.e1 e).R z=(U (U (e.R z)).2).1:=rfl
@[local simp] lemma _e2 (e:E) (z):(E.e2 e).R z=(U (U (U (e.R z)).2).2).1:=rfl
@[local simp] lemma _e3 (e:E) (z):(E.e3 e).R z=(U (U (U (e.R z)).2).2).2:=rfl
@[local simp] lemma _fA (a b):flagAnd (flag a) (flag b)=flag (a&&b):=fA a b
@[local simp] lemma _fO (a b):flagOr (flag a) (flag b)=flag (a||b):=fO a b
@[local simp] lemma _fN (a):flagNot (flag a)=flag (!a):=fN a
@[local simp] lemma _fE (a b):flagEq a b=flag (D (a.length=b.length)):=fE a b
@[local simp] lemma _fL (a b):flagLt a b=flag (D (a.length<b.length)):=fL a b
@[local simp] lemma _fX (a b):flagXor (flag a) (flag b)=flag (xor a b):=fX a b
@[local simp] lemma _fB (b):flagToBit (flag b)=[b]:=wa b
@[simp] lemma eN0 (a:E) (z:B):a.Zn.R z=flagNot (a.R z):=rfl
@[simp] lemma r1 (a b:E) (z:B):(a.Zo b).R z=flagOr (a.R z) (b.R z):=rfl
@[simp] lemma r2 (a b:E) (z:B):(a.Zb b).R z=flagAnd (a.R z) (b.R z):=rfl
@[simp] lemma r3 (a b:E) (z:B):(a.lt b).R z=flagLt (a.R z) (b.R z):=rfl
@[simp] lemma r4 (a b:E) (z:B):(a.eq b).R z=flagEq (a.R z) (b.R z):=rfl
@[simp] lemma r5 (a b:E) (z:B):(a.le b).R z=flagNot (flagLt (b.R z) (a.R z)):=rfl
@[simp] lemma r6 (a b:E) (z:B):(a.Zx b).R z=flagXor (a.R z) (b.R z):=rfl
@[simp] lemma r7 (a:E) (z:B):a.Zf.R z=flagToBit (a.R z):=rfl
@[simp] lemma r8 (w x:E) (z:B):(w.pad x).R z=padW (w.R z) (x.R z):=rfl
@[simp] lemma r9 (s c b:E) (z:B):(E.any s c b).R z=flagAny b.R (s.R z) (c.R z):=rfl
@[simp] lemma ra (v:E) (f:(E->E)->E->E) (z:B):(E.Zl v f).R z=(f (E.c .a) .b).R (P z (v.R z)):=rfl
@[simp] lemma rb (c s n:E) (f:E->E->E) (z:B):(E.Zm c s n f).R z=boundedMap (f .a .b).R (c.R z) (s.R z) (n.R z):=rfl
@[simp] lemma rc (s n:E) (f:E->E->E) (z:B):(E.Za s n f).R z=flagAny (f .a .b).R (s.R z) (n.R z):=rfl
@[simp] lemma rd (n a:E) (f:E->E->E) (z:B):(E.Zi n a f).R z=(λ w=>P (U w).1 (takeN (U w).2 ((f .a .b).R w)))^[(n.R z).length] (a.R z):=rfl
lemma re {c a b:E} {z:B} (h:c.R z≠[]):(E.S c a b).R z=b.R z:=by simp[E.R,sel,h]
lemma rf {c a b:E} {z:B} (h:c.R z=[]):(E.S c a b).R z=a.R z:=by simp[E.R,sel,h]
@[simp] lemma rg (a:E) (z:B):(E.f5 a).R z=un (5*(a.R z).length*(a.R z).length):=by simp only[E.f5,E.R,mulU,un,<-rA0];congr 1;ring
lemma rh (a b d e:E) (z:B):(E.ew a b d e).R z=fT (takeN (un (5*(a.R z).length*(a.R z).length)) (dropN' (mulU (mulU (d.R z) (a.R z)++e.R z) (un (5*(a.R z).length*(a.R z).length))) (b.R z))):=by simp[E.ew,E.Zu,E.Zg,E.R]
lemma ra1 {v:E} {f:(E->E)->E->E} {z w:B} (hw:v.R z=w):(E.Zl v f).R z=(f (E.c .a) .b).R (P z w):=by rw[ra,hw]
@[simp] lemma j0 (x:E) (z:B):(E.s0 (.s x)).R z=(E.s0 .id).R (U (x.R z)).2:=rfl
@[simp] lemma j1 (x:E) (z:B):(E.s1 (.s x)).R z=q1_ (U (x.R z)).2:=rfl
@[simp] lemma j2 (x:E) (z:B):(E.s2 (.s x)).R z=q2_ (U (x.R z)).2:=rfl
@[simp] lemma j3 (x:E) (z:B):(E.s3 (.s x)).R z=q3_ (U (x.R z)).2:=rfl
@[simp] lemma j4 (x:E) (z:B):(E.s4 (.s x)).R z=q4_ (U (x.R z)).2:=rfl
@[simp] lemma j5 (x:E) (z:B):(E.s5 (.s x)).R z=q5_ (U (x.R z)).2:=rfl
@[simp] lemma j6 (x:E) (z:B):(E.s6 (.s x)).R z=q6_ (U (x.R z)).2:=rfl
@[simp] lemma j7 (x:E) (z:B):(E.s7 (.s x)).R z=q7_ (U (x.R z)).2:=rfl
@[simp] lemma j0c (a b:E) (z:B):(E.s0 (.c a b)).R z=(E.s0 b).R (a.R z):=rfl
@[simp] lemma j1c (a b:E) (z:B):(E.s1 (.c a b)).R z=(E.s1 b).R (a.R z):=rfl
@[simp] lemma j2c (a b:E) (z:B):(E.s2 (.c a b)).R z=(E.s2 b).R (a.R z):=rfl
@[simp] lemma j3c (a b:E) (z:B):(E.s3 (.c a b)).R z=(E.s3 b).R (a.R z):=rfl
@[simp] lemma j4c (a b:E) (z:B):(E.s4 (.c a b)).R z=(E.s4 b).R (a.R z):=rfl
@[simp] lemma j5c (a b:E) (z:B):(E.s5 (.c a b)).R z=(E.s5 b).R (a.R z):=rfl
@[simp] lemma j6c (a b:E) (z:B):(E.s6 (.c a b)).R z=(E.s6 b).R (a.R z):=rfl
@[simp] lemma j7c (a b:E) (z:B):(E.s7 (.c a b)).R z=(E.s7 b).R (a.R z):=rfl
@[simp] lemma ri (z:B):E.id.R z=z:=rfl
@[simp] lemma j0b (a b:B):(E.s0 .b).R (P a b)=(E.s0 .id).R b:=by simp[E.s0,E.R]
@[simp] lemma j1b (a b:B):(E.s1 .b).R (P a b)=q1_ b:=by simp[q1_,E.s1,E.R]
@[simp] lemma j2b (a b:B):(E.s2 .b).R (P a b)=q2_ b:=by simp[q2_,E.s2,E.R]
@[simp] lemma j3b (a b:B):(E.s3 .b).R (P a b)=q3_ b:=by simp[q3_,E.s3,E.R]
@[simp] lemma j4b (a b:B):(E.s4 .b).R (P a b)=q4_ b:=by simp[q4_,E.s4,E.R]
@[simp] lemma j5b (a b:B):(E.s5 .b).R (P a b)=q5_ b:=by simp[q5_,E.s5,E.R]
@[simp] lemma j6b (a b:B):(E.s6 .b).R (P a b)=q6_ b:=by simp[q6_,E.s6,E.R]
@[simp] lemma j7b (a b:B):(E.s7 .b).R (P a b)=q7_ b:=by simp[q7_,E.s7,E.R]
lemma fM (n:ℕ) (f:ℕ->B) (g:Fin n->B) (h:∀ i (a:i<n),f i=g ⟨i,a⟩):(List.range n).flatMap f=(fr n).flatMap g:=by have b:List.range n=(fr n).map Fin.val:=by{apply eGE<;>simp};rw[b,flatMap_map];exact flatMap_congr (λ i _=>h i.1 i.isLt)
lemma fP (n:ℕ) (f:ℕ->B) (g:Fin n->Bool) (h:∀ i (b:i<n),f i=[g ⟨i,b⟩]):(List.range n).flatMap f=(fr n).map g:=by rw[fM n f (λ i=>[g i]) h];induction (fr n) with| nil=>rfl| cons a l ih=>simp[fC0,ih]
abbrev pU:=padU
abbrev fB:=wa
def gS (w i a:B):B:=takeN w (dropN' (mulU i w) a)
def bK {n} (R:FN n):B:=eV R
def rI (n:ℕ) (p_:LP n) (g_:LN n):B:=
 (un n++[false])++(un p_.length++[false])++p_.flatMap bK++(un g_.length++[false])++g_.flatMap (λ z=>bK z.1++bK z.2)
def pE {n} (p_:LP n) (g_:LN n):B:=
 P (un n) (P (un p_.length) (P (p_.flatMap bK) ((fr n).flatMap (λ i=>(fr n).map (λ j=>o0 g_ {i,j})))))
def pD {n} (p_:LP n) (r:Fin p_.length):Bool:=D ((p_.get r).card=3/\∀ r':Fin p_.length,r'<r->p_.get r'≠p_.get r)
def pH {n} (p_:LP n) (H:GN n):B:=(fr p_.length).map (λ r=>pD p_ r&&D (p_.get r∈H))
def sL (n p:ℕ):ℕ:=2*1+(2*n+(2*n+(2*n+(2*(n*n)+(2*p+(2*(n*n)+(n*(n*(5*n*n)))+1)+1)+1)+1)+1)+1)+1
@[simp] lemma pn {n} {a:LP n} {b:LN n}:(U (pE a b)).1=un n:=by simp[pE]
@[simp] lemma pp {n} {a:LP n} {b:LN n}:(U (U (pE a b)).2).1=un a.length:=by simp[pE]
@[simp] lemma pq {n} {a:LP n} {b:LN n}:(U (U (U (pE a b)).2).2).1=a.flatMap bK:=by simp[pE]
@[simp] lemma pk {n} {b:LP n} {a:LN n}:(U (U (U (pE b a)).2).2).2=(fr n).flatMap (λ i=>(fr n).map (λ j=>o0 a {i,j})):=by simp[pE]
lemma fe (l:B):fT l=un (l.count true):=by unfold fT un;induction l with| nil=>rfl| cons b l ih=>cases b<;>simp[List.count_cons_self,rC0,ih]
lemma fp (c x:ℕ) (h:x<=c):fT (pU c x)=un x:=by rw[fe];simp[pU,padU,un,List.count_append,List.count_replicate]
lemma ha (c x:ℕ) (h:x<=c):(pU c x).length=c:=padU_length h
lemma hb (c x:ℕ) (h:x<=c):padW (un c) (un x)=pU c x:=by unfold padW pU padU un blank;rw[q12,List.map_replicate];simp only[lR0];rw[take_append,tL0 (by simp[h]),lR0,take_replicate,Nat.min_eq_left (by omega)]
lemma hc (w x:B):(padW w x).length=w.length:=by unfold padW blank;rw[q12,length_take,length_append,lM0];omega
lemma ff (n:ℕ) (P:Fin n->Bool):fT ((fr n).map P)=un (univ.filter (λ i:Fin n=>P i=true)).card:=by rw[fe];congr 1;rw[count_eq_length_filter,filter_map,lM0];have a:((fr n).filter (λ i=>P i)).Nodup:=(nFR n).filter _;rw[show (λ x=>x==true)∘P=(λ i=>P i) by funext i;simp,<-toFinset_card_of_nodup a];congr 1;ext i;simp
lemma ffm {n} (S:FN n):fT (eV S)=un #S:=by rw[ff];apply cA0 un;apply cA0 Finset.card;ext x;simp
lemma f5e (n:ℕ):(E.f5 (.q (un n))).R []=un (5*n*n):=by simp only[E.f5,E.R,mulU,un,lR0,<-rA0];congr 1;ring
lemma fl {α:Type*} (l:List α) (f:α->B) (w:ℕ) (h:∀ a∈l,(f a).length=w):(l.flatMap f).length=l.length*w:=by
 induction l with| nil=>simp| cons a l ih=>simp[fC0,h a mem_cons_self,ih (λ b hb=>h b (mem_cons_of_mem a hb)),nSM,Nat.add_comm]
lemma hd0 (l:B):hd (iB l)=un (match l.findIdx? id with| some i=>i| none=>l.length):=by
 unfold iB;induction l with| nil=>rfl| cons b l ih=>
  cases b with| true=>simp[hd,un,findIdx?_cons]| false=>simp only[List.map_cons,findIdx?_cons,id_eq,bF,↓reduceIte];change true::hd (l.map (!·))=_;rw[ih];cases l.findIdx? id<;>simp[un,rC0]
lemma hd1 {n} (P:Fin n->Bool):hd (iB ((fr n).map P))=match (fr n).find? P with| some i=>un i.1| none=>un n:=by
 have e:∀ (l:List (Fin n)) (o:ℕ),(∀ (j:ℕ) (hj:j<l.length),(l[j]'hj).val=o+j)->
  hd (iB (l.map P))=match l.find? P with| some i=>un (i.1-o)| none=>un l.length:=by
  intro l;induction l with| nil=>intro _ _;rfl| cons a l ih=>
   intro o ho;have b:a.1=o:=by have h0:=ho 0 (by simp);simpa using h0
   cases d:P a with
  | true=>simp[iB,hd,d,b,un]
  | false=>
   have f:hd (iB ((a::l).map P))=true::hd (iB (l.map P)):=by{simp[iB,d,hd]};rw[f,ih (o+1) (λ j hj=>by have:=ho (j+1) (by simp[hj]);simp only[getElem_cons_succ] at this;omega)];simp only[find?_cons,d,length_cons];cases g:l.find? P with
   | none=>simp[un,rC0]
   | some x=>
    rcases mem_iff_getElem.mp (mem_of_find?_eq_some g) with ⟨j,hj,rfl⟩;have hjv:(l[j]'hj).val=o+1+j:=by have:=ho (j+1) (by simp[hj]);simp only[getElem_cons_succ] at this;omega
    simp only[un,<-rC0];congr 1;omega
 have h0:=e (fr n) 0 (λ _ _=>by simp);simpa[Nat.sub_zero] using h0
lemma h6 {N w:ℕ} (f:Fin N->B) (h:∀ i,(f i).length=w) (i:Fin N):gS (un w) (un i.1) ((fr N).flatMap f)=f i:=by
 unfold gS;rw[q12,q40];have d:(mulU (un i.1) (un w)).length=i.1*w:=by{simp[mulU,un]};rw[d,uL];have e:∀ (l:List (Fin N)) (k:ℕ) (hk:k<l.length),((l.flatMap f).drop (k*w)).take w=f (l[k]'hk):=by
  intro l;induction l with| nil=>intro _ h;simp at h| cons a l ih=>
   intro k hk;simp only[fC0];cases k with| zero=>simp only[Nat.zero_mul,drop_zero,gC0];rw[take_append_of_le_length (le_of_eq (h a).symm),tL0 (le_of_eq (h a))]| succ k'=>have b:(k'+1)*w=w+k'*w:=by{rw[nSM,Nat.add_comm]};rw[b,drop_append,drop_of_length_le (by rw[h a];exact Nat.le_add_right _ _),nil_append,h a,Nat.add_sub_cancel_left];exact ih k' (by simp at hk;omega)
 simpa using e (fr N) i.1 (by simp[i.isLt])
lemma h7 (w k:ℕ) (a:B) (h:k*w+w<=a.length):(gS (un w) (un k) a).length=w:=by unfold gS;rw[q12,q40];have b:(mulU (un k) (un w)).length=k*w:=by{simp[mulU,un]};rw[b,uL,length_take,length_drop];omega
lemma h5 {n w:ℕ} (g:Fin n->Fin n->B) (h:∀ a b,(g a b).length=w) (i j:Fin n):gS (un w) (un (i.1*n+j.1)) ((fr n).flatMap (λ a=>(fr n).flatMap (λ b=>g a b)))=g i j:=by
 have d:∀ a:Fin n,((fr n).flatMap (λ b=>g a b)).length=n*w:=λ a=>by simpa using fl (fr n) (g a) w (λ b _=>h a b)
 have e:=h6 (λ a=>(fr n).flatMap (λ b=>g a b)) d i;have h2:=h6 (g i) (h i) j;rw[<-h2,<-e];unfold gS;simp only[q12,q40,mulU,un,lR0];have f:(i.1*n+j.1)*w=i.1*(n*w)+j.1*w:=by{ring};have hl:j.1*w+w<=n*w:=by
  calc j.1*w+w=(j.1+1)*w:=by{ring}
   _<=n*w:=mMR w j.isLt
 rw[f,<-drop_drop,List.drop_take,List.take_take,Nat.min_eq_left (by omega)]
lemma h4 {n} (ew:B) (i j:Fin n):gS (un (5*n*n)) (mulU (un i.1) (un n)++un j.1) ew=gS (un (5*n*n)) (un (i.1*n+j.1)) ew:=by unfold gS;rw[q12,q12,q40,q40];have a:(mulU (mulU (un i.1) (un n)++un j.1) (un (5*n*n))).length=(i.1*n+j.1)*(5*n*n):=by{simp[mulU,un]};have h2:(mulU (un (i.1*n+j.1)) (un (5*n*n))).length=(i.1*n+j.1)*(5*n*n):=by{simp[mulU,un]};rw[a,h2]
lemma bb {f:B->B} (e:B) (k:ℕ) (Q_:Fin k->Bool) (a:∀ i:Fin k,f (P e (un i.1))=[Q_ i]):boundedMap f [true] e (un k)=(fr k).map Q_:=by rw[bS0,uL];exact fP k (λ i=>takeN [true] (f (P e (un i)))) Q_ (λ i hi=>by rw[a ⟨i,hi⟩,q12];rfl)
lemma bs {f:B->B} (w:ℕ) (e:B) (k:ℕ) (g:Fin k->B) (a:∀ i:Fin k,f (P e (un i.1))=g i) (b:∀ i,(g i).length=w):boundedMap f (un w) e (un k)=(fr k).flatMap g:=by rw[bS0,uL];exact fM k (λ i=>takeN (un w) (f (P e (un i)))) g (λ i hi=>by rw[a ⟨i,hi⟩,q12,uL,tL0 (le_of_eq (b ⟨i,hi⟩))])
lemma bm0 {f:B->B} (n:ℕ) (e:B) (Q_:Fin n->Fin n->Bool) (hf:∀ i:Fin n,f (P e (un i.1))=(fr n).map (Q_ i)):boundedMap f (un n) e (un n)=(fr n).flatMap (λ i=>(fr n).map (Q_ i)):=bs n e n _ hf (λ _=>by simp)
lemma hy {f:B->B} (e:B) (k:ℕ) (Q_:Fin k->Bool) (l:∀ i:Fin k,f (P e (un i.1))=flag (Q_ i)):flagAny f e (un k)=flag (D (∃ i:Fin k,Q_ i=true)):=by
 unfold flagAny;rw[bS0,uL];by_cases b:∃ i:Fin k,Q_ i=true
 . have d:(List.range k).flatMap (λ i=>takeN [true] (f (P e (un i))))≠[]:=by
    rcases b with ⟨i,a⟩;intro h;have m:true∈(List.range k).flatMap (λ j=>takeN [true] (f (P e (un j)))):=mem_flatMap.mpr ⟨i.1,List.mem_range.mpr i.isLt,by rw[l i,a,flag,q12];simp⟩;rw[h] at m;simp at m
   simp[b,flagNot,sel,d,flag]
 . have n:(List.range k).flatMap (λ i=>takeN [true] (f (P e (un i))))=[]:=flatMap_eq_nil_iff.mpr λ i a=>by
    have g:Q_ ⟨i,List.mem_range.mp a⟩=false:=eF0.mpr (λ h=>b ⟨⟨i,List.mem_range.mp a⟩,h⟩);rw[l ⟨i,List.mem_range.mp a⟩,g,flag,q12];rfl
   simp[b,n,flagNot,sel,flag]
@[local simp] lemma bN {k:ℕ} (P:Fin k->Bool) (i:Fin k):bitAt (un i.1) ((fr k).map P)=flag (P i):=by rw[bA,uL,gDG _ _ (by simp[i.isLt])];simp
@[local simp] lemma bM {n} (P:Fin n->Fin n->Bool) (i j:Fin n):bitAt (mulU (un i.1) (un n)++un j.1) ((fr n).flatMap (λ a=>(fr n).map (P a)))=flag (P i j):=by rw[bA];have h:(mulU (un i.1) (un n)++un j.1).length=i.1*n+j.1:=by{simp[mulU,un]};rw[h,wg P i j]
lemma hhd (k:ℕ) (t:B):hd (un k++([false]++t))=un k:=by
 induction k with| zero=>rfl| succ k ih=>simp only[un,rC0,cons_append,hd];exact cA0 (true::·) ih
lemma dhd (k:ℕ) (t:B):dropN (un k++([false]++t))=t:=by
 induction k with| zero=>rfl| succ k ih=>simp only[un,rC0,cons_append,dropN];exact ih
@[local simp] lemma pbt {n} (a:LP n) (r:Fin a.length) (i:Fin n):bitAt (mulU (un r.1) (un n)++un i.1) (a.flatMap bK)=flag (D (i∈a.get r)):=by
 rw[bA];have e:(mulU (un r.1) (un n)++un i.1).length=r.1*n+i.1:=by{simp[mulU,un]};rw[e];have f:∀ (l:LP n) (k:ℕ) (hk:k<l.length),(l.flatMap bK).getD (k*n+i.1) false=D (i∈l[k]'hk):=by
  intro l;induction l with| nil=>intro _ h;simp at h| cons R l ih=>
   intro k hk;simp only[fC0];cases k with| zero=>have d:i.1<(bK R).length:=by{simp[bK,i.isLt]};simp only[Nat.zero_mul,Nat.zero_add,gC0];rw[getD_append _ _ _ _ d,gDG _ _ d];simp[bK]| succ k'=>have b:(bK R).length<=(k'+1)*n+i.1:=by{simp[bK,nSM];omega};rw[getD_append_right _ _ _ _ b];simp only[bK,lM0,length_finRange];rw[show (k'+1)*n+i.1-n=k'*n+i.1 by rw[nSM];omega];exact ih k' (by simp at hk;omega)
 simpa using cA0 flag (f a r.1 r.isLt)
lemma pun {n} (a:LP n) (r:Fin a.length):fT (gS (un n) (un r.1) (a.flatMap bK))=un (a.get r).card:=by have b:a.flatMap bK=(fr a.length).flatMap (λ i=>bK (a.get i)):=by{have d:a=(fr a.length).map (λ i=>a.get i):=by{apply eGE<;>simp};conv_lhs=>rw[d,flatMap_map]};rw[b,h6 (λ i=>bK (a.get i)) (λ _=>by simp[bK]) r,bK,ff];congr 1;simp
lemma nBt {n} (b:LN n) (q:Fin b.length) (i:Fin n) (s:Bool):bitAt (mulU (un q.1) (un n++un n)++(if s then un n else [])++un i.1) (b.flatMap (λ z=>bK z.1++bK z.2))=flag (D (i∈if s then (b.get q).2 else (b.get q).1)):=by
 rw[bA];have g:(mulU (un q.1) (un n++un n)++(if s then un n else [])++un i.1).length=q.1*(n+n)+(if s then n else 0)+i.1:=by{cases s<;>simp[mulU,un]};rw[g];have j:∀ (l:LN n) (k:ℕ) (hk:k<l.length),(l.flatMap (λ z=>bK z.1++bK z.2)).getD (k*(n+n)+(if s then n else 0)+i.1) false=D (i∈if s then (l[k]'hk).2 else (l[k]'hk).1):=by
  intro l;induction l with| nil=>intro _ h;simp at h| cons z l ih=>
   intro k hk;simp only[fC0];cases k with
  | zero=>
   cases s with
   | false=>have d:i.1<(bK z.1).length:=by{simp[bK,i.isLt]};have a:i.1<(bK z.1++bK z.2).length:=by{simp[bK];omega};simp only[Nat.zero_mul,Nat.zero_add,bF,↓reduceIte,gC0];rw[getD_append _ _ _ _ a,getD_append _ _ _ _ d,gDG _ _ d];simp[bK]
   | true=>have d:i.1<(bK z.2).length:=by{simp[bK,i.isLt]};have a:n+i.1<(bK z.1++bK z.2).length:=by{simp[bK,i.isLt]};simp only[Nat.zero_mul,Nat.zero_add,↓reduceIte,gC0];rw[getD_append _ _ _ _ a,getD_append_right _ _ _ _ (by simp[bK]),show (bK z.1).length=n by simp[bK],Nat.add_sub_cancel_left,gDG _ _ d];simp[bK]
  | succ k'=>have f:(bK z.1++bK z.2).length=n+n:=by{simp[bK]};have e:n+n<=(k'+1)*(n+n)+(if s then n else 0)+i.1:=by{rw[nSM];omega};rw[getD_append_right _ _ _ _ (f.symm▸e),f,show (k'+1)*(n+n)+(if s then n else 0)+i.1-(n+n)=k'*(n+n)+(if s then n else 0)+i.1 by rw[nSM];omega];exact ih k' (by simp at hk;omega)
 simpa using cA0 flag (j b q.1 q.isLt)
@[local simp] lemma nAb {n} (a:LN n) (q:Fin a.length) (i:Fin n):bitAt (mulU (un q.1) (un n++un n)++un i.1) (a.flatMap (λ z=>bK z.1++bK z.2))=flag (D (i∈(a.get q).1)):=by simpa using nBt a q i false
@[local simp] lemma nBb {n} (a:LN n) (q:Fin a.length) (i:Fin n):bitAt (mulU (un q.1) (un n++un n)++un n++un i.1) (a.flatMap (λ z=>bK z.1++bK z.2))=flag (D (i∈(a.get q).2)):=by simpa using nBt a q i true
lemma h0 {n} (a:LP n) (H:GN n) (r:Fin a.length):(pH a H).getD r.1 false=(pD a r&&D (a.get r∈H)):=by unfold pH;rw[gDG _ _ (by simp[r.isLt])];simp
lemma h1u {n} (b:LP n) (H:GN n) (f:H⊆P3 b) (R:FN n) (g:R∈H):∃! r:Fin b.length,pD b r=true/\b.get r=R:=by
 have e:=mF1 (f g);rcases mGT.mp (mem_toFinset.mp e.1) with ⟨r1,d⟩;classical
 let S:Finset (Fin b.length):=univ.filter (λ r=>b.get r=R)
 have a:S.Nonempty:=⟨r1,mF0.mpr ⟨mUV _,d⟩⟩;refine ⟨S.min' a,⟨?_,(mF1 (min'_mem S a)).2⟩,λ r ⟨hd,heq⟩=>?_⟩
 . unfold pD;rw[dT0];exact ⟨(mF1 (min'_mem S a)).2▸e.2,λ r' hlt h=>absurd hlt (not_lt_of_ge (min'_le S r' (mF0.mpr ⟨mUV _,h.trans (mF1 (min'_mem S a)).2⟩)))⟩
 . unfold pD at hd;rw[dT0] at hd;rcases lt_or_eq_of_le (min'_le S r (mF0.mpr ⟨mUV _,heq⟩)) with hlt|h
   . exact absurd ((mF1 (min'_mem S a)).2.trans heq.symm) (hd.2 _ hlt)
   . exact h.symm
lemma h2 {n} (a:LP n) (H:GN n) (p:FN n->Prop) [DecidablePred p]:(fr a.length).map (λ r=>(pH a H).getD r.1 false&&D (p (a.get r)))=pH a (H.filter p):=by apply eGE;simp[pH];intro i hi _;simp only[getElem_map,gFR,pH];have b:=h0 a H ⟨i,by simpa using hi⟩;simpa[pH,mF0,Bool.and_assoc] using cA0 (·&&D (p (a.get ⟨i,by simpa using hi⟩))) b
lemma h3 {n} (a:LP n) (H:GN n) (b:H⊆P3 a):fT (pH a H)=un #H:=by
 unfold pH;rw[ff];congr 1;refine card_bij (λ r _=>a.get r)
  (λ r hr=>by simp only[mF0,mUV,true_and,aT0,dT0] at hr;exact hr.2)
  (λ r1 h1 r2 h2 heq=>by
   simp only[mF0,mUV,true_and,aT0,dT0] at h1 h2;obtain ⟨_,_,d⟩:=h1u a H b _ h1.2;exact (d r1 ⟨h1.1,rfl⟩).trans (d r2 ⟨h2.1,heq.symm⟩).symm)
  (λ R hR=>by obtain ⟨r,⟨hd,e⟩,_⟩:=h1u a H b R hR;exact ⟨r,mF0.mpr ⟨mUV _,by rw[hd,e];simp[hR]⟩,e⟩)
lemma Km {n} (S:FN n) (u v:Fin n) (e:u<v) (d:S={u,v}):Ds.R (eV S)=P (un u.1) (un v.1):=by
 set m:=eV S;have f:(fr n).find? (λ x=>D (x∈S))=some u:=by{rw[find?_eq_some_iff_getElem];refine ⟨by simp[d],u.1,by simp[u.isLt],by simp,λ j hj=>?_⟩;simp only[gFR,d,mI0,mS0,nT0,dF0,not_or];exact ⟨λ h=>by have:=cA0 Fin.val h;dsimp at this;omega,λ h=>by have:=cA0 Fin.val h;dsimp at this;have:=e;omega⟩};have k:hd (iB m)=un u.1:=by{rw[hd1,f]};have g:un u.1++[true]=un (u.1+1):=by{simp[un,replicate_succ']};have i:(m.drop (u.1+1)).findIdx? id=some (v.1-(u.1+1)):=by
  rw[findIdx?_eq_some_iff_getElem];refine ⟨by simp[m];omega,?_,λ j hj=>?_⟩
  . simp only[m,getElem_drop,getElem_map,gFR,id_eq,dT0,d,mI0,mS0];right;exact Fin.ext (by dsimp;omega)
  . simp only[m,getElem_drop,getElem_map,gFR,id_eq,d,mI0,mS0];intro hc;rw[dT0] at hc;rcases hc with h|h<;>(have:=cA0 Fin.val h;dsimp at this;omega)
 unfold Ds;simp only[ra,E.R,E.a,E.b,E.f1,uP,k,g,q40,uL,hd0,i];congr 1;simp only[un,<-rA0];congr 1;omega
lemma Kn {n} (d:LN n) (S:FN n) (hc:#S=2):let okM:=(fr n).flatMap (λ i=>(fr n).map (λ j=>o0 d {i,j}));Dt.R (P (P (un n) okM) (eV S))=flag (o0 d S):=by obtain ⟨a,b,e,rfl⟩:=card_eq_two.mp hc;have k:∃ u v:Fin n,u<v/\({a,b}:FN n)={u,v}:=by{rcases lt_or_gt_of_ne e with h|h;exact ⟨a,b,h,rfl⟩;exact ⟨b,a,h,pair_comm _ _⟩};rcases k with ⟨u,v,f,g⟩;rw[g];unfold Dt;simp only[ra,E.R,E.a,E.b,uP,Km _ u v f rfl];exact bM (λ i j=>o0 d {i,j}) u v
lemma K0 {n} (Q_:Fin n->Fin n->Bool) (v:∀ i j,Q_ i j=true->i<j):let mat:=(fr n).flatMap (λ i=>(fr n).map (λ j=>Q_ i j));D0.R (P (un n) mat)=match (allPairs n).find? (λ p=>Q_ p.1 p.2) with| some (i,j)=>P (un i.1) (un j.1)| none=>P (un n) []:=by
 intro mat;unfold D0;simp only[ra,rb,E.R,E.a,E.b,E.f1,E.Zu,E.Zg,uP];have k:boundedMap (λ z=>flagToBit (flagNot (flagNot (fT (gS (U (U z).1).1 (U z).2 (U (U z).1).2)))))
  [true] (P (un n) mat) (un n)=(fr n).map (λ i=>D (∃ j:Fin n,Q_ i j=true)):=by
  refine bb _ _ _ (λ i=>?_);simp only[uP];rw[h6 (λ a=>(fr n).map (Q_ a)) (λ _=>by simp) i,ff];by_cases d:∃ j:Fin n,Q_ i j=true
  . have hp:0<(univ.filter (λ j:Fin n=>Q_ i j=true)).card:=cP0.mpr (by rcases d with ⟨j,e⟩;exact ⟨j,mF0.mpr ⟨mUV _,e⟩⟩);have m:un (univ.filter (λ j:Fin n=>Q_ i j=true)).card≠[]:=by{simp[un];omega};simp[d,flagNot,sel,m,flagToBit]
  . have h0:(univ.filter (λ j:Fin n=>Q_ i j=true)).card=0:=by{rw[card_eq_zero,filter_eq_empty_iff];intro j _;exact λ h=>d ⟨j,h⟩};simp[d,h0,un,flagNot,sel,flagToBit]
 change P (hd (iB (boundedMap (λ z=>flagToBit (flagNot (flagNot (fT (gS (U (U z).1).1 (U z).2 (U (U z).1).2))))) [true] (P (un n) mat) (un n))))
  (hd (iB (gS (un n) (hd (iB (boundedMap (λ z=>flagToBit (flagNot (flagNot (fT (gS (U (U z).1).1 (U z).2 (U (U z).1).2))))) [true] (P (un n) mat) (un n)))) mat)))=_
 rw[k,hd1];have f:∀ i:Fin n,((fr n).filterMap (λ j=>if i<j then some (i,j) else none)).find? (λ p=>Q_ p.1 p.2)=((fr n).find? (Q_ i)).map (λ j=>(i,j)):=by
  intro i;have w:∀ l:List (Fin n),(l.filterMap (λ j=>if i<j then some (i,j) else none)).find? (λ p=>Q_ p.1 p.2)=(l.find? (Q_ i)).map (λ j=>(i,j)):=by
   intro l;induction l with| nil=>rfl| cons j l ih=>
    by_cases o:i<j;{simp only[filterMap_cons,o,↓reduceIte,find?_cons];cases Q_ i j<;>simp[ih]};{have x:Q_ i j=false:=eF0.mpr (λ h=>o (v i j h));simp only[filterMap_cons,o,↓reduceIte,find?_cons,x];exact ih}
  exact w (fr n)
 have g:∀ l:List (Fin n),(l.flatMap (λ i=>(fr n).filterMap (λ j=>if i<j then some (i,j) else none))).find? (λ p=>Q_ p.1 p.2)=
  match l.find? (λ i=>D (∃ j:Fin n,Q_ i j=true)) with| some i=>((fr n).find? (Q_ i)).map (λ j=>(i,j))| none=>none:=by
  intro l;induction l with| nil=>rfl| cons i l ih=>
   simp only[fC0,find?_append,f,find?_cons];cases e:(fr n).find? (Q_ i) with
  | none=>have q:¬∃ j:Fin n,Q_ i j=true:=by{rintro ⟨j,h⟩;have:=find?_eq_none.mp e j (mem_finRange j);rw[h] at this;exact this rfl};simp[q,ih]
  | some j=>have d:∃ j:Fin n,Q_ i j=true:=⟨j,find?_some e⟩;simp[d,e]
 dsimp[allPairs];rw[g (fr n)];cases r:(fr n).find? (λ i=>D (∃ j:Fin n,Q_ i j=true)) with| none=>have s:mat.length=n*n:=(fl (fr n) (λ i=>(fr n).map (Q_ i)) n (λ _ _=>by simp)).trans (by simp);have t:gS (un n) (un n) mat=[]:=by{unfold gS;rw[q12,q40];have y:(mulU (un n) (un n)).length=n*n:=by{simp[mulU,un]};rw[y,drop_of_length_le (le_of_eq s),take_nil]};dsimp only;rw[t];rfl| some i=>have d:∃ j:Fin n,Q_ i j=true:=oDT (@find?_some _ (λ a=>D (∃ j:Fin n,Q_ a j=true)) _ _ r);dsimp only;rw[h6 (λ a=>(fr n).map (Q_ a)) (λ _=>by simp) i,hd1];cases u:(fr n).find? (Q_ i) with| none=>rcases d with ⟨j,e⟩;have:=find?_eq_none.mp u j (mem_finRange j);rw[e] at this;exact absurd rfl this| some j=>rfl
lemma K6 {n} (S:FN n) (u v:Fin n):D5.R (P (P (un n) (eV S)) (P (un u.1) (un v.1)))=eV (S\{u,v}):=by unfold D5;simp only[rb,E.R,E.a,E.b,uP];refine bb _ _ _ (λ x=>?_);simp only[r7,r2,eN0,r1,r4,E.R,uP];rw[bN,fE,fE,uL,uL,uL,fO,fN,fA,fB];congr 1;apply eI0.mpr;simp[mD0,fI0,not_or]
lemma K4 {k:ℕ} (Q_ Q:Fin k->Bool):D3.R (P (un k) (P ((fr k).map Q_) ((fr k).map Q)))=(fr k).map (λ i=>Q_ i&&!Q i):=by unfold D3;simp only[rb,E.R,E.a,E.b,uP];refine bb _ _ _ (λ i=>?_);simp only[r7,r2,eN0,E.R,uP];rw[bN,bN,fN,fA,fB]
lemma K3 {n} (a:LP n) (H S:GN n):D3.R (P (un a.length) (P (pH a H) (pH a S)))=pH a (H\S):=by unfold pH;rw[K4];congr 1;funext r;by_cases b:pD a r=true<;>by_cases h2:a.get r∈H<;>by_cases h3:a.get r∈S<;>simp[b,h2,h3,mD0]
lemma Ko {n} (A B:FN n):Du.R (P (un n) (P (eV A) (eV B)))=eV (A∪B):=by unfold Du;simp only[rb,E.R,E.a,E.b,uP];refine bb _ _ _ (λ x=>?_);simp only[r7,r1,E.R,uP];rw[bN,bN,fO,fB];congr 1;apply eI0.mpr;simp
lemma Kp {n} (A B:FN n):Dv.R (P (un n) (P (eV A) (eV B)))=eV (A∩B):=by unfold Dv;simp only[rb,E.R,E.a,E.b,uP];refine bb _ _ _ (λ x=>?_);simp only[r7,r2,E.R,uP];rw[bN,bN,fA,fB];congr 1;apply eI0.mpr;simp
lemma Kq {n} (r:Fin n):Dw.R (P (un n) (un r.1))=eV (({r}:FN n)):=by unfold Dw;simp only[rb,E.R,E.a,E.b,uP];refine bb _ _ _ (λ x=>?_);simp only[r7,r4,E.R,uP];rw[fE,uL,uL,fB];congr 1;apply eI0.mpr;simp[fI0,eq_comm]
lemma K5 {n} (d:LP n) (f:LN n) (H:GN n) (g:H⊆P3 d):D4.R (P (pE d f) (pH d H))=eV (H.biUnion id):=by
 unfold D4;simp only[rb,E.R,E.a,E.b,E.e0,pn,uP];refine bb _ _ _ (λ x=>?_);simp only[r7,rc,E.R,E.a,E.b,E.e1,pp,uP];rw[hy _ _ (λ r=>(pH d H).getD r.1 false&&D (x∈d.get r)) (λ r=>by
  simp only[r2,E.R,E.pb,E.e0,E.e2,pn,pq,uP];rw[bA,uL,pbt,fA])]
 rw[fB];congr 1;apply dD0.mpr;simp only[mBU,id_eq,aT0,dT0];constructor;{rintro ⟨r,hr,hx⟩;rw[h0,aT0,dT0] at hr;exact ⟨d.get r,hr.2,hx⟩};{rintro ⟨R,hRH,hx⟩;obtain ⟨r,⟨hd,e⟩,_⟩:=h1u d H g R hRH;exact ⟨r,by rw[h0,hd,e];simp[hRH],e.symm▸hx⟩}
lemma K7 {n} (d:LP n) (e:LN n) (H:GN n) (u v:Fin n):D6.R (P (P (pE d e) (pH d H)) (P (un u.1) (un v.1)))=pH d (H.filter (λ R=>Disjoint R {u,v})):=by rw[<-h2 d H];unfold D6;simp only[rb,E.R,E.a,E.b,E.e1,pp,uP];refine bb _ _ _ (λ r=>?_);simp only[r7,r2,eN0,r1,E.R,E.pb,E.e0,E.e2,pn,pq,uP];rw[bA,uL,pbt,pbt,fO,fN,fA,fB];congr 1;congr 1;apply eI0.mpr;simp[Finset.disjoint_right,not_or]
lemma K2 {n} (d:LP n) (e:LN n) (H:GN n) (a b:Fin n):D2.R (P (P (pE d e) (pH d H)) (P (un a.1) (un b.1)))=pH d (H.filter (λ R=>a∈R/\b∈R)):=by rw[<-h2 d H];unfold D2;simp only[rb,E.R,E.a,E.b,E.e1,pp,uP];refine bb _ _ _ (λ r=>?_);simp only[r7,r2,E.R,E.pb,E.e0,E.e2,pn,pq,uP];rw[bA,uL,pbt,pbt,fA,fA,fB];simp
lemma K8 {n} (d:LP n) (k:LN n) (H:GN n) (o:H⊆P3 d) (u v:Fin n):D7.R (P (P (pE d k) (pH d H)) (P (un u.1) (un v.1)))=flag (D (∃ R∈H,({u,v}:FN n)⊆R)):=by
 unfold D7;simp only[rc,E.R,E.a,E.b,E.e1,pp,uP];rw[hy _ _ (λ r=>(pH d H).getD r.1 false&&(D (u∈d.get r)&&D (v∈d.get r))) (λ r=>by
  simp only[r2,E.R,E.pb,E.e0,E.e2,pn,pq,uP];rw[bA,uL,pbt,pbt,fA,fA])]
 congr 1;apply dD0.mpr;simp only[aT0,dT0,iSI,sSI];constructor;{rintro ⟨r,hr,hu,hv⟩;rw[h0,aT0,dT0] at hr;exact ⟨d.get r,hr.2,hu,hv⟩};{rintro ⟨R,hRH,hu,hv⟩;obtain ⟨r,⟨hd,g⟩,_⟩:=h1u d H o R hRH;exact ⟨r,by rw[h0,hd,g];simp[hRH],g.symm▸hu,g.symm▸hv⟩}
abbrev mkB {n} (p:LP n) (sh me:ℕ) (V:FN n) (F2 H:GN n) (vw ew:B):B:=P [false] (P (pU n sh) (P (pU n me) (P (eV V) (P (eF F2) (P (pH p H) (P vw ew))))))
structure SM {n} (d:LP n) (st:RS n) (sb:B):Prop where
 l:sb.length=sL n d.length
 u:(E.s0 .id).R sb=[st.unsat]
 s:st.unsat=false->st.shift<=n/\q1_ sb=pU n st.shift
 m:st.unsat=false->st.multExp<=n/\q2_ sb=pU n st.multExp
 v:st.unsat=false->q3_ sb=eV st.V
 f:st.unsat=false->q4_ sb=eF st.F2
 h:st.unsat=false->q5_ sb=pH d st.H
 V:st.unsat=false->(q6_ sb).length=n*n
 W:st.unsat=false->∀ i∈st.V,st.vw i<=n/\gS (un n) (un i.1) (q6_ sb)=pU n (st.vw i)
 E:st.unsat=false->(q7_ sb).length=n*(n*(5*n*n))
 D:st.unsat=false->∀ i∈st.V,gS (un (5*n*n)) (un (i.1*n+i.1)) (q7_ sb)=pU (5*n*n) 0
 e:st.unsat=false->∀ i∈st.V,∀ j∈st.V,i≠j->st.ew {i,j}<=5*n*n/\gS (un (5*n*n)) (un (i.1*n+j.1)) (q7_ sb)=pU (5*n*n) (st.ew {i,j})
lemma mkS {n} {p_:LP n} (st:RS n) (hf:st.unsat=false) (sh me:ℕ) (hsh:sh<=n) (hme:me<=n) (eSh:st.shift=sh) (eMe:st.multExp=me) (vW eW:B) (hvwL:vW.length=n*n) (hewL:eW.length=n*(n*(5*n*n))) (hvw:∀ i∈st.V,st.vw i<=n/\gS (un n) (un i.1) vW=pU n (st.vw i)) (hewD:∀ i∈st.V,gS (un (5*n*n)) (un (i.1*n+i.1)) eW=pU (5*n*n) 0) (hew:∀ i∈st.V,∀ j∈st.V,i≠j->st.ew {i,j}<=5*n*n/\gS (un (5*n*n)) (un (i.1*n+j.1)) eW=pU (5*n*n) (st.ew {i,j})):SM p_ st (mkB p_ sh me st.V st.F2 st.H vW eW):=by
 have hl:(eF st.F2).length=n*n:=by{simpa using fl (fr n) (λ i=>(fr n).map (λ j=>D (i<j/\({i,j}:FN n)∈st.F2))) n (λ _ _=>by simp)};refine ⟨by simp only[pL,sL,length_singleton,ha _ _ hsh,ha _ _ hme,lM0,length_finRange,hl,pH,hvwL,hewL],
  by simp[E.s0,E.R,hf],λ _=>⟨eSh▸hsh,by simp[q1_,E.s1,E.R,eSh]⟩,
  λ _=>⟨eMe▸hme,by simp[q2_,E.s2,E.R,eMe]⟩,λ _=>by simp[q3_,E.s3,E.R],
  λ _=>by simp[q4_,E.s4,E.R],λ _=>by simp[q5_,E.s5,E.R],
  λ _=>by simp[q6_,E.s6,E.R,hvwL],λ _ i hi=>by simp only[q6_,E.s6,E.R,uP];exact hvw i hi,
  λ _=>by simp[q7_,E.s7,E.R,hewL],λ _ i hi=>by simp only[q7_,E.s7,E.R,uP];exact hewD i hi,
  λ _ i hi j hj hij=>by simp only[q7_,E.s7,E.R,uP];exact hew i hi j hj hij⟩
lemma Ks {n} {p_:LP n} (env:B) (body:E) (Q_:RS n->Prop) (step:RS n->RS n) (hstep:∀ st sb,Q_ st->SM p_ st sb->Q_ (step st)/\∃ stB',body.R (P env sb)=stB'/\SM p_ (step st) stB') (st0:RS n) (stB0:B) (hP0:Q_ st0) (hm0:SM p_ st0 stB0):∀ k,let z:=(λ w=>P (U w).1 (takeN (U w).2 (body.R w)))^[k] (P env stB0)
 z=P env (U z).2/\Q_ (step^[k] st0)/\SM p_ (step^[k] st0) (U z).2:=by
 intro k;induction k with
| zero=>simp[hP0,hm0]
| succ k ih=>dsimp only at ih ⊢;rw[iS0,iS0];set z:=(λ w=>P (U w).1 (takeN (U w).2 (body.R w)))^[k] (P env stB0);rcases ih with ⟨hz,hP,hm⟩;obtain ⟨hP',stB',hraw,hm'⟩:=hstep _ _ hP hm;have h1:(U z).1=env:=by{rw[hz,uP]};have h2:body.R z=stB':=by{rw[hz];exact hraw};have ht:takeN (U z).2 stB'=stB':=by{rw[q12,hm.l,<-hm'.l,tLN]};rw[h1,h2,ht];simp only[uP];exact ⟨trivial,hP',hm'⟩
 
lemma Kt {n} {l:LP n} {a:RS n} {d:B} (f:SM l a d) (g:a.unsat=false) {i j:Fin n} (h:i∈a.V) (k:j∈a.V) (b:i≠j):(E.ew (.q (un n)) (.q (q7_ d)) (.q (un i.1)) (.q (un j.1))).R []=un (a.ew {i,j}):=by simp only[E.ew,E.Zu,E.Zg,E.R];rw[show (E.f5 (.q (un n))).R []=un (5*n*n) from f5e n];change fT (gS (un (5*n*n)) (mulU (un i.1) (un n)++un j.1) (q7_ d))=_;rw[h4,(f.e g i h j k b).2,fp _ _ (f.e g i h j k b).1]
lemma Ka {n} (d:LN n):D9.R (P (un n) (P (un d.length) (d.flatMap (λ z=>bK z.1++bK z.2))))= (fr n).flatMap (λ i=>(fr n).map (λ j=>o0 d {i,j})):=by
 unfold D9;simp only[rb,E.R,E.a,E.b,uP];refine bm0 n _ _ (λ i=>?_);simp only[rb,E.R,E.a,E.b,uP];refine bb _ _ _ (λ j=>?_);simp only[r7,eN0,rc,E.R,E.a,E.b,uP];rw[hy _ _ (λ q=>(D (i∈(d.get q).1)&&D (j∈(d.get q).1))||(D (i∈(d.get q).2)&&D (j∈(d.get q).2)))
  (λ q=>by simp only[r1,r2,E.R,E.nA_,E.nB_,uP];rw[nAb,nAb,nBb,nBb,fA,fA,fO])]
 rw[fN,fB];congr 1;dsimp[o0,ok0];rw[<-decide_not];apply dD0.mpr;simp only[oT0,aT0,dT0,not_exists,not_or,not_and];constructor
 . intro h z hz;rcases mGT.mp hz with ⟨q,rfl⟩;exact ⟨λ hs=>(h q).1 (hs (m1)) (hs (m2)),
    λ hs=>(h q).2 (hs (m1)) (hs (m2))⟩
 . intro h q;have e:=h (d.get q) (get_mem d q);exact ⟨λ h1 h2=>e.1 (λ x hx=>by simp only[mI0,mS0] at hx;rcases hx with rfl|rfl<;>assumption),
    λ h1 h2=>e.2 (λ x hx=>by simp only[mI0,mS0] at hx;rcases hx with rfl|rfl<;>assumption)⟩
lemma Kb {n} (e:1<=n) (d:LP n) (j:LN n):SM d (uS n) (Da.R (pE d j)):=by
 unfold Da;simp only[ra,rb,E.R,E.a,E.b,E.e0,E.e1,pn,pp,uP];have f:(blank (un n)).length=n:=by{simp[blank,un]};have g:(blank (mulU (un n) (un n))).length=n*n:=by{simp[blank,mulU,un]};have i:(blank (un d.length)).length=d.length:=by{simp[blank,un]};refine ⟨?_,by simp[E.s0,E.R,uS,unsatState],λ h=>by simp[uS,unsatState] at h,
  λ h=>by simp[uS,unsatState] at h,λ h=>by simp[uS,unsatState] at h,λ h=>by simp[uS,unsatState] at h,
  λ h=>by simp[uS,unsatState] at h,λ h=>by simp[uS,unsatState] at h,λ h=>by simp[uS,unsatState] at h,
  λ h=>by simp[uS,unsatState] at h,λ h=>by simp[uS,unsatState] at h,λ h=>by simp[uS,unsatState] at h⟩
 simp only[pL,sL,length_singleton,f,g,i];rw[bs n _ n (λ _=>padU n 1) (λ _=>by simp only[r8,E.R,uP];exact hb n 1 e) (λ _=>ha n 1 e)];rw[show ((fr n).flatMap (λ _=>padU n 1)).length=n*n by simpa using fl (fr n) (λ _=>padU n 1) n (λ _ _=>ha n 1 e)];simp only[E.f5,E.R,uP,blank,lM0,mulU,un,length_append,lR0];ring
lemma Kc {n} (d:LP n) (r1 r2:Fin d.length):Db.R (P (P (un n) (d.flatMap bK)) (P (un r1.1) (un r2.1)))=flag (D (d.get r1=d.get r2)):=by
 unfold Db;simp only[eN0,rc,E.R,E.a,E.b,uP];rw[hy _ _ (λ i=>xor (D (i∈d.get r1)) (D (i∈d.get r2)))
  (λ i=>by simp only[r6,E.R,E.pb,uP];rw[pbt,pbt,fX])]
 rw[fN];congr 1;rw[<-decide_not];apply dD0.mpr;simp only[not_exists,Finset.ext_iff];constructor;{intro h i;have hi:=h i;by_cases e:i∈d.get r1<;>by_cases h2:i∈d.get r2<;>simp_all};{intro h i;by_cases e:i∈d.get r1<;>simp_all}
lemma Kd {n} (hn:2<=n) (d:LP n) (e:LN n):(U (Dc.R (rI n d e))).1=pE d e/\ Dc.R (rI n d e)=P (pE d e) (U (Dc.R (rI n d e))).2/\ SM d (iS n d e) (U (Dc.R (rI n d e))).2:=by
 have m:(mulU (un d.length) (un n)).length=d.length*n:=by{simp[mulU,un]};have o:(d.flatMap bK).length=d.length*n:=by simpa using fl d bK n (λ _ _=>by simp[bK])
 have t:(mulU (un e.length) (un n++un n)).length=e.length*(n+n):=by{simp[mulU,un]};have u:(e.flatMap (λ z=>bK z.1++bK z.2)).length=e.length*(n+n):=by simpa using fl e (λ z=>bK z.1++bK z.2) (n+n) (λ _ _=>by simp[bK])
 have v:takeN (mulU (un d.length) (un n)) (d.flatMap bK++(un e.length++([false]++e.flatMap (λ z=>bK z.1++bK z.2))))=d.flatMap bK:=by{rw[q12,m,<-o,take_append_of_le_length (le_refl _),tLN]};have w:dropN' (mulU (un d.length) (un n)) (d.flatMap bK++(un e.length++([false]++e.flatMap (λ z=>bK z.1++bK z.2))))=un e.length++([false]++e.flatMap (λ z=>bK z.1++bK z.2)):=by{rw[q40,m,<-o,drop_append_of_le_length (le_refl _),drop_length,nil_append]};have x:takeN (mulU (un e.length) (un n++un n)) (e.flatMap (λ z=>bK z.1++bK z.2))=e.flatMap (λ z=>bK z.1++bK z.2):=by{rw[q12,t,<-u,tLN]};unfold Dc rI;simp only[ra,E.R,E.a,E.b,uP,append_assoc,hhd,dhd,v,w,x,Ka];refine ⟨rfl,rfl,?_⟩;simp only[r1,rc,E.R,E.a,E.b,uP];rw[hy _ _ (λ r=>D ((d.get r).card<=1)) (λ r=>by
  simp only[r5,E.R,E.Zu,E.Zg,uP];change flagNot (flagLt [true] (fT (gS (un n) (un r.1) (d.flatMap bK))))=_;rw[pun,fL,fN,uL];congr 1;apply eI0.mpr;simp)]
 rw[hy _ _ (λ q=>D (¬Disjoint (e.get q).1 (e.get q).2)) (λ q=>by
  simp only[rc,E.R,E.a,E.b,uP];rw[hy _ _ (λ i=>D (i∈(e.get q).1)&&D (i∈(e.get q).2)) (λ i=>by
   simp only[r2,E.R,E.nA_,E.nB_,uP];rw[nAb,nBb,fA])]
  congr 1;apply dD0.mpr;simp[nDI])]
 rw[show (D (∃ r:Fin d.length,D ((d.get r).card<=1)=true))=D (∃ R∈d,#R<=1) by
  apply dD0.mpr;exact ⟨λ ⟨r,h⟩=>⟨d.get r,get_mem d r,oDT h⟩,λ ⟨R,hR,hc⟩=>by rcases mGT.mp hR with ⟨r,rfl⟩;exact ⟨r,dET hc⟩⟩,
  show (D (∃ q:Fin e.length,D (¬Disjoint (e.get q).1 (e.get q).2)=true))=D (∃ z∈e,¬Disjoint z.1 z.2) by
   apply dD0.mpr;exact ⟨λ ⟨q,h⟩=>⟨e.get q,get_mem e q,oDT h⟩,λ ⟨z,hz,hd⟩=>by rcases mGT.mp hz with ⟨q,rfl⟩;exact ⟨q,dET hd⟩⟩,
  fO]
 dsimp[iS,initState];by_cases l:(∃ R∈d,#R<=1)\/(∃ z∈e,¬Disjoint z.1 z.2)
 . have y:=oT l;rw[y,if_pos l];simp only[flag,↓reduceIte,sel,cN0];exact Kb (by omega) d e
 . have a0:=oF l;rw[a0,if_neg l];simp only[flag,bF,↓reduceIte,sel,rb,E.R,E.a,E.b,uP];have p:blank (un n)=padU n 0:=by{simp[blank,padU,un]};rw[p];rw[bm0 n _ (λ i j=>D (i<j/\({i,j}:FN n)∈d.toFinset.filter (λ R=>#R=2))) (λ i=>by
    simp only[rb,E.R,E.a,E.b,uP];refine bb _ _ _ (λ j=>?_);simp only[r7,r2,r3,rc,E.R,E.a,E.b,uP];rw[hy _ _ (λ r=>D ((d.get r).card=2)&&(D (i∈d.get r)&&D (j∈d.get r))) (λ r=>by
     simp only[r2,r4,E.R,E.Zu,E.Zg,E.pb,uP];change flagAnd (flagEq (fT (gS (un n) (un r.1) (d.flatMap bK))) [true,true]) _=_;rw[pun,pbt,pbt,fE,uL,fA,fA];rfl)]
    rw[fL,uL,uL,fA,fB];congr 1;apply eI0.mpr;simp only[aT0,dT0,mF0,mem_toFinset,Fin.lt_def];exact ⟨λ ⟨hl,r,hc,hi,hj⟩=>⟨hl,by have he:({i,j}:FN n)=d.get r:=eSC (iSI.mpr ⟨hi,sSI.mpr hj⟩) (by rw[cPR (fNL hl),hc]);rw[he];exact get_mem d r,cPR (fNL hl)⟩,
     λ ⟨hl,hm,_⟩=>by rcases mGT.mp hm with ⟨r,hr⟩;exact ⟨hl,r,by rw[hr,cPR (fNL hl)],by rw[hr];simp,by rw[hr];simp⟩⟩)]
   rw[bb _ _ (λ r=>pD d r&&D (d.get r∈P3 d)) (λ r=>by
    simp only[r7,r2,r4,eN0,rc,E.R,E.a,E.b,E.Zu,E.Zg,uP];rw[hy _ _ (λ r':Fin r.1=>D (d.get ⟨r'.1,lt_trans r'.isLt r.isLt⟩=d.get r)) (λ r'=>by
     simp only[E.R,E.a,E.b,uP];exact Kc d ⟨r'.1,lt_trans r'.isLt r.isLt⟩ r)]
    change flagToBit (flagAnd (flagEq (fT (gS (un n) (un r.1) (d.flatMap bK))) [true,true,true]) (flagNot _))=_;rw[pun,fE,uL,fN,fA,fB];congr 1;unfold pD;apply eI0.mpr;simp only[aT0,nT0,dF0,dT0,mF0,mem_toFinset,not_exists];exact ⟨λ ⟨hc,hno⟩=>⟨⟨hc,λ r' hl h=>hno ⟨r'.1,hl⟩ h⟩,get_mem d r,hc⟩,λ ⟨⟨hc,hno⟩,_,_⟩=>⟨hc,λ r'=>hno ⟨r'.1,lt_trans r'.isLt r.isLt⟩ r'.isLt⟩⟩)]
   rw[bs n _ n (λ _=>padU n 1) (λ _=>by simp only[r8,E.R,uP];exact hb n 1 (by omega)) (λ _=>ha n 1 (by omega))];set f:Fin n->Fin n->B:=λ i j=>padU (5*n*n) (if i=j then 0 else if o0 e {i,j} then 1 else 0);have g:∀ i j,(f i j).length=5*n*n:=λ i j=>ha _ _ (by split_ifs<;>nlinarith);simp only[rg,E.R,E.a,E.b,uP,uL];rw[mU_ n (5*n*n)];rw[bs (n*(5*n*n)) _ n (λ i=>(fr n).flatMap (f i)) (λ i=>by
    simp only[rb,rg,E.R,uP,uL];refine bs (5*n*n) _ n (f i) (λ j=>?_) (g i);simp only[r8,r4,rg,E.R,E.a,E.b,uP,uL];rw[fE,uL,uL,bM];dsimp[f];by_cases k:i=j
    . subst k;simp[flag,sel];exact hb (5*n*n) 0 (nZL _)
    . have a1:i.1≠j.1:=λ h=>k (Fin.ext h);simp only[k,a1,decide_false,flag,bF,↓reduceIte,sel];cases s:o0 e {i,j} with| false=>simp only[s,bF,↓reduceIte];exact hb (5*n*n) 0 (nZL _)| true=>simp only[s,↓reduceIte];exact hb (5*n*n) 1 (by nlinarith))
    (λ i=>by simpa using fl (fr n) (f i) (5*n*n) (λ j _=>g i j))]
   rw[show un n=(fr n).map (λ i:Fin n=>D (i∈(univ:FN n))) by simp[un]];refine mkS _ rfl 0 0 (nZL _) (nZL _) rfl rfl _ _
    (by simpa using fl (fr n) (λ _=>padU n 1) n (λ _ _=>ha n 1 (by omega)))
    (by simpa using fl (fr n) (λ i=>(fr n).flatMap (f i)) (n*(5*n*n)) (λ i _=>by simpa using fl (fr n) (f i) (5*n*n) (λ j _=>g i j)))
    (λ i _=>⟨by dsimp;omega,h6 (λ _=>padU n 1) (λ _=>ha n 1 (by omega)) i⟩)
    (λ i _=>by rw[h5 f g i i];simp[f])
    (λ i _ j _ k=>⟨by dsimp;split_ifs<;>nlinarith,by rw[h5 f g i j];simp[f,k]⟩)
 
lemma Kw {n} (d:FN n) (a b:Fin n) (hc:#d=2):let u:=(firstVert d).getD a;let v:=(firstVert (d.erase u)).getD b;u<v/\d={u,v}:=by intro u v;obtain ⟨h,k,l⟩:=P2.Z5 (cP0.mp (by omega:0<#d));have f:u=h:=by{simp[u,k]};have her:(d.erase h).card=1:=by{rw[card_erase_of_mem l,hc]};obtain ⟨m,t,o⟩:=P2.Z5 (cP0.mp (by omega:0<(d.erase h).card));have i:v=m:=by{simp[v,f,t]};have e:m∈d:=(mER.mp o).2;have q:m≠h:=(mER.mp o).1;have r:h<=m:=by{by_contra hl;push Not at hl;rcases find?_eq_some_iff_getElem.mp k with ⟨_,w,hidx,p,g⟩;have heq:w=h.1:=by{have:=cA0 Fin.val p;simpa using this};have s:=g m.1 (by omega);simp[e] at s};have j:u<v:=f.symm▸i.symm▸lt_of_le_of_ne r q.symm;refine ⟨j,(eSC (iSI.mpr ⟨f.symm▸l,sSI.mpr (i.symm▸e)⟩) (by rw[cPR (nOL j),hc])).symm⟩
lemma Ku {n} {l:LP n} {a:RS n} {d:B} (f:SM l a d) (g:a.unsat=false) {i j:Fin n} (h:i∈a.V) (k:j∈a.V) (b:i≠j):fT (takeN (un (5*n*n)) (dropN' (mulU (mulU (un i.1) (un n)++un j.1) (un (5*n*n))) (q7_ d)))=un (a.ew {i,j}):=by change fT (gS (un (5*n*n)) (mulU (un i.1) (un n)++un j.1) (q7_ d))=_;rw[h4,(f.e g i h j k b).2,fp _ _ (f.e g i h j k b).1]
lemma K1 {n} {j:LP n} {s:LN n} {d:RS n} {m:B} (t:SM j d m) (u:d.unsat=false) (o:d.H⊆P3 j) (k:∀ R∈d.H,R⊆d.V) (e:Bool):D1.R (P (P (pE j s) (q5_ m)) (P (flag e) (q7_ m)))= (fr n).flatMap (λ a=>(fr n).map (λ b=>D (a<b)&&(D ((d.H.filter (λ R=>a∈R/\b∈R)).card=2)&&if e then D (d.ew {a,b}=0) else true))):=by
 rw[t.h u];unfold D1;simp only[rb,E.R,E.a,E.b,E.e0,pn,uP];refine bm0 n _ _ (λ a=>?_);simp only[rb,E.R,E.a,E.b,E.e0,pn,uP];refine bb _ _ _ (λ b=>?_);simp only[ra,r7,r2,r3,r4,eN0,E.R,E.a,E.b,E.e0,pn,uP];rw[K2 j s d.H a b,h3 j _ ((fS0 _ _).trans o),fL,fE,uL,uL,uL];by_cases i:a<b
 . have f:a.1<b.1:=i;by_cases g:(d.H.filter (λ R=>a∈R/\b∈R)).card=2
   . obtain ⟨R,l⟩:=cP0.mp (by omega:0<(d.H.filter (λ R=>a∈R/\b∈R)).card);have p:a∈d.V:=k R (mF1 l).1 (mF1 l).2.1;have q:b∈d.V:=k R (mF1 l).1 (mF1 l).2.2;cases e with| false=>simp[i,f,g,flag,sel,flagAnd,flagToBit]| true=>simp only[i,f,g,dTr,flag,↓reduceIte,sel,cN0,rh,E.e0,E.R,E.a,E.b,pn,uP,uL];rw[Ku t u p q (nOL i)];cases d.ew {a,b}<;>simp[un,flagNot,flagAnd,sel,flagToBit]
   . have r:D ((d.H.filter (λ R=>a∈R/\b∈R)).card=2)=false:=dEF g;simp[r,flag,flagAnd,sel,flagToBit]
 . have f:¬a.1<b.1:=i;simp[i,f,flag,flagAnd,sel,flagToBit]
lemma K9 {n} (d:LP n) (g_:LN n) (F2 H:GN n) (hH:H⊆P3 d) (q:∀ R∈H,#R=3) (f:Bool) (u v:Fin n) (l:u<v):let f2B:=eF F2;let F2':=(if f then F2.erase {u,v} else ∅)∪(H.filter (λ R=>(R∩({u,v}:FN n)).card=1)).image (λ R=>R\{u,v});D8.R (P (P (P (pE d g_) (pH d H)) (P (flag f) f2B)) (P (un u.1) (un v.1)))= (fr n).flatMap (λ x=>(fr n).map (λ y=>D (x<y/\({x,y}:FN n)∈F2'))):=by
 intro f2B F2';unfold D8;simp only[rb,E.R,E.a,E.b,E.e0,pn,uP];refine bm0 n _ _ (λ x=>?_);simp only[rb,E.R,E.a,E.b,E.e0,pn,uP];refine bb _ _ _ (λ y=>?_);simp only[r7,r2,r3,r1,eN0,r4,rc,E.R,E.a,E.b,E.e0,E.e1,pn,pp,uP];rw[hy _ _ (λ r=>(pH d H).getD r.1 false&&(xor (D (u∈d.get r)) (D (v∈d.get r))&&(D (x∈d.get r)&&D (y∈d.get r))))
  (λ r=>by simp only[r2,r6,E.R,E.pb,E.e0,E.e2,pn,pq,uP];rw[bA,uL,pbt,pbt,pbt,pbt,fX,fA,fA,fA])]
 rw[bM,fE,fE,fE,fE,fL,uL,uL,uL,uL,
  fO,fO,fN,fN,fA,fA,fN,fA,fA,fA,fO,fA,fB]
 congr 1;apply eI0.mpr;simp only[aT0,oT0,nT0,Bool.and_eq_false_iff,oF0,
  dT0,dF0,F2',mem_union,mem_image,mF0,mER,fI0,Fin.lt_def]
 have e:∀ a b:Bool,(xor a b=true)↔(a=true/\b=false\/a=false/\b=true):=by{intro a b;cases a<;>cases b<;>decide};simp only[e,dT0,dF0];constructor
 . rintro ⟨hl,ho|hn⟩
   . refine ⟨hl,Or.inl ?_⟩;rcases ho with ⟨hk,⟨_,hF⟩,hne⟩;simp only[hk,↓reduceIte,mER];refine ⟨λ heq=>?_,hF⟩;have h1:x∈({u,v}:FN n):=heq▸m1;have h2:y∈({u,v}:FN n):=heq▸m2;simp only[mI0,mS0] at h1 h2;rcases h1 with rfl|rfl<;>rcases h2 with rfl|rfl
     . omega
     . rcases hne with h|h<;>exact h rfl
     . omega
     . omega
   . rcases hn with ⟨⟨⟨t,w⟩,⟨hyu,hyv⟩⟩,r,hr,hxr,hx,hy⟩;rw[h0,aT0,dT0] at hr;have m:(d.get r∩({u,v}:FN n)).card=1:=by
      rcases hxr with ⟨hu,hv⟩|⟨hu,hv⟩
      . have:d.get r∩({u,v}:FN n)={u}:=by ext z;simp only[mem_inter,mI0,mS0];exact ⟨λ ⟨i,h⟩=>by rcases h with rfl|rfl;rfl;exact absurd i hv,λ h=>by subst h;exact ⟨hu,Or.inl rfl⟩⟩
        rw[this,card_singleton]
      . have:d.get r∩({u,v}:FN n)={v}:=by ext z;simp only[mem_inter,mI0,mS0];exact ⟨λ ⟨i,h⟩=>by rcases h with rfl|rfl;exact absurd i hu;rfl,λ h=>by subst h;exact ⟨hv,Or.inr rfl⟩⟩
        rw[this,card_singleton]
     refine ⟨hl,Or.inr ⟨d.get r,⟨hr.2,m⟩,?_⟩⟩;have o:({x,y}:FN n)⊆d.get r\{u,v}:=iSI.mpr ⟨mD0.mpr ⟨hx,by simp[fI0,t,w]⟩,sSI.mpr (mD0.mpr ⟨hy,by simp[fI0,hyu,hyv]⟩)⟩;have s:(d.get r\{u,v}).card=2:=by{have:=card_sdiff_add_card_inter (d.get r) {u,v};rw[q _ hr.2,m] at this;omega};exact (eSC o (by rw[cPR (fNL hl),s])).symm
 . rintro ⟨hl,ho|⟨R,⟨hRH,hc1⟩,hReq⟩⟩
   . refine ⟨hl,Or.inl ?_⟩;cases f with| false=>simp at ho| true=>
      simp only[↓reduceIte,mER] at ho;refine ⟨rfl,⟨hl,ho.2⟩,?_⟩;by_contra hb;push Not at hb;exact ho.1 (by rw[Fin.ext hb.1,Fin.ext hb.2])
   . refine ⟨hl,Or.inr ?_⟩;have j:x∈R\{u,v}:=hReq▸m1;have k:y∈R\{u,v}:=hReq▸m2;obtain ⟨r,⟨hd,p⟩,_⟩:=h1u d H hH R hRH;refine ⟨⟨⟨λ h=>(mD1 j).2 (by simp[Fin.ext h]),λ h=>(mD1 j).2 (by simp[Fin.ext h])⟩,
      ⟨λ h=>(mD1 k).2 (by simp[Fin.ext h]),λ h=>(mD1 k).2 (by simp[Fin.ext h])⟩⟩,
      r,by rw[h0,hd,p];simp[hRH],?_,p.symm▸(mD1 j).1,p.symm▸(mD1 k).1⟩
     rw[p];obtain ⟨z,i⟩:=card_eq_one.mp hc1;have g:z∈R∩{u,v}:=i▸mSS z;rcases mI0.mp (mem_inter.mp g).2 with rfl|hzv
     . left;exact ⟨(mem_inter.mp g).1,λ hvR=>nOL l (mS0.mp (i▸mem_inter.mpr ⟨hvR,m2⟩)).symm⟩
     . rw[mS0.mp hzv] at g i;right;exact ⟨λ huR=>nOL l (mS0.mp (i▸mem_inter.mpr ⟨huR,m1⟩)),(mem_inter.mp g).1⟩
lemma Kg {n} (d:LP n) (f:LN n) (H:GN n) (g:H⊆P3 d) (v:Fin n):Di.R (P (P (pE d f) (pH d H)) (un v.1))=pH d (compOf H v):=by
 unfold Di;dsimp[compOf];simp only[rb,E.R,E.a,E.b,E.e0,E.e1,pn,pp,uP,uL];rw[bb _ _ (λ r=>(pH d H).getD r.1 false&&D (v∈d.get r)) (λ r=>by
  simp only[r7,r2,E.R,E.pb,E.e0,E.e2,pn,pq,uP];rw[bA,uL,pbt,fA,fB]),
  h2 d H (λ R=>v∈R)]
 have h:∀ k:ℕ,(λ w=>P (U w).1 (takeN (U w).2 (Di0.R w)))^[k] (P (P (pE d f) (pH d H)) (pH d (H.filter (λ R=>v∈R))))=
  P (P (pE d f) (pH d H)) (pH d ((rS_ H)^[k] (H.filter (λ R=>v∈R))))/\((rS_ H)^[k] (H.filter (λ R=>v∈R)))⊆H:=by
  intro k;induction k with
 | zero=>exact ⟨rfl,fS0 _ _⟩
 | succ k ih=>
  rw[iS0,iS0,ih.1];set C:=(rS_ H)^[k] (H.filter (λ R=>v∈R));simp only[Di0,uP,ra,rb,E.R,E.a,E.b,E.e1,pp,K5 d f C (ih.2.trans g)];rw[bb _ _ (λ r=>(pH d H).getD r.1 false&&D (d.get r∈C\/¬Disjoint (d.get r) (C.biUnion id))) (λ r=>by
   simp only[r7,r2,r1,rc,E.R,E.a,E.b,E.e0,pn,uP];rw[hy _ _ (λ x=>D (x∈d.get r)&&D (x∈C.biUnion id)) (λ x=>by
    simp only[r2,E.R,E.pb,E.e0,E.e2,pn,pq,uP];rw[pbt,bN,fA])]
   rw[bA,bA,uL,fO,fA,fB];by_cases e:(pH d H).getD r.1 false=true
   . have hd:pD d r=true:=by{rw[h0,aT0] at e;exact e.1};rw[e];simp only[Bool.true_and,h0,hd];congr 1;apply eI0.mpr;simp[nDI]
   . have i:(pH d H).getD r.1 false=false:=eF0.mpr e;rw[i];simp)]
  rw[h2 d H (λ R=>R∈C\/¬Disjoint R (C.biUnion id))];change P _ (takeN (pH d C) (pH d (rS_ H C)))=_/\_;rw[q12,show (pH d C).length=(pH d (rS_ H C)).length by simp[pH],tLN];exact ⟨rfl,fS0 _ _⟩
 exact (cA0 (λ x=>(U x).2) (h n).1).trans (cA0 Prod.snd (uP _ _))
lemma Kh {n} (d:LP n) (e:LN n) (C:GN n) (f:C⊆P3 d) (x:Fin n):Dj.R (P (P (pE d e) (pH d C)) (un x.1))=flag (D ((C.filter (λ T=>x∈T)).card=1)):=by
 unfold Dj;simp only[r4,rb,E.R,E.a,E.b,E.e1,pp,uP];rw[bb _ _ (λ r=>(pH d C).getD r.1 false&&D (x∈d.get r)) (λ r=>by
  simp only[r7,r2,E.R,E.pb,E.e0,E.e2,pn,pq,uP];rw[bA,uL,pbt,fA,fB]),
  h2 d C (λ T=>x∈T),h3 d _ ((fS0 _ _).trans f),fE,uL];rfl
lemma Ki {n} (d:LP n) (e:LN n) (C:GN n) (f:C⊆P3 d) (r:Fin d.length):Dk.R (P (P (pE d e) (pH d C)) (un r.1))=eV (deg1 C (d.get r)):=by unfold Dk;simp only[rb,E.R,E.a,E.b,E.e0,pn,uP];refine bb _ _ _ (λ x=>?_);simp only[r7,r2,E.R,E.pb,E.e0,E.e2,pn,pq,uP];rw[pbt,Kh d e C f x,fA,fB];congr 1;dsimp[deg1];apply eI0.mpr;simp
lemma Kj {n} (d:LP n) (g:LN n) (C:GN n) (l:C⊆P3 d):Dl.R (P (pE d g) (pH d C))= P (pH d ((lP (o0 g))^[#C] (C,true)).1) [((lP (o0 g))^[#C] (C,true)).2]:=by
 unfold Dl;simp only[E.R,E.a,E.b,uP,h3 d C l,uL];have o:∀ k:ℕ,let e:=(lP (o0 g))^[k] (C,true)
  (λ w=>P (U w).1 (takeN (U w).2 (Dl0.R w)))^[k] (P (pE d g) (P (pH d C) [true]))=
   P (pE d g) (P (pH d e.1) [e.2])/\e.1⊆P3 d:=by
  intro k;induction k with
 | zero=>exact ⟨rfl,l⟩
 | succ k ih=>
  dsimp only at ih ⊢;rw[iS0,iS0,ih.1];set e:=(lP (o0 g))^[k] (C,true);simp only[Dl0,uP,ra,rb,E.R,E.a,E.b,E.e1,pp];set f:=e.1.filter (λ R=>(deg1 e.1 R).card=2);rw[bb _ _ (λ r=>(pH d e.1).getD r.1 false&&D ((deg1 e.1 (d.get r)).card=2)) (λ r=>by
   simp only[r7,r2,r4,E.R,uP];rw[bA,uL,Ki d g e.1 ih.2 r,ff,fE,uL,
    show (univ.filter (λ x:Fin n=>D (x∈deg1 e.1 (d.get r))=true)).card=(deg1 e.1 (d.get r)).card by congr 1;ext x;simp,
    fA,fB];rfl),
   h2 d e.1 (λ R=>(deg1 e.1 R).card=2)]
  simp only[r7,r2,eN0,rc,E.R,E.a,E.b,E.e1,pp,uP,K3];have i:f⊆P3 d:=(fS0 _ _).trans ih.2;rw[hy _ _ (λ r=>(pH d f).getD r.1 false&&!o0 g (deg1 e.1 (d.get r))) (λ r=>by
   simp only[r2,eN0,E.R,E.e0,E.e3,pn,pk,uP];rw[bA,uL,Ki d g e.1 ih.2 r];by_cases h:(pH d f).getD r.1 false=true
   . have p:d.get r∈f:=by{rw[h0,aT0,dT0] at h;exact h.2};rw[h,Kn g (deg1 e.1 (d.get r)) (mF1 p).2,fN,fA]
   . have q:(pH d f).getD r.1 false=false:=eF0.mpr h;rw[q];simp[flag,flagAnd,sel])]
  rw[show D (∃ r:Fin d.length,((pH d f).getD r.1 false&&!o0 g (deg1 e.1 (d.get r)))=true)=D (∃ R∈f,o0 g (deg1 e.1 R)=false) by
   apply dD0.mpr;simp only[aT0,nT0];exact ⟨λ ⟨r,hr,ho⟩=>⟨d.get r,(by rw[h0,aT0,dT0] at hr;exact hr.2),ho⟩,
    λ ⟨R,hRL,ho⟩=>by obtain ⟨r,⟨hd,m⟩,_⟩:=h1u d f i R hRL;exact ⟨r,by rw[h0,hd,m];simp[hRL],m.symm▸ho⟩⟩]
  rw[bA,show [].length=0 from rfl,getD_cons_zero,fN,fA,fB];have j:(e.2&&!D (∃ R∈f,o0 g (deg1 e.1 R)=false))=(e.2&&D (∀ R∈f,o0 g (deg1 e.1 R)=true)):=by{congr 1;rw[<-decide_not];apply dD0.mpr;simp[not_exists,not_and,Bool.not_eq_false]};rw[j,q12,show (P (pH d e.1) [e.2]).length=(P (pH d (e.1\f)) [e.2&&D (∀ R∈f,o0 g (deg1 e.1 R)=true)]).length by simp[pL,pH],tLN];exact ⟨by dsimp[lP,leafPeelStep];congr 3;congr 1;apply dD0.mpr;rfl,sS0.trans ih.2⟩
 exact (cA0 (λ x=>(U x).2) (o #C).1).trans (cA0 Prod.snd (uP _ _))
lemma Kk {n} (d:LP n) (f:LN n) (C:GN n) (v:C⊆P3 d) (r:Fin n):Dm.R (P (P (pE d f) (pH d C)) (un r.1))=flag (tR C (o0 f) r):=by
 unfold Dm;dsimp[tR,treeRootOK];simp only[eN0,E.R,E.a,E.b,E.e0,pn,uP,h3 d C v,uL,Kq];have y:∀ k:ℕ,let e:=(pS_ (o0 f))^[k] (C,{r})
  (λ w=>P (U w).1 (takeN (U w).2 (Dm0.R w)))^[k] (P (pE d f) (P (pH d C) (eV (({r}:FN n)))))=
   P (pE d f) (P (pH d e.1) (eV e.2))/\e.1⊆P3 d:=by
  intro k;induction k with
 | zero=>exact ⟨rfl,v⟩
 | succ k ih=>
  dsimp only at ih ⊢;rw[iS0,iS0,ih.1];set e:=(pS_ (o0 f))^[k] (C,{r});simp only[Dm0,uP,ra,rb,E.R,E.a,E.b,E.e1,pp];set h:=e.1.filter (λ R=>(R∩e.2).card=1/\o0 f (R\e.2)=true);rw[bb _ _ (λ i=>(pH d e.1).getD i.1 false&&D ((d.get i∩e.2).card=1/\o0 f (d.get i\e.2)=true)) (λ i=>by
   simp only[r7,r2,r4,rb,E.R,E.a,E.b,E.e0,E.e3,pn,pk,uP];rw[bb _ _ (λ x=>D (x∈d.get i∩e.2)) (λ x=>by
    simp only[r7,r2,E.R,E.pb,E.e0,E.e2,pn,pq,uP];rw[pbt,bN,fA,fB];congr 1;apply eI0.mpr;simp)]
   rw[bb _ _ (λ x=>D (x∈d.get i\e.2)) (λ x=>by
    simp only[r7,r2,eN0,E.R,E.pb,E.e0,E.e2,pn,pq,uP];rw[pbt,bN,fN,fA,fB];congr 1;apply eI0.mpr;simp[mD0])]
   rw[ffm,bA,uL,fE,uL];by_cases j:(pH d e.1).getD i.1 false=true
   . have o:d.get i∈e.1:=by{rw[h0,aT0,dT0] at j;exact j.2};have hc3:(d.get i).card=3:=(mF1 (ih.2 o)).2;rw[j];by_cases l:(d.get i∩e.2).card=1
     . have p:(d.get i\e.2).card=2:=by{have:=card_sdiff_add_card_inter (d.get i) e.2;omega};rw[show [true].length=1 from rfl,Kn f (d.get i\e.2) p];have g:(d[i.1]∩e.2).card=1:=by{simpa[List.get_eq_getElem] using l};cases q:o0 f (d.get i\e.2)<;>simp[l,g,q,flag,flagAnd,sel,flagToBit]
     . have g:(d[i.1]∩e.2).card≠1:=by{simpa[List.get_eq_getElem] using l};simp[l,g,flag,flagAnd,sel,flagToBit]
   . have s:(pH d e.1).getD i.1 false=false:=eF0.mpr j;rw[s];simp[flag,flagAnd,sel,flagToBit]),
   h2 d e.1 (λ R=>(R∩e.2).card=1/\o0 f (R\e.2)=true),
   show e.1.filter (λ R=>(R∩e.2).card=1/\o0 f (R\e.2)=true)=h from rfl]
  simp only[E.R,E.a,E.b,E.e0,E.e1,pn,pp,uP,K3,K5 d f h ((fS0 _ _).trans ih.2),Ko];have m:(P (pH d e.1) (eV e.2)).length=(P (pH d (e.1\h)) (eV (e.2∪h.biUnion id))).length:=by{simp[pL,pH]};rw[q12,m,tLN];exact ⟨rfl,sS0.trans ih.2⟩
 have s:(U (U ((λ w=>P (U w).1 (takeN (U w).2 (Dm0.R w)))^[#C] (P (pE d f) (P (pH d C) (eV (({r}:FN n))))))).2).1=pH d ((pS_ (o0 f))^[#C] (C,{r})).1:=by{rw[(y #C).1,uP,uP]};rw[s,h3 d _ (y #C).2];by_cases t:((pS_ (o0 f))^[#C] (C,{r})).1=∅
 . simp[t,un,flagNot,sel,flag]
 . have hp:0<((pS_ (o0 f))^[#C] (C,{r})).1.card:=cP0.mpr (nonempty_iff_ne_empty.mpr t);have u:un ((pS_ (o0 f))^[#C] (C,{r})).1.card≠[]:=by{simp[un];omega};simp[t,flagNot,sel,u,flag]
 
lemma h9 (n:ℕ):blank (mulU (un n) (un n))=eF ((∅:GN n)):=by
 apply eGE
 . simp only[blank,lM0,mulU,un,lR0];simpa using (fl (fr n) (λ _=>(fr n).map (λ _:Fin n=>false)) n (λ _ _=>by simp)).symm
 . intro k _ h2;simp only[blank,getElem_map];have a:=getElem_mem h2;rw[mem_flatMap] at a;rcases a with ⟨_,_,b⟩;rw[List.mem_map] at b;rcases b with ⟨_,_,d⟩;simpa using d.symm
lemma h8 {n} (b:B) (d:b.length=n*(n*(5*n*n))) (i j:Fin n):(gS (un (5*n*n)) (un (i.1*n+j.1)) b).length=5*n*n:=by apply h7;rw[d];have h1:i.1*n+j.1+1<=i.1*n+n:=by{omega};have h2:i.1*n+n=(i.1+1)*n:=by{ring};have h3:(i.1+1)*n<=n*n:=mMR n i.isLt;have a:i.1*n+j.1+1<=n*n:=by{omega};have h4:(i.1*n+j.1)*(5*n*n)+5*n*n=(i.1*n+j.1+1)*(5*n*n):=by{ring};have h5:(i.1*n+j.1+1)*(5*n*n)<=n*n*(5*n*n):=mMR _ a;have h6:n*n*(5*n*n)=n*(n*(5*n*n)):=by{ring};omega
lemma mkU {n} {p_:LP n} {g_:LN n} {I:RS n->Prop} (hn:2<=n) {st1:RS n} (hs:st1=uS n) (hi:I st1) {f:B} (hf:f=Da.R (pE p_ g_)):(I st1/\st1.H⊆P3 p_/\(st1.unsat=false->st1.multExp<=st1.shift))/\∃ stB',f=stB'/\SM p_ st1 stB':=
 ⟨⟨hi,by simp[hs,uS,unsatState],λ h=>by simp[hs,uS,unsatState] at h⟩,Da.R (pE p_ g_),hf,hs.symm▸Kb (by omega) p_ g_⟩
lemma mkT {n} {p_:LP n} {I:RS n->Prop} {st st1:RS n} {sb f:B} (hs:st1=st) (hu:st.unsat=true) (hi:I st) (hH:st.H⊆P3 p_) (hm:SM p_ st sb) (hf:f=sb):(I st1/\st1.H⊆P3 p_/\(st1.unsat=false->st1.multExp<=st1.shift))/\∃ stB',f=stB'/\SM p_ st1 stB':=
 ⟨⟨hs.symm▸hi,hs.symm▸hH,λ h=>by rw[hs,hu] at h;cases h⟩,sb,hf,hs.symm▸hm⟩
lemma mkN {n} {p_:LP n} {I:RS n->Prop} {st st1:RS n} {sb f:B} (hs:st1=st) (hi:I st) (hH:st.H⊆P3 p_) (hmu:st.unsat=false->st.multExp<=st.shift) (hm:SM p_ st sb) (hf:f=sb):(I st1/\st1.H⊆P3 p_/\(st1.unsat=false->st1.multExp<=st1.shift))/\∃ stB',f=stB'/\SM p_ st1 stB':=
 ⟨⟨hs.symm▸hi,hs.symm▸hH,hs.symm▸hmu⟩,sb,hf,hs.symm▸hm⟩
set_option maxHeartbeats 400000 in
lemma Ke {n} (hn:2<=n) (l:LP n) (q:LN n) (d:RS n) (o:B) (hP:P2.z8 (hM0 n l q) (o0 q) d/\d.H⊆P3 l/\(d.unsat=false->d.multExp<=d.shift)) (k:SM l d o):(P2.z8 (hM0 n l q) (o0 q) (p1S d)/\(p1S d).H⊆P3 l/\((p1S d).unsat=false->(p1S d).multExp<=(p1S d).shift))/\ ∃ stB',Df.R (P (pE l q) o)=stB'/\SM l (p1S d) stB':=by
 rcases hP with ⟨b2,a1,c3⟩;have a3:=(P2.V0 (hM0 n l q) (o0 q) d b2).1;by_cases hU:d.unsat=true
 . exact mkT (by simp[p1S,phase1Step,hU]) hU b2 a1 k (by rw[Df,re (by simp[E.R,k.u,hU,bA,flag])];simp[E.R])
 . have g:=eF0.mpr hU;rcases b2.2 g with ⟨hB,b3,hH,d5,_,hew_ok⟩;have c5:fT (q1_ o)=un d.shift:=by{rw[(k.s g).2,fp _ _ (k.s g).1]};have c6:fT (q2_ o)=un d.multExp:=by{rw[(k.m g).2,fp _ _ (k.m g).1]};have b5:D0.R (P (un n) (q4_ o))=match firstPair d.F2 with| some (u,v)=>P (un u.1) (un v.1)| none=>P (un n) []:=by{rw[k.f g];have h1:=K0 (λ i j=>D (i<j/\({i,j}:FN n)∈d.F2)) (λ _ _ h=>(oDT h).1);exact h1.trans (by congr 1;dsimp[firstPair];apply find?_congr;intro p hp;simp[(P2.z6 p).mp hp])};have c7:Df.R (P (pE l q) o)=(E.S (.lt (.f .b) (.e0 (E.c .a .a))) (.c (E.c .a .id) De) (.c (.p (E.c .a .id) .b) Dd)).R (P (P (pE l q) o) (D0.R (P (un n) (q4_ o)))):=by{rw[Df,rf (by simp[E.R,k.u,g,bA,flag])];exact ra1 (by simp[E.R])};cases a0:firstPair d.F2 with
   | some p=>
    rcases p with ⟨u,v⟩;obtain ⟨a2,a8⟩:=P2.W7 a0;have b0:u∈d.V:=(b3 {u,v} a8).2 (m1);have b1:v∈d.V:=(b3 {u,v} a8).2 (m2);have a7:Df.R (P (pE l q) o)=Dd.R (P (P (pE l q) o) (P (un u.1) (un v.1))):=by{rw[c7,b5,a0,re (by simp[E.R,u.isLt,flag])];simp[E.R]};have d4:(∃ x:Fin n,D (∃ y:Fin n,(x<y/\({x,y}:FN n)∈d.F2)/\¬(x=u/\y=v)/\(x=u\/x=v\/y=u\/y=v))=true)↔∃ e'∈d.F2.erase {u,v},¬Disjoint ({u,v}:FN n) e':=by
     simp only[dT0];refine ⟨λ ⟨x,y,⟨a9,hF⟩,hne,hhit⟩=>⟨{x,y},mER.mpr ⟨λ he=>hne (by
      have h1:x∈({u,v}:FN n):=he▸m1;have h2:y∈({u,v}:FN n):=he▸m2;simp only[mI0,mS0] at h1 h2;rcases h1 with rfl|rfl<;>rcases h2 with rfl|rfl
      . exact absurd a9 (lt_irrefl _)
      . exact ⟨rfl,rfl⟩
      . exact absurd (lt_trans a9 a2) (lt_irrefl _)
      . exact absurd a9 (lt_irrefl _)),hF⟩,
      nDI.mpr (by
       rcases hhit with rfl|rfl|rfl|rfl
       . exact ⟨x,m1,m1⟩
       . exact ⟨x,m2,m1⟩
       . exact ⟨y,m1,m2⟩
       . exact ⟨y,m2,m2⟩)⟩,
      λ ⟨e',he',hnd⟩=>by
       obtain ⟨a,b,b4,rfl⟩:=card_eq_two.mp (b3 e' (mem_of_mem_erase he')).1;have hp:∃ x y:Fin n,x<y/\({x,y}:FN n)={a,b}:=by{rcases lt_or_gt_of_ne b4 with h|h;exact ⟨a,b,h,rfl⟩;exact ⟨b,a,h,pair_comm _ _⟩};rcases hp with ⟨x,y,a9,d6⟩;rw[<-d6] at he' hnd;obtain ⟨z,h1,h2⟩:=nDI.mp hnd;simp only[mI0,mS0] at h1 h2;exact ⟨x,y,⟨a9,mem_of_mem_erase he'⟩,λ ⟨hx,hy⟩=>(mER.mp he').1 (by rw[hx,hy]),by rcases h1 with rfl|rfl<;>rcases h2 with h|h<;>simp[h]⟩⟩
    have c8:Dd0.R (P (P (pE l q) o) (P (un u.1) (un v.1)))=
     flag (D (∃ e'∈d.F2.erase {u,v},¬Disjoint ({u,v}:FN n) e')||D (d.ew {u,v}=0)):=by
     unfold Dd0;simp only[r1,eN0,rc,rh,j4,j7,E.R,E.a,E.b,E.e0,pn,uP,uL];rw[hy _ _ (λ x=>D (∃ y:Fin n,(x<y/\({x,y}:FN n)∈d.F2)/\¬(x=u/\y=v)/\(x=u\/x=v\/y=u\/y=v))) (λ x=>by
      simp only[rc,E.R,E.a,E.b,uP];rw[hy _ _ (λ y=>D (x<y/\({x,y}:FN n)∈d.F2)&&(!(D (x.1=u.1)&&D (y.1=v.1))&&((D (x.1=u.1)||D (x.1=v.1))||(D (y.1=u.1)||D (y.1=v.1)))))
       (λ y=>by simp only[r2,eN0,r1,r4,E.R,uP,k.f g];rw[bM,fE,fE,fE,fE,uL,uL,uL,uL,fA,fO,fO,fO,fN,fA,fA])]
      congr 1;apply dD0.mpr;simp only[aT0,nT0,Bool.and_eq_false_iff,oT0,dT0,dF0,fI0];exact ⟨λ ⟨y,h1,h2,h3⟩=>⟨y,h1,λ ⟨hx,hy⟩=>h2.elim (λ h=>h hx) (λ h=>h hy),by rcases h3 with (h|h)|(h|h)<;>simp[h]⟩,λ ⟨y,h1,h2,h3⟩=>⟨y,h1,by rw[<-not_and_or];exact h2,by rcases h3 with h|h|h|h<;>simp[h]⟩⟩)]
     rw[dD0.mpr d4,Ku k g b0 b1 (nOL a2),fN0 _,fO]
    by_cases t:(∃ e'∈d.F2.erase {u,v},¬Disjoint ({u,v}:FN n) e')\/d.ew {u,v}=0
    . exact mkU hn (by dsimp[p1S,phase1Step];simp only[g,bF,↓reduceIte,a0];rw[if_pos t]) a3 (by rw[a7,Dd,re (by rw[c8,oT t];simp[flag])];simp[E.R];rfl)
    . set a5:RS n:={unsat:=false,V:=d.V\{u,v},F2:=(d.F2.erase {u,v})∪(d.H.filter (λ R=>(R∩{u,v}).card=1)).image (λ R=>R\{u,v}),H:=d.H.filter (λ R=>Disjoint R {u,v}),vw:=d.vw,ew:=d.ew,shift:=d.shift+1,multExp:=d.multExp};have hs:p1S d=a5:=by{dsimp[p1S,phase1Step];simp only[g,bF,↓reduceIte,a0];rw[if_neg t]};have r:d.shift+1<=n:=by{have h2c:2<=d.V.card:=by{have h1:=card_le_card (b3 {u,v} a8).2;rw[cPR (nOL a2)] at h1;exact h1};omega};have c1:=oF t;refine ⟨⟨a3,by rw[hs];exact (fS0 _ _).trans a1,λ _=>by rw[hs];dsimp[a5];have:=c3 g;omega⟩,mkB l (d.shift+1) d.multExp (d.V\{u,v}) (((d.F2.erase {u,v})∪(d.H.filter (λ R=>(R∩{u,v}).card=1)).image (λ R=>R\{u,v}))) (d.H.filter (λ R=>Disjoint R {u,v})) (q6_ o) (q7_ o),?_,?_⟩
      . rw[a7,Dd,rf (by rw[c8,c1];rfl)];simp only[r8,j1,j2,j3,j4,j5,j6,j7,E.R,E.a,E.b,E.e0,pn,uP];rw[c5,c6,
         uS1 d.shift,hb n _ r,hb n _ (k.m g).1,
         k.v g,k.f g,k.h g,K6,K7,show [true]=flag true from rfl,
         K9 l q d.F2 d.H a1 (λ R hR=>(hH R hR).1) true u v a2];rfl
      . rw[hs];exact mkS a5 rfl (d.shift+1) d.multExp r (k.m g).1 rfl rfl _ _ (k.V g) (k.E g)
         (λ i hi=>k.W g i (mD1 hi).1) (λ i hi=>k.D g i (mD1 hi).1)
         (λ i hi j hj hij=>k.e g i (mD1 hi).1 j (mD1 hj).1 hij)
   | none=>
    have a7:Df.R (P (pE l q) o)=De.R (P (pE l q) o):=by{rw[c7,b5,a0,rf (by simp[E.R,flag])];simp[E.R]};have b6:D0.R (P (un n) (D1.R (P (P (pE l q) (q5_ o)) (P [true] (q7_ o)))))=
     match twinCore d.H (λ p=>D (d.ew {p.1,p.2}=0)) with| some (a,b)=>P (un a.1) (un b.1)| none=>P (un n) []:=by
     rw[show [true]=flag true from rfl,K1 k g a1 (λ R hR=>(hH R hR).2) true];have h1:=K0 (λ a b=>D (a<b)&&(D ((d.H.filter (λ R=>a∈R/\b∈R)).card=2)&&D (d.ew {a,b}=0))) (λ _ _ h=>oDT (aT0 _ _ |>.mp h).1);simpa[twinCore,Bool.and_assoc] using h1.trans (by congr 1;apply find?_congr;intro p hp;simp[(P2.z6 p).mp hp])
    cases a6:twinCore d.H (λ p=>D (d.ew {p.1,p.2}=0)) with
    | none=>exact mkN (by simp[p1S,phase1Step,g,a0,a6]) b2 a1 c3 k (by rw[a7,De,ra1 (w:=P (un n) []) (by simp[E.R,b6,a6]),rf (by simp[E.R,flag])];simp[E.R])
    | some p=>
     rcases p with ⟨a,b⟩;obtain ⟨b4,d3,_⟩:=P2.Y7 a6;obtain ⟨R1,R2,_,_,_,_,_,c4,_,_,d7,a2,d8,d9,e2,e3,b0,b1,_⟩:=P2.Y8 d.V d.H hH d5 a b (nOL b4) d3;set tw:=d.H.filter (λ R=>a∈R/\b∈R);set H':=d.H\tw;set tp:=tw.biUnion id\({a,b}:FN n);set u:=(firstVert tp).getD a;set v:=(firstVert (tp.erase u)).getD b;set mS:=d.ew {a,u}*d.ew {b,v}+d.ew {a,v}*d.ew {b,u};have ⟨hvl,htv⟩:=Kw tp a b (by rw[d7,cPR a2]);have c9:a∈d.V:=c4 (m1);have d0:b∈d.V:=c4 (m2);have b7:u∈d.V:=(mD1 b0).1;have b8:v∈d.V:=(mD1 b1).1;have b9:H'⊆P3 l:=sS0.trans a1;have d1:tw⊆P3 l:=(fS0 _ _).trans a1;have c2:=fN0 mS;have d2:Df.R (P (pE l q) o)=
      sel (flag (D (∃ R∈H',({u,v}:FN n)⊆R)||D (mS=0)))
       (P [false] (P (padW (un n) (un d.shift++[true,true])) (P (padW (un n) (un d.multExp++sel (flag (D (mS=2))) [] [true]))
        (P (D5.R (P (P (un n) (D5.R (P (P (un n) (q3_ o)) (P (un a.1) (un b.1))))) (P (un u.1) (un v.1))))
         (P (D8.R (P (P (P (pE l q) (pH l H')) (P [] (q4_ o))) (P (un u.1) (un v.1))))
          (P (D6.R (P (P (pE l q) (pH l H')) (P (un u.1) (un v.1)))) (P (q6_ o) (q7_ o))))))))
       (Da.R (pE l q)):=by
      rw[a7,De,ra1 (w:=P (un a.1) (un b.1)) (by simp[E.R,b6,a6])];rw[re (by simp[E.R,a.isLt,flag])];simp only[ra,r1,eN0,r4,r8,rh,j1c,j2c,j3c,j4c,j5c,j6c,j7c,j1,j2,j3,j4,j5,j6,j7,E.R,E.a,E.b,E.e0,E.e1,pn,pp,uP,uL,k.h g,K2,show d.H.filter (λ R=>a∈R/\b∈R)=tw from rfl,K3,show d.H\tw=H' from rfl,K5 l q tw d1,K6,show tw.biUnion id\({a,b}:FN n)=tp from rfl,Km tp u v hvl htv,K8 l q H' b9 u v];rw[Ku k g c9 b7 d8,Ku k g d0 b8 e3,Ku k g c9 b8 e2,Ku k g d0 b7 d9,uSw _ _ _ _,c2,fO,fE,uL,c5,c6];rfl
     by_cases t:(∃ R∈H',({u,v}:FN n)⊆R)\/mS=0
     . exact mkU hn (by dsimp[p1S,phase1Step];simp only[g,bF,↓reduceIte,a0,a6];rw[if_pos t]) a3 (by rw[d2,oT t];rfl)
     . set a5:RS n:={unsat:=false,V:=(d.V\{a,b})\tp,F2:=(H'.filter (λ R=>(R∩tp).card=1)).image (λ R=>R\tp),H:=H'.filter (λ R=>Disjoint R tp),vw:=d.vw,ew:=d.ew,shift:=d.shift+2,multExp:=if mS=2 then d.multExp+1 else d.multExp};have hs:p1S d=a5:=by{dsimp[p1S,phase1Step];simp only[g,bF,↓reduceIte,a0,a6];rw[if_neg t]};have r:d.shift+2<=n:=by{have h1:=cSA c4;have h2:=cSA (iSI.mpr ⟨b0,sSI.mpr b1⟩:({u,v}:FN n)⊆d.V\{a,b});rw[cPR (nOL b4)] at h1;rw[cPR a2] at h2;omega};have a4:(if mS=2 then d.multExp+1 else d.multExp)<=d.shift+2:=by{have:=c3 g;split_ifs<;>omega};have c0:(if mS=2 then d.multExp+1 else d.multExp)<=n:=le_trans a4 r;have c1:=oF t;refine ⟨⟨a3,by rw[hs];exact ((fS0 _ _).trans sS0).trans a1,λ _=>by rw[hs];exact a4⟩,mkB l (d.shift+2) (if mS=2 then d.multExp+1 else d.multExp) ((d.V\{a,b})\tp) (((H'.filter (λ R=>(R∩tp).card=1)).image (λ R=>R\tp))) (H'.filter (λ R=>Disjoint R tp)) (q6_ o) (q7_ o),?_,?_⟩
       . rw[d2,c1,sFl];rw[uS2 d.shift,hb n _ r,
          uM2 d.multExp mS,
          hb n _ c0,k.v g,k.f g,K6,K6,K7,show ([]:B)=flag false from rfl,
          K9 l q d.F2 H' b9 (λ R hR=>(hH R (mD1 hR).1).1) false u v hvl]
         simp only[bF,↓reduceIte,empty_union];rw[htv];rfl
       . rw[hs];exact mkS a5 rfl (d.shift+2) _ r c0 rfl rfl _ _ (k.V g) (k.E g)
          (λ i hi=>k.W g i (mD1 (mD1 hi).1).1) (λ i hi=>k.D g i (mD1 (mD1 hi).1).1)
          (λ i hi j hj hij=>k.e g i (mD1 (mD1 hi).1).1 j (mD1 (mD1 hj).1).1 hij)
lemma Kf {n} (hn:2<=n) (l:LP n) (y:LN n) (d:RS n) (sb:B) (hP:P2.z9 (hM0 n l y) (o0 y) d/\d.H⊆P3 l/\(d.unsat=false->d.multExp<=d.shift)) (k:SM l d sb):(P2.z9 (hM0 n l y) (o0 y) (p2S d)/\(p2S d).H⊆P3 l/\((p2S d).unsat=false->(p2S d).multExp<=(p2S d).shift))/\ ∃ stB',Dh.R (P (pE l y) sb)=stB'/\SM l (p2S d) stB':=by
 rcases hP with ⟨a5,a2,c3⟩;have b6:=(P2.V2 (hM0 n l y) (o0 y) d a5).1;by_cases hU:d.unsat=true
 . exact mkT (by simp[p2S,phase2Step,hU]) hU a5 a2 k (by rw[Dh,re (by simp[E.R,k.u,hU,bA,flag])];simp[E.R])
 . have g:=eF0.mpr hU;rcases a5.2 g with ⟨hB,hH,d2,_,t,_,w,c4,c5⟩;have d0:fT (q1_ sb)=un d.shift:=by{rw[(k.s g).2,fp _ _ (k.s g).1]};have a6:D0.R (P (un n) (D1.R (P (P (pE l y) (q5_ sb)) (P [] (q7_ sb)))))=
    match twinCore d.H (λ _=>true) with| some (a,b)=>P (un a.1) (un b.1)| none=>P (un n) []:=by
    rw[show ([]:B)=flag false from rfl,K1 k g a2 (λ R hR=>(hH R hR).2) false];have h1:=K0 (λ a b=>D (a<b)&&D ((d.H.filter (λ R=>a∈R/\b∈R)).card=2)) (λ _ _ h=>oDT (aT0 _ _ |>.mp h).1);simpa[Bool.and_true] using h1.trans (by congr 1;dsimp[twinCore];apply find?_congr;intro p hp;simp[(P2.z6 p).mp hp])
   have b7:Dh.R (P (pE l y) sb)=(E.S (.lt (.f .b) (.e0 (E.c .a .a))) (E.c .a .b) (.c (.p (E.c .a .id) .b) Dg)).R (P (P (pE l y) sb) (D0.R (P (un n) (D1.R (P (P (pE l y) (q5_ sb)) (P [] (q7_ sb))))))):=by{rw[Dh,rf (by simp[E.R,k.u,g,bA,flag])];exact ra1 (by simp[E.R])};cases a0:twinCore d.H (λ _=>true) with
   | none=>exact mkN (by simp[p2S,phase2Step,g,a0]) a5 a2 c3 k (by rw[b7,a6,a0,rf (by simp[E.R,flag])];simp[E.R])
   | some p=>
    rcases p with ⟨a,b⟩;obtain ⟨c6,c7,_⟩:=P2.Y7 a0;obtain ⟨R1,R2,c8,c9,_,_,_,b5,b0,b1,d3,a3,d4,d5,d6,d7,d8,d9,_⟩:=P2.Y8 d.V d.H hH d2 a b (nOL c6) c7;set tw:=d.H.filter (λ R=>a∈R/\b∈R);set H':=d.H\tw;set tp:=tw.biUnion id\({a,b}:FN n);set u:=(firstVert tp).getD a;set v:=(firstVert (tp.erase u)).getD b;set wc:=d.ew {a,u}*d.ew {b,v}+d.ew {a,v}*d.ew {b,u};have ⟨hvl,htv⟩:=Kw tp a b (by rw[d3,cPR a3]);have b8:a∈d.V:=b5 (m1);have b9:b∈d.V:=b5 (m2);have q:u∈d.V:=(mD1 d8).1;have r:v∈d.V:=(mD1 d9).1;have a7:H'⊆P3 l:=sS0.trans a2;have c0:tw⊆P3 l:=(fS0 _ _).trans a2;have hwc2:wc<=2:=by
     have h1:d.ew {a,u}<=1:=by rw[t R1 c8 {a,u} (λ x hx=>by simp only[b0,mI0,mS0] at hx ⊢;rcases hx with rfl|rfl<;>simp)];split_ifs<;>decide
     have h2:d.ew {b,v}<=1:=by rw[t R2 c9 {b,v} (λ x hx=>by simp only[b1,mI0,mS0] at hx ⊢;rcases hx with rfl|rfl<;>simp)];split_ifs<;>decide
     have h3:d.ew {a,v}<=1:=by rw[t R2 c9 {a,v} (λ x hx=>by simp only[b1,mI0,mS0] at hx ⊢;rcases hx with rfl|rfl<;>simp)];split_ifs<;>decide
     have h4:d.ew {b,u}<=1:=by rw[t R1 c8 {b,u} (λ x hx=>by simp only[b0,mI0,mS0] at hx ⊢;rcases hx with rfl|rfl<;>simp)];split_ifs<;>decide
     have:=Nat.mul_le_mul h1 h2;have:=Nat.mul_le_mul h3 h4;omega
    have hew5:d.ew {u,v}<=5:=by
     have b2:v∈d.V.filter (λ z=>z≠u):=mF0.mpr ⟨r,a3.symm⟩;have hps:w {u,v}<=2:=(single_le_sum (f:=λ z=>w {u,z}) (λ _ _=>nZL _) b2).trans (by have:=c4 u q;omega)
     have:=c5 u q v r a3;omega
    have a8:d.shift+1<=n:=by{have:=cSA b5;rw[cPR (nOL c6)] at this;omega};set nB:=D (∀ R∈H',¬(({u,v}:FN n)⊆R));set o:Fin n->Fin n->B:=λ i j=>if nB=true/\(i=u/\j=v\/i=v/\j=u) then padW (un (5*n*n)) (fT (gS (un (5*n*n)) (un (i.1*n+j.1)) (q7_ sb))++un wc) else gS (un (5*n*n)) (un (i.1*n+j.1)) (q7_ sb);have a1:∀ i j,(o i j).length=5*n*n:=λ i j=>by dsimp[o];split_ifs;rw[hc,uL];exact h8 _ (k.E g) i j
    set a9:=(fr n).flatMap (λ i=>(fr n).flatMap (o i));set a4:RS n:={unsat:=false,V:=d.V\{a,b},F2:=∅,H:=H',vw:=d.vw,ew:=λ e=>if (∀ R∈H',¬(({u,v}:FN n)⊆R))/\e={u,v} then d.ew {u,v}+wc else d.ew e,shift:=d.shift+1,multExp:=d.multExp};have hs:p2S d=a4:=by{dsimp[p2S,phase2Step];simp only[g,bF,↓reduceIte,a0];rfl};refine ⟨⟨b6,by rw[hs];exact a7,λ _=>by rw[hs];dsimp[a4];have:=c3 g;omega⟩,mkB l (d.shift+1) d.multExp (d.V\{a,b}) ((∅:GN n)) H' (q6_ sb) a9,?_,?_⟩
    . rw[b7,a6,a0,re (by simp[E.R,a.isLt,flag])];simp only[E.R,E.a,E.b,uP];unfold Dg;simp only[ra,eN0,r8,rb,rg,rh,j1c,j2c,j3c,j5c,j6c,j7c,j1,j2,j3,j5,j6,j7,E.R,E.a,E.b,E.e0,E.e1,pn,pp,uP,uL,k.h g,K2,show d.H.filter (λ R=>a∈R/\b∈R)=tw from rfl,K3,show d.H\tw=H' from rfl,K5 l y tw c0,K6,show tw.biUnion id\({a,b}:FN n)=tp from rfl,Km tp u v hvl htv,K8 l y H' a7 u v,fN];rw[Ku k g b8 q d4,Ku k g b9 r d7,Ku k g b8 r d6,Ku k g b9 q d5];rw[show (!D (∃ R∈H',({u,v}:FN n)⊆R))=nB by rw[<-decide_not];apply dD0.mpr;simp,
       uSw _ _ _ _,
       d0,uS1 d.shift,
       hb n _ a8,(k.m g).2,k.v g,K6,h9 n,mU_ n (5*n*n)]
      rw[bs (n*(5*n*n)) _ n (λ i=>(fr n).flatMap (o i)) (λ i=>by
       simp only[rb,rg,E.R,uP,uL];refine bs (5*n*n) _ n (o i) (λ j=>?_) (a1 i);simp only[r8,r2,r1,r4,rg,E.R,E.a,E.b,E.Zu,E.Zg,uP,uL];rw[fE,fE,fE,fE,uL,uL,uL,uL,fA,fA,fO,fA];change sel (flag _) (gS (un (5*n*n)) (mulU (un i.1) (un n)++un j.1) _) (padW (un (5*n*n)) (fT (gS (un (5*n*n)) (mulU (un i.1) (un n)++un j.1) _)++un wc))=o i j;rw[h4];dsimp[o];by_cases hh:nB=true/\(i=u/\j=v\/i=v/\j=u)
       . have ht:(nB&&((D (i.1=u.1)&&D (j.1=v.1))||(D (i.1=v.1)&&D (j.1=u.1))))=true:=by{simp only[aT0,oT0,dT0,<-fI0];exact hh};rw[ht,if_pos hh];rfl
       . have hf:(nB&&((D (i.1=u.1)&&D (j.1=v.1))||(D (i.1=v.1)&&D (j.1=u.1))))=false:=by{rw[eF0];intro h;simp only[aT0,oT0,dT0,<-fI0] at h;exact hh h};rw[hf,if_neg hh];rfl)
       (λ i=>by simpa using fl (fr n) (o i) (5*n*n) (λ j _=>a1 i j))]
    . rw[hs];refine mkS a4 rfl (d.shift+1) d.multExp a8 (k.m g).1 rfl rfl _ a9 (k.V g)
       (by show ((fr n).flatMap (λ i=>(fr n).flatMap (o i))).length=_;exact (fl (fr n) (λ i=>(fr n).flatMap (o i)) (n*(5*n*n)) (λ i _=>(fl (fr n) (o i) (5*n*n) (λ j _=>a1 i j)).trans (by simp))).trans (by simp))
       (λ i hi=>k.W g i (mD1 hi).1)
       (λ i hi=>by rw[h5 o a1 i i];dsimp[o];have d1:¬(nB=true/\(i=u/\i=v\/i=v/\i=u)):=by{rintro ⟨_,⟨rfl,h⟩|⟨rfl,h⟩⟩;exact a3 h;exact a3 h.symm};simp only[d1,↓reduceIte];exact k.D g i (mD1 hi).1)
       (λ i hi j hj hij=>by
        rw[h5 o a1 i j];have b3:=(mD1 hi).1;have b4:=(mD1 hj).1;have c1:({i,j}:FN n)={u,v}↔(i=u/\j=v\/i=v/\j=u):=⟨λ h=>by
         have h1:i∈({u,v}:FN n):=h▸m1;have h2:j∈({u,v}:FN n):=h▸m2;simp only[mI0,mS0] at h1 h2;rcases h1 with rfl|rfl<;>rcases h2 with rfl|rfl
         . exact absurd rfl hij
         . exact Or.inl ⟨rfl,rfl⟩
         . exact Or.inr ⟨rfl,rfl⟩
         . exact absurd rfl hij,
         λ h=>by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;rfl;exact pair_comm _ _⟩
        dsimp[o,a4];by_cases hh:(∀ R∈H',¬(({u,v}:FN n)⊆R))/\({i,j}:FN n)={u,v}
        . have ht:nB=true/\(i=u/\j=v\/i=v/\j=u):=⟨dET hh.1,c1.mp hh.2⟩;rw[if_pos ht,if_pos hh];have c2:d.ew {u,v}+wc<=5*n*n:=by{nlinarith};refine ⟨c2,?_⟩;rw[(k.e g i b3 j b4 hij).2,fp _ _ (k.e g i b3 j b4 hij).1,hh.2,uAd _ wc];exact hb (5*n*n) _ c2
        . have hf:¬(nB=true/\(i=u/\j=v\/i=v/\j=u)):=λ h=>hh ⟨oDT h.1,c1.mpr h.2⟩;simp only[hh,hf,↓reduceIte];exact k.e g i b3 j b4 hij)
lemma Kr {n} {p:LP n} {b:RS n} {k:B} (o:SM p b k) (d:b.unsat=false) (VC:FN n) (f:VC⊆b.V) (Q_:Fin n->Bool) (w:Fin n) (m:w∈b.V\VC):let cuM:=(fr n).map (λ u=>D (u∈VC/\Q_ u=true));boundedMap Do1.R (un (5*n*n)) (P (P (un n) (q7_ k)) (P cuM (un w.1))) (un n)= un (VC.sum (λ u=>(if u∈VC/\Q_ u=true then 1 else 0)*b.ew {u,w})):=by
 intro cuM;rw[bS0,uL];have r:∀ l:List (Fin n),l.Nodup->(l.flatMap (λ u=>takeN (un (5*n*n)) (sel (bitAt (un u.1) cuM) [] ((E.ew (.q (un n)) (.q (q7_ k)) (.q (un u.1)) (.q (un w.1))).R []))))=
  un (l.toFinset.sum (λ u=>if u∈VC/\Q_ u=true then b.ew {u,w} else 0)):=by
  intro l hnd;induction l with
 | nil=>simp[un]
 | cons a l ih=>
  rcases nodup_cons.mp hnd with ⟨i,j⟩;rw[fC0,toFinset_cons,sum_insert (show a∉l.toFinset by simpa using i),ih j];dsimp[cuM];rw[bN];by_cases ha:a∈VC/\Q_ a=true
  . have g:a≠w:=λ h=>(mD1 m).2 (h▸ha.1);rw[show D (a∈VC/\Q_ a=true)=true from dET ha];simp only[ha,↓reduceIte,flag,sel,cN0];rw[Kt o d (f ha.1) (mD1 m).1 g,q12,uL,tL0 (by rw[uL];exact (o.e d a (f ha.1) w (mD1 m).1 g).1)];simp only[un,<-rA0,true_and,↓reduceIte]
  . rw[show D (a∈VC/\Q_ a=true)=false from dEF ha];simp[ha,flag,sel,q12,un]
 rw[fM n _ (λ u=>takeN (un (5*n*n)) (sel (bitAt (un u.1) cuM) [] ((E.ew (.q (un n)) (.q (q7_ k)) (.q (un u.1)) (.q (un w.1))).R [])))
  (λ _ _=>by simp[Do1,ke,E.ew,E.Zu,E.Zg,E.f5,E.R]),
  r (fr n) (nFR n)];congr 1
 rw[show (fr n).toFinset=(univ:FN n) by ext x;simp,<-sum_subset (subset_univ VC) (λ u _ d=>by simp[d])];exact sum_congr rfl (λ u d=>by by_cases s:Q_ u=true<;>simp[d,s])
set_option maxHeartbeats 400000 in
lemma Kl {n} (hn:2<=n) (t:LP n) (o:LN n) (g:RS n) (sb:B) (hP:P2.z5 (hM0 n t o) (o0 o) g/\g.H⊆P3 t/\(g.unsat=false->g.multExp<=g.shift)) (hm:SM t g sb):(P2.z5 (hM0 n t o) (o0 o) (phase3Step (o0 o) g)/\(phase3Step (o0 o) g).H⊆P3 t/\((phase3Step (o0 o) g).unsat=false->(phase3Step (o0 o) g).multExp<=(phase3Step (o0 o) g).shift))/\ ∃ stB',Dp.R (P (pE t o) sb)=stB'/\SM t (phase3Step (o0 o) g) stB':=by
 rcases hP with ⟨c5,b2,e9⟩;have a4:=(P2.V4 (hM0 n t o) (o0 o) g c5).1;by_cases hU:g.unsat=true
 . exact mkT (by simp[phase3Step,hU]) hU c5 b2 hm (by rw[Dp,re (by simp[E.R,hm.u,hU,bA,flag])];simp[E.R])
 . have y:=eF0.mpr hU;rcases c5.2 y with ⟨hB,hsv,_,hH,i3,c6,_,i4,_⟩;have f4:fT (q1_ sb)=un g.shift:=by{rw[(hm.s y).2,fp _ _ (hm.s y).1]};have f5:fT (q2_ sb)=un g.multExp:=by{rw[(hm.m y).2,fp _ _ (hm.m y).1]};have c9:hd (iB (D4.R (P (pE t o) (q5_ sb))))=match firstVert (g.H.biUnion id) with| some v=>un v.1| none=>un n:=by{rw[hm.h y,K5 t o g.H b2];exact hd1 _};have f6:Dp.R (P (pE t o) sb)=Dp0.R (P (P (pE t o) sb) (hd (iB (D4.R (P (pE t o) (q5_ sb)))))):=by{rw[Dp,rf (by simp[E.R,hm.u,y,bA,flag])];simp[E.R,E.f1]};cases a6:firstVert (g.H.biUnion id) with
   | none=>exact mkN (by simp[phase3Step,y,a6]) c5 b2 e9 hm (by rw[f6,c9,a6,Dp0,rf (by simp[E.R,flag])];simp[E.R])
   | some v=>
    have d5:v∈g.H.biUnion id:=P2.Y5 a6;obtain ⟨f0,a9,_,l6,_⟩:=P2.W8 g.H (λ R hR=>(hH R hR).1) c6 v d5;set C:=compOf g.H v;set VC:=C.biUnion id;have b0:C⊆P3 t:=a9.trans b2;have d6:VC⊆g.V:=λ x hx=>by rcases mBU.mp hx with ⟨R,c7,f2⟩;exact (hH R (a9 c7)).2 f2
    have f7:fT (eV VC)=un #VC:=ffm VC;have k5:un #C++un #C=un (2*#C):=by{simp only[un,<-rA0,two_mul]};have d7:Dp.R (P (pE t o) sb)=
     sel (flag (D (#VC<2*#C)))
      (sel (flag (D (#VC=2*#C)))
       (Do.R (P (P (P (pE t o) sb) (un v.1)) (P (pH t C) (eV VC))))
       (Dn.R (P (P (P (pE t o) sb) (un v.1)) (P (pH t C) (eV VC)))))
      (Da.R (pE t o)):=by
     rw[f6,c9,a6,Dp0,re (by simp[E.R,v.isLt,flag])];simp[E.R,hm.h y,Kg t o g.H b2 v,show compOf g.H v=C from rfl,K5 t o C b0,show C.biUnion id=VC from rfl,h3 t C b0,f7,k5]
    by_cases a7:#VC<2*#C
    . exact mkU hn (by dsimp[phase3Step];simp only[y,bF,↓reduceIte,a6];rw[if_pos a7]) a4 (by rw[d7];simp[a7,flag,sel];rfl)
    . by_cases b1:#VC=2*#C
      . have k6:∀ x,(C.filter (λ T=>x∈T)).card<=2:=λ x=>(card_le_card (filter_subset_filter _ a9)).trans (c6 x);have k7:∀ k:ℕ,let q:=(lP (o0 o))^[k] (C,true)
         q.1⊆C/\q.1.Nonempty/\(∀ R∈q.1,#R=3)/\(∀ R1∈q.1,∀ R2∈q.1,R1≠R2->(R1∩R2).card<=1)/\(∀ x,(q.1.filter (λ T=>x∈T)).card<=2)/\
         (∀ S:GN n,S.Nonempty->S⊆q.1->S≠q.1->∃ R∈q.1\S,∃ T∈S,¬Disjoint R T)/\(q.1.biUnion id).card=2*q.1.card/\
         (q.1.card+k<=#C\/q.1.filter (λ R=>(deg1 q.1 R).card=2)=∅):=by
         intro k;induction k with
        | zero=>exact ⟨Subset.rfl,f0,λ R hR=>(hH R (a9 hR)).1,λ R1 h1 R2 h2 c1=>i3 R1 (a9 h1) R2 (a9 h2) c1,k6,l6,b1,Or.inl (by simp)⟩
        | succ k ih=>
         dsimp only at ih ⊢;rw[iS0];set q:=(lP (o0 o))^[k] (C,true);rcases ih with ⟨d2,c1,h3,l7,c6,l8,l9,i5⟩;obtain ⟨i6,m0,i7,i8,i9,j8,_⟩:=P2.W4 q.1 (o0 o) g.ew c1 h3 l7 c6 l8 l9 (λ R hR e he=>i4 R (a9 (d2 hR)) e he);refine ⟨sS0.trans d2,i6,m0,i7,i8,i9,j8,?_⟩;set l:=q.1.filter (λ R=>(deg1 q.1 R).card=2);by_cases hl:l=∅
         . right;change (q.1\l).filter (λ R=>(deg1 (q.1\l) R).card=2)=∅;rw[hl,sdiff_empty];exact hl
         . rcases i5 with hle|he
           . left;have:=cP0.mpr (nonempty_iff_ne_empty.mpr hl);have:=cSA (fS0 (λ T=>(deg1 q.1 T).card=2) q.1);change (q.1\l).card+#l=q.1.card at this;change (q.1\l).card+(k+1)<=#C;omega
           . exact absurd he hl
        set d:=(lP (o0 o))^[#C] (C,true);rcases k7 #C with ⟨m3,j9,k3,_,m4,m5,k4,m6⟩;have b5:d.1⊆P3 t:=m3.trans b0;set D1:=(d.1.biUnion id).filter (λ x=>(d.1.filter (λ T=>x∈T)).card=1);have f8:D1.Nonempty:=cP0.mp (by rw[z53 d.1 k3 m4 k4];exact j9.card_pos);set r0:=(firstVert D1).getD v;have k8:r0∈D1:=P2.Z1 f8 v;have f9:(d.1.filter (λ T=>r0∈T)).card=1:=(mF1 k8).2;obtain ⟨Ru,f3⟩:=card_eq_one.mp f9;set R0:=(d.1.filter (λ T=>r0∈T)).biUnion id;have d8:R0=Ru:=by{simp[R0,f3]};have g0:Ru∈d.1.filter (λ T=>r0∈T):=f3.symm▸mSS Ru;have d9:R0∈d.1:=d8.symm▸(mF1 g0).1;have g1:(deg1 d.1 R0).card=1:=by
         have hge:1<=(deg1 d.1 R0).card:=cP0.mpr ⟨r0,mF0.mpr ⟨d8.symm▸(mF1 g0).2,f9⟩⟩;have hle2:(deg1 d.1 R0).card<=2:=P2.W2 d.1 k3 m5 k4 R0 d9;have hne2:(deg1 d.1 R0).card≠2:=λ h2=>by
          rcases m6 with hle|he
          . have:=j9.card_pos;omega
          . exact notMem_empty R0 (he▸mF0.mpr ⟨d9,h2⟩)
         omega
        obtain ⟨m7,d3,_⟩:=P2.Z5 f8;have g2:r0=m7:=by{simp[r0,d3]};set wy:=if d.2 then coreWays d.1 (o0 o) R0 else 0;have k9:R0∩D1=deg1 d.1 R0:=by{ext x;simp only[mem_inter,D1,deg1,mF0,mBU,id_eq];exact ⟨λ ⟨h1,_,h2⟩=>⟨h1,h2⟩,λ ⟨h1,h2⟩=>⟨h1,⟨R0,d9,h1⟩,h2⟩⟩};have l0:d.1\d.1.filter (λ T=>r0∈T)=d.1.erase R0:=by{rw[f3,<-d8,sdiff_singleton_eq_erase]};have l1:sel (flag d.2) [] (un (coreWays d.1 (o0 o) R0))=un wy:=by{cases h2:d.2<;>simp[wy,h2,flag,sel,un]};have g3:=fN0 wy;have g4:Dp.R (P (pE t o) sb)=
         sel (flag (D (wy=0)))
          (P [false] (P (padW (un n) (un g.shift++un #C)) (P (padW (un n) (un g.multExp++sel (flag (D (wy=2))) [] [true]))
           (P (D3.R (P (un n) (P (q3_ sb) (eV VC))))
            (P (blank (mulU (un n) (un n))) (P (D3.R (P (un t.length) (P (q5_ sb) (pH t C)))) (P (q6_ sb) (q7_ sb))))))))
          (Da.R (pE t o)):=by
         rw[d7,show D (#VC<2*#C)=false from dEF a7,show D (#VC=2*#C)=true from dET b1];simp only[flag,sel,cN0,↓reduceIte];unfold Dn;rw[ra1 (w:=P (pH t d.1) [d.2]) (by simp only[E.R,E.a,E.b,uP,Kj t o C b0];rfl)];rw[ra1 (w:=eV D1) (by
          simp only[rb,E.R,E.a,E.b,E.e0,pn,uP];refine bb _ _ (λ x=>D (x∈D1)) (λ x=>by
           simp only[r7,E.R,uP,Kh t o d.1 b5 x,fB];apply cA0 (λ b=>[b]);apply eI0.mpr;simp only[D1,mF0,mBU,id_eq,dT0];exact ⟨λ hc=>⟨by obtain ⟨T,hT⟩:=cP0.mp (by omega:0<(d.1.filter (λ T=>x∈T)).card);exact ⟨T,(mF1 hT).1,(mF1 hT).2⟩,hc⟩,And.right⟩))]
         rw[ra1 (w:=un r0.1) (by simp[E.R,E.f1,hd1,show (fr n).find? (λ x=>D (x∈D1))=firstVert D1 from rfl,d3,<-g2])];rw[ra1 (w:=pH t (d.1.filter (λ T=>r0∈T))) (by
          simp only[r3,rb,E.R,E.a,E.b,E.e0,E.e1,pn,pp,uP,fL,uL,r0.isLt,dTr,flag,sel,cN0,↓reduceIte];rw[bb _ _ (λ r=>(pH t d.1).getD r.1 false&&D (r0∈t.get r)) (λ r=>by
           simp only[r7,r2,E.R,E.pb,E.e0,E.e2,pn,pq,uP];rw[bA,uL,pbt,fA,fB]),
           h2 t d.1 (λ T=>r0∈T)])]
         rw[ra1 (w:=un wy) (by
          simp only[rb,E.R,E.a,E.b,E.e0,E.e1,pn,pp,uP,K5 t o _ ((fS0 _ _).trans b5),show (d.1.filter (λ T=>r0∈T)).biUnion id=R0 from rfl,K3,Kp,l0,k9];rw[bb _ _ (λ p=>D (p∈R0\deg1 d.1 R0)&&(o0 o (insert p (deg1 d.1 R0))&&tR (d.1.erase R0) (o0 o) p)) (λ p=>by
           simp only[r7,r2,eN0,E.R,E.e0,E.e3,pn,pk,uP,bN,Kq,Ko,Kk t o _ ((erase_subset _ _).trans b5) p,fN,fA];rw[show deg1 d.1 R0∪{p}=insert p (deg1 d.1 R0) by ext x;simp[or_comm]];by_cases hp:p∈R0\deg1 d.1 R0
           . have l2:(insert p (deg1 d.1 R0)).card=2:=by{rw[card_insert_of_notMem (mD1 hp).2,g1]};rw[Kn o _ l2];cases o0 o (insert p (deg1 d.1 R0))<;>cases tR (d.1.erase R0) (o0 o) p<;>simp[hp,(mD1 hp).1,(mD1 hp).2,flag,flagAnd,sel,flagToBit]
           . have l3:(D (p∈R0)&&!D (p∈deg1 d.1 R0))=false:=by{rw[eF0];intro h;simp only[aT0,nT0,dT0,dF0] at h;exact hp (mD0.mpr h)};simp[hp,l3,flag,flagAnd,sel,flagToBit])]
          rw[ff,show (univ.filter (λ p:Fin n=>(D (p∈R0\deg1 d.1 R0)&&(o0 o (insert p (deg1 d.1 R0))&&tR (d.1.erase R0) (o0 o) p))=true)).card=coreWays d.1 (o0 o) R0 by dsimp[coreWays];apply cA0 Finset.card;ext p;simp[aT0],
           show bitAt [] [d.2]=flag d.2 by simp[bA],l1])]
         simp only[eN0,r4,r8,j1c,j2c,j3c,j5c,j6c,j7c,j1,j2,j3,j5,j6,j7,E.R,E.a,E.b,E.e0,E.e1,pn,pp,uP,g3,fE,uL,f4,f5,h3 t C b0];rfl
        by_cases c3:wy=0
        . exact mkU hn (by dsimp[phase3Step];simp only[y,bF,↓reduceIte,a6];rw[if_neg a7,if_pos b1,if_pos c3]) a4 (by rw[g4];simp[c3,flag,sel];rfl)
        . set s3:RS n:={unsat:=false,V:=g.V\VC,F2:=∅,H:=g.H\C,vw:=g.vw,ew:=g.ew,shift:=g.shift+#C,multExp:=if wy=2 then g.multExp+1 else g.multExp};have hs:phase3Step (o0 o) g=s3:=by{dsimp[phase3Step];simp only[y,bF,↓reduceIte,a6];rw[if_neg a7,if_pos b1,if_neg c3]};have a5:g.shift+#C<=n:=by{have:=cSA d6;omega};have b4:(if wy=2 then g.multExp+1 else g.multExp)<=g.shift+#C:=by{have:=e9 y;have:=f0.card_pos;split_ifs<;>omega};have d0:(if wy=2 then g.multExp+1 else g.multExp)<=n:=le_trans b4 a5;refine ⟨⟨a4,by rw[hs];exact sS0.trans b2,λ _=>by rw[hs];exact b4⟩,mkB t (g.shift+#C) (if wy=2 then g.multExp+1 else g.multExp) (g.V\VC) ((∅:GN n)) (g.H\C) (q6_ sb) (q7_ sb),?_,?_⟩
          . rw[g4,show D (wy=0)=false from dEF c3,sFl];rw[uAd g.shift #C,hb n _ a5,
             uM2 g.multExp wy,
             hb n _ d0,hm.v y,hm.h y,K4,show (fr n).map (λ i=>D (i∈g.V)&&!D (i∈VC))=eV (g.V\VC) by apply mCL;intro i _;apply eI0.mpr;simp[mD0],
             h9 n,K3]
          . rw[hs];exact mkS s3 rfl (g.shift+#C) _ a5 d0 rfl rfl _ _ (hm.V y) (hm.E y)
             (λ i hi=>hm.W y i (mD1 hi).1) (λ i hi=>hm.D y i (mD1 hi).1)
             (λ i hi j hj a1=>hm.e y i (mD1 hi).1 j (mD1 hj).1 a1)
      . have l4:VC.Nonempty:=by obtain ⟨R,c7⟩:=f0;obtain ⟨x,f2⟩:=cP0.mp (by rw[(hH R (a9 c7)).1];decide);exact ⟨x,mBU.mpr ⟨R,c7,f2⟩⟩
        set z:=(firstVert VC).getD v;obtain ⟨m8,d4,_⟩:=P2.Z5 l4;have g5:z=m8:=by{simp[z,d4]};set cu:Fin n->ℕ:=λ u=>if u∈VC/\tR C (o0 o) u then 1 else 0;set a0:=VC.sum cu;set b6:=(fr n).map (λ u=>D (u∈VC/\tR C (o0 o) u=true));have g6:fT b6=un a0:=by{rw[ff];apply cA0 un;rw[show a0=(VC.filter (λ u=>tR C (o0 o) u=true)).card by simp only[a0,cu,card_filter];exact sum_congr rfl (λ u y=>by simp[y])];apply cA0 Finset.card;ext u;simp};have g7:=fN0 a0;have g8:Dp.R (P (pE t o) sb)=
         Do.R (P (P (P (pE t o) sb) (un v.1)) (P (pH t C) (eV VC))):=by
         rw[d7];simp[a7,b1,flag,sel]
        have g9:Do.R (P (P (P (pE t o) sb) (un v.1)) (P (pH t C) (eV VC)))=
         Do0.R (P (P (P (P (P (P (pE t o) sb) (un v.1)) (P (pH t C) (eV VC))) (un z.1)) b6) (un a0)):=by
         unfold Do;rw[ra1 (w:=un z.1) (by simp[E.R,E.f1,hd1,show (fr n).find? (λ x=>D (x∈VC))=firstVert VC from rfl,d4,<-g5])];rw[ra1 (w:=b6) (by
          simp only[rb,E.R,E.a,E.b,E.e0,pn,uP];refine bb _ _ (λ u=>D (u∈VC/\tR C (o0 o) u=true)) (λ u=>by
           simp only[r7,r2,E.R,E.a,E.b,uP,bN,Kk t o C b0 u,fA,fB];apply cA0 (λ b=>[b]);apply eI0.mpr;simp))]
         rw[ra1 (w:=un a0) (by simp[E.R,g6])]
        by_cases c4:a0=0
        . exact mkU hn (by dsimp[phase3Step];simp only[y,bF,↓reduceIte,a6];rw[if_neg a7,if_neg b1,if_pos c4]) a4 (by rw[g8,g9,Do0,re (by simp[E.R,c4,un,flagNot,sel])];simp[E.R];rfl)
        . set s3:RS n:={unsat:=false,V:=insert z (g.V\VC),F2:=∅,H:=g.H\C,vw:=λ x=>if x=z then a0 else g.vw x,ew:=treeEw VC z cu g.ew,shift:=g.shift+#C,multExp:=g.multExp};have hs:phase3Step (o0 o) g=s3:=by{dsimp[phase3Step];simp only[y,bF,↓reduceIte,a6];rw[if_neg a7,if_neg b1,if_neg c4]};rcases a4.2 (by rw[hs]) with ⟨c2,b3,_,_,_,_,_,_,c8⟩;have a5:g.shift+#C<=n:=by{rw[hs] at c2;dsimp[s3] at c2;omega};have b7:a0<=n:=by have h1:=(single_le_sum (s:=(phase3Step (o0 o) g).V) (f:=(phase3Step (o0 o) g).vw) (λ _ _=>nZL _) (by rw[hs];exact mIS z _)).trans b3;rw[hs] at h1;simp only[s3,↓reduceIte] at h1;exact h1
          set vS:Fin n->B:=λ x=>if x=z then padU n a0 else gS (un n) (un x.1) (q6_ sb);have e4:∀ x,(vS x).length=n:=λ x=>by
           dsimp[vS];split_ifs
           . exact ha n a0 b7
           . apply h7;rw[hm.V y];have h1:x.1*n+n=(x.1+1)*n:=(by ring);have h2:(x.1+1)*n<=n*n:=mMR n x.isLt;omega
          set a3:Fin n->Fin n->B:=λ i j=>if i=j then padU (5*n*n) 0 else if i=z then padW (un (5*n*n)) (boundedMap Do1.R (un (5*n*n)) (P (P (un n) (q7_ sb)) (P b6 (un j.1))) (un n))
           else if j=z then padW (un (5*n*n)) (boundedMap Do1.R (un (5*n*n)) (P (P (un n) (q7_ sb)) (P b6 (un i.1))) (un n))
           else gS (un (5*n*n)) (un (i.1*n+j.1)) (q7_ sb)
          have b8:∀ i j,(a3 i j).length=5*n*n:=λ i j=>by dsimp[a3];split_ifs;exact ha _ 0 (nZL _);rw[hc,uL];rw[hc,uL];exact h8 _ (hm.E y) i j
          refine ⟨⟨a4,by rw[hs];exact sS0.trans b2,λ _=>by rw[hs];dsimp[s3];have:=e9 y;omega⟩,mkB t (g.shift+#C) g.multExp (insert z (g.V\VC)) ((∅:GN n)) (g.H\C) ((fr n).flatMap vS) ((fr n).flatMap (λ i=>(fr n).flatMap (a3 i))),?_,?_⟩
          . rw[g8,g9,Do0,rf (by simp[E.R,g7,c4,flag])];simp only[r3,r8,rb,rg,j1c,j2c,j3c,j5c,j6c,j7c,j1,j2,j3,j5,j6,j7,E.R,E.a,E.b,E.e0,E.e1,pn,pp,uP,uL,fL,z.isLt,dTr,flag,sel,cN0,↓reduceIte];rw[f4,f5,h3 t C b0,uAd g.shift #C,hb n _ a5,hb n _ (hm.m y).1,h9 n,hm.v y,hm.h y,K3];rw[bb _ _ (λ x=>D (x∈insert z (g.V\VC))) (λ x=>by
             simp only[r7,r1,r4,r2,eN0,E.R,E.a,E.b,uP,bN,fE,uL,fN,fA,fO,fB];apply cA0 (λ b=>[b]);apply eI0.mpr;simp[mI0,mD0,fI0])]
            rw[bs n _ n vS (λ x=>by
             simp only[r4,r8,E.R,E.a,E.b,E.Zg,uP,fE,uL,hb n a0 b7];dsimp[vS];by_cases hx:x=z
             . subst hx;simp[flag,sel]
             . have hn:x.1≠z.1:=λ h=>hx (Fin.ext h);simp[hx,hn,flag,sel];rfl) e4]
            rw[mU_ n (5*n*n)];rw[bs (n*(5*n*n)) _ n (λ i=>(fr n).flatMap (a3 i)) (λ i=>by
             simp only[rb,rg,E.R,uP,uL];refine bs (5*n*n) _ n (a3 i) (λ j=>?_) (b8 i);simp only[r4,r8,rb,rg,E.R,E.a,E.b,E.Zg,uP,fE,uL];dsimp[a3];by_cases a1:i=j
             . subst a1;simp[padU,blank,un,flag,sel]
             . have b9:i.1≠j.1:=λ h=>a1 (Fin.ext h);by_cases a2:i=z
               . subst a2;simp[a1,b9,flag,sel]
               . have d1:i.1≠z.1:=λ h=>a2 (Fin.ext h);by_cases a8:j=z
                 . subst a8;simp[a1,b9,a2,d1,flag,sel]
                 . have i0:j.1≠z.1:=λ h=>a8 (Fin.ext h);simp[a1,b9,a2,d1,a8,i0,flag,sel];exact h4 _ i j)
             (λ i=>by simpa using fl (fr n) (a3 i) (5*n*n) (λ j _=>b8 i j))]
          . rw[hs];refine mkS s3 rfl (g.shift+#C) g.multExp a5 (hm.m y).1 rfl rfl _ _
             (by exact (fl (fr n) vS n (λ x _=>e4 x)).trans (by simp))
             (by exact (fl (fr n) (λ i=>(fr n).flatMap (a3 i)) (n*(5*n*n)) (λ i _=>(fl (fr n) (a3 i) (5*n*n) (λ j _=>b8 i j)).trans (by simp))).trans (by simp))
             (λ i hi=>by
              rw[h6 vS e4 i];dsimp[vS,s3];by_cases a2:i=z
              . subst a2;simp[b7]
              . simp only[a2,↓reduceIte];exact hm.W y i (mD1 ((mI0.mp hi).resolve_left a2)).1)
             (λ i _=>by rw[h5 a3 b8 i i];simp[a3])
             (λ i hi j hj a1=>by
              rw[h5 a3 b8 i j];dsimp[s3];have c0:treeEw VC z cu g.ew {i,j}<=5*n*n:=by
               have hb:=c8 i (by rw[hs];exact hi) j (by rw[hs];exact hj) a1;have e5:=(single_le_sum (f:=(phase3Step (o0 o) g).vw) (λ _ _=>nZL _) (a:=i) (by rw[hs];exact hi)).trans b3;have e6:=(single_le_sum (f:=(phase3Step (o0 o) g).vw) (λ _ _=>nZL _) (a:=j) (by rw[hs];exact hj)).trans b3;rw[hs] at hb e5 e6;dsimp[s3] at hb e5 e6
               calc treeEw VC z cu g.ew {i,j}<=5*(if i=z then a0 else g.vw i)*(if j=z then a0 else g.vw j):=hb
                _<=5*n*n:=Nat.mul_le_mul (Nat.mul_le_mul_left 5 e5) e6
              refine ⟨c0,?_⟩;dsimp[a3];simp only[a1,↓reduceIte];have i1:∀ w:Fin n,w≠z->treeEw VC z cu g.ew {z,w}=VC.sum (λ u=>cu u*g.ew {u,w}):=λ w c1=>by
               rw[P2.X0];have i2:(({z,w}:FN n).erase z)={w}:=by{ext x;simp[mER,c1.symm]};have e7:(({z,w}:FN n).erase z).card=1:=by{rw[i2,card_singleton]};simp only[mIS,↓reduceIte,e7,↓reduceDIte];have l5:Classical.choose (card_eq_one.mp e7)=w:=by{have h:=Classical.choose_spec (card_eq_one.mp e7);exact singleton_injective (h.symm.trans i2)};rw[l5]
              by_cases a2:i=z
              . subst a2;simp only[↓reduceIte];rw[Kr hm y VC d6 (λ u=>tR C (o0 o) u) j ((mI0.mp hj).resolve_left (Ne.symm a1)),<-i1 j (Ne.symm a1)];exact hb (5*n*n) _ c0
              . by_cases a8:j=z
                . subst a8;simp only[a2,↓reduceIte];rw[Kr hm y VC d6 (λ u=>tR C (o0 o) u) i ((mI0.mp hi).resolve_left a1),pair_comm,<-i1 i a1];exact hb (5*n*n) _ (by rw[pair_comm];exact c0)
                . simp only[a2,a8,↓reduceIte];have e8:z∉({i,j}:FN n):=by{simp[Ne.symm a2,Ne.symm a8]};simp only[treeEw,e8,↓reduceIte];exact (hm.e y i (mD1 ((mI0.mp hi).resolve_left a2)).1 j (mD1 ((mI0.mp hj).resolve_left a8)).1 a1).2)
lemma fF {α:Type*} (l:List α) (p:α->Bool) (f:α->B):l.flatMap (λ x=>if p x then f x else [])=(l.filter p).flatMap f:=by
 induction l with| nil=>rfl| cons a l ih=>cases h:p a<;>simp[fC0,List.filter_cons,h,ih]
lemma fG {α:Type*} (l:List α) (f:α->B):(fr l.length).flatMap (λ i=>f (l.get i))=l.flatMap f:=by have a:l=(fr l.length).map (λ i=>l.get i):=by{apply eGE<;>simp};conv_rhs=>rw[a,flatMap_map]
lemma Kv (n:ℕ) (p_:LP n) (g_:LN n) (g:RS n) (o:B) (f:SM p_ g o):let c:Compiled n:=(if g.unsat then {k:=0,shift:=0,unsat:=true,multExp:=0,a:=Fin.elim0,w:=λ i=>i.elim0} else let d:=(fr n).filter (λ i=>D (i∈g.V))
 {k:=d.length,shift:=g.shift,unsat:=false,multExp:=g.multExp,a:=λ i=>g.vw (d.get i),w:=λ i j=>if i=j then 0 else g.ew {d.get i,d.get j}})
 Dq.R (P (pE p_ g_) o)=pC n c.k c.shift c.unsat c.multExp c.a c.w:=by
 intro c;by_cases hU:g.unsat=true
 . rw[Dq,re (by simp[E.R,f.u,hU,bA,flag])];have hc:c={k:=0,shift:=0,unsat:=true,multExp:=0,a:=Fin.elim0,w:=λ i=>i.elim0}:=by{simp[c,hU]};rw[hc];simp only[E.R,E.a,E.e0,pn,uP,pC,packCompiled,flag,un,P,fr,List.finRange_zero,List.flatMap_nil];rfl
 . have p:=eF0.mpr hU;rw[Dq,rf (by simp[E.R,f.u,p,bA,flag])];simp only[rg,j3,j1,j2,j6,j7,j3b,j1b,j2b,j6b,j7b,ri,E.R,E.a,E.b,E.e0,pn,uP,uL];set d:=(fr n).filter (λ i=>D (i∈g.V));have hc:c={k:=d.length,shift:=g.shift,unsat:=false,multExp:=g.multExp,a:=λ i=>g.vw (d.get i),w:=λ i j=>if i=j then 0 else g.ew {d.get i,d.get j}}:=by{simp[c,p,d]};have a1:fT (q3_ o)=un d.length:=by{rw[f.v p,ffm];apply cA0 un;rw[show d.length=d.toFinset.card from (toFinset_card_of_nodup ((nFR n).filter _)).symm];exact cA0 Finset.card (by ext x;simp[d])};have t:fT (q1_ o)=un g.shift:=by{rw[(f.s p).2,fp _ _ (f.s p).1]};have y:fT (q2_ o)=un g.multExp:=by{rw[(f.m p).2,fp _ _ (f.m p).1]};rw[a1,t,
    y]
   have a2:boundedMap Dq0.R (un n) (P (un n) (P (q3_ o) (q6_ o))) (un n)=(fr d.length).flatMap (λ i=>padU n (g.vw (d.get i))):=by
    rw[bS0,uL,fG d (λ x=>padU n (g.vw x)),<-fF];refine fM n _ _ (λ i hi=>?_);simp only[Dq0,E.R,E.a,E.b,E.Zg,uP,f.v p];rw[bN _ ⟨i,hi⟩];by_cases l:(⟨i,hi⟩:Fin n)∈g.V
    . simp only[l,dTr,flag,↓reduceIte,sel,cN0];change takeN (un n) (gS (un n) (un i) _)=_;rw[(f.W p ⟨i,hi⟩ l).2,q12,uL,tL0 (le_of_eq (ha n _ (f.W p ⟨i,hi⟩ l).1))]
    . simp[l,flag,sel,q12]
   have a3:boundedMap Dq1.R (mulU (un n) (un (5*n*n))) (P (un n) (P (q3_ o) (q7_ o))) (un n)=
    (fr d.length).flatMap (λ i=>(fr d.length).flatMap (λ j=>padU (5*n*n) (if i=j then 0 else g.ew {d.get i,d.get j}))):=by
    have a4:d.Nodup:=(nFR n).filter _;have z:(fr d.length).flatMap (λ i=>(fr d.length).flatMap (λ j=>padU (5*n*n) (if i=j then 0 else g.ew {d.get i,d.get j})))=
     d.flatMap (λ a=>d.flatMap (λ b=>padU (5*n*n) (if a=b then 0 else g.ew {a,b}))):=by
     rw[<-fG d];congr 1;funext i;rw[<-fG d];congr 1;funext j;simp[a4.get_inj_iff.symm]
    rw[z,bS0,uL,<-fF];refine fM n _ _ (λ i hi=>?_);simp only[Dq1,rg,E.R,E.a,E.b,uP,uL,f.v p];rw[bN _ ⟨i,hi⟩];by_cases l:(⟨i,hi⟩:Fin n)∈g.V
    . simp only[l,dTr,flag,↓reduceIte,sel,cN0];have a0:boundedMap Dq2.R (un (5*n*n)) (P (P (un n) (P (eV g.V) (q7_ o))) (un i)) (un n)=
       d.flatMap (λ b=>padU (5*n*n) (if (⟨i,hi⟩:Fin n)=b then 0 else g.ew {⟨i,hi⟩,b})):=by
       rw[bS0,uL,<-fF];refine fM n _ _ (λ j hj=>?_);simp only[Dq2,rg,E.R,E.a,E.b,E.Zg,uP,uL];rw[bN _ ⟨j,hj⟩];by_cases q:(⟨j,hj⟩:Fin n)∈g.V
       . simp only[q,dTr,flag,↓reduceIte,sel,cN0];change takeN (un (5*n*n)) (gS (un (5*n*n)) (mulU (un i) (un n)++un j) _)=_;rw[h4 _ ⟨i,hi⟩ ⟨j,hj⟩];by_cases r:(⟨i,hi⟩:Fin n)=⟨j,hj⟩
         . have a5:j=i:=(cA0 Fin.val r).symm;subst a5;rw[f.D p _ l];simp[q12,tL0 (le_of_eq (ha (5*n*n) 0 (nZL _)))]
         . rw[(f.e p _ l _ q r).2];simp[r,q12,tL0 (le_of_eq (ha (5*n*n) _ (f.e p _ l _ q r).1))]
       . simp[q,flag,sel,q12]
      rw[a0,q12,show (mulU (un n) (un (5*n*n))).length=n*(5*n*n) by simp[mulU,un]];have a6:(d.flatMap (λ b=>padU (5*n*n) (if (⟨i,hi⟩:Fin n)=b then 0 else g.ew {⟨i,hi⟩,b}))).length<=n*(5*n*n):=by
       rw[fl d _ (5*n*n) (λ b hb=>by have a7:b∈g.V:=by{simp only[d,List.mem_filter,dT0] at hb;exact hb.2};apply ha;split_ifs with h;exact nZL _;exact (f.e p _ l b a7 h).1)]
       exact mMR _ ((length_filter_le _ _).trans (by simp))
      exact tL0 a6
    . simp[l,flag,sel,q12]
   rw[a2,a3,hc];simp only[pC,P,fr,flag];rfl
theorem compileInputB_spec (n:ℕ) (hn:2<=n) (p_:LP n) (g_:LN n) (hp3:∀ R∈p_,#R<=3) (hd0:∀ i:Fin n,(p_.toFinset.filter (λ R=>#R=3/\i∈R)).card<=2):let c:=compileGraph n p_ g_;compileInputB (rI n p_ g_)=pC n c.k c.shift c.unsat c.multExp c.a c.w:=by have h0_i:=P2.W9 n p_ g_ hp3 hd0;have h0_s:(iS n p_ g_).H⊆P3 p_:=by{dsimp[iS,initState];split_ifs;simp[uS,unsatState];exact Subset.rfl};have h0_m:(iS n p_ g_).unsat=false->(iS n p_ g_).multExp<=(iS n p_ g_).shift:=by{dsimp[iS,initState];split_ifs<;>simp[uS,unsatState]};obtain ⟨_,h0e,h0sm⟩:=Kd hn p_ g_;obtain ⟨h1z,⟨h1i,h1s,h1m⟩,h1sm⟩:=Ks (pE p_ g_) Df _ p1S (Ke hn p_ g_) (iS n p_ g_) _ ⟨h0_i,h0_s,h0_m⟩ h0sm n;have h2_0i:=P2.V1 (hM0 n p_ g_) (o0 g_) _ h1i (z47 hn (hM0 n p_ g_) (o0 g_) (iS n p_ g_) h0_i).2;obtain ⟨h2z,⟨h2i,h2s,h2m⟩,h2sm⟩:=Ks (pE p_ g_) Dh _ p2S (Kf hn p_ g_) _ _ ⟨h2_0i,h1s,h1m⟩ h1sm n;have h3_0i:=P2.V3 (hM0 n p_ g_) (o0 g_) _ h2i (z50 hn (hM0 n p_ g_) (o0 g_) _ h2_0i).2;obtain ⟨h3z,_,h3s⟩:=Ks (pE p_ g_) Dp _ (phase3Step (o0 g_)) (Kl hn p_ g_) _ _ ⟨h3_0i,h2s,h2m⟩ h2sm n;have hhd:hd (rI n p_ g_)=un n:=by{unfold rI;simp only[append_assoc];exact hhd n _};unfold compileInputB Dr compileGraph;dsimp only;simp only[ra,E.R,E.a,E.b,uP,hhd,uL];rw[h0e,h1z,h2z,h3z];exact Kv n p_ g_ _ _ h3s
end P3B2
open P3B2 (compileInputB compileInputB_cpt compileInputB_spec)
end PEqualNP.Outside.L_meta_32575_aux
open PEqualNP.Outside.L_meta_32575_aux in
theorem PEqualNP.Outside.L_meta_32575 : (let header := fun j : Nat => List.replicate j true ++ [false]
let fast := fun f : List Bool → List Bool =>
  ∃ M : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f,
    ∀ i, Finite (M.tm.Γ i)

let frame := fun j : Nat => j.bits.flatMap (fun b => [true,b]) ++ [false]
∃ write parity : List Bool → List Bool, fast write ∧ fast parity ∧

∀ (n : Nat), 2 ≤ n →
  ∀ (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n))),
  (∀ R ∈ pos, R.card ≤ 3) →
  (∀ i : Fin n, (pos.toFinset.filter (fun R => R.card = 3 ∧ i ∈ R)).card ≤ 2) →
  let Fn := (Fin n → Bool) → (Fin n → Bool) → Bool
  let obs := fun (f : Fn) (R S : Finset (Fin n)) =>
    f (fun i => decide (i ∈ R)) (fun j => decide (j ∈ S))
  let fits := fun f : Fn => (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size+1 ≤ 2*n ∧
    PEqualNP.Represents.Represents (fun i j : Fin n => decide (i=j)) C ∧
    ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)) ∧
    (∀ R ∈ pos, obs f R ∅ = true) ∧ (∀ z ∈ neg, obs f z.1 z.2 = false)

  let size := fun f : Fn => (Finset.univ.filter (fun z : Fin n × Fin n =>
    z.1 < z.2 ∧ obs f {z.1,z.2} ∅ = true)).card
  let hist := fun s : Nat => Nat.card {f : Fn // fits f ∧ size f = s}

  let bank := fun R : Finset (Fin n) => (List.finRange n).map (fun i => decide (i ∈ R))
  let input := header n ++ header pos.length ++ pos.flatMap bank ++
    header neg.length ++ neg.flatMap (fun z => bank z.1 ++ bank z.2)

  ∃ (k shift mult : Nat) (a : Fin k → Nat) (w : Fin k → Fin k → Nat),
    k ≤ n ∧ shift ≤ n/2 ∧ (∀ i, 1 ≤ a i ∧ a i ≤ n) ∧
    (∀ i, w i i = 0) ∧ (∀ i j, w i j = w j i ∧ w i j ≤ 5*a i*a j) ∧
    let cells := (List.finRange k).flatMap (fun i => (List.finRange k).map (fun j => (i,j)))
    let edges := cells.toFinset.filter (fun z => z.1 < z.2)
    let verts := fun z : Fin k × Fin k => ({z.1,z.2} : Finset (Fin k))
    let good := edges.powerset.filter (fun Q => ∀ g ∈ Q, ∀ h ∈ Q, g ≠ h → Disjoint (verts g) (verts h))
    write input = header k ++ frame shift ++ frame mult ++
      (List.finRange k).flatMap (fun i => frame (a i)) ++ cells.flatMap (fun z => frame (w z.1 z.2)) ∧
    parity input = (List.range (n/2+1)).map (fun s => (hist s).testBit 0) ∧
    (∀ s : Nat, hist s = if s < shift then 0 else
      mult*(good.filter (fun Q => Q.card = s-shift)).sum (fun Q =>
        ((Finset.univ \ Q.biUnion verts).prod a) * Q.prod (fun z => w z.1 z.2)))) := by
 dsimp only
 refine ⟨λ x=>P3A.writeFromCompiled (P3B2.compileInputB x),λ x=>P3A.parityFromCompiled (P3B2.compileInputB x),cpt_to_fast (Q0 P3B2.compileInputB_cpt P3A.writeFromCompiled_cpt),cpt_to_fast (Q0 P3B2.compileInputB_cpt P3A.parityFromCompiled_cpt),?_⟩
 intro n hn p g hp hd;dsimp only;set c:=P2.compileGraph n p g
 obtain ⟨hk,hsh,ha,hw0,hws,hhi⟩:=P2.compileGraph_spec n hn p g hp hd
 rw[show P2.compileGraph n p g=c from rfl] at hhi
 have haL:∀ i,c.a i<=n:=λ i=>(ha i).2
 have hwL:∀ i j,c.w i j<=5*n*n:=λ i j=>(hws i j).2.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (ha i).2) (ha j).2)
 have hr:=P3B2.compileInputB_spec n hn p g hp hd
 refine ⟨c.k,c.shift,c.mult,c.a,c.w,hk,hsh,ha,hw0,hws,?_,?_,λ s=>by rw[P0B.hist_eq_histM n hn p g s];exact hhi s⟩
 . exact hr ▸ P3A.writeFromCompiled_spec n c.k c.shift c.unsat c.multExp c.a c.w haL hwL
 . change P3A.parityFromCompiled (P3B2.compileInputB (P3B2.rI n p g))=_
   rw[hr,P3A.parityFromCompiled_spec n c.k c.shift c.unsat c.multExp c.a c.w haL hwL]
   refine List.map_congr_left λ s _=>?_
   rw[P0B.hist_eq_histM n hn p g s,hhi s]
   by_cases hs:s<c.shift;{simp[hs]};{simp only[hs,decide_false,↓reduceIte,Bool.or_false,P2.Compiled.mult];rw[P3A.mult_mul_testBit_zero];have hg:((List.finRange c.k).flatMap (λ i=>(List.finRange c.k).map (λ j=>(i,j)))).toFinset.filter (λ z=>z.1<z.2)=P1.va c.k:=by{ext ⟨i,j⟩;simp[P1.va]};exact congrArg (if (!(!c.unsat&&decide (c.multExp=0)))=true then false else ·) (by convert P1.mvBoolDet_eq_matching_parity c.a c.w (λ i j=>(hws i j).1) (s-c.shift) using 2;dsimp only[P1.goodMatchings,P1.edgeVerts];rw[show P2.L0 c.k=List.finRange c.k from rfl,hg];rfl)}
