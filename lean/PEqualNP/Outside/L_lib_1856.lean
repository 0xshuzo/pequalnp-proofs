import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_1856_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
noncomputable section
open Finset (univ)
open List (finRange replicate ofFn)
open Function (update)
open Real (sqrt exp)
open Pi (single)
open Fin (last castSucc removeNth lastCases snoc)
open Nat (clog factorial)
open Matrix (diagonal)
open Submodule (span)
open Equiv (Perm)
open Int (tdiv castRingHom)
abbrev F:=Fin
abbrev O:=Real
abbrev G:=List
abbrev J:=Bool
abbrev Z:=Gate
abbrev Fs:=Finset
abbrev Mx:=Matrix
abbrev Ow(n:Nat):=finRange n
abbrev Ox{α}(n:Nat)(a:α):=replicate n a
alias X4:=Finset.mem_filter
alias X5:=Finset.mem_univ
alias X6:=Function.update_of_ne
alias X7:=Finset.sum_congr
alias X8:=Nat.mod_eq_of_lt
alias X9:=Bool.false_eq_true
alias Y0:=List.map_congr_left
alias Y1:=Nat.pow_le_pow_right
alias Y2:=Nat.lt_two_pow_self
alias Y3:=List.length_cons
alias Y4:=List.getD_eq_getElem?_getD
alias Y5:=Nat.mul_le_mul_right
alias Y6:=List.foldl_cons
alias Y7:=Nat.lt_succ_self
alias Y8:=Function.update_self
alias Y9:=Finset.card_le_card
alias Z0:=List.map_replicate
alias Z1:=Finset.mul_sum
alias Z2:=Finset.mem_map
alias Z3:=List.mem_replicate
alias Z4:=Fin.insertNth_apply_same
alias Z5:=Finset.sum_le_sum
alias Z6:=Nat.add_zero
alias Z7:=Nat.pow_le_pow_left
alias Z8:=Finset.mem_singleton
alias Z9:=List.length_finRange
alias Aa:=Int.toNat_of_nonneg
alias Ab:=List.map_cons
alias Ac:=Finset.abs_sum_le_sum_abs
alias Ad:=Finset.sum_eq_single
alias Ae:=Nat.pow_lt_pow_right
alias Af:=List.length_map
alias Ag:=Fin.ext
alias Ah:=Pi.smul_apply
alias Ai:=Matrix.smul_mulVec
alias Aj:=Matrix.one_mulVec
alias Ak:=Finset.sum_apply
alias Al:=Finset.filter_subset
alias Am:=Finset.mem_union
alias An:=Finset.sum_eq_zero
alias Ao:=Finset.disjoint_left
alias Ap:=Finset.card_pos
alias Aq:=Finset.sum_add_distrib
alias Ar:=Finset.sum_sub_distrib
alias As:=Finset.sum_mul
alias At:=Finset.sum_const
alias Au:=Finset.sum_insert
alias Av:=Finset.sum_biUnion
alias Aw:=Finset.card_union_of_disjoint
alias Ax:=Finset.card_bij
alias Ay:=Finset.subset_univ
alias Az:=Finset.sum_le_sum_of_subset
alias Ba:=Finset.mem_biUnion
alias Bb:=Finset.sum_comm
alias Bc:=Finset.mem_range
alias Bd:=Finset.card_univ
alias Be:=Finset.sum_neg_distrib
alias Bf:=Finset.sum_nonneg
alias Bg:=Finset.notMem_empty
alias Bh:=Finset.min'_mem
alias Bi:=Finset.min'_le
alias Bj:=Finset.mem_inter
alias Bk:=Finset.not_nonempty_iff_eq_empty
alias Bl:=Finset.mem_erase
alias Bm:=Finset.mem_insert
alias Bn:=Finset.card_insert_of_notMem
alias Bo:=Finset.card_map
alias Bp:=Finset.card_le_card_of_injOn
alias Bq:=Finset.mem_coe
alias Br:=Finset.sum_filter
alias Bs:=Finset.sum_const_zero
alias Bt:=Submodule.mem_span_range_iff_exists_fun
alias Bu:=List.length_append
alias Bv:=List.length_replicate
alias Bw:=List.length_take
alias Bx:=List.length_singleton
alias By:=List.map_nil
alias Bz:=List.map_append
alias Ca:=List.mem_map
alias Cb:=List.mem_cons
alias Cc:=List.mem_append
alias Cd:=List.mem_finRange
alias Ce:=List.not_mem_nil
alias Cf:=List.getElem?_append_left
alias Cg:=List.getElem?_append_right
alias Ch:=List.getElem_map
alias Ci:=List.getElem_finRange
alias Cj:=List.foldl_nil
alias Ck:=List.foldl_append
alias Cl:=List.any_eq_false
alias Cm:=List.any_eq_true
alias Cn:=List.ofFn_succ
alias Co:=List.flatten_cons
alias Cp:=List.ext_getElem
alias Cq:=List.take_of_length_le
alias Cr:=Nat.mul_le_mul_left
alias Cs:=Nat.mul_le_mul
alias Ct:=Nat.mod_lt
alias Cu:=Nat.div_lt_of_lt_mul
alias Cv:=Nat.div_eq_of_lt
alias Cw:=Nat.add_mul_div_left
alias Cx:=Nat.add_mul_mod_self_left
alias Cy:=Nat.mul_add_mod_self_left
alias Cz:=Nat.div_add_mod
alias Da:=Nat.zero_add
alias Db:=Nat.mul_zero
alias Dc:=Nat.succ_mul
alias Dd:=Nat.add_mul
alias De:=Nat.mul_comm
alias Df:=Nat.add_comm
alias Dg:=Nat.add_assoc
alias Dh:=Nat.one_le_two_pow
alias Di:=Nat.two_pow_pos
alias Dj:=Nat.not_lt_zero
alias Dk:=Nat.pos_of_ne_zero
alias Dl:=Nat.lt_succ_iff
alias Dm:=Nat.div_lt_iff_lt_mul
alias Dn:=Nat.add_sub_cancel_left
alias Do:=Nat.cast_pow
alias Dp:=Nat.cast_ofNat
alias Dq:=Nat.eq_zero_or_pos
alias Dr:=Nat.mul_div_right
alias Ds:=Nat.lt_of_lt_of_eq
alias Dt:=Bool.not_false
alias Du:=Bool.not_true
alias Dv:=Bool.true_and
alias Dw:=Bool.false_and
alias Dx:=Bool.and_true
alias Dy:=Bool.and_false
alias Dz:=Bool.false_or
alias Ea:=Bool.or_false
alias Eb:=Bool.true_or
alias Ec:=Bool.eq_iff_iff
alias Ed:=Bool.not_eq_true'
alias Ee:=Bool.eq_false_iff
alias Ef:=Bool.eq_false_or_eq_true
alias Eg:=Matrix.mulVec_mulVec
alias Eh:=Matrix.mulVec_add
alias Ei:=Matrix.mulVec_sub
alias Ej:=Matrix.mulVec_smul
alias Ek:=Matrix.add_mulVec
alias El:=Matrix.sub_mulVec
alias Em:=Matrix.dotProduct_mulVec
alias En:=Matrix.mulVec_transpose
alias Eo:=Matrix.mul_apply
alias Ep:=Matrix.sub_apply
alias Er:=Matrix.smul_apply
alias Es:=Matrix.of_apply
alias Et:=Matrix.transpose_apply
alias Eu:=Real.sq_sqrt
alias Ev:=Real.sqrt_pos
alias Ew:=Real.exp_pos
alias Ex:=Real.exp_add
alias Ey:=Real.add_one_le_exp
alias Ez:=Int.natAbs_natCast
alias Fa:=Int.emod_nonneg
alias Fb:=Int.abs_eq_natAbs
alias Fc:=Fin.ext_iff
alias Fd:=Fin.sum_univ_succ
alias Fe:=Fin.insertNth_apply_succAbove
alias Ff:=Fin.snoc_castSucc
alias Fg:=Fin.insertNth_self_removeNth
alias Fh:=Fin.sum_univ_castSucc
alias Fi:=Equiv.apply_symm_apply
alias Fj:=Pi.neg_apply
alias Fk:=Pi.sub_apply
alias Fl:=Pi.zero_apply
alias Fm:=Option.getD_some
alias Fn:=true_and
alias Fo:=iff_true
alias Fp:=iff_false
alias Fq:=ne_eq
alias Fr:=le_trans
alias Ft:=lt_of_lt_of_le
alias Fu:=lt_of_le_of_lt
alias Fv:=le_of_lt
alias Fw:=not_lt_of_ge
alias Fx:=mul_comm
alias Fy:=add_comm
alias Fz:=mul_assoc
alias Ga:=add_assoc
alias Gb:=one_mul
alias Gc:=mul_one
alias Gd:=zero_mul
alias Gf:=mul_zero
alias Gg:=add_zero
alias Gh:=zero_add
alias Gi:=pow_one
alias Gj:=pow_zero
alias Gk:=pow_succ
alias Gl:=pow_succ'
alias Gm:=pow_add
alias Gn:=pow_mul
alias Go:=mul_pow
alias Gp:=abs_of_nonneg
alias Gq:=abs_le
alias Gr:=abs_mul
alias Gs:=abs_neg
alias Gu:=abs_nonneg
alias Gv:=decide_true
alias Gw:=decide_false
alias Gx:=decide_eq_true
alias Gy:=decide_eq_false
alias Gz:=decide_eq_true_eq
alias Ha:=of_decide_eq_true
alias Hb:=of_decide_eq_false
alias Hc:=smul_eq_mul
alias Hd:=one_ne_zero
alias He:=forall_congr'
alias Hf:=congrArg
alias Hg:=congrFun
alias Hh:=absurd
alias Hi:=le_rfl
alias Hj:=lt_trans
alias Hk:=not_true_eq_false
alias Hl:=not_false_eq_true
alias Hm:=neg_zero
alias Hn:=neg_neg
alias Ho:=mul_le_mul_of_nonneg_left
alias Hp:=mul_le_mul_of_nonneg_right
alias Hq:=mul_nonneg
alias Hr:=add_nonneg
alias Hs:=sq_nonneg
alias Ht:=div_nonneg
alias Hu:=mul_pos
alias Hv:=ne_of_gt
alias Hw:=dotProduct_add
alias Hx:=add_dotProduct
alias Hy:=dotProduct_smul
alias Hz:=smul_dotProduct
alias Ia:=dotProduct_comm
alias Ib:=div_le_div_of_nonneg_right
alias Ic:=le_div_iff₀
alias Id:=mul_lt_mul_of_pos_right
alias Ie:=mul_self_nonneg
alias If:=abs_of_pos
alias Ig:=if_pos
alias Ih:=if_neg
alias Ii:=mul_le_mul
alias Ij:=dotProduct_sub
alias Ik:=Fintype.linearIndependent_iff
alias Il:=sq_abs
alias Im:=div_mul_cancel₀
alias In:=pow_le_pow_right₀
alias Io:=pow_le_pow_left₀
alias Ip:=pow_lt_pow_right₀
alias Iq:=inv_nonneg
alias Ir:=mul_eq_zero
alias Is:=lt_of_not_ge
alias It:=inv_mul_cancel₀
alias Iu:=div_le_div_iff₀
alias Iv:=abs_lt
alias Iw:=lt_of_le_of_ne
alias Ix:=sq_pos_of_pos
alias Iy:=single_dotProduct
alias Iz:=decide_eq_decide
alias Ja:=smul_smul
alias Jb:=finrank_span_eq_card
alias Jc:=lt_or_gt_of_ne
alias Jd:=sub_dotProduct
alias Je:=div_lt_div_of_pos_right
alias Jf:=one_smul
alias Jg:=abs_div
alias Jh:=one_pow
alias Ji:=div_pow
alias Jj:=dotProduct_single
alias Jk:=mul_nonpos_of_nonneg_of_nonpos
alias Jl:=div_eq_div_iff
alias Jm:=mul_sub
alias Jn:=nsmul_eq_mul
alias Jo:=neg_div
alias Jp:=Finset.mem_product
alias Jq:=Fin.succ_injective
alias Jr:=Submodule.smul_mem
alias Js:=List.mem_of_mem_take
alias Jt:=Finset.sum_singleton
alias Ju:=Finset.card_eq_sum_ones
alias Jv:=Finset.mem_insert_self
alias Jw:=Finset.sum_div
alias Jx:=Bool.false_ne_true
alias Jy:=Int.natCast_nonneg
alias Jz:=Finset.sum_bij
alias Ka:=Fintype.card_fin
alias Kb:=List.mem_filterMap
alias Kc:=Finset.ssubset_iff_subset_ne
alias Kd:=Matrix.smul_mul
alias Ke:=Matrix.mul_smul
alias Kf:=Matrix.transpose_smul
alias Kg:=Int.emod_eq_of_lt
alias Kh:=Int.cast_natCast
alias Ki:=Finset.sum_product_right
alias Kj:=Finset.mem_insert_of_mem
alias Kk:=ZMod.natCast_eq_zero_iff
alias Kl:=Fin.removeNth_insertNth
alias Km:=Int.toNat_natCast
alias Kn:=Nat.div_div_eq_div_mul
alias Ko:=Nat.add_le_add
alias Kp:=Nat.succ_le_of_lt
alias Kq:=Matrix.exists_mulVec_eq_zero_iff
alias Kr:=Int.cast_abs
alias Ks:=Nat.le_mul_of_pos_left
alias Kt:=Int.natCast_emod
alias Ku:=Finset.mem_image
alias Kv:=Fin.sum_univ_def
alias Kw:=Matrix.mul_assoc
alias Kx:=Real.exp_nat_mul
alias Ky:=List.map_take
alias Kz:=Fin.cons_zero
alias La:=Fin.snoc_last
alias Lb:=Int.cast_zero
alias Lc:=Nat.le_of_dvd
alias Ld:=Nat.add_mod
alias Lg:=Finset.add_sum_erase
alias Lh:=Fin.succAbove_right_injective
alias Li:=Matrix.det_transpose
alias Lj:=Matrix.transpose_one
alias Lk:=RingHom.map_det
alias Ll:=Bool.eq_true_of_not_eq_false
alias Lm:=List.range_succ
alias Ln:=Nat.add_le_add_left
alias Lo:=Finset.card_lt_card
alias Lq:=Int.add_emod_right
alias Lr:=List.mem_singleton
alias Ls:=Nat.add_sub_cancel
alias Lu:=Pi.single_eq_of_ne
alias Lv:=Finset.card_image_of_injOn
alias Lw:=Finset.card_range
alias Lx:=Finset.card_erase_of_mem
alias Ly:=Matrix.mulVec_single_one
alias Lz:=List.all_eq_true
alias Ma:=List.length_eq_zero_iff
alias Mb:=Function.update_eq_self
alias Mc:=Nat.le_mul_of_pos_right
alias Md:=List.getElem_cons_zero
alias Me:=List.length_take_of_le
alias Mf:=Finset.sum_nbij
alias Mg:=Submodule.subset_span
alias Mh:=Nat.mod_mod
alias Mi:=Nat.mul_mod
alias Mj:=Int.natAbs_pos
alias Mk:=Matrix.transpose_mul
alias Ml:=Finset.single_le_sum
alias Mm:=List.take_succ_cons
alias Mn:=List.sum_cons
alias Mo:=List.map_singleton
alias Mp:=Fin.sum_univ_three
alias Mq:=Nat.sub_add_cancel
alias Mr:=ZMod.intCast_zmod_eq_zero_iff_dvd
alias Ms:=Nat.testBit_eq_decide_div_mod_eq
alias Mt:=Nat.cast_add
alias Mu:=Fin.insertNth_inj
alias Mv:=Int.cast_mul
alias Mw:=Matrix.rank_eq_finrank_span_cols
alias My:=Matrix.col_apply
alias Mz:=Finset.eq_of_subset_of_card_le
alias Na:=Nat.mod_one
alias Nb:=Nat.zero_le
alias Nc:=Finset.sum_pos'
alias Nd:=Finset.prod_pos
alias Nf:=Int.natCast_dvd
alias Ng:=Nat.min_eq_left
alias Nh:=Nat.cast_nonneg
alias Ni:=Nat.testBit_eq_false_of_lt
alias Nj:=Nat.mul_lt_mul_of_pos_left
alias Nk:=Matrix.det_mul
alias Nl:=Matrix.mul_add
alias Nm:=Matrix.one_mul
alias Nn:=List.getElem_append_right
alias No:=List.length_filterMap_le
alias Np:=List.getElem_append_left
alias Nq:=Nat.ne_of_gt
alias Nr:=Nat.cast_sum
alias Ns:=Nat.cast_one
alias Nt:=Int.cast_neg
alias Nu:=Int.cast_sum
alias Nv:=Nat.cast_sub
alias Nw:=Nat.sqrt_le'
alias Nx:=List.take_append_drop
alias Ny:=Int.ofNat_eq_natCast
alias Nz:=Fintype.card_pos_iff
alias Oa:=Nat.add_le_add_right
alias Ob:=Finset.induction_on
alias Oc:=Finset.erase_subset
alias Od:=List.nodup_finRange
alias Oe:=List.getD_cons_zero
alias Of:=List.getD_cons_succ
alias Og:=List.set_cons_zero
alias Oh:=List.set_cons_succ
alias Oi:=Nat.sub_le
alias Oj:=Finset.lt_inf'_iff
alias Ok:=Real.mul_self_sqrt
alias Ol:=Fintype.sum_equiv
alias Om:=Finset.sum_subset
alias On:=Submodule.span_le
alias Oo:=Submodule.sub_mem
alias Op:=Submodule.sum_mem
alias Oq:=List.nodup_append
alias Os:=Nat.add_sub_of_le
alias Ot:=Matrix.star_apply
alias Ou:=Function.comp_def
alias Ov:=List.getElem_take
def p5 (b:J):Nat:=if b then 1 else 0
lemma D0 (n k:Nat):n % (2*k)=n % 2+2*((n/2) % k):=by
 rcases Dq k with rfl|f
 {simp;omega}
 . have e:=Cz (n/2) k;have i:=Cz n 2;have h:n % 2<2:=Ct n (by omega);have g:(n/2) % k<k:=Ct _ f;have b:n % 2+2*((n/2) % k)<2*k:=(by omega);have d:n=2*k*((n/2)/k)+(n % 2+2*((n/2) % k)):=by linarith
   conv_lhs=>rw[d]
   rw[Cy,X8 b]
def a3:G J->Nat
 | []=>0
 | b :: bs=>p5 b+2*a3 bs
lemma k3 (bs:G J):a3 bs<2^bs.length:=by
 induction bs with
 | nil=>simp[a3]
 | cons b bs d=>
  simp only[a3,Y3,Gl];cases b <;> simp[p5] <;> omega
lemma b8 (L:Nat):a3 (Ox L false)=0:=by
 induction L with
 | zero=>rfl
 | succ L b=>simp[List.replicate_succ,a3,p5,b]
lemma R3 (bs:G J):a3 (bs.map (!·))+a3 bs=2^bs.length-1:=by
 induction bs with
 | nil=>simp[a3]
 | cons b bs e=>
  simp only[Ab,a3,Y3,Gl];have d:1<=2^bs.length:=Dh;cases b <;> simp[p5] <;> omega
lemma g9 (d e:G J):a3 (d++e)=a3 d+2^d.length*a3 e:=by
 induction d with
 | nil=>simp[a3]
 | cons b d f=>
  simp only[List.cons_append,a3,Y3,Gl];rw[f];ring
lemma v8:∀(L n:Nat),a3 (ofFn (λi:F L=>n.testBit i.val))=n % 2^L
 | 0,n=>by simp[a3,Na]
 | L+1,n=>by
  simp only[Cn,a3,Fin.val_zero,Nat.testBit_zero,Fin.val_succ];have hsub:(λi:F L=>n.testBit (i.val+1))=λi:F L=>(n/2).testBit i.val:=by funext i;rw[Nat.testBit_succ]
  rw[hsub,v8 L (n/2),Gl,D0 n (2^L)];by_cases d:n % 2=0;{simp[d,p5]};{have b:n % 2=1:=(by omega);simp[b,p5]}
lemma f6 {bs:G J}{i:Nat}(f:i<bs.length):(a3 bs).testBit i=bs[i]'f:=by
 induction bs generalizing i with
 | nil=>simp at f
 | cons b bs g=>
  cases i with
  | zero=>
   simp only[a3,Nat.testBit_zero,Md];cases b <;> simp[p5]
  | succ i=>
   have e:i<bs.length:=by simp at f;omega
   simp only[a3,Nat.testBit_succ,List.getElem_cons_succ];have d:(p5 b+2*a3 bs)/2=a3 bs:=by cases b <;> simp[p5];omega
   rw[d,g e]
lemma G5 {b d:G J}(e:b.length=d.length)(g:a3 b=a3 d):b=d:=by apply Cp e;intro i f h;rw[<-f6 f,<- f6 h,g]
lemma v9:∀(bs:G J) (L:Nat) (hlen:bs.length=L+1),bs[L]'(by rw[hlen];omega)=false->a3 (bs.take L)=a3 bs
 | [],_,hlen,_=>by simp at hlen
 | [b],0,_,hlast=>by simp only[Md] at hlast;subst hlast;rfl
 | _ :: _ :: _,0,hlen,_=>by simp at hlen
 | b :: bs,L+1,hlen,hlast=>by
  simp only[Mm,a3];have hlen':bs.length=L+1:=by simp at hlen;exact hlen
  have d:bs[L]'(by rw[hlen'];omega)=false:=(by simpa using hlast);rw[v9 bs L hlen' d]
lemma Q4 (bs:G J)(pos:Nat)(e:pos<bs.length)(b:J)(f:bs[pos]'e=false):a3 (bs.set pos b)=a3 bs+p5 b*2^pos:=by
 induction bs generalizing pos with
 | nil=>simp at e
 | cons a bs h=>
  cases pos with
  | zero=>
   simp only[Og,a3,Gj,Gc];have i:a=false:=(by simpa using f);subst i;simp[p5];ring
  | succ pos=>
   have d:pos<bs.length:=by simp at e;omega
   have g:bs[pos]'d=false:=(by simpa using f);simp only[Oh,a3,Gl];rw[h pos d g];ring
def b5 (L:Nat)(z:Int):Nat:=(z % ((2^L:Nat):Int)).toNat
lemma K8 (L:Nat)(z:Int):b5 L z<2^L:=by unfold b5;have b:(0:Int)<((2^L:Nat):Int):=(by positivity);have d:=Fa z (Hv b);have e:=Int.emod_lt_of_pos z b;omega
lemma m7 (L n:Nat):b5 L (n:Int)=n % 2^L:=by unfold b5;have:((n:Int) % ((2^L:Nat):Int))=((n % 2^L:Nat):Int):=(by exact_mod_cast (Kt n (2^L)).symm);rw[this,Km]
lemma M6 (L:Nat)(a b:Int):b5 L (a+b)=(b5 L a+b5 L b) % 2^L:=by unfold b5;have d:(0:Int)<((2^L:Nat):Int):=(by positivity);have g:=Fa a (Hv d);have f:=Fa b (Hv d);have h:(a+b) % ((2^L:Nat):Int)=(a % ((2^L:Nat):Int)+b % ((2^L:Nat):Int)) % ((2^L:Nat):Int):=Int.add_emod a b _;have e:((((a % ((2^L:Nat):Int)).toNat+(b % ((2^L:Nat):Int)).toNat) % 2^L:Nat):Int)=(a % ((2^L:Nat):Int)+b % ((2^L:Nat):Int)) % ((2^L:Nat):Int):=(by rw[Kt,Int.natCast_add,Aa g,Aa f]);omega
lemma t9 (L:Nat)(a b:Int):b5 L (a*b)=(b5 L a*b5 L b) % 2^L:=by unfold b5;have d:(0:Int)<((2^L:Nat):Int):=(by positivity);have g:=Fa a (Hv d);have f:=Fa b (Hv d);have h:(a*b) % ((2^L:Nat):Int)=(a % ((2^L:Nat):Int)*(b % ((2^L:Nat):Int))) % ((2^L:Nat):Int):=Int.mul_emod a b _;have e:((((a % ((2^L:Nat):Int)).toNat*(b % ((2^L:Nat):Int)).toNat) % 2^L:Nat):Int)=(a % ((2^L:Nat):Int)*(b % ((2^L:Nat):Int))) % ((2^L:Nat):Int):=(by rw[Kt,Int.natCast_mul,Aa g,Aa f]);omega
lemma o9 {L:Nat}(P:1<=L){a:Int}(N:|a| < (2^(L-1):Int)):(b5 L a).testBit (L-1)=decide (a<0):=by
 set b:Nat:=2^(L-1);have C:2^L=2*b:=by
  have u:L=(L-1)+1:=by omega
  conv_lhs=>rw[u,Gl]
 have f:0<b:=Di _;set P1Int:Int:=(b:Int);have B:|a| < P1Int:=by dsimp[P1Int,b];exact_mod_cast N
 have ⟨M,I⟩:=Iv.mp B;have A:b5 L a<2*b:=by rw[<-C];exact K8 L a
 have e:∀n:Nat,n<2*b->n.testBit (L-1)=decide (b<=n):=by
  intro n Q;rw[Ms];change decide ((n/b) % 2=1)=decide (b<=n);have i:=Cz n b;have H:=Ct n f;have s:n/b<2:=by
   by_contra j;have k:2*b<=b*(n/b):=by rw[De 2 b];exact Cr b (by omega)
   have y:b*(n/b)<=n:=(by omega);have D:2*b<=n:=Fr k y;omega
  have K:n/b=0\/n/b=1:=by
   rcases Dq (n/b) with x|r
   {exact Or.inl x};{exact Or.inr (Nat.le_antisymm (Dl.mp s) r)}
  rcases K with x|E
  {rw[x,Gf,Gh] at i;rw[x];have g:n<b:=(by omega);simp[Nat.not_le_of_lt g]};{rw[E,Gc] at i;rw[E];have v:b<=n:=(by omega);simp[v]}
 rw[e _ A];unfold b5;have d:((2^L:Nat):Int)=2*P1Int:=by dsimp[P1Int];exact_mod_cast C
 rw[d];by_cases w:a<0
 . have z:a % (2*P1Int)=a+2*P1Int:=by rw[<-Lq];exact Kg (by omega) (by omega)
   rw[z];have j:b<=(a+2*P1Int).toNat:=by dsimp[P1Int] at*;omega
   simp[w,j]
 . have z:a % (2*P1Int)=a:=(by exact Kg (by omega) (by omega));rw[z];have h:a.toNat<b:=by dsimp[P1Int] at*;omega
   simp[w,Nat.not_le_of_lt h]
def t6 (w:G J)(g:Z):G J:=w++[g.op.eval (g.inputs.map λi=>w.getD i false)]
lemma v5 (d:G Z)(w:G J):(d.foldl t6 w).length=w.length+d.length/\∀i < w.length,(d.foldl t6 w).getD i false=w.getD i false:=by
 induction d generalizing w with
 | nil=>simp
 | cons g d f=>
  simp only[Y6,Y3];rcases f (t6 w g) with ⟨e,b⟩;have h:(t6 w g).length=w.length+1:=(by simp[t6]);refine ⟨by omega,λi j=>?_⟩
  rw[b i (by omega)];simp[t6,Y4,Cf j]
def d4 (N:Nat)(b:G Z):Prop:=FanInTwo ⟨b,0⟩/\ReadsBack N ⟨b,0⟩
def o (b:G Z)(x:G J)(w:Nat):J:=(b.foldl t6 x).getD w false
def a9 (N:Nat)(d b:G Z):Prop:=
 d4 N b/\d.length<=b.length/\
  ∀(x:G J),x.length=N->∀w < N+d.length,o b x w=o d x w
lemma a9.refl {N:Nat}{b:G Z}(d:d4 N b):a9 N b b:=⟨d,Hi,λ_ _ _ _=>rfl⟩
lemma a9.trans {N:Nat}{d e b:G Z}(f:a9 N d e)(g:a9 N e b):a9 N d b:=
 ⟨g.1,f.2.1.trans g.2.1,λx hx w hw=>
  (g.2.2 x hx w (by have:=f.2.1;omega)).trans (f.2.2 x hx w hw)⟩
lemma P7 (N:Nat):d4 N []:=⟨λ_ hg=>by simp at hg,λ_ hj=>by simp at hj⟩
lemma i3 (N:Nat)(b:G Z)(x:G J)(d:x.length=N){w:Nat}(e:w<N):o b x w=x.getD w false:=by exact (v5 b x).2 w (d▸e)
lemma k5 {l:G Nat}{i d B:Nat}(e:∀w∈l,w<B)(f:d<B):l.getD i d<B:=by
 by_cases b:i<l.length
 . simp only[Y4,List.getElem?_eq_getElem b,Fm]
   exact e _ (List.getElem_mem b)
 . simp only[Y4,List.getElem?_eq_none (Nat.le_of_not_lt b),Option.getD_none]
   exact f
def S2 (N:Nat)(b:G Z)(g:Z):G Z × Nat:=(b++[g],N+b.length)
lemma K7 (N:Nat)(b:G Z)(C:d4 N b)(g:Z)(v:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp))(f:g.inputs.length<=2)(n:∀i∈g.inputs,i<N+b.length):
 let r:=S2 N b g
 a9 N b r.1/\r.1.length=b.length+1/\r.2=N+b.length/\
 r.2<N+r.1.length/\
 ∀(x:G J),x.length=N->
  o r.1 x r.2=g.op.eval (g.inputs.map λi=>o b x i):=by
 dsimp only[S2];have B:d4 N (b++[g]):=by
  refine ⟨?_,?_⟩
  {
 intro E u;simp only[Cc,Lr] at u;rcases u with h|rfl
 {exact C.1 E h};{exact ⟨v,f⟩}}
  {intro j H i z;simp only[Bu,Bx] at H;by_cases k:j<b.length;{have d:gateAt ⟨b++[g],0⟩ j=gateAt ⟨b,0⟩ j:=(by simp[gateAt,Y4,Cf k]);rw[d] at z;exact C.2 j k i z};{have s:j=b.length:=(by omega);subst s;have d:gateAt ⟨b++[g],0⟩ b.length=g:=(by simp[gateAt,Y4]);rw[d] at z;exact n i z}}
 have y:a9 N b (b++[g]):=by
  refine ⟨B,by simp,λx A w D=>?_⟩
  unfold o;rw[Ck];simp only[Y6,Cj];have e:(b.foldl t6 x).length=N+b.length:=(by rw[(v5 b x).1,A]);simp only[t6,Y4,Cf (e▸D)]
 refine ⟨y,by simp,rfl,by simp,λx A=>?_⟩
 unfold o;rw[Ck];simp only[Y6,Cj,t6];have e:(b.foldl t6 x).length=N+b.length:=(by rw[(v5 b x).1,A]);simp only[Y4,Cg e.le,e,Nat.sub_self,List.getElem?_cons_zero,Fm]
def i6 (N:Nat)(d:G Z)(a b:Nat):G Z × Nat:=S2 N d ⟨GateOp.and,[a,b]⟩
def D1 (N:Nat)(d:G Z)(a b:Nat):G Z × Nat:=S2 N d ⟨GateOp.or,[a,b]⟩
def q8 (N:Nat)(b:G Z)(a:Nat):G Z × Nat:=S2 N b ⟨GateOp.not,[a]⟩
lemma f5 (N:Nat)(d:G Z)(j:d4 N d)(a b:Nat)(v:a<N+d.length)(u:b<N+d.length):
 let r:=i6 N d a b
 a9 N d r.1/\r.1.length=d.length+1/\r.2<N+r.1.length/\
 ∀(x:G J),x.length=N->o r.1 x r.2=(o d x a&&o d x b):=by
 dsimp only[i6];have h:=K7 N d j ⟨GateOp.and,[a,b]⟩ (by simp) (by simp)
  (λi g=>by simp at g;rcases g with rfl|rfl <;> assumption)
 rcases h with ⟨s,k,_,f,e⟩;refine ⟨s,k,f,λx n=>?_⟩
 rw[e x n];simp[GateOp.eval]
lemma o8 (N:Nat)(d:G Z)(j:d4 N d)(a b:Nat)(v:a<N+d.length)(u:b<N+d.length):
 let r:=D1 N d a b
 a9 N d r.1/\r.1.length=d.length+1/\r.2<N+r.1.length/\
 ∀(x:G J),x.length=N->o r.1 x r.2=(o d x a||o d x b):=by
 dsimp only[D1];have h:=K7 N d j ⟨GateOp.or,[a,b]⟩ (by simp) (by simp)
  (λi g=>by simp at g;rcases g with rfl|rfl <;> assumption)
 rcases h with ⟨s,k,_,f,e⟩;refine ⟨s,k,f,λx n=>?_⟩
 rw[e x n];simp[GateOp.eval]
lemma i9 (N:Nat)(b:G Z)(g:d4 N b)(a:Nat)(s:a<N+b.length):
 let r:=q8 N b a
 a9 N b r.1/\r.1.length=b.length+1/\r.2<N+r.1.length/\
 ∀(x:G J),x.length=N->o r.1 x r.2= !(o b x a):=by
 dsimp only[q8];have h:=K7 N b g ⟨GateOp.not,[a]⟩ (by simp) (by simp)
  (λi f=>by simp at f;subst f;exact s)
 rcases h with ⟨n,j,_,e,d⟩;refine ⟨n,j,e,λx k=>?_⟩
 rw[d x k];simp[GateOp.eval]
def K0 (N:Nat)(g:G Z)(a b:Nat):G Z × Nat:=
 let e:=D1 N g a b;let f:=i6 N e.1 a b
 let d:=q8 N f.1 f.2
 i6 N d.1 e.2 d.2
lemma E6 (N:Nat)(d:G Z)(z:d4 N d)(a b:Nat)(y:a<N+d.length)(w:b<N+d.length):
 let r:=K0 N d a b
 a9 N d r.1/\r.1.length=d.length+4/\r.2<N+r.1.length/\
 ∀(x:G J),x.length=N->o r.1 x r.2=xor (o d x a) (o d x b):=by
 dsimp only[K0];rcases o8 N d z a b y w with ⟨g,H,E,s⟩;set j:=D1 N d a b;rcases f5 N j.1 g.1 a b (by omega) (by omega) with ⟨u,I,B,i⟩;set f:=i6 N j.1 a b;rcases i9 N f.1 u.1 f.2 B with ⟨k,K,D,h⟩;set v:=q8 N f.1 f.2;rcases f5 N v.1 k.1 j.2 v.2 (by omega) D with ⟨A,L,C,n⟩;refine ⟨g.trans (u.trans (k.trans A)),by omega,C,λx e=>?_⟩
 rw[n x e,(u.trans k).2.2 x e _ E,s x e,h x e,i x e,g.2.2 x e a y,g.2.2 x e b w];cases o d x a <;> cases o d x b <;> rfl
def W5 (N:Nat)(j:G Z)(a b d:Nat):G Z × Nat × Nat:=
 let e:=K0 N j a b;let g:=K0 N e.1 e.2 d;let f:=i6 N g.1 a b;let h:=i6 N f.1 e.2 d
 let i:=D1 N h.1 f.2 h.2
 (i.1,g.2,i.2)
lemma V7 (N:Nat)(e:G Z)(R:d4 N e)(a b d:Nat)(P:a<N+e.length)(Q:b<N+e.length)(L:d<N+e.length):
 let r:=W5 N e a b d
 a9 N e r.1/\r.1.length=e.length+11/\
 r.2.1<N+r.1.length/\r.2.2<N+r.1.length/\
 ∀(x:G J),x.length=N->
  p5 (o r.1 x r.2.1)+2*p5 (o r.1 x r.2.2)=
   p5 (o e x a)+p5 (o e x b)+p5 (o e x d):=by
 dsimp only[W5];rcases E6 N e R a b P Q with ⟨I,l1,M,s⟩;set g:=K0 N e a b;rcases E6 N g.1 I.1 g.2 d M (by omega) with ⟨u,l2,S,A⟩;set v:=K0 N g.1 g.2 d;rcases f5 N v.1 u.1 a b (by omega) (by omega) with ⟨w,l3,T,C⟩;set j:=i6 N v.1 a b;rcases f5 N j.1 w.1 g.2 d (by omega) (by omega) with ⟨B,l4,W,H⟩;set y:=i6 N j.1 g.2 d;rcases o8 N y.1 B.1 j.2 y.2 (by omega) W with ⟨X,l5,Y,z⟩;set D:=D1 N y.1 j.2 y.2;have i:=I.trans u;have E:=w.trans B;have k:=E.trans X;refine ⟨i.trans k,by omega,by omega,Y,λx f=>?_⟩
 have U:o D.1 x v.2=xor (xor (o e x a) (o e x b)) (o e x d):=(by rw[k.2.2 x f v.2 S,A x f,s x f,I.2.2 x f d L]);have V:o D.1 x D.2=((o e x a&&o e x b)||(xor (o e x a) (o e x b)&&o e x d)):=by
  have h:g.2<N+g.1.length:=M;have n:g.2<N+v.1.length:=by have:=u.2.1;omega
  have K:g.2<N+j.1.length:=by have:=u.2.1;have:=w.2.1;omega
  rw[z x f,B.2.2 x f j.2 T,C x f,H x f,i.2.2 x f a P,i.2.2 x f b Q,w.2.2 x f g.2 n,u.2.2 x f g.2 h,(i.trans w).2.2 x f d L,s x f]
 rw[U,V];cases o e x a <;> cases o e x b <;> cases o e x d <;> decide
def m6 (N:Nat):G Z->G Nat->G Nat->Nat->G Z × G Nat
 | gs,[],_,_=>(gs,[])
 | gs,_,[],_=>(gs,[])
 | gs,a :: as,b :: bs,cin=>
  let r1:=W5 N gs a b cin
  let d:=m6 N r1.1 as bs r1.2.2
  (d.1,r1.2.1 :: d.2)
lemma p2 (N:Nat):∀(xs ys:G Nat),xs.length=ys.length->∀(gs:G Z) (cin:Nat),d4 N gs->(∀w∈xs,w<N+gs.length)->(∀w∈ys,w<N+gs.length)->cin<N+gs.length->
 let r:=m6 N gs xs ys cin
 a9 N gs r.1/\r.1.length=gs.length+11*xs.length/\
 r.2.length=xs.length/\(∀w∈r.2,w<N+r.1.length)/\
 ∀(x:G J),x.length=N->
  a3 (r.2.map (o r.1 x))=
   (a3 (xs.map (o gs x))+a3 (ys.map (o gs x))+p5 (o gs x cin)) % 2^xs.length
 | [],[],_,gs,_,hv,_,_,_=>
  ⟨a9.refl hv,by simp[m6],by simp[m6],λ_ h=>by simp[m6] at h,
   λ_ _=>by simp[m6,a3,Na]⟩
 | [],_ :: _,hlen,_,_,_,_,_,_=>by simp at hlen
 | _ :: _,[],hlen,_,_,_,_,_,_=>by simp at hlen
 | a :: xs,b :: ys,hlen,gs,cin,hv,hxs,hys,hcin=>by
  simp only[Y3] at hlen;dsimp only[m6];rcases V7 N gs hv a b cin (hxs a (by simp)) (hys b (by simp)) hcin with
   ⟨e1,l1,ws1,wc1,ev1⟩
  set r1:=W5 N gs a b cin;rcases p2 N xs ys (by omega) r1.1 r1.2.2 e1.1
   (λw hw=>by have:=hxs w (by simp[hw]);omega)
   (λw hw=>by have:=hys w (by simp[hw]);omega) wc1 with
   ⟨e2,l2,len2,wb2,ev2⟩
  set r2:=m6 N r1.1 xs ys r1.2.2;refine ⟨e1.trans e2,by simp only[Y3];omega,by simp[len2],λw hw=>?_,λx hx=>?_⟩
  {
 simp only[Cb] at hw;rcases hw with rfl|hw
 {omega};{exact wb2 w hw}}
  {
 simp only[Ab,a3,Y3];rw[e2.2.2 x hx r1.2.1 ws1,ev2 x hx];have hxs_eq:xs.map (o r1.1 x)=xs.map (o gs x):=Y0 (λw hw=>e1.2.2 x hx w (hxs w (by simp[hw])));have hys_eq:ys.map (o r1.1 x)=ys.map (o gs x):=Y0 (λw hw=>e1.2.2 x hx w (hys w (by simp[hw])));rw[hxs_eq,hys_eq];set sa:=o gs x a;set sb:=o gs x b;set sc:=o gs x cin;set A:=a3 (xs.map (o gs x));set B:=a3 (ys.map (o gs x));have hfa:=ev1 x hx;change p5 (o r1.1 x r1.2.1)+2*p5 (o r1.1 x r1.2.2)=p5 sa+p5 sb+p5 sc at hfa;set s0:=p5 (o r1.1 x r1.2.1);set c0:=p5 (o r1.1 x r1.2.2);have hs0_lt:s0<=1:=by dsimp[s0];cases o r1.1 x r1.2.1 <;> simp[p5]
 have g:c0<=1:=by dsimp[c0];cases o r1.1 x r1.2.2 <;> simp[p5]
 have f:2^(xs.length+1)=2*2^xs.length:=Gl 2 xs.length;rw[f,D0 _ (2^xs.length)];have d:(p5 sa+2*A+(p5 sb+2*B)+p5 sc) % 2=s0:=(by omega);have e:(p5 sa+2*A+(p5 sb+2*B)+p5 sc)/2=A+B+c0:=(by omega);rw[d,e]}
def A2 (N:Nat):G Z->G Nat->G Z × G Nat
 | gs,[]=>(gs,[])
 | gs,w :: ws=>
  let r1:=q8 N gs w
  let b:=A2 N r1.1 ws
  (b.1,r1.2 :: b.2)
lemma L6 (N:Nat):∀(xs:G Nat) (gs:G Z),d4 N gs->(∀w∈xs,w<N+gs.length)->
 let r:=A2 N gs xs
 a9 N gs r.1/\r.1.length=gs.length+xs.length/\
 r.2.length=xs.length/\(∀w∈r.2,w<N+r.1.length)/\
 ∀(x:G J),x.length=N->
  r.2.map (o r.1 x)=(xs.map (o gs x)).map (!·)
 | [],gs,hv,_=>⟨a9.refl hv,by simp[A2],by simp[A2],
  λ_ h=>by simp[A2] at h,λ_ _=>by simp[A2]⟩
 | a :: xs,gs,hv,hxs=>by
  dsimp only[A2];rcases i9 N gs hv a (hxs a (by simp)) with ⟨e1,l1,w1,ev1⟩;set r1:=q8 N gs a;rcases L6 N xs r1.1 e1.1 (λw hw=>by have:=hxs w (by simp[hw]);omega) with
   ⟨e2,l2,len2,wb2,ev2⟩
  refine ⟨e1.trans e2,by simp only[Y3];omega,by simp[len2],λw hw=>?_,λx hx=>?_⟩;{simp only[Cb] at hw;rcases hw with rfl|hw;omega;exact wb2 w hw}
  {
 simp only[Ab];rw[e2.2.2 x hx r1.2 w1,ev1 x hx,ev2 x hx];congr 2
 exact Y0 (λw hw=>e1.2.2 x hx w (hxs w (by simp[hw])))}
def z5 (N:Nat)(g:G Z)(s a b:Nat):G Z × Nat:=
 let e:=q8 N g s;let f:=i6 N e.1 s a
 let d:=i6 N f.1 e.2 b
 D1 N d.1 f.2 d.2
lemma t8 (N:Nat)(d:G Z)(z:d4 N d)(s a b:Nat)(y:s<N+d.length)(I:a<N+d.length)(A:b<N+d.length):
 let r:=z5 N d s a b
 a9 N d r.1/\r.1.length=d.length+4/\r.2<N+r.1.length/\
 ∀(x:G J),x.length=N->
  o r.1 x r.2=if o d x s then o d x a else o d x b:=by
 dsimp only[z5];rcases i9 N d z s y with ⟨f,K,H,v⟩;set g:=q8 N d s;rcases f5 N g.1 f.1 s a (by omega) (by omega) with ⟨i,L,C,k⟩;set h:=i6 N g.1 s a;rcases f5 N h.1 i.1 g.2 b (by omega) (by omega) with ⟨n,M,E,j⟩;set w:=i6 N h.1 g.2 b;rcases o8 N w.1 n.1 h.2 w.2 (by omega) E with ⟨B,P,D,u⟩;refine ⟨f.trans (i.trans (n.trans B)),by omega,D,λx e=>?_⟩
 rw[u x e,n.2.2 x e h.2 C,k x e,j x e,f.2.2 x e s y,f.2.2 x e a I,i.2.2 x e g.2 H,(f.trans i).2.2 x e b A,v x e];cases o d x s <;> cases o d x a <;> cases o d x b <;> rfl
def g3 (N:Nat)(s:Nat):G Z->G Nat->G Nat->G Z × G Nat
 | gs,[],_=>(gs,[])
 | gs,_,[]=>(gs,[])
 | gs,a :: xs,b :: ys=>
  let r1:=z5 N gs s a b
  let d:=g3 N s r1.1 xs ys
  (d.1,r1.2 :: d.2)
lemma g4 (N:Nat)(s:Nat):∀(xs ys:G Nat),xs.length=ys.length->∀(gs:G Z),d4 N gs->s<N+gs.length->(∀w∈xs,w<N+gs.length)->(∀w∈ys,w<N+gs.length)->
 let r:=g3 N s gs xs ys
 a9 N gs r.1/\r.1.length=gs.length+4*xs.length/\
 r.2.length=xs.length/\(∀w∈r.2,w<N+r.1.length)/\
 ∀(x:G J),x.length=N->
  r.2.map (o r.1 x)=if o gs x s then xs.map (o gs x) else ys.map (o gs x)
 | [],[],_,gs,hv,_,_,_=>⟨a9.refl hv,by simp[g3],by simp[g3],
  λ_ h=>by simp[g3] at h,λ_ _=>by simp[g3]⟩
 | [],_ :: _,hlen,_,_,_,_,_=>by simp at hlen
 | _ :: _,[],hlen,_,_,_,_,_=>by simp at hlen
 | a :: xs,b :: ys,hlen,gs,hv,hs,hxs,hys=>by
  simp only[Y3] at hlen;dsimp only[g3];rcases t8 N gs hv s a b hs (hxs a (by simp)) (hys b (by simp)) with ⟨e1,l1,w1,ev1⟩;set r1:=z5 N gs s a b;rcases g4 N s xs ys (by omega) r1.1 e1.1 (by omega)
   (λw hw=>by have:=hxs w (by simp[hw]);omega)
   (λw hw=>by have:=hys w (by simp[hw]);omega) with ⟨e2,l2,len2,wb2,ev2⟩
  refine ⟨e1.trans e2,by simp only[Y3];omega,by simp[len2],λw hw=>?_,λx hx=>?_⟩;{simp only[Cb] at hw;rcases hw with rfl|hw;omega;exact wb2 w hw};{simp only[Ab];rw[e2.2.2 x hx r1.2 w1,ev1 x hx,ev2 x hx,e1.2.2 x hx s hs];have hxs_eq:xs.map (o r1.1 x)=xs.map (o gs x):=Y0 (λw hw=>e1.2.2 x hx w (hxs w (by simp[hw])));have hys_eq:ys.map (o r1.1 x)=ys.map (o gs x):=Y0 (λw hw=>e1.2.2 x hx w (hys w (by simp[hw])));rw[hxs_eq,hys_eq];cases o gs x s <;> rfl}
def G8 (N:Nat):G Z->Nat->G Nat->G Z × Nat
 | gs,acc,[]=>(gs,acc)
 | gs,acc,w :: ws=>
  let r1:=i6 N gs acc w
  G8 N r1.1 r1.2 ws
lemma J0 (N:Nat):∀(ws:G Nat) (gs:G Z) (acc:Nat),d4 N gs->acc<N+gs.length->(∀w∈ws,w<N+gs.length)->
 let r:=G8 N gs acc ws
 a9 N gs r.1/\r.1.length=gs.length+ws.length/\r.2<N+r.1.length/\
 ∀(x:G J),x.length=N->
  o r.1 x r.2=(o gs x acc&&ws.all (λw=>o gs x w))
 | [],gs,acc,hv,hacc,_=>⟨a9.refl hv,by simp[G8],hacc,λ_ _=>by simp[G8]⟩
 | w :: ws,gs,acc,hv,hacc,hws=>by
  dsimp only[G8];rcases f5 N gs hv acc w hacc (hws w (by simp)) with ⟨e1,l1,w1,ev1⟩;set r1:=i6 N gs acc w;rcases J0 N ws r1.1 r1.2 e1.1 w1 (λu hu=>by have:=hws u (by simp[hu]);omega) with
   ⟨e2,l2,w2,ev2⟩
  refine ⟨e1.trans e2,by simp only[Y3];omega,w2,λx hx=>?_⟩
  rw[ev2 x hx,ev1 x hx];have hall:ws.all (λu=>o r1.1 x u)=ws.all (λu=>o gs x u):=by rw[Ec,Lz,Lz];constructor <;> (intro h u hu;have:=h u hu;first|(rw[e1.2.2 x hx u (hws u (by simp[hu]))] at this;exact this)|(rw[e1.2.2 x hx u (hws u (by simp[hu]))];exact this))
  rw[hall,List.all_cons,Bool.and_assoc]
def y4 (N:Nat):G Z->Nat->G Nat->G Z × Nat
 | gs,acc,[]=>(gs,acc)
 | gs,acc,w :: ws=>
  let r1:=D1 N gs acc w
  y4 N r1.1 r1.2 ws
lemma x9 (N:Nat):∀(ws:G Nat) (gs:G Z) (acc:Nat),d4 N gs->acc<N+gs.length->(∀w∈ws,w<N+gs.length)->
 let r:=y4 N gs acc ws
 a9 N gs r.1/\r.1.length=gs.length+ws.length/\r.2<N+r.1.length/\
 ∀(x:G J),x.length=N->
  o r.1 x r.2=(o gs x acc||ws.any (λw=>o gs x w))
 | [],gs,acc,hv,hacc,_=>⟨a9.refl hv,by simp[y4],hacc,λ_ _=>by simp[y4]⟩
 | w :: ws,gs,acc,hv,hacc,hws=>by
  dsimp only[y4];rcases o8 N gs hv acc w hacc (hws w (by simp)) with ⟨e1,l1,w1,ev1⟩;set r1:=D1 N gs acc w;rcases x9 N ws r1.1 r1.2 e1.1 w1 (λu hu=>by have:=hws u (by simp[hu]);omega) with
   ⟨e2,l2,w2,ev2⟩
  refine ⟨e1.trans e2,by simp only[Y3];omega,w2,λx hx=>?_⟩
  rw[ev2 x hx,ev1 x hx];have hany:ws.any (λu=>o r1.1 x u)=ws.any (λu=>o gs x u):=by rw[Ec,Cm,Cm];constructor;{rintro ⟨u,hu,b⟩;exact ⟨u,hu,by rw[e1.2.2 x hx u (hws u (by simp[hu]))] at b;exact b⟩};{rintro ⟨u,hu,b⟩;exact ⟨u,hu,by rw[e1.2.2 x hx u (hws u (by simp[hu]))];exact b⟩}
  rw[hany,List.any_cons,Bool.or_assoc]
def u5 (N:Nat)(w0:Nat):G Z->G Nat->G (G Nat)->G Z × G Nat
 | gs,acc,[]=>(gs,acc)
 | gs,acc,v :: vs=>
  let r1:=m6 N gs acc v w0
  u5 N w0 r1.1 r1.2 vs
lemma F2 (N:Nat)(w0:Nat)(L:Nat):∀(vs:G (G Nat)) (gs:G Z) (acc:G Nat),d4 N gs->w0<N+gs.length->acc.length=L->(∀w∈acc,w<N+gs.length)->(∀v∈vs,v.length=L/\∀w∈v,w<N+gs.length)->
 let r:=u5 N w0 gs acc vs
 a9 N gs r.1/\r.1.length=gs.length+11*L*vs.length/\
 r.2.length=L/\(∀w∈r.2,w<N+r.1.length)/\
 ∀(x:G J),x.length=N->o gs x w0=false->
  a3 (r.2.map (o r.1 x))=
   (a3 (acc.map (o gs x))+(vs.map (λv=>a3 (v.map (o gs x)))).sum) % 2^L
 | [],gs,acc,hv,_,hacc,hacc_lt,_=>by
  refine ⟨a9.refl hv,by simp[u5],hacc,hacc_lt,λx _ _=>?_⟩
  simp only[u5,By,List.sum_nil,Z6];have hlt:=k3 (acc.map (o gs x));simp only[Af,hacc] at hlt;exact (X8 hlt).symm
 | v :: vs,gs,acc,hv,hw0,hacc,hacc_lt,hvs=>by
  dsimp only[u5];rcases hvs v (by simp) with ⟨hv_len,hv_lt⟩;rcases p2 N acc v (by omega) gs w0 hv hacc_lt hv_lt hw0 with
   ⟨e1,l1,len1,wb1,ev1⟩
  set r1:=m6 N gs acc v w0;rcases F2 N w0 L vs r1.1 r1.2 e1.1 (by omega) (by omega) wb1
   (λu hu=>⟨(hvs u (by simp[hu])).1,λw hw=>by have:=(hvs u (by simp[hu])).2 w hw;omega⟩) with
   ⟨e2,l2,len2,wb2,ev2⟩
  set r2:=u5 N w0 r1.1 r1.2 vs;refine ⟨e1.trans e2,by simp only[Y3];nlinarith,len2,wb2,λx hx hew0=>?_⟩
  rw[ev2 x hx (by rw[e1.2.2 x hx w0 hw0,hew0]),ev1 x hx,hew0,hacc];have hmap_vs:vs.map (λu=>a3 (u.map (o r1.1 x)))=vs.map (λu=>a3 (u.map (o gs x))):=by
   apply Y0;intro u hu;congr 1
   exact Y0 (λw hw=>e1.2.2 x hx w ((hvs u (by simp[hu])).2 w hw))
  rw[hmap_vs];simp only[p5,X9,↓reduceIte,Z6,Ab,Mn];rw[Ld,Mh,<- Ld,Dg]
def A8 (N:Nat)(d:G Z)(w0:Nat)(L:Nat)(b:G (G Nat)):G Z × G Nat:=u5 N w0 d (Ox L w0) b
lemma z8 (N:Nat)(b:G Z)(s:d4 N b){w0:Nat}(f:w0<N+b.length)(L:Nat)(g:G (G Nat))(j:∀v∈g,v.length=L/\∀w∈v,w<N+b.length):
 let r:=A8 N b w0 L g
 a9 N b r.1/\r.1.length=b.length+11*L*g.length/\
 r.2.length=L/\(∀w∈r.2,w<N+r.1.length)/\
 ∀(x:G J),x.length=N->o b x w0=false->
  a3 (r.2.map (o r.1 x))=
   (g.map (λv=>a3 (v.map (o b x)))).sum % 2^L:=by
 dsimp only[A8];rcases F2 N w0 L g b (Ox L w0) s f (by simp)
  (λw n=>by simp only[Z3] at n;exact n.2▸f) j with
  ⟨e,u,h,k,i⟩
 refine ⟨e,u,h,k,λx y d=>?_⟩
 rw[i x y d,Z0,d,b8,Da]
def b3 (w0 w1:Nat)(L c:Nat):G Nat:=ofFn (λi:F L=>if c.testBit i.val then w1 else w0)
lemma b6 (N:Nat)(b:G Z){w0 w1:Nat}(j:w0<N+b.length)(k:w1<N+b.length)(L c:Nat):(b3 w0 w1 L c).length=L/\(∀w∈b3 w0 w1 L c,w<N+b.length)/\∀(x:G J),o b x w0=false->o b x w1=true->a3 ((b3 w0 w1 L c).map (o b x))=c % 2^L:=by
 refine ⟨by simp[b3],?_,λx e d=>?_⟩;{intro w f;simp only[b3,List.mem_ofFn] at f;rcases f with ⟨i,rfl⟩;split_ifs <;> assumption}
 . have g:(b3 w0 w1 L c).map (o b x)=ofFn (λi:F L=>c.testBit i.val):=by
    simp only[b3,List.map_ofFn];congr 1;funext i
    by_cases h:c.testBit i.val <;> simp[h,e,d]
   rw[g,v8]
def o3 (N:Nat)(e:G Z)(w1:Nat)(f d:G Nat):G Z × G Nat:=
 let b:=A2 N e d
 m6 N b.1 f b.2 w1
lemma n5 (N:Nat)(b:G Z)(R:d4 N b){w1:Nat}(H:w1<N+b.length)(d e:G Nat)(f:d.length=e.length)(n:∀w∈d,w<N+b.length)(K:∀w∈e,w<N+b.length):
 let r:=o3 N b w1 d e
 a9 N b r.1/\r.1.length=b.length+12*d.length/\
 r.2.length=d.length/\(∀w∈r.2,w<N+r.1.length)/\
 ∀(x:G J),x.length=N->o b x w1=true->
  a3 (r.2.map (o r.1 x))=
   b5 d.length ((a3 (d.map (o b x)):Int)-(a3 (e.map (o b x)):Int)):=by
 dsimp only[o3];set L:=d.length;rcases L6 N e b R K with ⟨v,T,Q,y,P⟩;set E:=A2 N b e;rcases p2 N d E.2 (by omega) E.1 w1 v.1
  (λw C=>by have:=n w C;omega) y (by omega) with ⟨S,U,s,M,D⟩
 refine ⟨v.trans S,by omega,s,M,λx u k=>?_⟩
 rw[D x u,P x u,v.2.2 x u w1 H,k];have z:d.map (o E.1 x)=d.map (o b x):=Y0 (λw C=>v.2.2 x u w (n w C));rw[z];set A:=a3 (d.map (o b x));set B:=a3 (e.map (o b x));have g:B<2^L:=by have:=k3 (e.map (o b x));simpa[f,L] using this
 have h:=R3 (e.map (o b x));simp only[Af,<- f] at h;have j:A+a3 ((e.map (o b x)).map (!·))+p5 true=A+(2^L-B):=by simp only[p5,↓reduceIte];omega
 rw[j];change (A+(2^L-B)) % 2^L=b5 L ((A:Int)-(B:Int));have i:(((A+(2^L-B)) % 2^L:Nat):Int)=((A:Int)-(B:Int)) % ((2^L:Nat):Int):=by rw[Kt,Int.natCast_add,Int.natCast_sub (Fv g)];have I:(A:Int)+((2^L:Nat)-(B:Int))=((A:Int)-(B:Int))+((2^L:Nat):Int):=(by ring);rw[I,Lq]
 unfold b5;rw[<-i,Km]
lemma p6 (N:Nat)(e:G Z)(y:d4 N e){w1:Nat}(u:w1<N+e.length)(d g:G Nat)(j:d.length=g.length)(n:∀w∈d,w<N+e.length)(k:∀w∈g,w<N+e.length):
 let r:=o3 N e w1 d g
 ∀(x:G J) (a b:Int),x.length=N->o e x w1=true->
  a3 (d.map (o e x))=b5 d.length a->
  a3 (g.map (o e x))=b5 d.length b->
  a3 (r.2.map (o r.1 x))=b5 d.length (a-b):=by
 intro r x a b z h A B;rw[(n5 N e y u d g j n k).2.2.2.2 x z h,A,B];unfold b5;have f:(0:Int)<((2^d.length:Nat):Int):=(by positivity);have v:=Fa a (Hv f);have s:=Fa b (Hv f);have i:(((a % ((2^d.length:Nat):Int)).toNat:Int)-((b % ((2^d.length:Nat):Int)).toNat:Int)) % ((2^d.length:Nat):Int)=(a-b) % ((2^d.length:Nat):Int):=(by rw[Aa v,Aa s,Int.sub_emod,Int.emod_emod,Int.emod_emod,<- Int.sub_emod]);rw[i]
def C1 (N:Nat)(d:G Z)(w0 w1:Nat)(b:G Nat):G Z × G Nat:=o3 N d w1 (Ox b.length w0) b
lemma B5 (N:Nat)(f:G Z)(u:d4 N f){w0 w1:Nat}(s:w0<N+f.length)(k:w1<N+f.length)(d:G Nat)(j:∀w∈d,w<N+f.length):
 let r:=C1 N f w0 w1 d
 a9 N f r.1/\r.1.length=f.length+12*d.length/\
 r.2.length=d.length/\(∀w∈r.2,w<N+r.1.length)/\
 ∀(x:G J) (a:Int),x.length=N->
  o f x w0=false->o f x w1=true->
  a3 (d.map (o f x))=b5 d.length a->
  a3 (r.2.map (o r.1 x))=b5 d.length (-a):=by
 dsimp only[C1];have b:(Ox d.length w0).length=d.length:=Bv;have g:∀w∈Ox d.length w0,w<N+f.length:=λw v=>by simp only[Z3] at v;exact v.2▸s
 have e:=n5 N f u k (Ox d.length w0) d b g j;refine ⟨e.1,by rw[e.2.1,b],by rw[e.2.2.1,b],e.2.2.2.1,
  λx a z n i y=>?_⟩
 have h:a3 ((Ox d.length w0).map (o f x))=b5 (Ox d.length w0).length 0:=by rw[Z0,n,b8];simp[b5]
 have A:=p6 N f u k (Ox d.length w0) d b g j x 0 a z i h (by rw[b];exact y);simpa[b] using A
def x5 (N:Nat)(f:G Z)(w0 w1:Nat)(d:G Nat):G Z × G Nat:=
 let b:=d.getD (d.length-1) w0
 let e:=C1 N f w0 w1 d
 g3 N b e.1 e.2 d
lemma B8 (N:Nat)(e:G Z)(X:d4 N e){w0 w1:Nat}(C:w0<N+e.length)(P:w1<N+e.length)(b:G Nat)(hL:1<=b.length)(j:∀w∈b,w<N+e.length):
 let r:=x5 N e w0 w1 b
 a9 N e r.1/\r.1.length=e.length+16*b.length/\
 r.2.length=b.length/\(∀w∈r.2,w<N+r.1.length)/\
 ∀(x:G J) (a:Int),x.length=N->
  o e x w0=false->o e x w1=true->
  |a| < (2^(b.length-1):Int)->
  a3 (b.map (o e x))=b5 b.length a->
  a3 (r.2.map (o r.1 x))=a.natAbs:=by
 dsimp only[x5];set d:=b.getD (b.length-1) w0;have u:d<N+e.length:=k5 j C;rcases B5 N e X C P b j with ⟨K,l1,D,S,R⟩;set M:=C1 N e w0 w1 b;rcases g4 N d M.2 b D M.1 K.1 (by omega) S
  (λw T=>by have:=j w T;omega) with ⟨e2,l2,W,Q,L⟩
 refine ⟨K.trans e2,by omega,by omega,Q,λx a I E z s U=>?_⟩
 rw[L x I,K.2.2 x I d u];have g:o e x d=decide (a<0):=by have n:b.length-1<b.length:=(by omega);have Y:d=b[b.length-1]'n:=(by simp[d,Y4,n]);rw[Y];have A:=f6 (bs:=b.map (o e x)) (i:=b.length-1) (by simp;omega);simp only[Ch] at A;rw[<-A,U,o9 hL s]
 rw[g];have h:b.map (o M.1 x)=b.map (o e x):=Y0 (λw T=>K.2.2 x I w (j w T));have V:2^b.length=2*2^(b.length-1):=by
  have B:b.length=(b.length-1)+1:=by omega
  conv_lhs=>rw[B,Gl]
 have y:a.natAbs<2^(b.length-1):=by have k:|a| < ((2^(b.length-1):Nat):Int):=(by exact_mod_cast s);have h0:=Iv.mp k;omega
 have f:a.natAbs<2^b.length:=(by omega);by_cases H:a<0;{simp only[H,Gv,↓reduceIte];rw[R x a I E z U];have v: -a=(a.natAbs:Int):=(by omega);rw[v,m7,X8 f]};{simp only[H,Gw,X9,↓reduceIte,h,U];have v:a=(a.natAbs:Int):=(by omega);rw[v,m7,X8 f,Ez]}
def y5 (N:Nat)(f:G Z)(w0 w1:Nat)(d e:G Nat):G Z × Nat:=
 let b:=o3 N f w1 (d++[w0]) (e++[w0])
 (b.1,b.2.getD d.length w0)
lemma u9 (N:Nat)(b:G Z)(X:d4 N b){w0 w1:Nat}(I:w0<N+b.length)(S:w1<N+b.length)(d f:G Nat)(k:d.length=f.length)(R:∀w∈d,w<N+b.length)(T:∀w∈f,w<N+b.length):
 let r:=y5 N b w0 w1 d f
 a9 N b r.1/\r.1.length=b.length+12*(d.length+1)/\
 r.2<N+r.1.length/\
 ∀(x:G J),x.length=N->o b x w0=false->o b x w1=true->
  o r.1 x r.2=decide (a3 (d.map (o b x))<a3 (f.map (o b x))):=by
 dsimp only[y5];have z:(d++[w0]).length=(f++[w0]).length:=(by simp[k]);have K:∀w∈d++[w0],w<N+b.length:=λw j=>by simp at j;rcases j with j|rfl;exact R w j;exact I
 have C:∀w∈f++[w0],w<N+b.length:=λw j=>by simp at j;rcases j with j|rfl;exact T w j;exact I
 rcases n5 N b X S (d++[w0]) (f++[w0]) z K C with
  ⟨e1,W,s,V,U⟩
 set H:=o3 N b w1 (d++[w0]) (f++[w0]);refine ⟨e1,by simp only[Bu,Bx] at W;exact W,
  k5 V (by omega),λx hx u D=>?_⟩
 have v:d.length<H.2.length:=(by simp[s]);have Y:H.2.getD d.length w0=H.2[d.length]'v:=(by simp[Y4,v]);rw[Y];have E:=f6 (bs:=H.2.map (o H.1 x)) (i:=d.length) (by simp[s]);simp only[Ch] at E;rw[<-E,U x hx D];have hA:a3 ((d++[w0]).map (o b x))=a3 (d.map (o b x)):=by rw[Bz,g9];simp[a3,p5,u]
 have hB:a3 ((f++[w0]).map (o b x))=a3 (f.map (o b x)):=by rw[Bz,g9];simp[a3,p5,u]
 rw[hA,hB];have g:=k3 (d.map (o b x));have e:=k3 (f.map (o b x));simp only[Af] at g e;rw[<-k] at e;set A:=a3 (d.map (o b x));set B:=a3 (f.map (o b x));have Q:(A:Int)<((2^d.length:Nat):Int):=(by exact_mod_cast g);have P:(B:Int)<((2^d.length:Nat):Int):=(by exact_mod_cast e);have M:|(A:Int)-(B:Int)| < ((2^d.length:Nat):Int):=by rw[Iv];constructor <;> omega
 have y:|(A:Int)-(B:Int)| < (2^((d++[w0]).length-1):Int):=by simp only[Bu,Bx,Ls];exact_mod_cast M
 have n:=o9 (L:=(d++[w0]).length) (by simp) y;simp only[Bu,Bx,Ls] at n ⊢;rw[n,Iz];constructor <;> intro h <;> omega
def G6 (N:Nat)(g:G Z)(w0 w1:Nat)(b d:G Nat):G Z × Nat:=
 let h:=b.getD (b.length-1) w0;let f:=d.getD (d.length-1) w0
 let e:=o3 N g w1 (b++[h]) (d++[f])
 (e.1,e.2.getD b.length w0)
lemma B4 (N:Nat)(e:G Z)(hv:d4 N e){w0 w1:Nat}(V:w0<N+e.length)(h3:w1<N+e.length)(d n:G Nat)(hL:1<=d.length)(s:d.length=n.length)(T:∀w∈d,w<N+e.length)(h4:∀w∈n,w<N+e.length):
 let r:=G6 N e w0 w1 d n
 a9 N e r.1/\r.1.length=e.length+12*(d.length+1)/\
 r.2<N+r.1.length/\
 ∀(x:G J) (a b:Int),x.length=N->
  o e x w0=false->o e x w1=true->
  |a| < (2^(d.length-1):Int)->|b| < (2^(d.length-1):Int)->
  a3 (d.map (o e x))=b5 d.length a->
  a3 (n.map (o e x))=b5 d.length b->
  o r.1 x r.2=decide (a<b):=by
 dsimp only[G6];set Q:=d.getD (d.length-1) w0;set P:=n.getD (n.length-1) w0;have C:Q<N+e.length:=k5 T V;have A:P<N+e.length:=k5 h4 V;have y:(d++[Q]).length=(n++[P]).length:=(by simp[s]);have E:∀w∈d++[Q],w<N+e.length:=λw B=>by simp at B;rcases B with B|rfl;exact T w B;exact C
 have H:∀w∈n++[P],w<N+e.length:=λw B=>by simp at B;rcases B with B|rfl;exact h4 w B;exact A
 rcases n5 N e hv h3 (d++[Q]) (n++[P]) y E H with
  ⟨e1,l1,K,h9,_⟩
 set U:=o3 N e w1 (d++[Q]) (n++[P]);refine ⟨e1,by simp only[Bu,Bx] at l1;exact l1,
  k5 h9 (by omega),λx a b hx _ Y ha hb hA hB=>?_⟩
 have M:d.length<U.2.length:=(by simp[K]);have hg:U.2.getD d.length w0=U.2[d.length]'M:=(by simp[Y4,M]);rw[hg];have h0:=f6 (bs:=U.2.map (o U.1 x)) (i:=d.length) (by simp[K]);simp only[Ch] at h0;rw[<-h0];have f:∀(g:G Nat) (c:Int),g.length=d.length->
  |c| < (2^(d.length-1):Int)->
  a3 (g.map (o e x))=b5 d.length c->
  a3 ((g++[g.getD (g.length-1) w0]).map (o e x))=b5 (d.length+1) c:=by
  intro g c v hc hC;have X:g.length-1<g.length:=(by omega);have w4:g.getD (g.length-1) w0=g[g.length-1]'X:=(by simp[Y4,X]);have h5:o e x (g.getD (g.length-1) w0)=decide (c<0):=by rw[w4];have D:=f6 (bs:=g.map (o e x)) (i:=g.length-1) (by simp;omega);simp only[Ch] at D;rw[<-D,hC,v,o9 hL hc]
  rw[Bz,g9,hC];simp only[Ab,By,a3,Af,v,Gf,Z6];rw[<-v,h5];unfold b5;set z:Int:=((2^(d.length-1):Nat):Int);set k:Int:=((2^d.length:Nat):Int);set j:Int:=((2^(d.length+1):Nat):Int);have S:j=2*k:=by dsimp[j,k];exact_mod_cast Gl 2 d.length
  have e0:k=2*z:=by have h':d.length=(d.length-1)+1:=(by omega);dsimp[k,z];exact_mod_cast (by conv_lhs=>rw[h',Gl])
  have h8:|c| < z:=by dsimp[z];exact_mod_cast hc
  have ⟨e2,w5⟩:=Iv.mp h8;by_cases h6:c<0
  {
 have R:c % k=c+k:=by rw[<-Lq];exact Kg (by omega) (by omega)
 have u:c % j=c+j:=by rw[<-Lq];exact Kg (by omega) (by omega)
 simp only[h6,Gv,p5,↓reduceIte,Gc];rw[v,R,u];have h1:((c+k).toNat:Int)=c+k:=Aa (by omega);have h2:((c+j).toNat:Int)=c+j:=Aa (by omega);apply Int.ofNat.inj;simp only[Ny,Mt,h1,h2];have w2:((2^d.length:Nat):Int)=k:=rfl;rw[w2];linarith [S]}
  {have R:c % k=c:=Kg (by omega) (by omega);have u:c % j=c:=Kg (by omega) (by omega);simp only[h6,Gw,p5,X9,↓reduceIte,Gf,Z6];rw[v,R,u]}
 have e4:a3 ((d++[Q]).map (o e x))=b5 (d.length+1) a:=f d a rfl ha hA;have v1:a3 ((n++[P]).map (o e x))=b5 (d.length+1) b:=f n b s.symm hb hB;have hs:=p6 N e hv h3 (d++[Q]) (n++[P]) y E H x a b hx Y
  (by simpa using e4) (by simpa[s] using v1)
 simp only[Bu,Bx] at hs;rw[hs];set z:Int:=((2^(d.length-1):Nat):Int);set k:Int:=((2^d.length:Nat):Int);have e5:k=2*z:=by have h':d.length=(d.length-1)+1:=(by omega);dsimp[k,z];exact_mod_cast (by conv_lhs=>rw[h',Gl])
 have ⟨h7,w3⟩:=Iv.mp (show |a| < z by dsimp[z];exact_mod_cast ha);have ⟨v0,e3⟩:=Iv.mp (show |b| < z by dsimp[z];exact_mod_cast hb);have v2:|a-b| < (2^d.length:Int):=by
  have W:|a-b| < k:=by rw[Iv];constructor <;> omega
  exact_mod_cast W
 have I:=o9 (L:=d.length+1) (by omega) (by simpa using v2);simp only[Ls] at I;rw[I,Iz];constructor <;> intro h <;> omega
def x3 (N:Nat):G Z->G Nat->G Nat->G Z × G Nat
 | gs,[],_=>(gs,[])
 | gs,_,[]=>(gs,[])
 | gs,a :: as,b :: bs=>
  let r1:=K0 N gs a b
  let d:=x3 N r1.1 as bs
  (d.1,r1.2 :: d.2)
lemma K5 (N:Nat):∀(xs ys:G Nat),xs.length=ys.length->∀(gs:G Z),d4 N gs->(∀w∈xs,w<N+gs.length)->(∀w∈ys,w<N+gs.length)->
 let r:=x3 N gs xs ys
 a9 N gs r.1/\r.1.length=gs.length+4*xs.length/\
 r.2.length=xs.length/\(∀w∈r.2,w<N+r.1.length)/\
 ∀(x:G J),x.length=N->
  r.2.any (o r.1 x)=decide (xs.map (o gs x)≠ys.map (o gs x))
 | [],[],_,gs,hv,_,_=>⟨a9.refl hv,by simp[x3],by simp[x3],
  λ_ h=>by simp[x3] at h,λ_ _=>by simp[x3]⟩
 | [],_ :: _,hlen,_,_,_,_=>by simp at hlen
 | _ :: _,[],hlen,_,_,_,_=>by simp at hlen
 | a :: xs,b :: ys,hlen,gs,hv,hxs,hys=>by
  simp only[Y3] at hlen;dsimp only[x3];rcases E6 N gs hv a b (hxs a (by simp)) (hys b (by simp)) with ⟨e1,l1,w1,ev1⟩;set r1:=K0 N gs a b;rcases K5 N xs ys (by omega) r1.1 e1.1
   (λw hw=>by have:=hxs w (by simp[hw]);omega)
   (λw hw=>by have:=hys w (by simp[hw]);omega) with ⟨e2,l2,len2,wb2,ev2⟩
  refine ⟨e1.trans e2,by simp only[Y3];omega,by simp[len2],λw hw=>?_,λx hx=>?_⟩;{simp only[Cb] at hw;rcases hw with rfl|hw;omega;exact wb2 w hw}
  {
 simp only[List.any_cons,Ab];rw[e2.2.2 x hx r1.2 w1,ev1 x hx,ev2 x hx];have hxs_eq:xs.map (o r1.1 x)=xs.map (o gs x):=Y0 (λw hw=>e1.2.2 x hx w (hxs w (by simp[hw])));have hys_eq:ys.map (o r1.1 x)=ys.map (o gs x):=Y0 (λw hw=>e1.2.2 x hx w (hys w (by simp[hw])));rw[hxs_eq,hys_eq];by_cases hab:o gs x a=o gs x b <;>
  by_cases htl:xs.map (o gs x)=ys.map (o gs x) <;>
  simp[hab,htl]}
def m9 (N:Nat)(f:G Z)(w0:Nat)(g e:G Nat):G Z × Nat:=
 let b:=x3 N f g e
 let d:=y4 N b.1 w0 b.2
 q8 N d.1 d.2
lemma q2 (N:Nat)(b:G Z)(E:d4 N b){w0:Nat}(v:w0<N+b.length)(d e:G Nat)(f:d.length=e.length)(s:∀w∈d,w<N+b.length)(y:∀w∈e,w<N+b.length):
 let r:=m9 N b w0 d e
 a9 N b r.1/\r.1.length=b.length+5*d.length+1/\
 r.2<N+r.1.length/\
 ∀(x:G J),x.length=N->o b x w0=false->
  o r.1 x r.2=decide (a3 (d.map (o b x))=a3 (e.map (o b x))):=by
 dsimp only[m9];rcases K5 N d e f b E s y with ⟨A,M,C,k,z⟩;set i:=x3 N b d e;rcases x9 N i.2 i.1 w0 A.1 (by omega) k with ⟨D,P,I,u⟩;set B:=y4 N i.1 w0 i.2;rcases i9 N B.1 D.1 B.2 I with ⟨L,Q,K,n⟩;refine ⟨A.trans (D.trans L),by omega,K,λx j g=>?_⟩
 rw[n x j,u x j,A.2.2 x j w0 v,g,z x j,Dz];have H:(!(decide (d.map (o b x)≠e.map (o b x))))=decide (d.map (o b x)=e.map (o b x)):=by by_cases h:d.map (o b x)=e.map (o b x) <;> simp[h]
 rw[H,Iz];exact ⟨λh=>Hf a3 h,λh=>G5 (by simp[f]) h⟩
def t2 (w0:Nat)(b:G Nat):G Nat:=(w0 :: b).take b.length
lemma G4:∀(k:Nat) (bs:G J),k<=bs.length->a3 (bs.take k)=a3 bs % 2^k
 | 0,bs,_=>by simp[a3,Na]
 | k+1,[],hk=>by simp at hk
 | k+1,b :: bs,hk=>by
  have hk':k<=bs.length:=by simp at hk;omega
  simp only[Mm,a3,G4 k bs hk'];have g:=k3 bs;have d:a3 bs % 2^k<2^k:=Ct _ (by positivity);have h:p5 b<2:=by cases b <;> simp[p5]
  rw[Gl,D0 (p5 b+2*a3 bs) (2^k)];have e:(p5 b+2*a3 bs) % 2=p5 b:=(by omega);have f:(p5 b+2*a3 bs)/2=a3 bs:=(by omega);rw[e,f]
lemma I4 (N:Nat)(f:G Z)(b:Nat)(j:b<N+f.length)(e:G Nat)(h:∀w∈e,w<N+f.length):(t2 b e).length=e.length/\(∀w∈t2 b e,w<N+f.length)/\∀(x:G J),a3 ((t2 b e).map (o f x))=(p5 (o f x b)+2*a3 (e.map (o f x))) % 2^e.length:=by refine ⟨by simp[t2],λw i=>?_,λx=>?_⟩;{have d:=Js i;simp only[Cb] at d;rcases d with rfl|d;exact j;exact h w d};{simp only[t2,Ky,Ab];have g:e.length<=(o f x b :: e.map (o f x)).length:=(by simp);rw[G4 e.length _ g,a3]}
lemma K1 (N:Nat)(d:G Z){w0:Nat}(f:w0<N+d.length)(b:G Nat)(g:∀w∈b,w<N+d.length):(t2 w0 b).length=b.length/\(∀w∈t2 w0 b,w<N+d.length)/\∀(x:G J),o d x w0=false->a3 ((t2 w0 b).map (o d x))=(2*a3 (b.map (o d x))) % 2^b.length:=by
 have h:=I4 N d w0 f b g;refine ⟨h.1,h.2.1,λx e=>?_⟩
 simpa[e,p5] using h.2.2 x
def G7 (N w0:Nat):G Z->G Nat->G Nat->G Nat->G Z × G Nat
 | gs,acc,_,[]=>(gs,acc)
 | gs,acc,curX,y :: ys=>
  let rMux:=g3 N y gs curX (Ox curX.length w0)
  let b:=m6 N rMux.1 acc rMux.2 w0
  G7 N w0 b.1 b.2 (t2 w0 curX) ys
lemma S8 (N w0 L:Nat):∀(ys:G Nat) (gs:G Z) (acc curX:G Nat),d4 N gs->w0<N+gs.length->acc.length=L->curX.length=L->(∀w∈acc,w<N+gs.length)->(∀w∈curX,w<N+gs.length)->(∀w∈ys,w<N+gs.length)->
 let r:=G7 N w0 gs acc curX ys
 a9 N gs r.1/\r.1.length=gs.length+15*L*ys.length/\
 r.2.length=L/\(∀w∈r.2,w<N+r.1.length)/\
 ∀(x:G J),x.length=N->o gs x w0=false->
  a3 (r.2.map (o r.1 x))=
   (a3 (acc.map (o gs x))+
    a3 (curX.map (o gs x))*a3 (ys.map (o gs x))) % 2^L:=by
 intro ys
 induction ys with
 | nil=>
  intro gs acc curX R _ f _ d _ _;refine ⟨a9.refl R,by simp[G7],f,d,λx _ _=>?_⟩
  simp only[G7,By,a3,Gf,Z6];have K:=k3 (acc.map (o gs x));simp only[Af,f] at K;exact (X8 K).symm
 | cons y ys ih=>
  intro gs acc curX R v f C d g k;dsimp only[G7];have M:curX.length=(Ox curX.length w0).length:=(by simp);have H:∀w∈Ox curX.length w0,w<N+gs.length:=λw i=>by simp only[Z3] at i;exact i.2▸v
  rcases g4 N y curX (Ox curX.length w0) M gs R (k y (by simp))
   g H with ⟨Q,l1,h1,W,V⟩
  set e:=g3 N y gs curX (Ox curX.length w0);rcases p2 N acc e.2 (by omega) e.1 w0 Q.1
   (λw i=>by have:=d w i;omega) W (by omega) with ⟨e2,l2,I,U,T⟩
  set b:=m6 N e.1 acc e.2 w0;have E:=K1 N b.1 (w0:=w0) (by omega) curX (λw i=>by have:=g w i;omega);rcases ih b.1 b.2 (t2 w0 curX) e2.1 (by omega) (I.trans f) (by rw[E.1,C]) U E.2.1
   (λw i=>by have:=k w (by simp[i]);omega) with ⟨e3,l3,P,S,h0⟩
  refine ⟨Q.trans (e2.trans e3),by simp only[Y3];nlinarith,P,S,λx u h=>?_⟩
  have B:=Q.trans e2;rw[h0 x u (by rw[B.2.2 x u w0 v,h]),T x u,V x u];rw[Q.2.2 x u w0 v,h,f];have n:acc.map (o e.1 x)=acc.map (o gs x):=Y0 (λw i=>Q.2.2 x u w (d w i));have j:curX.map (o b.1 x)=curX.map (o gs x):=Y0 (λw i=>B.2.2 x u w (g w i));have z:a3 ((t2 w0 curX).map (o b.1 x))=(2*a3 (curX.map (o gs x))) % 2^L:=(by rw[E.2.2 x (by rw[B.2.2 x u w0 v,h]),j,C]);have s:ys.map (o b.1 x)=ys.map (o gs x):=Y0 (λw i=>B.2.2 x u w (k w (by simp[i])));rw[n,z,s];have D:a3 ((Ox curX.length w0).map (o gs x))=0:=(by rw[Z0,h,b8]);simp only[p5,X9,↓reduceIte,Z6,Ab,a3];set A:=a3 (acc.map (o gs x));set X:=a3 (curX.map (o gs x));set Y:=a3 (ys.map (o gs x));cases o gs x y
  {simp only[X9,↓reduceIte,D,Z6,p5,Da];rw[Ld,Mh,Mi,Mh,<- Mi,<- Ld];congr 1;ring};{simp only[↓reduceIte,p5];rw[Ld,Mh,Mi,Mh,<- Mi,<- Ld];congr 1;ring}
def u7 (N:Nat)(e:G Z)(w0:Nat)(b d:G Nat):G Z × G Nat:=G7 N w0 e (Ox b.length w0) b d
lemma p3 (N:Nat)(b:G Z)(s:d4 N b){w0:Nat}(g:w0<N+b.length)(d f:G Nat)(i:d.length=f.length)(k:∀w∈d,w<N+b.length)(j:∀w∈f,w<N+b.length):
 let r:=u7 N b w0 d f
 a9 N b r.1/\r.1.length=b.length+15*d.length*d.length/\
 r.2.length=d.length/\(∀w∈r.2,w<N+r.1.length)/\
 ∀(x:G J),x.length=N->o b x w0=false->
  a3 (r.2.map (o r.1 x))=
   (a3 (d.map (o b x))*a3 (f.map (o b x))) % 2^d.length:=by
 dsimp only[u7];have h:=S8 N w0 d.length f b (Ox d.length w0) d s g
  (by simp) rfl (λw n=>by simp at n;exact n.2▸g) k j
 refine ⟨h.1,by rw[h.2.1,i],h.2.2.1,h.2.2.2.1,λx u e=>?_⟩
 rw[h.2.2.2.2 x u e,Z0,e,b8,Da]
def o2:G J->Nat:=List.foldl (λacc b=>2*acc+p5 b) 0
lemma F6 (i g:G J):o2 (i++g)=2^g.length*o2 i+o2 g:=by
 unfold o2;rw[Ck];have f:∀(l:G J) (d:Nat),List.foldl (λe b=>2*e+p5 b) d l=2^l.length*d+List.foldl (λe b=>2*e+p5 b) 0 l:=by
  intro l
  induction l with
  | nil=>intro d;simp
  | cons a l h=>
   intro d;simp only[Y6,Y3,Db,Da];rw[h (2*d+p5 a),h (p5 a),Gl];ring
 exact f g _
lemma M4 (bs:G J):o2 bs.reverse=a3 bs:=by
 induction bs with
 | nil=>simp[o2,a3]
 | cons a bs b=>
  simp only[List.reverse_cons,F6,Bx,Gi,a3,b];simp[o2,p5];ring
def H9 (N w0 w1:Nat)(k:G Z)(i:Nat)(j e:G Nat):G Z × G Nat × Nat:=
 let b:=t2 i j;let h:=y5 N k w0 w1 b e;let g:=q8 N h.1 h.2;let d:=o3 N g.1 w1 b e
 let f:=g3 N g.2 d.1 d.2 b
 (f.1,f.2,g.2)
lemma Q3 (N:Nat)(f:G Z)(hv:d4 N f){w0 w1 g:Nat}(h8:w0<N+f.length)(h1:w1<N+f.length)(ha:g<N+f.length)(e d:G Nat)(e5:e.length=d.length)(e7:1<=e.length)(Y:∀w∈e,w<N+f.length)(hb:∀w∈d,w<N+f.length):
 let r:=H9 N w0 w1 f g e d
 a9 N f r.1/\r.1.length=f.length+28*e.length+13/\
 r.2.1.length=e.length/\(∀w∈r.2.1,w<N+r.1.length)/\r.2.2<N+r.1.length/\
 ∀(x:G J),x.length=N->o f x w0=false->o f x w1=true->
  a3 (e.map (o f x))<a3 (d.map (o f x))->
  a3 (d.map (o f x))<2^(e.length-1)->
  0<a3 (d.map (o f x))->
  a3 (r.2.1.map (o r.1 x))<a3 (d.map (o f x))/\
  a3 (r.2.1.map (o r.1 x))+
   a3 (d.map (o f x))*p5 (o r.1 x r.2.2)=
   2*a3 (e.map (o f x))+p5 (o f x g):=by
 dsimp only[H9];have s:=I4 N f g ha e Y;set b:=t2 g e;have K:b.length=e.length:=s.1;rcases u9 N f hv h8 h1 b d (by omega) s.2.1 hb with
  ⟨e1,l1,h6,X⟩
 set H:=y5 N f w0 w1 b d;rcases i9 N H.1 e1.1 H.2 h6 with ⟨e2,l2,w5,h0⟩;set k:=q8 N H.1 H.2;rcases n5 N k.1 (e1.trans e2).1 (w1:=w1) (by omega) b d (by omega)
  (λw v=>by have:=s.2.1 w v;omega)
  (λw v=>by have:=hb w v;omega) with ⟨R,l3,h4,w4,v1⟩
 set n:=o3 N k.1 w1 b d;rcases g4 N k.2 n.2 b (by rw[h4,K]) n.1 R.1
  (by have:=R.2.1;omega) w4
  (λw v=>by have:=s.2.1 w v;omega) with ⟨e4,l4,e0,h7,w3⟩
 set W:=g3 N k.2 n.1 n.2 b;refine ⟨e1.trans (e2.trans (R.trans e4)),?_,by omega,h7,by omega,
  λx u L A C P h5=>?_⟩
 {have v2:b.length=e.length:=s.1;omega}
 . have E:=e1.trans e2;have w2:=E.trans R;have h9:=R.trans e4;have V:2^e.length=2*2^(e.length-1):=by
    have he:e.length=(e.length-1)+1:=by omega
    conv_lhs=>rw[he,Gl]
   have e6:p5 (o f x g)<=1:=by cases o f x g <;> simp[p5]
   have T:a3 (e.map (o f x))<2^(e.length-1):=Hj C P;have j:a3 (b.map (o f x))=2*a3 (e.map (o f x))+p5 (o f x g):=by rw[s.2.2 x,X8 (by rw[V];omega)];ring
   have y:b.map (o n.1 x)=b.map (o f x):=Y0 (λw v=>w2.2.2 x u w (s.2.1 w v));have z:b.map (o k.1 x)=b.map (o f x):=Y0 (λw v=>E.2.2 x u w (s.2.1 w v));have I:d.map (o k.1 x)=d.map (o f x):=Y0 (λw v=>E.2.2 x u w (hb w v));have i:o W.1 x k.2= ! decide (a3 (b.map (o f x))<a3 (d.map (o f x))):=(by rw[h9.2.2 x u k.2 w5,h0 x u,X x u L A]);have h:o n.1 x k.2= ! decide (a3 (b.map (o f x))<a3 (d.map (o f x))):=(by rw[R.2.2 x u k.2 (by omega),h0 x u,X x u L A]);set S:=2*a3 (e.map (o f x))+p5 (o f x g);set B:=a3 (d.map (o f x));rw[j] at i h;rw[i,w3 x u,h];have M:S<2^e.length:=(by omega);have v0:B<2^e.length:=(by omega);by_cases Q:S<B;{simp only[Q,Gv,Du,X9,↓reduceIte,p5,Db,Z6,y,j];exact ⟨trivial,trivial⟩}
   {
 simp only[Q,Gw,Dt,↓reduceIte,p5,Nat.mul_one];rw[v1 x u (by rw[E.2.2 x u w1 h1,A]),z,I,j];have e8:B<=S:=Nat.le_of_not_lt Q;have h2:b5 b.length ((S:Int)-(B:Int))=S-B:=by
  unfold b5;have U:(S:Int)-(B:Int)=((S-B:Nat):Int):=(by omega);have D:S-B<2^b.length:=by rw[s.1];exact Fu (Oi S B) M
  rw[U,<- Kt,Km,X8 D]
 rw[h2];have h3:S<2*B:=by dsimp[S,B] at*;omega
 exact ⟨by omega,by omega⟩}
def n0 (N w0 w1:Nat):G Z->G Nat->G Nat->G Nat->G Z × G Nat × G Nat
 | gs,rem,_,[]=>(gs,rem,[])
 | gs,rem,bExt,a :: rest=>
  let step:=H9 N w0 w1 gs a rem bExt
  let b:=n0 N w0 w1 step.1 step.2.1 bExt rest
  (b.1,b.2.1,b.2.2++[step.2.2])
lemma Q1 (b:J)(bs:G J):o2 (b :: bs)=2^bs.length*p5 b+o2 bs:=by have h:=F6 [b] bs;have d:o2 [b]=p5 b:=(by simp[o2]);simpa[d] using h
lemma S3 (N w0 w1 L:Nat)(hL:1<=L):∀(xsRev:G Nat) (gs:G Z) (rem bExt:G Nat),d4 N gs->w0<N+gs.length->w1<N+gs.length->rem.length=L+1->bExt.length=L+1->(∀w∈xsRev,w<N+gs.length)->(∀w∈rem,w<N+gs.length)->(∀w∈bExt,w<N+gs.length)->
 let r:=n0 N w0 w1 gs rem bExt xsRev
 a9 N gs r.1/\r.1.length=gs.length+xsRev.length*(28*(L+1)+13)/\
 r.2.1.length=L+1/\r.2.2.length=xsRev.length/\
 (∀w∈r.2.1,w<N+r.1.length)/\(∀w∈r.2.2,w<N+r.1.length)/\
 ∀(x:G J),x.length=N->o gs x w0=false->o gs x w1=true->
  a3 (rem.map (o gs x))<a3 (bExt.map (o gs x))->
  a3 (bExt.map (o gs x))<2^L->
  0<a3 (bExt.map (o gs x))->
  a3 (r.2.1.map (o r.1 x))<a3 (bExt.map (o gs x))/\
  a3 (r.2.1.map (o r.1 x))+
   a3 (bExt.map (o gs x))*a3 (r.2.2.map (o r.1 x))=
   2^xsRev.length*a3 (rem.map (o gs x))+
    o2 (xsRev.map (o gs x)):=by
 intro xsRev
 induction xsRev with
 | nil=>
  intro gs rem bExt W _ _ f _ _ j _;refine ⟨a9.refl W,by simp[n0],f,by simp[n0],j,
   λw k=>by simp[n0] at k,λx _ _ _ z _ _=>?_⟩
  simp only[n0,By,a3,Gf,Z6,List.length_nil,Gj,Gb,o2];exact ⟨z,rfl⟩
 | cons a d ih=>
  intro gs rem bExt W P M f C A j D;dsimp only[n0];rcases Q3 N gs W P M (A a (by simp)) rem bExt (by omega) (by omega)
   j D with ⟨H,l1,Q,h1,h3,h0⟩
  set b:=H9 N w0 w1 gs a rem bExt;have h2:∀w∈d,w<N+b.1.length:=λw k=>by have:=A w (by simp[k]);omega
  have X:∀w∈bExt,w<N+b.1.length:=λw k=>by have:=D w k;omega
  rcases ih b.1 b.2.1 bExt H.1 (by omega) (by omega) (Q.trans f) C h2 h1 X with
   ⟨e2,l2,R,u,V,S,Y⟩
  refine ⟨H.trans e2,?_,R,by simp[u],V,?_,λx B y v z U I=>?_⟩;{simp only[Y3];rw[l2,l1,f];ring}
  {
 intro w k;simp only[Cc,Lr] at k;rcases k with k|rfl
 {exact S w k};{omega}}
  {
 have e:bExt.map (o b.1 x)=bExt.map (o gs x):=
  Y0 (λw k=>H.2.2 x B w (D w k))
 have i:d.map (o b.1 x)=d.map (o gs x):=Y0 (λw k=>H.2.2 x B w (A w (by simp[k])));rcases h0 x B y v (by simpa[f] using z) (by simpa[f] using U) I with
  ⟨n,s⟩
 rcases Y x B (by rw[H.2.2 x B w0 P,y]) (by rw[H.2.2 x B w1 M,v])
  (by rw[e];exact n) (by rw[e];exact U) (by rw[e];exact I) with
  ⟨h,g⟩
 rw[e] at h;rw[e,i] at g;refine ⟨h,?_⟩
 rw[Bz,Mo,g9,Af,u,e2.2.2 x B b.2.2 h3];simp only[a3,Db,Z6,Y3,Ab,Q1];have K:a3 (bExt.map (o gs x))*(a3 ((n0 N w0 w1 b.1 b.2.1 bExt d).2.2.map (o (n0 N w0 w1 b.1 b.2.1 bExt d).1 x))+2^d.length*p5 (o b.1 x b.2.2))=(a3 (bExt.map (o gs x))*a3 ((n0 N w0 w1 b.1 b.2.1 bExt d).2.2.map (o (n0 N w0 w1 b.1 b.2.1 bExt d).1 x)))+2^d.length*(a3 (bExt.map (o gs x))*p5 (o b.1 x b.2.2)):=(by ring);have E:(d.map (o gs x)).length=d.length:=Af _;rw[K,<- Dg,g,E];have T:(2^d.length*a3 (b.2.1.map (o b.1 x))+o2 (d.map (o gs x)))+2^d.length*(a3 (bExt.map (o gs x))*p5 (o b.1 x b.2.2))=2^d.length*(a3 (b.2.1.map (o b.1 x))+a3 (bExt.map (o gs x))*p5 (o b.1 x b.2.2))+o2 (d.map (o gs x)):=(by ring);rw[T,s,Gl];ring}
def z4 (N:Nat)(h:G Z)(w0 w1:Nat)(f g:G Nat):G Z × G Nat × G Nat:=
 let e:=g++[w0];let d:=Ox (f.length+1) w0
 let b:=n0 N w0 w1 h d e f.reverse
 (b.1,b.2.2,b.2.1.take f.length)
lemma D9 (N:Nat)(g:G Z)(hv:d4 N g){w0 w1:Nat}(K:w0<N+g.length)(W:w1<N+g.length)(f s:G Nat)(E:f.length=s.length)(U:∀w∈f,w<N+g.length)(Y:∀w∈s,w<N+g.length):
 let r:=z4 N g w0 w1 f s
 a9 N g r.1/\r.1.length=g.length+f.length*(28*(f.length+1)+13)/\
 r.2.1.length=f.length/\r.2.2.length=f.length/\
 (∀w∈r.2.1,w<N+r.1.length)/\(∀w∈r.2.2,w<N+r.1.length)/\
 ∀(x:G J),x.length=N->o g x w0=false->o g x w1=true->
  0<a3 (s.map (o g x))->
  a3 (r.2.1.map (o r.1 x))=
   a3 (f.map (o g x))/a3 (s.map (o g x))/\
  a3 (r.2.2.map (o r.1 x))=
   a3 (f.map (o g x)) % a3 (s.map (o g x)):=by
 dsimp only[z4];by_cases hL:f.length=0
 . have M:f=[]:=Ma.mp hL;subst M;refine ⟨a9.refl hv,by simp[n0],by simp[n0],by simp[n0],
    λw v=>by simp[n0] at v,λw v=>by simp[n0] at v,
    λx _ _ _ y=>?_⟩
   have I:s=[]:=Ma.mp (by omega);subst I;simp[a3] at y
 . have T:1<=f.length:=Dk hL;have u:∀w∈s++[w0],w<N+g.length:=λw v=>by simp at v;rcases v with v|rfl;exact Y w v;exact K
   have z:∀w∈Ox (f.length+1) w0,w<N+g.length:=λw v=>by simp only[Z3] at v;exact v.2▸K
   have C:∀w∈f.reverse,w<N+g.length:=λw v=>
    U w (List.mem_reverse.mp v)
   rcases S3 N w0 w1 f.length T f.reverse g
    (Ox (f.length+1) w0) (s++[w0]) hv K W
    (by simp) (by simp[E]) C z u with
    ⟨e,l,H,S,h1,X,ev⟩
   set d:=n0 N w0 w1 g (Ox (f.length+1) w0) (s++[w0]) f.reverse;refine ⟨e,by simpa using l,by simpa using S,by simp[H],X,
    λw v=>h1 w (Js v),λx hx A Q y=>?_⟩
   have b:a3 ((s++[w0]).map (o g x))=a3 (s.map (o g x)):=by rw[Bz,g9];simp[a3,p5,A]
   have k:a3 (s.map (o g x))<2^f.length:=by have:=k3 (s.map (o g x));simpa[E] using this
   have j:a3 ((Ox (f.length+1) w0).map (o g x))=0:=(by rw[Z0,A,b8]);rcases ev x hx A Q (by rw[j,b];exact y) (by rw[b];exact k)
    (by rw[b];exact y) with ⟨h,n⟩
   rw[b] at h;have h0:List.map (o g x) f.reverse=(List.map (o g x) f).reverse:=List.map_reverse;rw[b,j,Db,Da,h0,M4] at n;have L:a3 ((d.2.1.take f.length).map (o d.1 x))=a3 (d.2.1.map (o d.1 x)):=by
    have D:(d.2.1.map (o d.1 x)).length=f.length+1:=(by simp[H]);have P:(d.2.1.map (o d.1 x))[f.length]'(by omega)=false:=by
     have V:=f6 (bs:=d.2.1.map (o d.1 x))
      (i:=f.length) (by omega)
     rw[<-V];have B:a3 (d.2.1.map (o d.1 x))<2^f.length:=Hj h k;rw[Ms,Cv B];simp
    rw[Ky];exact v9 _ f.length D P
   rw[<-L] at h n;have R:a3 (f.map (o g x))/a3 (s.map (o g x))=a3 (d.2.2.map (o d.1 x))/\a3 (f.map (o g x)) % a3 (s.map (o g x))=a3 ((d.2.1.take f.length).map (o d.1 x)):=(Nat.div_mod_unique y).mpr ⟨by omega,h⟩;exact ⟨R.1.symm,R.2.symm⟩
def O2 (N:Nat)(n:G Z)(w0 w1:Nat)(f d:G Nat):G Z × G Nat:=
 let h:=x5 N n w0 w1 f;let g:=x5 N h.1 w0 w1 d;let e:=z4 N g.1 w0 w1 h.2 g.2;let k:=f.getD (f.length-1) w0;let j:=d.getD (d.length-1) w0;let i:=K0 N e.1 k j
 let b:=C1 N i.1 w0 w1 e.2.1
 g3 N i.2 b.1 b.2 e.2.1
lemma K4 (N:Nat)(g:G Z)(hv:d4 N g){w0 w1:Nat}(H:w0<N+g.length)(W:w1<N+g.length)(d j:G Nat)(hL:1<=d.length)(I:d.length=j.length)(h8:∀w∈d,w<N+g.length)(h3:∀w∈j,w<N+g.length):
 let r:=O2 N g w0 w1 d j
 a9 N g r.1/\
 r.1.length=g.length+48*d.length+d.length*(28*(d.length+1)+13)+4/\
 r.2.length=d.length/\(∀w∈r.2,w<N+r.1.length)/\
 ∀(x:G J) (a b:Int),x.length=N->
  o g x w0=false->o g x w1=true->
  |a| < (2^(d.length-1):Int)->
  |b| < (2^(d.length-1):Int)->b≠0->
  a3 (d.map (o g x))=b5 d.length a->
  a3 (j.map (o g x))=b5 d.length b->
  a3 (r.2.map (o r.1 x))=b5 d.length (tdiv a b):=by
 dsimp only[O2];rcases B8 N g hv H W d hL h8 with ⟨X,l1,h0,h9,e7⟩;set T:=x5 N g w0 w1 d;rcases B8 N T.1 X.1 (w0:=w0) (w1:=w1) (by omega) (by omega) j (by omega)
  (λw v=>by have:=h3 w v;omega) with ⟨e2,l2,r3,l8,k2⟩
 set U:=x5 N T.1 w0 w1 j;rcases D9 N U.1 e2.1 (w0:=w0) (w1:=w1) (by omega) (by omega) T.2 U.2 (by omega)
  (λw v=>by have:=h9 w v;omega) l8 with
  ⟨e3,l3,Q,_,A,_,l9⟩
 set S:=z4 N U.1 w0 w1 T.2 U.2;set sA:=d.getD (d.length-1) w0;set sB:=j.getD (j.length-1) w0;have r1:sA<N+g.length:=k5 h8 H;have e0:sB<N+g.length:=k5 h3 H;have M:=X.trans (e2.trans e3);rcases E6 N S.1 e3.1 sA sB (by have:=M.2.1;omega) (by have:=M.2.1;omega) with
  ⟨e4,l4,wS,e9⟩
 set rS:=K0 N S.1 sA sB;rcases B5 N rS.1 e4.1 (w0:=w0) (w1:=w1) (by omega) (by omega) S.2.1
  (λw v=>by have:=A w v;omega) with ⟨e5,l5,w2,r0,k1⟩
 set e:=C1 N rS.1 w0 w1 S.2.1;rcases g4 N rS.2 e.2 S.2.1 (by omega) e.1 e5.1 (by omega) r0
  (λw v=>by have:=A w v;omega) with ⟨e6,l6,r4,m0,l7⟩
 set r2:=g3 N rS.2 e.1 e.2 S.2.1;refine ⟨X.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))),
  by rw[l6,l5,l4,l3,l2,l1,w2,Q,h0,<- I];ring,
  by omega,m0,
  λx a b h D C ha hb e8 hA hB=>?_⟩
 have h6:a3 (T.2.map (o T.1 x))=a.natAbs:=e7 x a h D C ha hA;have w5:a3 (j.map (o g x))=b5 j.length b:=by rw[<-I];exact hB
 have h7:|b| < (2^(j.length-1):Int):=by rw[<-I];exact hb
 have Y:a3 (U.2.map (o U.1 x))=b.natAbs:=
  k2 x b h (by rw[X.2.2 x h w0 H,D]) (by rw[X.2.2 x h w1 W,C])
   h7 (by rw[Y0 (λw v=>X.2.2 x h w (h3 w v))];exact w5)
 have R:T.2.map (o U.1 x)=T.2.map (o T.1 x):=Y0 (λw v=>e2.2.2 x h w (h9 w v));have w3:0<a3 (U.2.map (o U.1 x)):=by rw[Y];exact Mj.mpr e8
 have h1:=(l9 x h (by rw[(X.trans e2).2.2 x h w0 H,D])
  (by rw[(X.trans e2).2.2 x h w1 W,C]) w3).1
 rw[R,h6,Y] at h1;have L:o g x sA=decide (a<0):=by have u:d.length-1<d.length:=(by omega);have hg:sA=d[d.length-1]'u:=(by simp[sA,Y4,u]);rw[hg];have P:=f6 (bs:=d.map (o g x)) (i:=d.length-1) (by simp;omega);simp only[Ch] at P;rw[<-P,hA,o9 hL ha]
 have K:o g x sB=decide (b<0):=by
  have u:j.length-1<j.length:=(by omega);have hg:sB=j[j.length-1]'u:=(by simp[sB,Y4,u]);rw[hg];have P:=f6 (bs:=j.map (o g x)) (i:=j.length-1)
   (by simp;omega)
  simp only[Ch] at P;rw[<-P,w5,o9 (by omega) h7]
 have y:o e.1 x rS.2=(decide (a<0) !=decide (b<0)):=(by rw[e5.2.2 x h rS.2 wS,e9 x h,M.2.2 x h sA r1,M.2.2 x h sB e0,L,K]);have E:a3 (S.2.1.map (o rS.1 x))=b5 d.length ((a.natAbs/b.natAbs:Nat):Int):=by
  rw[Y0 (λw v=>e4.2.2 x h w (by have:=e4.2.1;have:=A w v;omega)),h1];have h5:a.natAbs/b.natAbs<2^d.length:=by
   have V:|a| < ((2^(d.length-1):Nat):Int):=(by exact_mod_cast ha);have v2:a.natAbs<2^(d.length-1):=by have:=Iv.mp V;omega
   have w4:a.natAbs/b.natAbs<=a.natAbs:=Nat.div_le_self _ _;have v0:2^(d.length-1)<=2^d.length:=Y1 (by omega) (by omega);omega
  rw[m7,X8 h5]
 have s:S.2.1.length=d.length:=Q.trans h0;have f:a3 (S.2.1.map (o e.1 x))=b5 d.length ((a.natAbs/b.natAbs:Nat):Int):=(by rw[Y0 (λw v=>e5.2.2 x h w (by have:=e4.2.1;have:=A w v;omega)),E]);have v1:=M.trans e4;have B:a3 (e.2.map (o e.1 x))=b5 d.length (-((a.natAbs/b.natAbs:Nat):Int)):=by
  have l0:=k1 x ((a.natAbs/b.natAbs:Nat):Int) h
   (by rw[v1.2.2 x h w0 H,D]) (by rw[v1.2.2 x h w1 W,C])
   (by rw[s];exact E)
  simpa[s] using l0
 rw[l7 x h,y];have h2:∀k:Nat,decide (Int.ofNat k<0)=false:=λk=>by simp[Ny]
 have h4:∀k:Nat,decide (Int.negSucc k<0)=true:=λk=>
  Gx (Int.negSucc_lt_zero k)
 cases a with
 | ofNat m=>
  cases b with
  | ofNat n=>
   have z:(Int.ofNat m).tdiv (Int.ofNat n)=((m/n:Nat):Int):=rfl;rw[z];simp[h2];exact f
  | negSucc n=>
   have z:(Int.ofNat m).tdiv (Int.negSucc n)= -((m/(n+1):Nat):Int):=rfl;rw[z];simp only[h2,h4];exact B
 | negSucc m=>
  cases b with
  | ofNat n=>
   have z:(Int.negSucc m).tdiv (Int.ofNat n)= -(((m+1)/n:Nat):Int):=rfl;rw[z];simp only[h2,h4];exact B
  | negSucc n=>
   have z:(Int.negSucc m).tdiv (Int.negSucc n)=(((m+1)/(n+1):Nat):Int):=rfl;rw[z];simp[h4];exact f
def A9 (N K w0 w1:Nat)(X:G Nat):Nat->G Z->G Nat->G Z × G Nat
 | 0,gs,res=>(gs,res)
 | k+1,gs,res=>
  let cand:=res.set k w1;let b:=cand++Ox K w0;let g:=u7 N gs w0 b b;let e:=y5 N g.1 w0 w1 X g.2;let f:=q8 N e.1 e.2
  let d:=g3 N f.2 f.1 cand res
  A9 N K w0 w1 X k d.1 d.2
lemma P9 {α:Type*}:∀(l:G α) (k:Nat) (v w:α),w∈l.set k v->w∈l\/w=v
 | [],_,_,_,h=>by simp at h
 | a :: tl,0,v,w,h=>by simp only[Og,Cb] at h ⊢;rcases h with rfl|h;right;rfl;left;right;exact h
 | a :: tl,k+1,v,w,h=>by
  simp only[Oh,Cb] at h ⊢;rcases h with rfl|h
  {left;left;rfl}
  {
 rcases P9 tl k v w h with h'|rfl
 {left;right;exact h'};{right;rfl}}
lemma Q5 (N K w0 w1:Nat)(X:G Nat)(h3:X.length=2*K):∀(k:Nat) (hk:k<=K) (gs:G Z) (res:G Nat) (hres:res.length=K),d4 N gs->w0<N+gs.length->w1<N+gs.length->(∀w∈X,w<N+gs.length)->(∀w∈res,w<N+gs.length)->
 let r:=A9 N K w0 w1 X k gs res
 a9 N gs r.1/\r.1.length=gs.length+k*(60*K*K+28*K+13)/\
 r.2.length=K/\(∀w∈r.2,w<N+r.1.length)/\
 ∀(x:G J),x.length=N->o gs x w0=false->o gs x w1=true->
  (∀i (hi:i<k),o gs x (res[i]'(by rw[hres];exact Ft hi hk))=false)->
  (a3 (res.map (o gs x)))^2<=a3 (X.map (o gs x))->
  a3 (X.map (o gs x))<(a3 (res.map (o gs x))+2^k)^2->
  (a3 (r.2.map (o r.1 x)))^2<=a3 (X.map (o gs x))/\
  a3 (X.map (o gs x))<(a3 (r.2.map (o r.1 x))+1)^2:=by
 intro k
 induction k with
 | zero=>
  intro _ gs res hres hv _ _ _ z;refine ⟨a9.refl hv,by simp[A9],hres,z,λx _ _ _ _ h2 h1=>?_⟩
  simpa[A9] using ⟨h2,h1⟩
 | succ k ih=>
  intro hk gs res hres hv T h4 U z;dsimp only[A9];set b:=res.set k w1;have f:b.length=K:=(by simp[b,hres]);have u:∀w∈b,w<N+gs.length:=λw n=>by rcases P9 res k w1 w n with n|rfl;exact z w n;exact h4
  set d:=b++Ox K w0;have A:d.length=2*K:=by simp[d,f];omega
  have H:∀w∈d,w<N+gs.length:=λw n=>by simp only[d,Cc,Z3] at n;rcases n with n|⟨_,rfl⟩;exact u w n;exact T
  rcases p3 N gs hv T d d rfl H H with
   ⟨e1,l1,k2,e0,v2⟩
  set E:=u7 N gs w0 d d;rcases u9 N E.1 e1.1 (w0:=w0) (w1:=w1) (by omega) (by omega) X E.2 (by omega)
   (λw n=>by have:=U w n;omega) e0 with ⟨e2,l2,v0,e8⟩
  set h0:=y5 N E.1 w0 w1 X E.2;rcases i9 N h0.1 e2.1 h0.2 v0 with ⟨e3,l3,l0,e9⟩;set C:=q8 N h0.1 h0.2;rcases g4 N C.2 b res (by omega) C.1 (e1.trans (e2.trans e3)).1
   (by omega) (λw n=>by have:=u w n;omega)
   (λw n=>by have:=z w n;omega) with ⟨e4,l4,h7,v1,w2⟩
  set e:=g3 N C.2 C.1 b res;have R:=e1.trans (e2.trans (e3.trans e4));rcases ih (by omega) e.1 e.2 (by omega) R.1 (by omega) (by omega)
   (λw n=>by have:=U w n;omega) v1 with
   ⟨e5,l5,h8,k1,e7⟩
  refine ⟨R.trans e5,?_,h8,k1,λx L M Q B h2 h1=>?_⟩;{simp only[A] at l1;rw[l5,l4,l3,l2,l1,h3,f];ring}
  {
 have v:X.map (o e.1 x)=X.map (o gs x):=
  Y0 (λw n=>R.2.2 x L w (U w n))
 have y:a3 (b.map (o gs x))=a3 (res.map (o gs x))+2^k:=by
  rw[List.map_set,Q4 _ k (by simp[hres];omega) (o gs x w1) (by
   simp only[Ch];exact B k (by omega))]
  rw[Q];simp[p5]
 have P:a3 (d.map (o gs x))=a3 (b.map (o gs x)):=(by simp[d,g9,b8,M]);have h5:a3 (b.map (o gs x))<2^K:=by have:=k3 (b.map (o gs x));simpa[f] using this
 have W:(a3 (b.map (o gs x)))^2<2^(2*K):=by rw[De 2 K,Nat.pow_mul];nlinarith
 have V:a3 (E.2.map (o E.1 x))=(a3 (b.map (o gs x)))^2:=(by rw[v2 x L M,P,A,<- sq,X8 W]);have h9:=e1.trans (e2.trans e3);have Y:X.map (o E.1 x)=X.map (o gs x):=Y0 (λw n=>e1.2.2 x L w (U w n));have I:o C.1 x C.2=decide ((a3 (b.map (o gs x)))^2<=a3 (X.map (o gs x))):=by
  rw[e9 x L,e8 x L (by rw[e1.2.2 x L w0 T,M]) (by rw[e1.2.2 x L w1 h4,Q]),
   Y,V]
  by_cases h:(a3 (b.map (o gs x)))^2<=a3 (X.map (o gs x)) <;>
   simp[h] <;> omega
 have s:res.map (o C.1 x)=res.map (o gs x):=Y0 (λw n=>h9.2.2 x L w (z w n));have j:b.map (o C.1 x)=b.map (o gs x):=Y0 (λw n=>h9.2.2 x L w (u w n));have D:a3 (e.2.map (o e.1 x))=if (a3 (b.map (o gs x)))^2<=a3 (X.map (o gs x)) then a3 (b.map (o gs x)) else a3 (res.map (o gs x)):=by
  by_cases hc:(a3 (b.map (o gs x)))^2<=a3 (X.map (o gs x)) <;>
   simp[w2 x L,I,hc,j,s]
 have S:∀i (hi:i<k),o e.1 x (e.2[i]'(by omega))=false:=by
  intro i hi;have g:=w2 x L;rw[I,j,s] at g;have w3:o e.1 x (e.2[i]'(by omega))=
   (e.2.map (o e.1 x))[i]'(by simp[h7,f];omega):=by simp
  rw[w3];split_ifs at g;{simp only[g,Ch,b,List.getElem_set_ne (by omega:k≠i)];exact B i (by omega)};{simp only[g,Ch];exact B i (by omega)}
 have w4:(a3 (e.2.map (o e.1 x)))^2<=a3 (X.map (o e.1 x)):=by rw[v,D];split_ifs with hc;{exact hc};{exact h2}
 have h6:a3 (X.map (o e.1 x))<(a3 (e.2.map (o e.1 x))+2^k)^2:=by
  rw[v,D];split_ifs with hc
  {
 rw[y];have e6:2^(k+1)=2^k+2^k:=by rw[Gl];ring
 simpa[e6,Ga] using h1}
  {rw[y] at hc;exact Nat.lt_of_not_ge hc}
 have w5:=e7 x L (by rw[R.2.2 x L w0 T,M]) (by rw[R.2.2 x L w1 h4,Q])
  S w4 h6
 rwa[v] at w5}
def N2 (N:Nat)(b:G Z)(w0 w1 K:Nat)(X:G Nat):G Z × G Nat:=A9 N K w0 w1 X K b (Ox K w0)
lemma Q8 (N K:Nat)(d:G Z)(D:d4 N d){w0 w1:Nat}(v:w0<N+d.length)(y:w1<N+d.length)(X:G Nat)(g:X.length=2*K)(A:∀w∈X,w<N+d.length):
 let r:=N2 N d w0 w1 K X
 a9 N d r.1/\r.1.length=d.length+K*(60*K*K+28*K+13)/\
 r.2.length=K/\(∀w∈r.2,w<N+r.1.length)/\
 ∀(x:G J),x.length=N->o d x w0=false->o d x w1=true->
  (a3 (r.2.map (o r.1 x)))^2<=a3 (X.map (o d x))/\
  a3 (X.map (o d x))<(a3 (r.2.map (o r.1 x))+1)^2:=by
 dsimp only[N2];have k:∀w∈Ox K w0,w<N+d.length:=λw B=>by simp only[Z3] at B;exact B.2▸v
 rcases Q5 N K w0 w1 X g K (le_refl K) d (Ox K w0) (by simp)
  D v y A k with ⟨e,l,u,z,E⟩
 refine ⟨e,l,u,z,λx H f s=>?_⟩
 have j:∀i (C:i<K),o d x ((Ox K w0)[i]'(by simp;exact C))=false:=by intro i C;simp[f]
 have b:a3 ((Ox K w0).map (o d x))=0:=(by rw[Z0,f,b8]);have n:a3 (X.map (o d x))<(0+2^K)^2:=by
  have h:a3 (X.map (o d x))<2^(2*K):=by have I:=k3 (X.map (o d x));rwa[Af,g] at I
  rw[De 2 K,Nat.pow_mul] at h;simpa using h
 exact E x H f s j (by rw[b];omega) (by rw[b];exact n)
lemma v3 (N:Nat)(g:G Z)(A:d4 N g){w0:Nat}(k:w0<N+g.length)(L:Nat)(e:G (G Nat))(f:G Int)(d:e.length=f.length)(j:∀v∈e,v.length=L/\∀w∈v,w<N+g.length):
 let r:=A8 N g w0 L e
 ∀(x:G J),x.length=N->o g x w0=false->
  (∀i (hi:i<e.length),
   a3 ((e[i]'hi).map (o g x))=b5 L (f[i]'(by omega)))->
  a3 (r.2.map (o r.1 x))=b5 L f.sum:=by
 intro r x B s b;rw[(z8 N g A k L e j).2.2.2.2 x B s];clear A k j r
 induction e generalizing f with
 | nil=>
  have y:f=[]:=Ma.mp d.symm;subst y;simp[b5]
 | cons v e C=>
  cases f with
  | nil=>simp at d
  | cons z f=>
   simp only[Y3] at d;simp only[Ab,Mn];have n:=b 0 (by simp);simp only[Md] at n;have h:∀i (hi:i<e.length),a3 ((e[i]'hi).map (o g x))=b5 L (f[i]'(by omega)):=λi hi=>by have:=b (i+1) (by simp;exact hi);simpa using this
   have u:=C f (by omega) h;rw[Ld,n,u,X8 (K8 L z),<- M6]
def o0 (b:Nat):Nat:=if b=0 then 1 else if b % 2=1 then 2^(b-1) else 3*2^(b-2)
lemma V5 (b:Nat):1<=o0 b:=by unfold o0;split_ifs;{exact Hi};{exact Dh};{have h:1<=2^(b-2):=Dh;omega}
lemma U9 {r:Nat}(j:1<=r):o0 r<=o0 (r-1)+2^(r-1):=by
 unfold o0;by_cases i:r=1;{subst i;decide}
 . have k:2<=r:=(by omega);have d:r-1≠0:=(by omega);by_cases b:r % 2=1;{have n:1<=2^(r-1):=Dh;simp only[Nq j,↓reduceIte,b,d];omega}
   {
 have e:(r-1) % 2=1:=(by omega);simp only[Nq j,↓reduceIte,b,d,e,X9];have f:2^(r-1)=2*2^(r-2):=by
  have h:r-1=(r-2)+1:=by omega
  conv_lhs=>rw[h,Gl]
 have g:(r-1)-1=r-2:=(by omega);rw[g,f];omega}
lemma E1:∀(n k:Nat),∑i∈Finset.range n,k/2^i<=2*k
 | 0,k=>by simp
 | n+1,k=>by
  rw[Finset.sum_range_succ'];have hrec:∀i,k/2^(i+1)=(k/2)/2^i:=λi=>by rw[Gl,Kn]
  simp only[hrec,Gj,Nat.div_one];have b:=E1 n (k/2);omega
lemma V3 (k d:Nat)(b:0<d):(k+(d-1))/d<=k/d+1:=by
 have e:k+(d-1)<(k/d+2)*d:=by have f:=Cz k d;have g:=Ct k b;rw[Dd,De (k/d) d];omega
 exact Dl.mp ((Dm b).mpr e)
lemma E4:∀k:Nat,k<=2^k
 | 0=>by decide
 | k+1=>by have ih:=E4 k;have hp:1<=2^k:=Dh;rw[Gl];omega
lemma P8 (k:Nat):clog 2 k<=k:=(Nat.clog_le_iff_le_pow (by omega)).mpr (E4 k)
lemma W3 (k m r:Nat):(∑t:F (1+clog 2 k),((k+(2^t.val-1))/2^t.val)*(4*m^2)*3^r)<=(3*k+1)*(4*m^2)*3^r:=by
 set C:=(4*m^2)*3^r;have b:(∑t:F (1+clog 2 k),((k+(2^t.val-1))/2^t.val)*(4*m^2)*3^r)=(∑t:F (1+clog 2 k),(k+(2^t.val-1))/2^t.val)*C:=by
  rw[As];refine X7 rfl (λt _=>?_)
  dsimp[C];ring
 rw[b];have d:(∑t:F (1+clog 2 k),(k+(2^t.val-1))/2^t.val)<=3*k+1:=by
  calc (∑t:F (1+clog 2 k),(k+(2^t.val-1))/2^t.val)
   =∑i∈Finset.range (1+clog 2 k),(k+(2^i-1))/2^i:=Fin.sum_univ_eq_sum_range (λi=>(k+(2^i-1))/2^i) _
   _<=∑i∈Finset.range (1+clog 2 k),(k/2^i+1):=by refine Z5 (λi _=>V3 k (2^i) (Di i))
   _=(∑i∈Finset.range (1+clog 2 k),k/2^i)+(1+clog 2 k):=by rw[Aq,At,Lw,Hc,Gc]
   _<=2*k+(1+k):=Ko (E1 _ k) (Ln (P8 k) 1)
   _=3*k+1:=by ring
 simpa[C,Nat.mul_assoc] using Y5 C d
def d1 (k t:Nat):Nat:=(k+(2^t-1))/2^t
lemma R5 (k:Nat):d1 k 0=k:=by simp[d1]
lemma R2 (k t:Nat):d1 k (t+1)=(d1 k t+1)/2:=by
 unfold d1;set d:=2^t;have f:0<d:=Di t;have e:2^(t+1)=d*2:=by dsimp[d];rw[Gk]
 have b:k+(d*2-1)=(k+(d-1))+d:=(by omega);rw[e,b,<- Kn,Nat.add_div_right _ f]
lemma R6 {k:Nat}(h:1<=k):d1 k (clog 2 k)=1:=by unfold d1;set d:=2^clog 2 k;have f:k<=d:=Nat.le_pow_clog (by omega) k;have j:1<=d:=Dh;have b:1*d<=k+(d-1):=(by omega);have i:k+(d-1)<2*d:=(by omega);have e:=(Dm (by omega:0<d)).mpr (by omega:k+(d-1)<2*d);have g:=(Nat.le_div_iff_mul_le (by omega:0<d)).mpr b;omega
def o1 {k:Nat}(u v:F k->F 3):F 3:=∑i:F k,u i*v i
lemma R9 {k:Nat}(u d b:F k->F 3):o1 u (d+b)=o1 u d+o1 u b:=by unfold o1;simp[mul_add,Aq]
lemma S4 {k:Nat}(u d b:F k->F 3):o1 u (d-b)=o1 u d-o1 u b:=by unfold o1;simp[Jm,Ar]
def k6 {k:Nat}(S:Fs (F k)):Fs (F k->F 3):=univ.filter (λc=>∀i,i∉S->c i=0)
lemma T1 {k:Nat}:k6 (∅:Fs (F k))={0}:=by ext c;simp only[k6,X4,X5,Bg,Hl,forall_true_left,Fn,Z8];exact funext_iff.symm
def n4 (t:F 3):Int:=if t=0 then 2 else -1
lemma U0 (x a:F 3):n4 (x+a)+n4 (x-a)=n4 a*n4 x:=by fin_cases x <;> fin_cases a <;> decide
lemma W1 (a b:F 3):n4 a*n4 b=n4 (a+b)+n4 (a-b):=by fin_cases a <;> fin_cases b <;> decide
lemma I8 (t:F 3):(n4 t).natAbs=if t=0 then 2 else 1:=by fin_cases t <;> decide
lemma N6 (x b:F 3):(∑a:F 3,n4 (x+a*b))=if b=0 then 3*n4 x else 0:=by fin_cases x <;> fin_cases b <;> decide
lemma O7 {k:Nat}(S:Fs (F k))(u:F k->F 3):∑ξ∈k6 S,n4 (o1 ξ u)=if ∀i∈S,u i=0 then 2*(3^S.card:Int) else 0:=by
 classical
 induction S using Ob with
 | empty=>simp[T1,o1,n4]
 | insert i S C D=>
  have e:∑ξ∈k6 (insert i S),n4 (o1 ξ u)=∑p∈(univ ×ˢ k6 S:Fs (F 3 × (F k->F 3))),n4 (o1 (update p.2 i p.1) u):=by
   refine Jz (λc _=>(c i,update c i 0)) ?_ ?_ ?_ ?_;{intro c A;simp only[k6,X4,X5,Bm,not_or,Fn] at A;simp only[Jp,X5,k6,X4,Fn];intro j B;by_cases b:j=i;{simp[b]};{rw[X6 b];exact A j ⟨b,B⟩}};{intro E _ H _ n;simp only[Prod.mk.injEq] at n;funext j;by_cases b:j=i;{subst b;exact n.1};{have:=Hg n.2 j;rwa[X6 b,X6 b] at this}};{intro ⟨a,c'⟩ v;simp only[Jp,X5,k6,X4,Fn] at v;refine ⟨update c' i a,?_,?_⟩;{simp only[k6,X4,X5,Bm,not_or,Fn];intro j ⟨b,z⟩;rw[X6 b];exact v j z};{simp only[Y8,Prod.mk.injEq,Fn];ext j;by_cases b:j=i;{subst b;simp[v j C]};{simp[X6 b]}}}
   {
 intro c A;congr 1
 refine Hf (λf=>o1 f u) ?_
 ext j;by_cases b:j=i;{subst b;simp};{simp[X6 b]}}
  rw[e,Ki];have r:∀ξ∈k6 S,(∑a:F 3,n4 (o1 (update ξ i a) u))=if u i=0 then 3*n4 (o1 ξ u) else 0:=by
   intro ξ hξ;simp only[k6,X4,X5,Fn] at hξ;have w:ξ i=0:=hξ i C;have x:∀a:F 3,o1 (update ξ i a) u=o1 ξ u+a*u i:=by
    intro a;unfold o1;rw[<-Lg univ _ (X5 i)]
    conv_rhs=>rw[<-Lg univ _ (X5 i)]
    simp only[Y8,w,Gd,Gh];rw[Fy (a*u i)];congr 1
    refine X7 rfl (λj B=>?_)
    rw[X6 (Bl.mp B).1]
   simp_rw [x,N6]
  rw[X7 rfl r];by_cases g:u i=0;{simp only[g,↓reduceIte,<- Z1,D];have d:(∀j∈insert i S,u j=0)↔(∀j∈S,u j=0):=(by simp[Bm,g]);by_cases y:∀j∈S,u j=0;{have s:∀j∈insert i S,u j=0:=d.mpr y;rw[Ig y,Ig s,Bn C,Gl];ring};{have s:¬ ∀j∈insert i S,u j=0:=λh=>y (d.mp h);rw[Ih y,Ih s,Gf]}};{simp only[g,↓reduceIte,Bs];have d:¬ ∀j∈insert i S,u j=0:=λh=>g (h i (Jv i S));rw[Ih d]}
def i8 {k m:Nat}(A:F k->F m->F 3)(j:F m):F k->F 3:=λi=>A i j
def t4 {k m:Nat}(A:F k->F m->F 3)(s:F m->J):F k->F 3:=λi=>∑j:F m,if s j then A i j else -A i j
def E8 {k:Nat}(I:Fs (F k))(c:F k->F 3):F k->F 4:=λi=>if i∈I then ⟨(c i).val,Nat.lt_trans (c i).isLt (by omega)⟩ else 3
lemma W9 {k m:Nat}(A:F k->F m->F 3)(I:Fs (F k))(c:F k->F 3):(univ.filter (λs:F m->J=>∀i,E8 I c i=3\/(E8 I c i).val=(∑j:F m,if s j then A i j else -A i j).val)).card=(univ.filter (λs:F m->J=>∀i∈I,t4 A s i=c i)).card:=by
 congr 1;ext s
 simp only[X4,X5,Fn];constructor
 . intro h i b;rcases h i with f|e
   {simp[E8,b] at f;have d:=Hf Fin.val f;change (c i).val=3 at d;have:=(c i).isLt;omega};{simp only[E8,b,↓reduceIte] at e;exact Ag e.symm}
 {intro h i;by_cases b:i∈I;{right;simp[E8,b,<- h i b,t4]};{left;simp[E8,b]}}
lemma y8:∀(n:Nat) (α:F n->F 3) (x:F 3),(∑s:F n->J,n4 (x+∑j:F n,if s j then α j else -α j))=n4 x*∏j:F n,n4 (α j)
 | 0,α,x=>by simp
 | n+1,α,x=>by
  let e:(F (n+1)->J) ≃ J × (F n->J):=
   {toFun:=λs=>(s 0,λj=>s j.succ)
    invFun:=λp=>Fin.cases p.1 p.2
    left_inv:=λs=>by ext i;refine Fin.cases rfl (λ_=>rfl) i
    right_inv:=λ⟨b,d⟩=>by ext <;> rfl}
  rw[Ol e _ (λp=>n4 (x+((if p.1 then α 0 else -α 0)+∑j:F n,if p.2 j then α j.succ else -α j.succ)))]
  {
 rw[Fintype.sum_prod_type,Fintype.sum_bool];simp only[↓reduceIte,X9];have h:=y8 n (λj=>α j.succ) (x+α 0);have k:=y8 n (λj=>α j.succ) (x - α 0);have g:∀d:F n->J,x+(α 0+∑j:F n,if d j then α j.succ else -α j.succ)=(x+α 0)+∑j:F n,if d j then α j.succ else -α j.succ:=λd=>by rw[Ga]
 have f:∀d:F n->J,x+(-α 0+∑j:F n,if d j then α j.succ else -α j.succ)=(x - α 0)+∑j:F n,if d j then α j.succ else -α j.succ:=λd=>by rw[sub_eq_add_neg,Ga]
 simp_rw [g,f];rw[h,k,<- add_mul,U0,Fin.prod_univ_succ];ring}
  {
 intro s;dsimp[e];congr 2
 rw[Fd]}
def q9 {k m:Nat}(A:F k->F m->F 3)(ξ:F k->F 3):Nat:=(univ.filter (λj:F m=>o1 ξ (i8 A j)=0)).card
lemma O6 {k m:Nat}(A:F k->F m->F 3)(I:Fs (F k)){b:F k->F 3}(hb:b∈k6 I):(∑c∈k6 I,((univ.filter (λs:F m->J=>∀i∈I,t4 A s i=c i)).card:Int)*n4 (o1 b c)).natAbs=2^(q9 A b+1):=by
 classical
 simp only[k6,X4,X5,Fn] at hb;have r:∑c∈k6 I,((univ.filter (λs:F m->J=>∀i∈I,t4 A s i=c i)).card:Int)*n4 (o1 b c)=∑s:F m->J,n4 (o1 b (t4 A s)):=by
  simp_rw [Ju,Nr,Ns,As,Gb,Br];rw[Bb];refine X7 rfl (λs _=>?_)
  set n:F k->F 3:=λi=>if i∈I then t4 A s i else 0;have d:n∈k6 I:=by simp only[k6,X4,X5,Fn];intro i e;simp[n,e]
  have f:∀c∈k6 I,(∀i∈I,t4 A s i=c i)↔c=n:=by intro c v;simp only[k6,X4,X5,Fn] at v;constructor;{intro h;ext i;by_cases e:i∈I <;> simp[n,e,h,v]};{intro rfl i e;simp[n,e]}
  rw[X7 rfl (λc v=>by rw[if_congr (f c v) rfl rfl])];rw[Finset.sum_ite_eq' (k6 I) n,Ig d];congr 1;unfold o1
  refine X7 rfl (λi _=>?_)
  by_cases e:i∈I;{simp[n,e]};{simp[hb i e]}
 rw[r];have u:∀s:F m->J,o1 b (t4 A s)=0+∑j:F m,if s j then o1 b (i8 A j) else -o1 b (i8 A j):=by
  intro s;rw[Gh];unfold o1 t4 i8;simp_rw [Z1];rw[Bb];refine X7 rfl (λj _=>?_)
  cases s j <;> simp[mul_neg,Be]
 simp_rw [u,y8];rw[show n4 0=2 from rfl];simp only[Int.natAbs_mul,Int.natAbs_prod];have w:(2:Int).natAbs=2:=rfl;rw[w];have g:(∏j:F m,(n4 (o1 b (i8 A j))).natAbs)=2^q9 A b:=by unfold q9;have x:∀j:F m,(n4 (o1 b (i8 A j))).natAbs=if o1 b (i8 A j)=0 then 2 else 1:=λj=>I8 _;simp_rw [x,Finset.prod_ite,Finset.prod_const_one,Gc,Finset.prod_const]
 rw[g,Gl]
def j4 {k m:Nat}(A:F k->F m->F 3)(I:Fs (F k))(t:F k->F 3):Nat:=
 (univ.filter (λj:F m=>∀i∈I,A i j=t i)).card+
  (univ.filter (λj:F m=>∀i∈I,-A i j=t i)).card
lemma H2 {k m:Nat}(A:F k->F m->F 3)(I:Fs (F k))(t:F k->F 3):∑ξ∈k6 I,n4 (o1 ξ t)*(3*(q9 A ξ:Int)-m)=2*(3^I.card:Int)*(j4 A I t:Int):=by
 have e:∀ξ:F k->F 3,(3*(q9 A ξ:Int)-m)=∑j:F m,n4 (o1 ξ (i8 A j)):=by
  intro ξ;unfold q9;rw[Ju,Nr,Ns,Z1,Br];have n:(m:Int)=∑_j:F m,(1:Int):=(by simp);rw[n,<- Ar];refine X7 rfl (λj _=>?_)
  by_cases r:o1 ξ (i8 A j)=0 <;> simp[r,n4]
 simp_rw [e,Z1];rw[Bb];unfold j4;push_cast;have b:∀j:F m,(∑ξ∈k6 I,n4 (o1 ξ t)*n4 (o1 ξ (i8 A j)))=2*(3^I.card:Int)*((if ∀i∈I,A i j=t i then (1:Int) else 0)+if ∀i∈I,-A i j=t i then (1:Int) else 0):=by
  intro j;have d:∀ξ:F k->F 3,n4 (o1 ξ t)*n4 (o1 ξ (i8 A j))=n4 (o1 ξ (t+i8 A j))+n4 (o1 ξ (t-i8 A j)):=fun ξ=>by rw[W1,R9,S4]
  simp_rw [d,Aq,O7];have g:(∀i∈I,(t+i8 A j) i=0)↔(∀i∈I,-A i j=t i):=by
   refine forall₂_congr (λi _=>?_)
   simp only[Pi.add_apply,i8];exact ⟨λh=>by rw[eq_neg_of_add_eq_zero_right h,Hn],λh=>by rw[<-h];simp⟩
  have f:(∀i∈I,(t-i8 A j) i=0)↔(∀i∈I,A i j=t i):=by
   refine forall₂_congr (λi _=>?_)
   simp only[Fk,i8,sub_eq_zero];exact eq_comm
  rw[if_congr g rfl rfl,if_congr f rfl rfl];split_ifs <;> ring
 rw[X7 rfl (λj _=>b j),<- Z1,Aq,Finset.sum_boole,Finset.sum_boole]
def s3 {k:Nat}(v:F k->F 3):Prop:=∃i:F k,v i=1/\∀i' <  i,v i'=0
lemma u8 {k:Nat}{v:F k->F 3}(d:s3 v):v≠0:=by rcases d with ⟨i,b,_⟩;intro e;rw[e] at b;exact Hh b (by simp)
lemma w8 {k:Nat}{v:F k->F 3}(r:s3 v):¬ s3 (-v):=by
 rcases r with ⟨i,n,g⟩;rintro ⟨j,e,b⟩;rcases lt_trichotomy i j with h|rfl|f
 {have d:=b i h;simp only[Fj,n] at d;exact Hh d (by decide)};{simp only[Fj,n] at e;exact Hh e (by decide)};{have d:=g j f;simp only[Fj,d] at e;exact Hh e (by decide)}
lemma y7 (a:F 3):a=0\/a=1\/a=2:=by fin_cases a <;> simp
lemma d5 {k:Nat}(v:F k->F 3):v=0\/(s3 v/\¬ s3 (-v))\/(¬ s3 v/\s3 (-v)):=by
 classical
 by_cases A:v=0;{left;exact A}
 . right
   have u:(univ.filter (λi:F k=>v i≠0)).Nonempty:=by
    by_contra s;rw[Bk] at s;apply A;ext i;have z:i∉univ.filter (λj:F k=>v j≠0):=by rw[s];simp
    simpa using z
   set g:=(univ.filter (λi:F k=>v i≠0)).min' u;have b:v g≠0:=(X4.mp (Bh _ u)).2;have e:∀f < g,v f=0:=λf n=>by by_contra y;have B:f∈univ.filter (λj:F k=>v j≠0):=X4.mpr ⟨X5 _,y⟩;have x:=Bi _ f B;exact Fw x n
   have d:v g=1\/v g=2:=by
    rcases y7 (v g) with h|h|h
    {exact Hh h b};{exact Or.inl h};{exact Or.inr h}
   rcases d with C|D
   {
 have w:s3 v:=⟨g,C,e⟩
 left;exact ⟨w,w8 w⟩}
   {
 have r:s3 (-v):=⟨g,by simp only[Fj,D];decide,
  λf n=>by simp[e f n]⟩
 right;exact ⟨λw=>w8 w r,r⟩}
instance decidableIsPos3 {k:Nat} (v:F k->F 3):Decidable (s3 v):=decidable_of_iff (∃i:F k,v i=1/\∀f <  i,v f=0) Iff.rfl
def b4 {k:Nat}(v:F k->F 3):F k->F 3:=if s3 v then v else if s3 (-v) then -v else 0
lemma B0 {k:Nat}(v:F k->F 3):b4 (-v)=b4 v:=by
 rcases d5 v with e|⟨b,d⟩|⟨b,d⟩
 {simp[b4,e]};{simp[b4,b,d]};{simp[b4,b,d]}
lemma f7 {k:Nat}(v:F k->F 3):b4 (b4 v)=b4 v:=by
 rcases d5 v with e|⟨b,d⟩|⟨b,d⟩
 {simp[b4,e]};{simp[b4,b]};{simp[b4,b,d]}
def d6 {k:Nat}(v:F k->F 3):Prop:=b4 v=v
instance decidableIsCanon3 {k:Nat} (v:F k->F 3):Decidable (d6 v):=decidable_of_iff (b4 v=v) Iff.rfl
lemma H3 {k:Nat}(v:F k->F 3):d6 v↔v=0\/s3 v:=by
 rcases d5 v with e|⟨d,b⟩|⟨d,b⟩
 {simp[d6,b4,e]};{simp[d6,b4,d]}
 . simp only[d6,b4,d,b,↓reduceIte];constructor;{intro h;have f:s3 (-(-v)):=(by rwa[<-h] at b);exact Hh f (w8 b)}
   {
 intro h;rcases h with e|g
 {rw[e,Hm] at b;exact Hh b (λi=>u8 i rfl)};{exact False.elim g}}
lemma E0:∀(n d:Nat) (h:(F n->F 3)->O),(∀v,h v≠0->∀i,v i≠0)->(∀I:Fs (F n),I.card<=d->∀c:F n->F 3,(∑v∈univ.filter (λw=>∀i∈I,w i=c i),h v)=0)->(∃v,h v≠0)->2^d<=(univ.filter (λv=>h v<0)).card/\2^d<=(univ.filter (λv=>0<h v)).card:=by
 classical
 intro n
 induction n with
 | zero=>
  intro d h _ z ⟨v0,x⟩;have S:=z ∅ (by simp) v0;have h6:univ.filter (λw:F 0->F 3=>∀i∈(∅:Fs (F 0)),w i=v0 i)={v0}:=by
   ext w;constructor <;> intro hm
   {exact Z8.mpr (Subsingleton.elim w v0)};{rw[Z8.mp hm];exact X4.mpr ⟨X5 _,λi hi=>False.elim (Bg i hi)⟩}
  rw[h6,Jt] at S;exact Hh S x
 | succ n ih=>
  intro d h s z ⟨v0,x⟩;cases d with
  | zero=>
   have e9:(∑v:F (n+1)->F 3,h v)=0:=(by simpa using z ∅ (by simp) v0);have w0:(univ.filter (λv=>h v<0)).Nonempty:=by
    by_contra V;rw[Bk] at V;have w4:∀v,0<=h v:=λv=>by by_contra e4;have hm:v∈univ.filter (λv=>h v<0):=X4.mpr ⟨X5 _,Is e4⟩;rw[V] at hm;simp at hm
    have h5:0<∑v:F (n+1)->F 3,h v:=Nc (λv _=>w4 v) ⟨v0,X5 _,Iw (w4 v0) (Ne.symm x)⟩;linarith
   have h5:(univ.filter (λv=>0<h v)).Nonempty:=by
    by_contra V;rw[Bk] at V;have w5:∀v,h v<=0:=λv=>by by_contra e8;have hm:v∈univ.filter (λv=>0<h v):=X4.mpr ⟨X5 _,Is e8⟩;rw[V] at hm;simp at hm
    have e1:∑v:F (n+1)->F 3,h v<0:=Finset.sum_neg' (λv _=>w5 v) ⟨v0,X5 _,Iw (w5 v0) x⟩;linarith
   exact ⟨Kp (Ap.mpr w0),Kp (Ap.mpr h5)⟩
  | succ d=>
   let y:(F n->F 3)->O:=λw=>h (Fin.cons 1 w);let X:(F n->F 3)->O:=λw=>h (Fin.cons 2 w);let b:(F n->F 3)->O:=λw=>y w+X w;have K:∀(a:F 3) (I:Fs (F n)),I.card<=d->∀c:F n->F 3,(∑w∈univ.filter (λu=>∀j∈I,u j=c j),h (Fin.cons a w))=0:=by
    intro a I h8 c;let I':Fs (F (n+1)):=insert 0 (I.map ⟨Fin.succ,Jq n⟩);have f:I'.card<=d+1:=by dsimp[I'];have C:(0:F (n+1))∉I.map ⟨Fin.succ,Jq n⟩:=(by simp);rw[Bn C,Bo];omega
    have Q:=z I' f (Fin.cons a c);rw[<-Q];refine Jz (λw _=>Fin.cons a w) ?_ ?_ ?_ ?_
    {
 intro w g;simp only[X4,X5,Fn] at g ⊢;intro i hi;rcases Bm.mp hi with rfl|e3
 {simp};{rcases Z2.mp e3 with ⟨j,P,rfl⟩;simp[g j P]}}
    {intro w1 _ w2 _ e;funext j;exact Hg e j.succ}
    {
 intro v Y;simp only[X4,X5,Fn] at Y;refine ⟨λj=>v j.succ,?_,?_⟩;{simp only[X4,X5,Fn];intro j P;exact Y j.succ (Kj (Z2.mpr ⟨j,P,rfl⟩))}
 {
 funext i;refine Fin.cases ?_ (λ_=>rfl) i
 exact (Y 0 (Jv _ _)).symm}}
    {intro _ _;rfl}
   have A:∀(I:Fs (F n)),I.card<=d+1->∀c:F n->F 3,(∑w∈univ.filter (λu=>∀j∈I,u j=c j),b w)=0:=by
    intro I h8 c;let I':Fs (F (n+1)):=I.map ⟨Fin.succ,Jq n⟩;have f:I'.card<=d+1:=by dsimp[I'];rw[Bo];exact h8
    let zc:F (n+1)->F 3:=Fin.cons 0 c;have Q:=z I' f zc;have N:(∑v∈univ.filter (λv:F (n+1)->F 3=>∀i∈I',v i=zc i),h v)=∑w∈univ.filter (λu:F n->F 3=>∀j∈I,u j=c j),(h (Fin.cons 0 w)+h (Fin.cons 1 w)+h (Fin.cons 2 w)):=by
     have w3:(univ.filter (λv:F (n+1)->F 3=>∀i∈I',v i=zc i)).sum h=∑p∈(univ ×ˢ univ.filter (λu:F n->F 3=>∀j∈I,u j=c j):Fs (F 3 × (F n->F 3))),h (Fin.cons p.1 p.2):=by
      refine Jz (λv _=>(v 0,λj=>v j.succ)) ?_ ?_ ?_ ?_;{intro v Y;simp only[X4,X5,Fn,Jp] at Y ⊢;intro j P;simpa[zc] using Y j.succ (Z2.mpr ⟨j,P,rfl⟩)};{intro v1 _ v2 _ e;simp only[Prod.mk.injEq] at e;funext i;refine Fin.cases e.1 (λj=>Hg e.2 j) i}
      {
 intro ⟨a,w⟩ g;simp only[Jp,X5,X4,Fn] at g;refine ⟨Fin.cons a w,?_,Prod.ext (by simp) (by funext j;simp)⟩
 simp only[X4,X5,Fn];intro i hi;rcases Z2.mp hi with ⟨j,P,rfl⟩;simp[zc,g j P]}
      {intro v _;congr 1;funext i;refine Fin.cases rfl (λ_=>rfl) i}
     rw[w3,Ki];refine X7 rfl (λw _=>?_)
     simp[Mp,Ga]
    have W:∀w:F n->F 3,h (Fin.cons 0 w)=0:=λw=>by by_contra e6;exact s _ e6 0 (by simp)
    rw[N] at Q;simp_rw [W,Gh] at Q;simpa[b,y,X] using Q
   by_cases T:∃w,b w≠0
   {
 have h4:∀w,b w≠0->∀j,w j≠0:=by
  intro w g j P;apply g;dsimp[b,y,X];have z1:h (Fin.cons 1 w)=0:=by by_contra hn;exact s _ hn j.succ (by simp[P])
  have z2:h (Fin.cons 2 w)=0:=by by_contra hn;exact s _ hn j.succ (by simp[P])
  rw[z1,z2,Gg]
 rcases ih (d+1) b h4 A T with ⟨k,r⟩;constructor
 {
 have U:(univ.filter (λw=>b w<0)).card<=(univ.filter (λv=>h v<0)).card:=by
  refine Bp (λw=>if y w<0 then Fin.cons 1 w else Fin.cons 2 w) ?_ ?_
  {
 intro w g;simp only[Bq,X4,X5,Fn] at g ⊢;split_ifs with hs;{exact hs}
 {
 have:X w<0:=by dsimp[b] at g;linarith
 exact this}}
  {intro w1 _ w2 _ e;dsimp at e;split_ifs at e with c1 c2;{funext j;exact Hg e j.succ};{have C:=Hg e 0;simp at C};{have C:=Hg e 0;simp at C};{funext j;exact Hg e j.succ}}
 exact Fr k U}
 {
 have U:(univ.filter (λw=>0<b w)).card<=(univ.filter (λv=>0<h v)).card:=by
  refine Bp (λw=>if 0<y w then Fin.cons 1 w else Fin.cons 2 w) ?_ ?_
  {
 intro w g;simp only[Bq,X4,X5,Fn] at g ⊢;split_ifs with hs;{exact hs}
 {
 have:0<X w:=by dsimp[b] at g;linarith
 exact this}}
  {intro w1 _ w2 _ e;dsimp at e;split_ifs at e with c1 c2;{funext j;exact Hg e j.succ};{have C:=Hg e 0;simp at C};{have C:=Hg e 0;simp at C};{funext j;exact Hg e j.succ}}
 exact Fr r U}}
   {
 push_neg at T
 have h7:∀w,X w= -y w:=λw=>by have:=T w;dsimp[b] at this;linarith
 have h3:∀w,y w≠0->∀j,w j≠0:=λw g j P=>
  s _ g j.succ (by simp[P])
 have e0:∃w,y w≠0:=by
  have h9:v0 0≠0:=s v0 x 0;have R:v0=Fin.cons (v0 0) (λj=>v0 j.succ):=by funext i;refine Fin.cases rfl (λ_=>rfl) i
  have e7:v0 0=1\/v0 0=2:=by
   rcases y7 (v0 0) with h|h|h
   {exact Hh h h9};{exact Or.inl h};{exact Or.inr h}
  refine ⟨λj=>v0 j.succ,?_⟩
  rcases e7 with e5|e2
  {rw[R,e5] at x;exact x};{intro hz;rw[R,e2] at x;have:X (λj=>v0 j.succ)= -y (λj=>v0 j.succ):=h7 _;dsimp[X] at this;rw[hz,Hm] at this;exact x this}
 rcases ih d y h3 (K 1) e0 with ⟨k,r⟩;let f1:(F n->F 3) ↪ (F (n+1)->F 3):=⟨λw=>Fin.cons (α:=λ_=>F 3) 1 w,λw1 w2 e=>by funext j;exact Hg e j.succ⟩;let f2:(F n->F 3) ↪ (F (n+1)->F 3):=⟨λw=>Fin.cons (α:=λ_=>F 3) 2 w,λw1 w2 e=>by funext j;exact Hg e j.succ⟩;have H:Disjoint ((univ.filter (λw=>y w<0)).map f1) ((univ.filter (λw=>0<y w)).map f2):=by rw[Ao];rintro v D E;rcases Z2.mp D with ⟨w1,_,rfl⟩;rcases Z2.mp E with ⟨w2,_,e⟩;have C:Fin.cons (α:=λ_=>F 3) 2 w2 0=Fin.cons (α:=λ_=>F 3) 1 w1 0:=Hg e 0;rw[Kz,Kz] at C;exact Hh C (by decide)
 have L:((univ.filter (λw=>y w<0)).map f1∪(univ.filter (λw=>0<y w)).map f2)⊆univ.filter (λv=>h v<0):=by
  intro v Y;rcases Am.mp Y with D|E
  {rcases Z2.mp D with ⟨w,g,rfl⟩;simp only[X4,X5,Fn] at g ⊢;exact g};{rcases Z2.mp E with ⟨w,g,rfl⟩;simp only[X4,X5,Fn] at g ⊢;change X w<0;rw[h7];linarith}
 have B:Disjoint ((univ.filter (λw=>0<y w)).map f1) ((univ.filter (λw=>y w<0)).map f2):=by rw[Ao];rintro v D E;rcases Z2.mp D with ⟨w1,_,rfl⟩;rcases Z2.mp E with ⟨w2,_,e⟩;have C:Fin.cons (α:=λ_=>F 3) 2 w2 0=Fin.cons (α:=λ_=>F 3) 1 w1 0:=Hg e 0;rw[Kz,Kz] at C;exact Hh C (by decide)
 have M:((univ.filter (λw=>0<y w)).map f1∪(univ.filter (λw=>y w<0)).map f2)⊆univ.filter (λv=>0<h v):=by
  intro v Y;rcases Am.mp Y with D|E
  {rcases Z2.mp D with ⟨w,g,rfl⟩;simp only[X4,X5,Fn] at g ⊢;exact g};{rcases Z2.mp E with ⟨w,g,rfl⟩;simp only[X4,X5,Fn] at g ⊢;change 0<X w;rw[h7];linarith}
 constructor
 {
 calc 2^(d+1)=2^d+2^d:=by rw[Gl];ring
  _<=_:=Ko k r
  _=_:=by rw[<-Bo f1,<- Bo f2,<- Aw H]
  _<=_:=Y9 L}
 {
 calc 2^(d+1)=2^d+2^d:=by rw[Gl];ring
  _<=_:=Ko r k
  _=_:=by rw[<-Bo f1,<- Bo f2,<- Aw B]
  _<=_:=Y9 M}}
lemma P3 {n r:Nat}(N:(F n->F 3)->O)(B:r % 2=0)(h7:∀v,N (-v)=N v)(D:∀v,N v≠0->∀i,v i≠0)(T:∀I:Fs (F n),I.card<=r->∀c:F n->F 3,(∑v∈univ.filter (λw=>∀i∈I,w i=c i),N v)=0):∀I:Fs (F n),I.card<=r+1->∀c:F n->F 3,(∑v∈univ.filter (λw=>∀i∈I,w i=c i),N v)=0:=by
 intro I hI c;by_cases w5:I.card<=r;{exact T I w5 c}
 . have A:I.card=r+1:=(by omega);by_cases h6:∃i∈I,c i=0
   {
 rcases h6 with ⟨i,j,w1⟩;refine An (λv P=>?_)
 simp only[X4,X5,Fn] at P;by_contra h4;exact D v h4 i (by rw[P i j,w1])}
   {
 push_neg at h6
 let M (d:F n->F 3):O:=∑v∈univ.filter (λw=>∀i∈I,w i=d i),N v;have L:M (-c)=M c:=by
  dsimp[M];refine Jz (λv _=> -v) ?_ ?_ ?_ ?_;{intro v P;simp only[X4,X5,Fn] at P ⊢;intro i j;simp[P i j]};{intro v1 _ v2 _ he;exact neg_inj.mp he}
  {
 intro v P;simp only[X4,X5,Fn] at P;refine ⟨-v,?_,Hn v⟩
 simp only[X4,X5,Fn];intro i j;simp[P i j]}
  {intro v _;exact (h7 v).symm}
 have z:∀(b:F n) (u:b∈I) (d:F n->F 3),d b≠0->M (update d b (-d b))= -M d:=by
  intro b u d w3;let I':=I.erase b;have v0:I'.card<=r:=by rw[Lx u,A];omega
  have hz:=T I' v0 d;have Y:(∑v∈univ.filter (λw=>∀i∈I',w i=d i),N v)=M d+M (update d b (-d b)):=by
   have s:d b=1\/d b=2:=by
    rcases y7 (d b) with h|h|h
    {exact Hh h w3};{exact Or.inl h};{exact Or.inr h}
   have U:d b=1/\ -d b=2\/d b=2/\ -d b=1:=by
    rcases s with R|E
    {left;refine ⟨R,?_⟩;rw[R];decide};{right;refine ⟨E,?_⟩;rw[E];decide}
   have W:Disjoint (univ.filter (λw:F n->F 3=>∀i∈I,w i=d i)) (univ.filter (λw:F n->F 3=>∀i∈I,w i=update d b (-d b) i)):=by rw[Ao];intro w K H;simp only[X4,X5,Fn] at K H;have R:=K b u;have E:=H b u;rw[Y8,R] at E;rcases U with ⟨ha,_⟩|⟨ha,_⟩ <;> rw[ha] at E <;> exact Hh E (by decide)
   have x:univ.filter (λw:F n->F 3=>∀i∈I,w i=d i)∪univ.filter (λw:F n->F 3=>∀i∈I,w i=update d b (-d b) i)⊆univ.filter (λw:F n->F 3=>∀i∈I',w i=d i):=by
    intro w hw;simp only[Am,X4,X5,Fn] at hw ⊢;intro i j;rcases hw with K|H
    {exact K i (Oc _ _ j)};{have e:i≠b:=(Bl.mp j).1;have:=H i (Oc _ _ j);rwa[X6 e] at this}
   have C:(∑w∈univ.filter (λw:F n->F 3=>∀i∈I',w i=d i),N w)=∑w∈(univ.filter (λw:F n->F 3=>∀i∈I,w i=d i)∪univ.filter (λw:F n->F 3=>∀i∈I,w i=update d b (-d b) i)),N w:=by
    refine (Om x ?_).symm
    intro w f g;simp only[X4,X5,Fn,Am,not_or] at f g;by_contra h4;have V:w b≠0:=D w h4 b;rcases U with ⟨ha,hb⟩|⟨ha,hb⟩
    {
 rcases y7 (w b) with h0|R|E
 {exact V h0};{apply g.1;intro i j;by_cases e:i=b;{subst e;rw[R,ha]};{exact f i (Bl.mpr ⟨e,j⟩)}};{apply g.2;intro i j;by_cases e:i=b;{subst e;simp[hb,E]};{rw[X6 e];exact f i (Bl.mpr ⟨e,j⟩)}}}
    {
 rcases y7 (w b) with h0|R|E
 {exact V h0};{apply g.2;intro i j;by_cases e:i=b;{subst e;simp[hb,R]};{rw[X6 e];exact f i (Bl.mpr ⟨e,j⟩)}};{apply g.1;intro i j;by_cases e:i=b;{subst e;rw[E,ha]};{exact f i (Bl.mpr ⟨e,j⟩)}}}
   rw[C,Finset.sum_union W]
  rw[Y] at hz;linarith
 have h5:∀(S:Fs (F n)),S⊆I->∀(d:F n->F 3),(∀i∈S,d i≠0)->M (λi=>if i∈S then -d i else d i)=(-1:O)^S.card*M d:=by
  intro S
  induction S using Ob with
  | empty=>intro _ d _;simp
  | insert b S u e0=>
   intro Q d hd;have h9:b∈I:=Q (Jv _ _);have h3:S⊆I:=Finset.Subset.trans (Finset.subset_insert _ _) Q;have w4:∀i∈S,d i≠0:=λi j=>hd i (Kj j);have h8:d b≠0:=hd b (Jv _ _);let d':F n->F 3:=λi=>if i∈S then -d i else d i;have X:d' b=d b:=(by simp[d',u]);have w0:(λi=>if i∈insert b S then -d i else d i)=update d' b (-d' b):=by ext i;by_cases e:i=b;{subst e;simp[d',u]};{simp[d',e,X6 e]}
   rw[w0,z b h9 d' (X▸h8),e0 h3 d w4];rw[Bn u,Gk];ring
 have k:=h5 I Finset.Subset.rfl c h6;have w2:M (λi=>if i∈I then -c i else c i)=M (-c):=by
  dsimp[M];refine X7 ?_ (λ_ _=>rfl)
  ext w;simp only[X4,X5,Fn];exact forall₂_congr (λi j=>by simp[j])
 rw[w2,L,A] at k;have y:(-1:O)^(r+1)= -1:=by obtain ⟨t,rfl⟩:=Nat.dvd_of_mod_eq_zero B;simp[Gm,Gn]
 rw[y] at k;dsimp[M] at k ⊢;linarith}
lemma C3:∀(n d:Nat) (f:(F n->F 3)->O),(∀I:Fs (F n),I.card<=d->∀c:F n->F 3,(∑v∈univ.filter (λw=>∀i∈I,w i=c i),f v)=0)->(∃v,f v≠0)->2^d<=(univ.filter (λv=>f v<0)).card:=by
 classical
 intro n
 induction n with
 | zero=>
  intro d f y ⟨v0,V⟩;have hz:=y ∅ (by simp) v0;have N:univ.filter (λw:F 0->F 3=>∀i∈(∅:Fs (F 0)),w i=v0 i)={v0}:=by
   ext w;constructor <;> intro hm
   {exact Z8.mpr (Subsingleton.elim w v0)};{rw[Z8.mp hm];exact X4.mpr ⟨X5 _,λi hi=>False.elim (Bg i hi)⟩}
  rw[N,Jt] at hz;exact Hh hz V
 | succ n ih=>
  intro d f y ⟨v0,V⟩;cases d with
  | zero=>
   have hz:=y ∅ (by simp) v0;have e3:(∑v:F (n+1)->F 3,f v)=0:=(by simpa using hz);have Y:(univ.filter (λv=>f v<0)).Nonempty:=by
    by_contra E;rw[Bk] at E;have h3:∀v,0<=f v:=λv=>by by_contra e0;have hm:v∈univ.filter (λv=>f v<0):=X4.mpr ⟨X5 _,Is e0⟩;rw[E] at hm;simp at hm
    have e2:0<∑v:F (n+1)->F 3,f v:=Nc (λv _=>h3 v) ⟨v0,X5 _,Iw (h3 v0) (Ne.symm V)⟩;linarith
   exact Kp (Ap.mpr Y)
  | succ d=>
   let s (a:F 3) (w:F n->F 3):O:=f (Fin.cons a w);let x (w:F n->F 3):O:=s 0 w+s 1 w+s 2 w;have r:∀(a:F 3) (I:Fs (F n)),I.card<=d->∀c:F n->F 3,(∑w∈univ.filter (λu=>∀j∈I,u j=c j),s a w)=0:=by
    intro a I W c;let I':=insert (0:F (n+1)) (I.map ⟨Fin.succ,Jq n⟩);have U:I'.card<=d+1:=by dsimp[I'];have K:(0:F (n+1))∉I.map ⟨Fin.succ,Jq n⟩:=(by simp);rw[Bn K,Bo];omega
    have M:=y I' U (Fin.cons a c);rw[<-M];refine Jz (λw _=>Fin.cons a w) ?_ ?_ ?_ ?_
    {
 intro w B;simp only[X4,X5,Fn] at B ⊢;intro i hi;rcases Bm.mp hi with rfl|w5
 {simp};{rcases Z2.mp w5 with ⟨j,S,rfl⟩;simp[B j S]}}
    {intro w1 _ w2 _ z;funext j;exact Hg z j.succ};{intro v H;simp only[X4,X5,Fn] at H;refine ⟨λj=>v j.succ,?_,?_⟩;{simp only[X4,X5,Fn];intro j S;exact H j.succ (Kj (Z2.mpr ⟨j,S,rfl⟩))};{funext i;refine Fin.cases (H 0 (Jv _ _)).symm (λ_=>rfl) i}};{intro _ _;rfl}
   have C:∀(I:Fs (F n)),I.card<=d+1->∀c:F n->F 3,(∑w∈univ.filter (λu=>∀j∈I,u j=c j),x w)=0:=by
    intro I W c;let I':=I.map ⟨Fin.succ,Jq n⟩;have U:I'.card<=d+1:=by dsimp[I'];rw[Bo];exact W
    let zc:F (n+1)->F 3:=Fin.cons 0 c;have M:=y I' U zc;rw[<-M];have h4:(univ.filter (λv:F (n+1)->F 3=>∀i∈I',v i=zc i)).sum f=∑p∈(univ ×ˢ univ.filter (λu:F n->F 3=>∀j∈I,u j=c j):Fs (F 3 × (F n->F 3))),f (Fin.cons p.1 p.2):=by
     refine Jz (λv _=>(v 0,λj=>v j.succ)) ?_ ?_ ?_ ?_;{intro v H;simp only[X4,X5,Fn,Jp] at H ⊢;intro j S;simpa[zc] using H j.succ (Z2.mpr ⟨j,S,rfl⟩)};{intro v1 _ v2 _ z;simp only[Prod.mk.injEq] at z;funext i;refine Fin.cases z.1 (λj=>Hg z.2 j) i}
     {
 intro ⟨a,w⟩ B;simp only[Jp,X5,X4,Fn] at B;refine ⟨Fin.cons a w,?_,Prod.ext (by simp) (by funext j;simp)⟩
 simp only[X4,X5,Fn];intro i hi;rcases Z2.mp hi with ⟨j,S,rfl⟩;simp[zc,B j S]}
     {intro v _;congr 1;funext i;refine Fin.cases rfl (λ_=>rfl) i}
    rw[h4,Ki];refine X7 rfl (λw _=>?_)
    simp only[x,s,Mp]
   by_cases D:∃w,x w≠0
   {
 have w3:=ih (d+1) x C D;refine Fr w3 (Bp (λw=>if s 0 w<0 then Fin.cons 0 w else if s 1 w<0 then Fin.cons 1 w else Fin.cons 2 w) ?_ ?_);{intro w B;simp only[Bq,X4,X5,Fn] at B ⊢;split_ifs with K h1;{exact K};{exact h1};{dsimp[x] at B;linarith}}
 {
 intro w1 _ w2 _ z;dsimp at z;split_ifs at z <;> first|exact funext (λj=>Hg z j.succ) |
  (have K:=Hg z 0;simp at K)}}
   {
 push_neg at D
 have P:v0=Fin.cons (v0 0) (λj=>v0 j.succ):=by funext i;refine Fin.cases rfl (λ_=>rfl) i
 set L:F n->F 3:=λj=>v0 j.succ;have h6:s 0 L+s 1 L+s 2 L=0:=D L;have h2:∃(a b:F 3),a≠b/\(∃wa,s a wa≠0)/\(∃wb,s b wb≠0):=by
  have A:s (v0 0) L≠0:=by dsimp[s];rwa[<-P]
  by_cases e:∃b:F 3,b≠v0 0/\s b L≠0;{rcases e with ⟨b,E,hb⟩;exact ⟨v0 0,b,E.symm,⟨L,A⟩,⟨L,hb⟩⟩}
  {
 push_neg at e
 exfalso;have h5:v0 0=0\/v0 0=1\/v0 0=2:=y7 (v0 0);rcases h5 with h|h|h
 {have s1:=e 1 (by rw[h];decide);have s2:=e 2 (by rw[h];decide);rw[h] at A;apply A;linarith};{have s0:=e 0 (by rw[h];decide);have s2:=e 2 (by rw[h];decide);rw[h] at A;apply A;linarith};{have s0:=e 0 (by rw[h];decide);have s1:=e 1 (by rw[h];decide);rw[h] at A;apply A;linarith}}
 rcases h2 with ⟨a,b,h8,h9,h7⟩;have e1:=ih d (s a) (r a) h9;have w4:=ih d (s b) (r b) h7;let g:(F n->F 3) ↪ (F (n+1)->F 3):=⟨λw=>Fin.cons (α:=λ_=>F 3) a w,λw1 w2 z=>by funext j;exact Hg z j.succ⟩;let k:(F n->F 3) ↪ (F (n+1)->F 3):=⟨λw=>Fin.cons (α:=λ_=>F 3) b w,λw1 w2 z=>by funext j;exact Hg z j.succ⟩;have Q:Disjoint ((univ.filter (λw=>s a w<0)).map g) ((univ.filter (λw=>s b w<0)).map k):=by rw[Ao];rintro v R T;rcases Z2.mp R with ⟨w1,_,rfl⟩;rcases Z2.mp T with ⟨w2,_,z⟩;have K:=(Hg z 0).symm;simp only[g,k,Function.Embedding.coeFn_mk,Kz] at K;exact h8 K
 have X:((univ.filter (λw=>s a w<0)).map g∪(univ.filter (λw=>s b w<0)).map k)⊆univ.filter (λv=>f v<0):=by
  intro v H;rcases Am.mp H with R|T
  {rcases Z2.mp R with ⟨w,B,rfl⟩;simp only[X4,X5,Fn] at B ⊢;exact B};{rcases Z2.mp T with ⟨w,B,rfl⟩;simp only[X4,X5,Fn] at B ⊢;exact B}
 calc 2^(d+1)=2^d+2^d:=by rw[Gl];ring
  _<=_:=Ko e1 w4
  _=_:=by rw[<-Bo g,<- Bo k,<- Aw Q]
  _<=_:=Y9 X}
lemma C9:∀(k r:Nat) (δ:(F k->F 3)->O),r<=k->(∀v,δ (-v)=δ v)->(∀I:Fs (F k),I.card<=r->∀c:F k->F 3,(∑v∈univ.filter (λw=>∀i∈I,w i=c i),δ v)=0)->(∃v,δ v≠0)->o0 r<=(univ.filter (λu:F k->F 3=>d6 u/\δ u<0)).card:=by
 classical
 intro k
 induction k with
 | zero=>
  intro r δ hr _ y ⟨v0,U⟩;have z2:r=0:=(by omega);subst z2;have hz:=y ∅ (by simp) v0;have P:univ.filter (λw:F 0->F 3=>∀i∈(∅:Fs (F 0)),w i=v0 i)={v0}:=by
   ext w;constructor <;> intro hm
   {exact Z8.mpr (Subsingleton.elim w v0)};{rw[Z8.mp hm];exact X4.mpr ⟨X5 _,λi V=>False.elim (Bg i V)⟩}
  rw[P,Jt] at hz;exact Hh hz U
 | succ k ih=>
  intro r δ b2 f y ⟨v0,U⟩;have t0:r<k+1:=by
   by_contra b0;have l0:r=k+1:=(by omega);have Y:=y univ (by simp[l0]) v0;have P:univ.filter (λw:F (k+1)->F 3=>∀i∈(univ:Fs (F (k+1))),w i=v0 i)={v0}:=by ext w;simp[funext_iff]
   rw[P,Jt] at Y;exact U Y
  cases r with
  | zero=>
   have hz:=y ∅ (by simp) v0;have a1:(∑v:F (k+1)->F 3,δ v)=0:=(by simpa using hz);have k2:(univ.filter (λv=>δ v<0)).Nonempty:=by
    by_contra h9;rw[Bk] at h9;have l5:∀v,0<=δ v:=λv=>by by_contra r8;have hm:v∈univ.filter (λv=>δ v<0):=X4.mpr ⟨X5 _,Is r8⟩;rw[h9] at hm;simp at hm
    have a0:0<∑v:F (k+1)->F 3,δ v:=Nc (λv _=>l5 v) ⟨v0,X5 _,Iw (l5 v0) (Ne.symm U)⟩;linarith
   rcases k2 with ⟨w0,h4⟩;simp only[X4,X5,Fn] at h4;have z1:d6 (b4 w0):=f7 w0;have s0:δ (b4 w0)<0:=by
    rcases d5 w0 with rfl|⟨D,_⟩|⟨_,g⟩
    {simpa[b4] using h4};{simpa[b4,D] using h4};{have h9:¬ s3 w0:=λh=>w8 h g;simpa[b4,h9,g,f w0] using h4}
   have l1:b4 w0∈univ.filter (λu:F (k+1)->F 3=>d6 u/\δ u<0):=X4.mpr ⟨X5 _,z1,s0⟩;simpa[o0] using Kp (Ap.mpr ⟨b4 w0,l1⟩)
  | succ r=>
   by_cases K:∀v,δ v≠0->∀i,v i≠0
   {
 have r3:∃d:Nat,1<=d/\2^(d-1)>=o0 (r+1)/\∀I:Fs (F (k+1)),I.card<=d->∀c:F (k+1)->F 3,(∑v∈univ.filter (λw=>∀i∈I,w i=c i),δ v)=0:=by
  by_cases w4:(r+1) % 2=1
  {
 refine ⟨r+1,by omega,?_,y⟩
 simp[o0,w4]}
  {
 have s2:(r+1) % 2=0:=(by omega);refine ⟨r+2,by omega,?_,P3 δ s2 f K y⟩
 have r5:r+1≠0:=(by omega);simp only[o0,r5,↓reduceIte,w4];have D:2^((r+2)-1)=4*2^((r+1)-2):=by have h1:(r+2)-1=((r+1)-2)+2:=(by omega);rw[h1,Gm];ring
 omega}
 rcases r3 with ⟨d,r4,h8,h7⟩;have l6:=(E0 (k+1) d δ K h7 ⟨v0,U⟩).1;have h5:(univ.filter (λv=>δ v<0)).card<=2*(univ.filter (λu:F (k+1)->F 3=>d6 u/\δ u<0)).card:=by
  have S:univ.filter (λv=>δ v<0)⊆(univ.filter (λu:F (k+1)->F 3=>d6 u/\δ u<0)).biUnion (λu=>({u,-u}:Fs (F (k+1)->F 3))):=by
   intro v R;simp only[X4,X5,Fn,Ba,Bm,Z8] at R ⊢;refine ⟨b4 v,⟨f7 v,?_⟩,?_⟩
   {
 rcases d5 v with C|⟨D,_⟩|⟨s,g⟩
 {rw[C] at R ⊢;simpa[b4] using R};{simpa[b4,D] using R};{simpa[b4,s,g,f v] using R}}
   {
 rcases d5 v with C|⟨D,_⟩|⟨s,g⟩
 {left;rw[C];simp[b4]};{left;simp[b4,D]};{right;simp[b4,s,g]}}
  calc (univ.filter (λv=>δ v<0)).card
   <=((univ.filter (λu=>d6 u/\δ u<0)).biUnion (λu=>({u,-u}:Fs _))).card:=Y9 S
   _<=∑u∈univ.filter (λu=>d6 u/\δ u<0),({u,-u}:Fs _).card:=Finset.card_biUnion_le
   _<=∑_u∈univ.filter (λu=>d6 u/\δ u<0),2:=Z5 (λu _=>Finset.card_le_two)
   _=_:=by rw[At,Hc,Fx]
 have y0:2^d=2*2^(d-1):=by
  have s1:d=(d-1)+1:=by omega
  conv_lhs=>rw[s1,Gl]
 rw[y0] at l6;exact Nat.le_of_mul_le_mul_left (Fr (Fr (Cr 2 h8) l6) h5) (by decide)}
   {
 push_neg at K
 rcases K with ⟨v1,a2,x,l9⟩;let b (a:F 3) (w:F k->F 3):F (k+1)->F 3:=x.insertNth a w;let c0 (w:F k->F 3):O:=δ (b 0 w);let c2 (w:F k->F 3):O:=δ (b 1 w);let c1 (w:F k->F 3):O:=δ (b 2 w);let d0 (w:F k->F 3):O:=c0 w+c2 w+c1 w;have e:∀(a:F 3) (w:F k->F 3),-b a w=b (-a) (-w):=by intro a w;ext i;by_cases k1:i=x;{subst k1;simp[b,Z4]};{rcases Fin.exists_succAbove_eq k1 with ⟨j,rfl⟩;simp[b,Fe]}
 have hδ0_even:∀w,c0 (-w)=c0 w:=λw=>by dsimp[c0];rw[show b 0 (-w)= -b 0 w by rw[e 0 w,Hm],f]
 have hδsum_even:∀w,d0 (-w)=d0 w:=λw=>by dsimp[d0,c0,c2,c1];have C: -b 0 w=b 0 (-w):=e 0 w;have h1: -b 1 w=b 2 (-w):=e 1 w;have h2: -b 2 w=b 1 (-w):=e 2 w;rw[<-C,<- h1,<- h2,f,f,f];ring
 have A:∀(a:F 3) (I:Fs (F k)),I.card<=r->∀c:F k->F 3,(∑w∈univ.filter (λu=>∀j∈I,u j=c j),δ (b a w))=0:=by
  intro a I e9 c;let I':=insert x (I.map ⟨x.succAbove,Lh⟩);have e2:x∉I.map ⟨x.succAbove,Lh⟩:=by simp only[Z2,not_exists,not_and];intro j _ h;exact Fin.succAbove_ne x j h
  have e4:I'.card<=r+1:=by dsimp[I'];rw[Bn e2,Bo];omega
  have T:=y I' e4 (b a c);rw[<-T];refine Jz (λw _=>b a w) ?_ ?_ ?_ ?_
  {
 intro w hw;simp only[X4,X5,Fn] at hw ⊢;intro i V;rcases Bm.mp V with rfl|r7
 {simp[b,Z4]};{rcases Z2.mp r7 with ⟨j,hj,rfl⟩;simp[b,Fe,hw j hj]}}
  {intro w1 _ w2 _ E;have:=(Mu).mp E;exact this.2};{intro v R;simp only[X4,X5,Fn] at R;refine ⟨removeNth x v,?_,?_⟩;{simp only[X4,X5,Fn];intro j hj;have hs:=R (x.succAbove j) (Kj (Z2.mpr ⟨j,hj,rfl⟩));simpa[b,Fe,removeNth] using hs};{have ha:=R x (Jv _ _);simp only[b,Z4] at ha;rw[<-ha];exact Fg x v}};{intro _ _;rfl}
 have Q:∀(I:Fs (F k)),I.card<=r+1->∀c:F k->F 3,(∑w∈univ.filter (λu=>∀j∈I,u j=c j),d0 w)=0:=by
  intro I e9 c;let I':=I.map ⟨x.succAbove,Lh⟩;have e4:I'.card<=r+1:=by dsimp[I'];rw[Bo];exact e9
  have T:=y I' e4 (b 0 c);rw[<-T];have l2:(univ.filter (λv:F (k+1)->F 3=>∀i∈I',v i=b 0 c i)).sum δ=∑p∈(univ ×ˢ univ.filter (λu:F k->F 3=>∀j∈I,u j=c j):Fs (F 3 × (F k->F 3))),δ (b p.1 p.2):=by refine Jz (λv _=>(v x,removeNth x v)) ?_ ?_ ?_ ?_;{intro v R;simp only[X4,X5,Fn,Jp] at R ⊢;intro j hj;have hs:=R (x.succAbove j) (Z2.mpr ⟨j,hj,rfl⟩);simpa[b,Fe,removeNth] using hs};{intro v1 _ v2 _ E;simp only[Prod.mk.injEq] at E;rw[<-Fg x v1,<- Fg x v2,E.1,E.2]};{intro ⟨a,w⟩ hw;simp only[Jp,X5,X4,Fn] at hw;refine ⟨b a w,?_,?_⟩;{simp only[X4,X5,Fn];intro i V;rcases Z2.mp V with ⟨j,hj,rfl⟩;simp[b,Fe,hw j hj]};{simp[b,Z4]}};{intro v _;simp[b,Fg]}
  rw[l2,Ki];refine X7 rfl (λw _=>?_)
  simp only[d0,c0,c2,c1,Mp]
 have hδ0_nz:∃w,c0 w≠0:=by
  refine ⟨removeNth x v1,?_⟩
  dsimp[c0,b];rwa[<-l9,Fg]
 by_cases z:∃w,d0 w≠0
 {
 have e8:=ih (r+1) d0 (by omega) hδsum_even Q z;have l4:(univ.filter (λn:F k->F 3=>d6 n/\d0 n<0)).card<=(univ.filter (λu:F (k+1)->F 3=>d6 u/\δ u<0)).card:=by
  refine Bp
   (λn=>if c0 n<0 then b4 (b 0 n) else if c2 n<0 then b4 (b 1 n) else b4 (b 2 n)) ?_ ?_
  {
 intro n h3;simp only[Bq,X4,X5,Fn] at h3 ⊢;have B:∀a,δ (b4 (b a n))=δ (b a n):=λa=>by
  rcases d5 (b a n) with T|⟨D,_⟩|⟨s,g⟩
  {rw[T];simp[b4]};{simp[b4,D]};{simp[b4,s,g,f]}
 split_ifs with C h1;{exact ⟨f7 _,by rw[B];exact C⟩};{exact ⟨f7 _,by rw[B];exact h1⟩}
 {
 have h2:c1 n<0:=by dsimp[d0] at h3;linarith
 exact ⟨f7 _,by rw[B];exact h2⟩}}
  {
 intro u1 N u2 X E;simp only[Bq,X4,X5,Fn] at N X;have L:∀a n,d6 n->b4 (removeNth x (b4 (b a n)))=n:=by
  intro a n M;have H:b4 (b a n)=b a n\/b4 (b a n)= -b a n:=by
   rcases d5 (b a n) with C|⟨D,_⟩|⟨s,g⟩
   {left;simp[b4,C]};{left;simp[b4,D]};{right;simp[b4,s,g]}
  rcases H with hc|hc
  {rw[hc];dsimp[b];rw[Kl];exact M};{rw[hc,e];dsimp[b];rw[Kl,B0];exact M}
 have e5:b4 (removeNth x (if c0 u1<0 then b4 (b 0 u1) else if c2 u1<0 then b4 (b 1 u1) else b4 (b 2 u1)))=u1:=by split_ifs <;> exact L _ u1 N.1
 have e7:b4 (removeNth x (if c0 u2<0 then b4 (b 0 u2) else if c2 u2<0 then b4 (b 1 u2) else b4 (b 2 u2)))=u2:=by split_ifs <;> exact L _ u2 X.1
 dsimp only at E;rw[<-e5,<- e7,E]}
 exact Fr e8 l4}
 {
 push_neg at z
 have u0:=ih r c0 (by omega) hδ0_even (A 0) hδ0_nz;have hδ1_nz:∃w,c2 w≠0:=by
  rcases hδ0_nz with ⟨w,hw⟩;by_contra e3;push_neg at e3;have hz:=z w;have b1:=z (-w);have z0:(-2:F 3)=1:=rfl;have r6:c1 w=c2 (-w):=by dsimp[c1,c2];rw[<-z0,<- e 2 w,f]
  dsimp[d0] at hz;rw[e3 w,r6,e3 (-w)] at hz;apply hw;linarith
 have e1:=C3 k r c2 (A 1) hδ1_nz;let S0:=univ.filter (λu:F (k+1)->F 3=>d6 u/\δ u<0/\u x=0);let S1:=univ.filter (λu:F (k+1)->F 3=>d6 u/\δ u<0/\u x≠0);have h6:o0 r<=S0.card:=by
  refine Fr u0 (Bp (λn=>b4 (b 0 n)) ?_ ?_)
  {
 intro n h3;simp only[Bq,X4,X5,Fn] at h3;simp only[S0,Bq,X4,X5,Fn];have B:δ (b4 (b 0 n))=c0 n:=by
  rcases d5 (b 0 n) with C|⟨D,_⟩|⟨s,g⟩
  {rw[C];simp[b4,c0,C]};{simp[b4,D,c0]};{simp[b4,s,g,f,c0]}
 have r2:b4 (b 0 n) x=0:=by
  rcases d5 (b 0 n) with C|⟨D,_⟩|⟨s,g⟩
  {simp[b4,C]};{simp[b4,D,b,Z4]};{simp[b4,s,g,b,Z4]}
 exact ⟨f7 _,B▸h3.2,r2⟩}
  {
 intro u1 N u2 X E;simp only[Bq,X4,X5,Fn] at N X;have L:∀n,d6 n->b4 (removeNth x (b4 (b 0 n)))=n:=by
  intro n M;have H:b4 (b 0 n)=b 0 n\/b4 (b 0 n)= -b 0 n:=by
   rcases d5 (b 0 n) with C|⟨D,_⟩|⟨s,g⟩
   {left;simp[b4,C]};{left;simp[b4,D]};{right;simp[b4,s,g]}
  rcases H with hc|hc
  {rw[hc];dsimp[b];rw[Kl];exact M};{rw[hc,e];dsimp[b];rw[Kl,B0];exact M}
 dsimp only at E;rw[<-L u1 N.1,<- L u2 X.1,E]}
 have w3:2^r<=S1.card:=by
  refine Fr e1 (Bp (λw=>b4 (b 1 w)) ?_ ?_)
  {
 intro w hw;simp only[Bq,X4,X5,Fn] at hw;simp only[S1,Bq,X4,X5,Fn];have B:δ (b4 (b 1 w))=c2 w:=by
  rcases d5 (b 1 w) with C|⟨D,_⟩|⟨s,g⟩
  {have W:=Hg C x;simp[b,Z4] at W};{simp[b4,D,c2]};{simp[b4,s,g,f,c2]}
 have e0:b4 (b 1 w) x≠0:=by
  rcases d5 (b 1 w) with C|⟨D,_⟩|⟨s,g⟩
  {have W:=Hg C x;simp[b,Z4] at W};{simp[b4,D,b,Z4]};{simp[b4,s,g,b,Z4]}
 exact ⟨f7 _,B▸hw,e0⟩}
  {
 intro w1 _ w2 _ E;dsimp only at E;have r1:∀w,b4 (b 1 w)=b 1 w\/b4 (b 1 w)= -b 1 w:=by
  intro w;rcases d5 (b 1 w) with C|⟨D,_⟩|⟨s,g⟩
  {have W:=Hg C x;simp[b,Z4] at W};{left;simp[b4,D]};{right;simp[b4,s,g]}
 rcases r1 w1 with l3|l8 <;> rcases r1 w2 with l7|m0
 {rw[l3,l7] at E;dsimp[b] at E;exact (Mu.mp E).2};{rw[l3,m0] at E;have V:=Hg E x;simp[b,Z4] at V;exact Hh V (by decide)};{rw[l8,l7] at E;have V:=Hg E x;simp[b,Z4] at V;exact Hh V (by decide)};{rw[l8,m0] at E;have r0:=neg_inj.mp E;dsimp[b] at r0;exact (Mu.mp r0).2}}
 have e6:Disjoint S0 S1:=by rw[Ao];intro u r9 N;exact (X4.mp N).2.2.2 (X4.mp r9).2.2.2
 have S:S0∪S1⊆univ.filter (λu=>d6 u/\δ u<0):=by
  intro u hu;rcases Am.mp hu with h|h <;>
   exact X4.mpr ⟨X5 _,(X4.mp h).2.1,(X4.mp h).2.2.1⟩
 have w5:=U9 (r:=r+1) (by omega);simp only[Ls] at w5
 calc o0 (r+1)<=o0 r+2^r:=w5
  _<=S0.card+S1.card:=Ko h6 w3
  _=(S0∪S1).card:=(Aw e6).symm
  _<=_:=Y9 S}}
def d3 {k:Nat}(u:F k->F 3)(I:Fs (F k))(c:F k->F 3):Nat:=(if ∀i∈I,u i=c i then 1 else 0)+(if ∀i∈I,-u i=c i then 1 else 0)
def i4 {k m:Nat}(A:F k->F m->F 3)(u:F k->F 3):Nat:=(univ.filter (λj:F m=>b4 (i8 A j)=u)).card
lemma G3 {k m:Nat}(A:F k->F m->F 3):∑u∈univ.filter (λu:F k->F 3=>d6 u),i4 A u=m:=by
 classical
 have f:∀u:F k->F 3,(i4 A u:Nat)=∑j:F m,if b4 (i8 A j)=u then 1 else 0:=λu=>by simp only[i4,Ju,Br]
 simp_rw [f];rw[Bb];have d:∀j:F m,(∑u∈univ.filter (λu:F k->F 3=>d6 u),if b4 (i8 A j)=u then 1 else 0)=1:=λj=>by rw[Ad (b4 (i8 A j))];{simp};{intro u _ b;simp[Ne.symm b]};{intro e;exfalso;exact e (X4.mpr ⟨X5 _,f7 _⟩)}
 simp[d]
lemma x7 {k m:Nat}(A:F k->F m->F 3)(I:Fs (F k))(c:F k->F 3):j4 A I c=∑u∈univ.filter (λu:F k->F 3=>d6 u),d3 u I c*i4 A u:=by
 classical
 have v:∀j:F m,d3 (b4 (i8 A j)) I c=(if ∀i∈I,A i j=c i then 1 else 0)+(if ∀i∈I,-A i j=c i then 1 else 0):=by
  intro j;rcases d5 (i8 A j) with n|⟨s,_⟩|⟨d,f⟩
  {have b:b4 (i8 A j)=i8 A j:=(by simp[b4,n]);rw[b];dsimp[d3];rfl};{have b:b4 (i8 A j)=i8 A j:=(by simp[b4,s]);rw[b];dsimp[d3];rfl};{have b:b4 (i8 A j)= -i8 A j:=(by simp[b4,d,f]);rw[b];dsimp[d3];simp only[i8,Hn];rw[Fy];rfl}
 unfold j4;rw[Ju,Ju,Br,Br,<- Aq];simp_rw [<-v];have r:∀u:F k->F 3,d3 u I c*i4 A u=∑j:F m,if b4 (i8 A j)=u then d3 (b4 (i8 A j)) I c else 0:=by intro u;simp only[i4,Ju,Br,Z1,mul_ite,Gc,Gf];refine X7 rfl (λj _=>by split_ifs with h <;> simp[h])
 simp_rw [r];rw[Bb];refine X7 rfl (λj _=>?_)
 rw[Ad (b4 (i8 A j))];{simp};{intro u _ e;simp[Ne.symm e]};{intro g;exfalso;exact g (X4.mpr ⟨X5 _,f7 _⟩)}
lemma O3 {k:Nat}(v:F k->F 3)(I:Fs (F k))(c:F k->F 3):d3 (b4 v) I c=d3 v I c:=by
 rcases d5 v with f|⟨g,_⟩|⟨d,e⟩
 {have b:b4 v=v:=(by simp[b4,f]);rw[b]};{have b:b4 v=v:=(by simp[b4,g]);rw[b]};{have b:b4 v= -v:=(by simp[b4,d,e]);rw[b];dsimp[d3];simp only[Fj,Hn];rw[Fy]}
lemma S9 {k m r N:Nat}(A:F k->F m->F 3)(e3:r=k\/m<o0 r)(e5:r<=k)(b:F N->F k->F 3)(x:F N->O)(h1:∀idx,0<=x idx)(h2:∀I:Fs (F k),I.card<=r->∀c:F k->F 3,(∑idx:F N,(d3 (b idx) I c:O)*x idx)=(j4 A I c:O)):∀u:F k->F 3,d6 u->(∑idx∈univ.filter (λidx=>b4 (b idx)=u),x idx)=(i4 A u:O):=by
 classical
 let X (u:F k->F 3):O:=∑idx∈univ.filter (λidx=>b4 (b idx)=u),x idx;have U:∀u,0<=X u:=λu=>Bf (λidx _=>h1 idx)
 let j (v:F k->F 3):O:=
  if v=0 then 2*(X 0-(i4 A 0:O))
  else X (b4 v)-(i4 A (b4 v):O)
 have h8:∀v,j (-v)=j v:=λv=>by by_cases H:v=0;{subst H;simp[j]};{have e1: -v≠0:=neg_ne_zero.mpr H;simp only[j,H,e1,↓reduceIte,B0]}
 have Q:∀I:Fs (F k),I.card<=r->∀c:F k->F 3,(∑v∈univ.filter (λw=>∀i∈I,w i=c i),j v)=0:=by
  intro I hI c;have P:(∑v∈univ.filter (λw=>∀i∈I,w i=c i),j v)=∑u∈univ.filter (λu:F k->F 3=>d6 u),(d3 u I c:O)*(X u-(i4 A u:O)):=by
   have n:Set.PairwiseDisjoint (↑(univ.filter (λu:F k->F 3=>d6 u)):Set (F k->F 3)) (λu=>univ.filter (λw=>(∀i∈I,w i=c i)/\b4 w=u)):=by intro u1 _ u2 _ h4;dsimp[Function.onFun];rw[Ao];intro v e2 e4;exact h4 ((X4.mp e2).2.2.symm.trans (X4.mp e4).2.2)
   have C:(univ.filter (λu:F k->F 3=>d6 u)).biUnion (λu=>univ.filter (λw=>(∀i∈I,w i=c i)/\b4 w=u))=univ.filter (λw=>∀i∈I,w i=c i):=by ext v;simp only[X4,X5,Ba,Fn];constructor;{rintro ⟨_,_,H,_⟩;exact H};{intro H;exact ⟨b4 v,f7 v,H,rfl⟩}
   have w2:(∑v∈univ.filter (λw=>∀i∈I,w i=c i),j v)=∑u∈univ.filter (λu:F k->F 3=>d6 u),∑v∈univ.filter (λw=>(∀i∈I,w i=c i)/\b4 w=u),j v:=(by rw[<-C,Av n]);rw[w2];refine X7 rfl (λu E=>?_)
   have f:d6 u:=(X4.mp E).2;rcases (H3 u).mp f with rfl|s
   {
 have h:univ.filter (λw:F k->F 3=>(∀i∈I,w i=c i)/\b4 w=0)=if ∀i∈I,(0:F k->F 3) i=c i then {0} else ∅:=by
  have v0:∀w:F k->F 3,b4 w=0↔w=0:=λw=>by
   rcases d5 w with y|⟨hp,_⟩|⟨h3,h5⟩
   {simp[b4,y]};{simp[b4,hp,u8 hp]};{simp only[b4,h3,h5,↓reduceIte,neg_eq_zero]}
  ext w;by_cases y:∀i∈I,(0:F k->F 3) i=c i;{simp only[X4,X5,Fn,v0,Ig y,Z8];exact ⟨λD=>D.2,λD=>⟨by rw[D];exact y,D⟩⟩};{simp only[X4,X5,Fn,v0,Ih y,Bg,Fp];rintro ⟨D,rfl⟩;exact y D}
 rw[h];by_cases y:∀i∈I,(0:F 3)=c i;{have h6:∀i∈I,(0:F k->F 3) i=c i:=y;rw[Ig h6,Jt];simp only[j,↓reduceIte,d3,Fl,Hm];rw[Ig y];push_cast;ring};{have h6:¬ ∀i∈I,(0:F k->F 3) i=c i:=y;rw[Ih h6,Finset.sum_empty];simp only[d3,Fl,Hm];rw[Ih y];simp}}
   {
 have d:u≠0:=u8 s;have w5: -u≠0:=neg_ne_zero.mpr d;have e0:u≠-u:=λhe=>w8 s (he▸s);have V:univ.filter (λw:F k->F 3=>(∀i∈I,w i=c i)/\b4 w=u)=({u,-u}:Fs (F k->F 3)).filter (λw=>∀i∈I,w i=c i):=by
  ext w;simp only[X4,X5,Bm,Z8,Fn];constructor
  {
 rintro ⟨D,T⟩;refine ⟨?_,D⟩
 rcases d5 w with y|⟨hp,_⟩|⟨h3,h5⟩
 {left;rw[<-T,y];simp[b4]};{left;rw[<-T];simp[b4,hp]};{right;rw[<-T];simp[b4,h3,h5]}}
  {rintro ⟨rfl|rfl,D⟩;{exact ⟨D,f⟩};{exact ⟨D,by rw[B0];exact f⟩}}
 rw[V,Br,Finset.sum_pair e0];have w1:b4 (-u)=u:=by rw[B0];exact f
 have v2:b4 u=u:=f;simp only[j,d,w5,↓reduceIte,w1,v2,d3,Fj];split_ifs <;> simp <;> ring}
  rw[P];have M:(∑u∈univ.filter (λu:F k->F 3=>d6 u),(d3 u I c:O)*X u)=∑idx:F N,(d3 (b idx) I c:O)*x idx:=by
   have S:∀u:F k->F 3,(d3 u I c:O)*X u=∑idx∈univ.filter (λidx=>b4 (b idx)=u),(d3 (b idx) I c:O)*x idx:=by
    intro u;dsimp[X];rw[Z1];refine X7 rfl (λidx w4=>?_)
    rw[<-(X4.mp w4).2,O3]
   have g:∀u:F k->F 3,(∑idx∈univ.filter (λidx=>b4 (b idx)=u),(d3 (b idx) I c:O)*x idx)=∑idx:F N,if b4 (b idx)=u then (d3 (b idx) I c:O)*x idx else 0:=λu=>Br _ _;simp_rw [S,g];rw[Bb];refine X7 rfl (λidx _=>?_)
   rw[Ad (b4 (b idx))];{simp};{intro u _ h4;simp[Ne.symm h4]};{intro hm;exfalso;exact hm (X4.mpr ⟨X5 _,f7 _⟩)}
  have L:(∑u∈univ.filter (λu:F k->F 3=>d6 u),(d3 u I c:O)*(i4 A u:O))=(j4 A I c:O):=by have w0:=(x7 A I c).symm;simpa[Nr,Nat.cast_mul] using Hf (Nat.cast (R:=O)) w0
  have B:(∑u∈univ.filter (λu:F k->F 3=>d6 u),(d3 u I c:O)*(X u-(i4 A u:O)))=(∑u∈univ.filter (λu:F k->F 3=>d6 u),(d3 u I c:O)*X u)-(∑u∈univ.filter (λu:F k->F 3=>d6 u),(d3 u I c:O)*(i4 A u:O)):=(by simp_rw [Jm,Ar]);rw[B,M,h2 I hI c,L,sub_self]
 have Y:∀v,j v=0:=by
  by_contra h7
  push_neg at h7
  rcases e3 with hk|e6
  {
 rcases h7 with ⟨v,H⟩;have e:=Q univ (by simp[hk]) v;have W:univ.filter (λw:F k->F 3=>∀i∈(univ:Fs (F k)),w i=v i)={v}:=by ext w;simp only[X4,X5,true_implies,Fn,Z8];exact funext_iff.symm
 rw[W,Jt] at e;exact H e}
  {
 have K:=C9 k r j e5 h8 Q h7;let Sneg:=univ.filter (λu:F k->F 3=>d6 u/\j u<0);have h9:∀u∈Sneg,1<=i4 A u:=by
  intro u E;simp only[Sneg,X4,X5,Fn] at E;have z:X u<(i4 A u:O):=by
   by_cases d:u=0;{subst d;simp only[j,↓reduceIte] at E;linarith}
   {
 have f:b4 u=u:=by
  rcases (H3 u).mp E.1 with rfl|s
  {exact Hh rfl d};{simp[b4,s]}
 simp only[j,d,↓reduceIte,f] at E;linarith}
  exact Kp (Nat.cast_pos.mp (Fu (U u) z))
 have w3:o0 r<=m:=by
  calc o0 r<=Sneg.card:=K
   _=∑_u∈Sneg,1:=by simp
   _<=∑u∈Sneg,i4 A u:=Z5 h9
   _<=∑u∈univ.filter (λu:F k->F 3=>d6 u),i4 A u:=
        Finset.sum_le_sum_of_subset_of_nonneg
         (λu E=>X4.mpr ⟨X5 _,(X4.mp E).2.1⟩)
         (λ_ _ _=>Nb _)
   _=m:=G3 A
 omega}
 intro u E;have v1:=Y u;by_cases d:u=0;{subst d;simp only[j,↓reduceIte] at v1;linarith}
 . have f:b4 u=u:=by
    rcases (H3 u).mp E with rfl|s
    {exact Hh rfl d};{simp[b4,s]}
   simp only[j,d,↓reduceIte,f] at v1;linarith
lemma F0 {n C:Nat}(B:Mx (F n) (F n) Int)(k:∀i j,|(B i j:O)|<=(C:O)):
 |(B.det:O)|<=(factorial n:O)*(C:O)^n:=by
 let e:Mx (F n) (F n) O:=(castRingHom O).mapMatrix B;have d:(B.det:O)=e.det:=Lk (castRingHom O) B;rw[d]
 calc |e.det|
  <=∑b:Perm (F n),|((Perm.sign b:Int):O)*∏i:F n,e (b i) i|:=by
       rw[Matrix.det_apply'];simpa[Units.smul_def,zsmul_eq_mul] using
        Ac (λb:Perm (F n)=>
         ((Perm.sign b:Int):O)*∏i:F n,e (b i) i) univ
  _<=∑_b:Perm (F n),(C:O)^n:=by
       refine Z5 (λb _=>?_)
       have g:|(Perm.sign b:Int)| =1:=by rcases Int.units_eq_one_or (Perm.sign b) with h|h <;> simp[h]
       rw[Gr];have f:|((Perm.sign b:Int):O)| =1:=(by exact_mod_cast g);rw[f,Gb,Finset.abs_prod]
       calc ∏i:F n,|e (b i) i|
        <=∏_i:F n,(C:O):=Finset.prod_le_prod₀ (λi _=>Gu _) (λi _=>by simpa[e] using k (b i) i)
        _=(C:O)^n:=by simp
  _=(factorial n:O)*(C:O)^n:=by rw[At,Bd,Fintype.card_perm,Ka,Jn]
lemma T2 {N R C:Nat}(r7:1<=C)(M:F R->F N->Int)(hM:∀b i,(M b i).natAbs<=C)(e:F N->O)(X:∀i,0<=e i)(f2:∀z:F N->O,(∀i,0<=z i)->(∀b,(∑i,(M b i:O)*z i)=∑i,(M b i:O)*e i)->z=e)(u:F N->O)(t:O)(f1:0<=t)(ha:∀i,-t<=u i)(l5:∀b,|∑i,(M b i:O)*u i - ∑i,(M b i:O)*e i|<=t):∀i0:F N,|u i0-e i0|<=((factorial (N+1):O)*(C:O)^(N+1))*t:=by
 classical
 intro i0;let w:F N->O:=λi=>u i-e i;by_cases hh:w i0=0;{rw[show u i0-e i0=w i0 from rfl,hh,abs_zero];positivity}
 have hq:0<t:=by
  rcases lt_or_eq_of_le f1 with w4|l4
  {exact w4}
  {
 exfalso;have vb:∀i,0<=u i:=λi=>by linarith [ha i]
 have wn:∀b,(∑i,(M b i:O)*u i)=∑i,(M b i:O)*e i:=λb=>by have h:=l5 b;rw[<-l4] at h;linarith [abs_nonpos_iff.mp h]
 have vf:=f2 u vb wn;exact hh (by dsimp[w];rw[vf];ring)}
 let S:Fs (F N):=univ.filter (λi=>e i=0);have qv:∀d:F N->O,(∀i∈S,0<=d i)->(∀b,(∑i,(M b i:O)*d i)=0)->d=0:=by
  intro d a1 qn;let j2:Fs (F N):=univ.filter (λi=>e i≠0/\d i<0);have j0:∃w1:O,0<w1/\∀i,0<=e i+w1*d i:=by
   by_cases h4:j2.Nonempty
   {
 let w1:O:=j2.inf' h4 (λi=>e i/(-d i));have h5:0<w1:=by
  refine (Oj h4).mpr (λi hi=>?_)
  have wm:=(X4.mp hi).2;have wy:0<e i:=Iw (X i) (Ne.symm wm.1);have qs:0 < -d i:=neg_pos.mpr wm.2;exact div_pos wy qs
 refine ⟨w1,h5,λi=>?_⟩
 by_cases E:e i=0;{have hj:i∈S:=X4.mpr ⟨X5 _,E⟩;linarith [a1 i hj,Hq (Fv h5) (a1 i hj)]};{by_cases qr:d i<0;{have va:i∈j2:=X4.mpr ⟨X5 _,E,qr⟩;have s0:w1<=e i/(-d i):=Finset.inf'_le _ va;have qs:0 < -d i:=neg_pos.mpr qr;have b2:=(Ic qs).mp s0;linarith};{have wa:0<=d i:=not_lt.mp qr;exact Hr (X i) (Hq (Fv h5) wa)}}}
   {
 refine ⟨1,zero_lt_one,λi=>?_⟩
 by_cases E:e i=0;{have hj:i∈S:=X4.mpr ⟨X5 _,E⟩;linarith [a1 i hj]}
 {
 have wa:0<=d i:=by by_contra w4;exact h4 ⟨i,X4.mpr ⟨X5 _,E,not_le.mp w4⟩⟩
 exact Hr (X i) (by linarith)}}
  rcases j0 with ⟨w1,wi,qj⟩;have ht:(λi=>e i+w1*d i)=e:=by
   refine f2 _ qj (λb=>?_)
   simp_rw [mul_add,Aq];have hm:(∑i,(M b i:O)*(w1*d i))=w1*∑i,(M b i:O)*d i:=by rw[Z1];refine X7 rfl (λi _=>by ring)
   rw[hm,qn b,Gf,Gg]
  ext i;have hi:=Hg ht i;have qt:w1*d i=0:=(by linarith);exact (Ir.mp qt).resolve_left (Hv wi)
 let s:Int:=if 0<w i0 then 1 else -1;have qb:(s:O)*w i0=|w i0|:=by
  rcases Jc hh with w4|wk
  {have wh:¬ (0<w i0):=not_lt.mpr (Fv w4);simp[s,wh,abs_of_neg w4]};{simp[s,wk,If wk]}
 let y0:F N->O:=λi=>w i / |w i0|
 let K:O:=t / |w i0|
 have U:0 < |w i0|:=abs_pos.mpr hh;have w2:0<K:=div_pos hq U;let g:=Unit ⊕ F N ⊕ F R ⊕ F R
 let A:g->F (N+1)->Int:=λr=>
  match r with
  | Sum.inl _=>snoc (α:=λ_=>Int) 0 1
  | Sum.inr (Sum.inl i)=>
   if e i=0 then snoc (α:=λ_=>Int) (single i 1) 1
   else snoc (α:=λ_=>Int) 0 1
  | Sum.inr (Sum.inr (Sum.inl b))=>snoc (α:=λ_=>Int) (M b) 1
  | Sum.inr (Sum.inr (Sum.inr b))=>snoc (α:=λ_=>Int) (λi=> -M b i) 1
 let v2:F (N+1)->Int:=snoc (α:=λ_=>Int) (single i0 s) 0;let D:g->F (N+1)->O:=λr j=>(A r j:O);let H:F (N+1)->O:=λj=>(v2 j:O);have z2:∀r j,|(A r j:O)|<=(C:O):=by
  intro r j;have e9:(1:O)<=(C:O):=(by exact_mod_cast r7);have s1:(0:O)<=(C:O):=(by positivity);cases r with
  | inl _=>
   refine lastCases ?_ (λi=>?_) j;{simp[A,e9]};{simp[A,s1]}
  | inr r1=>
   cases r1 with
   | inl i=>
    by_cases E:e i=0;{refine lastCases ?_ (λi'=>?_) j;{simp[A,E,e9]};{simp[A,E];by_cases he:i'=i <;> simp[he,e9,s1]}};{refine lastCases ?_ (λi'=>?_) j;{simp[A,E,e9]};{simp[A,E,s1]}}
   | inr r2=>
    cases r2 with
    | inl b=>
     refine lastCases ?_ (λi=>?_) j;{simp[A,e9]}
     {
 simp only[A,Ff];have h1:|M b i|<=(C:Int):=by rw[Fb];exact_mod_cast hM b i
 exact_mod_cast h1}
    | inr b=>
     refine lastCases ?_ (λi=>?_) j;{simp[A,e9]}
     {
 simp only[A,Ff,Nt,Gs];have h1:|M b i|<=(C:Int):=by rw[Fb];exact_mod_cast hM b i
 exact_mod_cast h1}
 have e7:∀j,|(v2 j:O)|<=(C:O):=by
  intro j;have e9:(1:O)<=(C:O):=(by exact_mod_cast r7);have s1:(0:O)<=(C:O):=(by positivity);refine lastCases ?_ (λi=>?_) j;{simp[v2,s1]}
  {
 dsimp[v2];rw[Ff];by_cases he:i=i0
 {
 subst he;simp only[Pi.single_eq_same];have wu:|(s:O)| =1:=by dsimp[s];split_ifs <;> simp
 rw[wu];exact e9}
 {simp[Lu he,s1]}}
 have f:∀(v:F N->Int) (c:Int) (z:F (N+1)->O),(λj=>((snoc (α:=λ_=>Int) v c j:Int):O)) ⬝ᵥ z=
  (∑i:F N,(v i:O)*z (castSucc i))+(c:O)*z (last N):=by
  intro v c z;simp only[dotProduct,Fh,Ff,La]
 have u2:∀z:F (N+1)->O,H ⬝ᵥ z=(s:O)*z (castSucc i0):=by intro z;have h:=f (single i0 s) 0 z;change H ⬝ᵥ z=_ at h;rw[h,Lb,Gd,Gg];rw[Ad i0];{simp};{intro i _ h4;simp[Lu h4]};{intro l0;exact Hh (X5 i0) l0}
 have w3:∀z,D (Sum.inl ()) ⬝ᵥ z=z (last N):=by intro z;have h:=f 0 1 z;change D (Sum.inl ()) ⬝ᵥ z=_ at h;simp[h]
 have e4:∀i z,D (Sum.inr (Sum.inl i)) ⬝ᵥ z=if e i=0 then z (castSucc i)+z (last N) else z (last N):=by
  intro i z;by_cases E:e i=0
  {
 have h:=f (single (M:=λ_=>Int) i 1) 1 z;have h':D (Sum.inr (Sum.inl i)) ⬝ᵥ z=(∑i':F N,((single (M:=λ_=>Int) i 1 i':Int):O)*z (castSucc i'))+
  ((1:Int):O)*z (last N):=by
  simpa[D,A,E] using h
 rw[h',Ad i (λi' _ h4=>by
  have h0:single (M:=λ_=>Int) i 1 i'=0:=Lu h4 1;rw[h0,Lb,Gd]) (λh=>Hh (X5 _) h)]
 simp[E]}
  {have h:=f 0 1 z;have h':D (Sum.inr (Sum.inl i)) ⬝ᵥ z=(∑i':F N,((0:Int):O)*z (castSucc i'))+((1:Int):O)*z (last N):=(by simpa[D,A,E] using h);simp[h',E]}
 have w5:∀b z,D (Sum.inr (Sum.inr (Sum.inl b))) ⬝ᵥ z=(∑i:F N,(M b i:O)*z (castSucc i))+z (last N):=by intro b z;have h:=f (M b) 1 z;simpa[D,A] using h
 have v1:∀b z,D (Sum.inr (Sum.inr (Sum.inr b))) ⬝ᵥ z= -(∑i:F N,(M b i:O)*z (castSucc i))+z (last N):=by intro b z;have h:=f (λi=> -M b i) 1 z;have h':D (Sum.inr (Sum.inr (Sum.inr b))) ⬝ᵥ z=(∑i:F N,(-M b i:Int)*z (castSucc i))+((1:Int):O)*z (last N):=(by simpa[D,A] using h);rw[h'];simp[Be]
 have e0:∀d:F (N+1)->O,(∀r,0<=D r ⬝ᵥ d)->d (last N)<=0->d=0:=by
  intro d e1 n;have e6:0<=d (last N):=(by simpa[w3 d] using e1 (Sum.inl ()));have Q:d (last N)=0:=le_antisymm n e6;have a1:∀i∈S,0<=d (castSucc i):=by intro i hi;have E:e i=0:=(X4.mp hi).2;have h1:=e1 (Sum.inr (Sum.inl i));rw[e4,Ig E,Q,Gg] at h1;exact h1
  have qn:∀b,(∑i:F N,(M b i:O)*d (castSucc i))=0:=by intro b;have hp:=e1 (Sum.inr (Sum.inr (Sum.inl b)));have hn:=e1 (Sum.inr (Sum.inr (Sum.inr b)));rw[w5,Q,Gg] at hp;rw[v1,Q,Gg] at hn;linarith
  have vc:=qv (λi=>d (castSucc i)) a1 qn;ext j;refine lastCases Q (λi=>?_) j
  exact Hg vc i
 let z0:F (N+1)->O:=snoc (α:=λ_=>O) y0 K;have qa:H ⬝ᵥ z0=1:=by rw[u2,show z0 (castSucc i0)=y0 i0 from by simp[z0]];dsimp[y0];rw[<-mul_div_assoc,qb,div_self (Hv U)]
 have qc:∀r,0<=D r ⬝ᵥ z0:=by
  intro r;cases r with
  | inl _=>rw[w3];exact Fv (by simpa[z0] using w2)
  | inr r1=>
   cases r1 with
   | inl i=>
    rw[e4];split_ifs with E;{simp only[z0,Ff,La];dsimp[y0,K,w];rw[E,sub_zero,<- add_div];exact Ht (by linarith [ha i]) (Fv U)};{exact Fv (by simpa[z0] using w2)}
   | inr r2=>
    cases r2 with
    | inl b=>
     rw[w5];simp only[z0,Ff,La];dsimp[y0,K,w];have e5:(∑i:F N,(M b i:O)*((u i-e i) / |w i0|))=(∑i:F N,(M b i:O)*u i - ∑i:F N,(M b i:O)*e i) / |w i0|:=by rw[<-Ar,Jw];refine X7 rfl (λi _=>by ring)
     rw[e5,<- add_div];exact Ht (by linarith [(Gq.mp (l5 b)).1]) (Fv U)
    | inr b=>
     rw[v1];simp only[z0,Ff,La];dsimp[y0,K,w];have e5:(∑i:F N,(M b i:O)*((u i-e i) / |w i0|))=(∑i:F N,(M b i:O)*u i - ∑i:F N,(M b i:O)*e i) / |w i0|:=by rw[<-Ar,Jw];refine X7 rfl (λi _=>by ring)
     rw[e5,<- Jo,<- add_div];exact Ht (by linarith [(Gq.mp (l5 b)).2]) (Fv U)
 let T (z:F (N+1)->O):Fs g:=univ.filter (λr=>D r ⬝ᵥ z=0);have qk:∀w0:Nat,∀z:F (N+1)->O,Fintype.card g-(T z).card<=w0->H ⬝ᵥ z=1->(∀r,0<=D r ⬝ᵥ z)->z (last N)<=K->∃zf:F (N+1)->O,H ⬝ᵥ zf=1/\(∀r,0<=D r ⬝ᵥ zf)/\zf (last N)<=K/\(∀d:F (N+1)->O,H ⬝ᵥ d=0->(∀r∈T zf,D r ⬝ᵥ d=0)->d=0):=by
  intro w0
  induction w0 with
  | zero=>
   intro z vk r5 k1 h7;refine ⟨z,r5,k1,h7,λd qf hy=>?_⟩
   by_cases n:d (last N)<=0
   {
 exact e0 d (λr=>by
  have a0:r∈T z:=by
   by_contra hb;have s0:(T z).card<=Fintype.card g-1:=by have qp:T z⊆univ.erase r:=λx hx=>Bl.mpr ⟨λhe=>hb (he▸hx),X5 _⟩;have e2:=Y9 qp;rw[Lx (X5 r),Bd] at e2;exact e2
   have r8:1<=Fintype.card g:=Nz.mpr ⟨r⟩;omega
  rw[hy r a0]) n}
   {
 have u0:(-d) (last N)<=0:=by have r8:0<d (last N):=not_le.mp n;simp only[Fj];linarith
 have ve: -d=0:=e0 (-d) (λr=>by
  have a0:r∈T z:=by by_contra hb;have qp:T z⊆univ.erase r:=λx hx=>Bl.mpr ⟨λhe=>hb (he▸hx),X5 _⟩;have e2:=Y9 qp;rw[Lx (X5 r),Bd] at e2;have r8:1<=Fintype.card g:=Nz.mpr ⟨r⟩;omega
  have h1:=hy r a0;simp only[dotProduct_neg,h1,Hm,le_refl]) u0
 simpa using neg_eq_zero.mp ve}
  | succ w0 ih=>
   intro z vk r5 k1 h7;by_cases hK:∃d:F (N+1)->O,d≠0/\H ⬝ᵥ d=0/\(∀r∈T z,D r ⬝ᵥ d=0)
   {
 rcases hK with ⟨d0,hl,hv,b0⟩;let d:F (N+1)->O:=if 0<d0 (last N) then -d0 else d0;have l8:d≠0:=by dsimp[d];split_ifs <;> simp[hl]
 have qo:H ⬝ᵥ d=0:=by dsimp[d];split_ifs <;> simp[hv]
 have hf:∀r∈T z,D r ⬝ᵥ d=0:=λr hr=>by dsimp[d];split_ifs;{rw[dotProduct_neg,b0 r hr,Hm]};{exact b0 r hr}
 have n:d (last N)<=0:=by dsimp[d];split_ifs with h;{simp only[Fj];linarith};{linarith}
 let r4:Fs g:=univ.filter (λr=>D r ⬝ᵥ d<0);have h4:r4.Nonempty:=by
  by_contra wb;rw[Bk] at wb;have qj:∀r,0<=D r ⬝ᵥ d:=λr=>by by_contra w4;have hm:r∈r4:=X4.mpr ⟨X5 _,not_le.mp w4⟩;rw[wb] at hm;simp at hm
  exact l8 (e0 d qj n)
 let h3:O:=r4.inf' h4 (λr=> -(D r ⬝ᵥ z)/(D r ⬝ᵥ d));have h6:0<h3:=by
  refine (Oj h4).mpr (λr hr=>?_)
  have wc:D r ⬝ᵥ d<0:=(X4.mp hr).2;have hb:r∉T z:=λl0=>by linarith [hf r l0]
  have vi:D r ⬝ᵥ z≠0:=λhe=>hb (X4.mpr ⟨X5 _,he⟩);have r8:0<D r ⬝ᵥ z:=Iw (k1 r) (Ne.symm vi);exact div_pos_of_neg_of_neg (neg_neg_of_pos r8) wc
 let z':F (N+1)->O:=z+h3•d;have qg:H ⬝ᵥ z'=1:=by dsimp[z'];rw[Hw,Hy,Hc,qo,Gf,Gg,r5]
 have qh:∀r,0<=D r ⬝ᵥ z':=by intro r;dsimp[z'];rw[Hw,Hy,Hc];by_cases j1:D r ⬝ᵥ d<0;{have hw:r∈r4:=X4.mpr ⟨X5 _,j1⟩;have s0:h3<= -(D r ⬝ᵥ z)/(D r ⬝ᵥ d):=Finset.inf'_le _ hw;have hm:h3*(-(D r ⬝ᵥ d))<=D r ⬝ᵥ z:=(Ic (neg_pos.mpr j1)).mp (by simpa[div_neg,Jo,Hn] using s0);linarith};{exact Hr (k1 r) (Hq (Fv h6) (not_lt.mp j1))}
 have i1:z' (last N)<=K:=by
  have s0:z' (last N)<=z (last N):=by change z (last N)+h3*d (last N)<=z (last N);linarith [Jk (Fv h6) n]
  exact Fr s0 h7
 rcases Finset.exists_mem_eq_inf' h4 (λr=> -(D r ⬝ᵥ z)/(D r ⬝ᵥ d)) with ⟨r0,ww,qd⟩;have hg:D r0 ⬝ᵥ d<0:=(X4.mp ww).2;have hz:r0∉T z:=λl0=>by linarith [hf r0 l0]
 have b1:r0∈T z':=by
  refine X4.mpr ⟨X5 _,?_⟩
  dsimp[z'];rw[Hw,Hy,Hc];have wr:h3= -(D r0 ⬝ᵥ z)/(D r0 ⬝ᵥ d):=qd;rw[wr,Im _ (ne_of_lt hg)];ring
 have e5:T z ⊂ T z':=Kc.mpr ⟨λr hr=>by
  refine X4.mpr ⟨X5 _,?_⟩
  dsimp[z'];rw[Hw,Hy,Hc,hf r hr,Gf,Gg];exact (X4.mp hr).2,λl4=>hz (l4▸b1)⟩
 have qy:(T z).card<(T z').card:=Lo e5;have qe:(T z').card<=Fintype.card g:=Finset.card_le_univ _;have wo:Fintype.card g-(T z').card<=w0:=(by omega);exact ih z' wo qg qh i1}
   {
 push_neg at hK
 exact ⟨z,r5,k1,h7,λd qf hy=>by
  by_contra h4;rcases hK d h4 qf with ⟨r,hr,qu⟩;exact qu (hy r hr)⟩}
 rcases qk (Fintype.card g-(T z0).card) z0 Hi qa qc (by simp[z0]) with
  ⟨zf,r6,r3,r9,l9⟩
 have hs:∀j:Nat,j<=N->∃Y:F (j+1)->F (N+1)->Int,Y 0=v2/\(∀k:F j,∃r∈T zf,Y k.succ=A r)/\(∀c:F (j+1)->O,(∑k,c k•(λp=>(Y k p:O)))=0->c=0):=by
  intro j
  induction j with
  | zero=>
   intro _;refine ⟨λ_=>v2,rfl,λk=>Fin.elim0 k,λc hc=>?_⟩
   funext k;fin_cases k;have hp:=Hg hc (castSucc i0);simp only[Ak,Ah,Hc,Fl] at hp;have wj:(v2 (castSucc i0):O)=(s:O):=(by simp[v2]);rw[wj] at hp;change ∑x:F 1,c x*(s:O)=0 at hp;rw[Fin.sum_univ_one] at hp;have qm:(s:O)≠0:=by dsimp[s];split_ifs <;> norm_num
   exact (Ir.mp hp).resolve_right qm
  | succ j vh=>
   intro wx;rcases vh (Nat.le_of_succ_le wx) with ⟨Y,h0,hT,we⟩;let W:F (j+1)->F (N+1)->O:=λk p=>(Y k p:O)
   let L:(F (N+1)->O) →ₗ[O] (F (j+1)->O):=
    {toFun:=λd k=>W k ⬝ᵥ d
     map_add':=λx y=>by ext k;simp[Hw]
     map_smul':=λa x=>by ext k;simp[Hy]}
   have qx:∃d:F (N+1)->O,d≠0/\∀k,W k ⬝ᵥ d=0:=by
    by_contra e3;have wf:Function.Injective L:=by rw[<-LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'];intro d hd;by_contra wd;exact e3 ⟨d,wd,λk=>Hg hd k⟩
    have wv:=LinearMap.finrank_le_finrank_of_injective wf;rw[Module.finrank_fin_fun,Module.finrank_fin_fun] at wv;omega
   rcases qx with ⟨d,l8,k2⟩;have qi:∃r∈T zf,D r ⬝ᵥ d≠0:=by
    by_contra e3
    push_neg at e3
    have hu:H ⬝ᵥ d=0:=by have:=k2 0;simpa[W,h0,H] using this
    exact l8 (l9 d hu e3)
   rcases qi with ⟨I,t0,l1⟩;let h8:F (j+2)->F (N+1)->Int:=snoc (α:=λ_=>F (N+1)->Int) Y (A I);refine ⟨h8,?_,?_,?_⟩;{change snoc (α:=λ_=>F (N+1)->Int) Y (A I) (castSucc 0)=v2;rw[Ff,h0]};{intro k;refine lastCases ?_ (λk'=>?_) k;{change ∃r∈T zf,snoc (α:=λ_=>F (N+1)->Int) Y (A I) (last (j+1))=A r;rw[La];exact ⟨I,t0,rfl⟩};{change ∃r∈T zf,snoc (α:=λ_=>F (N+1)->Int) Y (A I) (castSucc k'.succ)=A r;rw[Ff];exact hT k'}}
   {
 intro c hc;have P:(∑k:F (j+1),c (castSucc k)•W k)+c (last (j+1))•(D I)=0:=by
  have wz:=hc;ext p;have hp:=Hg wz p;simp only[Ak,Ah,Hc,Fh,Fl] at hp ⊢;have h1:∀k:F (j+1),(h8 (castSucc k) p:O)=W k p:=λk=>by simp[h8,W,Ff]
  have h2:(h8 (last (j+1)) p:O)=D I p:=(by simp[h8,D,La]);simpa[h1,h2] using hp
 have l7:((∑k:F (j+1),c (castSucc k)•W k)+c (last (j+1))•(D I)) ⬝ᵥ d=0:=(by rw[P,zero_dotProduct]);rw[Hx,sum_dotProduct] at l7;simp only[Hz,Hc,k2,Gf,Bs,Gh,Ir] at l7;have m0:c (last (j+1))=0:=l7.resolve_right l1;rw[m0,zero_smul,Gg] at P;have u1:=we (λk=>c (castSucc k)) P;funext k;refine lastCases m0 (λk'=>?_) k
 exact Hg u1 k'}
 rcases hs N Hi with ⟨B_fn,qz,wl,hk⟩;let B:Mx (F (N+1)) (F (N+1)) Int:=Matrix.of B_fn;let BR:Mx (F (N+1)) (F (N+1)) O:=(castRingHom O).mapMatrix B;have c2:∀c:F (N+1)->O,BR.transpose.mulVec c=0->c=0:=by
  intro c hc;refine hk c ?_
  funext p;have hp:=Hg hc p;simpa[Matrix.mulVec,dotProduct,BR,B,Fx] using hp
 have e8:BR.det≠0:=by rw[<-Li BR];intro wq;rcases Kq.mpr wq with ⟨c,qq,ql⟩;exact qq (c2 c ql)
 have l2:B.det≠0:=by intro vg;apply e8;rw[show BR.det=(B.det:O) from (Lk (castRingHom O) B).symm,vg,Lb]
 have ho:BR.mulVec zf=single (M:=λ_=>O) 0 1:=by
  funext k;refine Fin.cases ?_ (λk'=>?_) k
  {change (λp=>(B_fn 0 p:O)) ⬝ᵥ zf=1;rw[qz];simpa using r6};{rcases wl k' with ⟨r,a0,a2⟩;change (λp=>(B_fn k'.succ p:O)) ⬝ᵥ zf=0;rw[a2];simpa using (X4.mp a0).2}
 have h9:(B.det:O)*zf (last N)=(B.adjugate (last N) 0:O):=by
  have b2:=Hf (λv=>BR.adjugate.mulVec v) ho;rw[Eg,Matrix.adjugate_mul,Ai,Aj] at b2;have l3:=Hg b2 (last N);simp only[Ah,Hc] at l3;have wp:(BR.adjugate.mulVec (single (M:=λ_=>O) 0 1)) (last N)=
   BR.adjugate (last N) 0:=by
   dsimp[Matrix.mulVec,dotProduct];rw[Ad (0:F (N+1))];{simp};{intro x _ hx;have vj:single (M:=λ_=>O) 0 1 x=0:=Lu hx 1;rw[vj,Gf]};{intro hm;exact Hh (X5 0) hm}
  rw[wp] at l3;have c0:BR.det=(B.det:O):=(Lk (castRingHom O) B).symm;have c1:BR.adjugate (last N) 0=(B.adjugate (last N) 0:O):=by have hm:=(castRingHom O).map_adjugate B;exact (Hg (Hg hm (last N)) 0).symm
  rwa[c0,c1] at l3
 have V:0<zf (last N):=by
  have vd:0<=zf (last N):=(by simpa[w3 zf] using r3 (Sum.inl ()));rcases lt_or_eq_of_le vd with w4|l4
  {exact w4};{exfalso;have wg:=e0 zf r3 (le_of_eq l4.symm);rw[wg,dotProduct_zero] at r6;linarith}
 have n1:B.adjugate (last N) 0≠0:=by
  intro qw;rw[qw,Lb,Ir] at h9;rcases h9 with ws|wt
  {exact l2 (Int.cast_eq_zero.mp ws)};{exact (Hv V) wt}
 have z1:(1:O)<=|(B.adjugate (last N) 0:O)|:=by have h1:(1:Int)<=|B.adjugate (last N) 0|:=Int.one_le_abs n1;exact_mod_cast h1
 have v0:1<=|(B.det:O)| *K:=by
  have l4:|(B.adjugate (last N) 0:O)| =|(B.det:O)| *zf (last N):=by rw[<-h9,Gr,If V]
  calc (1:O)<=|(B.adjugate (last N) 0:O)|:=z1
   _=|(B.det:O)| *zf (last N):=l4
   _<=|(B.det:O)| *K:=Ho r9 (Gu _)
 have l6:|w i0|<=|(B.det:O)| *t:=by dsimp[K] at v0;rw[mul_div_assoc',Ic U] at v0;linarith
 have s2:∀i j,|(B i j:O)|<=(C:O):=by
  intro i j;change |(B_fn i j:O)|<=(C:O);refine Fin.cases ?_ (λi'=>?_) i
  {rw[qz];exact e7 j};{rcases wl i' with ⟨r,_,a2⟩;rw[a2];exact z2 r j}
 have i2:=F0 B s2
 calc |u i0-e i0| =|w i0|:=rfl
  _<=|(B.det:O)| *t:=l6
  _<=((factorial (N+1):O)*(C:O)^(N+1))*t:=Hp i2 f1
lemma O0 {N R:Nat}(M:F R->F N->Int)(v:∀b i,(M b i).natAbs<=2)(d:F N->O)(f:∀i,0<=d i)(n:∀z:F N->O,(∀i,0<=z i)->(∀b,(∑i,(M b i:O)*z i)=∑i,(M b i:O)*d i)->z=d)(u:F N->O)(t:O)(j:0<=t)(r:∀i,-t<=u i)(s:∀b,|∑i,(M b i:O)*u i - ∑i,(M b i:O)*d i|<=t):∀i0:F N,|u i0-d i0|<=(2:O)^(2*(N+1)*(N+1))*t:=by
 intro i0;have y:=T2 (by norm_num:1<=2) M v d f n u t j r s i0;have g:∀k:Nat,factorial k<=k^k:=by
  intro k
  induction k with
  | zero=>simp
  | succ k w=>
   rw[Nat.factorial_succ,Gl];exact Cr (k+1) (Fr w (Z7 (Nat.le_succ k) k))
 have h:factorial (N+1)*2^(N+1)<=2^(2*(N+1)*(N+1)):=by
  have B:factorial (N+1)<=(N+1)^(N+1):=g (N+1);have C:N+1<=2^(N+1):=E4 (N+1);have x:(N+1)^(N+1)<=(2^(N+1))^(N+1):=Z7 C (N+1);have D:(2^(N+1))^(N+1)*2^(N+1)=2^((N+1)*(N+2)):=(by rw[<-Gn,<- Gm,show (N+1)*(N+1)+(N+1)=(N+1)*(N+2) by ring]);have A:(N+1)*(N+2)<=2*(N+1)*(N+1):=by nlinarith
  calc factorial (N+1)*2^(N+1)
   <=(2^(N+1))^(N+1)*2^(N+1):=Y5 _ (Fr B x)
   _=2^((N+1)*(N+2)):=D
   _<=2^(2*(N+1)*(N+1)):=Y1 (by norm_num) A
 have e:(factorial (N+1):O)*(2:O)^(N+1)<=(2:O)^(2*(N+1)*(N+1)):=(by exact_mod_cast h);exact Fr y (Hp e j)
lemma N0 (W:Nat):∃p:Nat,p.Prime/\2^(W*W)<p/\p<=2*2^(W*W):=by have b:2^(W*W)≠0:=(by positivity);exact Nat.exists_prime_lt_and_le_two_mul (2^(W*W)) b
lemma K3 {d W p:Nat}[hp:Fact p.Prime](A:F d->F W->Int)(M:LinearIndependent (ZMod p) (λr (j:F W)=>(A r j:ZMod p))):LinearIndependent ℚ (λr (j:F W)=>(A r j:ℚ)):=by
 rw[Ik] at M ⊢;intro c hc;by_contra z;push Not at z;rcases z with ⟨P,V⟩;let D:Nat:=∏r:F d,(c r).den;have N:0<D:=Nd (λr _=>(c r).pos)
 let a:F d->Int:=λr=>
  (c r).num*∏x∈univ.erase r,((c x).den:Int)
 have h:∀r:F d,(a r:ℚ)=(D:ℚ)*c r:=by
  intro r;dsimp[a,D];rw[<-Finset.mul_prod_erase univ (λx=>(c x).den) (X5 r)];push_cast;have s:((c r).den:ℚ)*c r=((c r).num:ℚ):=by rw[Fx];exact Rat.mul_den_eq_num (c r)
  calc ((c r).num:ℚ)*∏x∈univ.erase r,((c x).den:ℚ)
   =(((c r).den:ℚ)*c r)*∏x∈univ.erase r,((c x).den:ℚ):=by rw[s]
   _=((c r).den:ℚ)*(∏x∈univ.erase r,((c x).den:ℚ))*c r:=by ring
 have v:∀j:F W,(∑r:F d,a r*A r j)=0:=by
  intro j;have H:((∑r:F d,a r*A r j:Int):ℚ)=0:=by
   push_cast;have h1:(∑r:F d,(a r:ℚ)*(A r j:ℚ))=(D:ℚ)*(∑r:F d,c r*(A r j:ℚ)):=by
    rw[Z1];refine X7 rfl (λr _=>?_)
    rw[h r,Fz]
   rw[h1];have K:=Hg hc j;simp only[Ak,Ah,Hc,Fl] at K;rw[K,Gf]
  exact_mod_cast H
 have E:a P≠0:=by
  intro hz;have H:(D:ℚ)*c P=0:=(by rw[<-h P,hz,Lb]);rcases Ir.mp H with Q|L
  {have:D=0:=(by exact_mod_cast Q);omega};{exact V L}
 let g:Nat:=univ.gcd (λr:F d=>(a r).natAbs);have n:∀r:F d,g ∣ (a r).natAbs:=λr=>
  Finset.gcd_dvd (X5 r)
 have w:0<g:=by by_contra I;have R:g=0:=(by omega);have Y:=n P;rw[R,zero_dvd_iff] at Y;exact E (Int.natAbs_eq_zero.mp Y)
 let b:F d->Int:=λr=>a r/(g:Int);have k:∀r:F d,(g:Int)*b r=a r:=by intro r;have hd:(g:Int) ∣ a r:=Nf.mpr (n r);exact Int.mul_ediv_cancel' hd
 have y:∀j:F W,(∑r:F d,b r*A r j)=0:=by
  intro j;have I:(g:Int)≠0:=(by omega);have s:(g:Int)*(∑r:F d,b r*A r j)=0:=by
   rw[Z1]
   calc ∑r:F d,(g:Int)*(b r*A r j)
    =∑r:F d,a r*A r j:=X7 rfl (λr _=>by rw[<-Fz,k r])
    _=0:=v j
  exact (Ir.mp s).resolve_left I
 have e:∃r:F d,¬ ((p:Int) ∣ b r):=by
  by_contra B;push Not at B;have u:p*g ∣ g:=by apply Finset.dvd_gcd;intro r _;have X:p ∣ (b r).natAbs:=Nf.mp (B r);have U:(a r).natAbs=g*(b r).natAbs:=(by rw[<-k r,Int.natAbs_mul,Ez]);rcases X with ⟨q,H⟩;exact ⟨q,by rw[U,H];ring⟩
  have h2:p*g<=g:=Lc w u;have h3:2<=p:=hp.out.two_le;nlinarith
 rcases e with ⟨T,S⟩;have f:∑r:F d,(b r:ZMod p)•(λj:F W=>(A r j:ZMod p))=0:=by funext j;simp only[Ak,Ah,Hc,Fl];have C:((∑r:F d,b r*A r j:Int):ZMod p)=0:=(by rw[y j,Lb]);simpa only[Nu,Mv] using C
 have i:(b T:ZMod p)=0:=M (λr=>(b r:ZMod p)) f T;exact S ((Mr (b T) p).mp i)
lemma H4 {W d p:Nat}[hp:Fact p.Prime](e4:2^(W*W)<p)(S:F d->F W->Int)(v0:∀r j,(S r j).natAbs<=1)(w0:LinearIndependent (ZMod p) (λr (j:F W)=>(S r j:ZMod p)))(v:F W->Int)(w3:∀j,(v j).natAbs<=1)(s:(λj=>(v j:ZMod p))∈span (ZMod p) (Set.range (λr (j:F W)=>(S r j:ZMod p)))):(λj=>(v j:O))∈span O (Set.range (λr (j:F W)=>(S r j:O))):=by
 have n:(λj=>(v j:ℚ))∈span ℚ (Set.range (λr (j:F W)=>(S r j:ℚ))):=by
  by_contra h4;let T:F (d+1)->F W->Int:=Fin.cons (α:=λ_=>F W->Int) v S;have k:=K3 S w0;have z:LinearIndependent ℚ (λr (j:F W)=>(T r j:ℚ)):=by
   rw[Ik];intro c hc;have e2:c 0=0:=by
    by_contra h9;apply h4;rw[Bt];refine ⟨λr=> -(c r.succ/c 0),?_⟩
    funext j;have R:=Hg hc j;simp only[Ak,Ah,Hc,Fl,Fd] at R;have e5:T 0 j=v j:=rfl;have h7:∀r:F d,T r.succ j=S r j:=λ_=>rfl;simp only[e5,h7] at R;have X:(v j:ℚ)=∑r:F d,(-(c r.succ/c 0))*(S r j:ℚ):=by
     have h1:c 0*(v j:ℚ)= -(∑r:F d,c r.succ*(S r j:ℚ)):=(by linarith);have h2:(v j:ℚ)= -(∑r:F d,c r.succ*(S r j:ℚ))/c 0:=(by rw[<-h1,mul_div_cancel_left₀ _ h9]);rw[h2,Jo,Jw,<- Be];refine X7 rfl (λr _=>?_)
     ring
    simpa only[Ak,Ah,Hc] using X.symm
   intro r;refine Fin.cases e2 (λr'=>?_) r
   rw[Ik] at k;apply k (λi=>c i.succ);funext j;have R:=Hg hc j;have h7:∀r:F d,T r.succ j=S r j:=λ_=>rfl;simp only[Ak,Ah,Hc,Fl,Fd,e2,Gd,Gh,h7] at R;simpa only[Ak,Ah,Hc,Fl] using R
  have h:d+1<=W:=by have h1:=z.fintype_card_le_finrank;rw[Ka,Module.finrank_fin_fun] at h1;exact h1
  let MQ:Mx (F (d+1)) (F W) ℚ:=λr j=>(T r j:ℚ);have E:MQ.rank=d+1:=by rw[<-Matrix.rank_transpose,Mw];have P:MQ.transpose.col=λr (j:F W)=>(T r j:ℚ):=rfl;rw[P,Jb z,Ka]
  have g:Module.finrank ℚ (span ℚ (Set.range MQ.col))=d+1:=(by rw[<-Mw,E]);rcases exists_linearIndependent ℚ (Set.range MQ.col) with ⟨C,L,U,Q⟩
  classical
  haveI:Finite C:=Set.Finite.to_subtype ((Set.finite_range MQ.col).subset L)
  letI:Fintype C:=Fintype.ofFinite C
  have N:Fintype.card C=d+1:=by
   have h1:Module.finrank ℚ (span ℚ C)=Fintype.card C:=by have h2:=Jb Q;rwa[Subtype.range_coe] at h2
   rw[<-h1,U,g]
  let eC:F (d+1) ≃ C:=(Fintype.equivFinOfCardEq N).symm;have w5:∀i:F (d+1),∃j:F W,MQ.col j=(eC i).1:=λi=>L (eC i).2;choose cols h8 using w5;let BZ:Mx (F (d+1)) (F (d+1)) Int:=λr c=>T r (cols c);let BQ:Mx (F (d+1)) (F (d+1)) ℚ:=(castRingHom ℚ).mapMatrix BZ;have e:LinearIndependent ℚ BQ.col:=by
   have w4:BQ.col=(λx:C=>x.1) ∘ eC:=by funext c r;change (T r (cols c):ℚ)=(eC c).1 r;exact Hg (h8 c) r
   rw[w4];exact Q.comp eC eC.injective
  have A:BQ.det≠0:=by
   intro w2;rcases Kq.mpr w2 with ⟨w,I,H⟩;rw[Ik] at e;have h6:∑c:F (d+1),w c•BQ.col c=0:=by funext r;have hr:=Hg H r;simp only[Matrix.mulVec,dotProduct,Fl] at hr;simp only[Ak,Ah,Hc,Fl,My];rw[<-hr];refine X7 rfl (λc _=>Fx _ _)
   exact I (funext (e w h6))
  have u:BZ.det≠0:=by intro hz;apply A;have f:=Lk (castRingHom ℚ) BZ;rw[hz,map_zero] at f;exact f.symm
  have V:∀r c:F (d+1),|(BZ r c:O)|<=(1:O):=by
   intro r c;have e6:(BZ r c).natAbs<=1:=by
    refine Fin.cases ?_ (λr'=>?_) r
    {exact w3 (cols c)};{exact v0 r' (cols c)}
   have B:|(BZ r c:O)| =((BZ r c).natAbs:O):=(by rw[<-Kr,Fb,Kh]);rw[B];exact_mod_cast e6
  have b:=F0 (C:=1) BZ V;simp only[Ns,Jh,Gc] at b;have Y:BZ.det.natAbs<=2^(W*W):=by
   have w1:BZ.det.natAbs<=factorial (d+1):=by have B:|(BZ.det:O)| =(BZ.det.natAbs:O):=(by rw[<-Kr,Fb,Kh]);rw[B] at b;exact_mod_cast b
   have h1:factorial (d+1)<=(d+1)^(d+1):=Nat.factorial_le_pow (d+1);have h2:(d+1)^(d+1)<=W^W:=by
    calc (d+1)^(d+1)<=W^(d+1):=Z7 h (d+1)
     _<=W^W:=Y1 (by omega) h
   have h3:W^W<=(2^W)^W:=Z7 (Fv Y2) W;rw[<-Gn] at h3;exact Fr w1 (Fr h1 (Fr h2 h3))
  have D:¬ ((p:Int) ∣ BZ.det):=by intro v1;have M:p ∣ BZ.det.natAbs:=Nf.mp v1;have e1:0<BZ.det.natAbs:=Mj.mpr u;have e8:=Lc e1 M;omega
  let BP:Mx (F (d+1)) (F (d+1)) (ZMod p):=(castRingHom (ZMod p)).mapMatrix BZ;have y:BP.det≠0:=by have f:=Lk (castRingHom (ZMod p)) BZ;rw[<-f];intro h0;exact D ((Mr BZ.det p).mp h0)
  rw[Bt] at s;rcases s with ⟨c,hc⟩;let w:F (d+1)->ZMod p:=Fin.cons (α:=λ_=>ZMod p) (-1) c;have I:w≠0:=by intro h0;have v2:=Hg h0 0;simp only[w,Kz,Fl,neg_eq_zero] at v2;exact Hd v2
  have H:BP.transpose.mulVec w=0:=by funext colIdx;simp only[Matrix.mulVec,dotProduct,Et,Fl,Fd];have h0:BP 0 colIdx=(v (cols colIdx):ZMod p):=rfl;have hs:∀r:F d,BP r.succ colIdx=(S r (cols colIdx):ZMod p):=λ_=>rfl;have e3:w 0= -1:=rfl;have e7:∀r:F d,w r.succ=c r:=λ_=>rfl;simp only[h0,hs,e3,e7];have h5:=Hg hc (cols colIdx);simp only[Ak,Ah,Hc] at h5;rw[<-h5];have e0:(∑x:F d,(S x (cols colIdx):ZMod p)*c x)=∑x:F d,c x*(S x (cols colIdx):ZMod p):=X7 rfl (λx _=>Fx _ _);rw[e0];ring
  have K:BP.transpose.det=0:=Kq.mp ⟨w,I,H⟩;rw[Li] at K;exact y K
 rw[Bt] at n ⊢;rcases n with ⟨c,hc⟩;refine ⟨λr=>(c r:O),?_⟩
 funext j;have hj:=Hg hc j;simp only[Ak,Ah,Hc] at hj ⊢;have f:((∑r:F d,c r*(S r j:ℚ):ℚ):O)=((v j:ℚ):O):=Hf (Rat.cast:ℚ->O) hj;simpa only[Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast] using f
def w7 (p a b:Nat):Nat:=if a<b then a+p-b else a-b
lemma V1 {p a b:Nat}(e:a<p)(d:b<p):w7 p a b<p:=by unfold w7;split_ifs <;> omega
lemma T7 {p a b:Nat}(i:a<p)(h:b<p):((w7 p a b:Nat):ZMod p)=(a:ZMod p)-(b:ZMod p):=by unfold w7;split_ifs with g;{have f:a+p-b+b=a+p:=(by omega);have e:((a+p-b:Nat):ZMod p)+(b:ZMod p)=(a:ZMod p)+(p:ZMod p):=(by rw[<-Mt,<- Mt,f]);rw[ZMod.natCast_self,Gg] at e;exact eq_sub_of_add_eq e};{have d:b<=a:=(by omega);rw[Nv d]}
structure k7 (W:Nat)(α:Type) where
 a:F W->J
 p:F W->F W->Nat
 t:F W->α
def E5 (W:Nat){α:Type}(b:α):k7 W α:=⟨λ_=>false,λ_ _=>0,λ_=>b⟩
def j9 {W:Nat}{α:Type}(p:Nat)(d:k7 W α)(c:F W)(b:F W->Nat):F W->Nat:=
 if d.a c&&decide (b c≠0) then
  λj=>w7 p ((d.p c c*b j) % p) ((b c*d.p c j) % p)
 else b
def x0 {W:Nat}{α:Type}(p:Nat)(d:k7 W α)(b:F W->Nat):F W->Nat:=(Ow W).foldl (λr c=>j9 p d c r) b
def t5 {W:Nat}{α:Type}(p:Nat)(d:k7 W α)(b:J)(e:F W->Nat)(f:α):k7 W α:=
 let r:=x0 p d e
 ((Ow W).foldl (λ(st:J × k7 W α) c=>
  let take:=b&&!st.1&&decide (r c≠0)
  (st.1||take,⟨update st.2.a c (if take then true else st.2.a c),update st.2.p c (if take then r else st.2.p c),update st.2.t c (if take then f else st.2.t c)⟩)) (false,d)).2
def n9 {W:Nat}{α:Type}(p:Nat)(b:α->F W->ZMod p)(d:k7 W α):Submodule (ZMod p) (F W->ZMod p):=span (ZMod p) (Set.range (λs:{c:F W // d.a c=true}=>b (d.t s.1)))
def o7 {W:Nat}{α:Type}(p:Nat)(d:α->F W->ZMod p)(e:α->Prop)(b:k7 W α):Prop:=
 (∀c,e (b.t c))/\
 (∀c,b.a c=true->(∀j,b.p c j<p)/\(∀j:F W,j<c->b.p c j=0)/\b.p c c≠0/\(λj=>(b.p c j:ZMod p))∈n9 p d b)/\
 LinearIndependent (ZMod p) (λs:{c:F W // b.a c=true}=>d (b.t s.1))
lemma R8 {W:Nat}{α:Type}(p:Nat)(e:α->F W->ZMod p)(b:α->Prop)(d:α)(f:b d):o7 p e b (E5 W d):=by
 refine ⟨λ_=>f,λ_ h=>by simp[E5] at h,?_⟩
 rw[Ik];intro c _ s;exfalso;exact Jx s.2
lemma L4 {W:Nat}{α:Type}(p:Nat)[hp:Fact p.Prime](u:α->F W->ZMod p)(D:α->Prop)(e:k7 W α)(n:o7 p u D e):LinearIndependent (ZMod p) (λs:{c:F W // e.a c=true}=>(λj=>(e.p s.1 j:ZMod p))):=by
 rw[Ik];intro d w;by_contra z;push Not at z;have v:(univ.filter (λs:{c:F W // e.a c=true}=>d s≠0)).Nonempty:=by rcases z with ⟨Q,L⟩;exact ⟨Q,X4.mpr ⟨X5 _,L⟩⟩
 let b:=(univ.filter (λs:{c:F W // e.a c=true}=>d s≠0)).min' v;have g:b∈univ.filter (λs:{c:F W // e.a c=true}=>d s≠0):=Bh _ v;have h:d b≠0:=(X4.mp g).2;have i:∀s:{c:F W // e.a c=true},d s≠0->b.1<=s.1:=by intro s P;exact Bi _ s (X4.mpr ⟨X5 _,P⟩)
 have f:=Hg w b.1;simp only[Ak,Ah,Hc,Fl] at f;have k:(∑s:{c:F W // e.a c=true},d s*(e.p s.1 b.1:ZMod p))=d b*(e.p b.1 b.1:ZMod p):=by rw[Ad b];{intro s _ A;by_cases C:d s=0;{simp[C]};{have E:=i s C;have y:b.1<s.1:=Iw E (λH=>A (Subtype.ext H.symm));have N:=(n.2.1 s.1 s.2).2.1 b.1 y;simp[N]}};{intro B;exact Hh (X5 b) B}
 rw[k] at f;rcases Ir.mp f with I|K
 {exact h I};{have y:=(n.2.1 b.1 b.2).1 b.1;have r:=(n.2.1 b.1 b.2).2.2.1;have x:p ∣ e.p b.1 b.1:=(Kk _ _).mp K;have M:=Lc (Dk r) x;omega}
lemma N1 {W:Nat}{α:Type}(p:Nat)[hp:Fact p.Prime](b:α->F W->ZMod p)(f:α->Prop)(d:k7 W α)(e:o7 p b f d):span (ZMod p) (Set.range (λs:{c:F W // d.a c=true}=>(λj=>(d.p s.1 j:ZMod p))))=n9 p b d:=by apply Submodule.eq_of_le_of_finrank_eq;{rw[On];rintro _ ⟨s,rfl⟩;exact (e.2.1 s.1 s.2).2.2.2};{unfold n9;rw[Jb (L4 p b f d e),Jb e.2.2]}
lemma s7 {W t:Nat}(b:t<W):(Ow W).take (t+1)=(Ow W).take t++[⟨t,b⟩]:=by rw[List.take_succ_eq_append_getElem (by simp;omega)];simp
lemma S6 {W:Nat}{α:Type}(p:Nat)[hp:Fact p.Prime](x:α->F W->ZMod p)(T:α->Prop)(b:k7 W α)(y:o7 p x T b)(w:F W->Nat)(H:∀j,w j<p):
 let r:=x0 p b w
 (∀j,r j<p)/\
 (∀c:F W,b.a c=true->r c=0)/\
 ∃(sc:ZMod p) (u:F W->ZMod p),sc≠0/\u∈n9 p x b/\
  (λj=>(r j:ZMod p))=sc•(λj=>(w j:ZMod p))-u:=by
 have g:0<p:=hp.out.pos;have K:∀t (ht:t<=W),
  let e:=((Ow W).take t).foldl (λr c=>j9 p b c r) w
  (∀j,e j<p)/\
  (∀c:F W,c.val<t->b.a c=true->e c=0)/\
  ∃(sc:ZMod p) (u:F W->ZMod p),sc≠0/\u∈n9 p x b/\
   (λj=>(e j:ZMod p))=sc•(λj=>(w j:ZMod p))-u:=by
  intro t
  induction t with
  | zero=>
   intro _;refine ⟨H,λc hc=>by omega,1,0,Hd,Submodule.zero_mem _,?_⟩
   funext j;simp
  | succ t ih=>
   intro ht;rcases ih (by omega) with ⟨V,E,sc,u,S,hu,Q⟩;set e:=((Ow W).take t).foldl (λr c=>j9 p b c r) w;set d:F W:=⟨t,by omega⟩;have z:((Ow W).take (t+1)).foldl (λr c=>j9 p b c r) w=j9 p b d e:=by rw[s7 (by omega),Ck];rfl
   dsimp only;rw[z];by_cases A:b.a d=true/\e d≠0
   {
 rcases A with ⟨n,N⟩;have f:(b.a d&&decide (e d≠0))=true:=(by simp[n,N]);have C:∀j,j9 p b d e j<p:=by intro j;simp only[j9,f,↓reduceIte];exact V1 (Ct _ g) (Ct _ g)
 have v:∀c:F W,c.val<t+1->b.a c=true->j9 p b d e c=0:=by
  intro c X i;simp only[j9,f,↓reduceIte];by_cases k:c=d;{subst k;rw[Fx (e d) (b.p d d)];simp[w7]}
  {
 have D:c<d:=by change c.val<t;have:c.val≠t:=λh=>k (Ag h);omega
 have P:e c=0:=E c (by exact D) i;have Y:b.p d c=0:=(y.2.1 d n).2.1 c D;simp[P,Y,w7]}
 have I:(b.p d d:ZMod p)≠0:=by intro hz;have R:=(Kk _ _).mp hz;have h1:=(y.2.1 d n).1 d;have h2:=(y.2.1 d n).2.2.1;have:=Lc (Dk h2) R;omega
 refine ⟨C,v,(b.p d d:ZMod p)*sc,(b.p d d:ZMod p)•u+(e d:ZMod p)•(λj=>(b.p d j:ZMod p)),mul_ne_zero I S,Submodule.add_mem _ (Jr _ _ hu) (Jr _ _ (y.2.1 d n).2.2.2),?_⟩
 funext j;simp only[j9,f,↓reduceIte];rw[T7 (Ct _ g) (Ct _ g)];simp only[ZMod.natCast_mod,Nat.cast_mul,Fk,Pi.add_apply,Ah,Hc];have B:=Hg Q j;simp only[Fk,Ah,Hc] at B;rw[B];ring}
   {
 have f:(b.a d&&decide (e d≠0))=false:=by by_cases ha:b.a d=true;{have hz:e d=0:=(by tauto);simp[ha,hz]};{have U:b.a d=false:=Ee.mpr ha;simp[U]}
 have M:j9 p b d e=e:=by unfold j9;rw[f];simp
 rw[M];refine ⟨V,λc X i=>?_,sc,u,S,hu,Q⟩
 by_cases k:c=d;{subst k;by_contra N;exact A ⟨i,N⟩};{have:c.val≠t:=λh=>k (Ag h);exact E c (by omega) i}}
 have s:=K W Hi;have L:(Ow W).take W=Ow W:=by rw[Cq];simp
 dsimp only[x0];rw[<-L];exact ⟨s.1,λc hc=>s.2.1 c c.isLt hc,s.2.2⟩
lemma M0 {W:Nat}{α:Type}(p:Nat)[hp:Fact p.Prime](d:α->F W->ZMod p)(N:α->Prop)(f:k7 W α)(A:o7 p d N f)(k:J)(S:F W->Nat)(v:α)(e3:k=true->N v/\(∀j,S j<p)/\(λj=>(S j:ZMod p))=d v):
 let tab':=t5 p f k S v
 o7 p d N tab'/\
 n9 p d f<=n9 p d tab'/\
 (k=true->d v∈n9 p d tab'):=by
 by_cases e9:k=false
 . have r4:t5 p f k S v=f:=by
    unfold t5;have r1:∀(cs:G (F W)) (n:J × k7 W α),(cs.foldl (λ(n:J × k7 W α) c=>
     let take:=k&&!n.1&&decide (x0 p f S c≠0)
     (n.1||take,⟨update n.2.a c (if take then true else n.2.a c),update n.2.p c (if take then x0 p f S else n.2.p c),
      update n.2.t c (if take then v else n.2.t c)⟩)) n).2=n.2:=by
     intro cs
     induction cs with
     | nil=>intro n;rfl
     | cons c b0 ih=>
      intro n;rw[Y6,ih];cases n with
      | mk b tb=>
       cases tb
       simp only[e9,Dw,Ea,X9,↓reduceIte,Mb]
    exact r1 (Ow W) (false,f)
   dsimp only;rw[r4];exact ⟨A,Hi,λh=>by simp[e9] at h⟩
 . have h8:k=true:=Ll e9;rcases e3 h8 with ⟨r0,e2,D⟩;rcases S6 p d N f A S e2 with ⟨e5,Y,sc,u,a2,hu,Q⟩;set r:=x0 p f S;have h3:∀t (ht:t<=W),
    let n:=((Ow W).take t).foldl (λ(n:J × k7 W α) c=>
     let take:=k&&!n.1&&decide (r c≠0)
     (n.1||take,⟨update n.2.a c (if take then true else n.2.a c),update n.2.p c (if take then r else n.2.p c),update n.2.t c (if take then v else n.2.t c)⟩)) (false,f)
    (n.1=false->n.2=f/\∀c:F W,c.val<t->r c=0)/\
    (n.1=true->∃z:F W,z.val<t/\r z≠0/\(∀j:F W,j<z->r j=0)/\n.2=⟨update f.a z true,update f.p z r,
     update f.t z v⟩):=by
    intro t
    induction t with
    | zero=>
     intro _;simp
    | succ t ih=>
     intro ht;rcases ih (by omega) with ⟨hF,hT⟩;set c1:F W:=⟨t,by omega⟩;set R:=((Ow W).take t).foldl (λ(n:J × k7 W α) c=>
      let take:=k&&!n.1&&decide (r c≠0)
      (n.1||take,⟨update n.2.a c (if take then true else n.2.a c),update n.2.p c (if take then r else n.2.p c),update n.2.t c (if take then v else n.2.t c)⟩)) (false,f)
     have v0:((Ow W).take (t+1)).foldl (λ(n:J × k7 W α) c=>
      let take:=k&&!n.1&&decide (r c≠0)
      (n.1||take,⟨update n.2.a c (if take then true else n.2.a c),update n.2.p c (if take then r else n.2.p c),update n.2.t c (if take then v else n.2.t c)⟩)) (false,f)=
      let take:=k&&!R.1&&decide (r c1≠0)
      (R.1||take,⟨update R.2.a c1 (if take then true else R.2.a c1),update R.2.p c1 (if take then r else R.2.p c1),
       update R.2.t c1 (if take then v else R.2.t c1)⟩):=by
      rw[s7 (by omega),Ck];rfl
     dsimp only;rw[v0];cases l3:R.1
     {
 rcases hF l3 with ⟨H,z0⟩;by_cases w0:r c1=0
 {
 simp only[h8,w0,Dt,Dx,Dy,Fq,Hk,Gw,Ea,X9,↓reduceIte,H,Mb];refine ⟨λ_=>⟨by simp,λc b1=>?_⟩,λh=>by simp at h⟩
 by_cases w2:c=c1;{subst w2;exact w0};{have:c.val≠t:=λh=>w2 (Ag h);exact z0 c (by omega)}}
 {
 simp only[h8,w0,Dt,Dx,Fq,Hl,Gv,Dz,↓reduceIte,H];refine ⟨λh=>by simp at h,λ_=>⟨c1,by simp[c1],w0,
  λj hj=>z0 j hj,rfl⟩⟩}}
     {rcases hT l3 with ⟨z,z1,h4,v1,H⟩;simp only[Du,Dy,Dw,Eb,X9,↓reduceIte,Mb];exact ⟨λh=>by simp at h,λ_=>⟨z,by omega,h4,v1,H⟩⟩}
   have l5:=h3 W Hi;have r3:(Ow W).take W=Ow W:=by rw[Cq];simp
   set h5:=((Ow W).take W).foldl (λ(n:J × k7 W α) c=>
    let take:=k&&!n.1&&decide (r c≠0)
    (n.1||take,⟨update n.2.a c (if take then true else n.2.a c),update n.2.p c (if take then r else n.2.p c),update n.2.t c (if take then v else n.2.t c)⟩)) (false,f)
   have v2:t5 p f k S v=h5.2:=by unfold t5;dsimp only[h5];rw[r3]
   dsimp only;rw[v2];cases l4:h5.1
   {
 rcases l5.1 l4 with ⟨H,m0⟩;rw[H];refine ⟨A,Hi,λ_=>?_⟩
 have T:(λj=>(r j:ZMod p))=0:=by funext j;simp[m0 j j.isLt]
 rw[T] at Q;have e1:sc•d v=u:=by rw[<-D];exact sub_eq_zero.mp Q.symm
 have r2:d v=sc⁻¹•u:=(by rw[<-e1,Ja,It a2,Jf]);rw[r2];exact Jr _ _ hu}
   {
 rcases l5.2 l4 with ⟨z,_,h4,v1,H⟩;have g:f.a z=false:=by by_contra l2;have r7:f.a z=true:=Ll l2;exact h4 (Y z r7)
 let tab':k7 W α:=⟨update f.a z true,update f.p z r,update f.t z v⟩;have E:n9 p d f<=n9 p d tab':=by
  unfold n9;rw[On];rintro _ ⟨s,rfl⟩;have B:s.1≠z:=by intro h;have s1:=s.2;rw[h,g] at s1;exact Jx s1
  have z2:tab'.a s.1=true:=by dsimp[tab'];rw[X6 B];exact s.2
  apply Mg;refine ⟨⟨s.1,z2⟩,?_⟩
  dsimp[tab'];rw[X6 B]
 have X:d v∈n9 p d tab':=by
  apply Mg;refine ⟨⟨z,by simp[tab']⟩,?_⟩
  simp[tab']
 have K:(λj=>(r j:ZMod p))∉n9 p d f:=by
  intro h9;rw[<-N1 p d N f A,Bt] at h9;rcases h9 with ⟨e,w1⟩;by_cases h7:∀s:{c:F W // f.a c=true},e s=0;{have h0:=Hg w1 z;simp only[Ak,Ah,Hc] at h0;have l8:(∑s:{c:F W // f.a c=true},e s*(f.p s.1 z:ZMod p))=0:=An (λs _=>by rw[h7 s,Gd]);rw[l8] at h0;have e0:=(Kk (r z) p).mp h0.symm;have:=Lc (Dk h4) e0;have:=e5 z;omega}
  {
 push Not at h7;have l2:(univ.filter (λs:{c:F W // f.a c=true}=>e s≠0)).Nonempty:=by rcases h7 with ⟨M,l8⟩;exact ⟨M,X4.mpr ⟨X5 _,l8⟩⟩
 let i:=(univ.filter (λs:{c:F W // f.a c=true}=>e s≠0)).min' l2;have w5:e i≠0:=(X4.mp (Bh _ l2)).2;have I:=Hg w1 i.1;simp only[Ak,Ah,Hc] at I;have e8:(∑s:{c:F W // f.a c=true},e s*(f.p s.1 i.1:ZMod p))=e i*(f.p i.1 i.1:ZMod p):=by rw[Ad i];{intro s _ B;by_cases t0:e s=0;{simp[t0]};{have a0:i.1<=s.1:=Bi _ s (X4.mpr ⟨X5 _,t0⟩);have a1:i.1<s.1:=Iw a0 (λh6=>B (Subtype.ext h6.symm));simp[(A.2.1 s.1 s.2).2.1 i.1 a1]}};{intro r6;exact Hh (X5 i) r6}
 rw[e8] at I;have e4:r i.1=0:=Y i.1 i.2;rw[e4,Nat.cast_zero] at I;rcases Ir.mp I with y0|s2
 {exact w5 y0};{have e0:=(Kk _ _).mp s2;have h1:=(A.2.1 i.1 i.2).1 i.1;have h2:=(A.2.1 i.1 i.2).2.2.1;have:=Lc (Dk h2) e0;omega}}
 have C:d v∉n9 p d f:=by intro h9;apply K;rw[Q,D];exact Oo _ (Jr _ _ h9) hu
 rw[H];change o7 p d N tab'/\n9 p d f<=n9 p d tab'/\
  (k=true->d v∈n9 p d tab')
 refine ⟨⟨?_,?_,?_⟩,E,λ_=>X⟩;{intro c;dsimp[tab'];by_cases hc:c=z;{subst hc;simp[r0]};{rw[X6 hc];exact A.1 c}}
 {
 intro c hc;by_cases w2:c=z
 {
 subst w2;refine ⟨λj=>by simp[tab',e5 j],
  λj hj=>by simp[tab',v1 j hj],
  by simp[tab',h4],?_⟩
 have r5:(λj=>(tab'.p c j:ZMod p))=(λj=>(r j:ZMod p)):=by funext j;simp[tab']
 rw[r5,Q,D];exact Oo _ (Jr _ _ X) (E hu)}
 {
 have k2:f.a c=true:=by dsimp[tab'] at hc;rwa[X6 w2] at hc
 have y:tab'.p c=f.p c:=by dsimp[tab'];exact X6 w2 _ _
 have h1:=A.2.1 c k2;refine ⟨λj=>by rw[y];exact h1.1 j,
  λj hj=>by rw[y];exact h1.2.1 j hj,
  by rw[y];exact h1.2.2.1,?_⟩
 have l7:(λj=>(tab'.p c j:ZMod p))=(λj=>(f.p c j:ZMod p)):=by funext j;rw[y]
 rw[l7];exact E h1.2.2.2}}
 {
 rw[Ik];intro e e7;have k1:tab'.a z=true:=(by simp[tab']);let M:{c:F W // tab'.a c=true}:=⟨z,k1⟩;have P:e M=0:=by
  by_contra l9;apply C;have l1:d v= -(e M)⁻¹•∑s∈univ.erase M,e s•d (tab'.t s.1):=by
   have h1:e M•d (tab'.t M.1)+∑s∈univ.erase M,e s•d (tab'.t s.1)=0:=by
    rw[Lg univ (λs:{c:F W // tab'.a c=true}=>
     e s•d (tab'.t s.1)) (X5 M)]
    exact e7
   have l6:tab'.t M.1=v:=(by simp[M,tab']);rw[l6] at h1;have h2:e M•d v= -(∑s∈univ.erase M,e s•d (tab'.t s.1)):=eq_neg_of_add_eq_zero_left h1
   calc d v=(e M)⁻¹•(e M•d v):=by rw[Ja,It l9,Jf]
    _=(e M)⁻¹•-(∑s∈univ.erase M,e s•d (tab'.t s.1)):=by rw[h2]
    _= -(e M)⁻¹•∑s∈univ.erase M,e s•d (tab'.t s.1):=by rw[smul_neg,neg_smul]
  rw[l1];apply Jr;apply Op;intro s hs;have B:s.1≠z:=λh6=>(Bl.mp hs).1 (Subtype.ext h6);have U:f.a s.1=true:=by have:=s.2;dsimp[tab'] at this;rwa[X6 B] at this
  have w4:tab'.t s.1=f.t s.1:=by dsimp[tab'];exact X6 B _ _
  rw[w4];apply Jr;exact Mg ⟨⟨s.1,U⟩,rfl⟩
 intro s;by_cases r8:s=M;{rw[r8];exact P}
 {
 have B:s.1≠z:=λh6=>r8 (Subtype.ext h6);have U:f.a s.1=true:=by have:=s.2;dsimp[tab'] at this;rwa[X6 B] at this
 let w:{c:F W // f.a c=true}->ZMod p:=λu=>
  have V:u.1≠z:=λh=>by have L:=u.2;rw[h,g] at L;exact Jx L
  e ⟨u.1,by dsimp[tab'];rw[X6 V];exact u.2⟩
 have e6:=(Ik.mp A.2.2) w;have w3:∑u:{c:F W // f.a c=true},w u•d (f.t u.1)=0:=by
  have h1:∑x:{c:F W // tab'.a c=true},e x•d (tab'.t x.1)=∑x∈univ.erase M,e x•d (tab'.t x.1):=by
   rw[<-Lg univ (λx:{c:F W // tab'.a c=true}=>
    e x•d (tab'.t x.1)) (X5 M),P,zero_smul,Gh]
  rw[h1] at e7;rw[<-e7];refine Mf
   (λu:{c:F W // f.a c=true}=>
    ⟨u.1,by
     have V:u.1≠z:=λh=>by have L:=u.2;rw[h,g] at L;exact Jx L
     dsimp[tab'];rw[X6 V];exact u.2⟩)
   (λu _=>by
    rw[Bl];refine ⟨?_,X5 _⟩
    intro h;have h6:u.1=z:=Hf Subtype.val h;have L:=u.2;rw[h6,g] at L;exact Jx L)
   (λu1 _ u2 _ h=>Subtype.ext (by simpa using Hf Subtype.val h))
   (λx hx=>by
    have u0:x.1≠z:=λh=>(Bl.mp hx).1 (Subtype.ext h);have l0:f.a x.1=true:=by have:=x.2;dsimp[tab'] at this;rwa[X6 u0] at this
    exact ⟨⟨x.1,l0⟩,X5 _,Subtype.ext rfl⟩)
   (λu _=>by
    have V:u.1≠z:=λh=>by have L:=u.2;rw[h,g] at L;exact Jx L
    have e3:tab'.t u.1=f.t u.1:=by dsimp[tab'];exact X6 V _ _
    simp only[w,e3])
 have r9:=e6 w3 ⟨s.1,U⟩;simpa[w] using r9}}}
def g5 {k W:Nat}(b:F W->F k->F 3)(q:F k->F 4):F W->Nat:=λp=>if ∀i:F k,q i=3\/(q i).val=(b p i).val then 1 else 0
lemma x8 {k W:Nat}(b:F W->F k->F 3)(q:F k->F 4)(p:F W):g5 b q p<=1:=by unfold g5;split_ifs <;> omega
lemma B9 {k W:Nat}(b:F W->F k->F 3)(q:F k->F 4)(e:F k)(r:q e=3)(a:F 3)(p:F W):g5 b (update q e ⟨a.val,by omega⟩) p=if g5 b q p=1/\b p e=a then 1 else 0:=by
 unfold g5;by_cases j:∀i:F k,q i=3\/(q i).val=(b p i).val
 . by_cases n:b p e=a
   {
 have d:∀i:F k,update q e ⟨a.val,by omega⟩ i=3\/
  (update q e ⟨a.val,by omega⟩ i).val=(b p i).val:=by
  intro i;by_cases f:i=e;{subst f;right;simp[n]};{rw[X6 f];exact j i}
 simp[j,n,d]}
   {
 have g:¬ ∀i:F k,update q e ⟨a.val,by omega⟩ i=3\/
  (update q e ⟨a.val,by omega⟩ i).val=(b p i).val:=by
  intro d;have:=d e;simp only[Y8] at this;rcases this with s|h
  {have:a.val=3:=Hf Fin.val s;omega};{exact n (Ag h.symm)}
 simp[j,n,g]}
 . have g:¬ ∀i:F k,update q e ⟨a.val,by omega⟩ i=3\/
    (update q e ⟨a.val,by omega⟩ i).val=(b p i).val:=by
    intro d;apply j;intro i;by_cases f:i=e;{subst f;left;exact r};{have:=d i;rwa[X6 f] at this}
   simp[j,g]
def I1 {k W:Nat}(p r:Nat):F (r+1)->k7 W ((F k->F 4) × (F W->J)):=
 let b:=t5 p (E5 W (λ_=>(3:F 4),λ_=>true))
  true (λ_=>1) (λ_=>(3:F 4),λ_=>true)
 λ_=>b
def F5 {k W:Nat}(p:Nat)(h:F W->F k->F 3)(i:F k)(b e:k7 W ((F k->F 4) × (F W->J))):k7 W ((F k->F 4) × (F W->J)):=
 (Ow W).foldl (λtab c=>
  (Ow 3).foldl (λtab' (a:F 3)=>
   let f:=b.a c;let j:=update (b.t c).1 i ⟨a.val,by omega⟩;let d:F W->J:=λw=>(b.t c).2 w&&decide (h w i=a)
   let g:F W->Nat:=λw=>if d w then 1 else 0
   t5 p tab' f g (j,d)) tab) e
def A1 {k W:Nat}(p r:Nat)(b:F W->F k->F 3)(e:F k)(d:F (r+1)->k7 W ((F k->F 4) × (F W->J))):F (r+1)->k7 W ((F k->F 4) × (F W->J)):=
 λs=>
  if hs:s.val=0 then d s
  else F5 p b e (d ⟨s.val-1,by omega⟩) (d s)
def J5 {k W:Nat}(p r:Nat)(d:F W->F k->F 3)(b:G (F k)):F (r+1)->k7 W ((F k->F 4) × (F W->J)):=b.foldl (λst i0=>A1 p r d i0 st) (I1 p r)
def y6 {k W:Nat}(e:F W->F k->F 3)(b:G (F k))(s:Nat)(d:(F k->F 4) × (F W->J)):Prop:=
 (∀i:F k,i∉b->d.1 i=3)/\
 (univ.filter (λi:F k=>d.1 i≠3)).card<=s/\
 (∀w:F W,d.2 w=decide (g5 e d.1 w=1))
lemma D6 {k W:Nat}(b:F W->F k->F 3){f e:G (F k)}(d:∀i∈f,i∈e){s:Nat}{g:(F k->F 4) × (F W->J)}(h:y6 b f s g):y6 b e s g:=⟨λi hi=>h.1 i (λhmem=>hi (d i hmem)),h.2.1,h.2.2⟩
lemma u4 {W:Nat}{α:Type}{p:Nat}{b:α->F W->ZMod p}{f g:α->Prop}{d:k7 W α}(e:∀a,f a->g a)(h:o7 p b f d):o7 p b g d:=⟨λc=>e _ (h.1 c),h.2.1,h.2.2⟩
lemma B3 {k W:Nat}(p:Nat)[hp:Fact p.Prime](d:F W->F k->F 3)(cs:G (F k))(j:F k)(h4:j∉cs)(s:Nat)(b n:k7 W ((F k->F 4) × (F W->J)))(M:o7 p (λtg w=>(g5 d tg.1 w:ZMod p)) (y6 d cs s) b)(R:o7 p (λtg w=>(g5 d tg.1 w:ZMod p)) (y6 d (cs++[j]) (s+1)) n):
 let res:=F5 p d j b n
 o7 p (λtg w=>(g5 d tg.1 w:ZMod p)) (y6 d (cs++[j]) (s+1)) res/\
 n9 p (λtg w=>(g5 d tg.1 w:ZMod p)) n<=
  n9 p (λtg w=>(g5 d tg.1 w:ZMod p)) res/\
 ∀(c:F W),b.a c=true->∀(a:F 3),
  (λw=>(g5 d (update (b.t c).1 j ⟨a.val,by omega⟩) w:ZMod p))∈
   n9 p (λtg w=>(g5 d tg.1 w:ZMod p)) res:=by
 have h3:1<p:=hp.out.one_lt;set e:((F k->F 4) × (F W->J))->F W->ZMod p:=λtg w=>(g5 d tg.1 w:ZMod p);set v:=y6 d (cs++[j]) (s+1);have D:∀(c:F W) (a:F 3),
  let P:=update (b.t c).1 j ⟨a.val,by omega⟩;let f:F W->J:=λw=>(b.t c).2 w&&decide (d w j=a)
  let u:F W->Nat:=λw=>if f w then 1 else 0
  v (P,f)/\(∀w,u w<p)/\(λw=>(u w:ZMod p))=e (P,f):=by
  intro c a;have y:=M.1 c;have h0:(b.t c).1 j=3:=y.1 j h4;have z:∀w,g5 d (update (b.t c).1 j ⟨a.val,by omega⟩) w=
   if ((b.t c).2 w&&decide (d w j=a)) then 1 else 0:=by
   intro w;rw[B9 d (b.t c).1 j h0 a w,y.2.2 w];by_cases V:g5 d (b.t c).1 w=1 <;>
    by_cases N:d w j=a <;> simp[V,N]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩;{intro i U;dsimp only;have L:i≠j:=λhe=>U (by simp[he]);rw[X6 L];exact y.1 i (λhm=>U (by simp[hm]))}
  {
 have Q:univ.filter (λi:F k=>update (b.t c).1 j ⟨a.val,by omega⟩ i≠3)⊆
  insert j (univ.filter (λi:F k=>(b.t c).1 i≠3)):=by
  intro i U;simp only[X4,X5,Fn,Bm] at U ⊢;by_cases L:i=j;{left;exact L};{right;rwa[X6 L] at U}
 calc (univ.filter (λi:F k=>
       update (b.t c).1 j ⟨a.val,by omega⟩ i≠3)).card
  <=(insert j (univ.filter (λi:F k=>(b.t c).1 i≠3))).card:=Y9 Q
  _<=(univ.filter (λi:F k=>(b.t c).1 i≠3)).card+1:=Finset.card_insert_le _ _
  _<=s+1:=Oa y.2.1 1}
  {intro w;dsimp only;rw[z w];cases ((b.t c).2 w&&decide (d w j=a)) <;> simp};{intro w;dsimp only;split_ifs <;> omega};{funext w;dsimp only[e];rw[z w]}
 have I:∀(as:G (F 3)) (c:F W) (g:k7 W ((F k->F 4) × (F W->J))),o7 p e v g->
  let res:=as.foldl (λtab' (a:F 3)=>
   let C:=b.a c;let P:=update (b.t c).1 j ⟨a.val,by omega⟩;let f:F W->J:=λw=>(b.t c).2 w&&decide (d w j=a)
   let u:F W->Nat:=λw=>if f w then 1 else 0
   t5 p tab' C u (P,f)) g
  o7 p e v res/\
  n9 p e g<=n9 p e res/\
  (b.a c=true->∀a∈as,
   (λw=>(g5 d (update (b.t c).1 j ⟨a.val,by omega⟩) w:ZMod p))∈
    n9 p e res):=by
  intro as
  induction as with
  | nil=>
   intro c g r;exact ⟨r,Hi,λ_ _ h=>by simp at h⟩
  | cons a X ih=>
   intro c g r;simp only[Y6];have B:=M0 p e v g r (b.a c) _ _ (λ_=>D c a);have x:=ih c _ B.1;refine ⟨x.1,B.2.1.trans x.2.1,λA a' Y=>?_⟩
   simp only[Cb] at Y;rcases Y with rfl|H
   {exact x.2.1 (B.2.2 A)};{exact x.2.2 A a' H}
 have K:∀(ws:G (F W)) (g:k7 W ((F k->F 4) × (F W->J))),o7 p e v g->
  let res:=ws.foldl (λS c=>
   (Ow 3).foldl (λtab' (a:F 3)=>
    let C:=b.a c;let P:=update (b.t c).1 j ⟨a.val,by omega⟩;let f:F W->J:=λw=>(b.t c).2 w&&decide (d w j=a)
    let u:F W->Nat:=λw=>if f w then 1 else 0
    t5 p tab' C u (P,f)) S) g
  o7 p e v res/\
  n9 p e g<=n9 p e res/\
  (∀c∈ws,b.a c=true->∀a:F 3,
   (λw=>(g5 d (update (b.t c).1 j ⟨a.val,by omega⟩) w:ZMod p))∈
    n9 p e res):=by
  intro ws
  induction ws with
  | nil=>
   intro g r;exact ⟨r,Hi,λ_ h=>by simp at h⟩
  | cons c X ih=>
   intro g r;simp only[Y6];have V:=I (Ow 3) c g r;have N:=ih _ V.1;refine ⟨N.1,V.2.1.trans N.2.1,λc' T A a=>?_⟩
   simp only[Cb] at T;rcases T with rfl|H
   {exact N.2.1 (V.2.2 A a (Cd a))};{exact N.2.2 c' H A a}
 have E:=K (Ow W) n R;exact ⟨E.1,E.2.1,λc hc a=>E.2.2 c (Cd c) hc a⟩
lemma M7 {k W:Nat}(p r:Nat)[hp:Fact p.Prime](b:F W->F k->F 3)(v:G (F k))(V:v.Nodup):
 let st:=J5 p r b v
 (∀s:F (r+1),o7 p (λtg w=>(g5 b tg.1 w:ZMod p)) (y6 b v s.val) (st s))/\
 (∀s:F (r+1),∀(I:Fs (F k)),(∀i∈I,i∈v)->I.card<=s.val->∀(t:F k->F 3),(λw=>(g5 b (E8 I t) w:ZMod p))∈
  n9 p (λtg w=>(g5 b tg.1 w:ZMod p)) (st s)):=by
 have Y:1<p:=hp.out.one_lt;set j:((F k->F 4) × (F W->J))->F W->ZMod p:=λtg w=>(g5 b tg.1 w:ZMod p);have w2:∀(B:G (F k)),B.Nodup->
  let st:=B.foldl (λst f=>A1 p r b f st) (I1 p r)
  (∀s:F (r+1),o7 p j (y6 b B s.val) (st s))/\
  (∀s:F (r+1),∀(I:Fs (F k)),(∀i∈I,i∈B)->I.card<=s.val->∀(t:F k->F 3),
   (λw=>(g5 b (E8 I t) w:ZMod p))∈n9 p j (st s)):=by
  intro B
  induction B using List.reverseRecOn with
  | nil=>
   intro _;have A:∀s:F (r+1),y6 b [] s.val (λ_=>(3:F 4),λ_=>true):=by intro s;refine ⟨λ_ _=>rfl,by simp,λw=>by simp[g5]⟩
   have h0:∀s:F (r+1),o7 p j (y6 b [] s.val) (I1 p r s)/\(λw=>(g5 b (λ_=>(3:F 4)) w:ZMod p))∈n9 p j (I1 p r s):=by
    intro s;have w1:=R8 (W:=W) p j (y6 b [] s.val)
     (λ_=>(3:F 4),λ_=>true) (A s)
    have h3:=M0 p j (y6 b [] s.val) _ w1 true (λ_=>1)
     (λ_=>(3:F 4),λ_=>true)
     (λ_=>⟨A s,λ_=>Y,by funext w;simp[j,g5]⟩)
    exact ⟨h3.1,h3.2.2 rfl⟩
   refine ⟨λs=>(h0 s).1,λs I hI _ t=>?_⟩
   have v0:I=∅:=by ext i;simp only[Bg,Fp];intro hi;exact Hh (hI i hi) (by simp)
   subst v0;have v1:E8 (∅:Fs (F k)) t=λ_=>(3:F 4):=by funext i;simp[E8]
   rw[v1];exact (h0 s).2
  | append_singleton B f ih=>
   intro w4;have T:B.Nodup:=(Oq.mp w4).1;have g:f∉B:=by intro hm;have w0:=(Oq.mp w4).2.2 f hm f (by simp);exact w0 rfl
   rcases ih T with ⟨d,D⟩;set x:=B.foldl (λst i=>A1 p r b i st) (I1 p r);have H:(B++[f]).foldl (λst i=>A1 p r b i st) (I1 p r)=A1 p r b f x:=by rw[Ck];rfl
   dsimp only;rw[H];have n:∀i∈B,i∈B++[f]:=λi hi=>by simp[hi]
   constructor
   {
 intro s;dsimp only[A1];split_ifs with v2;{exact u4 (λ_ h=>D6 b n h) (d s)}
 {
 have y:s.val-1+1=s.val:=(by omega);have e:=u4 (λ_ h=>D6 b n h) (d s);have C:=B3 p b B f g (s.val-1) (x ⟨s.val-1,by omega⟩) (x s)
  (d ⟨s.val-1,by omega⟩) (by simpa[y] using e)
 simpa[y] using C.1}}
   {
 intro s I hI h5 t;by_cases E:f∈I
 {
 have X:s.val≠0:=by have:0<I.card:=Ap.mpr ⟨f,E⟩;omega
 have y:s.val-1+1=s.val:=(by omega);have e:=u4 (λ_ h=>D6 b n h) (d s);have C:=B3 p b B f g (s.val-1) (x ⟨s.val-1,by omega⟩) (x s)
  (d ⟨s.val-1,by omega⟩) (by simpa[y] using e)
 have L:A1 p r b f x s=F5 p b f (x ⟨s.val-1,by omega⟩) (x s):=(by simp[A1,X]);rw[L];let I':=I.erase f;have Q:∀i∈I',i∈B:=by intro i hi;rcases Bl.mp hi with ⟨h7,w5⟩;have:=hI i w5;simp only[Cc,Lr] at this;exact this.resolve_right h7
 have K:I'.card<=s.val-1:=by have h1:I'.card+1=I.card:=Finset.card_erase_add_one E;omega
 have z:=D ⟨s.val-1,by omega⟩ I' Q K t;rw[n9,Bt] at z;rcases z with ⟨h8,h2⟩;have R:E8 I t=update (E8 I' t) f ⟨(t f).val,by omega⟩:=by funext i;by_cases h6:i=f;{subst h6;simp[E8,E]};{rw[X6 h6];simp[E8,I',h6]}
 have U:E8 I' t f=3:=(by simp[E8,I']);have P:(λw=>(g5 b (E8 I t) w:ZMod p))=∑u:{c:F W // (x ⟨s.val-1,by omega⟩).a c=true},
  h8 u•(λw=>(g5 b
   (update ((x ⟨s.val-1,by omega⟩).t u.1).1 f ⟨(t f).val,by omega⟩) w:ZMod p)):=by
  funext w;rw[R,B9 b (E8 I' t) f U (t f) w];simp only[Ak,Ah,Hc];have w3:=Hg h2 w;simp only[Ak,Ah,Hc,j] at w3;by_cases h4:b w f=t f
  {
 have N:(if g5 b (E8 I' t) w=1/\b w f=t f then (1:Nat) else 0)=g5 b (E8 I' t) w:=by unfold g5;split_ifs <;> simp_all
 rw[N,<- w3];refine X7 rfl (λu _=>?_)
 congr 1
 have h9:((x ⟨s.val-1,by omega⟩).t u.1).1 f=3:=((d ⟨s.val-1,by omega⟩).1 u.1).1 f g;rw[B9 b _ f h9 (t f) w];unfold g5;split_ifs <;> simp_all}
  {
 have N:(if g5 b (E8 I' t) w=1/\b w f=t f then (1:Nat) else 0)=0:=(by simp[h4]);rw[N,Nat.cast_zero]
 symm
 apply An;intro u _;have h9:((x ⟨s.val-1,by omega⟩).t u.1).1 f=3:=((d ⟨s.val-1,by omega⟩).1 u.1).1 f g;rw[B9 b _ f h9 (t f) w];simp[h4]}
 rw[P];apply Op;intro u _;apply Jr;exact C.2.2 u.1 u.2 (t f)}
 {
 have S:∀i∈I,i∈B:=by intro i hi;have h7:i≠f:=λhe=>E (he▸hi);have:=hI i hi;simp only[Cc,Lr] at this;exact this.resolve_right h7
 have M:=D s I S h5 t;dsimp only[A1];split_ifs with v2;{exact M}
 {
 have y:s.val-1+1=s.val:=(by omega);have e:=u4 (λ_ h=>D6 b n h) (d s);have C:=B3 p b B f g (s.val-1) (x ⟨s.val-1,by omega⟩) (x s)
  (d ⟨s.val-1,by omega⟩) (by simpa[y] using e)
 exact C.2.1 M}}}
 exact w2 v V
lemma Q2 {k W:Nat}(p r:Nat)[hp:Fact p.Prime](D:2^(W*W)<p)(d:F W->F k->F 3)(g:G (F k))(z:g.Nodup)(I:Fs (F k))(M:∀i∈I,i∈g)(C:I.card<=r)(t:F k->F 3):
 let tab:=J5 p r d g ⟨r,Y7 r⟩
 (λw=>(g5 d (E8 I t) w:O))∈
  span O
   (Set.range (λs:{c:F W // tab.a c=true}=>
    (λw=>(g5 d (tab.t s.1).1 w:O)))):=by
 rcases M7 p r d g z with ⟨n,h⟩;set tab:=J5 p r d g ⟨r,Y7 r⟩;have L:=n ⟨r,Y7 r⟩;have j:=h ⟨r,Y7 r⟩ I M C t;let e:F (Fintype.card {c:F W // tab.a c=true}) ≃ {c:F W // tab.a c=true}:=(Fintype.equivFin _).symm;let S:F (Fintype.card {c:F W // tab.a c=true})->F W->Int:=λb w=>(g5 d (tab.t (e b).1).1 w:Int);let v:F W->Int:=λw=>(g5 d (E8 I t) w:Int);have H:∀b w,(S b w).natAbs<=1:=λb w=>by dsimp[S];exact x8 d _ w
 have B:∀w,(v w).natAbs<=1:=λw=>by dsimp[v];exact x8 d _ w
 have K:LinearIndependent (ZMod p) (λb (w:F W)=>(S b w:ZMod p)):=by
  have E:(λb (w:F W)=>(S b w:ZMod p))=(λs:{c:F W // tab.a c=true}=>λw=>(g5 d (tab.t s.1).1 w:ZMod p)) ∘ e:=by funext b w;simp[S]
  rw[E];exact L.2.2.comp e e.injective
 have u:(λw=>(v w:ZMod p))∈span (ZMod p) (Set.range (λb (w:F W)=>(S b w:ZMod p))):=by
  have A:Set.range (λb (w:F W)=>(S b w:ZMod p))=Set.range (λs:{c:F W // tab.a c=true}=>λw=>(g5 d (tab.t s.1).1 w:ZMod p)):=by ext f;constructor;{rintro ⟨b,rfl⟩;exact ⟨e b,by funext w;simp[S]⟩};{rintro ⟨s,rfl⟩;exact ⟨e.symm s,by funext w;simp[S]⟩}
  rw[A];unfold n9 at j;simpa[v] using j
 have y:=H4 D S H K v B u;have x:Set.range (λb (w:F W)=>(S b w:O))=Set.range (λs:{c:F W // tab.a c=true}=>λw=>(g5 d (tab.t s.1).1 w:O)):=by ext f;constructor;{rintro ⟨b,rfl⟩;exact ⟨e b,by funext w;simp[S]⟩};{rintro ⟨s,rfl⟩;exact ⟨e.symm s,by funext w;simp[S]⟩}
 rw[x] at y;simpa[v] using y
def g0 (e t:Nat):F 3:=⟨(e/3^t) % 3,Ct _ (by decide)⟩
def a8 {k:Nat}(q:F k->F 4):Fs (F k):=univ.filter (λi:F k=>q i≠3)
def a7 {k:Nat}(q:F k->F 4)(i:F k):Nat:=(univ.filter (λj:F k=>j< i/\q j≠3)).card
def c3 {k:Nat}(r:Nat)(q:F k->F 4)(e:Nat):F k->F 4:=
 λi=>
  let b:=a7 q i
  if q i≠3/\b<r then ⟨(g0 e b).val,by have:=(g0 e b).isLt;omega⟩
  else 3
lemma q1 {k:Nat}(q:F k->F 4){h e:F k}(u:q h≠3)(v:q e≠3)(r:a7 q h=a7 q e):h=e:=by
 by_contra s;rcases Jc s with i|n
 . have f:univ.filter (λj:F k=>j<h/\q j≠3) ⊂ univ.filter (λj:F k=>j<e/\q j≠3):=by rw[Kc];refine ⟨λj g=>?_,λd=>?_⟩;{simp only[X4,X5,Fn] at g ⊢;exact ⟨Hj g.1 i,g.2⟩};{have b:h∈univ.filter (λj:F k=>j<e/\q j≠3):=(by simp[i,u]);rw[<-d] at b;simp at b}
   have:=Lo f;unfold a7 at r;omega
 . have f:univ.filter (λj:F k=>j<e/\q j≠3) ⊂ univ.filter (λj:F k=>j<h/\q j≠3):=by rw[Kc];refine ⟨λj g=>?_,λd=>?_⟩;{simp only[X4,X5,Fn] at g ⊢;exact ⟨Hj g.1 n,g.2⟩};{have b:e∈univ.filter (λj:F k=>j<h/\q j≠3):=(by simp[n,v]);rw[<-d] at b;simp at b}
   have:=Lo f;unfold a7 at r;omega
lemma k8 {k:Nat}(q:F k->F 4){i:F k}(g:q i≠3):a7 q i<(a8 q).card:=by
 have d:univ.filter (λj:F k=>j< i/\q j≠3) ⊂ a8 q:=by rw[Kc];refine ⟨λj f=>?_,λe=>?_⟩;{simp only[X4,X5,Fn,a8] at f ⊢;exact f.2};{have b:i∈a8 q:=(by simp[a8,g]);rw[<-e] at b;simp at b}
 exact Lo d
lemma D2 {k:Nat}(r:Nat)(q:F k->F 4)(e:Nat):(univ.filter (λi:F k=>c3 r q e i≠3)).card<=r:=by
 let S:=univ.filter (λi:F k=>c3 r q e i≠3);have f:S.image (a7 q)⊆Finset.range r:=by intro c y;rcases Ku.mp y with ⟨i,B,rfl⟩;have d:c3 r q e i≠3:=(X4.mp B).2;simp only[c3] at d;by_cases b:q i≠3/\a7 q i<r;{exact Bc.mpr b.2};{simp[b] at d}
 have g:Set.InjOn (a7 q) (S:Set (F k)):=by
  intro w z x A n;have v:c3 r q e w≠3:=(X4.mp z).2;have s:c3 r q e x≠3:=(X4.mp A).2;have u:q w≠3:=by by_contra h;simp[c3,h] at v
  have j:q x≠3:=by by_contra h;simp[c3,h] at s
  exact q1 q u j n
 calc S.card=(S.image (a7 q)).card:=(Lv g).symm
  _<=(Finset.range r).card:=Y9 f
  _=r:=Lw r
def c9 {k:Nat}(q:F k->F 4)(e:Nat):F k->F 3:=λi=>if q i≠3 then g0 e (a7 q i) else 0
lemma E3 {k:Nat}(r:Nat)(q:F k->F 4)(d:(a8 q).card<=r)(e:Nat):c3 r q e=E8 (a8 q) (c9 q e):=by funext i;by_cases f:q i≠3;{have g:a7 q i<r:=Ft (k8 q f) d;have b:i∈a8 q:=(by simp[a8,f]);simp[c3,f,g,E8,b,c9]};{have b:i∉a8 q:=(by simp[a8,f]);simp[c3,f,E8,b]}
lemma A0:∀(s:Nat) (f:F s->F 3),∃! e:F (3^s),∀t:F s,g0 e.val t.val=f t
 | 0,f=>by refine ⟨⟨0,by decide⟩,λt=>Fin.elim0 t,λy _=>Ag (by have:=y.isLt;simp at this;omega)⟩
 | s+1,f=>by
  rcases A0 s (λt=>f t.succ) with ⟨e0,he0,he0_uniq⟩;let d0:=(f 0).val;have hlt:d0+3*e0.val<3^(s+1):=by have n:=(f 0).isLt;have A:=e0.isLt;rw[Gl];omega
  refine ⟨⟨d0+3*e0.val,hlt⟩,?_,?_⟩
  {
 intro t;refine Fin.cases ?_ (λi=>?_) t
 {apply Ag;change (d0+3*e0.val)/1 % 3=d0;have n:=(f 0).isLt;rw[Nat.div_one,Cx,X8 n]}
 {
 apply Ag;have d:(d0+3*e0.val)/3^(i.val+1)=e0.val/3^i.val:=by rw[Gl,<- Kn];have n:=(f 0).isLt;have x:(d0+3*e0.val)/3=e0.val:=(by omega);rw[x]
 have k:=Hf Fin.val (he0 i);simpa[g0,d] using k}}
  {
 intro y v;apply Ag;have r:y.val % 3=d0:=by have h:=Hf Fin.val (v 0);simpa[g0] using h
 have b:y.val/3<3^s:=by have w:y.val<3*3^s:=(by simpa[Gl] using y.isLt);omega
 have j:(⟨y.val/3,b⟩:F (3^s))=e0:=by
  apply he0_uniq;intro i;have h:=v i.succ;apply Ag;have d:y.val/3^(i.val+1)=(y.val/3)/3^i.val:=by have z:3^(i.val+1)=3*3^i.val:=Gl 3 i.val;rw[z,<- Kn]
  simpa[g0,d] using Hf Fin.val h
 have g:y.val/3=e0.val:=Hf Fin.val j;have u:=Cz y.val 3
 calc y.val=3*(y.val/3)+y.val % 3:=u.symm
  _=3*e0.val+d0:=by rw[g,r]
  _=d0+3*e0.val:=by ring}
lemma F3 {k:Nat}(q:F k->F 4)(f:(F k->F 3)->Int):(∑e:F (3^(a8 q).card),f (c9 q e.val))=∑w∈k6 (a8 q),f w:=by
 let I:=a8 q;let s:=I.card;have g:∀t:F s,∃! i:F k,i∈I/\a7 q i=t.val:=by
  have y:I.image (a7 q)=Finset.range s:=by apply Mz;{intro c N;rcases Ku.mp N with ⟨i,h,rfl⟩;exact Bc.mpr (k8 q (X4.mp h).2)};{rw[Lw,Lv];intro R D Q P v;exact q1 q (X4.mp D).2 (X4.mp P).2 v}
  intro t;have u:t.val∈I.image (a7 q):=by rw[y];exact Bc.mpr t.isLt
  rcases Ku.mp u with ⟨M,A,j⟩;refine ⟨M,⟨A,j⟩,λi ⟨h,B⟩=>?_⟩
  exact q1 q (X4.mp h).2 (X4.mp A).2 (B.trans j.symm)
 choose idxOf d using g;refine Mf (λe:F (3^s)=>c9 q e.val) ?_ ?_ ?_ (λ_ _=>rfl)
 . intro e _;simp only[k6,Bq,X4,X5,Fn];intro i h;have x:q i=3:=by by_contra b;exact h (by simp[a8,b])
   simp[c9,x]
 . intro E _ K _ v;have z:∀t:F s,g0 E.val t.val=g0 K.val t.val:=by intro t;have h:=(d t).1;have b:q (idxOf t)≠3:=(X4.mp h.1).2;have D:=Hg v (idxOf t);simpa[c9,b,h.2] using D
   rcases A0 s (λt=>g0 E.val t.val) with ⟨C,_,r⟩;exact (r E (λ_=>rfl)).trans (r K (λt=>(z t).symm)).symm
 . intro w H;simp only[k6,Bq,X4,X5,Fn] at H;rcases A0 s (λt=>w (idxOf t)) with ⟨e,L,_⟩;refine ⟨e,X5 e,?_⟩
   funext i;by_cases h:i∈I;{have b:q i≠3:=(X4.mp h).2;let t:F s:=⟨a7 q i,k8 q b⟩;have n:idxOf t=i:=((d t).2 i ⟨h,rfl⟩).symm;simpa[c9,b,t,n] using L t}
   {
 have x:q i=3:=by by_contra b;exact h (by simp[I,a8,b])
 simp[c9,x,H i h]}
lemma M9 {k:Nat}(r:Nat)(q:F k->F 4)(u:(a8 q).card<=r)(f:(F k->F 3)->Int):(∑e:F (3^r),f (c9 q e.val))=(3^(r-(a8 q).card):Int)*∑w∈k6 (a8 q),f w:=by
 let s:=(a8 q).card;let d:=r-s;have B:s+d=r:=Os u;have n:3^r=3^s*3^d:=(by rw[<-B,Gm]);have v:∀(e:Nat),c9 q e=c9 q (e % 3^s):=by
  intro e;funext i;unfold c9;split_ifs with C
  {
 have I:a7 q i<s:=k8 q C;unfold g0;apply Ag;have z:3^s=3^a7 q i*(3*3^(s-a7 q i-1)):=by
  have y:s=a7 q i+(1+(s-a7 q i-1)):=by omega
  conv_lhs=>rw[y,Gm,Gm,Gi]
 have x:(e % 3^s)/3^a7 q i % 3=e/3^a7 q i % 3:=by
  set a:=3^a7 q i;set b:=3^(s-a7 q i-1);have j:0<a:=(by positivity);have H:=Cz e (3^s);have y:e=a*(3*b*(e/3^s))+e % 3^s:=by
   calc e=3^s*(e/3^s)+e % 3^s:=H.symm
    _=(a*(3*b))*(e/3^s)+e % 3^s:=by rw[z]
    _=a*(3*b*(e/3^s))+e % 3^s:=by ring
  have D:e/a=3*b*(e/3^s)+(e % 3^s)/a:=by
   conv_lhs=>rw[y]
   rw[Nat.mul_add_div j]
  rw[D];have E:3*b*(e/3^s)=3*(b*(e/3^s)):=(by ring);rw[E,Nat.mul_add_mod]
 exact x.symm}
  {rfl}
 let g:F (3^r) ≃ F (3^s) × F (3^d):=
  {toFun:=λe=>
   (⟨e.val % 3^s,Ct _ (by positivity)⟩,
    ⟨e.val/3^s,Cu (n▸e.isLt)⟩)
   invFun:=λp=>
    ⟨p.1.val+3^s*p.2.val,by
     rw[n];have y:=p.1.isLt;have D:=p.2.isLt;have E:p.2.val+1<=3^d:=D
     calc p.1.val+3^s*p.2.val<3^s+3^s*p.2.val:=Nat.add_lt_add_right y _
      _=3^s*(p.2.val+1):=by ring
      _<=3^s*3^d:=Cr _ E⟩
   left_inv:=λe=>Ag (by
    have h:=Cz e.val (3^s);linarith)
   right_inv:=λ⟨a,b⟩=>by
    ext;{dsimp only;rw[Cx,X8 a.isLt]}
    . dsimp only;have A:0<3^s:=(by positivity);rw[Df,Nat.mul_add_div A,Cv a.isLt,Z6]}
 rw[Ol g _ (λp=>f (c9 q p.1.val))
  (λe=>by dsimp[g];rw[v e.val])]
 rw[Fintype.sum_prod_type_right];simp only[At,Bd,Ka,Jn];rw[F3];push_cast;rfl
def a5 (N:Nat)(d:G Z)(L:Nat)(b:G Nat):Prop:=b.length=L/\∀w∈b,w<N+d.length
lemma a5.m {N L:Nat}{e b:G Z}{d:G Nat}(h:a5 N e L d)(f:a9 N e b):a5 N b L d:=⟨h.1,λw hw=>Ft (h.2 w hw) (Ln f.2.1 N)⟩
lemma a4 {N:Nat}{e b:G Z}{d:G Nat}{x:G J}(g:a9 N e b)(f:x.length=N)(i:∀w∈d,w<N+e.length):d.map (o b x)=d.map (o e x):=Y0 (λw h=>g.2.2 x f w (i w h))
lemma E7 {bs:G J}{L:Nat}(j:L<=bs.length)(h:a3 bs<2^L):a3 (bs.take L)=a3 bs:=by
 have b:bs=bs.take L++bs.drop L:=(Nx L bs).symm;have e:a3 bs=a3 (bs.take L)+2^L*a3 (bs.drop L):=by
  conv_lhs=>rw[b]
  rw[g9,Me j]
 have d:a3 (bs.drop L)=0:=by by_contra g;have f:1<=a3 (bs.drop L):=Dk g;have i:2^L<=2^L*a3 (bs.drop L):=Mc _ f;omega
 rw[e,d,Db,Z6]
lemma v7 (bs:G J)(k:Nat):a3 (bs++Ox k false)=a3 bs:=by rw[g9,b8,Db,Z6]
def c6 {α β:Type}(d:G Z->α->β->G Z × α):G Z->α->G β->G Z × α
 | gs,acc,[]=>(gs,acc)
 | gs,acc,b :: bs=>
  let r:=d gs acc b
  c6 d r.1 r.2 bs
lemma m2 {α β S:Type}(N:Nat)(f:G Z->α->β->G Z × α)(d:S->β->S)(g:G Z->α->S->Prop)(e:Nat)(h:∀(gs:G Z) (acc:α) (st:S) (b:β),d4 N gs->g gs acc st->
 let r:=f gs acc b
 a9 N gs r.1/\r.1.length<=gs.length+e/\g r.1 r.2 (d st b)):
 ∀(bs:G β) (gs:G Z) (acc:α) (st:S),
  d4 N gs->g gs acc st->
  let r:=c6 f gs acc bs
  a9 N gs r.1/\r.1.length<=gs.length+bs.length*e/\
  g r.1 r.2 (bs.foldl d st)
 | [],gs,acc,st,hv,hinv=>⟨a9.refl hv,by simp[c6],hinv⟩
 | b :: bs,gs,acc,st,hv,hinv=>by
  dsimp only[c6,List.foldl_cons,List.length_cons];rcases h gs acc st b hv hinv with ⟨e1,l1,hinv1⟩;set r1:=f gs acc b;rcases m2 N f d g e h bs r1.1 r1.2 (d st b) e1.1 hinv1 with
   ⟨e2,l2,hinv2⟩
  refine ⟨e1.trans e2,?_,hinv2⟩
  have:(bs.length+1)*e=e+bs.length*e:=(by ring);omega
def k4 {M:Nat}{α:Type}(b:α)(f:G Z->F M->G Z × α)(d:G Z):G Z × (F M->α):=
 c6 (λd acc j=>let r:=f d j;(r.1,update acc j r.2))
  d (λ_=>b) (Ow M)
lemma p9 {M:Nat}{α:Type}(N:Nat)(u:α)(f:G Z->F M->G Z × α)(P:G Z->F M->α->Prop)(b:Nat)(x:∀gs1 gs2 j a,a9 N gs1 gs2->P gs1 j a->P gs2 j a)(i:G Z)(K:d4 N i)(U:∀gs (j:F M),a9 N i gs->
 let r:=f gs j
 a9 N gs r.1/\r.1.length<=gs.length+b/\P r.1 j r.2):
 let r:=k4 u f i
 a9 N i r.1/\r.1.length<=i.length+M*b/\∀j:F M,P r.1 j (r.2 j):=by
 have y:∀(w:G (F M)),w.Nodup->∀(gs:G Z) (d:F M->α),a9 N i gs->
  let r:=c6 (λgs d j=>let r:=f gs j;(r.1,update d j r.2)) gs d w
  a9 N gs r.1/\r.1.length<=gs.length+w.length*b/\
  (∀j∈w,P r.1 j (r.2 j))/\(∀j∉w,r.2 j=d j):=by
  intro w
  induction w with
  | nil=>
   intro _ gs d D;exact ⟨a9.refl D.1,by simp[c6],λ_ h=>by simp at h,λ_ _=>rfl⟩
  | cons z g V=>
   intro I gs d D;rcases List.nodup_cons.mp I with ⟨s,n⟩;dsimp only[c6,List.length_cons];rcases U gs z D with ⟨S,Q,H⟩;set v:=f gs z;change v.1.length<=gs.length+b at Q;rcases V n v.1 (update d z v.2) (D.trans S) with ⟨T,R,L,k⟩;change _<=v.1.length+g.length*b at R;refine ⟨S.trans T,?_,λj C=>?_,λj C=>?_⟩
   {
 calc (c6 (λgs d j=>let r:=f gs j;(r.1,update d j r.2))
       v.1 (update d z v.2) g).1.length
  <=v.1.length+g.length*b:=R
  _<=(gs.length+b)+g.length*b:=Oa Q _
  _=gs.length+(g.length+1)*b:=by ring}
   {
 simp only[Cb] at C;rcases C with rfl|B
 {rw[k j s,Y8];exact x _ _ _ _ T H};{exact L j B}}
   {have E:j≠z:=λh=>C (by simp[h]);have A:j∉g:=λh=>C (by simp[h]);rw[k j A,X6 E]}
 rcases y (Ow M) (Od M) i (λ_=>u) (a9.refl K) with
  ⟨e,l,W,_⟩
 refine ⟨e,?_,λj=>W j (Cd j)⟩
 simpa[k4] using l
def D7 (N:Nat)(s:Nat){M:Nat}(b:G Z)(e d:F M->Nat):G Z × (F M->Nat):=k4 0 (λb j=>z5 N b s (e j) (d j)) b
lemma J6 (N:Nat)(s:Nat){M:Nat}(b:G Z)(y:d4 N b)(B:s<N+b.length)(i g:F M->Nat)(n:∀j,i j<N+b.length)(k:∀j,g j<N+b.length):
 let r:=D7 N s b i g
 a9 N b r.1/\r.1.length<=b.length+M*4/\
 (∀j,r.2 j<N+r.1.length)/\
 ∀(x:G J),x.length=N->∀j,
  o r.1 x (r.2 j)=if o b x s then o b x (i j) else o b x (g j):=by
 have h:=p9 N 0 (λd j=>z5 N d s (i j) (g j))
  (λd j w=>w<N+d.length/\∀x:G J,x.length=N->o d x w=if o b x s then o b x (i j) else o b x (g j))
  4
  (λgs1 gs2 j w e ⟨A,u⟩=>⟨by have:=e.2.1;omega,λx f=>by
   rw[e.2.2 x f w A,u x f]⟩)
  b y
  (λd j e=>by
   rcases t8 N d e.1 s (i j) (g j)
    (by have:=e.2.1;omega) (by have:=e.2.1;have:=n j;omega)
    (by have:=e.2.1;have:=k j;omega) with ⟨C,D,z,v⟩
   refine ⟨C,by omega,z,λx f=>?_⟩
   rw[v x f,e.2.2 x f s B,e.2.2 x f (i j) (n j),e.2.2 x f (g j) (k j)])
 exact ⟨h.1,h.2.1,λj=>(h.2.2 j).1,λx f j=>(h.2.2 j).2 x f⟩
def C7 (N:Nat)(s:Nat){M:Nat}(b:G Z)(e d:F M->G Nat):G Z × (F M->G Nat):=k4 [] (λb j=>g3 N s b (e j) (d j)) b
lemma H0 (N:Nat)(s:Nat){M L:Nat}(b:G Z)(D:d4 N b)(H:s<N+b.length)(i k:F M->G Nat)(n:∀j,a5 N b L (i j))(u:∀j,a5 N b L (k j)):
 let r:=C7 N s b i k
 a9 N b r.1/\r.1.length<=b.length+M*(4*L)/\
 (∀j,a5 N r.1 L (r.2 j))/\
 ∀(x:G J),x.length=N->∀j,
  (r.2 j).map (o r.1 x)=
   if o b x s then (i j).map (o b x) else (k j).map (o b x):=by
 have h:=p9 N [] (λd j=>g3 N s d (i j) (k j))
  (λd j A=>a5 N d L A/\∀x:G J,x.length=N->A.map (o d x)=if o b x s then (i j).map (o b x) else (k j).map (o b x))
  (4*L)
  (λgs1 gs2 j A e ⟨C,z⟩=>⟨C.m e,λx g=>by
   rw[a4 e g C.2,z x g]⟩)
  b D
  (λd j e=>by
   have f:=(n j).m e;have w:=(u j).m e;rcases g4 N s (i j) (k j) (by rw[f.1,w.1]) d e.1
    (by have:=e.2.1;omega) f.2 w.2 with ⟨I,E,v,y,B⟩
   refine ⟨I,by rw[E,f.1],⟨by rw[v,f.1],y⟩,λx g=>?_⟩
   rw[B x g,e.2.2 x g s H,a4 e g (n j).2,a4 e g (u j).2])
 exact ⟨h.1,h.2.1,λj=>(h.2.2 j).1,λx g j=>(h.2.2 j).2 x g⟩
def m5 (Lp:Nat):Nat:=15*(2*Lp)*(2*Lp)+(2*Lp)*(28*(2*Lp+1)+13)
def x6 (N:Nat)(i:G Z)(w0 w1 Lp p:Nat)(j h:G Nat):G Z × G Nat:=
 let e:=j++Ox Lp w0;let f:=h++Ox Lp w0;let g:=b3 w0 w1 (2*Lp) p;let d:=u7 N i w0 e f
 let b:=z4 N d.1 w0 w1 d.2 g
 (b.1,b.2.2.take Lp)
lemma L7 (N:Nat)(e:G Z)(hv:d4 N e){w0 w1 Lp p:Nat}(y:w0<N+e.length)(S:w1<N+e.length)(j:0<p)(B:p<2^Lp)(E C:G Nat)(L:a5 N e Lp E)(P:a5 N e Lp C):
 let r:=x6 N e w0 w1 Lp p E C
 a9 N e r.1/\r.1.length<=e.length+m5 Lp/\
 a5 N r.1 Lp r.2/\
 ∀(x:G J),x.length=N->o e x w0=false->o e x w1=true->
  a3 (r.2.map (o r.1 x))=
   (a3 (E.map (o e x))*a3 (C.map (o e x))) % p:=by
 dsimp only[x6];set g:=E++Ox Lp w0;set h:=C++Ox Lp w0;set u:=b3 w0 w1 (2*Lp) p;have d:g.length=2*Lp:=by simp[g,L.1];omega
 have K:h.length=2*Lp:=by simp[h,P.1];omega
 have z:∀w∈g,w<N+e.length:=λw A=>by simp only[g,Cc,Z3] at A;rcases A with A|⟨_,rfl⟩;exact L.2 w A;exact y
 have v:∀w∈h,w<N+e.length:=λw A=>by simp only[h,Cc,Z3] at A;rcases A with A|⟨_,rfl⟩;exact P.2 w A;exact y
 rcases p3 N e hv y g h (by omega) z v with
  ⟨R,l1,I,h3,h0⟩
 set f:=u7 N e w0 g h;have b:=b6 N f.1 (w0:=w0) (w1:=w1) (by omega) (by omega) (2*Lp) p;rcases D9 N f.1 R.1 (w0:=w0) (w1:=w1) (by omega) (by omega)
  f.2 u (by rw[I,d,b.1]) h3 b.2.1 with
  ⟨e2,l2,_,Y,_,U,X⟩
 set h4:=z4 N f.1 w0 w1 f.2 u;refine ⟨R.trans e2,?_,⟨by rw[Me (by omega)],
  λw A=>U w (Js A)⟩,λx Q i H=>?_⟩
 {unfold m5;rw[l2,l1,I,d];omega}
 . have D:p<2^(2*Lp):=Ft B (Y1 (by omega) (by omega));have k:a3 (u.map (o f.1 x))=p:=by
    rw[b.2.2 x (by rw[R.2.2 x Q w0 y,i]) (by rw[R.2.2 x Q w1 S,H]),
     X8 D]
   have n:=(X x Q (by rw[R.2.2 x Q w0 y,i]) (by rw[R.2.2 x Q w1 S,H])
    (by rw[k];exact j)).2
   rw[k] at n;have s:a3 (f.2.map (o f.1 x))=a3 (E.map (o e x))*a3 (C.map (o e x)):=by
    rw[h0 x Q i,d];have W:a3 (g.map (o e x))=a3 (E.map (o e x)):=(by simp only[g,Bz,Z0,i,v7]);have V:a3 (h.map (o e x))=a3 (C.map (o e x)):=(by simp only[h,Bz,Z0,i,v7]);rw[W,V];have h1:a3 (E.map (o e x))<2^Lp:=(by simpa[L.1] using k3 (E.map (o e x)));have h2:a3 (C.map (o e x))<2^Lp:=(by simpa[P.1] using k3 (C.map (o e x)));have M:a3 (E.map (o e x))*a3 (C.map (o e x))<2^(2*Lp):=by have T:2^(2*Lp)=2^Lp*2^Lp:=(by rw[two_mul,Gm]);rw[T];exact Nat.mul_lt_mul'' h1 h2
    exact X8 M
   rw[s] at n;rw[Ky,E7 (by simp;omega) (by rw[n];exact Hj (Ct _ j) B),n]
def m3 (Lp:Nat):Nat:=12*(Lp+1)+11*(Lp+1)+12*(Lp+1)+12*Lp+4*Lp
def H1 (N:Nat)(j:G Z)(w0 w1 Lp p:Nat)(i h:G Nat):G Z × G Nat:=
 let d:=y5 N j w0 w1 i h;let g:=b3 w0 w1 (Lp+1) p;let b:=m6 N d.1 (i++[w0]) g w0;let e:=o3 N b.1 w1 b.2 (h++[w0])
 let f:=o3 N e.1 w1 i h
 g3 N d.2 f.1 (e.2.take Lp) f.2
lemma T0 (N:Nat)(i:G Z)(hv:d4 N i){w0 w1 Lp p:Nat}(H:w0<N+i.length)(K:w1<N+i.length)(V:p<2^Lp)(B A:G Nat)(d:a5 N i Lp B)(k:a5 N i Lp A):
 let r:=H1 N i w0 w1 Lp p B A
 a9 N i r.1/\r.1.length<=i.length+m3 Lp/\
 a5 N r.1 Lp r.2/\
 ∀(x:G J),x.length=N->o i x w0=false->o i x w1=true->
  a3 (B.map (o i x))<p->a3 (A.map (o i x))<p->
  a3 (r.2.map (o r.1 x))=
   w7 p (a3 (B.map (o i x))) (a3 (A.map (o i x))):=by
 dsimp only[H1];rcases u9 N i hv H K B A (by rw[d.1,k.1]) d.2 k.2 with
  ⟨E,l1,h3,h9⟩
 set j:=y5 N i w0 w1 B A;have y:=b6 N j.1 (w0:=w0) (w1:=w1) (by omega) (by omega) (Lp+1) p;have R:∀w∈B++[w0],w<N+j.1.length:=λw f=>by simp at f;rcases f with f|rfl;have:=d.2 w f;omega;omega
 rcases p2 N (B++[w0]) (b3 w0 w1 (Lp+1) p)
  (by simp[d.1,y.1]) j.1 w0 E.1 R y.2.1 (by omega) with
  ⟨L,l2,s,h8,h5⟩
 set g:=m6 N j.1 (B++[w0]) (b3 w0 w1 (Lp+1) p) w0;have S:∀w∈A++[w0],w<N+g.1.length:=λw f=>by simp at f;rcases f with f|rfl;have:=k.2 w f;omega;omega
 rcases n5 N g.1 L.1 (w1:=w1) (by omega) g.2 (A++[w0])
  (by simp[s,d.1,k.1]) h8 S with ⟨U,l3,I,W,w3⟩
 set D:=o3 N g.1 w1 g.2 (A++[w0]);rcases n5 N D.1 U.1 (w1:=w1) (by omega) B A (by rw[d.1,k.1])
  (λw f=>by have:=d.2 w f;omega) (λw f=>by have:=k.2 w f;omega) with
  ⟨e4,l4,P,h7,v1⟩
 set Q:=o3 N D.1 w1 B A;have h:(D.2.take Lp).length=Lp:=Me (by simp[I,s,d.1]);rcases g4 N j.2 (D.2.take Lp) Q.2 (by rw[h,P,d.1]) Q.1 e4.1
  (by omega) (λw f=>by have:=W w (Js f);omega) h7 with
  ⟨e5,l5,v2,v0,h4⟩
 refine ⟨E.trans (L.trans (U.trans (e4.trans e5))),?_,⟨by omega,v0⟩,
  λx v n z h6 w4=>?_⟩
 {unfold m3;simp only[Bu,Bx,d.1] at l1 l2 l3 l4 l5 s I P h;omega}
 . have w5:=E.trans (L.trans (U.trans e4));have X:=L.trans (U.trans e4);have T:o Q.1 x j.2=decide (a3 (B.map (o i x))<a3 (A.map (o i x))):=(by rw[X.2.2 x v j.2 h3,h9 x v n z]);rw[h4 x v,T];set a:=a3 (B.map (o i x));set b:=a3 (A.map (o i x));have M:p<2^(Lp+1):=Ft V (Y1 (by omega) (by omega));have w2:2^(Lp+1)=2*2^Lp:=(by rw[Gl]);by_cases Y:a<b
   {
 simp only[Y,Gv,↓reduceIte,w7];rw[a4 e4 v (λw f=>W w (Js f)),Ky];have C:a3 (g.2.map (o g.1 x))=a+p:=by
  rw[h5 x v,E.2.2 x v w0 H,n];have h1:a3 ((B++[w0]).map (o j.1 x))=a:=by
   rw[a4 E v (λw f=>by simp at f;rcases f with f|rfl;exact d.2 w f;exact H)]
   simp only[Bz,Mo,n,g9,a3,p5,X9,↓reduceIte,Db,Z6];rfl
  have h2:a3 ((b3 w0 w1 (Lp+1) p).map (o j.1 x))=p:=by
   rw[y.2.2 x (by rw[E.2.2 x v w0 H,n]) (by rw[E.2.2 x v w1 K,z]),
    X8 M]
  rw[h1,h2];simp only[p5,X9,↓reduceIte,Z6,Bu,Bx,d.1];exact X8 (by omega)
 have u:a3 (D.2.map (o D.1 x))=a+p-b:=by
  rw[w3 x v (by rw[(E.trans L).2.2 x v w1 K,z]),C];have h0:a3 ((A++[w0]).map (o g.1 x))=b:=by
   rw[a4 (E.trans L) v (λw f=>by simp at f;rcases f with f|rfl;exact k.2 w f;exact H)]
   simp only[Bz,Mo,n,g9,a3,p5,X9,↓reduceIte,Db,Z6];rfl
  rw[h0,s];simp only[Bu,Bx,d.1];have e:((a+p:Nat):Int)-(b:Int)=((a+p-b:Nat):Int):=(by omega);rw[e,m7,X8 (by omega)]
 rw[E7 (by simp[I,s,d.1]) (by rw[u];omega),u]}
   {
 simp only[Y,Gw,X9,↓reduceIte,w7];rw[v1 x v (by rw[(E.trans (L.trans U)).2.2 x v w1 K,z]),
  a4 (E.trans (L.trans U)) v d.2,a4 (E.trans (L.trans U)) v k.2,d.1]
 have e:(a:Int)-(b:Int)=((a-b:Nat):Int):=(by omega);rw[e,m7,X8 (by omega)]}
structure O9 (k W:Nat) where
 q:F k->G Nat
 o:F W->Nat
structure n8 (W k:Nat) where
 a:F W->Nat
 p:F W->F W->G Nat
 t:F W->O9 k W
def N5 (N k W:Nat)(d:G Z)(b:O9 k W):Prop:=(∀i,a5 N d 2 (b.q i))/\(∀w,b.o w<N+d.length)
def g6 (N W k Lp:Nat)(d:G Z)(b:n8 W k):Prop:=
 (∀c,b.a c<N+d.length)/\
 (∀c j,a5 N d Lp (b.p c j))/\
 (∀c,N5 N k W d (b.t c))
lemma g6.m {N W k Lp:Nat}{f b:G Z}{e:n8 W k}(h:g6 N W k Lp f e)(d:a9 N f b):g6 N W k Lp b e:=⟨λc=>Ft (h.1 c) (Ln d.2.1 N),λc j=>(h.2.1 c j).m d,λc=>⟨λi=>((h.2.2 c).1 i).m d,λw=>Ft ((h.2.2 c).2 w) (Ln d.2.1 N)⟩⟩
def J4 (e:G Z)(x:G J){k W:Nat}(b:O9 k W)(d:(F k->F 4) × (F W->J)):Prop:=
 (∀i,a3 ((b.q i).map (o e x))=(d.1 i).val)/\
 (∀w,o e x (b.o w)=d.2 w)
def g1 (e:G Z)(x:G J){W k:Nat}(b:n8 W k)(d:k7 W ((F k->F 4) × (F W->J))):Prop:=
 (∀c,o e x (b.a c)=d.a c)/\
 (∀c j,a3 ((b.p c j).map (o e x))=d.p c j)/\
 (∀c,J4 e x (b.t c) (d.t c))
lemma g1.m {N W k Lp:Nat}{n f:G Z}{x:G J}{e:n8 W k}{r:k7 W ((F k->F 4) × (F W->J))}(d:g6 N W k Lp n e)(b:g1 n x e r)(h:a9 N n f)(g:x.length=N):g1 f x e r:=
 ⟨λc=>by rw[h.2.2 x g _ (d.1 c),b.1 c],
  λc j=>by rw[a4 h g (d.2.1 c j).2,b.2.1 c j],
  λc=>⟨λi=>by rw[a4 h g ((d.2.2 c).1 i).2,(b.2.2 c).1 i],
   λw=>by rw[h.2.2 x g _ ((d.2.2 c).2 w),(b.2.2 c).2 w]⟩⟩
def o5 (W Lp:Nat):Nat:=5*Lp+3+W*(2*m5 Lp+m3 Lp+4*Lp)
def y1 (N W k Lp p:Nat)(w0 w1:Nat)(r:G Z)(e:n8 W k)(c:F W)(b:F W->G Nat):G Z × (F W->G Nat):=
 let g:=m9 N r w0 (b c) (Ox Lp w0);let i:=q8 N g.1 g.2
 let d:=i6 N i.1 (e.a c) i.2
 k4 [] (λgs' j=>
  let h:=x6 N gs' w0 w1 Lp p (e.p c c) (b j);let n:=x6 N h.1 w0 w1 Lp p (b c) (e.p c j)
  let f:=H1 N n.1 w0 w1 Lp p h.2 n.2
  g3 N d.2 f.1 f.2 (b j)) d.1
lemma D8 (N W k Lp p:Nat)(w0 w1:Nat)(D:G Z)(hv:d4 N D)(T:w0<N+D.length)(h5:w1<N+D.length)(A:0<p)(M:p<2^Lp)(f:n8 W k)(s:g6 N W k Lp D f)(c:F W)(b:F W->G Nat)(d:∀j,a5 N D Lp (b j)):
 let r:=y1 N W k Lp p w0 w1 D f c b
 a9 N D r.1/\r.1.length<=D.length+o5 W Lp/\
 (∀j,a5 N r.1 Lp (r.2 j))/\
 ∀(x:G J) (tab:k7 W ((F k->F 4) × (F W->J))) (row:F W->Nat),
  x.length=N->o D x w0=false->o D x w1=true->
  g1 D x f tab->(∀j,a3 ((b j).map (o D x))=row j)->
  ∀j,a3 ((r.2 j).map (o r.1 x))=j9 p tab c row j:=by
 dsimp only[y1];have X:∀w∈Ox Lp w0,w<N+D.length:=λw hw=>by simp only[Z3] at hw;exact hw.2▸T
 rcases q2 N D hv T (b c) (Ox Lp w0) (by simp[(d c).1])
  (d c).2 X with ⟨e1,l1,w5,e7⟩
 set E:=m9 N D w0 (b c) (Ox Lp w0);rcases i9 N E.1 e1.1 E.2 w5 with ⟨e2,l2,e6,l0⟩;set R:=q8 N E.1 E.2;rcases f5 N R.1 e2.1 (f.a c) R.2 (by have:=(e1.trans e2).2.1;have:=s.1 c;omega) e6 with
  ⟨e3,l3,h6,l7⟩
 set i:=i6 N R.1 (f.a c) R.2;have h2:=e1.trans (e2.trans e3);have h:=p9 N []
  (λB j=>
   let u:=x6 N B w0 w1 Lp p (f.p c c) (b j);let v:=x6 N u.1 w0 w1 Lp p (b c) (f.p c j)
   let n:=H1 N v.1 w0 w1 Lp p u.2 v.2
   g3 N i.2 n.1 n.2 (b j))
  (λB j ws=>a5 N B Lp ws/\∀(x:G J) (tab:k7 W ((F k->F 4) × (F W->J))) (row:F W->Nat),x.length=N->o D x w0=false->o D x w1=true->g1 D x f tab->(∀j',a3 ((b j').map (o D x))=row j')->a3 (ws.map (o B x))=j9 p tab c row j)
  (2*m5 Lp+m3 Lp+4*Lp)
  (λgs1 gs2 j ws he ⟨hw,k1⟩=>⟨hw.m he,λx tab row z h0 h1 hs hr=>by
   rw[a4 he z hw.2,k1 x tab row z h0 h1 hs hr]⟩)
  i.1 e3.1
  (λB j he=>by
   have g:=h2.trans he;rcases L7 N B he.1 (w0:=w0) (w1:=w1) (Lp:=Lp) (p:=p)
    (by have:=g.2.1;omega) (by have:=g.2.1;omega) A M
    (f.p c c) (b j) ((s.2.1 c c).m g) ((d j).m g) with
    ⟨S,m0,U,e4⟩
   set u:=x6 N B w0 w1 Lp p (f.p c c) (b j);have e:=g.trans S;rcases L7 N u.1 S.1 (w0:=w0) (w1:=w1) (Lp:=Lp) (p:=p)
    (by have:=e.2.1;omega) (by have:=e.2.1;omega) A M
    (b c) (f.p c j) ((d c).m e) ((s.2.1 c j).m e) with
    ⟨I,r0,e0,v1⟩
   set v:=x6 N u.1 w0 w1 Lp p (b c) (f.p c j);have y:=e.trans I;rcases T0 N v.1 I.1 (w0:=w0) (w1:=w1) (Lp:=Lp) (p:=p)
    (by have:=y.2.1;omega) (by have:=y.2.1;omega) M
    u.2 v.2 (U.m I) e0 with ⟨es,ls,Y,e9⟩
   set n:=H1 N v.1 w0 w1 Lp p u.2 v.2;have P:=y.trans es;rcases g4 N i.2 n.2 (b j) (by rw[Y.1,(d j).1]) n.1 es.1
    (by have:=(he.trans (S.trans (I.trans es))).2.1;omega) Y.2 ((d j).m P).2 with
    ⟨k2,l9,h3,v2,v0⟩
   refine ⟨S.trans (I.trans (es.trans k2)),?_,⟨by rw[h3,Y.1],v2⟩,
    λx tab row z C L K H=>?_⟩
   {rw[l9,Y.1];omega}
   . have l8:o B x w0=false:=(by rw[g.2.2 x z w0 T,C]);have l5:o B x w1=true:=(by rw[g.2.2 x z w1 h5,L]);have w2:o u.1 x w0=false:=(by rw[e.2.2 x z w0 T,C]);have w3:o u.1 x w1=true:=(by rw[e.2.2 x z w1 h5,L]);have h9:o v.1 x w0=false:=(by rw[y.2.2 x z w0 T,C]);have w4:o v.1 x w1=true:=(by rw[y.2.2 x z w1 h5,L]);have Q:o n.1 x i.2=(tab.a c&&decide (row c≠0)):=by
      rw[(he.trans (S.trans (I.trans es))).2.2 x z i.2 h6,
       l7 x z,(e1.trans e2).2.2 x z _ (s.1 c),K.1 c,
       l0 x z,e7 x z C,H c,Z0,C,b8]
      by_cases l6:row c=0 <;> simp[l6]
     rw[v0 x z,Q];have h4:a3 ((b j).map (o n.1 x))=row j:=(by rw[a4 P z (d j).2,H j]);have V:a3 (n.2.map (o n.1 x))=w7 p ((tab.p c c*row j) % p) ((row c*tab.p c j) % p):=by
      have h7:a3 (u.2.map (o u.1 x))=(tab.p c c*row j) % p:=by
       rw[e4 x z l8 l5,a4 g z (s.2.1 c c).2,
        a4 g z (d j).2,K.2.1 c c,H j]
      have h8:a3 (v.2.map (o v.1 x))=(row c*tab.p c j) % p:=by
       rw[v1 x z w2 w3,a4 e z (d c).2,
        a4 e z (s.2.1 c j).2,H c,K.2.1 c j]
      rw[e9 x z h9 w4 (by rw[a4 I z U.2,h7];exact Ct _ A)
       (by rw[h8];exact Ct _ A),
       a4 I z U.2,h7,h8]
     unfold j9;split_ifs;{exact V}
     . exact h4)
 refine ⟨h2.trans h.1,?_,λj=>(h.2.2 j).1,λx tab row z C L K H j=>(h.2.2 j).2 x tab row z C L K H⟩
 unfold o5;have l4:E.1.length=D.length+5*Lp+1:=(by simpa[(d c).1] using l1);have e8:R.1.length=E.1.length+1:=l2;have e5:i.1.length=R.1.length+1:=l3
 calc (k4 [] (λB j=>
       let u:=x6 N B w0 w1 Lp p (f.p c c) (b j);let v:=x6 N u.1 w0 w1 Lp p (b c) (f.p c j)
       let n:=H1 N v.1 w0 w1 Lp p u.2 v.2
       g3 N i.2 n.1 n.2 (b j)) i.1).1.length
       <=i.1.length+W*(2*m5 Lp+m3 Lp+4*Lp):=h.2.1
  _=D.length+(5*Lp+3+W*(2*m5 Lp+m3 Lp+4*Lp)):=by rw[e5,e8,l4];ring
def z6 (W Lp:Nat):Nat:=W*o5 W Lp
def H7 (N W k Lp p:Nat)(w0 w1:Nat)(e:G Z)(b:n8 W k)(d:F W->G Nat):G Z × (F W->G Nat):=
 c6 (λgs' cur c=>y1 N W k Lp p w0 w1 gs' b c cur)
  e d (Ow W)
lemma R4 (N W k Lp p:Nat)(w0 w1:Nat)(i:G Z)(M:d4 N i)(Q:w0<N+i.length)(P:w1<N+i.length)(u:0<p)(z:p<2^Lp)(e:n8 W k)(g:g6 N W k Lp i e)(h:F W->G Nat)(v:∀j,a5 N i Lp (h j)):
 let r:=H7 N W k Lp p w0 w1 i e h
 a9 N i r.1/\r.1.length<=i.length+z6 W Lp/\
 (∀j,a5 N r.1 Lp (r.2 j))/\
 ∀(x:G J) (tab:k7 W ((F k->F 4) × (F W->J))) (row:F W->Nat),
  x.length=N->o i x w0=false->o i x w1=true->
  g1 i x e tab->(∀j,a3 ((h j).map (o i x))=row j)->
  ∀j,a3 ((r.2 j).map (o r.1 x))=x0 p tab row j:=by
 have s:=m2 (S:=Unit) N
  (λb d c=>y1 N W k Lp p w0 w1 b e c d)
  (λ_ _=>())
  (λb d _=>a9 N i b/\(∀j,a5 N b Lp (d j)))
  (o5 W Lp)
  (λb d _ c R ⟨w,A⟩=>by
   rcases D8 N W k Lp p w0 w1 b R
    (by have:=w.2.1;omega) (by have:=w.2.1;omega) u z
    e (g.m w) c d A with ⟨K,X,B,_⟩
   exact ⟨K,X,w.trans K,B⟩)
  (Ow W) i h () M ⟨a9.refl M,v⟩
 refine ⟨s.1,by simpa[H7,z6] using s.2.1,s.2.2.2,
  λx tab row I D C H E=>?_⟩
 have n:∀(L:G (F W)) (b:G Z) (f:F W->G Nat) (d:F W->Nat),a9 N i b->(∀j,a5 N b Lp (f j))->(∀j,a3 ((f j).map (o b x))=d j)->
  let r:=c6 (λb d c=>y1 N W k Lp p w0 w1 b e c d) b f L
  ∀j,a3 ((r.2 j).map (o r.1 x))=
   (L.foldl (λr c=>j9 p tab c r) d) j:=by
  intro L
  induction L with
  | nil=>intro b f d _ _ y;dsimp only[c6,List.foldl_nil];exact y
  | cons c U V=>
   intro b f d w A y;dsimp only[c6,List.foldl_cons];rcases D8 N W k Lp p w0 w1 b w.1
    (by have:=w.2.1;omega) (by have:=w.2.1;omega) u z
    e (g.m w) c f A with ⟨K,_,B,T⟩
   exact V _ _ _ (w.trans K) B
    (T x tab d I (by rw[w.2.2 x I w0 Q,D]) (by rw[w.2.2 x I w1 P,C])
     (H.m g w I) y)
 exact n (Ow W) i h row (a9.refl M) v E
def m1 (W k Lp:Nat):Nat:=5*Lp+1+1+1+1+1+1+4+W*(4*Lp)+k*8+W*4
def j6 (W k Lp:Nat):Nat:=z6 W Lp+W*m1 W k Lp
def w6 (N W k Lp:Nat)(w0 w1 f:Nat)(w:F W->G Nat)(n:O9 k W)(x:G Z)(g:Nat × n8 W k)(c:F W):G Z × (Nat × n8 W k):=
 let i:=m9 N x w0 (w c) (Ox Lp w0);let j:=q8 N i.1 i.2;let r:=q8 N j.1 g.1;let s:=i6 N r.1 f r.2;let b:=i6 N s.1 s.2 j.2;let u:=D1 N b.1 g.1 b.2;let h:=z5 N u.1 b.2 w1 (g.2.a c);let e:=C7 N b.2 h.1 w (g.2.p c);let v:=C7 N b.2 e.1 n.q (g.2.t c).q
 let d:=D7 N b.2 v.1 n.o (g.2.t c).o
 (d.1,(u.2,⟨update g.2.a c h.2,update g.2.p c e.2,update g.2.t c ⟨v.2,d.2⟩⟩))
def s5 (N W k Lp p:Nat)(w0 w1:Nat)(i:G Z)(d:n8 W k)(b:Nat)(g:F W->G Nat)(h:O9 k W):G Z × n8 W k:=
 let e:=H7 N W k Lp p w0 w1 i d g
 let f:=c6 (w6 N W k Lp w0 w1 b e.2 h)
  e.1 (w0,d) (Ow W)
 (f.1,f.2.2)
lemma I3 (N W k Lp p:Nat)(w0 w1:Nat)(E:G Z)(hv:d4 N E)(w4:w0<N+E.length)(u2:w1<N+E.length)(v2:0<p)(s0:p<2^Lp)(I:n8 W k)(H:g6 N W k Lp E I)(d:Nat)(r4:d<N+E.length)(R:F W->G Nat)(k2:∀j,a5 N E Lp (R j))(K:O9 k W)(P:N5 N k W E K):
 let r:=s5 N W k Lp p w0 w1 E I d R K
 a9 N E r.1/\r.1.length<=E.length+j6 W k Lp/\
 g6 N W k Lp r.1 r.2/\
 ∀(x:G J) (tab:k7 W ((F k->F 4) × (F W->J)))
  (row:F W->Nat) (tg:(F k->F 4) × (F W->J)),
  x.length=N->o E x w0=false->o E x w1=true->
  g1 E x I tab->(∀j,a3 ((R j).map (o E x))=row j)->
  J4 E x K tg->
  g1 r.1 x r.2 (t5 p tab (o E x d) row tg):=by
 dsimp only[s5];rcases R4 N W k Lp p w0 w1 E hv w4 u2 v2 s0 I H R k2 with
  ⟨z,j2,D,r8⟩
 set h:=H7 N W k Lp p w0 w1 E I R;have M:∀(f:G Z) (v:Nat × n8 W k) (c:F W),a9 N h.1 f->v.1<N+f.length->g6 N W k Lp f v.2->
  let r:=w6 N W k Lp w0 w1 d h.2 K f v c
  a9 N f r.1/\r.1.length<=f.length+m1 W k Lp/\
  r.2.1<N+r.1.length/\g6 N W k Lp r.1 r.2.2/\
  ∀(x:G J) (pl:J) (tb:k7 W ((F k->F 4) × (F W->J)))
   (Y:F W->Nat) (tg:(F k->F 4) × (F W->J)),
   x.length=N->o E x w0=false->o E x w1=true->
   o f x v.1=pl->g1 f x v.2 tb->
   (∀j,a3 ((h.2 j).map (o h.1 x))=Y j)->
   J4 E x K tg->
   let take:=o E x d&&!pl&&decide (Y c≠0)
   o r.1 x r.2.1=(pl||take)/\
   g1 r.1 x r.2.2
    ⟨update tb.a c (if take then true else tb.a c),update tb.p c (if take then Y else tb.p c),
     update tb.t c (if take then tg else tb.t c)⟩:=by
  intro f v c he r0 e;dsimp only[w6];have g:=z.trans he;have w5:∀w∈Ox Lp w0,w<N+f.length:=λw hw=>by simp only[Z3] at hw;have:=g.2.1;omega
  rcases q2 N f he.1 (w0:=w0) (by have:=g.2.1;omega) (h.2 c)
   (Ox Lp w0) (by simp[(D c).1]) ((D c).m he).2 w5 with
   ⟨e1,l1,i0,r3⟩
  set T:=m9 N f w0 (h.2 c) (Ox Lp w0);rcases i9 N T.1 e1.1 T.2 i0 with ⟨e2,l2,f1,d0⟩;set h8:=q8 N T.1 T.2;rcases i9 N h8.1 e2.1 v.1 (by have:=(e1.trans e2).2.1;omega) with ⟨e3,l3,b0,j0⟩;set e0:=q8 N h8.1 v.1;have w3:=e1.trans (e2.trans e3);rcases f5 N e0.1 e3.1 d e0.2 (by have:=(g.trans w3).2.1;omega) b0 with
   ⟨e4,l4,a1,b2⟩
  set l0:=i6 N e0.1 d e0.2;rcases f5 N l0.1 e4.1 l0.2 h8.2 a1 (by have:=(e3.trans e4).2.1;omega) with
   ⟨e5,l5,h7,c2⟩
  set b:=i6 N l0.1 l0.2 h8.2;have r2:=w3.trans (e4.trans e5);rcases o8 N b.1 e5.1 v.1 b.2 (by have:=r2.2.1;omega) h7 with
   ⟨e6,l6,c1,f2⟩
  set v1:=D1 N b.1 v.1 b.2;have h5:=r2.trans e6;rcases t8 N v1.1 e6.1 b.2 w1 (v.2.a c)
   (by have:=e6.2.1;omega) (by have:=(g.trans h5).2.1;omega)
   (by have:=h5.2.1;have:=e.1 c;omega) with ⟨e7,l7,a0,a2⟩
  set h3:=z5 N v1.1 b.2 w1 (v.2.a c);have h4:=h5.trans e7;rcases H0 N b.2 h3.1 e7.1 (by have:=(e6.trans e7).2.1;omega)
   h.2 (v.2.p c)
   (λj=>(D j).m (he.trans h4)) (λj=>(e.2.1 c j).m h4) with
   ⟨e8,l8,u1,c0⟩
  set w2:=C7 N b.2 h3.1 h.2 (v.2.p c);have h6:=h4.trans e8;rcases H0 N b.2 w2.1 e8.1 (by have:=(e6.trans (e7.trans e8)).2.1;omega)
   K.q (v.2.t c).q
   (λi=>(P.1 i).m (g.trans h6)) (λi=>((e.2.2 c).1 i).m h6) with
   ⟨e9,l9,z1,i1⟩
  set rQ:=C7 N b.2 w2.1 K.q (v.2.t c).q;have h9:=h6.trans e9;rcases J6 N b.2 rQ.1 e9.1 (by have:=(e6.trans (e7.trans (e8.trans e9))).2.1;omega)
   K.o (v.2.t c).o
   (λw=>by have:=(g.trans h9).2.1;have:=P.2 w;omega)
   (λw=>by have:=h9.2.1;have:=(e.2.2 c).2 w;omega) with
   ⟨Q,ha,s2,s1⟩
  set r5:=D7 N b.2 rQ.1 K.o (v.2.t c).o;have B:=h9.trans Q;refine ⟨B,?_,by have:=(e7.trans (e8.trans (e9.trans Q))).2.1;omega,
   ⟨λA=>by
    dsimp only;by_cases n:A=c;{subst n;simp only[Y8];have:=(e8.trans (e9.trans Q)).2.1;omega}
    . rw[X6 n];have:=B.2.1;have:=e.1 A;omega,
    λA j=>by
     dsimp only;by_cases n:A=c;{subst n;simp only[Y8];exact (u1 j).m (e9.trans Q)}
     . rw[X6 n];exact (e.2.1 A j).m B,
    λA=>by
     dsimp only;by_cases n:A=c;{subst n;simp only[Y8];exact ⟨λi=>(z1 i).m Q,s2⟩}
     . rw[X6 n];exact ⟨λi=>((e.2.2 A).1 i).m B,
        λw=>by have:=B.2.1;have:=(e.2.2 A).2 w;omega⟩⟩,
   λx pl tb Y tg u L h1 h0 s C h2=>?_⟩
  {unfold m1;have n1:T.1.length=f.length+5*Lp+1:=(by simpa[(D c).1] using l1);omega}
  {
 have y:o b.1 x b.2=(o E x d&&!pl&&decide (Y c≠0)):=by
  rw[c2 x u,b2 x u,(g.trans w3).2.2 x u d r4,j0 x u,(e1.trans e2).2.2 x u v.1 r0,h0,
   (e3.trans e4).2.2 x u h8.2 f1,d0 x u,r3 x u (by rw[g.2.2 x u w0 w4,L]),
   a4 he u (D c).2,C c,Z0,g.2.2 x u w0 w4,L,b8]
  by_cases i2:Y c=0 <;> simp[i2]
 have v0:o r5.1 x v1.2=(pl||(o E x d&&!pl&&decide (Y c≠0))):=(by rw[(e7.trans (e8.trans (e9.trans Q))).2.2 x u v1.2 c1,f2 x u,r2.2.2 x u v.1 r0,h0,y]);refine ⟨v0,⟨λA=>?_,λA j=>?_,λA=>⟨λi=>?_,λw=>?_⟩⟩⟩;{dsimp only;by_cases n:A=c;{subst n;simp only[Y8];rw[(e8.trans (e9.trans Q)).2.2 x u h3.2 a0,a2 x u,e6.2.2 x u b.2 h7,y,(g.trans h5).2.2 x u w1 u2,h1,h5.2.2 x u _ (e.1 A),s.1 A]};{rw[X6 n,X6 n,B.2.2 x u _ (e.1 A),s.1 A]}};{dsimp only;by_cases n:A=c;{subst n;simp only[Y8];rw[a4 (e9.trans Q) u (u1 j).2,c0 x u j,(e6.trans e7).2.2 x u b.2 h7,y,a4 (he.trans h4) u (D j).2,a4 h4 u (e.2.1 A j).2];split_ifs <;> [exact C j;exact s.2.1 A j]};{rw[X6 n,X6 n,a4 B u (e.2.1 A j).2,s.2.1 A j]}};{dsimp only;by_cases n:A=c;{subst n;simp only[Y8];rw[a4 Q u (z1 i).2,i1 x u i,(e6.trans (e7.trans e8)).2.2 x u b.2 h7,y,a4 (g.trans h6) u (P.1 i).2,a4 h6 u ((e.2.2 A).1 i).2];split_ifs <;> [exact h2.1 i;exact (s.2.2 A).1 i]};{rw[X6 n,X6 n,a4 B u ((e.2.2 A).1 i).2,(s.2.2 A).1 i]}};{dsimp only;by_cases n:A=c;{subst n;simp only[Y8];rw[s1 x u w,(e6.trans (e7.trans (e8.trans e9))).2.2 x u b.2 h7,y,(g.trans h9).2.2 x u _ (P.2 w),h9.2.2 x u _ ((e.2.2 A).2 w)];split_ifs <;> [exact h2.2 w;exact (s.2.2 A).2 w]};{rw[X6 n,X6 n,B.2.2 x u _ ((e.2.2 A).2 w),(s.2.2 A).2 w]}}}
 have X:=m2 (S:=Unit) N
  (w6 N W k Lp w0 w1 d h.2 K)
  (λ_ _=>())
  (λf v _=>a9 N h.1 f/\v.1<N+f.length/\g6 N W k Lp f v.2)
  (m1 W k Lp)
  (λf v _ c _ ⟨he,r1,r6⟩=>by
   rcases M f v c he r1 r6 with ⟨e1,l1,r9,r7,_⟩;exact ⟨e1,l1,he.trans e1,r9,r7⟩)
  (Ow W) h.1 (w0,I) () z.1
  ⟨a9.refl z.1,by have:=z.2.1;omega,H.m z⟩
 refine ⟨z.trans X.1,?_,X.2.2.2.2,λx tab row tg u L h1 m0 z2 b1=>?_⟩;{unfold j6;simp only[Z9] at X;omega}
 . have C:∀j,a3 ((h.2 j).map (o h.1 x))=x0 p tab row j:=
    r8 x tab row u L h1 m0 z2
   have V:∀(cs:G (F W)) (f:G Z) (U:Nat × n8 W k) (v:J × k7 W ((F k->F 4) × (F W->J))),a9 N h.1 f->U.1<N+f.length->g6 N W k Lp f U.2->o f x U.1=v.1->g1 f x U.2 v.2->
    let r:=c6 (w6 N W k Lp w0 w1 d h.2 K) f U cs
    g1 r.1 x r.2.2 (cs.foldl (λ(v:J × k7 W ((F k->F 4) × (F W->J))) c=>
     let take:=o E x d&&!v.1&&decide (x0 p tab row c≠0)
     (v.1||take,⟨update v.2.a c (if take then true else v.2.a c),update v.2.p c (if take then x0 p tab row else v.2.p c),
      update v.2.t c (if take then tg else v.2.t c)⟩)) v).2:=by
    intro cs
    induction cs with
    | nil=>intro _ _ _ _ _ _ _ k1;dsimp only[c6,List.foldl_nil];exact k1
    | cons c j1 ih=>
     intro f U v he r1 r6 t0 u0;dsimp only[c6,List.foldl_cons];rcases M f U c he r1 r6 with ⟨e1,_,r9,r7,r3⟩;rcases r3 x v.1 v.2 (x0 p tab row) tg u L h1 t0 u0 C b1 with
      ⟨y0,z0⟩
     exact ih _ _ _ (he.trans e1) r9 r7 y0 z0
   exact V (Ow W) h.1 (w0,I) (false,tab)
    (a9.refl z.1) (by have:=z.2.1;omega) (H.m z)
    (by rw[z.2.2 x u w0 w4,L]) (m0.m H z u)
def U7 (N W k Lp p:Nat)(w0 w1:Nat)(e:G Z):G Z × n8 W k:=
 let d:n8 W k:=⟨λ_=>w0,λ_ _=>Ox Lp w0,λ_=>⟨λ_=>b3 w0 w1 2 3,λ_=>w1⟩⟩
 let b:F W->G Nat:=λ_=>b3 w0 w1 Lp 1
 s5 N W k Lp p w0 w1 e d w1 b ⟨λ_=>b3 w0 w1 2 3,λ_=>w1⟩
def p4 (W k Lp:Nat):Nat:=W*(3*(W*12+j6 W k Lp))
def B6 (N W k Lp p:Nat)(w0 w1:Nat)(f:F W->F k->G Nat)(i:F k)(b:n8 W k)(n:G Z)(e:n8 W k):G Z × n8 W k:=
 c6 (λgs1 tab1 c=>
  c6 (λgs2 tab2 (a:F 3)=>
   let d:=k4 w0 (λgs3 w=>
    let g:=m9 N gs3 w0 (f w i) (b3 w0 w1 2 a.val)
    i6 N g.1 ((b.t c).o w) g.2) gs2
   let j:=update (b.t c).q i (b3 w0 w1 2 a.val)
   let h:F W->G Nat:=λw=>d.2 w :: Ox (Lp-1) w0
   s5 N W k Lp p w0 w1 d.1 tab2 (b.a c) h ⟨j,d.2⟩) gs1 tab1 (Ow 3))
  n e (Ow W)
def t7 (W k r Lp:Nat):Nat:=(r+1)*p4 W k Lp
def I9 (N W k r Lp p:Nat)(w0 w1:Nat)(d:F W->F k->G Nat)(e:G Z)(b:F (r+1)->n8 W k)(f:F k):G Z × (F (r+1)->n8 W k):=
 k4 (b 0) (λgs' s=>
  if hs:s.val=0 then (gs',b s)
  else B6 N W k Lp p w0 w1 d f (b ⟨s.val-1,by omega⟩) gs' (b s)) e
def C4 (W k r Lp:Nat)(b:Nat):Nat:=j6 W k Lp+b*t7 W k r Lp
def U5 (N W k r Lp p:Nat)(w0 w1:Nat)(d:F W->F k->G Nat)(b:G (F k))(f:G Z):G Z × (F (r+1)->n8 W k):=
 let e:=U7 N W k Lp p w0 w1 f
 c6 (I9 N W k r Lp p w0 w1 d) e.1 (λ_=>e.2) b
lemma M2 (N W k Lp p:Nat)(w0 w1:Nat)(E:G Z)(hv:d4 N E)(e5:w0<N+E.length)(l6:w1<N+E.length)(v1:0<p)(k1:p<2^Lp)(s0:1<=Lp)(j:F W->F k->G Nat)(H:∀w i,a5 N E 2 (j w i))(z:F k)(b C:n8 W k)(v:g6 N W k Lp E b)(h2:g6 N W k Lp E C):
 let r:=B6 N W k Lp p w0 w1 j z b E C
 a9 N E r.1/\r.1.length<=E.length+p4 W k Lp/\
 g6 N W k Lp r.1 r.2/\
 ∀(x:G J) (rows:F W->F k->F 3)
  (prevTab curTab:k7 W ((F k->F 4) × (F W->J))),
  x.length=N->o E x w0=false->o E x w1=true->
  (∀w i,a3 ((j w i).map (o E x))=(rows w i).val)->
  g1 E x b prevTab->g1 E x C curTab->
  g1 r.1 x r.2 (F5 p rows z prevTab curTab):=by
 have e6:∀(v0:G Z) (x:G J) (bW:Nat),o v0 x w0=false->a3 ((bW :: Ox (Lp-1) w0).map (o v0 x))=if o v0 x bW then 1 else 0:=by intro v0 x bW w4;simp only[Ab,Z0,w4,a3,b8,Db,Z6,p5]
 have I:∀(c:F W) (g:G Z) (f:n8 W k) (a:F 3),a9 N E g->g6 N W k Lp g f->
  let d:=k4 w0 (λs w=>
   let n:=m9 N s w0 (j w z) (b3 w0 w1 2 a.val)
   i6 N n.1 ((b.t c).o w) n.2) g
  let q':=update (b.t c).q z (b3 w0 w1 2 a.val);let y:F W->G Nat:=λw=>d.2 w :: Ox (Lp-1) w0
  let r:=s5 N W k Lp p w0 w1 d.1 f (b.a c) y ⟨q',d.2⟩
  a9 N g r.1/\r.1.length<=g.length+(W*12+j6 W k Lp)/\
  g6 N W k Lp r.1 r.2/\
  ∀(x:G J) (rows:F W->F k->F 3)
   (prevTab h6:k7 W ((F k->F 4) × (F W->J))),
   x.length=N->o E x w0=false->o E x w1=true->
   (∀w i,a3 ((j w i).map (o E x))=(rows w i).val)->
   g1 E x b prevTab->g1 g x f h6->
   g1 r.1 x r.2 (t5 p h6 (prevTab.a c) (λw=>if ((prevTab.t c).2 w&&decide (rows w z=a)) then 1 else 0)
    (update (prevTab.t c).1 z ⟨a.val,by omega⟩,
     λw=>(prevTab.t c).2 w&&decide (rows w z=a))):=by
  intro c g f a he T;have A:=p9 N w0
   (λs w=>
    let n:=m9 N s w0 (j w z) (b3 w0 w1 2 a.val)
    i6 N n.1 ((b.t c).o w) n.2)
   (λs w bw=>bw<N+s.length/\∀(x:G J) (rows:F W->F k->F 3) (prevTab:k7 W ((F k->F 4) × (F W->J))),x.length=N->o E x w0=false->o E x w1=true->(∀w' i,a3 ((j w' i).map (o E x))=(rows w' i).val)->g1 E x b prevTab->o s x bw=((prevTab.t c).2 w&&decide (rows w z=a)))
   12
   (λgsA gsB w bw v2 ⟨r8,r3⟩=>⟨by have:=v2.2.1;omega,
    λx rows prevTab Q h0 h1 hr hs=>by rw[v2.2.2 x Q bw r8,r3 x rows prevTab Q h0 h1 hr hs]⟩)
   g he.1
   (λs w l3=>by
    have e:=he.trans l3;have X:=b6 N s (w0:=w0) (w1:=w1)
     (by have:=e.2.1;omega) (by have:=e.2.1;omega) 2 a.val
    rcases q2 N s l3.1 (w0:=w0) (by have:=e.2.1;omega)
     (j w z) (b3 w0 w1 2 a.val) (by rw[(H w z).1,X.1])
     ((H w z).m e).2 X.2.1 with ⟨e1,l1,r6,r1⟩
    set n:=m9 N s w0 (j w z) (b3 w0 w1 2 a.val);rcases f5 N n.1 e1.1 ((b.t c).o w) n.2
     (by have:=(e.trans e1).2.1;have:=(v.2.2 c).2 w;omega) r6 with
     ⟨e2,l2,l7,r4⟩
    refine ⟨e1.trans e2,?_,l7,λx rows prevTab Q h0 h1 hr hs=>?_⟩;{have r5:n.1.length=s.length+11:=(by simpa[(H w z).1] using l1);rw[l2,r5]}
    . rw[r4 x Q,(e.trans e1).2.2 x Q _ ((v.2.2 c).2 w),(hs.2.2 c).2 w,
       r1 x Q (by rw[e.2.2 x Q w0 e5,h0]),
       a4 e Q (H w z).2,hr w z,
       X.2.2 x (by rw[e.2.2 x Q w0 e5,h0]) (by rw[e.2.2 x Q w1 l6,h1]),
       X8 (by have:=a.isLt;omega)]
      have l9:decide ((rows w z).val=a.val)=decide (rows w z=a):=by rw[Iz];exact ⟨λh=>Ag h,λh=>Hf Fin.val h⟩
      rw[l9])
  set d:=k4 w0 (λs w=>
   let n:=m9 N s w0 (j w z) (b3 w0 w1 2 a.val)
   i6 N n.1 ((b.t c).o w) n.2) g
  have e:=he.trans A.1;have h7:∀w,a5 N d.1 Lp (d.2 w :: Ox (Lp-1) w0):=λw=>
   ⟨by simp;omega,λu hu=>by
    simp only[Cb,Z3] at hu;rcases hu with rfl|⟨_,rfl⟩
    {exact (A.2.2 w).1}
    . have:=e.2.1;omega⟩
  have w3:N5 N k W d.1 ⟨update (b.t c).q z (b3 w0 w1 2 a.val),d.2⟩:=
   ⟨λi=>by
    dsimp only;by_cases h5:i=z
    {
 subst h5;simp only[Y8];have X:=b6 N d.1 (w0:=w0) (w1:=w1)
  (by have:=e.2.1;omega) (by have:=e.2.1;omega) 2 a.val
 exact ⟨X.1,X.2.1⟩}
    . rw[X6 h5];exact ((v.2.2 c).1 i).m e,λw=>(A.2.2 w).1⟩
  rcases I3 N W k Lp p w0 w1 d.1 A.1.1
   (by have:=e.2.1;omega) (by have:=e.2.1;omega) v1 k1
   f (T.m A.1) (b.a c)
   (by have:=e.2.1;have:=v.1 c;omega)
   (λw=>d.2 w :: Ox (Lp-1) w0) h7
   ⟨update (b.t c).q z (b3 w0 w1 2 a.val),d.2⟩ w3 with
   ⟨l0,r9,e7,e8⟩
  refine ⟨A.1.trans l0,by omega,e7,λx rows prevTab h6 Q h0 h1 hr h4 m0=>?_⟩
  have w5:o d.1 x (b.a c)=prevTab.a c:=(by rw[e.2.2 x Q _ (v.1 c),h4.1 c]);have w4:o d.1 x w0=false:=(by rw[e.2.2 x Q w0 e5,h0]);have l5:o d.1 x w1=true:=(by rw[e.2.2 x Q w1 l6,h1]);have h3:∀w,a3 ((d.2 w :: Ox (Lp-1) w0).map (o d.1 x))=if ((prevTab.t c).2 w&&decide (rows w z=a)) then 1 else 0:=λw=>by rw[e6 d.1 x (d.2 w) w4,(A.2.2 w).2 x rows prevTab Q h0 h1 hr h4]
  have h8:J4 d.1 x ⟨update (b.t c).q z (b3 w0 w1 2 a.val),d.2⟩ (update (prevTab.t c).1 z ⟨a.val,by omega⟩,
   λw=>(prevTab.t c).2 w&&decide (rows w z=a)):=
   ⟨λi=>by
    dsimp only;by_cases h5:i=z
    {
 subst h5;simp only[Y8];have X:=b6 N d.1 (w0:=w0) (w1:=w1)
  (by have:=e.2.1;omega) (by have:=e.2.1;omega) 2 a.val
 rw[X.2.2 x w4 l5,X8 (by have:=a.isLt;omega)]}
    . rw[X6 h5,X6 h5,a4 e Q ((v.2.2 c).1 i).2,(h4.2.2 c).1 i],λw=>(A.2.2 w).2 x rows prevTab Q h0 h1 hr h4⟩
  simpa only[w5] using
   e8 x h6 _ _ Q w4 l5 (m0.m T A.1 Q) h3 h8
 have R:=m2 (S:=Unit) N
  (λD B c=>
   c6 (λg f (a:F 3)=>
    let d:=k4 w0 (λs w=>
     let n:=m9 N s w0 (j w z) (b3 w0 w1 2 a.val)
     i6 N n.1 ((b.t c).o w) n.2) g
    let q':=update (b.t c).q z (b3 w0 w1 2 a.val)
    let y:F W->G Nat:=λw=>d.2 w :: Ox (Lp-1) w0
    s5 N W k Lp p w0 w1 d.1 f (b.a c) y ⟨q',d.2⟩) D B (Ow 3))
  (λ_ _=>())
  (λD B _=>a9 N E D/\g6 N W k Lp D B)
  (3*(W*12+j6 W k Lp))
  (λD B _ c r0 ⟨e3,w2⟩=>by
   have e9:=m2 (S:=Unit) N (λg f (a:F 3)=>
    let d:=k4 w0 (λs w=>
     let n:=m9 N s w0 (j w z) (b3 w0 w1 2 a.val)
     i6 N n.1 ((b.t c).o w) n.2) g
    let q':=update (b.t c).q z (b3 w0 w1 2 a.val)
    let y:F W->G Nat:=λw=>d.2 w :: Ox (Lp-1) w0
    s5 N W k Lp p w0 w1 d.1 f (b.a c) y ⟨q',d.2⟩) (λ_ _=>()) (λg f _=>a9 N E g/\g6 N W k Lp g f) (W*12+j6 W k Lp)
    (λg f _ a _ ⟨l4,l8⟩=>by
     rcases I c g f a l4 l8 with ⟨ea,la,e4,_⟩;exact ⟨ea,la,l4.trans ea,e4⟩)
    (Ow 3) D B () r0 ⟨e3,w2⟩
   exact ⟨e9.1,by simpa using e9.2.1,e9.2.2⟩)
  (Ow W) E C () hv ⟨a9.refl hv,h2⟩
 refine ⟨R.1,by simpa[B6,p4] using R.2.1,R.2.2.2,
  λx rows prevTab curTab Q h0 h1 hr h4 r7=>?_⟩
 have V:∀(c:F W) (as:G (F 3)) (g:G Z) (K:n8 W k) (f:k7 W ((F k->F 4) × (F W->J))),a9 N E g->g6 N W k Lp g K->g1 g x K f->
  let r:=c6 (λg f (a:F 3)=>
   let d:=k4 w0 (λs w=>
    let n:=m9 N s w0 (j w z) (b3 w0 w1 2 a.val)
    i6 N n.1 ((b.t c).o w) n.2) g
   let q':=update (b.t c).q z (b3 w0 w1 2 a.val)
   let y:F W->G Nat:=λw=>d.2 w :: Ox (Lp-1) w0
   s5 N W k Lp p w0 w1 d.1 f (b.a c) y ⟨q',d.2⟩) g K as
  a9 N E r.1/\g6 N W k Lp r.1 r.2/\
  g1 r.1 x r.2 (as.foldl (λtab' (a:F 3)=>
   let Y:=prevTab.a c;let q':=update (prevTab.t c).1 z ⟨a.val,by omega⟩;let L:F W->J:=λw=>(prevTab.t c).2 w&&decide (rows w z=a)
   let y:F W->Nat:=λw=>if L w then 1 else 0
   t5 p tab' Y y (q',L)) f):=by
  intro c as
  induction as with
  | nil=>intro g K f he h9 P;exact ⟨he,h9,P⟩
  | cons a k2 ih=>
   intro g K f he h9 P;dsimp only[c6,List.foldl_cons];rcases I c g K a he h9 with ⟨ea,_,e4,r2⟩;exact ih _ _ _ (he.trans ea) e4 (r2 x rows prevTab f Q h0 h1 hr h4 P)
 have U:∀(cs:G (F W)) (D:G Z) (M:n8 W k) (B:k7 W ((F k->F 4) × (F W->J))),a9 N E D->g6 N W k Lp D M->g1 D x M B->
  let r:=c6 (λD B c=>
   c6 (λg f (a:F 3)=>
    let d:=k4 w0 (λs w=>
     let n:=m9 N s w0 (j w z) (b3 w0 w1 2 a.val)
     i6 N n.1 ((b.t c).o w) n.2) g
    let q':=update (b.t c).q z (b3 w0 w1 2 a.val)
    let y:F W->G Nat:=λw=>d.2 w :: Ox (Lp-1) w0
    s5 N W k Lp p w0 w1 d.1 f (b.a c) y ⟨q',d.2⟩) D B (Ow 3)) D M cs
  g1 r.1 x r.2 (cs.foldl (λh6 c=>
   (Ow 3).foldl (λtab' (a:F 3)=>
    let Y:=prevTab.a c;let q':=update (prevTab.t c).1 z ⟨a.val,by omega⟩;let L:F W->J:=λw=>(prevTab.t c).2 w&&decide (rows w z=a)
    let y:F W->Nat:=λw=>if L w then 1 else 0
    t5 p tab' Y y (q',L)) h6) B):=by
  intro cs
  induction cs with
  | nil=>intro _ _ _ _ _ P;exact P
  | cons c k2 ih=>
   intro D M B he h9 P;dsimp only[c6,List.foldl_cons];rcases V c (Ow 3) D M B he h9 P with ⟨e3,w2,e0⟩;exact ih _ _ _ e3 w2 e0
 exact U (Ow W) E C curTab (a9.refl hv) h2 r7
lemma U4 (N W k r Lp p:Nat)(w0 w1:Nat)(f:G Z)(hv:d4 N f)(n:w0<N+f.length)(g:w1<N+f.length)(I:0<p)(h2:p<2^Lp)(w2:1<=Lp)(e:F W->F k->G Nat)(D:∀w i,a5 N f 2 (e w i))(h:G (F k)):
 let res:=U5 N W k r Lp p w0 w1 e h f
 a9 N f res.1/\res.1.length<=f.length+C4 W k r Lp h.length/\
 (∀s:F (r+1),g6 N W k Lp res.1 (res.2 s))/\
 ∀(x:G J) (rows:F W->F k->F 3),
  x.length=N->o f x w0=false->o f x w1=true->
  (∀w i,a3 ((e w i).map (o f x))=(rows w i).val)->
  ∀s:F (r+1),g1 res.1 x (res.2 s) (J5 p r rows h s):=by
 dsimp only[U5,U7];have h3:g6 N W k Lp f ⟨λ_=>w0,λ_ _=>Ox Lp w0,λ_=>⟨λ_=>b3 w0 w1 2 3,λ_=>w1⟩⟩:=
  ⟨λ_=>n,
   λ_ _=>⟨by simp,λw hw=>by simp at hw;exact hw.2▸n⟩,
   λ_=>⟨λ_=>⟨(b6 N f n g 2 3).1,(b6 N f n g 2 3).2.1⟩,λ_=>g⟩⟩
 have h5:∀j:F W,a5 N f Lp (b3 w0 w1 Lp 1):=λ_=>
  ⟨(b6 N f n g Lp 1).1,(b6 N f n g Lp 1).2.1⟩
 have h6:N5 N k W f ⟨λ_=>b3 w0 w1 2 3,λ_=>w1⟩:=⟨λ_=>⟨(b6 N f n g 2 3).1,(b6 N f n g 2 3).2.1⟩,λ_=>g⟩;rcases I3 N W k Lp p w0 w1 f hv n g I h2 _ h3 w1 g
  (λ_=>b3 w0 w1 Lp 1) h5 _ h6 with ⟨e0,l0,w4,w5⟩
 set r0:=s5 N W k Lp p w0 w1 f
  ⟨λ_=>w0,λ_ _=>Ox Lp w0,λ_=>⟨λ_=>b3 w0 w1 2 3,λ_=>w1⟩⟩
  w1 (λ_=>b3 w0 w1 Lp 1) ⟨λ_=>b3 w0 w1 2 3,λ_=>w1⟩
 have z:∀(b:G Z) (d:F (r+1)->n8 W k) (R:F k),a9 N f b->(∀s,g6 N W k Lp b (d s))->
  let res:=I9 N W k r Lp p w0 w1 e b d R
  a9 N b res.1/\res.1.length<=b.length+t7 W k r Lp/\
  (∀s,g6 N W k Lp res.1 (res.2 s))/\
  ∀(x:G J) (rows:F W->F k->F 3)
   (y:F (r+1)->k7 W ((F k->F 4) × (F W->J))),
   x.length=N->o f x w0=false->o f x w1=true->
   (∀w i,a3 ((e w i).map (o f x))=(rows w i).val)->
   (∀s,g1 b x (d s) (y s))->
   ∀s,g1 res.1 x (res.2 s) (A1 p r rows R y s):=by
  intro b d R he v;dsimp only[I9];have K:=p9 N (d 0)
   (λH s=>
    if hs:s.val=0 then (H,d s)
    else B6 N W k Lp p w0 w1 e R (d ⟨s.val-1,by omega⟩) H (d s))
   (λH s h8=>g6 N W k Lp H h8/\∀(x:G J) (rows:F W->F k->F 3) (y:F (r+1)->k7 W ((F k->F 4) × (F W->J))),x.length=N->o f x w0=false->o f x w1=true->(∀w i,a3 ((e w i).map (o f x))=(rows w i).val)->(∀s',g1 b x (d s') (y s'))->g1 H x h8 (A1 p r rows R y s))
   (p4 W k Lp)
   (λgsA gsB s h8 h7 ⟨P,w3⟩=>⟨P.m h7,λx rows y E M L hr C=>(w3 x rows y E M L hr C).m P h7 E⟩)
   b he.1
   (λH s B=>by
    by_cases h4:s.val=0
    {
 simp only[h4,↓reduceDIte];refine ⟨a9.refl B.1,by omega,(v s).m B,λx rows y E _ _ _ C=>?_⟩
 simp only[A1,h4,↓reduceDIte];exact (C s).m (v s) B E}
    . simp only[h4,↓reduceDIte];have u:=he.trans B;rcases M2 N W k Lp p w0 w1 H B.1
       (by have:=u.2.1;omega) (by have:=u.2.1;omega) I h2 w2
       e (λw i=>(D w i).m u) R
       (d ⟨s.val-1,by omega⟩) (d s)
       ((v ⟨s.val-1,by omega⟩).m B) ((v s).m B) with
       ⟨eE,lE,v0,v2⟩
      refine ⟨eE,lE,v0,λx rows y E M L hr C=>?_⟩
      simp only[A1,h4,↓reduceDIte];exact v2 x rows (y ⟨s.val-1,by omega⟩) (y s) E
       (by rw[u.2.2 x E w0 n,M]) (by rw[u.2.2 x E w1 g,L])
       (λw i=>by rw[a4 u E (D w i).2,hr w i])
       ((C ⟨s.val-1,by omega⟩).m (v _) B E)
       ((C s).m (v s) B E))
  exact ⟨K.1,by simpa[t7] using K.2.1,λs=>(K.2.2 s).1,
   λx rows y E M L hr C s=>(K.2.2 s).2 x rows y E M L hr C⟩
 have U:=m2 (S:=Unit) N
  (I9 N W k r Lp p w0 w1 e) (λ_ _=>())
  (λb d _=>a9 N f b/\∀s,g6 N W k Lp b (d s))
  (t7 W k r Lp)
  (λb d _ R _ ⟨he,P⟩=>by
   rcases z b d R he P with ⟨e1,l1,h9,_⟩;exact ⟨e1,l1,he.trans e1,h9⟩)
  h r0.1 (λ_=>r0.2) () e0.1 ⟨e0,λ_=>w4⟩
 refine ⟨e0.trans U.1,?_,U.2.2.2,λx rows E M L hr=>?_⟩;{unfold C4;omega}
 . have Q:∀s:F (r+1),g1 r0.1 x r0.2 (I1 p r s):=λ_=>by
    have T:g1 f x (W:=W) (k:=k)
     ⟨λ_=>w0,λ_ _=>Ox Lp w0,λ_=>⟨λ_=>b3 w0 w1 2 3,λ_=>w1⟩⟩
     (E5 W (α:=(F k->F 4) × (F W->J)) (λ_=>(3:F 4),λ_=>true)):=
     ⟨λ_=>M,
      λ_ _=>by simp[E5,M,b8],
      λ_=>⟨λ_=>by rw[(b6 N f n g 2 3).2.2 x M L];rfl,
       λ_=>L⟩⟩
    have Y:∀j:F W,a3 ((b3 w0 w1 Lp 1).map (o f x))=1:=λ_=>by
     rw[(b6 N f n g Lp 1).2.2 x M L,X8 (by
      have:2^1<=2^Lp:=Y1 (by omega) w2;omega)]
    have X:J4 f x (k:=k) (W:=W) ⟨λ_=>b3 w0 w1 2 3,λ_=>w1⟩
     (λ_=>(3:F 4),λ_=>true):=
     ⟨λ_=>by rw[(b6 N f n g 2 3).2.2 x M L];rfl,λ_=>L⟩
    simpa only[I1,L] using w5 x _ (λ_=>1) _ E M L T Y X
   have A:∀(cs:G (F k)) (b:G Z) (d:F (r+1)->n8 W k) (y:F (r+1)->k7 W ((F k->F 4) × (F W->J))),a9 N f b->(∀s,g6 N W k Lp b (d s))->(∀s,g1 b x (d s) (y s))->
    let res:=c6 (I9 N W k r Lp p w0 w1 e) b d cs
    ∀s,g1 res.1 x (res.2 s) (cs.foldl (λy R=>A1 p r rows R y) y s):=by
    intro cs
    induction cs with
    | nil=>intro b d y _ _ V;dsimp only[c6,List.foldl_nil];exact V
    | cons R e2 ih=>
     intro b d y he P V;dsimp only[c6,List.foldl_cons];rcases z b d R he P with ⟨e1,_,h9,v1⟩;exact ih _ _ _ (he.trans e1) h9 (v1 x rows y E M L hr V)
   exact A h r0.1 (λ_=>r0.2) (I1 p r) e0 (λ_=>w4) Q
def q5 (r:Nat):Nat:=12+r*9+1+(r+1)*4
def o6 (k r:Nat):Nat:=k*q5 r
def G2 (N k r:Nat)(w0 w1:Nat)(w:G Z)(x:F k->G Nat)(e:Nat):G Z × (F k->G Nat) × (F (r+1)->Nat):=
 let v:F (r+1)->Nat:=λt=>if t.val=0 then w1 else w0;let u:F k->G Nat:=λ_=>b3 w0 w1 2 3
 let b:=c6 (λgs1 (st:(F k->G Nat) × (F (r+1)->Nat)) (i:F k)=>
  let j:=m9 N gs1 w0 (x i) (b3 w0 w1 2 3);let d:=q8 N j.1 j.2
  let n:=c6 (λgs2 cur (t:F r)=>
   let h:=i6 N gs2 d.2 (st.2 ⟨t.val,by omega⟩)
   g3 N h.2 h.1 (b3 w0 w1 2 (g0 e t.val).val) cur) d.1 (b3 w0 w1 2 3) (Ow r)
  let g:=D1 N n.1 (if hr:0<r then st.2 ⟨r-1,by omega⟩ else w0) (st.2 ⟨r,Y7 r⟩)
  let f:F (r+1)->Nat:=λt=>
   if ht0:t.val=0 then w0 else if htr:t.val=r then g.2
   else st.2 ⟨t.val-1,by omega⟩
  let s:=D7 N d.2 g.1 f st.2
  (s.1,(update st.1 i n.2,s.2))) w (u,v) (Ow k)
 (b.1,b.2.1,b.2.2)
lemma M3 (N k r:Nat)(hr:0<r)(w0 w1:Nat)(R:G Z)(hv:d4 N R)(l0:w0<N+R.length)(u2:w1<N+R.length)(qW:F k->G Nat)(e8:∀i,a5 N R 2 (qW i))(e:Nat):
 let res:=G2 N k r w0 w1 R qW e
 a9 N R res.1/\res.1.length<=R.length+o6 k r/\
 (∀i,a5 N res.1 2 (res.2.1 i))/\
 (∀t,res.2.2 t<N+res.1.length)/\
 ∀(x:G J) (q:F k->F 4),
  x.length=N->o R x w0=false->o R x w1=true->
  (∀i,a3 ((qW i).map (o R x))=(q i).val)->
  (∀i,a3 ((res.2.1 i).map (o res.1 x))=(c3 r q e i).val)/\
  (∀t:F (r+1),o res.1 x (res.2.2 t)=decide (min (a8 q).card r=t.val)):=by
 dsimp only[G2];let w4:F (r+1)->Nat:=λt=>if t.val=0 then w1 else w0;let h4:F k->G Nat:=λ_=>b3 w0 w1 2 3
 let f:=λw (A:(F k->G Nat) × (F (r+1)->Nat)) (i:F k)=>
  let P:=m9 N w w0 (qW i) (b3 w0 w1 2 3);let b:=q8 N P.1 P.2
  let h5:=c6 (λu X (t:F r)=>
   let d:=i6 N u b.2 (A.2 ⟨t.val,by omega⟩)
   g3 N d.2 d.1 (b3 w0 w1 2 (g0 e t.val).val) X)
   b.1 (b3 w0 w1 2 3) (Ow r)
  let Y:=D1 N h5.1 (if hr:0<r then A.2 ⟨r-1,by omega⟩ else w0) (A.2 ⟨r,Y7 r⟩)
  let v:F (r+1)->Nat:=λt=>
   if C:t.val=0 then w0
   else if z2:t.val=r then Y.2
   else A.2 ⟨t.val-1,by omega⟩
  let j2:=D7 N b.2 Y.1 v A.2
  (j2.1,(update A.1 i h5.2,j2.2))
 have V:∀(w:G Z) (A:(F k->G Nat) × (F (r+1)->Nat)) (i:F k),a9 N R w->(∀j,a5 N w 2 (A.1 j))->(∀t,A.2 t<N+w.length)->
  let r1:=f w A i
  a9 N w r1.1/\r1.1.length<=w.length+q5 r/\
  (∀j,a5 N r1.1 2 (r1.2.1 j))/\(∀t,r1.2.2 t<N+r1.1.length)/\
  (∀j≠i,r1.2.1 j=A.1 j)/\
  ∀(x:G J) (q:F k->F 4),
   x.length=N->o R x w0=false->o R x w1=true->
   (∀j,a3 ((qW j).map (o R x))=(q j).val)->
   (∀t:F (r+1),o w x (A.2 t)=decide (min (a7 q i) r=t.val))->
   a3 ((r1.2.1 i).map (o r1.1 x))=(c3 r q e i).val/\
   ∀t:F (r+1),o r1.1 x (r1.2.2 t)=
    decide (min (a7 q i+if q i≠3 then 1 else 0) r=t.val):=by
  intro w A i W b0 s;dsimp only[f];have r5:=b6 N w (w0:=w0) (w1:=w1) (by have:=W.2.1;omega) (by have:=W.2.1;omega) 2 3;rcases q2 N w W.1 (w0:=w0) (by have:=W.2.1;omega) (qW i) (b3 w0 w1 2 3)
   (by rw[(e8 i).1,r5.1]) ((e8 i).m W).2 r5.2.1 with ⟨e1,l1,hn,qa⟩
  set P:=m9 N w w0 (qW i) (b3 w0 w1 2 3);rcases i9 N P.1 e1.1 P.2 hn with ⟨e2,l2,c1,qf⟩;set b:=q8 N P.1 P.2;have H:=e1.trans e2;have n:=m2 (S:=Unit) N
   (λu X (t:F r)=>
    let d:=i6 N u b.2 (A.2 ⟨t.val,by omega⟩)
    g3 N d.2 d.1 (b3 w0 w1 2 (g0 e t.val).val) X)
   (λ_ _=>())
   (λu X _=>a9 N b.1 u/\a5 N u 2 X)
   9
   (λu X _ t _ ⟨K,z⟩=>by
    have B:=(W.trans H).trans K;rcases f5 N u K.1 b.2 (A.2 ⟨t.val,by omega⟩)
     (by have:=K.2.1;omega) (by have:=(H.trans K).2.1;have:=s ⟨t.val,by omega⟩;omega) with
     ⟨ea,la,s1,_⟩
    set d:=i6 N u b.2 (A.2 ⟨t.val,by omega⟩);have D:=b6 N d.1 (w0:=w0) (w1:=w1)
     (by have:=(B.trans ea).2.1;omega) (by have:=(B.trans ea).2.1;omega) 2 (g0 e t.val).val
    rcases g4 N d.2 (b3 w0 w1 2 (g0 e t.val).val) X
     (by rw[D.1,z.1]) d.1 ea.1 s1 D.2.1 (z.m ea).2 with
     ⟨em,lm,r3,hf,_⟩
    exact ⟨ea.trans em,by rw[lm,D.1,la],K.trans (ea.trans em),⟨by rw[r3,D.1],hf⟩⟩)
   (Ow r) b.1 (b3 w0 w1 2 3) () e2.1
   ⟨a9.refl e2.1,⟨(b6 N b.1 (by have:=(W.trans H).2.1;omega)
    (by have:=(W.trans H).2.1;omega) 2 3).1,
    (b6 N b.1 (by have:=(W.trans H).2.1;omega)
    (by have:=(W.trans H).2.1;omega) 2 3).2.1⟩⟩
  set h5:=c6 (λu X (t:F r)=>
   let d:=i6 N u b.2 (A.2 ⟨t.val,by omega⟩)
   g3 N d.2 d.1 (b3 w0 w1 2 (g0 e t.val).val) X)
   b.1 (b3 w0 w1 2 3) (Ow r)
  have r0:=H.trans n.1;have e7:(if hr:0<r then A.2 ⟨r-1,by omega⟩ else w0)<N+h5.1.length:=by simp only[hr,↓reduceDIte];have:=r0.2.1;have:=s ⟨r-1,by omega⟩;omega
  rcases o8 N h5.1 n.1.1 (if hr:0<r then A.2 ⟨r-1,by omega⟩ else w0)
   (A.2 ⟨r,Y7 r⟩) e7 (by have:=r0.2.1;have:=s ⟨r,Y7 r⟩;omega) with
   ⟨e4,l4,hh,qc⟩
  set Y:=D1 N h5.1 (if hr:0<r then A.2 ⟨r-1,by omega⟩ else w0) (A.2 ⟨r,Y7 r⟩);have e3:=r0.trans e4
  let v:F (r+1)->Nat:=λt=>
   if C:t.val=0 then w0
   else if z2:t.val=r then Y.2
   else A.2 ⟨t.val-1,by omega⟩
  have a1:∀t,v t<N+Y.1.length:=λt=>by dsimp only[v];split_ifs;{have:=(W.trans e3).2.1;omega};{exact hh};{have:=e3.2.1;have:=s ⟨t.val-1,by omega⟩;omega}
  rcases J6 N b.2 Y.1 e4.1 (by have:=(n.1.trans e4).2.1;omega)
   v A.2 a1 (λt=>by have:=e3.2.1;have:=s t;omega) with
   ⟨e5,l5,qd,qe⟩
  set j2:=D7 N b.2 Y.1 v A.2;have d0:=e3.trans e5;refine ⟨d0,?_,
   λj=>by
    by_cases r2:j=i;{subst r2;simp only[Y8];exact n.2.2.2.m (e4.trans e5)}
    . rw[X6 r2];exact (b0 j).m d0,
   qd,
   λj hj=>X6 hj _ _,
   λx q L h0 h1 v1 E=>?_⟩
  {unfold q5;have qh:P.1.length=w.length+11:=(by simpa[(e8 i).1] using l1);simp only[Z9] at n;omega}
  {
 have c0:o w x w0=false:=(by rw[W.2.2 x L w0 l0,h0]);have hl:o w x w1=true:=(by rw[W.2.2 x L w1 u2,h1]);have w2:o b.1 x b.2=decide (q i≠3):=by rw[qf x L,qa x L c0,a4 W L (e8 i).2,v1 i,r5.2.2 x c0 hl];have h3:(3:Nat) % 2^2=3:=(by decide);rw[h3];by_cases l3:q i=3;{simp[l3]};{have j1:(q i).val≠3:=λh=>l3 (Ag h);simp[l3,j1]}
 have e6:∀(ts:G (F r)) (u:G Z) (M:G Nat),a9 N b.1 u->a5 N u 2 M->
  let rf:=c6 (λu X (t:F r)=>
   let d:=i6 N u b.2 (A.2 ⟨t.val,by omega⟩)
   g3 N d.2 d.1 (b3 w0 w1 2 (g0 e t.val).val) X) u M ts
  a3 (rf.2.map (o rf.1 x))=
   if q i≠3/\∃t∈ts,a7 q i=t.val then
    (g0 e (a7 q i)).val
   else a3 (M.map (o u x)):=by
  intro ts
  induction ts with
  | nil=>intro u M _ _;simp[c6]
  | cons Q w5 ih=>
   intro u M K z;dsimp only[c6];have B:=(W.trans H).trans K;rcases f5 N u K.1 b.2 (A.2 ⟨Q.val,by omega⟩)
    (by have:=K.2.1;omega)
    (by have:=(H.trans K).2.1;have:=s ⟨Q.val,by omega⟩;omega) with
    ⟨ea,_,s1,qb⟩
   set d:=i6 N u b.2 (A.2 ⟨Q.val,by omega⟩);have D:=b6 N d.1 (w0:=w0) (w1:=w1)
    (by have:=(B.trans ea).2.1;omega) (by have:=(B.trans ea).2.1;omega)
    2 (g0 e Q.val).val
   rcases g4 N d.2 (b3 w0 w1 2 (g0 e Q.val).val) M
    (by rw[D.1,z.1]) d.1 ea.1 s1 D.2.1 (z.m ea).2 with
    ⟨em,_,r3,hf,hu⟩
   set a0:=g3 N d.2 d.1 (b3 w0 w1 2 (g0 e Q.val).val) M;have hz:=ih a0.1 a0.2 (K.trans (ea.trans em)) ⟨by rw[r3,D.1],hf⟩;rw[hz];have u0:o d.1 x d.2=decide (q i≠3/\a7 q i=Q.val):=by
    rw[qb x L,K.2.2 x L b.2 c1,w2,
     (H.trans K).2.2 x L _ (s ⟨Q.val,by omega⟩),E ⟨Q.val,by omega⟩]
    have qg:Q.val<r:=Q.isLt;have l9:min (a7 q i) r=Q.val↔a7 q i=Q.val:=(by omega);by_cases v2:q i≠3 <;> by_cases f2:a7 q i=Q.val <;>
     simp[v2,f2,l9]
   have r4:a3 (a0.2.map (o a0.1 x))=if q i≠3/\a7 q i=Q.val then (g0 e Q.val).val else a3 (M.map (o u x)):=by
    rw[hu x L,u0,a4 ea L z.2];by_cases k2:q i≠3/\a7 q i=Q.val
    {
 have r6:decide (q i≠3/\a7 q i=Q.val)=true:=Gx k2;rw[r6,Ig rfl,Ig k2];rw[D.2.2 x (by rw[(B.trans ea).2.2 x L w0 l0,h0])
  (by rw[(B.trans ea).2.2 x L w1 u2,h1]),
  X8 (by have:=(g0 e Q.val).isLt;omega)]}
    {have r6:decide (q i≠3/\a7 q i=Q.val)=false:=Gy k2;rw[r6,Ih (by decide),Ih k2]}
   rw[r4];by_cases I:q i≠3/\∃t∈w5,a7 q i=t.val
   {
 have U:q i≠3/\∃t∈Q :: w5,a7 q i=t.val:=
  ⟨I.1,by rcases I.2 with ⟨t,ht,l6⟩;exact ⟨t,by simp[ht],l6⟩⟩
 rw[Ig I,Ig U]}
   {
 by_cases C:q i≠3/\a7 q i=Q.val
 {
 have U:q i≠3/\∃t∈Q :: w5,a7 q i=t.val:=
  ⟨C.1,Q,by simp,C.2⟩
 rw[Ih I,Ig C,Ig U,C.2]}
 {
 have U:¬ (q i≠3/\∃t∈Q :: w5,a7 q i=t.val):=by
  rintro ⟨hq,t,ht,l6⟩;simp only[Cb] at ht;rcases ht with rfl|hm
  {exact C ⟨hq,l6⟩};{exact I ⟨hq,t,hm,l6⟩}
 rw[Ih I,Ih C,Ih U]}}
 constructor
 {
 simp only[Y8];rw[a4 (e4.trans e5) L n.2.2.2.2];have e0:=b6 N b.1 (w0:=w0) (w1:=w1)
  (by have:=(W.trans H).2.1;omega) (by have:=(W.trans H).2.1;omega) 2 3
 rw[e6 (Ow r) b.1 (b3 w0 w1 2 3) (a9.refl e2.1) ⟨e0.1,e0.2.1⟩];rw[e0.2.2 x (by rw[(W.trans H).2.2 x L w0 l0,h0])
  (by rw[(W.trans H).2.2 x L w1 u2,h1])]
 have j0:(3:Nat) % 2^2=3:=(by decide);rw[j0];have s2:(∃t∈Ow r,a7 q i=t.val)↔a7 q i<r:=by constructor;{rintro ⟨t,_,l6⟩;rw[l6];exact t.isLt};{intro n1;exact ⟨⟨a7 q i,n1⟩,Cd _,rfl⟩}
 have h9:(q i≠3/\∃t∈Ow r,a7 q i=t.val)↔(q i≠3/\a7 q i<r):=and_congr_right (λ_=>s2);unfold c3;by_cases h6:q i≠3/\a7 q i<r;{have v2:q i≠3/\∃t∈Ow r,a7 q i=t.val:=h9.mpr h6;rw[Ig v2,Ig h6]}
 {
 have v2:¬ (q i≠3/\∃t∈Ow r,a7 q i=t.val):=
  λh=>h6 (h9.mp h)
 rw[Ih v2,Ih h6];rfl}}
 {
 intro t;rw[qe x L t,(n.1.trans e4).2.2 x L b.2 c1,w2];by_cases l3:q i≠3
 {
 simp only[l3,Fq,Hl,Gv,↓reduceIte];dsimp only[v];by_cases C:t.val=0;{simp only[C,↓reduceDIte];rw[(W.trans e3).2.2 x L w0 l0,h0];simp[show min (a7 q i+1) r≠0 by omega]}
 {
 by_cases z2:t.val=r
 {
 simp only[z2,hr.ne',↓reduceDIte];rw[qc x L,r0.2.2 x L _ (s ⟨r,Y7 r⟩),E ⟨r,Y7 r⟩];simp only[hr,↓reduceDIte,r0.2.2 x L _ (s ⟨r-1,by omega⟩),E ⟨r-1,by omega⟩];by_cases v2:min (a7 q i) r=r-1 <;>
  by_cases f2:min (a7 q i) r=r <;> simp[v2,f2] <;> omega}
 {
 simp only[C,↓reduceDIte,z2];rw[e3.2.2 x L _ (s ⟨t.val-1,by omega⟩),E ⟨t.val-1,by omega⟩];rw[Iz];have hy:t.val<r:=by have:=t.isLt;omega
 have hp:0<t.val:=Dk C;simp only[Nat.min_def];split_ifs <;> omega}}}
 {simp only[l3,Gw,X9,↓reduceIte,Z6];rw[e3.2.2 x L _ (s t),E t]}}}
 have w3:∀j:F k,a5 N R 2 (h4 j):=λ_=>
  ⟨(b6 N R l0 u2 2 3).1,(b6 N R l0 u2 2 3).2.1⟩
 have k1:∀t:F (r+1),w4 t<N+R.length:=λt=>by dsimp[w4];split_ifs <;> assumption
 have y:=m2 (S:=Unit) N f (λ_ _=>())
  (λw A _=>a9 N R w/\(∀j,a5 N w 2 (A.1 j))/\(∀t,A.2 t<N+w.length))
  (q5 r)
  (λw A _ i _ ⟨W,h1,h2⟩=>by
   rcases V w A i W h1 h2 with ⟨ea,la,i1,hc,_,_⟩;exact ⟨ea,la,W.trans ea,i1,hc⟩)
  (Ow k) R (h4,w4) () hv ⟨a9.refl hv,w3,k1⟩
 refine ⟨y.1,by change (c6 f R (h4,w4) (Ow k)).1.length<=_;simpa[o6] using y.2.1,
  y.2.2.2.1,y.2.2.2.2,λx q L h0 h1 v1=>?_⟩
 have hb:∀(m0:Nat) (hs:m0<=k),
  let rf:=c6 f R (h4,w4) ((Ow k).take m0)
  a9 N R rf.1/\(∀j,a5 N rf.1 2 (rf.2.1 j))/\(∀t,rf.2.2 t<N+rf.1.length)/\
  (∀i:F k,i.val< m0->a3 ((rf.2.1 i).map (o rf.1 x))=(c3 r q e i).val)/\
  (∀t:F (r+1),o rf.1 x (rf.2.2 t)=
   decide (min (univ.filter (λj:F k=>j.val< m0/\q j≠3)).card r=t.val)):=by
  intro m0
  induction m0 with
  | zero=>
   intro _;refine ⟨a9.refl hv,w3,k1,λi hi=>by omega,λt=>?_⟩
   have y0:(univ.filter (λj:F k=>j.val<0/\q j≠3)).card=0:=(by simp);rw[y0,Nat.zero_min];simp only[List.take_zero,c6,w4];split_ifs with C;{simp[h1,C]};{simp[h0,Ne.symm C]}
  | succ m0 ih=>
   intro hs;rcases ih (by omega) with ⟨c2,f1,ho,z0,hg⟩;set l7:=c6 f R (h4,w4) ((Ow k).take m0);set i0:F k:=⟨m0,by omega⟩;have l8:c6 f R (h4,w4) ((Ow k).take (m0+1))=f l7.1 l7.2 i0:=by
    rw[s7 (by omega)];have hk:∀(l1 l2:G (F k)) (g:G Z) (u1:(F k->G Nat) × (F (r+1)->Nat)),c6 f g u1 (l1++l2)=c6 f (c6 f g u1 l1).1 (c6 f g u1 l1).2 l2:=by
     intro l1
     induction l1 with
     | nil=>intro l2 g u1;rfl
     | cons a w5 hw=>intro l2 g u1;exact hw l2 _ _
    rw[hk];rfl
   dsimp only;rw[l8];rcases V l7.1 l7.2 i0 c2 f1 ho with ⟨r8,_,i1,hc,ha,b1⟩;have T:(univ.filter (λj:F k=>j.val< m0/\q j≠3)).card=a7 q i0:=by unfold a7;congr 1
   have z1:∀t:F (r+1),o l7.1 x (l7.2.2 t)=decide (min (a7 q i0) r=t.val):=λt=>by rw[hg t,T]
   rcases b1 x q L h0 h1 v1 z1 with ⟨a2,b2⟩;refine ⟨c2.trans r8,i1,hc,λi hi=>?_,λt=>?_⟩
   {
 by_cases i2:i=i0;{subst i2;exact a2}
 {
 have n1:i.val< m0:=by have:i.val≠m0:=λh=>i2 (Ag h);omega
 rw[ha i i2,a4 r8 L (f1 i).2,z0 i n1]}}
   {
 rw[b2 t];have h8:(univ.filter (λj:F k=>j.val< m0+1/\q j≠3)).card=a7 q i0+if q i0≠3 then 1 else 0:=by
  by_cases e9:q i0≠3
  {
 have r7:univ.filter (λj:F k=>j.val< m0+1/\q j≠3)=insert i0 (univ.filter (λj:F k=>j.val< m0/\q j≠3)):=by ext j;simp only[X4,X5,Fn,Bm];constructor;{rintro ⟨r9,h7⟩;by_cases r2:j=i0;{left;exact r2};{right;exact ⟨by have:j.val≠m0:=λh=>r2 (Ag h);omega,h7⟩}};{rintro (rfl|⟨r9,h7⟩);{exact ⟨by simp[i0],e9⟩};{exact ⟨by omega,h7⟩}}
 rw[r7,Bn (by simp[i0]),T,Ig e9]}
  {
 have r7:univ.filter (λj:F k=>j.val< m0+1/\q j≠3)=univ.filter (λj:F k=>j.val< m0/\q j≠3):=by ext j;simp only[X4,X5,Fn];constructor;{rintro ⟨r9,h7⟩;have j1:j≠i0:=λh=>e9 (h▸h7);have:j.val≠m0:=λh=>j1 (Ag h);exact ⟨by omega,h7⟩};{rintro ⟨r9,h7⟩;exact ⟨by omega,h7⟩}
 rw[r7,T,Ih e9,Z6]}
 rw[h8]}
 have s0:=hb k Hi;have hd:(Ow k).take k=Ow k:=by rw[Cq];simp
 rw[hd] at s0;refine ⟨λi=>s0.2.2.2.1 i i.isLt,λt=>?_⟩
 have v0:univ.filter (λj:F k=>j.val<k/\q j≠3)=a8 q:=by ext j;simp[a8,j.isLt]
 rw[s0.2.2.2.2 t,v0]
def z3 (N r:Nat)(w0:Nat)(f:G Z)(b:F (r+1)->Nat)(e:Nat):G Z × Nat:=
 let d:=(Ow (r+1)).filterMap (λt=>if e<3^t.val then some (b t) else none)
 y4 N f w0 d
lemma O8 (N r:Nat)(w0:Nat)(i:G Z)(E:d4 N i)(B:w0<N+i.length)(g:F (r+1)->Nat)(n:∀t,g t<N+i.length)(e:Nat):
 let res:=z3 N r w0 i g e
 a9 N i res.1/\res.1.length<=i.length+(r+1)/\res.2<N+res.1.length/\
 ∀(x:G J) (s:Nat),x.length=N->o i x w0=false->s<=r->
  (∀t:F (r+1),o i x (g t)=decide (min s r=t.val))->
  o res.1 x res.2=decide (e<3^s):=by
 dsimp only[z3];set k:=(Ow (r+1)).filterMap (λt=>if e<3^t.val then some (g t) else none);have j:∀w∈k,w<N+i.length:=by
  intro w y;simp only[k,Kb] at y;rcases y with ⟨t,_,v⟩;split_ifs at v with f
  cases v;exact n t
 have z:k.length<=r+1:=by
  calc k.length<=(Ow (r+1)).length:=No _ _
   _=r+1:=Z9
 rcases x9 N k i w0 E B j with ⟨L,M,D,C⟩;refine ⟨L,by omega,D,λx s I H K d=>?_⟩
 rw[C x I,H,Dz];have b:min s r=s:=Ng K;by_cases f:e<3^s
 . simp only[f,Gv];rw[Cm];refine ⟨g ⟨s,by omega⟩,?_,by rw[d ⟨s,by omega⟩,b];simp⟩
   simp only[k,Kb];exact ⟨⟨s,by omega⟩,Cd _,by simp[f]⟩
 . simp only[f,Gw];rw[Cl];intro w y;simp only[k,Kb] at y;rcases y with ⟨t,_,v⟩;split_ifs at v with u
   cases v
   rw[d t,b];have A:s≠t.val:=λh=>f (h▸u);simp[A]
def m4 (s d b:Nat):F 3:=∑u:F s,g0 d u.val*g0 b u.val
lemma M1 {k:Nat}(q:F k->F 4)(v w:Nat):o1 (c9 q v) (c9 q w)=m4 (a8 q).card v w:=by
 let I:=a8 q;let s:=I.card;have h:o1 (c9 q v) (c9 q w)=∑i∈I,c9 q v i*c9 q w i:=by
  unfold o1;rw[<-Om (Ay I)];intro i _ e;have y:q i=3:=by by_contra d;exact e (by simp[I,a8,d])
  simp[c9,y]
 rw[h];unfold m4
 symm
 have g:I.image (a7 q)=Finset.range s:=by apply Mz;{intro c x;rcases Ku.mp x with ⟨i,e,rfl⟩;exact Bc.mpr (k8 q (X4.mp e).2)};{rw[Lw,Lv];intro K D H E f;exact q1 q (X4.mp D).2 (X4.mp E).2 f}
 have r:∀u:F s,∃! i:F k,i∈I/\a7 q i=u.val:=by
  intro u;have z:u.val∈I.image (a7 q):=by rw[g];exact Bc.mpr u.isLt
  rcases Ku.mp z with ⟨A,j,n⟩;refine ⟨A,⟨j,n⟩,λi ⟨e,x⟩=>
   q1 q (X4.mp e).2 (X4.mp j).2 (x.trans n.symm)⟩
 choose idxOf b using r;refine Mf idxOf (λu _=>(b u).1.1)
  (λC _ B _ f=>Ag ((b C).1.2.symm.trans ((Hf (a7 q) f).trans (b B).1.2)))
  (λi e=>by
   have d:q i≠3:=(X4.mp e).2;let u:F s:=⟨a7 q i,k8 q d⟩;exact ⟨u,X5 u,((b u).2 i ⟨e,rfl⟩).symm⟩)
  (λu _=>by
   have d:q (idxOf u)≠3:=(X4.mp (b u).1.1).2;simp[c9,d,(b u).1.2])
def f0 {k:Nat}(q:F k->F 4):F k->F 3:=λi=>if h:(q i).val<3 then ⟨(q i).val,h⟩ else 0
lemma J9 (m e:Nat)(j:e<=m):(List.range (m+1)).foldl (λacc z=>if (2^(e+1)).testBit (z+1) then z else acc) 0=e:=by
 have f:∀(n b:Nat),(List.range n).foldl (λacc z=>if (2^(e+1)).testBit (z+1) then z else acc) b=if e<n then e else b:=by
  intro n
  induction n with
  | zero=>intro b;simp
  | succ n k=>
   intro b;rw[Lm,Ck,Y6,Cj,k];rw[Nat.testBit_two_pow];by_cases g:e<n;{have i:e≠n:=(by omega);have d:e<n+1:=(by omega);simp[g,i,d]};{by_cases h:e=n;{subst h;simp};{have d:¬ e<n+1:=(by omega);simp[g,h,d]}}
 rw[f (m+1) 0];simp[j]
def f3 {k:Nat}(m r:Nat)(q:F k->F 4)(d:F (3^r)->Nat)(b:F (3^r)):Nat:=
 let S:Int:=∑eC:F (3^r),
  if eC.val<3^(a8 q).card then
   (d eC:Int)*n4 (m4 (a8 q).card b.val eC.val)
  else 0
 (List.range (m+1)).foldl (λacc z=>if S.natAbs.testBit (z+1) then z else acc) 0
def F7 {k:Nat}(m r:Nat)(q:F k->F 4)(b:F (3^r)->Nat):Nat:=
 let T:Int:=∑eXi:F (3^r),
  n4 (o1 (c9 q eXi.val) (f0 q))*
   (3*(f3 m r q b eXi:Int)-(m:Int))
 T.natAbs/(2*3^r)
lemma z7 {k m r:Nat}(A:F k->F m->F 3)(q:F k->F 4)(d:(a8 q).card<=r)(f:F (3^r)->Nat)(C:∀e:F (3^r),f e=(univ.filter (λs:F m->J=>∀i,c3 r q e.val i=3\/(c3 r q e.val i).val=(∑j:F m,if s j then A i j else -A i j).val)).card):F7 m r q f=j4 A (a8 q) (f0 q):=by
 let I:=a8 q;let s:=I.card;have v:3^s<=3^r:=Y1 (by omega) d;have w:∀b:F (3^r),f3 m r q f b=q9 A (c9 q b.val):=by
  intro b;unfold f3;have z:(∑eC:F (3^r),if eC.val<3^s then (f eC:Int)*n4 (m4 s b.val eC.val) else 0)=∑c∈k6 I,((univ.filter (λsv:F m->J=>∀i∈I,t4 A sv i=c i)).card:Int)*n4 (o1 (c9 q b.val) c):=by
   rw[<-F3 q (λc=>((univ.filter (λsv:F m->J=>
    ∀i∈I,t4 A sv i=c i)).card:Int)*n4 (o1 (c9 q b.val) c))]
   symm
   rw[<-Br];refine Mf (λe:F (3^s)=>(⟨e.val,Ft e.isLt v⟩:F (3^r)))
    (λe _=>by simp[e.isLt])
    (λQ _ R _ h=>Ag (by simpa using Hf Fin.val h))
    (λe N=>by
     have H:e.val<3^s:=(X4.mp N).2;exact ⟨⟨e.val,H⟩,X5 _,Ag rfl⟩)
    (λe _=>?_)
   rw[M1 q b.val e.val];congr 1
   have M:=E3 r q d e.val;have g:=C ⟨e.val,Ft e.isLt v⟩;dsimp only at g;rw[g,M];exact Hf (Nat.cast:Nat->Int) (W9 A I (c9 q e.val)).symm
  have n:c9 q b.val∈k6 I:=by
   simp only[k6,X4,X5,Fn];intro i P;have K:q i=3:=by by_contra E;exact P (by simp[I,a8,E])
   simp[c9,K]
  have u:(∑eC:F (3^r),if eC.val<3^s then (f eC:Int)*n4 (m4 s b.val eC.val) else 0).natAbs=2^(q9 A (c9 q b.val)+1):=by rw[z];exact O6 A I n
  dsimp only;rw[u];have y:q9 A (c9 q b.val)<=m:=by
   unfold q9
   calc (univ.filter (λj:F m=>o1 (c9 q b.val) (i8 A j)=0)).card
    <=(univ:Fs (F m)).card:=Y9 (Al _ _)
    _=m:=by simp
  exact J9 m _ y
 unfold F7;have B:(∑b:F (3^r),n4 (o1 (c9 q b.val) (f0 q))*(3*(f3 m r q f b:Int)-(m:Int)))=((2*3^r*j4 A I (f0 q):Nat):Int):=by
  have x:(∑b:F (3^r),n4 (o1 (c9 q b.val) (f0 q))*(3*(f3 m r q f b:Int)-(m:Int)))=∑b:F (3^r),n4 (o1 (c9 q b.val) (f0 q))*(3*(q9 A (c9 q b.val):Int)-(m:Int)):=X7 rfl (λb _=>by rw[w b]);rw[x,M9 r q d (λL=>n4 (o1 L (f0 q))*(3*(q9 A L:Int)-(m:Int))),H2 A I (f0 q)];have D:(3:Int)^(r-s)*(3:Int)^s=(3:Int)^r:=(by rw[<-Gm,Mq d]);push_cast
  calc (3:Int)^(r-s)*(2*(3:Int)^s*(j4 A I (f0 q):Int))
   =2*((3:Int)^(r-s)*(3:Int)^s)*(j4 A I (f0 q):Int):=by ring
   _=2*(3:Int)^r*(j4 A I (f0 q):Int):=by rw[D]
 dsimp only;rw[B,Ez];exact Dr _ (by positivity)
def t1 (N:Nat)(w0 w1:Nat)(g:G Z)(b:Nat)(f:G Nat):G Z × G Nat:=
 let e:=t2 w0 f
 let d:=C1 N g w0 w1 f
 g3 N b d.1 e d.2
lemma J2 (N:Nat)(w0 w1:Nat)(e:G Z)(K:d4 N e)(j:w0<N+e.length)(B:w1<N+e.length)(b:Nat)(C:b<N+e.length){L:Nat}(i:G Nat)(d:a5 N e L i):
 let r:=t1 N w0 w1 e b i
 a9 N e r.1/\r.1.length<=e.length+16*L/\a5 N r.1 L r.2/\
 ∀(x:G J) (a:Int) (v:F 3),x.length=N->
  o e x w0=false->o e x w1=true->
  o e x b=decide (v=0)->
  a3 (i.map (o e x))=b5 L a->
  a3 (r.2.map (o r.1 x))=b5 L (n4 v*a):=by
 dsimp only[t1];have f:=K1 N e j i d.2;rcases B5 N e K j B i d.2 with ⟨u,Q,n,z,E⟩;set h:=C1 N e w0 w1 i;rcases g4 N b (t2 w0 i) h.2 (by rw[f.1,n]) h.1 u.1
  (by omega) (λw M=>by have:=f.2.1 w M;omega) z with ⟨U,R,s,D,A⟩
 refine ⟨u.trans U,by rw[R,Q,f.1,d.1];omega,⟨by rw[s,f.1,d.1],D⟩,
  λx a v y H S g I=>?_⟩
 rw[A x y,u.2.2 x y b C,g];by_cases k:v=0;{subst k;simp only[Gv,↓reduceIte,show n4 0=2 from rfl];rw[a4 u y f.2.1,f.2.2 x H,d.1,I,t9];have T:b5 L 2=2 % 2^L:=m7 L 2;rw[T,Nat.mod_mul_mod]}
 . simp only[k,Gw,X9,↓reduceIte];have P:n4 v= -1:=by fin_cases v <;> simp_all [n4]
   rw[P,neg_one_mul,E x a y H S (by rw[d.1];exact I),d.1]
def s6 (N r:Nat)(w0:Nat)(e:G Z)(b:F (r+1)->Nat)(f g:Nat):G Z × Nat:=
 let d:=(Ow (r+1)).filterMap (λt=>
  if m4 t.val f g=0 then some (b t) else none)
 y4 N e w0 d
lemma L2 (N r:Nat)(w0:Nat)(e:G Z)(I:d4 N e)(D:w0<N+e.length)(d:F (r+1)->Nat)(i:∀t,d t<N+e.length)(y z:Nat):
 let res:=s6 N r w0 e d y z
 a9 N e res.1/\res.1.length<=e.length+(r+1)/\res.2<N+res.1.length/\
 ∀(x:G J) (s:Nat),x.length=N->o e x w0=false->s<=r->
  (∀t:F (r+1),o e x (d t)=decide (min s r=t.val))->
  o res.1 x res.2=decide (m4 s y z=0):=by
 dsimp only[s6];set j:=(Ow (r+1)).filterMap (λt=>
  if m4 t.val y z=0 then some (d t) else none)
 have f:∀w∈j,w<N+e.length:=λw n=>by simp only[j,Kb] at n;rcases n with ⟨t,_,k⟩;split_ifs at k;cases k;exact i t
 have u:j.length<=r+1:=(No _ _).trans (by simp);rcases x9 N j e w0 I D f with ⟨B,P,H,E⟩;refine ⟨B,by omega,H,λx s K L M b=>?_⟩
 rw[E x K,L,Dz];have g:min s r=s:=Ng M;by_cases v:m4 s y z=0
 . simp only[v,Gv];rw[Cm];refine ⟨d ⟨s,by omega⟩,?_,by rw[b ⟨s,by omega⟩,g];simp⟩
   simp only[j,Kb];exact ⟨⟨s,by omega⟩,Cd _,by simp[v]⟩
 . simp only[v,Gw];rw[Cl];intro w n;simp only[j,Kb] at n;rcases n with ⟨t,_,k⟩;split_ifs at k with C;cases k
   rw[b t,g];have A:s≠t.val:=λh=>v (h▸C);simp[A]
def n3:Nat:=76
def H8 (N:Nat)(w0 w1:Nat)(C f:F k->G Nat)(D:G Z)(e:Nat × Nat × Nat)(i:F k):G Z × (Nat × Nat × Nat):=
 let x:=m9 N D w0 (C i) (b3 w0 w1 2 1);let v:=m9 N x.1 w0 (C i) (b3 w0 w1 2 2);let w:=m9 N v.1 w0 (f i) (b3 w0 w1 2 1);let u:=m9 N w.1 w0 (f i) (b3 w0 w1 2 2);let y:=i6 N u.1 x.2 w.2;let z:=i6 N y.1 v.2 u.2;let b:=D1 N z.1 y.2 z.2;let A:=i6 N b.1 x.2 u.2;let B:=i6 N A.1 v.2 w.2;let d:=D1 N B.1 A.2 B.2;let n:=z5 N d.1 d.2 e.2.1 e.1;let h:=z5 N n.1 d.2 e.2.2 e.2.1;let r:=z5 N h.1 d.2 e.1 e.2.2;let g:=z5 N r.1 b.2 e.2.2 n.2;let s:=z5 N g.1 b.2 e.1 h.2
 let j:=z5 N s.1 b.2 e.2.1 r.2
 (j.1,(g.2,s.2,j.2))
def A6 (N k:Nat)(w0 w1:Nat)(d:G Z)(e b:F k->G Nat):G Z × Nat:=
 let r:=c6 (H8 N w0 w1 e b) d (w1,w0,w0) (Ow k)
 (r.1,r.2.1)
lemma Q6 (N k:Nat)(w0 w1:Nat)(gs:G Z)(hv:d4 N gs)(s1:w0<N+gs.length)(hb:w1<N+gs.length)(qW B:F k->G Nat)(M:∀i,a5 N gs 2 (qW i))(j:∀i,a5 N gs 2 (B i)):
 let res:=A6 N k w0 w1 gs qW B
 a9 N gs res.1/\res.1.length<=gs.length+k*n3/\res.2<N+res.1.length/\
 ∀(x:G J) (q:F k->F 4) (w:F k->F 3),
  x.length=N->o gs x w0=false->o gs x w1=true->
  (∀i,a3 ((qW i).map (o gs x))=(q i).val)->
  (∀i,a3 ((B i).map (o gs x))=(E8 (a8 q) w i).val)->
  o res.1 x res.2=decide (o1 w (f0 q)=0):=by
 let S:=(F k->F 4)->(F k->F 3)->F 3;let e:S->F k->S:=λs i q w=>s q w+w i*f0 q i
 let a1:G Z->(Nat × Nat × Nat)->S->Prop:=λv y s=>
  a9 N gs v/\y.1<N+v.length/\y.2.1<N+v.length/\y.2.2<N+v.length/\
  ∀(x:G J) (q:F k->F 4) (w:F k->F 3),
   x.length=N->o gs x w0=false->o gs x w1=true->
   (∀i,a3 ((qW i).map (o gs x))=(q i).val)->
   (∀i,a3 ((B i).map (o gs x))=(E8 (a8 q) w i).val)->
   o v x y.1=decide (s q w=0)/\
   o v x y.2.1=decide (s q w=1)/\
   o v x y.2.2=decide (s q w=2)
 have s0:∀(v:G Z) (y:Nat × Nat × Nat) (s:S) (i:F k),d4 N v->a1 v y s->
  let r:=H8 N w0 w1 qW B v y i
  a9 N v r.1/\r.1.length<=v.length+n3/\
  a1 r.1 r.2 (e s i):=by
  intro v y s i qe ⟨A,u2,t0,z1,b0⟩;dsimp only[H8];have r1:=b6 N v (w0:=w0) (w1:=w1) (by have:=A.2.1;omega) (by have:=A.2.1;omega) 2 1;rcases q2 N v qe (w0:=w0) (by have:=A.2.1;omega) (qW i) (b3 w0 w1 2 1)
   (by rw[(M i).1,r1.1]) ((M i).m A).2 r1.2.1 with ⟨e1,l1,b2,hr⟩
  set L:=m9 N v w0 (qW i) (b3 w0 w1 2 1);have k1:=b6 N L.1 (w0:=w0) (w1:=w1) (by have:=(A.trans e1).2.1;omega) (by have:=(A.trans e1).2.1;omega) 2 2;rcases q2 N L.1 e1.1 (w0:=w0) (by have:=(A.trans e1).2.1;omega) (qW i) (b3 w0 w1 2 2)
   (by rw[(M i).1,k1.1]) ((M i).m (A.trans e1)).2 k1.2.1 with ⟨e2,l2,ha,qa⟩
  set I:=m9 N L.1 w0 (qW i) (b3 w0 w1 2 2);have h2:=e1.trans e2;have k2:=b6 N I.1 (w0:=w0) (w1:=w1) (by have:=(A.trans h2).2.1;omega) (by have:=(A.trans h2).2.1;omega) 2 1;rcases q2 N I.1 e2.1 (w0:=w0) (by have:=(A.trans h2).2.1;omega) (B i) (b3 w0 w1 2 1)
   (by rw[(j i).1,k2.1]) ((j i).m (A.trans h2)).2 k2.2.1 with ⟨e3,l3,i1,hn⟩
  set K:=m9 N I.1 w0 (B i) (b3 w0 w1 2 1);have X:=h2.trans e3;have r2:=b6 N K.1 (w0:=w0) (w1:=w1) (by have:=(A.trans X).2.1;omega) (by have:=(A.trans X).2.1;omega) 2 2;rcases q2 N K.1 e3.1 (w0:=w0) (by have:=(A.trans X).2.1;omega) (B i) (b3 w0 w1 2 2)
   (by rw[(j i).1,r2.1]) ((j i).m (A.trans X)).2 r2.2.1 with ⟨e4,l4,f2,hw⟩
  set P:=m9 N K.1 w0 (B i) (b3 w0 w1 2 2);have qc:=X.trans e4;rcases f5 N P.1 e4.1 L.2 K.2 (by have:=(e2.trans (e3.trans e4)).2.1;omega) (by have:=e4.2.1;omega) with ⟨e5,l5,hu,hz⟩;set h5:=i6 N P.1 L.2 K.2;rcases f5 N h5.1 e5.1 I.2 P.2 (by have:=(e3.trans (e4.trans e5)).2.1;omega) (by have:=e5.2.1;omega) with ⟨e6,l6,hj,hl⟩;set v1:=i6 N h5.1 I.2 P.2;rcases o8 N v1.1 e6.1 h5.2 v1.2 (by have:=e6.2.1;omega) hj with ⟨e7,l7,u1,hq⟩;set f:=D1 N v1.1 h5.2 v1.2;have hs:=qc.trans (e5.trans (e6.trans e7));rcases f5 N f.1 e7.1 L.2 P.2 (by have:=(e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))).2.1;omega) (by have:=(e5.trans (e6.trans e7)).2.1;omega) with ⟨e8,l8,hi,hh⟩;set h7:=i6 N f.1 L.2 P.2;rcases f5 N h7.1 e8.1 I.2 K.2 (by have:=(e3.trans (e4.trans (e5.trans (e6.trans (e7.trans e8))))).2.1;omega) (by have:=(e4.trans (e5.trans (e6.trans (e7.trans e8)))).2.1;omega) with ⟨e9,l9,hp,hm⟩;set v2:=i6 N h7.1 I.2 K.2;rcases o8 N v2.1 e9.1 h7.2 v2.2 (by have:=e9.2.1;omega) hp with ⟨s2,qd,r7,f1⟩;set n:=D1 N v2.1 h7.2 v2.2;have u:=hs.trans (e8.trans (e9.trans s2));rcases t8 N n.1 s2.1 n.2 y.2.1 y.1 r7 (by have:=u.2.1;omega) (by have:=u.2.1;omega) with ⟨C,hf,c2,hd⟩;set H:=z5 N n.1 n.2 y.2.1 y.1;rcases t8 N H.1 C.1 n.2 y.2.2 y.2.1 (by have:=C.2.1;omega) (by have:=(u.trans C).2.1;omega) (by have:=(u.trans C).2.1;omega) with ⟨z,qg,j0,hc⟩;set E:=z5 N H.1 n.2 y.2.2 y.2.1;rcases t8 N E.1 z.1 n.2 y.1 y.2.2 (by have:=(C.trans z).2.1;omega) (by have:=(u.trans (C.trans z)).2.1;omega) (by have:=(u.trans (C.trans z)).2.1;omega) with ⟨R,hk,b1,c0⟩;set D:=z5 N E.1 n.2 y.1 y.2.2;have Q:=u.trans (C.trans (z.trans R));have W:=e8.trans (e9.trans (s2.trans (C.trans (z.trans R))));rcases t8 N D.1 R.1 f.2 y.2.2 H.2 (by have:=W.2.1;omega) (by have:=Q.2.1;omega) (by have:=(z.trans R).2.1;omega) with ⟨g,hy,a2,c1⟩;set U:=z5 N D.1 f.2 y.2.2 H.2;rcases t8 N U.1 g.1 f.2 y.1 E.2 (by have:=(W.trans g).2.1;omega) (by have:=(Q.trans g).2.1;omega) (by have:=(R.trans g).2.1;omega) with ⟨T,ht,n1,j1⟩;set V:=z5 N U.1 f.2 y.1 E.2;rcases t8 N V.1 T.1 f.2 y.2.1 D.2 (by have:=(W.trans (g.trans T)).2.1;omega) (by have:=(Q.trans (g.trans T)).2.1;omega) (by have:=(g.trans T).2.1;omega) with ⟨r3,hg,i0,d0⟩;set h3:=z5 N V.1 f.2 y.2.1 D.2;have r9:=Q.trans (g.trans (T.trans r3));refine ⟨r9,?_,A.trans r9,by dsimp only;have:=(T.trans r3).2.1;omega,
   by dsimp only;have:=r3.2.1;omega,i0,
   λx q w d h0 h1 l0 r6=>?_⟩
  {unfold n3;have qt:L.1.length=v.length+11:=(by simpa[(M i).1] using l1);have qp:I.1.length=L.1.length+11:=(by simpa[(M i).1] using l2);have qq:K.1.length=I.1.length+11:=(by simpa[(j i).1] using l3);have qu:P.1.length=K.1.length+11:=(by simpa[(j i).1] using l4);have qy:h5.1.length=P.1.length+1:=l5;have qx:v1.1.length=h5.1.length+1:=l6;have qs:f.1.length=v1.1.length+1:=l7;have qr:h7.1.length=f.1.length+1:=l8;have qw:v2.1.length=h7.1.length+1:=l9;have qh:n.1.length=v2.1.length+1:=qd;have qo:H.1.length=n.1.length+4:=hf;have ql:E.1.length=H.1.length+4:=qg;have qi:D.1.length=E.1.length+4:=hk;have qn:U.1.length=D.1.length+4:=hy;have qm:V.1.length=U.1.length+4:=ht;have qj:h3.1.length=V.1.length+4:=hg;omega}
  {
 have h4:o v x w0=false:=(by rw[A.2.2 x d w0 s1,h0]);have r8:o v x w1=true:=(by rw[A.2.2 x d w1 hb,h1]);have w2:o L.1 x L.2=decide ((q i).val=1):=by rw[hr x d h4,a4 A d (M i).2,l0 i,r1.2.2 x h4 r8];rfl
 have w5:o I.1 x I.2=decide ((q i).val=2):=by
  rw[qa x d (by rw[e1.2.2 x d w0 (by have:=A.2.1;omega),h4]),
   a4 (A.trans e1) d (M i).2,l0 i,
   k1.2.2 x (by rw[e1.2.2 x d w0 (by have:=A.2.1;omega),h4])
    (by rw[e1.2.2 x d w1 (by have:=A.2.1;omega),r8])];rfl
 have v0:o K.1 x K.2=decide ((E8 (a8 q) w i).val=1):=by
  rw[hn x d (by rw[h2.2.2 x d w0 (by have:=A.2.1;omega),h4]),
   a4 (A.trans h2) d (j i).2,r6 i,
   k2.2.2 x (by rw[h2.2.2 x d w0 (by have:=A.2.1;omega),h4])
    (by rw[h2.2.2 x d w1 (by have:=A.2.1;omega),r8])];rfl
 have w4:o P.1 x P.2=decide ((E8 (a8 q) w i).val=2):=by
  rw[hw x d (by rw[X.2.2 x d w0 (by have:=A.2.1;omega),h4]),
   a4 (A.trans X) d (j i).2,r6 i,
   r2.2.2 x (by rw[X.2.2 x d w0 (by have:=A.2.1;omega),h4])
    (by rw[X.2.2 x d w1 (by have:=A.2.1;omega),r8])];rfl
 have r0:o f.1 x f.2=decide (w i*f0 q i=1):=by
  rw[hq x d,e6.2.2 x d h5.2 hu,hz x d,(e2.trans (e3.trans e4)).2.2 x d L.2 b2,w2,e4.2.2 x d K.2 i1,v0,hl x d,(e3.trans (e4.trans e5)).2.2 x d I.2 ha,w5,e5.2.2 x d P.2 f2,w4];generalize m0:q i=qv;generalize z2:w i=wv;have r4:E8 (a8 q) w i=if qv≠3 then ⟨wv.val,by omega⟩ else 3:=by unfold E8 a8;simp[m0,z2]
  have u0:f0 q i=if h:qv.val<3 then ⟨qv.val,h⟩ else 0:=by unfold f0;simp[m0]
  rw[r4,u0]
  fin_cases qv <;> fin_cases wv <;> simp
 have r5:o n.1 x n.2=decide (w i*f0 q i=2):=by
  rw[f1 x d,e9.2.2 x d h7.2 hi,hh x d,(e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))).2.2 x d L.2 b2,w2,(e5.trans (e6.trans e7)).2.2 x d P.2 f2,w4,hm x d,(e3.trans (e4.trans (e5.trans (e6.trans (e7.trans e8))))).2.2 x d I.2 ha,w5,(e4.trans (e5.trans (e6.trans (e7.trans e8)))).2.2 x d K.2 i1,v0];generalize m0:q i=qv;generalize z2:w i=wv;have r4:E8 (a8 q) w i=if qv≠3 then ⟨wv.val,by omega⟩ else 3:=by unfold E8 a8;simp[m0,z2]
  have u0:f0 q i=if h:qv.val<3 then ⟨qv.val,h⟩ else 0:=by unfold f0;simp[m0]
  rw[r4,u0]
  fin_cases qv <;> fin_cases wv <;> simp
 rcases b0 x q w d h0 h1 l0 r6 with ⟨h8,h9,h6⟩;have z0:o H.1 x H.2=if w i*f0 q i=2 then decide (s q w=1) else decide (s q w=0):=by rw[hd x d,r5,u.2.2 x d y.2.1 t0,u.2.2 x d y.1 u2,h9,h8];simp
 have a0:o E.1 x E.2=if w i*f0 q i=2 then decide (s q w=2) else decide (s q w=1):=by rw[hc x d,C.2.2 x d n.2 r7,r5,(u.trans C).2.2 x d y.2.2 z1,(u.trans C).2.2 x d y.2.1 t0,h6,h9];simp
 have y0:o D.1 x D.2=if w i*f0 q i=2 then decide (s q w=0) else decide (s q w=2):=by rw[c0 x d,(C.trans z).2.2 x d n.2 r7,r5,(u.trans (C.trans z)).2.2 x d y.1 u2,(u.trans (C.trans z)).2.2 x d y.2.2 z1,h8,h6];simp
 dsimp only[e];have ho:o h3.1 x U.2=decide (s q w+w i*f0 q i=0):=by rw[(T.trans r3).2.2 x d U.2 a2,c1 x d,W.2.2 x d f.2 u1,r0,Q.2.2 x d y.2.2 z1,h6,(z.trans R).2.2 x d H.2 c2,z0];generalize s q w=a;generalize w i*f0 q i=b;fin_cases a <;> fin_cases b <;> decide
 have qb:o h3.1 x V.2=decide (s q w+w i*f0 q i=1):=by rw[r3.2.2 x d V.2 n1,j1 x d,(W.trans g).2.2 x d f.2 u1,r0,(Q.trans g).2.2 x d y.1 u2,h8,(R.trans g).2.2 x d E.2 j0,a0];generalize s q w=a;generalize w i*f0 q i=b;fin_cases a <;> fin_cases b <;> decide
 have qf:o h3.1 x h3.2=decide (s q w+w i*f0 q i=2):=by rw[d0 x d,(W.trans (g.trans T)).2.2 x d f.2 u1,r0,(Q.trans (g.trans T)).2.2 x d y.2.1 t0,h9,(g.trans T).2.2 x d D.2 b1,y0];generalize s q w=a;generalize w i*f0 q i=b;fin_cases a <;> fin_cases b <;> decide
 exact ⟨ho,qb,qf⟩}
 have Y:=m2 N (H8 N w0 w1 qW B) e a1 n3 s0
  (Ow k) gs (w1,w0,w0) (λ_ _=>0) hv
  ⟨a9.refl hv,hb,s1,s1,λx q w _ h0 h1 _ _=>by simp[h0,h1]⟩
 have e0:∀q w,(Ow k).foldl e (λ_ _=>0) q w=o1 w (f0 q):=by
  intro q w;have i2:∀(l:G (F k)) (w3:S),l.foldl e w3 q w=w3 q w+(l.map (λi=>w i*f0 q i)).sum:=by
   intro l
   induction l with
   | nil=>intro w3;simp
   | cons i qk ih=>
    intro w3;simp only[Y6,Ab,Mn];rw[ih];dsimp[e];rw[Ga]
  rw[i2,Gh];unfold o1;rw[<-Kv]
 refine ⟨Y.1,by simpa[A6] using Y.2.1,Y.2.2.2.1,
  λx q w d h0 h1 l0 r6=>?_⟩
 have j2:=(Y.2.2.2.2.2.2 x q w d h0 h1 l0 r6).1;rwa[e0 q w] at j2
def c4 (m r:Nat):Nat:=m+2*r+8
def f4 (m r:Nat):Nat:=
 let b:=c4 m r
 3^r*(r+1+(r+1)+16*b+4*b)+11*b*3^r+16*b+(m+1)*(4*b)
def t3 (N m r:Nat)(w0 w1:Nat)(u:G Z)(n:F (r+1)->Nat)(j:F (3^r)->G Nat)(s:F (3^r)):G Z × G Nat:=
 let k:=c4 m r
 let b:=k4 [] (λgs1 (eC:F (3^r))=>
  let f:=z3 N r w0 gs1 n eC.val;let e:=s6 N r w0 f.1 n s.val eC.val;let d:=j eC++Ox (k-(m+1)) w0
  let i:=t1 N w0 w1 e.1 e.2 d
  g3 N f.2 i.1 i.2 (Ox k w0)) u
 let g:=A8 N b.1 w0 k ((Ow (3^r)).map b.2)
 let h:=x5 N g.1 w0 w1 g.2
 c6 (λgs2 acc z=>
  g3 N (h.2.getD (z+1) w0) gs2 (b3 w0 w1 k z) acc)
  h.1 (Ox k w0) (List.range (m+1))
def g2 (k m r:Nat):Nat:=
 let b:=c4 m r
 3^r*(f4 m r+11*b+12*b+k*n3+16*b)+
  11*b*3^r+16*b+b*(28*(b+1)+13)
def G1 (N k m r:Nat)(w0 w1:Nat)(x:G Z)(y:F k->G Nat)(n:F (3^r)->F k->G Nat)(v:F (r+1)->Nat)(s:F (3^r)->G Nat):G Z × G Nat:=
 let w:=c4 m r
 let b:=k4 [] (λgs1 (eXi:F (3^r))=>
  let j:=t3 N m r w0 w1 gs1 v s eXi;let u:=t2 w0 j.2;let e:=m6 N j.1 j.2 u w0;let d:=o3 N e.1 w1 e.2 (b3 w0 w1 w m)
  let i:=A6 N k w0 w1 d.1 y (n eXi)
  t1 N w0 w1 i.1 i.2 d.2) x
 let f:=A8 N b.1 w0 w ((Ow (3^r)).map b.2);let g:=x5 N f.1 w0 w1 f.2
 let h:=z4 N g.1 w0 w1 g.2 (b3 w0 w1 w (2*3^r))
 (h.1,h.2.1)
lemma v4 (r:Nat):3^r<=2^(2*r):=by rw[Gn];exact Z7 (by decide) r
lemma L1 (N m r:Nat)(w0 w1:Nat)(Q:G Z)(hv:d4 N Q)(X:w0<N+Q.length)(r2:w1<N+Q.length)(D:F (r+1)->Nat)(h4:∀t,D t<N+Q.length)(L:F (3^r)->G Nat)(Y:∀e,a5 N Q (m+1) (L e))(H:F (3^r)):
 let res:=t3 N m r w0 w1 Q D L H
 a9 N Q res.1/\res.1.length<=Q.length+f4 m r/\
 a5 N res.1 (c4 m r) res.2/\
 ∀{k:Nat} (x:G J) (q:F k->F 4) (ans:F (3^r)->Nat),
  x.length=N->o Q x w0=false->o Q x w1=true->
  (a8 q).card<=r->
  (∀t:F (r+1),o Q x (D t)=decide (min (a8 q).card r=t.val))->
  (∀e,a3 ((L e).map (o Q x))=ans e/\ans e<=2^m)->
  a3 (res.2.map (o res.1 x))=f3 m r q ans H:=by
 dsimp only[t3];set y:=c4 m r;have z0:m+1<=y:=by dsimp[y,c4];omega
 have d:=p9 N []
  (λM (n:F (3^r))=>
   let A:=z3 N r w0 M D n.val;let u:=s6 N r w0 A.1 D H.val n.val;let j:=L n++Ox (y-(m+1)) w0
   let I:=t1 N w0 w1 u.1 u.2 j
   g3 N A.2 I.1 I.2 (Ox y w0))
  (λM n ws=>a5 N M y ws/\∀{k:Nat} (x:G J) (q:F k->F 4) (ans:F (3^r)->Nat),x.length=N->o Q x w0=false->o Q x w1=true->(a8 q).card<=r->(∀t:F (r+1),o Q x (D t)=decide (min (a8 q).card r=t.val))->(∀e,a3 ((L e).map (o Q x))=ans e/\ans e<=2^m)->a3 (ws.map (o M x))=b5 y (if n.val<3^(a8 q).card then (ans n:Int)*n4 (m4 (a8 q).card H.val n.val) else 0))
  (r+1+(r+1)+16*y+4*y)
  (λgsA gsB n ws he ⟨r9,a0⟩=>⟨r9.m he,λx q ans E h0 h1 hc ho ha=>by
   rw[a4 he E r9.2,a0 x q ans E h0 h1 hc ho ha]⟩)
  Q hv
  (λM n R=>by
   rcases O8 N r w0 M R.1 (by have:=R.2.1;omega) D
    (λt=>by have:=R.2.1;have:=h4 t;omega) n.val with ⟨eA,lA,wA,b0⟩
   set A:=z3 N r w0 M D n.val;rcases L2 N r w0 A.1 eA.1 (by have:=(R.trans eA).2.1;omega) D
    (λt=>by have:=(R.trans eA).2.1;have:=h4 t;omega) H.val n.val with
    ⟨eD,lD,wD,a2⟩
   set u:=s6 N r w0 A.1 D H.val n.val;have y0:=eA.trans eD;have g:=R.trans y0;set j:=L n++Ox (y-(m+1)) w0;have l2:a5 N u.1 y j:=
    ⟨by simp[j,(Y n).1];omega,λw hw=>by
     simp only[j,Cc,Z3] at hw;rcases hw with hw|⟨_,rfl⟩
     {have:=g.2.1;have:=(Y n).2 w hw;omega}
     . have:=g.2.1;omega⟩
   rcases J2 N w0 w1 u.1 eD.1 (by have:=g.2.1;omega)
    (by have:=g.2.1;omega) u.2 wD j l2 with ⟨eM,lM,l1,z1⟩
   set I:=t1 N w0 w1 u.1 u.2 j;have e7:∀w∈Ox y w0,w<N+I.1.length:=λw hw=>by simp only[Z3] at hw;have:=(g.trans eM).2.1;omega
   rcases g4 N A.2 I.2 (Ox y w0) (by simp[l1.1]) I.1 eM.1
    (by have:=(eD.trans eM).2.1;omega) l1.2 e7 with ⟨l4,r0,h7,w5,e9⟩
   refine ⟨y0.trans (eM.trans l4),by rw[r0,l1.1];omega,⟨by rw[h7,l1.1],w5⟩,
    λx q ans E h0 h1 W w3 P=>?_⟩
   have s0:o M x w0=false:=(by rw[R.2.2 x E w0 X,h0]);have u0:o A.1 x w0=false:=(by rw[(R.trans eA).2.2 x E w0 X,h0]);have l5:o u.1 x w0=false:=(by rw[g.2.2 x E w0 X,h0]);have r7:o u.1 x w1=true:=(by rw[g.2.2 x E w1 r2,h1]);have l7:∀t,o M x (D t)=decide (min (a8 q).card r=t.val):=λt=>by rw[R.2.2 x E (D t) (h4 t),w3 t]
   have l8:∀t,o A.1 x (D t)=decide (min (a8 q).card r=t.val):=λt=>by rw[(R.trans eA).2.2 x E (D t) (h4 t),w3 t]
   have v2:o I.1 x A.2=decide (n.val<3^(a8 q).card):=(by rw[(eD.trans eM).2.2 x E A.2 wA,b0 x (a8 q).card E s0 W l7]);rw[e9 x E,v2];by_cases h5:n.val<3^(a8 q).card
   {
 simp only[h5,Gv,↓reduceIte];have v1:a3 (j.map (o u.1 x))=b5 y (ans n:Int):=by
  simp only[j,Bz,Z0,l5,v7];rw[a4 g E (Y n).2,(P n).1,m7];have t0:ans n<2^y:=by have k2:=(P n).2;have r8:2^m<2^y:=Ae (by omega) (by dsimp[y,c4];omega);omega
  exact (X8 t0).symm
 have w4:o u.1 x u.2=decide (m4 (a8 q).card H.val n.val=0):=a2 x (a8 q).card E u0 W l8;rw[z1 x (ans n:Int) (m4 (a8 q).card H.val n.val) E l5 r7 w4 v1,
  Fx]}
   . simp only[h5,Gw,X9,↓reduceIte];rw[Z0,(g.trans eM).2.2 x E w0 X,h0,b8];simp[b5])
 set s:=k4 [] (λM (n:F (3^r))=>
  let A:=z3 N r w0 M D n.val;let u:=s6 N r w0 A.1 D H.val n.val;let j:=L n++Ox (y-(m+1)) w0
  let I:=t1 N w0 w1 u.1 u.2 j
  g3 N A.2 I.1 I.2 (Ox y w0)) Q
 have v0:∀v∈(Ow (3^r)).map s.2,v.length=y/\∀w∈v,w<N+s.1.length:=by intro v hv;rcases Ca.mp hv with ⟨n,_,rfl⟩;exact (d.2.2 n).1
 rcases z8 N s.1 d.1.1 (w0:=w0) (by have:=d.1.2.1;omega)
  y ((Ow (3^r)).map s.2) v0 with ⟨V,s2,B,r1,_⟩
 set K:=A8 N s.1 w0 y ((Ow (3^r)).map s.2);rcases B8 N K.1 V.1 (w0:=w0) (w1:=w1) (by have:=(d.1.trans V).2.1;omega)
  (by have:=(d.1.trans V).2.1;omega) K.2 (by rw[B];dsimp[y,c4];omega) r1 with
  ⟨e4,u1,h2,e1,l9⟩
 set b:=x5 N K.1 w0 w1 K.2;have U:=d.1.trans (V.trans e4);have C:=m2 (S:=Nat->Nat) N
  (λT h6 z=>g3 N (b.2.getD (z+1) w0) T (b3 w0 w1 y z) h6)
  (λf z=>λval=>if val.testBit (z+1) then z else f val)
  (λT h6 f=>a9 N b.1 T/\a5 N T y h6/\∀(x:G J),x.length=N->o Q x w0=false->o Q x w1=true->a3 (h6.map (o T x))=f (a3 (b.2.map (o b.1 x))))
  (4*y)
  (λT h6 f z z2 ⟨l3,h9,s1⟩=>by
   have g:=U.trans l3;have k1:=b6 N T (w0:=w0) (w1:=w1) (by have:=g.2.1;omega) (by have:=g.2.1;omega) y z;have r4:b.2.getD (z+1) w0<N+T.length:=k5 (λw hw=>by have:=e1 w hw;have:=l3.2.1;omega) (by have:=g.2.1;omega);rcases g4 N (b.2.getD (z+1) w0) (b3 w0 w1 y z) h6 (by rw[k1.1,h9.1])
    T z2 r4 k1.2.1 h9.2 with ⟨l4,r0,h7,w5,e9⟩
   refine ⟨l4,by rw[r0,k1.1],l3.trans l4,⟨by rw[h7,k1.1],w5⟩,λx E h0 h1=>?_⟩
   rw[e9 x E];have e0:o T x (b.2.getD (z+1) w0)=(a3 (b.2.map (o b.1 x))).testBit (z+1):=by
    rw[l3.2.2 x E _ (k5 e1 (by have:=U.2.1;omega))];by_cases u2:z+1<y
    {
 have e6:z+1<b.2.length:=by rw[h2,B];exact u2
 have hg:b.2.getD (z+1) w0=b.2[z+1]'e6:=(by simp[Y4,e6]);rw[hg];have a1:=f6 (bs:=b.2.map (o b.1 x)) (i:=z+1) (by simp[e6]);simpa using a1.symm}
    {
 have l0:b.2.length<=z+1:=by rw[h2,B];omega
 have hg:b.2.getD (z+1) w0=w0:=by simp[Y4,List.getElem?_eq_none l0]
 rw[hg,U.2.2 x E w0 X,h0]
 symm
 have h5:=k3 (b.2.map (o b.1 x));rw[Af] at h5;exact Ni (Ft h5 (Y1 (by omega) l0))}
   rw[e0];by_cases hb:(a3 (b.2.map (o b.1 x))).testBit (z+1)=true
   {
 simp only[hb,↓reduceIte];rw[k1.2.2 x (by rw[g.2.2 x E w0 X,h0]) (by rw[g.2.2 x E w1 r2,h1])];have m0:z<2^y:=by
  by_cases u2:z+1<y;{exact Hj (by omega) (Y2)}
  {
 exfalso;have l0:b.2.length<=z+1:=by rw[h2,B];omega
 have h5:=k3 (b.2.map (o b.1 x));rw[Af] at h5;have hf:=Ni (Ft h5 (Y1 (by omega) l0));rw[hf] at hb;exact Jx hb}
 exact X8 m0}
   . simp only[hb,↓reduceIte];exact s1 x E h0 h1)
  (List.range (m+1)) b.1 (Ox y w0) (λ_=>0) e4.1
  ⟨a9.refl e4.1,⟨by simp,λw hw=>by simp at hw;have:=U.2.1;omega⟩,
   λx E h0 _=>by rw[Z0,U.2.2 x E w0 X,h0,b8]⟩
 refine ⟨U.trans C.1,?_,C.2.2.2.1,λx q ans E h0 h1 W w3 P=>?_⟩;{dsimp only[f4];have c2:s.1.length<=Q.length+3^r*(r+1+(r+1)+16*y+4*y):=d.2.1;have c1:K.1.length=s.1.length+11*y*3^r:=(by simpa using s2);have c0:b.1.length=K.1.length+16*y:=(by simpa[B] using u1);have b1:=C.2.1;simp only[List.length_range] at b1;change _<=Q.length+(3^r*(r+1+(r+1)+16*y+4*y)+11*y*3^r+16*y+(m+1)*(4*y));omega}
 . rw[C.2.2.2.2 x E h0 h1];set S:Int:=∑n:F (3^r),
    if n.val<3^(a8 q).card then
     (ans n:Int)*n4 (m4 (a8 q).card H.val n.val)
    else 0
   have r5:|S| < (2^(y-1):Int):=by
    have r3:∀n:F (3^r),
     |(if n.val<3^(a8 q).card then (ans n:Int)*n4 (m4 (a8 q).card H.val n.val) else 0)|<=
     ((2^(m+1):Nat):Int):=by
     intro n;split_ifs
     {
 rw[Gr];have k2:|(ans n:Int)|<=((2^m:Nat):Int):=by rw[Gp (Jy _)];exact_mod_cast (P n).2
 have r8:|n4 (m4 (a8 q).card H.val n.val)|<=2:=by
  have:=I8 (m4 (a8 q).card H.val n.val);have h3:(n4 (m4 (a8 q).card H.val n.val)).natAbs<=2:=by rw[this];split_ifs <;> omega
  rw[Fb];exact_mod_cast h3
 calc |(ans n:Int)| *|n4 _|<=((2^m:Nat):Int)*2:=
       Ii k2 r8 (Gu _) (Jy _)
  _=((2^(m+1):Nat):Int):=by push_cast;rw[Gk]}
     {simp}
    have e5:|S|<=(3^r:Int)*((2^(m+1):Nat):Int):=by
     calc |S|<=∑n:F (3^r),|(if n.val<3^(a8 q).card then (ans n:Int)*n4 (m4 (a8 q).card H.val n.val) else 0)|:=
           Ac _ _
      _<=∑_eC:F (3^r),((2^(m+1):Nat):Int):=Z5 (λn _=>r3 n)
      _=(3^r:Int)*((2^(m+1):Nat):Int):=by simp
    have r6:(3^r:Nat)*2^(m+1)<2^(y-1):=by
     have k2:=v4 r
     calc 3^r*2^(m+1)<=2^(2*r)*2^(m+1):=Y5 _ k2
      _=2^(2*r+(m+1)):=(Gm 2 _ _).symm
      _<2^(y-1):=Ae (by omega) (by dsimp[y,c4];omega)
    have l6:(3^r:Int)*((2^(m+1):Nat):Int)<(2^(y-1):Int):=(by exact_mod_cast r6);exact Fu e5 l6
   have e3:a3 (K.2.map (o K.1 x))=b5 y S:=by
    let zs:G Int:=(Ow (3^r)).map (λn=>
     if n.val<3^(a8 q).card then (ans n:Int)*n4 (m4 (a8 q).card H.val n.val) else 0)
    have e8:zs.sum=S:=by dsimp[zs,S];rw[<-Kv]
    rw[<-e8];exact v3 N s.1 d.1.1 (w0:=w0) (by have:=d.1.2.1;omega)
     y ((Ow (3^r)).map s.2) zs (by simp[zs]) v0
     x E (by rw[d.1.2.2 x E w0 X,h0]) (λi hi=>by
      simp only[Af,Z9] at hi;simp only[Ch,Ci,zs];exact (d.2.2 ⟨i,hi⟩).2 x q ans E h0 h1 W w3 P)
   have e2:a3 (b.2.map (o b.1 x))=S.natAbs:=by
    have h:=l9 x S E (by rw[(d.1.trans V).2.2 x E w0 X,h0])
     (by rw[(d.1.trans V).2.2 x E w1 r2,h1])
     (by rw[B];exact r5) (by rw[B];exact e3)
    exact h
   rw[e2];have h8:∀(l:G Nat) (w2:Nat->Nat) (v:Nat),(l.foldl (λf z=>λval=>if val.testBit (z+1) then z else f val) w2) v=l.foldl (λh6 z=>if v.testBit (z+1) then z else h6) (w2 v):=by
    intro l
    induction l with
    | nil=>intro w2 v;rfl
    | cons z b2 ih=>intro w2 v;simp only[Y6];exact ih _ v
   exact h8 (List.range (m+1)) (λ_=>0) S.natAbs
lemma E2 (N k m r:Nat)(w0 w1:Nat)(M:G Z)(hv:d4 N M)(S:w0<N+M.length)(h5:w1<N+M.length)(qW:F k->G Nat)(r0:∀i,a5 N M 2 (qW i))(D:F (3^r)->F k->G Nat)(w3:∀e i,a5 N M 2 (D e i))(h4:F (r+1)->Nat)(l2:∀t,h4 t<N+M.length)(P:F (3^r)->G Nat)(h9:∀e,a5 N M (m+1) (P e)):
 let res:=G1 N k m r w0 w1 M qW D h4 P
 a9 N M res.1/\res.1.length<=M.length+g2 k m r/\
 a5 N res.1 (c4 m r) res.2/\
 ∀(x:G J) (q:F k->F 4) (ans:F (3^r)->Nat),
  x.length=N->o M x w0=false->o M x w1=true->
  (a8 q).card<=r->
  (∀i,a3 ((qW i).map (o M x))=(q i).val)->
  (∀e i,a3 ((D e i).map (o M x))=(c3 r q e.val i).val)->
  (∀t:F (r+1),o M x (h4 t)=decide (min (a8 q).card r=t.val))->
  (∀e,a3 ((P e).map (o M x))=ans e/\ans e<=2^m)->
  a3 (res.2.map (o res.1 x))=F7 m r q ans:=by
 dsimp only[G1];set j:=c4 m r;have c2:1<=j:=by dsimp[j,c4];omega
 have d:=p9 N []
  (λR (b:F (3^r))=>
   let A:=t3 N m r w0 w1 R h4 P b;let e8:=t2 w0 A.2;let s:=m6 N A.1 A.2 e8 w0;let u:=o3 N s.1 w1 s.2 (b3 w0 w1 j m)
   let h:=A6 N k w0 w1 u.1 qW (D b)
   t1 N w0 w1 h.1 h.2 u.2)
  (λR b ws=>a5 N R j ws/\∀(x:G J) (q:F k->F 4) (ans:F (3^r)->Nat),x.length=N->o M x w0=false->o M x w1=true->(a8 q).card<=r->(∀i,a3 ((qW i).map (o M x))=(q i).val)->(∀e i,a3 ((D e i).map (o M x))=(c3 r q e.val i).val)->(∀t:F (r+1),o M x (h4 t)=decide (min (a8 q).card r=t.val))->(∀e,a3 ((P e).map (o M x))=ans e/\ans e<=2^m)->a3 (ws.map (o R x))=b5 j (n4 (o1 (c9 q b.val) (f0 q))*(3*(f3 m r q ans b:Int)-(m:Int))))
  (f4 m r+11*j+12*j+k*n3+16*j)
  (λgsA gsB b ws he ⟨c1,i2⟩=>⟨c1.m he,λx q ans B h0 h1 hc hq j2 ho ha=>by
   rw[a4 he B c1.2,i2 x q ans B h0 h1 hc hq j2 ho ha]⟩)
  M hv
  (λR b f=>by
   rcases L1 N m r w0 w1 R f.1 (by have:=f.2.1;omega)
    (by have:=f.2.1;omega) h4 (λt=>by have:=f.2.1;have:=l2 t;omega)
    P (λe=>(h9 e).m f) b with ⟨w4,hf,L,z0⟩
   set A:=t3 N m r w0 w1 R h4 P b;have r8:=K1 N A.1 (w0:=w0) (by have:=(f.trans w4).2.1;omega) A.2 L.2;rcases p2 N A.2 (t2 w0 A.2) (by rw[r8.1]) A.1 w0 w4.1 L.2 r8.2.1
    (by have:=(f.trans w4).2.1;omega) with ⟨e3,l3,w2,j0,j1⟩
   set s:=m6 N A.1 A.2 (t2 w0 A.2) w0;have h6:=w4.trans e3;have e0:=b6 N s.1 (w0:=w0) (w1:=w1) (by have:=(f.trans h6).2.1;omega)
    (by have:=(f.trans h6).2.1;omega) j m
   rcases n5 N s.1 e3.1 (w1:=w1) (by have:=(f.trans h6).2.1;omega)
    s.2 (b3 w0 w1 j m) (by rw[w2,L.1,e0.1]) j0 e0.2.1 with
    ⟨m0,b1,l8,e7,r4⟩
   set u:=o3 N s.1 w1 s.2 (b3 w0 w1 j m);have Y:=h6.trans m0;rcases Q6 N k w0 w1 u.1 m0.1 (by have:=(f.trans Y).2.1;omega)
    (by have:=(f.trans Y).2.1;omega) qW (D b)
    (λi=>(r0 i).m (f.trans Y)) (λi=>(w3 b i).m (f.trans Y)) with
    ⟨h8,z1,i0,y0⟩
   set h:=A6 N k w0 w1 u.1 qW (D b);have e1:=Y.trans h8;rcases J2 N w0 w1 h.1 h8.1 (by have:=(f.trans e1).2.1;omega)
    (by have:=(f.trans e1).2.1;omega) h.2 i0 u.2
    ⟨by rw[l8,w2,L.1],λw hw=>by have:=e7 w hw;have:=h8.2.1;omega⟩ with
    ⟨b0,d0,r9,s0⟩
   refine ⟨e1.trans b0,?_,r9,λx q ans B h0 h1 W r6 h7 l4 V=>?_⟩;{dsimp only;have i1:s.1.length=A.1.length+11*j:=(by rw[l3,L.1]);have hd:u.1.length=s.1.length+12*j:=(by rw[b1,w2,L.1]);have hk:h.1.length<=u.1.length+k*n3:=z1;have hh:(t1 N w0 w1 h.1 h.2 u.2).1.length<=h.1.length+16*j:=d0;change (t1 N w0 w1 h.1 h.2 u.2).1.length<=_;omega}
   have z2:o R x w0=false:=(by rw[f.2.2 x B w0 S,h0]);have a0:o R x w1=true:=(by rw[f.2.2 x B w1 h5,h1]);have l6:a3 (A.2.map (o A.1 x))=f3 m r q ans b:=z0 x q ans B z2 a0 W
    (λt=>by rw[f.2.2 x B _ (l2 t),l4 t])
    (λe=>⟨by rw[a4 f B (h9 e).2,(V e).1],(V e).2⟩)
   have l9:f3 m r q ans b<=m:=by
    unfold f3;have K:∀(n C:Nat) (v:Nat),C<=m->n<=m+1->(List.range n).foldl (λs1 z=>if v.testBit (z+1) then z else s1) C<=m:=by
     intro n
     induction n with
     | zero=>intro C _ H _;exact H
     | succ n ih=>
      intro C v H hn;rw[Lm,Ck,Y6,Cj];split_ifs;{omega};{exact ih C v H (by omega)}
    exact K (m+1) 0 _ (Nb m) Hi
   have l7:3*f3 m r q ans b<2^j:=by
    have e4:3*m+1<2^(m+3):=by
     have:m<2^m:=Y2;have:2^(m+3)=8*2^m:=by rw[Gm];ring
     omega
    have v1:2^(m+3)<=2^j:=Y1 (by omega) (by dsimp[j,c4];omega);omega
   have e5:a3 (s.2.map (o s.1 x))=3*f3 m r q ans b:=by
    rw[j1 x B,(f.trans w4).2.2 x B w0 S,h0,r8.2.2 x (by rw[(f.trans w4).2.2 x B w0 S,h0]),
     l6,L.1]
    have r2:2*f3 m r q ans b<2^j:=(by omega);rw[X8 r2];simp only[p5,X9,↓reduceIte,Z6];have c0:f3 m r q ans b+2*f3 m r q ans b=3*f3 m r q ans b:=(by ring);rw[c0,X8 l7]
   have u1:m<2^j:=by have:m<2^m:=Y2;have:2^m<=2^j:=Y1 (by omega) (by dsimp[j,c4];omega);omega
   have k1:a3 (u.2.map (o h.1 x))=b5 j (3*(f3 m r q ans b:Int)-(m:Int)):=by
    rw[a4 h8 B e7,r4 x B (by rw[(f.trans h6).2.2 x B w1 h5,h1]),
     e5,e0.2.2 x (by rw[(f.trans h6).2.2 x B w0 S,h0])
      (by rw[(f.trans h6).2.2 x B w1 h5,h1]),X8 u1,w2,L.1]
    push_cast;rfl
   have w5:o h.1 x h.2=decide (o1 (c9 q b.val) (f0 q)=0):=
    y0 x q (c9 q b.val) B (by rw[(f.trans Y).2.2 x B w0 S,h0])
     (by rw[(f.trans Y).2.2 x B w1 h5,h1])
     (λi=>by rw[a4 (f.trans Y) B (r0 i).2,r6 i])
     (λi=>by
      rw[a4 (f.trans Y) B (w3 b i).2,h7 b i,
       E3 r q W b.val])
   exact s0 x (3*(f3 m r q ans b:Int)-(m:Int))
    (o1 (c9 q b.val) (f0 q)) B
    (by rw[(f.trans e1).2.2 x B w0 S,h0]) (by rw[(f.trans e1).2.2 x B w1 h5,h1])
    w5 k1)
 set g:=k4 [] (λR (b:F (3^r))=>
  let A:=t3 N m r w0 w1 R h4 P b;let e8:=t2 w0 A.2;let s:=m6 N A.1 A.2 e8 w0;let u:=o3 N s.1 w1 s.2 (b3 w0 w1 j m)
  let h:=A6 N k w0 w1 u.1 qW (D b)
  t1 N w0 w1 h.1 h.2 u.2) M
 have e2:∀v∈(Ow (3^r)).map g.2,v.length=j/\∀w∈v,w<N+g.1.length:=by intro v hv;rcases Ca.mp hv with ⟨b,_,rfl⟩;exact (d.2.2 b).1
 rcases z8 N g.1 d.1.1 (w0:=w0) (by have:=d.1.2.1;omega)
  j ((Ow (3^r)).map g.2) e2 with ⟨U,a2,y,u0,_⟩
 set Q:=A8 N g.1 w0 j ((Ow (3^r)).map g.2);rcases B8 N Q.1 U.1 (w0:=w0) (w1:=w1) (by have:=(d.1.trans U).2.1;omega)
  (by have:=(d.1.trans U).2.1;omega) Q.2 (by rw[y];omega) u0 with
  ⟨r1,f2,X,t0,s2⟩
 set E:=x5 N Q.1 w0 w1 Q.2;have I:=d.1.trans (U.trans r1);have e6:=b6 N E.1 (w0:=w0) (w1:=w1) (by have:=I.2.1;omega)
  (by have:=I.2.1;omega) j (2*3^r)
 rcases D9 N E.1 r1.1 (w0:=w0) (w1:=w1) (by have:=I.2.1;omega)
  (by have:=I.2.1;omega) E.2 (b3 w0 w1 j (2*3^r)) (by rw[X,y,e6.1])
  t0 e6.2.1 with ⟨b2,a1,l5,_,u2,_,r5⟩
 refine ⟨I.trans b2,?_,⟨by rw[l5,X,y],u2⟩,
  λx q ans B h0 h1 W r6 h7 l4 V=>?_⟩
 {dsimp only[g2];have hj:g.1.length<=M.length+3^r*(f4 m r+11*j+12*j+k*n3+16*j):=d.2.1;have hg:Q.1.length=g.1.length+11*j*3^r:=(by simpa using a2);have hb:E.1.length=Q.1.length+16*j:=(by simpa[y] using f2);have hl:(z4 N E.1 w0 w1 E.2 (b3 w0 w1 j (2*3^r))).1.length=E.1.length+j*(28*(j+1)+13):=(by simpa[X,y] using a1);change _<=M.length+(3^r*(f4 m r+11*j+12*j+k*n3+16*j)+11*j*3^r+16*j+j*(28*(j+1)+13));omega}
 . set T:Int:=∑b:F (3^r),
    n4 (o1 (c9 q b.val) (f0 q))*(3*(f3 m r q ans b:Int)-(m:Int))
   have r3:|T| < (2^(j-1):Int):=by
    have r7:∀b:F (3^r),
     |n4 (o1 (c9 q b.val) (f0 q))*(3*(f3 m r q ans b:Int)-(m:Int))|<=
     ((6*m+2:Nat):Int):=by
     intro b;have l9:f3 m r q ans b<=m:=by
      unfold f3;have K:∀(n C:Nat) (v:Nat),C<=m->n<=m+1->(List.range n).foldl (λs1 z=>if v.testBit (z+1) then z else s1) C<=m:=by
       intro n
       induction n with
       | zero=>intro C _ H _;exact H
       | succ n ih=>
        intro C v H hn;rw[Lm,Ck,Y6,Cj];split_ifs <;> [omega;exact ih C v H (by omega)]
      exact K (m+1) 0 _ (Nb m) Hi
     rw[Gr];have e4:|n4 (o1 (c9 q b.val) (f0 q))|<=2:=by
      have:=I8 (o1 (c9 q b.val) (f0 q));have h3:(n4 (o1 (c9 q b.val) (f0 q))).natAbs<=2:=by rw[this];split_ifs <;> omega
      rw[Fb];exact_mod_cast h3
     have v1:|3*(f3 m r q ans b:Int)-(m:Int)|<=(3*m+1:Int):=by rw[Gq];constructor <;> omega
     have n1:=Ii e4 v1 (Gu _) (by omega);push_cast;linarith
    have l0:|T|<=(3^r:Int)*((6*m+2:Nat):Int):=by
     calc |T|<=∑b:F (3^r),|n4 (o1 (c9 q b.val) (f0 q))*
           (3*(f3 m r q ans b:Int)-(m:Int))|:=Ac _ _
      _<=∑_eXi:F (3^r),((6*m+2:Nat):Int):=Z5 (λb _=>r7 b)
      _=(3^r:Int)*((6*m+2:Nat):Int):=by simp
    have f1:3^r*(6*m+2)<2^(j-1):=by
     have e4:=v4 r;have v1:6*m+2<2^(m+4):=by
      have:m<2^m:=Y2;have:2^(m+4)=16*2^m:=by rw[Gm];ring
      omega
     calc 3^r*(6*m+2)<2^(2*r)*2^(m+4):=by have hp:0<2^(2*r):=(by positivity);exact Fu (Y5 _ e4) (Nj v1 hp)
      _=2^(2*r+(m+4)):=(Gm 2 _ _).symm
      _<=2^(j-1):=Y1 (by omega) (by dsimp[j,c4];omega)
    exact Fu l0 (by exact_mod_cast f1)
   have k2:a3 (Q.2.map (o Q.1 x))=b5 j T:=by
    let zs:G Int:=(Ow (3^r)).map (λb=>
     n4 (o1 (c9 q b.val) (f0 q))*(3*(f3 m r q ans b:Int)-(m:Int)))
    have l1:zs.sum=T:=by dsimp[zs,T];rw[<-Kv]
    rw[<-l1];exact v3 N g.1 d.1.1 (w0:=w0) (by have:=d.1.2.1;omega)
     j ((Ow (3^r)).map g.2) zs (by simp[zs]) e2
     x B (by rw[d.1.2.2 x B w0 S,h0]) (λi hi=>by
      simp only[Af,Z9] at hi;simp only[Ch,Ci,zs];exact (d.2.2 ⟨i,hi⟩).2 x q ans B h0 h1 W r6 h7 l4 V)
   have e9:a3 (E.2.map (o E.1 x))=T.natAbs:=
    s2 x T B (by rw[(d.1.trans U).2.2 x B w0 S,h0])
     (by rw[(d.1.trans U).2.2 x B w1 h5,h1])
     (by rw[y];exact r3) (by rw[y];exact k2)
   have v2:2*3^r<2^j:=by have e4:=v4 r;have v1:2*2^(2*r)=2^(2*r+1):=(by rw[Gl]);have i1:2^(2*r+1)<2^j:=Ae (by omega) (by dsimp[j,c4];omega);omega
   have h2:a3 ((b3 w0 w1 j (2*3^r)).map (o E.1 x))=2*3^r:=by
    rw[e6.2.2 x (by rw[I.2.2 x B w0 S,h0]) (by rw[I.2.2 x B w1 h5,h1]),
     X8 v2]
   have v0:=(r5 x B (by rw[I.2.2 x B w0 S,h0]) (by rw[I.2.2 x B w1 h5,h1])
    (by rw[h2];positivity)).1
   rw[v0,e9,h2];rfl
lemma g7 {N:Nat}{A:Mx (F N) (F N) O}(b:A.IsHermitian):A.transpose=A:=by ext i j;have h:=Hg (Hg b i) j;simpa[Matrix.conjTranspose] using h
lemma d7 {N:Nat}{A:Mx (F N) (F N) O}(h:A.transpose=A):A.IsHermitian:=by show A.conjTranspose=A;ext i j;have b:=Hg (Hg h i) j;simpa[Matrix.conjTranspose] using b
lemma O5 {N:Nat}(S A:Mx (F N) (F N) O)(v:F N->O):dotProduct v ((S.transpose*A*S).mulVec v)=dotProduct (S.mulVec v) (A.mulVec (S.mulVec v)):=by rw[Kw,<- Eg,<- Eg,Em,<- En,Matrix.transpose_transpose]
lemma M5 {N:Nat}(u v:F N->O):dotProduct v ((Matrix.of λi j=>u i*u j).mulVec v)=(dotProduct u v)^2:=by
 simp only[dotProduct,Matrix.mulVec,Es,sq];rw[As];refine X7 rfl (λi _=>?_)
 rw[Z1,Z1];exact X7 rfl (λj _=>by ring)
lemma g8 {N:Nat}{A:Mx (F N) (F N) O}(d:A.IsHermitian)(x y:F N->O):dotProduct x (A.mulVec y)=dotProduct y (A.mulVec x):=by
 have b:A.transpose=A:=g7 d
 calc dotProduct x (A.mulVec y)=dotProduct (A.vecMul x) y:=Em x A y
  _=dotProduct (A.transpose.mulVec x) y:=by rw[En]
  _=dotProduct (A.mulVec x) y:=by rw[b]
  _=dotProduct y (A.mulVec x):=Ia _ _
lemma D3 {N:Nat}{A B HA HB:Mx (F N) (F N) O}(D:A.IsHermitian)(H:B.IsHermitian)(u:HB.IsHermitian)(r:A*HA=1)(j:HB*B=1)(h:∀y,0<=dotProduct y (HB.mulVec y))(s:∀z,dotProduct z (B.mulVec z)<=dotProduct z (A.mulVec z)):∀w,dotProduct w (HA.mulVec w)<=dotProduct w (HB.mulVec w):=by
 intro w;set z:=HA.mulVec w;have C:A.mulVec z=w:=(by rw[Eg,r,Aj]);set d:=(A-B).mulVec z;have b:w=B.mulVec z+d:=by rw[<-C];funext i;simp[d,El]
 have k:HB.mulVec w=z+HB.mulVec d:=(by rw[b,Eh,Eg,j,Aj]);have g:dotProduct (B.mulVec z) z=dotProduct z (B.mulVec z):=Ia _ _;have e:dotProduct (B.mulVec z) (HB.mulVec d)=dotProduct z d:=(by rw[g8 u,Eg,j,Aj,Ia]);have f:dotProduct d z=dotProduct z d:=Ia _ _;have n:dotProduct w (HB.mulVec w)=dotProduct z (B.mulVec z)+2*dotProduct z d+dotProduct d (HB.mulVec d):=by
  rw[k];conv_lhs=>arg 1;rw[b]
  simp only[Hx,Hw,g,e,f];ring
 have v:dotProduct z d=dotProduct z (A.mulVec z)-dotProduct z (B.mulVec z):=(by simp[d,El,Ij]);have x:dotProduct w (HA.mulVec w)=dotProduct z (A.mulVec z):=by change dotProduct w z=dotProduct z (A.mulVec z);rw[<-C,Ia]
 rw[x,n,v];have E:=s z;have I:=h d;linarith
lemma o4 {N:Nat}{P:Mx (F N) (F N) O}(b:P.IsHermitian)(i:F N):dotProduct (⇑(b.eigenvectorBasis i)) (⇑(b.eigenvectorBasis i))=1:=by have d:=b.eigenvectorBasis.orthonormal.1 i;have e:inner O (b.eigenvectorBasis i) (b.eigenvectorBasis i)=(1:O):=(by rw[real_inner_self_eq_norm_sq,d,Jh]);rwa[EuclideanSpace.inner_eq_star_dotProduct,star_trivial,Ia] at e
lemma x4 {N:Nat}{P:Mx (F N) (F N) O}(d:P.IsHermitian)(v:F N->O):
 let U:Mx (F N) (F N) O:=d.eigenvectorUnitary.1
 let w:=U.transpose.mulVec v
 dotProduct v (P.mulVec v)=∑i:F N,d.eigenvalues i*(w i)^2/\
 dotProduct w w=dotProduct v v:=by
 set U:Mx (F N) (F N) O:=d.eigenvectorUnitary.1;set w:=U.transpose.mulVec v;have b:star U=U.transpose:=by ext i j;simp[Ot]
 have f:U*U.transpose=1:=by rw[<-b];exact Unitary.coe_mul_star_self d.eigenvectorUnitary
 have e:P=U*diagonal d.eigenvalues*U.transpose:=by have g:=d.spectral_theorem;rw[Unitary.conjStarAlgAut_apply] at g;simpa[U,b,Ou] using g
 constructor
 . calc dotProduct v (P.mulVec v)
    =dotProduct v ((U*diagonal d.eigenvalues*U.transpose).mulVec v):=by conv_lhs=>arg 2;rw[e]
    _=dotProduct v ((U*(diagonal d.eigenvalues*U.transpose)).mulVec v):=by rw[Kw]
    _=dotProduct (U.vecMul v) ((diagonal d.eigenvalues*U.transpose).mulVec v):=by rw[<-Eg,Em]
    _=dotProduct w ((diagonal d.eigenvalues).mulVec w):=by rw[<-En,<- Eg]
    _=∑i:F N,d.eigenvalues i*(w i)^2:=by simp only[dotProduct,Matrix.mulVec_diagonal];refine X7 rfl (λi _=>by ring)
 . calc dotProduct w w=dotProduct (U.transpose.mulVec v) (U.transpose.mulVec v):=rfl
    _=dotProduct (U.vecMul v) (U.transpose.mulVec v):=by rw[<-En]
    _=dotProduct v (U.mulVec (U.transpose.mulVec v)):=(Em v U _).symm
    _=dotProduct v ((U*U.transpose).mulVec v):=by rw[Eg]
    _=dotProduct v v:=by rw[f,Aj]
lemma d9 {N:Nat}{P H:Mx (F N) (F N) O}(e:P.IsHermitian)(S:H.IsHermitian)(V:P*H=1)(E:H*P=1)(f:∀y,0<=dotProduct y (H.mulVec y)){c b:F N->O}{d:O}(hd:0<d)(j:∀x,dotProduct (x-b) (x-b)<=d^2->dotProduct (x-c) (H.mulVec (x-c))<=1):(∀i,d^2<=e.eigenvalues i)/\(∀v,d^2*dotProduct v v<=dotProduct v (P.mulVec v))/\d^(2*N)<=P.det:=by
 have r:∀v:F N->O,dotProduct v v=1->d^2*dotProduct v (H.mulVec v)<=1:=by
  intro v Q;have K:=j (b+d•v) (by
   have n:b+d•v-b=d•v:=by ext i;simp
   rw[n,Hz,Hy,Q];ring_nf;exact Hi)
  have L:=j (b-d•v) (by
   have n:b-d•v-b=(-d)•v:=by ext i;simp
   rw[n,Hz,Hy,Q];ring_nf;exact Hi)
  set y:=b-c;have I:b+d•v-c=y+d•v:=by ext i;simp[y];ring
  have C:b-d•v-c=y-d•v:=by ext i;simp[y];ring
  rw[I] at K;rw[C] at L;have R:dotProduct (y+d•v) (H.mulVec (y+d•v))+dotProduct (y-d•v) (H.mulVec (y-d•v))=2*dotProduct y (H.mulVec y)+2*d^2*dotProduct v (H.mulVec v):=by simp only[Eh,Ei,Ej,Hx,Jd,Hw,Ij,Hz,Hy,g8 S v y];ring
  have U:=f y;linarith
 have g:∀i,d^2<=e.eigenvalues i:=by
  intro i;set v:F N->O:=⇑(e.eigenvectorBasis i);have w:dotProduct v v=1:=o4 e i;have D:P.mulVec v=(e.eigenvalues i)•v:=e.mulVec_eigenvectorBasis i;have M:(e.eigenvalues i)•(H.mulVec v)=v:=(by rw[<-Ej,<- D,Eg,E,Aj]);have k:e.eigenvalues i*dotProduct v (H.mulVec v)=1:=by have:=Hf (dotProduct v) M;rwa[Hy,Hc,w] at this
  have B:0<=dotProduct v (H.mulVec v):=f v;have A:0<dotProduct v (H.mulVec v):=by by_contra W;have T:dotProduct v (H.mulVec v)=0:=(by linarith);rw[T,Gf] at k;norm_num at k
  have X:=r v w;nlinarith
 have s:∀v,d^2*dotProduct v v<=dotProduct v (P.mulVec v):=by
  intro v;rcases x4 e v with ⟨K,L⟩;rw[K,<- L]
  calc d^2*dotProduct (e.eigenvectorUnitary.1.transpose.mulVec v)
        (e.eigenvectorUnitary.1.transpose.mulVec v)
   =∑i:F N,d^2*(e.eigenvectorUnitary.1.transpose.mulVec v i)^2:=by simp only[dotProduct,Z1];refine X7 rfl (λi _=>by ring)
   _<=∑i:F N,e.eigenvalues i*(e.eigenvectorUnitary.1.transpose.mulVec v i)^2:=Z5 (λi _=>Hp (g i) (Hs _))
 have z:d^(2*N)<=P.det:=by rw[e.det_eq_prod_eigenvalues];have u:d^(2*N)=∏_i:F N,d^2:=(by simp[Gn]);rw[u];exact Finset.prod_le_prod₀ (λ_ _=>Hs d) (λi _=>g i)
 exact ⟨g,s,z⟩
lemma N4 {N:Nat}{P Q:Mx (F N) (F N) O}(e:P.IsHermitian)(hQ:Q.IsHermitian)(d:∀i,0<e.eigenvalues i)(u:∀i,0<hQ.eigenvalues i){β:O}(hβ:0<β)(X:∀w,dotProduct w (Q.mulVec w)<=β*dotProduct w (P.mulVec w)):Q.det<=β^N*P.det:=by
 set U:Mx (F N) (F N) O:=e.eigenvectorUnitary.1;set D:Mx (F N) (F N) O:=diagonal (λi=>(sqrt (e.eigenvalues i))⁻¹);set S:Mx (F N) (F N) O:=U*D;set B:Mx (F N) (F N) O:=S.transpose*Q*S;have b:star U=U.transpose:=by ext i j;simp[Ot]
 have k:star U.transpose=U:=(by rw[<-b,star_star]);have I:U.transpose*P*U=diagonal e.eigenvalues:=by have h:=e.conjStarAlgAut_star_eigenvectorUnitary;rw[Unitary.conjStarAlgAut_apply] at h;simpa[U,b,k,Ou,Kw] using h
 have A:S.transpose*P*S=1:=by
  have h2:D.transpose=D:=Matrix.diagonal_transpose _
  calc S.transpose*P*S=D*(U.transpose*P*U)*D:=by simp only[S,Mk,h2,Kw]
   _=D*diagonal e.eigenvalues*D:=by rw[I]
   _=diagonal (λi=>(sqrt (e.eigenvalues i))⁻¹*e.eigenvalues i*(sqrt (e.eigenvalues i))⁻¹):=by simp[D,Matrix.diagonal_mul_diagonal]
   _=1:=by
        rw[<-Matrix.diagonal_one];congr 1;funext i
        have z:=d i;have h0:sqrt (e.eigenvalues i)^2=e.eigenvalues i:=Eu (Fv z);have Y:sqrt (e.eigenvalues i)≠0:=Hv (Ev.mpr z);field_simp [Y];exact h0.symm
 have s:B.IsHermitian:=by have V:Q.transpose=Q:=g7 hQ;exact d7 (by simp[B,Mk,V,Kw])
 have y:∀w,0<=dotProduct w (Q.mulVec w):=by intro w;rcases x4 hQ w with ⟨W,_⟩;rw[W];exact Bf (λi _=>Hq (Fv (u i)) (Hs _))
 have f:∀i,0<=s.eigenvalues i:=by intro i;set v:F N->O:=⇑(s.eigenvectorBasis i);have x:=o4 s i;have L:=s.mulVec_eigenvectorBasis i;have H:s.eigenvalues i=dotProduct v (B.mulVec v):=(by rw[L,Hy,Hc,x,Gc]);rw[H,O5 S Q v];exact y _
 have g:∀i,s.eigenvalues i<=β:=by
  intro i;set v:F N->O:=⇑(s.eigenvectorBasis i);have x:=o4 s i;have L:=s.mulVec_eigenvectorBasis i;have H:s.eigenvalues i=dotProduct (S.mulVec v) (Q.mulVec (S.mulVec v)):=(by rw[<-Gc (s.eigenvalues i),<- x,<- Hc,<- Hy,<- L,O5 S Q v]);have T:dotProduct (S.mulVec v) (P.mulVec (S.mulVec v))=1:=by rw[<-O5 S P v,A,Aj,x]
  rw[H];calc dotProduct (S.mulVec v) (Q.mulVec (S.mulVec v))
   <=β*dotProduct (S.mulVec v) (P.mulVec (S.mulVec v)):=X _
   _=β:=by rw[T,Gc]
 have n:B.det<=β^N:=by rw[s.det_eq_prod_eigenvalues];have R:β^N=∏_i:F N,β:=(by simp);rw[R];exact Finset.prod_le_prod₀ (λi _=>f i) (λi _=>g i)
 have K:B.det=S.det^2*Q.det:=by simp only[B,Nk,Li];ring
 have C:S.det^2*P.det=1:=by have h1:=Hf Matrix.det A;simp only[Nk,Li,Matrix.det_one] at h1;linarith
 have E:0<P.det:=by rw[e.det_eq_prod_eigenvalues];exact Nd (λi _=>d i)
 have r:0<S.det^2:=(by nlinarith);have M:S.det^2*Q.det<=S.det^2*(β^N*P.det):=by
  calc S.det^2*Q.det=B.det:=K.symm
   _<=β^N:=n
   _=β^N*(S.det^2*P.det):=by rw[C,Gc]
   _=S.det^2*(β^N*P.det):=by ring
 exact le_of_mul_le_mul_left M r
lemma J7 {N:Nat}(hN:2<=N){P H:Mx (F N) (F N) O}(hP:P.IsHermitian)(hH:H.IsHermitian)(e1:P*H=1)(w4:H*P=1)(f:∀y,0<=dotProduct y (H.mulVec y))(c a:F N->O)(hγ:0<dotProduct a (P.mulVec a)):
 let d:=P.mulVec a;let γ:=dotProduct a d;let nR:O:=(N:O);let c':=c-(1/((nR+1)*sqrt γ))•d;let P':=(nR^2/(nR^2-1))•(P-(2/((nR+1)*γ))•Matrix.of (λi j=>d i*d j))
 let H':=((nR^2-1)/nR^2)•(H+(2/((nR-1)*γ))•Matrix.of (λi j=>a i*a j))
 P'.IsHermitian/\H'.IsHermitian/\P'*H'=1/\H'*P'=1/\
 (∀y,0<=dotProduct y (H'.mulVec y))/\
 (∀x,dotProduct (x-c) (H.mulVec (x-c))<=1->dotProduct a (x-c)<=0->dotProduct (x-c') (H'.mulVec (x-c'))<=1)/\
 P'.det=(nR^2/(nR^2-1))^N*((nR-1)/(nR+1))*P.det/\
 (∀w,dotProduct w (P'.mulVec w)<=(nR^2/(nR^2-1))*dotProduct w (P.mulVec w)):=by
 dsimp only;set d:=P.mulVec a;set γ:=dotProduct a d;set nR:O:=(N:O);have e4:(2:O)<=nR:=by dsimp[nR];exact_mod_cast hN
 have R:nR-1≠0:=(by linarith);have e:nR+1≠0:=(by linarith);have W:nR^2-1≠0:=(by nlinarith);have A:nR≠0:=(by linarith);have hγ0:γ≠0:=Hv hγ;have bγ:0<sqrt γ:=Ev.mpr hγ;have bγ0:sqrt γ≠0:=Hv bγ;set r:Mx (F N) (F N) O:=Matrix.of (λi j=>d i*d j);set C:Mx (F N) (F N) O:=Matrix.of (λi j=>a i*a j);set S:Mx (F N) (F N) O:=Matrix.of (λi j=>d i*a j);set ad:Mx (F N) (F N) O:=Matrix.of (λi j=>a i*d j);set c':=c-(1/((nR+1)*sqrt γ))•d;set P':=(nR^2/(nR^2-1))•(P-(2/((nR+1)*γ))•r);set H':=((nR^2-1)/nR^2)•(H+(2/((nR-1)*γ))•C);have e0:P.transpose=P:=g7 hP;have w0:H.transpose=H:=g7 hH;have Q:P'.IsHermitian:=d7 (by
  ext i j;simp only[Et,P',Er,Ep,r,Es,Hc];rw[show P j i=P i j from Hg (Hg e0 i) j];ring)
 have M:H'.IsHermitian:=d7 (by
  ext i j;simp only[Et,H',Er,Matrix.add_apply,C,Es,Hc];rw[show H j i=H i j from Hg (Hg w0 i) j];ring)
 have h4:H.mulVec d=a:=(by rw[Eg,w4,Aj]);have h6:P*C=S:=by
  ext i j;simp only[Eo,C,S,Es];have:(∑k,P i k*(a k*a j))=(∑k,P i k*a k)*a j:=by rw[As];refine X7 rfl (λk _=>by ring)
  rw[this];rfl
 have h7:r*H=S:=by
  ext i j;simp only[Eo,r,S,Es];have:(∑k,d i*d k*H k j)=d i*(∑k,H j k*d k):=by
   rw[Z1];refine X7 rfl (λk _=>by
    rw[show H k j=H j k from Hg (Hg w0 j) k];ring)
  rw[this];change d i*(H.mulVec d j)=d i*a j;rw[h4]
 have T:r*C=γ•S:=by
  ext i j;simp only[Eo,r,C,S,Es,Er,Hc];have:(∑k,d i*d k*(a k*a j))=(∑k,a k*d k)*(d i*a j):=by rw[As];refine X7 rfl (λk _=>by ring)
  rw[this];rfl
 have v:P'*H'=1:=by
  have v2:(nR^2/(nR^2-1))*((nR^2-1)/nR^2)=1:=(by field_simp [W,A]);have L:2/((nR-1)*γ)-2/((nR+1)*γ)-(2/((nR+1)*γ))*(2/((nR-1)*γ))*γ=0:=by field_simp [R,e,hγ0];ring
  calc P'*H'=((nR^2/(nR^2-1))*((nR^2-1)/nR^2))•
        ((P-(2/((nR+1)*γ))•r)*(H+(2/((nR-1)*γ))•C)):=by rw[Kd,Ke,Ja]
   _=P*H+(2/((nR-1)*γ))•(P*C)-(2/((nR+1)*γ))•(r*H) -
        ((2/((nR+1)*γ))*(2/((nR-1)*γ)))•(r*C):=by rw[v2,Jf,Matrix.sub_mul,Nl,Nl,Ke,Kd,Kd,Ke,Ja];abel
   _=1+(2/((nR-1)*γ)-2/((nR+1)*γ)-(2/((nR+1)*γ))*(2/((nR-1)*γ))*γ)•S:=by rw[e1,h6,h7,T,Ja,sub_smul,sub_smul];abel
   _=1:=by rw[L,zero_smul,Gg]
 have X:H'*P'=1:=by have n:=Hf Matrix.transpose v;rw[Mk,Lj] at n;rw[g7 Q,g7 M] at n;exact n
 have z:∀y,0<=dotProduct y (H'.mulVec y):=by intro y;have n:dotProduct y (C.mulVec y)=(dotProduct a y)^2:=M5 a y;have h2:dotProduct y (H'.mulVec y)=((nR^2-1)/nR^2)*(dotProduct y (H.mulVec y)+(2/((nR-1)*γ))*(dotProduct a y)^2):=(by simp only[H',Ai,Ek,Hy,Hw,Hc,n]);rw[h2];have h3:0<=(nR^2-1)/nR^2:=Ht (by nlinarith) (by positivity);have K:0<=2/((nR-1)*γ):=Ht (by norm_num) (Hq (by linarith) (Fv hγ));exact Hq h3 (Hr (f y) (Hq K (Hs _)))
 have h8:∀x,dotProduct (x-c) (H.mulVec (x-c))<=1->dotProduct a (x-c)<=0->dotProduct (x-c') (H'.mulVec (x-c'))<=1:=by
  intro x e5 v1;set y:=x-c;set t:=dotProduct a y/sqrt γ;have I:t<=0:=div_nonpos_of_nonpos_of_nonneg v1 (Fv bγ);have e6:(dotProduct a y)^2<=γ*dotProduct y (H.mulVec y):=by
   have h0:=f (γ•y-(dotProduct a y)•d);have n:dotProduct (γ•y-(dotProduct a y)•d) (H.mulVec (γ•y-(dotProduct a y)•d))=γ*(γ*dotProduct y (H.mulVec y)-(dotProduct a y)^2):=by simp only[Ei,Ej,Jd,Ij,Hz,Hy,h4,g8 hH d y];have B:dotProduct d a=γ:=Ia d a;have Y:dotProduct y a=dotProduct a y:=Ia y a;rw[B,Y];ring
   rw[n] at h0;nlinarith
  have e3:t^2<=1:=by have n:t^2=(dotProduct a y)^2 / γ:=(by rw[Ji,Eu (Fv hγ)]);rw[n,div_le_one hγ];nlinarith
  have e2: -1<=t:=(by nlinarith);have u:x-c'=y+(1/((nR+1)*sqrt γ))•d:=by ext i;simp[c',y];ring
  have E:dotProduct (x-c') (H.mulVec (x-c'))=dotProduct y (H.mulVec y)+2/(nR+1)*t+1/(nR+1)^2:=by rw[u];simp only[Eh,Ej,Hx,Hw,Hz,Hy,h4,g8 hH d y];have B:dotProduct d a=γ:=Ia d a;have Y:dotProduct y a=dotProduct a y:=Ia y a;rw[B,Y];dsimp[t];generalize hs:sqrt γ=s at bγ0 ⊢;have b:γ=s^2:=(by rw[<-hs,Eu (Fv hγ)]);rw[b];field_simp [e,bγ0];ring
  have D:dotProduct (x-c') (C.mulVec (x-c'))=γ*(t+1/(nR+1))^2:=by rw[M5 a (x-c'),u,Hw,Hy,Hc];change (dotProduct a y+1/((nR+1)*sqrt γ)*γ)^2=γ*(t+1/(nR+1))^2;dsimp[t];generalize hs:sqrt γ=s at bγ0 ⊢;have b:γ=s^2:=(by rw[<-hs,Eu (Fv hγ)]);rw[b];field_simp [e,bγ0]
  have U:dotProduct (x-c') (H'.mulVec (x-c'))=((nR^2-1)/nR^2)*dotProduct y (H.mulVec y)+1/nR^2+(2*(nR+1)/nR^2)*(t*(t+1)):=by simp only[H',Ai,Ek,Hy,Hw,Hc,E,D];field_simp [A,R,e,hγ0];ring
  rw[U];have w5:t*(t+1)<=0:=mul_nonpos_of_nonpos_of_nonneg I (by linarith);have h3:0<=(nR^2-1)/nR^2:=Ht (by nlinarith) (by positivity);have K:0<=2*(nR+1)/nR^2:=Ht (by linarith) (by positivity);have w1:((nR^2-1)/nR^2)*dotProduct y (H.mulVec y)<=(nR^2-1)/nR^2:=(by nlinarith);have w2:(2*(nR+1)/nR^2)*(t*(t+1))<=0:=Jk K w5;have w3:(nR^2-1)/nR^2+1/nR^2=1:=by field_simp [A];ring
  linarith
 have h9:P'.det=(nR^2/(nR^2-1))^N*((nR-1)/(nR+1))*P.det:=by
  have V:P-(2/((nR+1)*γ))•r=P*(1+Matrix.replicateCol Unit ((-2/((nR+1)*γ))•a)*Matrix.replicateRow Unit d):=by
   rw[Nl,Matrix.mul_one];ext i j;simp only[Ep,Er,Matrix.add_apply,Eo,Matrix.replicateCol_apply,Matrix.replicateRow_apply,Finset.univ_unique,Jt,Ah,Hc,r,Es];have n:(∑k,P i k*(-2/((nR+1)*γ)*a k*d j))=(-2/((nR+1)*γ))*((∑k,P i k*a k)*d j):=by rw[As,Z1];refine X7 rfl (λk _=>by ring)
   rw[n];change P i j-2/((nR+1)*γ)*(d i*d j)=P i j+ -2/((nR+1)*γ)*(d i*d j);ring
  rw[show P'=(nR^2/(nR^2-1))•(P-(2/((nR+1)*γ))•r) from rfl,Matrix.det_smul,Ka,V,Nk,Matrix.det_one_add_replicateCol_mul_replicateRow];have B:dotProduct d ((-2/((nR+1)*γ))•a)= -2/(nR+1):=by rw[Hy,Hc,Ia d a];change -2/((nR+1)*γ)*γ= -2/(nR+1);field_simp [e,hγ0]
  rw[B];have v0:1+ -2/(nR+1)=(nR-1)/(nR+1):=by field_simp [e];ring
  rw[v0];ring
 have g:∀w,dotProduct w (P'.mulVec w)<=(nR^2/(nR^2-1))*dotProduct w (P.mulVec w):=by intro w;have h5:dotProduct w (r.mulVec w)=(dotProduct d w)^2:=M5 d w;have n:dotProduct w (P'.mulVec w)=(nR^2/(nR^2-1))*(dotProduct w (P.mulVec w)-(2/((nR+1)*γ))*(dotProduct d w)^2):=(by simp only[P',Ai,El,Hy,Ij,Hc,h5]);rw[n];have h3:0<=nR^2/(nR^2-1):=Ht (by positivity) (by nlinarith);have K:0<=(2/((nR+1)*γ))*(dotProduct d w)^2:=Hq (Ht (by norm_num) (Hq (by linarith) (Fv hγ))) (Hs _);nlinarith
 exact ⟨Q,M,v,X,z,h8,h9,g⟩
lemma H6 {N:Nat}(D:2<=N):((1+1/(4*(N:O)^2))*((N:O)^2/((N:O)^2-1)))^N*(((N:O)-1)/((N:O)+1))<=exp (-1/(32*(N:O))):=by
 set b:O:=(N:O);by_cases y:N=2
 . subst y;dsimp[b];have r:((1+1/(4*(2:O)^2))*((2:O)^2/((2:O)^2-1)))^2*(((2:O)-1)/((2:O)+1))=289/432:=(by norm_num);rw[r];have x:(432/289:O)>=exp (1/64):=by
    have s:(1:O)+ -(1/64)<=exp (-(1/64)):=by rw[Fy];exact Ey (-(1/64))
    rw[Real.exp_neg] at s;have A:exp (1/64)<=64/63:=by have i:0<exp (1/64):=Ew _;have v:(63/64:O)<=(exp (1/64))⁻¹:=(by linarith);have:=(inv_le_inv₀ (inv_pos.mpr i) (by norm_num:(0:O)<63/64)).mpr v;simpa using this
    linarith
   have j:(289/432:O)<=(exp (1/64))⁻¹:=by have k:0<exp (1/64):=Ew _;have:=(inv_le_inv₀ (by norm_num:(0:O)<432/289) k).mpr x;simpa using this
   rw[show (-1/(32*(2:O)))= -(1/64) by ring,Real.exp_neg];exact j
 . have u:3<=N:=(by omega);have z:(3:O)<=b:=by dsimp[b];exact_mod_cast u
   have x:1+1/(4*b^2)<=exp (1/(4*b^2)):=by rw[Fy];exact Ey _
   have C:b^2/(b^2-1)<=exp (1/(b^2-1)):=by
    have h:b^2/(b^2-1)=1/(b^2-1)+1:=by field_simp [show b^2-1≠0 by nlinarith];ring
    rw[h];exact Ey _
   have B:(b-1)/(b+1)<=exp (-2/(b+1)):=by
    have h:(b-1)/(b+1)=(-2/(b+1))+1:=by field_simp [show b+1≠0 by linarith];ring
    rw[h];exact Ey _
   have d:(1+1/(4*b^2))*(b^2/(b^2-1))<=exp (1/(4*b^2)+1/(b^2-1)):=by rw[Ex];exact Ii x C (Ht (by positivity) (by nlinarith)) (Fv (Ew _))
   have f:((1+1/(4*b^2))*(b^2/(b^2-1)))^N<=exp (b*(1/(4*b^2)+1/(b^2-1))):=by
    have w:0<=(1+1/(4*b^2))*(b^2/(b^2-1)):=Hq (by positivity) (Ht (by positivity) (by nlinarith))
    calc ((1+1/(4*b^2))*(b^2/(b^2-1)))^N
     <=(exp (1/(4*b^2)+1/(b^2-1)))^N:=Io w d N
     _=exp (b*(1/(4*b^2)+1/(b^2-1))):=by rw[<-Kx]
   have g:=Ii f B (Ht (by linarith) (by linarith)) (Fv (Ew _));rw[<-Ex] at g;refine Fr g (Real.exp_le_exp.mpr ?_)
   have e:0<32*b*(b^2-1):=(by nlinarith);rw[<-sub_nonpos];have n:b*(1/(4*b^2)+1/(b^2-1))+ -2/(b+1) - -1/(32*b)= -((23*b^2-64*b+9)/(32*b*(b^2-1))):=by field_simp [show b≠0 by linarith,show b+1≠0 by linarith,show b^2-1≠0 by nlinarith];ring
   rw[n,neg_nonpos];exact Ht (by nlinarith) (Fv e)
lemma P5 {N:Nat}{E:Mx (F N) (F N) O}{b:O}(d:0<=b)(n:∀i j,|E i j|<=b)(v:F N->O):
 |dotProduct v (E.mulVec v)|<=(N:O)*b*dotProduct v v:=by
 have h:(∑i:F N,|v i|)^2<=(N:O)*dotProduct v v:=by
  have e:0<=∑i:F N,∑j:F N,(|v i| - |v j|)^2:=Bf (λ_ _=>Bf (λ_ _=>Hs _));have k:(∑i:F N,∑j:F N,(|v i| - |v j|)^2)=2*(N:O)*dotProduct v v-2*(∑i:F N,|v i|)^2:=by
   have f:dotProduct v v=∑i:F N,(v i)^2:=(by simp[dotProduct,sq]);have g:∀i j:F N,(|v i| - |v j|)^2=(v i)^2+(v j)^2-2*(|v i| *|v j|):=λi j=>by have:=Il (v i);have:=Il (v j);nlinarith
   simp_rw [g,Ar,Aq,<- Z1,<- As];simp only[At,Bd,Ka,Jn,f];rw[<-Z1,sq];ring
  linarith
 calc |dotProduct v (E.mulVec v)|
  =|∑i:F N,∑j:F N,v i*E i j*v j|:=by
       congr 1;simp only[dotProduct,Matrix.mulVec,Z1]
       exact X7 rfl (λi _=>X7 rfl (λj _=>by ring))
  _<=∑i:F N,∑j:F N,|v i*E i j*v j|:=by refine Fr (Ac _ _) (Z5 (λi _=>Ac _ _))
  _<=∑i:F N,∑j:F N,b*(|v i| *|v j|):=by
       refine Z5 (λi _=>Z5 (λj _=>?_))
       rw[Gr,Gr];have g:=n i j;have e:0<=|v i| *|v j|:=Hq (Gu _) (Gu _)
       calc |v i| *|E i j| *|v j| =|E i j| *(|v i| *|v j|):=by ring
        _<=b*(|v i| *|v j|):=Hp g e
  _=b*(∑i:F N,|v i|)^2:=by
       rw[sq,As,Z1];refine X7 rfl (λi _=>?_)
       rw[Z1,Z1]
  _<=b*((N:O)*dotProduct v v):=Ho h d
  _=(N:O)*b*dotProduct v v:=by ring
lemma I0 {N:Nat}(hN:2<=N){P H:Mx (F N) (F N) O}(hP:P.IsHermitian)(hH:H.IsHermitian)(l7:P*H=1)(l8:H*P=1)(L:∀y,0<=dotProduct y (H.mulVec y)){c g a:F N->O}{u k A:O}(hu:0<u)(s0:0<=k)(l6:0<=A)(w0:∀x,dotProduct (x-g) (x-g)<=u^2->dotProduct (x-c) (H.mulVec (x-c))<=1)(e9:∀x,dotProduct (x-g) (x-g)<=u^2->dotProduct a (x-c)<=0)(u0:1<=dotProduct a a)(B:(N:O)*A<=u^2/(16*(N:O)^2))(w1:(1+32*(N:O)^2)*((N:O)*k^2/u^2)<=1/(32*(N:O)^2)){f:F N->O}{b:Mx (F N) (F N) O}(S:b.IsHermitian)(s1:let d:=P.mulVec a;let γ:=dotProduct a d
 ∀i,|f i-(c i-d i/(((N:O)+1)*sqrt γ))|<=k)
 (U:let d:=P.mulVec a;let γ:=dotProduct a d;let nR:O:=(N:O)
  let P':=(nR^2/(nR^2-1))•(P-(2/((nR+1)*γ))•Matrix.of (λi j=>d i*d j))
  ∀i j,|b i j-(1+1/(8*nR^2))*P' i j|<=A):
 ∃HTilde:Mx (F N) (F N) O,
  HTilde.IsHermitian/\b*HTilde=1/\HTilde*b=1/\
  (∀y,0<=dotProduct y (HTilde.mulVec y))/\
  (∀x,dotProduct (x-g) (x-g)<=u^2->dotProduct (x-f) (HTilde.mulVec (x-f))<=1)/\
  b.det<=exp (-1/(32*(N:O)))*P.det/\
  (∀w,dotProduct w (b.mulVec w)<=(1+3/(N:O)^2)*dotProduct w (P.mulVec w)):=by
 set nR:O:=(N:O);have z0:(2:O)<=nR:=by dsimp[nR];exact_mod_cast hN
 rcases d9 hP hH l7 l8 L hu w0 with ⟨_,T,_⟩;have hγ_ge:u^2<=dotProduct a (P.mulVec a):=by have:=T a;nlinarith [Hs u]
 have hγ_pos:0<dotProduct a (P.mulVec a):=Ft (Ix hu) hγ_ge;rcases J7 hN hP hH l7 l8 L c a hγ_pos with
  ⟨V,w5,e4,e1,D,r3,e7,v2⟩
 set d:=P.mulVec a;set γ:=dotProduct a d;set c':=c-(1/((nR+1)*sqrt γ))•d;set P':=(nR^2/(nR^2-1))•(P-(2/((nR+1)*γ))•Matrix.of (λi j=>d i*d j));set H':=((nR^2-1)/nR^2)•(H+(2/((nR-1)*γ))•Matrix.of (λi j=>a i*a j));have w2:∀x,dotProduct (x-g) (x-g)<=u^2->dotProduct (x-c') (H'.mulVec (x-c'))<=1:=λx hx=>r3 x (w0 x hx) (e9 x hx);rcases d9 V w5 e4 e1 D hu w2 with
  ⟨e8,r,_⟩
 set K:=(1+1/(8*nR^2))•P';have w3:∀w,|dotProduct w ((b-K).mulVec w)|<=(nR*A)*dotProduct w w:=λw=>by apply P5 l6;intro i j;dsimp only at U;simpa[K,P',d,γ,nR,Ep,Er,Hc] using U i j
 have R:∀w,(1+1/(16*nR^2))*dotProduct w (P'.mulVec w)<=dotProduct w (b.mulVec w):=by
  intro w;have h1:=(Gq.mp (w3 w)).1;have h2:=r w;have h3:dotProduct w (b.mulVec w)-(1+1/(8*nR^2))*dotProduct w (P'.mulVec w)=dotProduct w ((b-K).mulVec w):=(by simp[K,El,Ai,Ij,Hy]);have h4:(nR*A)*dotProduct w w<=(1/(16*nR^2))*dotProduct w (P'.mulVec w):=by
   have h8:0<=dotProduct w w:=Bf (λi _=>Ie (w i))
   calc (nR*A)*dotProduct w w<=(u^2/(16*nR^2))*dotProduct w w:=
         Hp B h8
    _=(1/(16*nR^2))*(u^2*dotProduct w w):=by ring
    _<=(1/(16*nR^2))*dotProduct w (P'.mulVec w):=Ho h2 (by positivity)
  have h5:(1+1/(8*nR^2))-1/(16*nR^2)=1+1/(16*nR^2):=by field_simp [show nR≠0 by linarith];ring
  have h6:(1+1/(16*nR^2))*dotProduct w (P'.mulVec w)=(1+1/(8*nR^2))*dotProduct w (P'.mulVec w)-1/(16*nR^2)*dotProduct w (P'.mulVec w):=(by rw[<-sub_mul,h5]);linarith
 have w4:∀w,dotProduct w (b.mulVec w)<=(1+1/(4*nR^2))*dotProduct w (P'.mulVec w):=by
  intro w;have h1:=(Gq.mp (w3 w)).2;have h2:=r w;have h3:dotProduct w (b.mulVec w)-(1+1/(8*nR^2))*dotProduct w (P'.mulVec w)=dotProduct w ((b-K).mulVec w):=(by simp[K,El,Ai,Ij,Hy]);have h4:(nR*A)*dotProduct w w<=(1/(16*nR^2))*dotProduct w (P'.mulVec w):=by
   have h8:0<=dotProduct w w:=Bf (λi _=>Ie (w i))
   calc (nR*A)*dotProduct w w<=(u^2/(16*nR^2))*dotProduct w w:=
         Hp B h8
    _=(1/(16*nR^2))*(u^2*dotProduct w w):=by ring
    _<=(1/(16*nR^2))*dotProduct w (P'.mulVec w):=Ho h2 (by positivity)
  have h5:(1/(8*nR^2)+1/(16*nR^2))<=1/(4*nR^2):=by
   have hp:0<nR^2:=(by positivity);have:1/(8*nR^2)+1/(16*nR^2)=3/(16*nR^2):=by field_simp;ring
   rw[this];rw[Iu (by positivity) (by positivity)];nlinarith
  have t0:0<=dotProduct w (P'.mulVec w):=Fr (Hq (Hs u) (Bf (λi _=>Ie (w i)))) h2;nlinarith
 have n:∀i,0<S.eigenvalues i:=by intro i;set v:F N->O:=⇑(S.eigenvectorBasis i);have r1:=o4 S i;have e0:S.eigenvalues i=dotProduct v (b.mulVec v):=(by rw[S.mulVec_eigenvectorBasis i,Hy,Hc,r1,Gc]);rw[e0];have h1:=R v;have h2:=r v;rw[r1,Gc] at h2;have z1:0<u^2:=Ix hu;have l1:1<=1+1/(16*nR^2):=(by linarith [show (0:O)<=1/(16*nR^2) by positivity]);nlinarith
 have M:0<b.det:=by rw[S.det_eq_prod_eigenvalues];exact Nd (λi _=>n i)
 have I:IsUnit b.det:=isUnit_iff_ne_zero.mpr (Hv M);set HTilde:Mx (F N) (F N) O:=b⁻¹;have e2:b*HTilde=1:=Matrix.mul_nonsing_inv b I;have r8:HTilde*b=1:=Matrix.nonsing_inv_mul b I;have y0:HTilde.IsHermitian:=by have r4:b.transpose=b:=g7 S;exact d7 (by dsimp[HTilde];rw[Matrix.transpose_nonsing_inv,r4])
 have e3:∀y,0<=dotProduct y (HTilde.mulVec y):=by
  intro y;set z:=HTilde.mulVec y;have hy:b.mulVec z=y:=(by rw[Eg,e2,Aj]);have e0:dotProduct y (HTilde.mulVec y)=dotProduct z (b.mulVec z):=by change dotProduct y z=dotProduct z (b.mulVec z);rw[<-hy,Ia]
  rw[e0];have h1:=R z;have h2:=r z;have u1:0<=dotProduct z z:=Bf (λi _=>Ie (z i));have h3:0<=dotProduct z (P'.mulVec z):=Fr (Hq (Hs u) u1) h2;exact Fr (Hq (by positivity) h3) h1
 have k1:∀w,dotProduct w (HTilde.mulVec w)<=(1+1/(16*nR^2))⁻¹*dotProduct w (H'.mulVec w):=by
  set α:O:=1+1/(16*nR^2);have hα_pos:0<α:=(by positivity);have hα0:α≠0:=Hv hα_pos;have e6:(α•P').IsHermitian:=d7 (by
   rw[Kf,g7 V])
  have h7:(α⁻¹•H').IsHermitian:=d7 (by
   rw[Kf,g7 w5])
  have e5:(α⁻¹•H')*(α•P')=1:=(by rw[Kd,Ke,Ja,It hα0,Jf,e1]);have C:∀y,0<=dotProduct y ((α⁻¹•H').mulVec y):=λy=>by simp only[Ai,Hy,Hc];exact Hq (Iq.mpr (Fv hα_pos)) (D y)
  intro w;have h:=D3 S e6 h7 e2 e5 C
   (λz=>by simpa[Ai,Hy,Hc] using R z) w
  simpa[Ai,Hy,Hc] using h
 have k2:∀e,dotProduct e (H'.mulVec e)<=(1/u^2)*dotProduct e e:=by
  intro e;have e6:((u^2)•(1:Mx (F N) (F N) O)).IsHermitian:=d7 (by rw[Kf,Lj]);have h7:((u^2)⁻¹•(1:Mx (F N) (F N) O)).IsHermitian:=d7 (by rw[Kf,Lj]);have e5:((u^2)⁻¹•(1:Mx (F N) (F N) O))*((u^2)•1)=1:=(by rw[Kd,Ke,Ja,It (Hv (Ix hu)),Jf,Nm]);have C:∀y,0<=dotProduct y (((u^2)⁻¹•(1:Mx (F N) (F N) O)).mulVec y):=λy=>by simp only[Ai,Aj,Hy,Hc];exact Hq (Iq.mpr (Hs u)) (Bf (λi _=>Ie (y i)))
  have h:=D3 V e6 h7 e4 e5 C
   (λz=>by simpa[Ai,Aj,Hy,Hc] using r z) e
  simpa[Ai,Aj,Hy,Hc,one_div] using h
 have X:∀x,dotProduct (x-g) (x-g)<=u^2->dotProduct (x-f) (HTilde.mulVec (x-f))<=1:=by
  intro x hx;set y:=x-c';set e:=c'-f;have l0:x-f=y+e:=by ext i;simp[y,e]
  have l9:dotProduct e e<=nR*k^2:=by
   have h1:∀i,(e i)^2<=k^2:=λi=>by
    have z2:|e i|<=k:=by
     have u2:=s1 i;have l5:e i= -(f i-(c i-d i/((nR+1)*sqrt γ))):=by dsimp only[e,c'];simp only[Fk,Ah,Hc];ring
     rw[l5,Gs];exact u2
    have r7:|e i| ^2<=k^2:=(by nlinarith [Gu (e i)]);rwa[Il] at r7
   calc dotProduct e e=∑i:F N,(e i)^2:=by simp[dotProduct,sq]
    _<=∑_i:F N,k^2:=Z5 (λi _=>h1 i)
    _=nR*k^2:=by simp[nR]
  set E:O:=1/(32*nR^2);have hη_pos:0<E:=(by positivity);have r0:dotProduct (y+e) (H'.mulVec (y+e))<=(1+E)*dotProduct y (H'.mulVec y)+(1+E⁻¹)*dotProduct e (H'.mulVec e):=by
   have h0:=D (sqrt E•y-(sqrt E)⁻¹•e);have r7:sqrt E*sqrt E=E:=Ok (Fv hη_pos);have r5:sqrt E≠0:=Hv (Ev.mpr hη_pos);have r9:dotProduct (sqrt E•y-(sqrt E)⁻¹•e) (H'.mulVec (sqrt E•y-(sqrt E)⁻¹•e))=E*dotProduct y (H'.mulVec y)-2*dotProduct y (H'.mulVec e)+E⁻¹*dotProduct e (H'.mulVec e):=by simp only[Ei,Ej,Jd,Ij,Hz,Hy,Hc,g8 w5 e y];generalize hs:sqrt E=s at r5 ⊢;have r6:E=s^2:=(by rw[<-hs,Eu (Fv hη_pos)]);rw[r6];field_simp [r5];ring
   have l2:dotProduct (y+e) (H'.mulVec (y+e))=dotProduct y (H'.mulVec y)+2*dotProduct y (H'.mulVec e)+dotProduct e (H'.mulVec e):=by simp only[Eh,Hx,Hw,g8 w5 e y];ring
   rw[r9] at h0;rw[l2];linarith
  have a0:dotProduct y (H'.mulVec y)<=1:=w2 x hx;have s2:dotProduct e (H'.mulVec e)<=nR*k^2/u^2:=by
   calc dotProduct e (H'.mulVec e)<=(1/u^2)*dotProduct e e:=k2 e
    _<=(1/u^2)*(nR*k^2):=Ho l9 (by positivity)
    _=nR*k^2/u^2:=by ring
  have hη_inv:1+E⁻¹=1+32*nR^2:=(by simp[E]);have W:dotProduct (x-f) (H'.mulVec (x-f))<=1+1/(16*nR^2):=by
   rw[l0];have h1:(1+E)*dotProduct y (H'.mulVec y)<=1+E:=(by nlinarith);have h2:(1+E⁻¹)*dotProduct e (H'.mulVec e)<=1/(32*nR^2):=by rw[hη_inv];exact Fr (Ho s2 (by positivity)) w1
   have l2:1+1/(32*nR^2)+1/(32*nR^2)=1+1/(16*nR^2):=by field_simp [show nR≠0 by linarith];ring
   dsimp only[E] at h1;linarith
  calc dotProduct (x-f) (HTilde.mulVec (x-f))
   <=(1+1/(16*nR^2))⁻¹*dotProduct (x-f) (H'.mulVec (x-f)):=k1 _
   _<=(1+1/(16*nR^2))⁻¹*(1+1/(16*nR^2)):=Ho W (by positivity)
   _=1:=It (by positivity)
 have v1:b.det<=exp (-1/(32*nR))*P.det:=by
  have Q:∀i,0<V.eigenvalues i:=λi=>Ft (Ix hu) (e8 i);have h1:=N4 V S Q n (by positivity:(0:O)<1+1/(4*nR^2)) w4;have v0:0<=P.det:=by
   have Y:∀i,0<hP.eigenvalues i:=λi=>
    Ft (Ix hu) ((d9 hP hH l7 l8 L hu w0).1 i)
   rw[hP.det_eq_prod_eigenvalues];exact Finset.prod_nonneg (λi _=>Fv (Y i))
  rw[e7] at h1;have r2:(1+1/(4*nR^2))^N*((nR^2/(nR^2-1))^N*((nR-1)/(nR+1))*P.det)=(((1+1/(4*nR^2))*(nR^2/(nR^2-1)))^N*((nR-1)/(nR+1)))*P.det:=by rw[Go];ring
  rw[r2] at h1;exact Fr h1 (Hp (H6 hN) v0)
 have h9:∀w,dotProduct w (b.mulVec w)<=(1+3/nR^2)*dotProduct w (P.mulVec w):=by
  intro w;have h1:=w4 w;have h2:=v2 w;have m0:0<=dotProduct w (P.mulVec w):=Fr (Hq (Hs u) (Bf (λi _=>Ie (w i)))) (T w);have l1:(1+1/(4*nR^2))*(nR^2/(nR^2-1))<=1+3/nR^2:=by
   have l4:0<nR^2-1:=(by nlinarith);have l3:0<nR^2:=(by positivity);rw[<-sub_nonneg];have e0:(1+3/nR^2)-(1+1/(4*nR^2))*(nR^2/(nR^2-1))=(7*nR^2-12)/(4*nR^2*(nR^2-1)):=by field_simp [Hv l4,Hv l3];ring
   rw[e0];exact Ht (by nlinarith) (by positivity)
  calc dotProduct w (b.mulVec w)
   <=(1+1/(4*nR^2))*dotProduct w (P'.mulVec w):=h1
   _<=(1+1/(4*nR^2))*((nR^2/(nR^2-1))*dotProduct w (P.mulVec w)):=Ho h2 (by positivity)
   _=((1+1/(4*nR^2))*(nR^2/(nR^2-1)))*dotProduct w (P.mulVec w):=by ring
   _<=(1+3/nR^2)*dotProduct w (P.mulVec w):=Hp l1 m0
 exact ⟨HTilde,y0,e2,r8,e3,X,v1,h9⟩
def u3 (N:Nat):Nat:=2*(N+1)*(N+1)+N+4
def b7 (N:Nat):Nat:=2800*N*N
def q7 (N:Nat):Nat:=7500*N*N
def d8 (N:Nat):Nat:=2*q7 N
def y2 (N:Nat):Nat:=600*N*N*N*N
def b9 (N:Nat):Int:=((2^(b7 N-u3 N):Nat):Int)
abbrev G9 (N : Nat) := (F N -> Int) × (F N -> F N -> Int)
def B7 (N:Nat):G9 N:=(λ_=>0,λi j=>if i=j then ((4*N^4:Nat):Int)*((2^b7 N:Nat):Int) else 0)
def k0 {N R0:Nat}(m:Nat)(M:F R0->F N->Int)(b:F R0->Int)(C:F N->Int):J × (F N->Int):=
 let e:=(Ow N).foldl (λ(st:J × (F N->Int)) i=>
  if st.1 then st else if C i < -b9 N then (true,λj=>if j=i then -1 else 0) else if (m:Int)*((2^b7 N:Nat):Int)+b9 N<C i then (true,λj=>if j=i then 1 else 0) else st) (false,λ_=>0)
 (Ow R0).foldl (λ(st:J × (F N->Int)) s=>
  if st.1 then st else
   let d:=∑i:F N,M s i*C i
   if b s*((2^b7 N:Nat):Int)+b9 N<d then (true,λj=>M s j) else if d<b s*((2^b7 N:Nat):Int)-b9 N then (true,λj=> -M s j) else st) e
def p7 {N R0:Nat}(m:Nat)(M:F R0->F N->Int)(b:F R0->Int)(f:G9 N):G9 N:=
 let h:=k0 m M b f.1
 if !h.1 then f
 else
  let a:=h.2;let d:F N->Int:=λi=>∑j:F N,f.2 i j*a j;let γ:=∑i:F N,a i*d i;let γs:=if γ<=0 then 1 else γ;let e:Int:=(Nat.sqrt (γs.toNat*2^(3*b7 N)):Int);let g:Int:=if e<=0 then 1 else ((N+1:Nat):Int)*e;let n:F N->Int:=λi=>f.1 i-tdiv (d i*((2^(2*b7 N):Nat):Int)) g;let k:Int:=8*((N*N-1:Nat):Int)*((N+1:Nat):Int)*γs
  let r:F N->F N->Int:=λi j=>
   tdiv (((8*N*N+1:Nat):Int)*(((N+1:Nat):Int)*γs*f.2 i j-2*d i*d j)) k
  (n,r)
def p8 {N R0:Nat}(m:Nat)(M:F R0->F N->Int)(b:F R0->Int):G9 N:=(List.range (y2 N)).foldl (λst _=>p7 m M b st) (B7 N)
def J1 (N:Nat)(z:Int):Nat:=((z+((2^(b7 N-1):Nat):Int))/((2^b7 N:Nat):Int)).toNat
lemma D5 (a b:Int)(h:0<b):
 |(tdiv a b:O)-(a:O)/(b:O)|<=1:=by
 have k:(b:O)≠0:=(by exact_mod_cast Hv h);have g:(0:O)<(b:O):=(by exact_mod_cast h);have s:|b*tdiv a b-a|<=b:=by
  obtain ⟨n,rfl⟩:∃n:Nat,b=(n:Int):=⟨b.toNat,(Aa (Fv h)).symm⟩;have r:0<n:=(by exact_mod_cast h);cases a with
  | ofNat m=>
   have e:(Int.ofNat m).tdiv (n:Int)=((m/n:Nat):Int):=rfl;have f:(n:Int)*((m/n:Nat):Int)+((m % n:Nat):Int)=(m:Int):=(by exact_mod_cast Cz m n);have i:((m % n:Nat):Int)<(n:Int):=(by exact_mod_cast Ct m r);rw[e];change |(n:Int)*((m/n:Nat):Int)-(m:Int)|<=(n:Int);rw[Gq];constructor <;> omega
  | negSucc m=>
   have e:(Int.negSucc m).tdiv (n:Int)= -(((m+1)/n:Nat):Int):=rfl;have f:(n:Int)*(((m+1)/n:Nat):Int)+(((m+1) % n:Nat):Int)=((m+1:Nat):Int):=(by exact_mod_cast Cz (m+1) n);have i:(((m+1) % n:Nat):Int)<(n:Int):=(by exact_mod_cast Ct (m+1) r);rw[e];change |(n:Int)*(-(((m+1)/n:Nat):Int)) - -((m+1:Nat):Int)|<=(n:Int);rw[Gq];constructor <;> linarith
 have j:|(b:O)*(tdiv a b:O)-(a:O)|<=(b:O):=(by exact_mod_cast s);have d:(tdiv a b:O)-(a:O)/(b:O)=((b:O)*(tdiv a b:O)-(a:O))/(b:O):=(by field_simp [k]);rw[d,Jg,If g,div_le_one g];exact j
lemma I5 {N R0:Nat}(m:Nat)(M:F R0->F N->Int)(hM:∀s i,(M s i).natAbs<=2)(b:F R0->Int)(h6:∀s,(∀i,M s i=0)->b s=0)(C:F N->Int):
 let sep:=k0 m M b C
 (sep.1=false->(∀i,-b9 N<=C i/\C i<=(m:Int)*((2^b7 N:Nat):Int)+b9 N)/\(∀s,|(∑i:F N,M s i*C i)-b s*((2^b7 N:Nat):Int)|<=b9 N))/\
 (sep.1=true->(∀i,(sep.2 i).natAbs<=2)/\(1<=∑i:F N,(sep.2 i)^2)/\∀(x:F N->O),(∀i,-((b9 N:O)/(2:O)^b7 N)<=x i/\x i<=(m:O)+(b9 N:O)/(2:O)^b7 N)->(∀s,|(∑i:F N,(M s i:O)*x i)-(b s:O)|<=(b9 N:O)/(2:O)^b7 N)->
  dotProduct (λi=>(sep.2 i:O)) (λi=>x i-(C i:O)/(2:O)^b7 N)<=0):=by
 set S:O:=(2:O)^b7 N;have e:0<S:=by positivity
 let k (a:F N->Int):Prop:=
  (∀i,(a i).natAbs<=2)/\(1<=∑i:F N,(a i)^2)/\
  ∀(x:F N->O),
   (∀i,-((b9 N:O)/S)<=x i/\x i<=(m:O)+(b9 N:O)/S)->
   (∀s,|(∑i:F N,(M s i:O)*x i)-(b s:O)|<=(b9 N:O)/S)->
   dotProduct (λi=>(a i:O)) (λi=>x i-(C i:O)/S)<=0
 have R:∀(is:G (F N)) (f:J × (F N->Int)),(f.1=true->k f.2)->
  let r:=is.foldl (λ(f:J × (F N->Int)) i=>
   if f.1 then f else if C i < -b9 N then (true,λj=>if j=i then -1 else 0) else if (m:Int)*((2^b7 N:Nat):Int)+b9 N<C i then (true,λj=>if j=i then 1 else 0) else f) f
  (r.1=true->k r.2)/\
  (r.1=false->f.1=false/\∀i∈is,-b9 N<=C i/\C i<=(m:Int)*((2^b7 N:Nat):Int)+b9 N):=by
  intro is
  induction is with
  | nil=>intro f z;exact ⟨z,λh=>⟨h,λ_ hm=>by simp at hm⟩⟩
  | cons g h7 Q=>
   intro f z;simp only[Y6];by_cases n:f.1=true;{rw[Ig n];rcases Q f z with ⟨v,y⟩;exact ⟨v,λh=>by have:=n.symm.trans (y h).1;contradiction⟩}
   {
 have w3:f.1=false:=Ee.mpr n;rw[Ih n];by_cases B:C g < -b9 N
 {
 rw[Ig B];have Y:k (λj=>if j=g then -1 else 0):=by
  refine ⟨λj=>by dsimp only;split_ifs <;> decide,?_,λx hx _=>?_⟩
  {rw[Ad g (λj _ E=>by simp[E]) (λh=>Hh (X5 _) h)];simp};{simp only[dotProduct];rw[Ad g (λj _ E=>by simp[E]) (λh=>Hh (X5 _) h)];simp only[↓reduceIte,Nt,Int.cast_one,neg_one_mul,neg_sub];have V:(C g:O) < -(b9 N:O):=(by exact_mod_cast B);have K:(C g:O)/S<= -(b9 N:O)/S:=Ib (Fv V) (Fv e);have h5:=(hx g).1;rw[Jo] at K;linarith}
 rcases Q (true,λj=>if j=g then -1 else 0) (λ_=>Y) with ⟨v,y⟩;exact ⟨v,λh=>by have:=(y h).1;contradiction⟩}
 {
 rw[Ih B];by_cases A:(m:Int)*((2^b7 N:Nat):Int)+b9 N<C g
 {
 rw[Ig A];have Y:k (λj=>if j=g then 1 else 0):=by
  refine ⟨λj=>by dsimp only;split_ifs <;> decide,?_,λx hx _=>?_⟩
  {rw[Ad g (λj _ E=>by simp[E]) (λh=>Hh (X5 _) h)];simp}
  {
 simp only[dotProduct];rw[Ad g (λj _ E=>by simp[E]) (λh=>Hh (X5 _) h)];simp only[↓reduceIte,Int.cast_one,Gb];have V:(m:O)*S+(b9 N:O)<(C g:O):=by have:((m:Int)*((2^b7 N:Nat):Int)+b9 N:O)<(C g:O):=(by exact_mod_cast A);simpa[S] using this
 have K:(m:O)+(b9 N:O)/S<=(C g:O)/S:=by rw[<-mul_div_cancel_right₀ (m:O) (Hv e),<- add_div];exact Ib (Fv V) (Fv e)
 have w0:=(hx g).2;linarith}
 rcases Q (true,λj=>if j=g then 1 else 0) (λ_=>Y) with ⟨v,y⟩;exact ⟨v,λh=>by have:=(y h).1;contradiction⟩}
 {
 rw[Ih A];rcases Q f z with ⟨v,y⟩;refine ⟨v,λh=>⟨(y h).1,λi hi=>?_⟩⟩
 simp only[Cb] at hi;rcases hi with rfl|hm
 {omega};{exact (y h).2 i hm}}}}
 have U:∀(ss:G (F R0)) (f:J × (F N->Int)),(f.1=true->k f.2)->
  let r:=ss.foldl (λ(f:J × (F N->Int)) s=>
   if f.1 then f else
    let u:=∑i:F N,M s i*C i
    if b s*((2^b7 N:Nat):Int)+b9 N<u then (true,λj=>M s j) else if u<b s*((2^b7 N:Nat):Int)-b9 N then (true,λj=> -M s j) else f) f
  (r.1=true->k r.2)/\
  (r.1=false->f.1=false/\∀s∈ss,|(∑i:F N,M s i*C i)-b s*((2^b7 N:Nat):Int)|<=b9 N):=by
  intro ss
  induction ss with
  | nil=>intro f z;exact ⟨z,λh=>⟨h,λ_ hm=>by simp at hm⟩⟩
  | cons d h7 Q=>
   intro f z;simp only[Y6];by_cases n:f.1=true;{rw[Ig n];rcases Q f z with ⟨v,y⟩;exact ⟨v,λh=>by have:=n.symm.trans (y h).1;contradiction⟩}
   {
 rw[Ih n];set u:=∑i:F N,M d i*C i;by_cases A:b d*((2^b7 N:Nat):Int)+b9 N<u
 {
 rw[Ig A];have I:∃i,M d i≠0:=by by_contra w;push Not at w;have H:u=0:=An (λi _=>by simp[w i]);have L:b d=0:=h6 d w;have P:0<=b9 N:=Jy _;rw[L,Gd,Gh,H] at A;linarith
 have Y:k (λj=>M d j):=by
  refine ⟨hM d,?_,λx _ X=>?_⟩
  {
 rcases I with ⟨g,W⟩;have v:1<=(M d g)^2:=by have w2:(1:Int)<=((M d g).natAbs:Int):=(by exact_mod_cast Mj.mpr W);nlinarith [Int.natAbs_sq (M d g)]
 exact Fr v (Ml (λi _=>Hs (M d i)) (X5 g))}
  {
 have D:(b d:O)*S+(b9 N:O)<∑i:F N,(M d i:O)*(C i:O):=by have v:((b d*((2^b7 N:Nat):Int)+b9 N:Int):O)<(u:O):=(by exact_mod_cast A);simpa[S,u] using v
 have K:(b d:O)+(b9 N:O)/S<∑i:F N,(M d i:O)*((C i:O)/S):=by
  have y:(∑i:F N,(M d i:O)*(C i:O))/S=∑i:F N,(M d i:O)*((C i:O)/S):=by rw[Jw];refine X7 rfl (λi _=>by ring)
  rw[<-y,<- mul_div_cancel_right₀ (b d:O) (Hv e),<- add_div];exact Je D e
 have w0:=(Gq.mp (X d)).2;have h0:dotProduct (λi=>(M d i:O)) (λi=>x i-(C i:O)/S)=(∑i:F N,(M d i:O)*x i) - ∑i:F N,(M d i:O)*((C i:O)/S):=(by simp only[dotProduct,Jm,Ar]);rw[h0];linarith}
 rcases Q (true,λj=>M d j) (λ_=>Y) with ⟨v,y⟩;exact ⟨v,λh=>by have:=(y h).1;contradiction⟩}
 {
 rw[Ih A];by_cases B:u<b d*((2^b7 N:Nat):Int)-b9 N
 {
 rw[Ig B];have I:∃i,M d i≠0:=by by_contra w;push Not at w;have H:u=0:=An (λi _=>by simp[w i]);have L:b d=0:=h6 d w;have P:0<=b9 N:=Jy _;rw[L,Gd,zero_sub,H] at B;linarith
 have Y:k (λj=> -M d j):=by
  refine ⟨λj=>by simpa[Int.natAbs_neg] using hM d j,?_,λx _ X=>?_⟩
  {
 rcases I with ⟨g,W⟩;have v:1<=(-M d g)^2:=by have w2:(1:Int)<=((M d g).natAbs:Int):=(by exact_mod_cast Mj.mpr W);nlinarith [Int.natAbs_sq (M d g)]
 exact Fr v (Ml (λi _=>Hs (-M d i)) (X5 g))}
  {
 have D:(∑i:F N,(M d i:O)*(C i:O))<(b d:O)*S-(b9 N:O):=by have v:(u:O)<((b d*((2^b7 N:Nat):Int)-b9 N:Int):O):=(by exact_mod_cast B);simpa[S,u] using v
 have K:(∑i:F N,(M d i:O)*((C i:O)/S))<(b d:O)-(b9 N:O)/S:=by
  have y:(∑i:F N,(M d i:O)*(C i:O))/S=∑i:F N,(M d i:O)*((C i:O)/S):=by rw[Jw];refine X7 rfl (λi _=>by ring)
  rw[<-y,<- mul_div_cancel_right₀ (b d:O) (Hv e),<- sub_div];exact Je D e
 have h5:=(Gq.mp (X d)).1;have h0:dotProduct (λi=>((-M d i:Int):O)) (λi=>x i-(C i:O)/S)=(∑i:F N,(M d i:O)*((C i:O)/S)) - ∑i:F N,(M d i:O)*x i:=by simp only[dotProduct,Nt,neg_mul,Jm,Ar,Be];ring
 rw[h0];linarith}
 rcases Q (true,λj=> -M d j) (λ_=>Y) with ⟨v,y⟩;exact ⟨v,λh=>by have:=(y h).1;contradiction⟩}
 {
 rw[Ih B];rcases Q f z with ⟨v,y⟩;refine ⟨v,λh=>⟨(y h).1,λs hs=>?_⟩⟩
 simp only[Cb] at hs;rcases hs with rfl|hm
 {rw[Gq];constructor <;> omega};{exact (y h).2 s hm}}}}
 rcases R (Ow N) (false,λ_=>0) (λh=>by simp at h) with ⟨h8,h9⟩;set s1:=(Ow N).foldl (λ(f:J × (F N->Int)) i=>
  if f.1 then f else if C i < -b9 N then (true,λj=>if j=i then -1 else 0) else if (m:Int)*((2^b7 N:Nat):Int)+b9 N<C i then (true,λj=>if j=i then 1 else 0) else f) (false,λ_=>0)
 rcases U (Ow R0) s1 h8 with ⟨h4,w1⟩;refine ⟨λhF=>?_,h4⟩
 rcases w1 hF with ⟨h3,T⟩;exact ⟨λi=>(h9 h3).2 i (Cd i),λs=>T s (Cd s)⟩
lemma K2 {N:Nat}(M:2<=N):u3 N+N+2<=7*N*N/\u3 N<b7 N/\(N:O)*(1/(2:O)^b7 N)<=((1/(2:O)^(7*N*N))^2)/(16*(N:O)^2)/\(1+32*(N:O)^2)*((N:O)*(2/(2:O)^b7 N)^2/((1/(2:O)^(7*N*N))^2))<=1/(32*(N:O)^2)/\exp (-(y2 N:O)/(32*(N:O)))*((4*(N:O)^4)^N)<(1/(2:O)^(7*N*N))^(2*N)/\(1+3/(N:O)^2)^(y2 N)*(4*(N:O)^4)<=(2:O)^(2704*N*N):=by
 have H:u3 N+N+2<=7*N*N:=by unfold u3;nlinarith
 have I:u3 N<b7 N:=by unfold u3 b7;nlinarith
 have P:(2:O)<=(N:O):=(by exact_mod_cast M);have j:(N:O)<=(2:O)^N:=(by exact_mod_cast Fv Y2);have B:(N:O)*(1/(2:O)^b7 N)<=((1/(2:O)^(7*N*N))^2)/(16*(N:O)^2):=by
  have d:16*N^3*2^(14*N*N)<=2^b7 N:=by
   have u:16*N^3<=2^(4+3*N):=by
    have b:N^3<=(2^N)^3:=Z7 (Fv Y2) 3;rw[<-Gn,Fx N 3] at b
    calc 16*N^3=2^4*N^3:=by norm_num
     _<=2^4*2^(3*N):=Cr _ b
     _=2^(4+3*N):=(Gm 2 _ _).symm
   calc 16*N^3*2^(14*N*N)<=2^(4+3*N)*2^(14*N*N):=Y5 _ u
    _=2^(4+3*N+14*N*N):=(Gm 2 _ _).symm
    _<=2^b7 N:=Y1 (by omega) (by unfold b7;nlinarith)
  have E:16*(N:O)^3*(2:O)^(14*N*N)<=(2:O)^b7 N:=(by exact_mod_cast d);have z:((1/(2:O)^(7*N*N))^2)=1/(2:O)^(14*N*N):=by rw[Ji,Jh,<- Gn];congr 2;ring
  rw[z,div_div,mul_one_div,Iu (by positivity) (by positivity)];nlinarith
 have L:(1+32*(N:O)^2)*((N:O)*(2/(2:O)^b7 N)^2/((1/(2:O)^(7*N*N))^2))<=1/(32*(N:O)^2):=by
  have d:32*N^2*(1+32*N^2)*(4*N)*2^(14*N*N)<=2^(2*b7 N):=by
   have u:32*N^2*(1+32*N^2)*(4*N)<=2^(14+5*N):=by
    have b:1+32*N^2<=64*N^2:=(by nlinarith);have A:N^5<=2^(5*N):=by have:=Z7 (Fv (@Y2 N)) 5;rwa[<-Gn,Fx N 5] at this
    calc 32*N^2*(1+32*N^2)*(4*N)<=32*N^2*(64*N^2)*(4*N):=
          Y5 _ (Cr _ b)
     _=2^13*N^5:=by ring
     _<=2^14*2^(5*N):=Cs (by norm_num) A
     _=2^(14+5*N):=(Gm 2 _ _).symm
   calc 32*N^2*(1+32*N^2)*(4*N)*2^(14*N*N)
    <=2^(14+5*N)*2^(14*N*N):=Y5 _ u
    _=2^(14+5*N+14*N*N):=(Gm 2 _ _).symm
    _<=2^(2*b7 N):=Y1 (by omega) (by unfold b7;nlinarith)
  have E:32*(N:O)^2*(1+32*(N:O)^2)*(4*(N:O))*(2:O)^(14*N*N)<=(2:O)^(2*b7 N):=(by exact_mod_cast d);have s:((1/(2:O)^(7*N*N))^2)=1/(2:O)^(14*N*N):=by rw[Ji,Jh,<- Gn];congr 2;ring
  have n:(2/(2:O)^b7 N)^2=4/(2:O)^(2*b7 N):=by rw[Ji,<- Gn];norm_num;congr 2;ring
  rw[s,n];have g:(1+32*(N:O)^2)*((N:O)*(4/(2:O)^(2*b7 N))/(1/(2:O)^(14*N*N)))=((1+32*(N:O)^2)*(4*(N:O))*(2:O)^(14*N*N))/(2:O)^(2*b7 N):=(by field_simp);rw[g,Iu (by positivity) (by positivity)];nlinarith
 have D:exp (-(y2 N:O)/(32*(N:O)))*((4*(N:O)^4)^N)<(1/(2:O)^(7*N*N))^(2*N):=by
  have e:(4*N^4:Nat)<=2^(4*N*N):=by
   have b:N^4<=2^(4*N):=by have:=Z7 (Fv (@Y2 N)) 4;rwa[<-Gn,Fx N 4] at this
   calc 4*N^4=2^2*N^4:=by norm_num
    _<=2^2*2^(4*N):=Cr _ b
    _=2^(2+4*N):=(Gm 2 _ _).symm
    _<=2^(4*N*N):=Y1 (by omega) (by nlinarith)
  have x:(4*(N:O)^4)^N<=(2:O)^(4*N*N*N):=by
   have b:(4*(N:O)^4)<=(2:O)^(4*N*N):=by exact_mod_cast e
   calc (4*(N:O)^4)^N<=((2:O)^(4*N*N))^N:=Io (by positivity) b N
    _=(2:O)^(4*N*N*N):=by rw[<-Gn]
  have y:(2:O)<exp 1:=by have:=Real.add_one_lt_exp (by norm_num:(1:O)≠0);linarith
  have h:(2:O)^(18*N*N*N)<exp ((18*N*N*N:Nat):O):=by
   calc (2:O)^(18*N*N*N)<(exp 1)^(18*N*N*N):=
         pow_lt_pow_left₀ y (by norm_num) (by positivity)
    _=exp ((18*N*N*N:Nat):O):=by rw[<-Kx,Gc]
  have f:exp (-(y2 N:O)/(32*(N:O)))*(2:O)^(18*N*N*N)<1:=by
   have b:exp (-(y2 N:O)/(32*(N:O)))*(2:O)^(18*N*N*N)<exp (-(y2 N:O)/(32*(N:O)))*exp ((18*N*N*N:Nat):O):=mul_lt_mul_of_pos_left h (Ew _);rw[<-Ex] at b;refine Ft b ?_
   rw[Real.exp_le_one_iff];unfold y2;push_cast;rw[div_add' _ _ _ (by positivity),div_nonpos_iff];right;exact ⟨by nlinarith,by positivity⟩
  have k:(1/(2:O)^(7*N*N))^(2*N)=1/(2:O)^(14*N*N*N):=by rw[Ji,Jh,<- Gn];congr 2;ring
  rw[k]
  calc exp (-(y2 N:O)/(32*(N:O)))*((4*(N:O)^4)^N)
   <=exp (-(y2 N:O)/(32*(N:O)))*(2:O)^(4*N*N*N):=Ho x (Fv (Ew _))
   _=(exp (-(y2 N:O)/(32*(N:O)))*(2:O)^(18*N*N*N))/(2:O)^(14*N*N*N):=by
        have C:(2:O)^(18*N*N*N)=(2:O)^(4*N*N*N)*(2:O)^(14*N*N*N):=by rw[<-Gm];congr 1;ring
        rw[C];field_simp
   _<1/(2:O)^(14*N*N*N):=Je f (by positivity)
 have K:(1+3/(N:O)^2)^(y2 N)*(4*(N:O)^4)<=(2:O)^(2704*N*N):=by
  have b:(1+3/(N:O)^2)^(y2 N)<=exp ((1800*N*N:Nat):O):=by
   have u:1+3/(N:O)^2<=exp (3/(N:O)^2):=by simpa[Fy] using Ey (3/(N:O)^2)
   calc (1+3/(N:O)^2)^(y2 N)<=(exp (3/(N:O)^2))^(y2 N):=
         Io (by positivity) u _
    _=exp ((y2 N:O)*(3/(N:O)^2)):=by rw[<-Kx]
    _=exp ((1800*N*N:Nat):O):=by congr 1;unfold y2;push_cast;field_simp [show (N:O)≠0 by linarith];ring
  have w:exp 2<=(2:O)^3:=by
   have r:exp 2=(exp 1)^2:=by rw[<-Kx];norm_num
   rw[r];have:exp 1<2.8:=by have:=Real.exp_one_lt_d9;linarith
   nlinarith [Ew 1]
  have i:exp ((1800*N*N:Nat):O)<=(2:O)^(2700*N*N):=by
   have g:((1800*N*N:Nat):O)=(900*N*N:Nat)*(2:O):=by push_cast;ring
   rw[g,Kx]
   calc (exp 2)^(900*N*N)<=((2:O)^3)^(900*N*N):=
         Io (Fv (Ew 2)) w _
    _=(2:O)^(2700*N*N):=by rw[<-Gn];congr 1;ring
  have e:4*(N:O)^4<=(2:O)^(4*N*N):=by
   have v:N^4<=2^(4*N):=by have:=Z7 (Fv (@Y2 N)) 4;rwa[<-Gn,Fx N 4] at this
   have d:4*N^4<=2^(4*N*N):=by
    calc 4*N^4=2^2*N^4:=by norm_num
     _<=2^2*2^(4*N):=Cr _ v
     _=2^(2+4*N):=(Gm 2 _ _).symm
     _<=2^(4*N*N):=Y1 (by omega) (by nlinarith)
   exact_mod_cast d
  calc (1+3/(N:O)^2)^(y2 N)*(4*(N:O)^4)
   <=(2:O)^(2700*N*N)*(2:O)^(4*N*N):=Ii (Fr b i) e (by positivity) (by positivity)
   _=(2:O)^(2704*N*N):=by rw[<-Gm];congr 1;ring
 exact ⟨H,I,B,L,D,K⟩
set_option maxHeartbeats 1600000 in
lemma P6 {N R0:Nat}(hN:2<=N)(m:Nat)(hm:m<=N)(M:F R0->F N->Int)(hM:∀s i,(M s i).natAbs<=2)(b:F R0->Int)(f:F N->Nat)(w4:∀i,f i<=m)(w5:∀s,(∑i:F N,M s i*(f i:Int))=b s)(t:Nat)(ht:t<y2 N)(v:G9 N)(R:∀i j,v.2 i j=v.2 j i)(hj:let P:Mx (F N) (F N) O:=λi j=>(v.2 i j:O)/(2:O)^b7 N
 let c:F N->O:=λi=>(v.1 i:O)/(2:O)^b7 N
 let δ:O:=1/(2:O)^(7*N*N)
 ∃H:Mx (F N) (F N) O,H.IsHermitian/\P*H=1/\H*P=1/\(∀y,0<=dotProduct y (H.mulVec y))/\(∀x,dotProduct (x - λi=>(f i:O)) (x - λi=>(f i:O))<=δ^2->dotProduct (x-c) (H.mulVec (x-c))<=1)/\(∀w,dotProduct w (P.mulVec w)<=(1+3/(N:O)^2)^t*(4*(N:O)^4)*dotProduct w w)):
 let st':=p7 m M b v
 (∀i j,st'.2 i j=st'.2 j i)/\
 (∀i,|(v.1 i:Int)|<=(2^(5504*N*N):Int))/\
 (∀i j,|(v.2 i j:Int)| < (2^(d8 N-1):Int))/\
 (let sep:=k0 m M b v.1
  sep.1=false->st'=v)/\
 (let sep:=k0 m M b v.1
  sep.1=true->
   let P:Mx (F N) (F N) O:=λi j=>(v.2 i j:O)/(2:O)^b7 N;let P':Mx (F N) (F N) O:=λi j=>(st'.2 i j:O)/(2:O)^b7 N;let c':F N->O:=λi=>(st'.1 i:O)/(2:O)^b7 N;let δ:O:=1/(2:O)^(7*N*N);let a:=sep.2;let d:F N->Int:=λi=>∑j:F N,v.2 i j*a j
   let γ:=∑i:F N,a i*d i
   0<γ/\(∀i,|d i| < (2^(d8 N-1):Int))/\
   |γ| < (2^(d8 N-1):Int)/\(γ.toNat*2^(3*b7 N)<2^(d8 N))/\0<(Nat.sqrt (γ.toNat*2^(3*b7 N)):Int)/\(∀i,|d i*((2^(2*b7 N):Nat):Int)| < (2^(d8 N-1):Int))/\
   |((N+1:Nat):Int)*(Nat.sqrt (γ.toNat*2^(3*b7 N)):Int)| < (2^(d8 N-1):Int)/\
   |8*((N*N-1:Nat):Int)*((N+1:Nat):Int)*γ| < (2^(d8 N-1):Int)/\(∀i j,|((8*N*N+1:Nat):Int)*(((N+1:Nat):Int)*γ*v.2 i j-2*d i*d j)| < (2^(d8 N-1):Int))/\(∃H':Mx (F N) (F N) O,H'.IsHermitian/\P'*H'=1/\H'*P'=1/\(∀y,0<=dotProduct y (H'.mulVec y))/\(∀x,dotProduct (x - λi=>(f i:O)) (x - λi=>(f i:O))<=δ^2->dotProduct (x-c') (H'.mulVec (x-c'))<=1)/\P'.det<=exp (-1/(32*(N:O)))*P.det/\
    (∀w,dotProduct w (P'.mulVec w)<=(1+3/(N:O)^2)^(t+1)*(4*(N:O)^4)*dotProduct w w))):=by
 rcases K2 hN with ⟨r5,r1,r6,l8,_,v2⟩;rcases hj with ⟨H,hH,l5,e5,B,L,s1⟩;set S:O:=(2:O)^b7 N;have r:0<S:=(by positivity);set P:Mx (F N) (F N) O:=λi j=>(v.2 i j:O)/S;set c:F N->O:=λi=>(v.1 i:O)/S;set δ:O:=1/(2:O)^(7*N*N);have hδ_pos:0<δ:=(by positivity);have qv:(2:O)<=(N:O):=(by exact_mod_cast hN);have w0:P.IsHermitian:=d7 (by
  ext i j;rw[Et];exact Hf (λz:Int=>(z:O)/S) (R j i))
 have h7:∀w,dotProduct w (P.mulVec w)<=(2:O)^(2704*N*N)*dotProduct w w:=by intro w;have I:(1+3/(N:O)^2)^t<=(1+3/(N:O)^2)^(y2 N):=In (by linarith [show (0:O)<=3/(N:O)^2 by positivity]) (Fv ht);have f2:0<=dotProduct w w:=Bf (λi _=>Ie (w i));exact Fr (s1 w) (Hp (Fr (Hp I (by positivity)) v2) f2)
 have A:∀i j,|(v.2 i j:O)|<=(2:O)^(5504*N*N):=by
  intro i j;have t0:∀k,P k k<=(2:O)^(2704*N*N):=λk=>by have hk:=h7 (single k 1);have hq:dotProduct (single k (1:O)) (P.mulVec (single k 1))=P k k:=(by simp[Ly,Iy]);have hn:dotProduct (single k (1:O)) (single k 1)=1:=(by simp[Iy]);rwa[hq,hn,Gc] at hk
  have c2:|P i j|<=(2:O)^(2704*N*N):=by
   have h3:dotProduct (single i (1:O)+single j 1) (P.mulVec (single i 1+single j 1))=P i i+2*P i j+P j j:=by simp only[Eh,Ly,Hx,Hw,Jj,Gc,Iy,Gb,My];have i1:P j i=P i j:=(by simp[P,R j i]);linarith
   have h4:dotProduct (single i (1:O)-single j 1) (P.mulVec (single i 1-single j 1))=P i i-2*P i j+P j j:=by simp only[Ei,Ly,Jd,Ij,Jj,Gc,Iy,Gb,My];have i1:P j i=P i j:=(by simp[P,R j i]);linarith
   have qo:0<=P i i+2*P i j+P j j:=by rw[<-h3];have:=(d9 w0 hH l5 e5 B hδ_pos L).2.1 (single i 1+single j 1);exact Fr (Hq (Hs δ) (Bf (λk _=>Ie _))) this
   have qp:0<=P i i-2*P i j+P j j:=by rw[<-h4];have:=(d9 w0 hH l5 e5 B hδ_pos L).2.1 (single i 1-single j 1);exact Fr (Hq (Hs δ) (Bf (λk _=>Ie _))) this
   rw[Gq];constructor <;> linarith [t0 i,t0 j]
  have h5:=Hp c2 (Fv r);have b2:|P i j| *S=|(v.2 i j:O)|:=(by simp only[P,Jg,If r,Im _ (Hv r)]);rw[b2] at h5
  calc |(v.2 i j:O)|<=(2:O)^(2704*N*N)*(2:O)^b7 N:=h5
   _=(2:O)^(5504*N*N):=by rw[<-Gm];congr 1;unfold b7;ring
 have W:∀i,|(v.1 i:O)|<=(2:O)^(5504*N*N):=by
  intro i;have hw:dotProduct ((λk=>(f k:O))-c) (H.mulVec ((λk=>(f k:O))-c))<=1:=L (λk=>(f k:O)) (by simp[dotProduct];positivity);set y:=(λk=>(f k:O))-c;have qh:(y i)^2<=(2:O)^(2704*N*N):=by
   have ql:dotProduct (single i (1:O)) (P.mulVec (single i 1))<=(2:O)^(2704*N*N):=by have hk:=h7 (single i 1);have hn:dotProduct (single i (1:O)) (single i 1)=1:=(by simp[Iy]);rwa[hn,Gc] at hk
   have qs:(y i)^2<=dotProduct (single i (1:O)) (P.mulVec (single i 1))*dotProduct y (H.mulVec y):=by
    set pe:=P.mulVec (single i (1:O));set g:=dotProduct (single i (1:O)) pe;have s2:H.mulVec pe=single i (1:O):=(by rw[Eg,e5,Aj]);have hp:0<g:=by have:=(d9 w0 hH l5 e5 B hδ_pos L).2.1 (single i 1);have hn:dotProduct (single i (1:O)) (single i 1)=1:=(by simp[Iy]);rw[hn,Gc] at this;exact Ft (Ix hδ_pos) this
    have h0:=B (g•y-(y i)•pe);have y0:dotProduct pe (H.mulVec y)=y i:=(by rw[g8 hH,s2,Jj,Gc]);have r3:dotProduct pe (H.mulVec pe)=g:=(by rw[s2,Ia]);have ho:dotProduct (g•y-(y i)•pe) (H.mulVec (g•y-(y i)•pe))=g*(g*dotProduct y (H.mulVec y)-(y i)^2):=by simp only[Ei,Ej,Jd,Ij,Hz,Hy,y0,r3,g8 hH y pe];ring
    rw[ho] at h0;nlinarith
   have qn:=B y;nlinarith [Hs (y i),show (0:O)<=(2:O)^(2704*N*N) by positivity]
  have hv:|y i|<=(2:O)^(1352*N*N):=by
   have r9:|y i| ^2<=((2:O)^(1352*N*N))^2:=by rw[Il,<- Gn];simpa[show 1352*N*N*2=2704*N*N by ring] using qh
   nlinarith [Gu (y i),show (0:O)<=(2:O)^(1352*N*N) by positivity]
  have hu:(f i:O)<=(N:O):=(by exact_mod_cast Fr (w4 i) hm);have k1:|c i|<=(2:O)^(2704*N*N):=by
   have h6:|c i|<=|(f i:O)| +|y i|:=by have:c i=(f i:O)-y i:=(by simp[y]);rw[this];exact abs_sub _ _
   have qt:(N:O)<=(2:O)^(1352*N*N):=(by exact_mod_cast Fr (Fv Y2) (Y1 (by omega) (by nlinarith)));have qm:(2:O)*(2:O)^(1352*N*N)<=(2:O)^(2704*N*N):=by rw[<-Gl];exact In (by norm_num) (by nlinarith)
   have e8:|(f i:O)| =(f i:O):=Gp (Nh _);rw[e8] at h6;linarith
  have h5:=Hp k1 (Fv r);have b2:|c i| *S=|(v.1 i:O)|:=(by simp only[c,Jg,If r,Im _ (Hv r)]);rw[b2] at h5
  calc |(v.1 i:O)|<=(2:O)^(2704*N*N)*(2:O)^b7 N:=h5
   _=(2:O)^(5504*N*N):=by rw[<-Gm];congr 1;unfold b7;ring
 have l3:∀i j,|v.2 i j| < (2^(d8 N-1):Int):=λi j=>by have C:=A i j;have h2:(2:O)^(5504*N*N)<(2:O)^(d8 N-1):=Ip (by norm_num) (by have:5504*N*N+1<d8 N:=(by unfold d8 q7;nlinarith);omega);have h3:(|v.2 i j|:O)<((2^(d8 N-1):Int):O):=(by simpa using Fu C h2);exact_mod_cast h3
 have l1:∀i,|v.1 i|<=(2^(5504*N*N):Int):=λi=>by have C:=W i;have h3:(|v.1 i|:O)<=((2^(5504*N*N):Int):O):=(by simpa using C);exact_mod_cast h3
 have hz:∀s,(∀i,M s i=0)->b s=0:=λs hh=>by rw[<-w5 s];exact An (λi _=>by simp[hh i])
 rcases I5 m M hM b hz v.1 with ⟨_,d0⟩;have k2:∀i j,(p7 m M b v).2 i j=(p7 m M b v).2 j i:=by intro i j;unfold p7;dsimp only;by_cases C:(!((k0 m M b v.1).1))=true;{rw[Ig C];exact R i j};{rw[Ih C];dsimp only;congr 1;rw[R i j];ring}
 refine ⟨k2,l1,l3,λhF=>by simp[p7,hF],λhT=>?_⟩
 rcases d0 hT with ⟨l4,u0,h9⟩;set sep:=k0 m M b v.1;set a:=sep.2;set u:F N->O:=λi=>(a i:O);set d:F N->Int:=λi=>∑j:F N,v.2 i j*a j;set γ:Int:=∑i:F N,a i*d i;have r7:1<=dotProduct u u:=by have C:(1:O)<=((∑i:F N,(a i)^2:Int):O):=(by exact_mod_cast u0);simpa[dotProduct,u,sq] using C
 have hγ_real:(γ:O)/S=dotProduct u (P.mulVec u):=by
  simp only[γ,d,P,dotProduct,Matrix.mulVec,Nu,Mv,Jw];refine X7 rfl (λi _=>?_)
  rw[Z1,Z1,Jw];refine X7 rfl (λj _=>by ring)
 have hγ_ge_R:δ^2<=dotProduct u (P.mulVec u):=by have:=(d9 w0 hH l5 e5 B hδ_pos L).2.1 u;nlinarith [Hs δ]
 have hγ_posR:0<(γ:O):=by have C:0<dotProduct u (P.mulVec u):=Ft (Ix hδ_pos) hγ_ge_R;rw[<-hγ_real] at C;exact (div_pos_iff_of_pos_right r).mp C
 have hγ_pos:0<γ:=(by exact_mod_cast hγ_posR);have K:∀i,|(d i:O)|<=2*(N:O)*(2:O)^(5504*N*N):=λi=>by
  calc |(d i:O)| =|∑j:F N,(v.2 i j:O)*(a j:O)|:=by simp[d]
   _<=∑j:F N,|(v.2 i j:O)*(a j:O)|:=Ac _ _
   _<=∑_j:F N,(2:O)^(5504*N*N)*2:=Z5 (λj _=>by
        rw[Gr];have a1:|(a j:O)|<=2:=by rw[<-Kr,Fb,Kh];exact_mod_cast l4 j
        exact Ii (A i j) a1 (Gu _) (by positivity))
   _=2*(N:O)*(2:O)^(5504*N*N):=by simp;ring
 have hγ_bd:|(γ:O)|<=4*(N:O)^2*(2:O)^(5504*N*N):=by
  calc |(γ:O)| =|∑i:F N,(a i:O)*(d i:O)|:=by simp[γ]
   _<=∑i:F N,|(a i:O)*(d i:O)|:=Ac _ _
   _<=∑_i:F N,2*(2*(N:O)*(2:O)^(5504*N*N)):=Z5 (λi _=>by
        rw[Gr];have a1:|(a i:O)|<=2:=by rw[<-Kr,Fb,Kh];exact_mod_cast l4 i
        exact Ii a1 (K i) (Gu _) (by norm_num))
   _=4*(N:O)^2*(2:O)^(5504*N*N):=by simp;ring
 have w3:(N:O)<=(2:O)^N:=(by exact_mod_cast Fv Y2);have E:4*(N:O)^2<=(2:O)^(2+2*N):=by
  have:(N:O)^2<=(2:O)^(2*N):=by rw[pow_mul'];exact Io (by positivity) w3 2
  calc 4*(N:O)^2=(2:O)^2*(N:O)^2:=by norm_num
   _<=(2:O)^2*(2:O)^(2*N):=Ho this (by positivity)
   _=(2:O)^(2+2*N):=(Gm 2 _ _).symm
 have c1:∀i,|d i| < (2^(d8 N-1):Int):=λi=>by
  have C:|(d i:O)| < (2:O)^(d8 N-1):=by
   calc |(d i:O)|<=2*(N:O)*(2:O)^(5504*N*N):=K i
    _<=(2:O)^(1+N)*(2:O)^(5504*N*N):=by
         have:2*(N:O)<=(2:O)^(1+N):=by rw[Gm,Gi];linarith
         exact Hp this (by positivity)
    _=(2:O)^(1+N+5504*N*N):=(Gm 2 _ _).symm
    _<(2:O)^(d8 N-1):=Ip (by norm_num) (by have:1+N+5504*N*N+1<d8 N:=(by unfold d8 q7;nlinarith);omega)
  exact_mod_cast C
 have hγ_lt:|γ| < (2^(d8 N-1):Int):=by
  have C:|(γ:O)| < (2:O)^(d8 N-1):=by
   calc |(γ:O)|<=4*(N:O)^2*(2:O)^(5504*N*N):=hγ_bd
    _<=(2:O)^(2+2*N)*(2:O)^(5504*N*N):=Hp E (by positivity)
    _=(2:O)^(2+2*N+5504*N*N):=(Gm 2 _ _).symm
    _<(2:O)^(d8 N-1):=Ip (by norm_num) (by have:2+2*N+5504*N*N+1<d8 N:=(by unfold d8 q7;nlinarith);omega)
  exact_mod_cast C
 have hγ_sqrt_lt:γ.toNat*2^(3*b7 N)<2^(d8 N):=by
  have C:((γ.toNat:O))*(2:O)^(3*b7 N)<(2:O)^(d8 N):=by
   have hγn:(γ.toNat:O)=(γ:O):=(by exact_mod_cast Aa (Fv hγ_pos));rw[hγn];have i2:(γ:O)*(2:O)^(3*b7 N)<=(2:O)^(2+2*N+5504*N*N+3*b7 N):=by
    rw[Gm];refine Hp ?_ (by positivity)
    calc (γ:O)<=|(γ:O)|:=le_abs_self _
     _<=4*(N:O)^2*(2:O)^(5504*N*N):=hγ_bd
     _<=(2:O)^(2+2*N)*(2:O)^(5504*N*N):=Hp E (by positivity)
     _=(2:O)^(2+2*N+5504*N*N):=(Gm 2 _ _).symm
   exact Fu i2 (Ip (by norm_num) (by unfold d8 q7 b7;nlinarith))
  exact_mod_cast C
 set e:=Nat.sqrt (γ.toNat*2^(3*b7 N));have U:0<e:=Nat.sqrt_pos.mpr (Nat.mul_pos (by omega) (by positivity));have D:0<(e:Int):=(by exact_mod_cast U);have l7:∀i,|d i*((2^(2*b7 N):Nat):Int)| < (2^(d8 N-1):Int):=λi=>by
  have C:|(d i:O)| *(2:O)^(2*b7 N)<(2:O)^(d8 N-1):=by
   calc |(d i:O)| *(2:O)^(2*b7 N)
    <=(2:O)^(1+N)*(2:O)^(5504*N*N)*(2:O)^(2*b7 N):=by
         have:2*(N:O)<=(2:O)^(1+N):=by rw[Gm,Gi];linarith
         exact Hp (Fr (K i) (Hp this (by positivity))) (by positivity)
    _=(2:O)^(1+N+5504*N*N+2*b7 N):=by rw[<-Gm,<- Gm]
    _<(2:O)^(d8 N-1):=Ip (by norm_num) (by have:1+N+5504*N*N+2*b7 N+1<d8 N:=(by unfold d8 q7 b7;nlinarith);omega)
  have h2:(|d i*((2^(2*b7 N):Nat):Int)|:O)<((2^(d8 N-1):Int):O):=(by simpa[Gr] using C);exact_mod_cast h2
 have e3:|((N+1:Nat):Int)*(e:Int)| < (2^(d8 N-1):Int):=by
  have a2:e<=2^(q7 N):=by
   have r9:γ.toNat*2^(3*b7 N)<=(2^q7 N)^2:=by rw[<-Gn,show q7 N*2=d8 N by unfold d8;ring];exact Fv hγ_sqrt_lt
   have C:e^2<=γ.toNat*2^(3*b7 N):=Nw _;by_contra h;have h2:2^q7 N+1<=e:=(by omega);have h3:(2^q7 N+1)^2<=e^2:=Z7 h2 2;have h4:(2^q7 N)^2<(2^q7 N+1)^2:=Nat.pow_lt_pow_left (by omega) (by norm_num);omega
  have l6:(N+1)*e<2^(d8 N-1):=by
   have b0:N+1<=2^(N+1):=Fv Y2
   calc (N+1)*e<=2^(N+1)*2^q7 N:=Cs b0 a2
    _=2^(N+1+q7 N):=(Gm 2 _ _).symm
    _<2^(d8 N-1):=Ae (by omega) (by have:N+1+q7 N+1<d8 N:=(by unfold d8 q7;nlinarith);omega)
  rw[If (Hu (by positivity) D)];exact_mod_cast l6
 have e4:|8*((N*N-1:Nat):Int)*((N+1:Nat):Int)*γ| < (2^(d8 N-1):Int):=by
  have C:(8*(N*N-1:O)*((N:O)+1))*|(γ:O)| < (2:O)^(d8 N-1):=by
   have hc:8*((N:O)^2)*((N:O)+1)<=(2:O)^(5+3*N):=by
    have qw:(N:O)^3<=(2:O)^(3*N):=by rw[pow_mul'];exact Io (by positivity) w3 3
    have c0:8*(N:O)^2*((N:O)+1)<=16*(N:O)^3:=by nlinarith
    calc 8*(N:O)^2*((N:O)+1)<=16*(N:O)^3:=c0
     _<=(2:O)^5*(2:O)^(3*N):=by nlinarith
     _=(2:O)^(5+3*N):=(Gm 2 _ _).symm
   calc 8*((N*N-1:O))*((N:O)+1)*|(γ:O)|
    <=(2:O)^(5+3*N)*((2:O)^(2+2*N)*(2:O)^(5504*N*N)):=Ii (by nlinarith) (Fr hγ_bd (Hp E (by positivity))) (Gu _) (by positivity)
    _=(2:O)^(5+3*N+(2+2*N)+5504*N*N):=by rw[<-Gm,<- Gm];congr 1;ring
    _<(2:O)^(d8 N-1):=Ip (by norm_num) (by have:5+3*N+(2+2*N)+5504*N*N+1<d8 N:=(by unfold d8 q7;nlinarith);omega)
  have z2:((8*((N*N-1:Nat):Int)*((N+1:Nat):Int):Int):O)=8*((N*N-1:O))*((N:O)+1):=by have X:1<=N*N:=(by nlinarith);push_cast [Nv X];ring
  have h2:((|8*((N*N-1:Nat):Int)*((N+1:Nat):Int)*γ|:Int):O)<((2^(d8 N-1):Int):O):=by rw[Kr,Mv,Gr,z2,If (by nlinarith:(0:O)<8*(N*N-1:O)*((N:O)+1))];simpa using C
  exact_mod_cast h2
 have v1:∀i j,|((8*N*N+1:Nat):Int)*(((N+1:Nat):Int)*γ*v.2 i j-2*d i*d j)| < (2^(d8 N-1):Int):=λi j=>by
  have C:((8*(N:O)^2+1)*(((N:O)+1)*|(γ:O)| *|(v.2 i j:O)| +2*|(d i:O)| *|(d j:O)|))<(2:O)^(d8 N-1):=by
   have hs:((N:O)+1)*|(γ:O)| *|(v.2 i j:O)|<=(2:O)^(4+3*N)*(2:O)^(11008*N*N):=by
    have b0:(N:O)+1<=(2:O)^(N+1):=(by exact_mod_cast Fv Y2);have ha:((N:O)+1)*(4*(N:O)^2)<=(2:O)^(4+3*N):=by
     calc ((N:O)+1)*(4*(N:O)^2)<=(2:O)^(N+1)*(2:O)^(2+2*N):=
           Ii b0 E (by positivity) (by positivity)
      _=(2:O)^(3+3*N):=by rw[<-Gm];congr 1;ring
      _<=(2:O)^(4+3*N):=In (by norm_num) (by omega)
    calc ((N:O)+1)*|(γ:O)| *|(v.2 i j:O)|
     <=((N:O)+1)*(4*(N:O)^2*(2:O)^(5504*N*N))*(2:O)^(5504*N*N):=Ii (Ho hγ_bd (by positivity)) (A i j) (Gu _) (by positivity)
     _=(((N:O)+1)*(4*(N:O)^2))*((2:O)^(5504*N*N)*(2:O)^(5504*N*N)):=by ring
     _<=(2:O)^(4+3*N)*(2:O)^(11008*N*N):=by rw[<-Gm,show 5504*N*N+5504*N*N=11008*N*N by ring];exact Hp ha (by positivity)
   have hr:2*|(d i:O)| *|(d j:O)|<=(2:O)^(4+3*N)*(2:O)^(11008*N*N):=by
    have qf:8*(N:O)^2<=(2:O)^(4+3*N):=by
     calc 8*(N:O)^2=2*(4*(N:O)^2):=by ring
      _<=2*(2:O)^(2+2*N):=by linarith
      _=(2:O)^(3+2*N):=by rw[<-Gl];congr 1;ring
      _<=(2:O)^(4+3*N):=In (by norm_num) (by omega)
    calc 2*|(d i:O)| *|(d j:O)|
     <=2*(2*(N:O)*(2:O)^(5504*N*N))*(2*(N:O)*(2:O)^(5504*N*N)):=Ii (Ho (K i) (by norm_num)) (K j) (Gu _) (by positivity)
     _=(8*(N:O)^2)*((2:O)^(5504*N*N)*(2:O)^(5504*N*N)):=by ring
     _<=(2:O)^(4+3*N)*(2:O)^(11008*N*N):=by rw[<-Gm,show 5504*N*N+5504*N*N=11008*N*N by ring];exact Hp qf (by positivity)
   have qb:8*(N:O)^2+1<=(2:O)^(4+2*N):=by
    calc 8*(N:O)^2+1<=12*(N:O)^2:=by nlinarith
     _=3*(4*(N:O)^2):=by ring
     _<=4*(2:O)^(2+2*N):=by linarith [show (0:O)<=(2:O)^(2+2*N) by positivity]
     _=(2:O)^(4+2*N):=by rw[show (4:O)=(2:O)^2 by norm_num,<- Gm];congr 1;ring
   calc (8*(N:O)^2+1)*(((N:O)+1)*|(γ:O)| *|(v.2 i j:O)| +2*|(d i:O)| *|(d j:O)|)
    <=(2:O)^(4+2*N)*(2*((2:O)^(4+3*N)*(2:O)^(11008*N*N))):=Ii qb (by linarith) (by positivity) (by positivity)
    _=(2:O)^(9+5*N+11008*N*N):=by
         rw[show (2:O)*((2:O)^(4+3*N)*(2:O)^(11008*N*N))=
          (2:O)^1*(2:O)^(4+3*N)*(2:O)^(11008*N*N) by ring,
          <- Gm,<- Gm,<- Gm];congr 1;ring
    _<(2:O)^(d8 N-1):=Ip (by norm_num) (by have:9+5*N+11008*N*N+1<d8 N:=(by unfold d8 q7;nlinarith);omega)
  have h6:(|((8*N*N+1:Nat):Int)*(((N+1:Nat):Int)*γ*v.2 i j-2*d i*d j)|:O)<=(8*(N:O)^2+1)*(((N:O)+1)*|(γ:O)| *|(v.2 i j:O)| +2*|(d i:O)| *|(d j:O)|):=by
   push_cast [Gr];rw[If (by positivity:(0:O)<8*(N:O)*(N:O)+1)];rw[show 8*(N:O)*(N:O)+1=8*(N:O)^2+1 by ring];refine Ho ?_ (by positivity)
   calc |((N:O)+1)*(γ:O)*(v.2 i j:O)-2*(d i:O)*(d j:O)|
    <=|((N:O)+1)*(γ:O)*(v.2 i j:O)| +|2*(d i:O)*(d j:O)|:=abs_sub _ _
    _=((N:O)+1)*|(γ:O)| *|(v.2 i j:O)| +2*|(d i:O)| *|(d j:O)|:=by
         rw[Gr,Gr,Gr,Gr,If (by positivity:(0:O)<(N:O)+1),
          If (by norm_num:(0:O)<2)]
  have n1:(|((8*N*N+1:Nat):Int)*(((N+1:Nat):Int)*γ*v.2 i j-2*d i*d j)|:O)<((2^(d8 N-1):Int):O):=(by simpa using Fu h6 C);exact_mod_cast n1
 have r4:∀x,dotProduct (x - λi=>(f i:O)) (x - λi=>(f i:O))<=δ^2->dotProduct u (x-c)<=0:=by
  intro x hx;have hl:∀i,|x i-(f i:O)|<=δ:=λi=>by
   have r9:(x i-(f i:O))^2<=δ^2:=by have qa:=Ml (λj _=>Ie (x j-(f j:O))) (X5 i);simpa[dotProduct,sq] using Fr qa hx
   nlinarith [Il (x i-(f i:O)),Gu (x i-(f i:O))]
  have z1:(b9 N:O)/S=1/(2:O)^u3 N:=by unfold b9;dsimp only[S];push_cast;rw[Jl (by positivity) (by positivity),Gb,<- Gm,Mq (Fv r1)]
  have hδ_le_tol:(2*(N:O)+1)*δ<=(b9 N:O)/S:=by
   rw[z1];have hd:2*(N:O)+1<=(2:O)^(N+2):=by
    have:2*N+1<=2^(N+2):=by
     have:N<2^N:=Y2;have:2^(N+2)=4*2^N:=by rw[Gm];ring
     omega
    exact_mod_cast this
   calc (2*(N:O)+1)*(1/(2:O)^(7*N*N))
    <=(2:O)^(N+2)/(2:O)^(7*N*N):=by rw[mul_one_div];exact Ib hd (by positivity)
    _<=(2:O)^(N+2)/(2:O)^(u3 N+N+2):=div_le_div_of_nonneg_left (by positivity) (by positivity) (In (by norm_num) r5)
    _=1/(2:O)^u3 N:=by rw[Jl (by positivity) (by positivity),Gb,<- Gm];congr 1;omega
  refine h9 x (λi=>?_) (λs=>?_);{have C:=Gq.mp (hl i);have qr:(0:O)<=(f i:O):=Nh _;have qq:(f i:O)<=(m:O):=(by exact_mod_cast w4 i);have hδ_tol:δ<=(b9 N:O)/S:=(by nlinarith);constructor <;> linarith}
  {
 have w1:(∑i:F N,(M s i:O)*x i)-(b s:O)=∑i:F N,(M s i:O)*(x i-(f i:O)):=by
  have qi:(b s:O)=∑i:F N,(M s i:O)*(f i:O):=by have:=Hf (Int.cast:Int->O) (w5 s);simpa using this.symm
  rw[qi,<- Ar];exact X7 rfl (λi _=>by ring)
 rw[w1]
 calc |∑i:F N,(M s i:O)*(x i-(f i:O))|
  <=∑i:F N,|(M s i:O)*(x i-(f i:O))|:=Ac _ _
  _<=∑_i:F N,2*δ:=Z5 (λi _=>by
       rw[Gr];have qc:|(M s i:O)|<=2:=by rw[<-Kr,Fb,Kh];exact_mod_cast hM s i
       exact Ii qc (hl i) (Gu _) (by norm_num))
  _=2*(N:O)*δ:=by simp;ring
  _<=(b9 N:O)/S:=by nlinarith}
 set st':=p7 m M b v;have h8:st'=(λi=>v.1 i-tdiv (d i*((2^(2*b7 N):Nat):Int)) (((N+1:Nat):Int)*(e:Int)),λi j=>tdiv (((8*N*N+1:Nat):Int)*(((N+1:Nat):Int)*γ*v.2 i j-2*d i*d j)) (8*((N*N-1:Nat):Int)*((N+1:Nat):Int)*γ)):=by dsimp only[st',p7];have hγle:¬ γ<=0:=not_le.mpr hγ_pos;have j0:e≠0:=Nq U;simp[sep,hT,a,d,γ,hγle,e,j0]
 set P':Mx (F N) (F N) O:=λi j=>(st'.2 i j:O)/S;set c':F N->O:=λi=>(st'.1 i:O)/S;have u2:P'.IsHermitian:=d7 (by
  ext i j;rw[Et];exact Hf (λz:Int=>(z:O)/S) (k2 j i))
 have hγR_pos:0<dotProduct u (P.mulVec u):=Ft (Ix hδ_pos) hγ_ge_R;have T:∀i,(d i:O)/S=P.mulVec u i:=λi=>by simp[d,P,u,Matrix.mulVec,dotProduct,Jw];exact X7 rfl (λj _=>by ring)
 have l0:∀i,|c' i-(c i-P.mulVec u i/(((N:O)+1)*sqrt (dotProduct u (P.mulVec u))))|<=2/S:=by
  intro i;have r2:c' i=c i-(tdiv (d i*((2^(2*b7 N):Nat):Int)) (((N+1:Nat):Int)*(e:Int)):O)/S:=(by simp[c',c,h8,sub_div]);rw[r2];have e1:0<((N+1:Nat):Int)*(e:Int):=Hu (by positivity) D;have Y:=D5 (d i*((2^(2*b7 N):Nat):Int)) (((N+1:Nat):Int)*(e:Int)) e1;have e0:(e:O)<=sqrt (dotProduct u (P.mulVec u))*S^2:=by
   have r9:(e:O)^2<=dotProduct u (P.mulVec u)*S^4:=by
    have C:(e:Nat)^2<=γ.toNat*2^(3*b7 N):=Nw _;have h2:(e:O)^2<=(γ:O)*(2:O)^(3*b7 N):=by have hγn:(γ.toNat:O)=(γ:O):=(by exact_mod_cast Aa (Fv hγ_pos));rw[<-hγn];exact_mod_cast C
    rw[<-hγ_real];have I:(2:O)^(3*b7 N)=S^3:=by dsimp[S];rw[<-Gn,Fx]
    rw[I] at h2;field_simp [Hv r];linarith
   have hi:(sqrt (dotProduct u (P.mulVec u))*S^2)^2=dotProduct u (P.mulVec u)*S^4:=by rw[Go,Eu (Fv hγR_pos)];ring
   nlinarith [Hs (e:O),show (0:O)<=sqrt (dotProduct u (P.mulVec u))*S^2 by positivity]
  have e2:sqrt (dotProduct u (P.mulVec u))*S^2<(e:O)+1:=by
   have C:γ.toNat*2^(3*b7 N)<(e+1)^2:=by have:=Nat.lt_succ_sqrt (γ.toNat*2^(3*b7 N));rwa[sq]
   have h2:dotProduct u (P.mulVec u)*S^4<((e:O)+1)^2:=by
    have hγn:(γ.toNat:O)=(γ:O):=(by exact_mod_cast Aa (Fv hγ_pos));have h3:(γ:O)*(2:O)^(3*b7 N)<((e:O)+1)^2:=by rw[<-hγn];exact_mod_cast C
    rw[<-hγ_real];have I:(2:O)^(3*b7 N)=S^3:=by dsimp[S];rw[<-Gn,Fx]
    rw[I] at h3;field_simp [Hv r];linarith
   have hi:(sqrt (dotProduct u (P.mulVec u))*S^2)^2=dotProduct u (P.mulVec u)*S^4:=by rw[Go,Eu (Fv hγR_pos)];ring
   nlinarith [show (0:O)<=sqrt (dotProduct u (P.mulVec u))*S^2 by positivity]
  have v0:(1/2)*sqrt (dotProduct u (P.mulVec u))*S^2<=(e:O):=by
   have C:2<=sqrt (dotProduct u (P.mulVec u))*S^2:=by
    have hδS:2<=δ*S^2:=by
     have:2*2^(7*N*N)<=2^(2*b7 N):=by rw[<-Gl];exact Y1 (by omega) (by unfold b7;nlinarith)
     have hR:2*(2:O)^(7*N*N)<=S^2:=by dsimp[S];rw[<-Gn,Fx (b7 N) 2];exact_mod_cast this
     dsimp[δ];rw[one_div_mul_eq_div,Ic (by positivity)];exact hR
    have r9:δ<=sqrt (dotProduct u (P.mulVec u)):=by rw[<-Real.sqrt_sq (Fv hδ_pos)];exact Real.sqrt_le_sqrt hγ_ge_R
    nlinarith [Hs S]
   linarith
  have he:|(d i:O)*S/(((N:O)+1)*(e:O))-P.mulVec u i/(((N:O)+1)*sqrt (dotProduct u (P.mulVec u)))|<=1/S:=by
   rw[<-T i];have j2:((N:O)+1)*(e:O)≠0:=(by positivity);have hg:((N:O)+1)*sqrt (dotProduct u (P.mulVec u))≠0:=(by positivity);have w1:(d i:O)*S/(((N:O)+1)*(e:O))-(d i:O)/S/(((N:O)+1)*sqrt (dotProduct u (P.mulVec u)))=((d i:O)/S)*(sqrt (dotProduct u (P.mulVec u))*S^2-(e:O))/(((N:O)+1)*(e:O)*sqrt (dotProduct u (P.mulVec u))):=(by field_simp [Hv r,j2,hg]);rw[w1,Jg,Gr,Jg,If r,
    If (by positivity:(0:O)<((N:O)+1)*(e:O)*sqrt (dotProduct u (P.mulVec u)))]
   have e6:|(d i:O)| / S*|sqrt (dotProduct u (P.mulVec u))*S^2-(e:O)|<=2*(N:O)*(2:O)^(2704*N*N):=by
    have ha:|sqrt (dotProduct u (P.mulVec u))*S^2-(e:O)|<=1:=by rw[Gq];constructor <;> linarith only[e0,e2]
    have hb:|(d i:O)| / S<=2*(N:O)*(2:O)^(2704*N*N):=by
     rw[div_le_iff₀ r];have I:(2:O)^(2704*N*N)*S=(2:O)^(5504*N*N):=by dsimp[S];rw[<-Gm];congr 1;unfold b7;ring
     rw[Fz,I];exact K i
    calc |(d i:O)| / S*|sqrt (dotProduct u (P.mulVec u))*S^2-(e:O)|
     <=(2*(N:O)*(2:O)^(2704*N*N))*1:=Ii hb ha (Gu _) (by positivity)
     _=2*(N:O)*(2:O)^(2704*N*N):=Gc _
   have e9:(1/2)*δ^2*S^2<=((N:O)+1)*(e:O)*sqrt (dotProduct u (P.mulVec u)):=by
    have C:(1/2)*dotProduct u (P.mulVec u)*S^2<=(e:O)*sqrt (dotProduct u (P.mulVec u)):=by
     calc (1/2)*dotProduct u (P.mulVec u)*S^2
      =(1/2)*(sqrt (dotProduct u (P.mulVec u))*sqrt (dotProduct u (P.mulVec u)))*S^2:=by rw[Ok (Fv hγR_pos)]
      _=((1/2)*sqrt (dotProduct u (P.mulVec u))*S^2)*sqrt (dotProduct u (P.mulVec u)):=by ring
      _<=(e:O)*sqrt (dotProduct u (P.mulVec u)):=Hp v0 (Fv (Ev.mpr hγR_pos))
    have h2:(1/2)*δ^2*S^2<=(1/2)*dotProduct u (P.mulVec u)*S^2:=Hp (Ho hγ_ge_R (by norm_num)) (Hs S)
    calc (1/2)*δ^2*S^2<=(e:O)*sqrt (dotProduct u (P.mulVec u)):=Fr h2 C
     _=1*((e:O)*sqrt (dotProduct u (P.mulVec u))):=(Gb _).symm
     _<=((N:O)+1)*((e:O)*sqrt (dotProduct u (P.mulVec u))):=Hp (by linarith) (by positivity)
     _=((N:O)+1)*(e:O)*sqrt (dotProduct u (P.mulVec u)):=by ring
   rw[Iu (by positivity) r,Gb];have hf:2*(N:O)*(2:O)^(2704*N*N)*S<=(1/2)*δ^2*S^2:=by
    have l6:4*N*2^(2704*N*N)*2^(14*N*N)<=2^b7 N:=by
     have qj:4*N<=2^(2+N):=by
      calc 4*N=2^2*N:=by norm_num
       _<=2^2*2^N:=Cr _ (Fv Y2)
       _=2^(2+N):=(Gm 2 _ _).symm
     calc 4*N*2^(2704*N*N)*2^(14*N*N)
      <=2^(2+N)*2^(2704*N*N)*2^(14*N*N):=Y5 _ (Y5 _ qj)
      _=2^(2+N+2704*N*N+14*N*N):=by rw[<-Gm,<- Gm]
      _<=2^b7 N:=Y1 (by omega) (by unfold b7;nlinarith)
    have hR:4*(N:O)*(2:O)^(2704*N*N)*(2:O)^(14*N*N)<=S:=by dsimp[S];exact_mod_cast l6
    have hδ2:δ^2=1/(2:O)^(14*N*N):=by dsimp[δ];rw[Ji,Jh,<- Gn];congr 2;ring
    rw[hδ2];have c0:2*(N:O)*(2:O)^(2704*N*N)<=(1/2)*(1/(2:O)^(14*N*N))*S:=by
     rw[show (1/2:O)*(1/(2:O)^(14*N*N))*S=S/(2*(2:O)^(14*N*N)) by ring,
      Ic (by positivity)]
     linarith
    have qu:=Hp c0 (Fv r);linarith [show (1/2:O)*(1/(2:O)^(14*N*N))*S*S=
     (1/2)*(1/(2:O)^(14*N*N))*S^2 by ring]
   exact Fr (Hp e6 (Fv r)) (Fr hf e9)
  have s0:c i-(tdiv (d i*((2^(2*b7 N):Nat):Int)) (((N+1:Nat):Int)*(e:Int)):O)/S-(c i-P.mulVec u i/(((N:O)+1)*sqrt (dotProduct u (P.mulVec u))))= -((tdiv (d i*((2^(2*b7 N):Nat):Int)) (((N+1:Nat):Int)*(e:Int)):O)-(d i:O)*S^2/(((N:O)+1)*(e:O)))/S-((d i:O)*S/(((N:O)+1)*(e:O))-P.mulVec u i/(((N:O)+1)*sqrt (dotProduct u (P.mulVec u)))):=by field_simp [Hv r];ring
  rw[s0];have qg:|((tdiv (d i*((2^(2*b7 N):Nat):Int)) (((N+1:Nat):Int)*(e:Int)):O)-(d i:O)*S^2/(((N:O)+1)*(e:O)))|<=1:=by
   have I:(2:O)^(2*b7 N)=S^2:=by dsimp[S];rw[<-Gn,Fx (b7 N) 2]
   push_cast at Y;simpa[I] using Y
  have h6:=abs_sub
   (-((tdiv (d i*((2^(2*b7 N):Nat):Int)) (((N+1:Nat):Int)*(e:Int)):O)-(d i:O)*S^2/(((N:O)+1)*(e:O)))/S)
   ((d i:O)*S/(((N:O)+1)*(e:O))-P.mulVec u i/(((N:O)+1)*sqrt (dotProduct u (P.mulVec u))))
  rw[Jg,Gs,If r] at h6;have qd:|((tdiv (d i*((2^(2*b7 N):Nat):Int)) (((N+1:Nat):Int)*(e:Int)):O)-(d i:O)*S^2/(((N:O)+1)*(e:O)))| / S<=1/S:=Ib qg (Fv r);linarith [show 1/S+1/S=2/S by ring]
 have e7:let nR:O:=(N:O)
  let qe:=(nR^2/(nR^2-1))•(P-(2/((nR+1)*dotProduct u (P.mulVec u)))•
   Matrix.of (λi j=>P.mulVec u i*P.mulVec u j))
  ∀i j,|P' i j-(1+1/(8*nR^2))*qe i j|<=1/S:=by
  dsimp only;intro i j;set Q:Int:=8*((N*N-1:Nat):Int)*((N+1:Nat):Int)*γ;set V:Int:=((8*N*N+1:Nat):Int)*(((N+1:Nat):Int)*γ*v.2 i j-2*d i*d j);have X:1<=N*N:=(by nlinarith);have w2:0<Q:=by
   have C:0<((N*N-1:Nat):Int):=by have:4<=N*N:=(by nlinarith);omega
   have h2:0<((N+1:Nat):Int):=(by positivity);dsimp[Q];exact Hu (Hu (Hu (by norm_num) C) h2) hγ_pos
  have Y:=D5 V Q w2;have r0:P' i j=(tdiv V Q:O)/S:=(by simp[P',h8,V,Q]);have r8:(V:O)/(Q:O)/S=(1+1/(8*(N:O)^2))*(((N:O)^2/((N:O)^2-1))*(P i j-2/(((N:O)+1)*dotProduct u (P.mulVec u))*(P.mulVec u i*P.mulVec u j))):=by
   rw[<-hγ_real,<- T i,<- T j];have i0:(Q:O)=8*((N:O)^2-1)*((N:O)+1)*(γ:O):=by dsimp[Q];push_cast [Nv X];ring
   have z0:(V:O)=(8*(N:O)^2+1)*(((N:O)+1)*(γ:O)*(v.2 i j:O)-2*(d i:O)*(d j:O)):=by dsimp[V];push_cast;ring
   rw[i0,z0];dsimp[P];have qk:(N:O)≠0:=(by exact_mod_cast (show N≠0 by omega));have u1:(N:O)^2-1≠0:=(by nlinarith);have j1:(N:O)+1≠0:=(by positivity);have hγ0:(γ:O)≠0:=Hv hγ_posR;field_simp [qk,u1,j1,hγ0,Hv r]
  rw[r0];simp only[Er,Ep,Es,Hc];rw[<-r8,<- sub_div,Jg,If r];exact Ib Y (Fv r)
 rcases I0 hN w0 hH l5 e5 B hδ_pos (by positivity) (by positivity)
  L r4 r7 r6 l8 u2 l0 e7 with
  ⟨H',hy,a0,f1,l2,m0,b1,l9⟩
 refine ⟨hγ_pos,c1,hγ_lt,hγ_sqrt_lt,D,l7,e3,e4,v1,H',hy,a0,f1,l2,m0,b1,λw=>?_⟩
 have C:=l9 w;have h2:=s1 w
 calc dotProduct w (P'.mulVec w)<=(1+3/(N:O)^2)*dotProduct w (P.mulVec w):=C
  _<=(1+3/(N:O)^2)*((1+3/(N:O)^2)^t*(4*(N:O)^4)*dotProduct w w):=Ho h2 (by positivity)
  _=(1+3/(N:O)^2)^(t+1)*(4*(N:O)^4)*dotProduct w w:=by rw[Gl];ring
lemma N7 {N R0:Nat}(hN:2<=N)(m:Nat)(hm:m<=N)(M:F R0->F N->Int)(hM:∀s i,(M s i).natAbs<=2)(b:F R0->Int)(e:F N->Nat)(D:∀i,e i<=m)(A:∀s,(∑i:F N,M s i*(e i:Int))=b s)(l4:∀u:F N->O,(∀i,0<=u i)->(∀s,(∑i:F N,(M s i:O)*u i)=(b s:O))->∀i,u i=(e i:O)):(∀i,J1 N ((p8 m M b).1 i)=e i)/\(∀i,0<(p8 m M b).1 i+((2^(b7 N-1):Nat):Int))/\(∀i,|(p8 m M b).1 i+((2^(b7 N-1):Nat):Int)| < (2^(d8 N-1):Int))/\(∀t < y2 N,
 let st:=(List.range t).foldl (λst _=>p7 m M b st) (B7 N)
 (∀i,|st.1 i|<=(2^(5504*N*N):Int))/\(∀i j,|st.2 i j| < (2^(d8 N-1):Int))/\
 (let sep:=k0 m M b st.1
  sep.1=true->
   let a:=sep.2;let d:F N->Int:=λi=>∑j:F N,st.2 i j*a j
   let γ:=∑i:F N,a i*d i
   0<γ/\(∀i,|d i| < (2^(d8 N-1):Int))/\|γ| < (2^(d8 N-1):Int)/\(γ.toNat*2^(3*b7 N)<2^(d8 N))/\0<(Nat.sqrt (γ.toNat*2^(3*b7 N)):Int)/\(∀i,|d i*((2^(2*b7 N):Nat):Int)| < (2^(d8 N-1):Int))/\
   |((N+1:Nat):Int)*(Nat.sqrt (γ.toNat*2^(3*b7 N)):Int)| < (2^(d8 N-1):Int)/\
   |8*((N*N-1:Nat):Int)*((N+1:Nat):Int)*γ| < (2^(d8 N-1):Int)/\
   (∀i j,|((8*N*N+1:Nat):Int)*(((N+1:Nat):Int)*γ*st.2 i j-2*d i*d j)| < (2^(d8 N-1):Int)))):=by
 rcases K2 hN with ⟨a1,e4,_,_,e5,_⟩;set S:O:=(2:O)^b7 N;have g:0<S:=(by positivity);set δ:O:=1/(2:O)^(7*N*N);have hδ_pos:0<δ:=(by positivity);have v:(0:O)<4*(N:O)^4:=(by positivity);let f (t:Nat):=(List.range t).foldl (λst _=>p7 m M b st) (B7 N);have w4:∀t,f (t+1)=p7 m M b (f t):=λt=>by dsimp only[f];rw[Lm,Ck];rfl
 have k2:∀t ≤ y2 N,(∀i j,(f t).2 i j=(f t).2 j i)/\
  (let P:Mx (F N) (F N) O:=λi j=>((f t).2 i j:O)/S
   let c:F N->O:=λi=>((f t).1 i:O)/S
   ∃H:Mx (F N) (F N) O,H.IsHermitian/\P*H=1/\H*P=1/\(∀y,0<=dotProduct y (H.mulVec y))/\(∀x,dotProduct (x - λi=>(e i:O)) (x - λi=>(e i:O))<=δ^2->dotProduct (x-c) (H.mulVec (x-c))<=1)/\(∀w,dotProduct w (P.mulVec w)<=(1+3/(N:O)^2)^t*(4*(N:O)^4)*dotProduct w w)/\((k0 m M b (f t).1).1=true->
    P.det<=exp (-(t:O)/(32*(N:O)))*(4*(N:O)^4)^N)):=by
  intro t
  induction t with
  | zero=>
   intro _;have r4:∀i j,(f 0).2 i j=(f 0).2 j i:=λi j=>by simp[f,B7,eq_comm]
   set P0:Mx (F N) (F N) O:=λi j=>((f 0).2 i j:O)/S;have e2:P0=(4*(N:O)^4)•(1:Mx (F N) (F N) O):=by ext i j;simp only[P0,f,B7,List.range_zero,Cj,Er,Matrix.one_apply,Hc];split_ifs;{push_cast;dsimp[S];field_simp [Hv g]};{simp}
   change (∀i j,(f 0).2 i j=(f 0).2 j i)/\
    let c:=λi=>((f 0).1 i:O)/S
    ∃H:Mx (F N) (F N) O,
     H.IsHermitian/\P0*H=1/\H*P0=1/\(∀y,0<=dotProduct y (H.mulVec y))/\
     (∀x,dotProduct (x - λi=>(e i:O)) (x - λi=>(e i:O))<=δ^2->dotProduct (x-c) (H.mulVec (x-c))<=1)/\
     (∀w,dotProduct w (P0.mulVec w)<=(1+3/(N:O)^2)^0*(4*(N:O)^4)*dotProduct w w)/\
     ((k0 m M b (f 0).1).1=true->P0.det<=exp (-(0:Nat)/(32*(N:O)))*(4*(N:O)^4)^N)
   refine ⟨r4,(4*(N:O)^4)⁻¹•(1:Mx (F N) (F N) O),?_,?_,?_,?_,?_,?_,?_⟩;{exact d7 (by rw[Kf,Lj])};{rw[e2,Kd,Ke,Ja,mul_inv_cancel₀ (Hv v),Jf,Nm]};{rw[e2,Kd,Ke,Ja,It (Hv v),Jf,Nm]};{intro y;simp only[Ai,Aj,Hy,Hc];exact Hq (Iq.mpr (Fv v)) (Bf (λi _=>Ie (y i)))}
   {
 intro x hx;have e8:(λi:F N=>((f 0).1 i:O)/S)=0:=by funext i;simp[f,B7]
 rw[e8,sub_zero];simp only[Ai,Aj,Hy,Hc];have r9:dotProduct x x<=4*(N:O)^4:=by
  have V:∀i,(x i)^2<=2*(e i:O)^2+2*(x i-(e i:O))^2:=λi=>by nlinarith [Hs (x i-2*(e i:O))]
  have a2:∑i:F N,(e i:O)^2<=(N:O)^3:=by
   calc ∑i:F N,(e i:O)^2<=∑_i:F N,(N:O)^2:=
         Z5 (λi _=>by
          have:(e i:O)<=(N:O):=(by exact_mod_cast Fr (D i) hm);nlinarith [show (0:O)<=(e i:O) by positivity])
    _=(N:O)^3:=by simp;ring
  have hδ1:δ^2<=1:=by dsimp[δ];rw[Ji,Jh,div_le_one (by positivity)];exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  have i0:dotProduct x x<=2*(N:O)^3+2*δ^2:=by
   calc dotProduct x x=∑i:F N,(x i)^2:=by simp[dotProduct,sq]
    _<=∑i:F N,(2*(e i:O)^2+2*(x i-(e i:O))^2):=Z5 (λi _=>V i)
    _=2*(∑i:F N,(e i:O)^2)+2*dotProduct (x - λi=>(e i:O)) (x - λi=>(e i:O)):=by simp[Aq,<- Z1,dotProduct,sq]
    _<=2*(N:O)^3+2*δ^2:=by linarith
  have j1:(2:O)<=(N:O):=(by exact_mod_cast hN);nlinarith
 rw[inv_mul_le_iff₀ v,Gc];exact r9}
   {intro w;rw[e2];simp[Ai,Aj,Hy]};{intro _;rw[e2,Matrix.det_smul,Ka,Matrix.det_one,Gc];simp}
  | succ t ih=>
   intro i1;rcases ih (by omega) with ⟨Q,H,hH,w2,w3,n,B,h0,e6⟩;have T:=P6 hN m hm M hM b e D A t (by omega) (f t) Q
    ⟨H,hH,w2,w3,n,B,h0⟩
   rw[w4 t];refine ⟨T.1,?_⟩
   cases Y:(k0 m M b (f t).1).1
   {
 have d0:p7 m M b (f t)=f t:=T.2.2.2.1 Y;rw[d0];refine ⟨H,hH,w2,w3,n,B,λw=>?_,λhT=>by rw[Y] at hT;exact Hh hT (by decide)⟩
 have V:=h0 w;have r0:0<=dotProduct w w:=Bf (λi _=>Ie (w i));have u0:(1+3/(N:O)^2)^t<=(1+3/(N:O)^2)^(t+1):=In (by linarith [show (0:O)<=3/(N:O)^2 by positivity]) (by omega);exact Fr V (Hp (Hp u0 (by positivity)) r0)}
   {
 rcases T.2.2.2.2 Y with ⟨_,_,_,_,_,_,_,_,_,H',b0,r8,l7,v0,e1,l1,l9⟩;refine ⟨H',b0,r8,l7,v0,e1,l9,λ_=>?_⟩
 have l8:=e6 Y;have E:=Fr l1 (Ho l8 (Fv (Ew _)));rw[<-Fz,<- Ex] at E;have w5: -1/(32*(N:O))+ -(t:O)/(32*(N:O))= -((t+1:Nat):O)/(32*(N:O)):=by push_cast;ring
 rwa[w5] at E}
 have w1:=k2 (y2 N) Hi;have W:(k0 m M b (p8 m M b).1).1=false:=by
  by_contra c2;have hT:(k0 m M b (f (y2 N)).1).1=true:=Ll c2;rcases w1 with ⟨r5,H,hH,w2,w3,n,B,_,l6⟩;set PF:Mx (F N) (F N) O:=λi j=>((f (y2 N)).2 i j:O)/S;have m0:PF.IsHermitian:=d7 (by
   ext i j;rw[Et];exact Hf (λz:Int=>(z:O)/S) (r5 j i))
  have j2:=(d9 m0 hH w2 w3 n hδ_pos B).2.2;have hb:=l6 hT;linarith
 have b1:∀s,(∀i,M s i=0)->b s=0:=λs z2=>by rw[<-A s];exact An (λi _=>by simp[z2 i])
 rcases (I5 m M hM b b1 (p8 m M b).1).1 W with ⟨e3,U⟩;set t0:O:=(b9 N:O)/S;have X:t0=1/(2:O)^u3 N:=by dsimp only[t0,b9,S];push_cast;rw[Jl (by positivity) (by positivity),Gb,<- Gm,Mq (Fv e4)]
 set C:F N->O:=λi=>((p8 m M b).1 i:O)/S;set I:F N->O:=λi=>max (C i) 0;have e9:∀i,0<=I i:=λi=>le_max_right _ _;have L:0<=t0:=by rw[X];positivity
 have K:∀i,|I i-C i|<=t0:=λi=>by
  have l5: -t0<=C i:=by have V: -(b9 N:O)<=((p8 m M b).1 i:O):=(by exact_mod_cast (e3 i).1);have:=Ib V (Fv g);simpa[C,t0,Jo] using this
  by_cases e8:0<=C i;{simp[I,max_eq_left e8];exact L};{simp[I,max_eq_right (le_of_not_ge e8)];rw[abs_of_neg (by linarith)];linarith}
 have e7:∀s,|(∑i:F N,(M s i:O)*I i)-(b s:O)|<=(2*(N:O)+1)*t0:=by
  intro s;have s0:|(∑i:F N,(M s i:O)*C i)-(b s:O)|<=t0:=by
   have V:|((∑i:F N,M s i*(p8 m M b).1 i:Int):O)-(b s:O)*S|<=(b9 N:O):=by have:=U s;have r6:(|(∑i:F N,M s i*(p8 m M b).1 i)-b s*((2^b7 N:Nat):Int)|:O)<=(b9 N:O):=(by exact_mod_cast this);simpa[S] using r6
   have k1:=Ib V (Fv g);have y0:((∑i:F N,(M s i:O)*((p8 m M b).1 i:O))-(b s:O)*S)/S=(∑i:F N,(M s i:O)*C i)-(b s:O):=by rw[sub_div,mul_div_cancel_right₀ _ (Hv g),Jw];congr 1;exact X7 rfl (λi _=>by dsimp[C];ring)
   simp only[Nu,Mv] at k1;have l3:|((∑i:F N,(M s i:O)*((p8 m M b).1 i:O))-(b s:O)*S)/S|<=t0:=by rw[Jg,If g];exact k1
   rwa[y0] at l3
  have r1:(∑i:F N,(M s i:O)*I i)-(b s:O)=((∑i:F N,(M s i:O)*C i)-(b s:O))+∑i:F N,(M s i:O)*(I i-C i):=by have:(∑i:F N,(M s i:O)*(I i-C i))=(∑i:F N,(M s i:O)*I i) - ∑i:F N,(M s i:O)*C i:=(by simp only[Jm,Ar]);linarith
  rw[r1];have a0:|∑i:F N,(M s i:O)*(I i-C i)|<=2*(N:O)*t0:=by
   calc |∑i:F N,(M s i:O)*(I i-C i)|
    <=∑i:F N,|(M s i:O)*(I i-C i)|:=Ac _ _
    _<=∑_i:F N,2*t0:=Z5 (λi _=>by
         rw[Gr];have b2:|(M s i:O)|<=2:=by rw[<-Kr,Fb,Kh];exact_mod_cast hM s i
         exact Ii b2 (K i) (Gu _) (by norm_num))
    _=2*(N:O)*t0:=by simp;ring
  have z1:=abs_add_le ((∑i:F N,(M s i:O)*C i)-(b s:O))
   (∑i:F N,(M s i:O)*(I i-C i))
  linarith
 have l0:=O0 M hM (λi=>(e i:O)) (λi=>Nh _)
  (λu r2 r3=>funext (l4 u r2 (λs=>by
   have r7:(b s:O)=∑i:F N,(M s i:O)*(e i:O):=by have:=Hf (Int.cast:Int->O) (A s);simpa using this.symm
   rw[r7];exact r3 s)))
  I ((2*(N:O)+1)*t0) (Hq (by positivity) L)
  (λi=>Fr (neg_nonpos.mpr (Hq (by positivity) L)) (e9 i)) (λs=>by
   have r7:(b s:O)=∑i:F N,(M s i:O)*(e i:O):=by have:=Hf (Int.cast:Int->O) (A s);simpa using this.symm
   rw[<-r7];exact e7 s)
 have R:∀i,|C i-(e i:O)| < 1/4:=λi=>by
  have V:=l0 i;have h2:=K i;have z1:|C i-(e i:O)|<=|I i-C i| +|I i-(e i:O)|:=by have:C i-(e i:O)=(I i-(e i:O))-(I i-C i):=(by ring);rw[this];linarith [abs_sub (I i-(e i:O)) (I i-C i)]
  have f2:(1+(2:O)^(2*(N+1)*(N+1))*(2*(N:O)+1))*t0<1/4:=by
   rw[X,mul_one_div,div_lt_div_iff₀ (by positivity) (by norm_num)];have v2:2*N+2<2^(N+2):=by
    have:N<2^N:=Y2;have:2^(N+2)=4*2^N:=by rw[Gm];ring
    omega
   have e0:(1+2^(2*(N+1)*(N+1))*(2*N+1))*4<2^u3 N:=by
    have i2:1+2^(2*(N+1)*(N+1))*(2*N+1)<=2^(2*(N+1)*(N+1))*(2*N+2):=by have:1<=2^(2*(N+1)*(N+1)):=Dh;nlinarith
    have j0:2^(2*(N+1)*(N+1))*(2*N+2)<2^(2*(N+1)*(N+1))*2^(N+2):=Nj v2 (by positivity);have hc:2^(2*(N+1)*(N+1))*2^(N+2)*4=2^u3 N:=by rw[show (4:Nat)=2^2 by rfl,<- Gm,<- Gm];unfold u3;congr 1
    omega
   have hR:(1+(2:O)^(2*(N+1)*(N+1))*(2*(N:O)+1))*4<(2:O)^u3 N:=(by exact_mod_cast e0);linarith
  linarith
 have k:(∀i,J1 N ((p8 m M b).1 i)=e i)/\(∀i,0<(p8 m M b).1 i+((2^(b7 N-1):Nat):Int))/\(∀i,|(p8 m M b).1 i+((2^(b7 N-1):Nat):Int)| < (2^(d8 N-1):Int)):=by
  have hd:2<=b7 N:=by unfold b7;nlinarith
  have c1:((2^b7 N:Nat):Int)=2*((2^(b7 N-1):Nat):Int):=by
   have V:2^b7 N=2*2^(b7 N-1):=by
    have:b7 N=(b7 N-1)+1:=by omega
    conv_lhs=>rw[this,Gl]
   exact_mod_cast V
  have r:∀i,((e i:Int)*((2^b7 N:Nat):Int))<(p8 m M b).1 i+((2^(b7 N-1):Nat):Int)/\(p8 m M b).1 i+((2^(b7 N-1):Nat):Int)<((e i+1:Nat):Int)*((2^b7 N:Nat):Int):=by
   intro i;rcases Iv.mp (R i) with ⟨l5,l2⟩;have V: -((1/4:O)*S)<((p8 m M b).1 i:O)-(e i:O)*S:=by have:=Id l5 g;dsimp[C] at this;field_simp [Hv g] at this;linarith
   have h2:((p8 m M b).1 i:O)-(e i:O)*S<(1/4:O)*S:=by have:=Id l2 g;dsimp[C] at this;field_simp [Hv g] at this;linarith
   have u1:S=2*(2:O)^(b7 N-1):=by have:((2^b7 N:Nat):O)=2*((2^(b7 N-1):Nat):O):=(by exact_mod_cast c1);push_cast at this;simpa[S] using this
   dsimp only[S] at V h2 u1;constructor
   {
 have u2:((e i:Int)*((2^b7 N:Nat):Int):O)<(((p8 m M b).1 i+((2^(b7 N-1):Nat):Int):Int):O):=by push_cast;linarith
 exact_mod_cast u2}
   {
 have s1:(((p8 m M b).1 i+((2^(b7 N-1):Nat):Int):Int):O)<((((e i+1:Nat):Int)*((2^b7 N:Nat):Int)):O):=by push_cast;linarith
 exact_mod_cast s1}
  refine ⟨λi=>?_,λi=>?_,λi=>?_⟩
  {
 rcases r i with ⟨l5,l2⟩;unfold J1;have v1:((p8 m M b).1 i+((2^(b7 N-1):Nat):Int))/((2^b7 N:Nat):Int)=(e i:Int):=by have w0:(0:Int)<((2^b7 N:Nat):Int):=(by positivity);have ha:(e i:Int)<=((p8 m M b).1 i+((2^(b7 N-1):Nat):Int))/((2^b7 N:Nat):Int):=(Int.le_ediv_iff_mul_le w0).mpr (by linarith);have n1:((p8 m M b).1 i+((2^(b7 N-1):Nat):Int))/((2^b7 N:Nat):Int)<(e i:Int)+1:=(Int.ediv_lt_iff_lt_mul w0).mpr (by push_cast at l2 ⊢;linarith);omega
 rw[v1,Km]}
  {have:=(r i).1;have c0:(0:Int)<=(e i:Int)*((2^b7 N:Nat):Int):=(by positivity);linarith}
  {
 have V:=(r i).1;have h2:=(r i).2;have w0:0<(p8 m M b).1 i+((2^(b7 N-1):Nat):Int):=by have c0:(0:Int)<=(e i:Int)*((2^b7 N:Nat):Int):=(by positivity);linarith
 rw[If w0];have z0:(e i+1)*2^b7 N<2^(d8 N-1):=by
  have s2:e i+1<=N+1:=by have:=D i;omega
  have f1:N+1<=2^(N+1):=Fv Y2
  calc (e i+1)*2^b7 N<=2^(N+1)*2^b7 N:=Y5 _ (Fr s2 f1)
   _=2^(N+1+b7 N):=(Gm 2 _ _).symm
   _<2^(d8 N-1):=Ae (by omega) (by have:N+1+b7 N+1<d8 N:=(by unfold d8 q7 b7;nlinarith);omega)
 exact Hj h2 (by exact_mod_cast z0)}
 refine ⟨k.1,k.2.1,k.2.2,λt ht=>?_⟩
 rcases k2 t (Fv ht) with ⟨Q,H,hH,w2,w3,n,B,h0,_⟩;have T:=P6 hN m hm M hM b e D A t ht (f t) Q
  ⟨H,hH,w2,w3,n,B,h0⟩
 refine ⟨T.2.1,T.2.2.1,λhT=>?_⟩
 rcases T.2.2.2.2 hT with ⟨V,h2,h3,h4,h5,h6,h7,h8,h9,_⟩;exact ⟨V,h2,h3,h4,h5,h6,h7,h8,h9⟩
def f9 (w0 w1 L:Nat)(c:Int):G Nat:=b3 w0 w1 L (b5 L c)
lemma f8 (N:Nat)(b:G Z){w0 w1:Nat}(d:w0<N+b.length)(e:w1<N+b.length)(L:Nat)(c:Int):a5 N b L (f9 w0 w1 L c)/\∀x:G J,o b x w0=false->o b x w1=true->a3 ((f9 w0 w1 L c).map (o b x))=b5 L c:=by
 have h:=b6 N b d e L (b5 L c);refine ⟨⟨h.1,h.2.1⟩,λx g f=>?_⟩
 dsimp[f9];rw[h.2.2 x g f,X8 (K8 L c)]
lemma N3 (bs:G J)(k:Nat):a3 (bs.take k)=a3 bs % 2^k:=by
 induction bs generalizing k with
 | nil=>simp[a3]
 | cons b d g=>
  cases k with
  | zero=>simp[a3,Na]
  | succ k=>
   simp only[Mm,a3,g,Gl];have h:a3 d % 2^k<2^k:=Ct _ (by positivity);have i:=Cz (a3 d) (2^k);have f:p5 b+2*a3 d=(2*2^k)*(a3 d/2^k)+(p5 b+2*(a3 d % 2^k)):=by linarith
   conv_rhs=>rw[f,Cy]
   have e:p5 b+2*(a3 d % 2^k)<2*2^k:=by cases b <;> simp[p5] <;> omega
   exact (X8 e).symm
lemma U3 (bs:G J)(k:Nat):a3 (bs.drop k)=a3 bs/2^k:=by have f:bs=bs.take k++bs.drop k:=(Nx k bs).symm;by_cases g:k<=bs.length;{have d:(bs.take k).length=k:=(by simp[g]);have e:=g9 (bs.take k) (bs.drop k);rw[<-f,d] at e;have b:=k3 (bs.take k);rw[d] at b;have h:0<2^k:=(by positivity);rw[e,Cw _ _ h,Cv b,Da]};{have e:bs.drop k=[]:=List.drop_eq_nil_of_le (by omega);rw[e,a3];have b:a3 bs<2^k:=Ft (k3 bs) (Y1 (by omega) (by omega));exact (Cv b).symm}
def q6 (w0:Nat)(b:G Nat)(d:Nat):G Nat:=Ox d w0++b.take (b.length-d)
lemma y3 (N:Nat)(d:G Z){w0:Nat}(h:w0<N+d.length)(L:Nat)(g:G Nat)(b:a5 N d L g)(f:Nat)(i:f<=L):a5 N d L (q6 w0 g f)/\∀x:G J,o d x w0=false->a3 ((q6 w0 g f).map (o d x))=(2^f*a3 (g.map (o d x))) % 2^L:=by
 refine ⟨⟨by simp[q6,b.1];omega,λw e=>by
  simp only[q6,Cc,Z3] at e;rcases e with ⟨_,rfl⟩|e
  {exact h}
  . exact b.2 w (Js e)⟩,λx j=>?_⟩
 rw[q6,Bz,g9,Z0,j,b8,Da,Bv,Ky,N3,b.1,<- Nat.mul_mod_mul_left,<- Gm,Os i]
lemma C8 (N:Nat)(b:G Z){w0:Nat}(f:w0<N+b.length)(L:Nat)(e:G Nat)(g:a5 N b L e)(d:Nat)(h:d<=L)(x:G J)(a:Int)(i:o b x w0=false)(j:a3 (e.map (o b x))=b5 L a):a3 ((q6 w0 e d).map (o b x))=b5 L (a*((2^d:Nat):Int)):=by rw[(y3 N b f L e g d h).2 x i,j,t9,m7,De (2^d),Mi,X8 (K8 L a)]
lemma L5 (N:Nat)(b:G Z){w0:Nat}(h:w0<N+b.length)(L f:Nat)(i:L<=f)(g:G Nat)(d:a5 N b L g):a5 N b f (g++Ox (f-L) w0)/\∀x:G J,o b x w0=false->a3 ((g++Ox (f-L) w0).map (o b x))=a3 (g.map (o b x)):=by
 refine ⟨⟨by simp[d.1];omega,λw e=>by
  simp only[Cc,Z3] at e;rcases e with e|⟨_,rfl⟩
  {exact d.2 w e}
  . exact h⟩,λx j=>?_⟩
 rw[Bz,g9,Z0,j,b8,Db,Z6]
def M8 (w0:Nat)(v:G Nat):G Nat:=[v.getD 1 w0,v.getD 0 w0]
lemma C6 (N:Nat)(b:G Z){w0:Nat}(e:w0<N+b.length)(v:G Nat)(d:a5 N b 2 v):a5 N b 2 (M8 w0 v)/\∀(x:G J) (a:F 3),a3 (v.map (o b x))=a.val->a3 ((M8 w0 v).map (o b x))=(-a).val:=by
 refine ⟨⟨rfl,λw f=>by
  simp only[M8,Cb,Ce,or_false] at f;rcases f with rfl|rfl <;> exact k5 d.2 e⟩,λx a g=>?_⟩
 match j:v with
 | [u0,u1]=>
  simp only[M8,Oe,Of,Ab,By,a3] at g ⊢;cases h:o b x u0 <;> cases i:o b x u1 <;>
   simp only[h,i,p5,X9,↓reduceIte] at g ⊢ <;>
   fin_cases a <;> simp_all <;> decide
 | [] | [_] | _ :: _ :: _ :: _=>have:=d.1;simp at this
lemma Q0 (N:Nat)(b:G Z)(Q:d4 N b)(v:G Nat)(f:a5 N b 2 v):∃gs' v',a9 N b gs'/\gs'.length<=b.length+4/\a5 N gs' 2 v'/\∀x:G J,x.length=N->a3 (v'.map (o gs' x))<3/\(a3 (v.map (o b x))<3->a3 (v'.map (o gs' x))=a3 (v.map (o b x))):=by
 match B:v with
 | [u0,u1]=>
  have r:u0<N+b.length:=f.2 u0 (by simp);have j:u1<N+b.length:=f.2 u1 (by simp);rcases i9 N b Q u0 r with ⟨g,R,D,E⟩;set k:=q8 N b u0;rcases i9 N k.1 g.1 u1 (by omega) with ⟨e,S,A,y⟩;set u:=q8 N k.1 u1;rcases f5 N u.1 e.1 u0 u.2 (by have:=(g.trans e).2.1;omega) A with ⟨h,U,C,I⟩;set i:=i6 N u.1 u0 u.2;rcases f5 N i.1 h.1 k.2 u1 (by have:=(e.trans h).2.1;omega)
   (by have:=(g.trans (e.trans h)).2.1;omega) with ⟨H,T,z,L⟩
  set s:=i6 N i.1 k.2 u1;have n:=g.trans (e.trans (h.trans H));refine ⟨s.1,[i.2,s.2],n,by omega,
   ⟨rfl,λw P=>by simp at P;rcases P with rfl|rfl;have:=H.2.1;omega;exact z⟩,
   λx d=>?_⟩
  have M:o s.1 x i.2=(o b x u0&&!o b x u1):=(by rw[H.2.2 x d i.2 C,I x d,(g.trans e).2.2 x d u0 r,y x d,g.2.2 x d u1 j]);have K:o s.1 x s.2=(!o b x u0&&o b x u1):=(by rw[L x d,(e.trans h).2.2 x d k.2 D,E x d,(g.trans (e.trans h)).2.2 x d u1 j]);simp only[Ab,By,a3,M,K];cases o b x u0 <;> cases o b x u1 <;> simp[p5]
 | [] | [_] | _ :: _ :: _ :: _=>have:=f.1;simp at this
lemma c8 {M:Nat}{α:Type}(b g:Nat)(P:G Z->F M->α->Prop)(f:∀{gsA gsB} (j:F M) (a:α),a9 b gsA gsB->P gsA j a->P gsB j a)(d:G Z)(i:d4 b d)(e:∀(gs:G Z) (j:F M),a9 b d gs->∃gs' a,a9 b gs gs'/\gs'.length<=gs.length+g/\P gs' j a):∃(gs':G Z) (out:F M->α),a9 b d gs'/\gs'.length<=d.length+M*g/\∀j,P gs' j (out j):=by
 induction M generalizing d with
 | zero=>
  exact ⟨d,λj=>Fin.elim0 j,a9.refl i,by simp,λj=>Fin.elim0 j⟩
 | succ M z=>
  rcases e d 0 (a9.refl i) with ⟨s,x,w,B,u⟩;rcases z (λgs j a=>P gs j.succ a) (λj a n A=>f j.succ a n A) s w.1
   (λgs j n=>e gs j.succ (w.trans n)) with ⟨r,h,y,C,v⟩
  refine ⟨r,Fin.cases x h,w.trans y,by rw[Dc];omega,λj=>?_⟩
  refine Fin.cases ?_ ?_ j
  {exact f 0 x y u};{intro k;exact v k}
lemma p0 (b N L g:Nat)(f:G Z)(H:d4 b f)(v:g<b+f.length)(z y:F N->G Nat)(d:∀i,a5 b f L (z i))(h:∀i,a5 b f L (y i)):∃(gs':G Z) (outW:F N->G Nat),a9 b f gs'/\gs'.length<=f.length+N*(4*L)/\(∀i,a5 b gs' L (outW i))/\∀(x:G J) (i:F N),x.length=b->a3 ((outW i).map (o gs' x))=if o f x g then a3 ((z i).map (o f x)) else a3 ((y i).map (o f x)):=by
 rcases c8 (M:=N) (α:=G Nat) b (4*L)
  (λgs' i w=>a5 b gs' L w/\∀x:G J,x.length=b->a3 (w.map (o gs' x))=if o f x g then a3 ((z i).map (o f x)) else a3 ((y i).map (o f x)))
  (λi w E ⟨n,A⟩=>⟨n.m E,λx j=>by rw[a4 E j n.2,A x j]⟩)
  f H
  (λB i e=>by
   rcases g4 b g (z i) (y i) (by rw[(d i).1,(h i).1]) B e.1
    (by have:=e.2.1;omega) ((d i).m e).2 ((h i).m e).2 with
    ⟨I,K,u,D,C⟩
   refine ⟨_,_,I,by rw[K,(d i).1],⟨by rw[u,(d i).1],D⟩,λx j=>?_⟩
   rw[C x j,e.2.2 x j g v,a4 e j (d i).2,a4 e j (h i).2];cases o f x g <;> rfl) with ⟨gs',outW,r,s,k⟩
 exact ⟨gs',outW,r,s,λi=>(k i).1,λx i j=>(k i).2 x j⟩
def j3 (N L:Nat):Nat:=N*(15*L*L)+11*L*N
lemma F9 (d N L w0:Nat)(g:G Z)(Q:d4 d g)(y:w0<d+g.length)(P K:F N->G Nat)(e:∀i,a5 d g L (P i))(n:∀i,a5 d g L (K i)):∃gs' outW,a9 d g gs'/\gs'.length<=g.length+j3 N L/\a5 d gs' L outW/\∀(x:G J) (a b:F N->Int),x.length=d->o g x w0=false->(∀i,a3 ((P i).map (o g x))=b5 L (a i))->(∀i,a3 ((K i).map (o g x))=b5 L (b i))->a3 (outW.map (o gs' x))=b5 L (∑i:F N,a i*b i):=by
 rcases c8 (M:=N) (α:=G Nat) d (15*L*L)
  (λgs' i w=>a5 d gs' L w/\∀(x:G J) (z A:Int),x.length=d->o g x w0=false->a3 ((P i).map (o g x))=b5 L z->a3 ((K i).map (o g x))=b5 L A->a3 (w.map (o gs' x))=b5 L (z*A))
  (λi w X ⟨E,R⟩=>⟨E.m X,λx z A j r C D=>by
   rw[a4 X j E.2,R x z A j r C D]⟩)
  g Q
  (λk i f=>by
   rcases p3 d k f.1 (w0:=w0) (by have:=f.2.1;omega)
    (P i) (K i) (by rw[(e i).1,(n i).1]) ((e i).m f).2 ((n i).m f).2 with
    ⟨em,lm,I,T,W⟩
   refine ⟨_,_,em,by rw[lm,(e i).1],⟨by rw[I,(e i).1],T⟩,λx z A j r C D=>?_⟩
   rw[W x j (by rw[f.2.2 x j w0 y,r]),(e i).1,
    a4 f j (e i).2,a4 f j (n i).2,C,D,t9]) with
  ⟨k,S,s,l1,Y⟩
 have h:∀v∈(Ow N).map S,v.length=L/\∀w∈v,w<d+k.length:=by intro v Q;rcases Ca.mp Q with ⟨i,_,rfl⟩;exact (Y i).1
 rcases z8 d k s.1 (w0:=w0) (by have:=s.2.1;omega)
  L ((Ow N).map S) h with ⟨e2,l2,B,U,_⟩
 refine ⟨_,_,s.trans e2,by dsimp[j3];simp only[Af,Z9] at l2;omega,
  ⟨B,U⟩,λx a b j r C D=>?_⟩
 let H:G Int:=(Ow N).map (λi=>a i*b i);have V:H.sum=∑i:F N,a i*b i:=by dsimp[H];rw[<-Kv]
 rw[<-V];exact v3 d k s.1 (w0:=w0) (by have:=s.2.1;omega)
  L ((Ow N).map S) H (by simp[H]) h x j (by rw[s.2.2 x j w0 y,r])
  (λi u=>by
   simp only[Af,Z9] at u;simp only[Ch,Ci,H];exact (Y ⟨i,u⟩).2 x (a ⟨i,u⟩) (b ⟨i,u⟩) j r (C ⟨i,u⟩) (D ⟨i,u⟩))
lemma H5 {s X:Nat}(g:s^2<=X)(h:X<(s+1)^2):s=Nat.sqrt X:=by
 have i:(Nat.sqrt X)^2<=X:=Nw X;have f:X<(Nat.sqrt X+1)^2:=by have:=Nat.lt_succ_sqrt X;rwa[<-sq] at this
 by_contra b;rcases Jc b with d|e
 {have:(s+1)^2<=(Nat.sqrt X)^2:=Z7 (by omega) 2;omega};{have:(Nat.sqrt X+1)^2<=s^2:=Z7 (by omega) 2;omega}
lemma F4 {N R0 m:Nat}(R:2<=N)(E:m<=N)(M:F R0->F N->Int)(H:∀s i,(M s i).natAbs<=2)(b:F R0->Int)(I:∀s,|b s|<=2*(N:Int)*(m:Int))(C:F N->Int)(B:∀i,|C i|<=(2^(5504*N*N):Int)):
 let L:=d8 N
 (∀i,|C i| < (2^(L-1):Int))/\
 (|-b9 N| < (2^(L-1):Int))/\
 (|(m:Int)*((2^b7 N:Nat):Int)+b9 N| < (2^(L-1):Int))/\
 (∀s,|∑i:F N,M s i*C i| < (2^(L-1):Int))/\
 (∀s,|b s*((2^b7 N:Nat):Int)+b9 N| < (2^(L-1):Int))/\
 (∀s,|b s*((2^b7 N:Nat):Int)-b9 N| < (2^(L-1):Int)):=by
 set L:=d8 N;have A:1<=L:=by dsimp[L,d8,q7];nlinarith
 have g:N<2^N:=Y2;have d:b9 N<=((2^b7 N:Nat):Int):=by unfold b9;exact_mod_cast Y1 (by omega) (Oi _ _)
 have e:0<=b9 N:=Jy _;have v:∀i,|C i| < (2^(L-1):Int):=λi=>by have x:(2^(5504*N*N):Int)<(2^(L-1):Int):=(by exact_mod_cast Ae (by omega) (by have:5504*N*N+1<L:=(by dsimp[L,d8,q7];nlinarith);omega));exact Fu (B i) x
 have j:|-b9 N| < (2^(L-1):Int):=by rw[Gs,Gp e];have x:((2^b7 N:Nat):Int)<(2^(L-1):Int):=(by exact_mod_cast Ae (by omega) (by have:b7 N+1<L:=(by dsimp[L,d8,q7,b7];nlinarith);omega));exact Fu d x
 have n:2*N*N+1<=2^(2+2*N):=by
  have P:N*N<=2^(2*N):=by
   calc N*N<=2^N*2^N:=Cs (Fv g) (Fv g)
    _=2^(2*N):=by rw[<-Gm];congr 1;omega
  have Q:2^(2+2*N)=4*2^(2*N):=by rw[Gm];ring
  nlinarith
 have f:((2*N*N+1:Nat):Int)*((2^b7 N:Nat):Int)<(2^(L-1):Int):=by
  have h:(2*N*N+1)*2^b7 N<2^(L-1):=by
   calc (2*N*N+1)*2^b7 N<=2^(2+2*N)*2^b7 N:=Y5 _ n
    _=2^(2+2*N+b7 N):=(Gm 2 _ _).symm
    _<2^(L-1):=Ae (by omega) (by have:2+2*N+b7 N+1<L:=(by dsimp[L,d8,q7,b7];nlinarith);omega)
  exact_mod_cast h
 have u:|(m:Int)*((2^b7 N:Nat):Int)+b9 N| < (2^(L-1):Int):=by
  rw[Gp (by positivity)];have w:(m:Int)*((2^b7 N:Nat):Int)+b9 N<=((2*N*N+1:Nat):Int)*((2^b7 N:Nat):Int):=by have D:(m:Int)<=(2*N*N:Int):=(by exact_mod_cast (by nlinarith:m<=2*N*N));have y:b9 N<=(2:Int)^b7 N:=(by exact_mod_cast d);push_cast;nlinarith [show (0:Int)<=(2:Int)^b7 N by positivity]
  exact Fu w f
 have r:∀s,|∑i:F N,M s i*C i| < (2^(L-1):Int):=λs=>by
  have w:|∑i:F N,M s i*C i|<=((2*N:Nat):Int)*(2^(5504*N*N):Int):=by
   calc |∑i:F N,M s i*C i|<=∑i:F N,|M s i*C i|:=Ac _ _
    _<=∑_i:F N,2*(2^(5504*N*N):Int):=Z5 (λi _=>by
         rw[Gr];have z:|M s i|<=2:=by rw[Fb];exact_mod_cast H s i
         exact Ii z (B i) (Gu _) (by norm_num))
    _=((2*N:Nat):Int)*(2^(5504*N*N):Int):=by simp;push_cast;ring
  have h:2*N*2^(5504*N*N)<2^(L-1):=by
   calc 2*N*2^(5504*N*N)<=2^(1+N)*2^(5504*N*N):=by refine Y5 _ ?_;rw[Gm,Gi];omega
    _=2^(1+N+5504*N*N):=(Gm 2 _ _).symm
    _<2^(L-1):=Ae (by omega) (by have:1+N+5504*N*N+1<L:=(by dsimp[L,d8,q7];nlinarith);omega)
  exact Fu w (by exact_mod_cast h)
 have k:∀s,|b s| *((2^b7 N:Nat):Int)+b9 N<(2^(L-1):Int):=λs=>by
  have w:|b s|<=(2*N*N:Int):=by
   have:2*(N:Int)*(m:Int)<=2*(N:Int)*(N:Int):=by have:(m:Int)<=(N:Int):=(by exact_mod_cast E);nlinarith
   exact Fr (I s) (by linarith)
  have K:|b s| *((2^b7 N:Nat):Int)+b9 N<=((2*N*N+1:Nat):Int)*((2^b7 N:Nat):Int):=by have y:b9 N<=(2:Int)^b7 N:=(by exact_mod_cast d);push_cast;nlinarith [show (0:Int)<=(2:Int)^b7 N by positivity]
  exact Fu K f
 refine ⟨v,j,u,r,λs=>?_,λs=>?_⟩;{exact Fu (Fr (abs_add_le _ _) (by rw[Gr,Gp (by positivity:(0:Int)<=((2^b7 N:Nat):Int)),Gp e])) (k s)};{exact Fu (Fr (abs_sub _ _) (by rw[Gr,Gp (by positivity:(0:Int)<=((2^b7 N:Nat):Int)),Gp e])) (k s)}
def j8 (N R0:Nat):Nat:=
 let L:=d8 N
 N*(24*(L+1)+7+2*(N*(4*L)))+
 R0*(j3 N L+23*L+24*(L+1)+7+N*(12*L)+2*(N*(4*L)))
set_option maxHeartbeats 800000 in
lemma L3 (d N R0 m w0 w1:Nat)(hN:2<=N)(hm:m<=N)(Q:G Z)(hv:d4 d Q)(s1:w0<d+Q.length)(a0:w1<d+Q.length)(MW:F R0->F N->G Nat)(K:∀s i,a5 d Q (d8 N) (MW s i))(bW:F R0->G Nat)(hk:∀s,a5 d Q (d8 N) (bW s))(CW:F N->G Nat)(v:∀i,a5 d Q (d8 N) (CW i)):∃(gs':G Z) (flagW:Nat) (aW:F N->G Nat),a9 d Q gs'/\gs'.length<=Q.length+j8 N R0/\flagW<d+gs'.length/\(∀i,a5 d gs' (d8 N) (aW i))/\∀(x:G J) (M:F R0->F N->Int) (b:F R0->Int) (C:F N->Int),x.length=d->o Q x w0=false->o Q x w1=true->(∀s i,(M s i).natAbs<=2)->(∀s,|b s|<=2*(N:Int)*(m:Int))->(∀i,|C i|<=(2^(5504*N*N):Int))->(∀s i,a3 ((MW s i).map (o Q x))=b5 (d8 N) (M s i))->(∀s,a3 ((bW s).map (o Q x))=b5 (d8 N) (b s))->(∀i,a3 ((CW i).map (o Q x))=b5 (d8 N) (C i))->o gs' x flagW=(k0 m M b C).1/\∀i,a3 ((aW i).map (o gs' x))=b5 (d8 N) ((k0 m M b C).2 i):=by
 set L:=d8 N;have ho:1<=L:=by dsimp[L,d8,q7];nlinarith
 have wx:b7 N<=L:=by dsimp[L,d8,q7,b7];nlinarith
 have qa:∀(is:G (F N)) (g:G Z) (fW:Nat) (B:F N->G Nat),a9 d Q g->fW<d+g.length->(∀i,a5 d g L (B i))->∃(gs':G Z) (k2:Nat) (E:F N->G Nat),a9 d g gs'/\gs'.length<=g.length+is.length*(24*(L+1)+7+2*(N*(4*L)))/\k2<d+gs'.length/\(∀i,a5 d gs' L (E i))/\∀(x:G J) (C:F N->Int) (st:J × (F N->Int)),x.length=d->o Q x w0=false->o Q x w1=true->(∀i,|C i|<=(2^(5504*N*N):Int))->(∀i,a3 ((CW i).map (o Q x))=b5 L (C i))->o g x fW=st.1->(∀i,a3 ((B i).map (o g x))=b5 L (st.2 i))->
  let i1:=is.foldl (λ(st:J × (F N->Int)) i=>
   if st.1 then st else if C i < -b9 N then (true,λj=>if j=i then -1 else 0) else if (m:Int)*((2^b7 N:Nat):Int)+b9 N<C i then (true,λj=>if j=i then 1 else 0) else st) st
  o gs' x k2=i1.1/\∀i,a3 ((E i).map (o gs' x))=b5 L (i1.2 i):=by
  intro is
  induction is with
  | nil=>
   intro g fW B f w4 H;exact ⟨g,fW,B,a9.refl f.1,by simp,w4,H,λx C st _ _ _ _ _ hf ha=>⟨hf,ha⟩⟩
  | cons z wo ih=>
   intro g fW B f w4 H;have h5:w0<d+g.length:=by have:=f.2.1;omega
   have w3:w1<d+g.length:=by have:=f.2.1;omega
   have c1:=f8 d g h5 w3 L (-b9 N);have P:=f8 d g h5 w3 L ((m:Int)*((2^b7 N:Nat):Int)+b9 N);rcases B4 d g f.1 h5 w3 (CW z) (f9 w0 w1 L (-b9 N))
    (by rw[(v z).1];exact ho) (by rw[(v z).1,c1.1.1]) ((v z).m f).2 c1.1.2 with
    ⟨U,l1,wf,qt⟩
   set r1:=G6 d g w0 w1 (CW z) (f9 w0 w1 L (-b9 N));rcases B4 d r1.1 U.1 (w0:=w0) (w1:=w1) (by have:=U.2.1;omega) (by have:=U.2.1;omega)
    (f9 w0 w1 L ((m:Int)*((2^b7 N:Nat):Int)+b9 N)) (CW z)
    (by rw[P.1.1];exact ho) (by rw[P.1.1,(v z).1]) (P.1.m U).2 ((v z).m (f.trans U)).2 with
    ⟨I,l2,vr,hi⟩
   set r2:=G6 d r1.1 w0 w1 (f9 w0 w1 L ((m:Int)*((2^b7 N:Nat):Int)+b9 N)) (CW z);rcases i9 d r2.1 I.1 fW (by have:=(U.trans I).2.1;omega) with ⟨Y,l3,wn,vn⟩;set r3:=q8 d r2.1 fW;rcases i9 d r3.1 Y.1 r1.2 (by have:=(I.trans Y).2.1;omega) with ⟨e4,l4,hz,qv⟩;set r4:=q8 d r3.1 r1.2;rcases f5 d r4.1 e4.1 r3.2 r1.2 (by have:=e4.2.1;omega)
    (by have:=(I.trans (Y.trans e4)).2.1;omega) with ⟨e5,l5,qb,qw⟩
   set r5:=i6 d r4.1 r3.2 r1.2;rcases f5 d r5.1 e5.1 r4.2 r2.2 (by have:=e5.2.1;omega)
    (by have:=(Y.trans (e4.trans e5)).2.1;omega) with ⟨e6,l6,hr,qm⟩
   set r6:=i6 d r5.1 r4.2 r2.2;rcases f5 d r6.1 e6.1 r3.2 r6.2 (by have:=(e4.trans (e5.trans e6)).2.1;omega) hr with ⟨e7,l7,hu,qs⟩;set r7:=i6 d r6.1 r3.2 r6.2;rcases o8 d r7.1 e7.1 r5.2 r7.2 (by have:=(e6.trans e7).2.1;omega) hu with ⟨e8,l8,hq,qk⟩;set r8:=D1 d r7.1 r5.2 r7.2;rcases o8 d r8.1 e8.1 fW r8.2 (by have:=(U.trans (I.trans (Y.trans (e4.trans (e5.trans (e6.trans (e7.trans e8))))))).2.1;omega) hq with ⟨e9,l9,qq,qo⟩;set r9:=D1 d r8.1 fW r8.2;have k1:=U.trans (I.trans (Y.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans e9)))))));have i2:w0<d+r9.1.length:=by have:=k1.2.1;omega
   have hg:w1<d+r9.1.length:=by have:=k1.2.1;omega
   let l0:F N->G Nat:=λj=>if j=z then f9 w0 w1 L (-1) else f9 w0 w1 L 0;let w5:F N->G Nat:=λj=>if j=z then f9 w0 w1 L 1 else f9 w0 w1 L 0;have hc:∀j,a5 d r9.1 L (l0 j):=λj=>by dsimp[l0];split_ifs <;> exact (f8 d r9.1 i2 hg L _).1
   rcases p0 d N L r5.2 r9.1 e9.1 (by have:=(e6.trans (e7.trans (e8.trans e9))).2.1;omega)
    l0 B hc (λj=>(H j).m k1) with ⟨h2,aA,eA,lA,qn,qx⟩
   have j1:w0<d+h2.length:=by have:=eA.2.1;omega
   have hd:w1<d+h2.length:=by have:=eA.2.1;omega
   have c2:∀j,a5 d h2 L (w5 j):=λj=>by dsimp[w5];split_ifs <;> exact (f8 d h2 j1 hd L _).1
   rcases p0 d N L r7.2 h2 eA.1 (by have:=(e8.trans (e9.trans eA)).2.1;omega)
    w5 aA c2 qn with ⟨u0,aB,eB,lB,qj,qh⟩
   have h7:=k1.trans (eA.trans eB);rcases ih u0 r9.2 aB (f.trans h7) (by have:=(eA.trans eB).2.1;omega) qj with
    ⟨gs',k2,E,z0,qz,qp,qi,v2⟩
   refine ⟨gs',k2,E,h7.trans z0,?_,qp,qi,λx C st e h0 h1 hC v1 hf ha=>?_⟩;{rw[Y3,Dc];have eb:r1.1.length=g.length+12*(L+1):=(by rw[l1,(v z).1]);have vo:r2.1.length=r1.1.length+12*(L+1):=(by rw[l2,P.1.1]);have ve:r3.1.length=r2.1.length+1:=l3;have vw:r4.1.length=r3.1.length+1:=l4;have vc:r5.1.length=r4.1.length+1:=l5;have vu:r6.1.length=r5.1.length+1:=l6;have vp:r7.1.length=r6.1.length+1:=l7;have vb:r8.1.length=r7.1.length+1:=l8;have vq:r9.1.length=r8.1.length+1:=l9;omega}
   {
 rcases st with ⟨sf,sa⟩;have h6:o g x w0=false:=(by rw[f.2.2 x e w0 s1,h0]);have w2:o g x w1=true:=(by rw[f.2.2 x e w1 a0,h1]);rcases F4 (R0:=0) hN hm (λs=>Fin.elim0 s) (λs=>Fin.elim0 s)
  (λs=>Fin.elim0 s) (λs=>Fin.elim0 s) C hC with ⟨d0,j0,qy,_,_,_⟩
 have qe:o r1.1 x r1.2=decide (C z < -b9 N):=by
  have:=qt x (C z) (-b9 N) e h6 w2 (by rw[(v z).1];exact d0 z)
   (by rw[(v z).1];exact j0)
   (by rw[(v z).1,a4 f e (v z).2,v1 z])
   (by rw[(v z).1];exact c1.2 x h6 w2)
  exact this
 have ws:o r2.1 x r2.2=decide ((m:Int)*((2^b7 N:Nat):Int)+b9 N<C z):=by
  have X:o r1.1 x w0=false:=(by rw[U.2.2 x e w0 h5,h6]);have h4:o r1.1 x w1=true:=(by rw[U.2.2 x e w1 w3,w2]);have:=hi x ((m:Int)*((2^b7 N:Nat):Int)+b9 N) (C z) e X h4
   (by rw[P.1.1];exact qy) (by rw[P.1.1];exact d0 z)
   (by rw[P.1.1,a4 U e P.1.2];exact P.2 x h6 w2)
   (by rw[P.1.1,a4 (f.trans U) e (v z).2,v1 z])
  exact this
 have wg:o r3.1 x r3.2= !sf:=(by rw[vn x e,(U.trans I).2.2 x e fW w4,hf]);have vf:o r4.1 x r4.2= !decide (C z < -b9 N):=(by rw[qv x e,(I.trans Y).2.2 x e r1.2 wf,qe]);have wd:o r5.1 x r5.2=(!sf&&decide (C z < -b9 N)):=(by rw[qw x e,e4.2.2 x e r3.2 wn,wg,(I.trans (Y.trans e4)).2.2 x e r1.2 wf,qe]);have ht:o r6.1 x r6.2=(!decide (C z < -b9 N)&&decide ((m:Int)*((2^b7 N:Nat):Int)+b9 N<C z)):=(by rw[qm x e,e5.2.2 x e r4.2 hz,vf,(Y.trans (e4.trans e5)).2.2 x e r2.2 vr,ws]);have hp:o r7.1 x r7.2=(!sf&&(!decide (C z < -b9 N)&&decide ((m:Int)*((2^b7 N:Nat):Int)+b9 N<C z))):=(by rw[qs x e,(e4.trans (e5.trans e6)).2.2 x e r3.2 wn,wg,ht]);have qg:o u0 x r9.2=(sf||((!sf&&decide (C z < -b9 N))||(!sf&&(!decide (C z < -b9 N)&&decide ((m:Int)*((2^b7 N:Nat):Int)+b9 N<C z))))):=by rw[(eA.trans eB).2.2 x e r9.2 qq,qo x e,(U.trans (I.trans (Y.trans (e4.trans (e5.trans (e6.trans (e7.trans e8))))))).2.2 x e fW w4,hf,qk x e,(e6.trans e7).2.2 x e r5.2 qb,wd,hp]
 let h:J × (F N->Int):=
  if sf then (sf,sa)
  else if C z < -b9 N then (true,λj=>if j=z then -1 else 0)
  else if (m:Int)*((2^b7 N:Nat):Int)+b9 N<C z then (true,λj=>if j=z then 1 else 0)
  else (sf,sa)
 have e0:o u0 x r9.2=h.1:=by
  rw[qg];dsimp[h];cases sf
  {by_cases T:C z < -b9 N;{simp only[Do,Dp,X9,↓reduceIte,T,Gv,Dt,Du,Dv,Dw,Dz,Ea]};{by_cases W:(m:Int)*(2:Int)^b7 N+b9 N<C z;{simp only[Do,Dp,X9,↓reduceIte,T,W,Gw,Gv,Dt,Dv,Dx,Dz]};{simp only[Do,Dp,X9,↓reduceIte,T,W,Gw,Dt,Dy,Dv,Dz]}}};{simp only[↓reduceIte,Eb]}
 have v0:∀j,a3 ((aB j).map (o u0 x))=b5 L (h.2 j):=λj=>by
  rw[qh x j e,(e8.trans (e9.trans eA)).2.2 x e r7.2 hu,hp,qx x j e,(e6.trans (e7.trans (e8.trans e9))).2.2 x e r5.2 qb,wd,a4 k1 e (H j).2,ha j];have wi:o r9.1 x w0=false:=(by rw[(f.trans k1).2.2 x e w0 s1,h0]);have wh:o r9.1 x w1=true:=(by rw[(f.trans k1).2.2 x e w1 a0,h1]);have wt:o h2 x w0=false:=(by rw[(f.trans (k1.trans eA)).2.2 x e w0 s1,h0]);have wc:o h2 x w1=true:=(by rw[(f.trans (k1.trans eA)).2.2 x e w1 a0,h1]);dsimp[h,l0,w5];cases sf
  {
 by_cases T:C z < -b9 N;{simp only[Do,Dp,X9,↓reduceIte,T,Gv,Dt,Du,Dw,Dv];split_ifs <;> exact (f8 d r9.1 i2 hg L _).2 x wi wh}
 {by_cases W:(m:Int)*(2:Int)^b7 N+b9 N<C z;{simp only[Do,Dp,X9,↓reduceIte,T,W,Gw,Gv,Dt,Dx,Dv];split_ifs <;> exact (f8 d h2 j1 hd L _).2 x wt wc};{simp only[Do,Dp,X9,↓reduceIte,T,W,Gw,Dt,Dy,Dv]}}}
  {simp only[↓reduceIte,Du,Dw,X9]}
 simpa[Y6,h] using v2 x C h e h0 h1 hC v1 e0 v0}
 have qc:∀(ss:G (F R0)) (g:G Z) (fW:Nat) (B:F N->G Nat),a9 d Q g->fW<d+g.length->(∀i,a5 d g L (B i))->∃(gs':G Z) (k2:Nat) (E:F N->G Nat),a9 d g gs'/\gs'.length<=g.length+ss.length*(j3 N L+23*L+24*(L+1)+7+N*(12*L)+2*(N*(4*L)))/\k2<d+gs'.length/\(∀i,a5 d gs' L (E i))/\∀(x:G J) (M:F R0->F N->Int) (b:F R0->Int) (C:F N->Int) (st:J × (F N->Int)),x.length=d->o Q x w0=false->o Q x w1=true->(∀s i,(M s i).natAbs<=2)->(∀s,|b s|<=2*(N:Int)*(m:Int))->(∀i,|C i|<=(2^(5504*N*N):Int))->(∀s i,a3 ((MW s i).map (o Q x))=b5 L (M s i))->(∀s,a3 ((bW s).map (o Q x))=b5 L (b s))->(∀i,a3 ((CW i).map (o Q x))=b5 L (C i))->o g x fW=st.1->(∀i,a3 ((B i).map (o g x))=b5 L (st.2 i))->
  let i1:=ss.foldl (λ(st:J × (F N->Int)) s=>
   if st.1 then st else
    let y:=∑i:F N,M s i*C i
    if b s*((2^b7 N:Nat):Int)+b9 N<y then (true,λj=>M s j) else if y<b s*((2^b7 N:Nat):Int)-b9 N then (true,λj=> -M s j) else st) st
  o gs' x k2=i1.1/\∀i,a3 ((E i).map (o gs' x))=b5 L (i1.2 i):=by
  intro ss
  induction ss with
  | nil=>
   intro g fW B f w4 H;exact ⟨g,fW,B,a9.refl f.1,by simp,w4,H,λx M b C st _ _ _ _ _ _ _ _ _ hf ha=>⟨hf,ha⟩⟩
  | cons n wo ih=>
   intro g fW B f w4 H;have h5:w0<d+g.length:=by have:=f.2.1;omega
   have w3:w1<d+g.length:=by have:=f.2.1;omega
   rcases F9 d N L w0 g f.1 h5 (MW n) CW
    (λi=>(K n i).m f) (λi=>(v i).m f) with ⟨R,u1,U,l1,r,wb⟩
   have V:w0<d+R.length:=by have:=U.2.1;omega
   have m0:w1<d+R.length:=by have:=U.2.1;omega
   have A:=y3 d R V L (bW n) ((hk n).m (f.trans U)) (b7 N) wx;set h9:=q6 w0 (bW n) (b7 N);have D:=f8 d R V m0 L (b9 N);rcases p2 d h9 (f9 w0 w1 L (b9 N)) (by rw[A.1.1,D.1.1])
    R w0 U.1 A.1.2 D.1.2 V with ⟨I,l2,h3,wu,hi⟩
   set u:=m6 d R h9 (f9 w0 w1 L (b9 N)) w0;rcases n5 d u.1 I.1 (w1:=w1) (by have:=I.2.1;omega)
    h9 (f9 w0 w1 L (b9 N)) (by rw[A.1.1,D.1.1]) (A.1.m I).2 (D.1.m I).2 with
    ⟨Y,l3,wk,we,_⟩
   set k:=o3 d u.1 w1 h9 (f9 w0 w1 L (b9 N));have qr:w0<d+k.1.length:=by have:=(I.trans Y).2.1;omega
   have wa:w1<d+k.1.length:=by have:=(I.trans Y).2.1;omega
   rcases B4 d k.1 Y.1 qr wa u.2 u1
    (by rw[h3,A.1.1];exact ho) (by rw[h3,A.1.1,r.1])
    (λw hw=>by have:=wu w hw;have:=Y.2.1;omega) (r.m (I.trans Y)).2 with
    ⟨e4,l4,hz,qv⟩
   set r4:=G6 d k.1 w0 w1 u.2 u1;rcases B4 d r4.1 e4.1 (w0:=w0) (w1:=w1) (by have:=e4.2.1;omega) (by have:=e4.2.1;omega)
    u1 k.2 (by rw[r.1];exact ho) (by rw[r.1,wk,A.1.1])
    (r.m (I.trans (Y.trans e4))).2 (λw hw=>by have:=we w hw;have:=e4.2.1;omega) with
    ⟨e5,l5,qb,qw⟩
   set r5:=G6 d r4.1 w0 w1 u1 k.2;have j2:=U.trans (I.trans (Y.trans (e4.trans e5)));rcases i9 d r5.1 e5.1 fW (by have:=j2.2.1;omega) with ⟨e6,l6,hr,qm⟩;set r6:=q8 d r5.1 fW;rcases i9 d r6.1 e6.1 r4.2 (by have:=(e5.trans e6).2.1;omega) with ⟨e7,l7,hu,qs⟩;set r7:=q8 d r6.1 r4.2;rcases f5 d r7.1 e7.1 r6.2 r4.2 (by have:=e7.2.1;omega)
    (by have:=(e5.trans (e6.trans e7)).2.1;omega) with ⟨e8,l8,hq,qk⟩
   set r8:=i6 d r7.1 r6.2 r4.2;rcases f5 d r8.1 e8.1 r7.2 r5.2 (by have:=e8.2.1;omega)
    (by have:=(e6.trans (e7.trans e8)).2.1;omega) with ⟨e9,l9,qq,qo⟩
   set r9:=i6 d r8.1 r7.2 r5.2;rcases f5 d r9.1 e9.1 r6.2 r9.2 (by have:=(e7.trans (e8.trans e9)).2.1;omega) qq with ⟨s2,vt,qf,wm⟩;set h8:=i6 d r9.1 r6.2 r9.2;rcases o8 d h8.1 s2.1 r8.2 h8.2 (by have:=(e9.trans s2).2.1;omega) qf with ⟨u2,vd,wj,va⟩;set b2:=D1 d h8.1 r8.2 h8.2;rcases o8 d b2.1 u2.1 fW b2.2 (by have:=(j2.trans (e6.trans (e7.trans (e8.trans (e9.trans (s2.trans u2)))))).2.1;omega) wj with ⟨c0,vx,wq,wv⟩;set n1:=D1 d b2.1 fW b2.2;have S:=j2.trans (e6.trans (e7.trans (e8.trans (e9.trans (s2.trans (u2.trans c0))))));rcases c8 (M:=N) (α:=G Nat) d (12*L)
    (λgs' j w=>a5 d gs' L w/\∀(x:G J) (a:Int),x.length=d->o Q x w0=false->o Q x w1=true->a3 ((MW n j).map (o Q x))=b5 L a->a3 (w.map (o gs' x))=b5 L (-a))
    (λj w he ⟨wp,vj⟩=>⟨wp.m he,λx a e h0 h1 ha=>by rw[a4 he e wp.2,vj x a e h0 h1 ha]⟩)
    n1.1 c0.1
    (λh2 j hl=>by
     rcases B5 d h2 hl.1 (w0:=w0) (w1:=w1) (by have:=(f.trans (S.trans hl)).2.1;omega)
      (by have:=(f.trans (S.trans hl)).2.1;omega) (MW n j) ((K n j).m (f.trans (S.trans hl))).2 with
      ⟨en,ln,wr,vl,vv⟩
     refine ⟨_,_,en,by rw[ln,(K n j).1],⟨by rw[wr,(K n j).1],vl⟩,λx a e h0 h1 ha=>?_⟩
     have hj:=f.trans (S.trans hl);rw[vv x a e (by rw[hj.2.2 x e w0 s1,h0]) (by rw[hj.2.2 x e w1 a0,h1])
      (by rw[(K n j).1,a4 hj e (K n j).2,ha]),(K n j).1]) with
    ⟨vm,ql,eN,lN,y0⟩
   rcases p0 d N L r8.2 vm eN.1 (by have:=(e9.trans (s2.trans (u2.trans (c0.trans eN)))).2.1;omega)
    (MW n) B (λj=>(K n j).m (f.trans (S.trans eN))) (λj=>(H j).m (S.trans eN)) with
    ⟨h2,aA,eA,lA,qn,qx⟩
   rcases p0 d N L h8.2 h2 eA.1 (by have:=(u2.trans (c0.trans (eN.trans eA))).2.1;omega)
    ql aA (λj=>(y0 j).1.m eA) qn with ⟨u0,aB,eB,lB,qj,qh⟩
   have h7:=S.trans (eN.trans (eA.trans eB));rcases ih u0 n1.2 aB (f.trans h7) (by have:=(eN.trans (eA.trans eB)).2.1;omega) qj with
    ⟨gs',k2,E,z0,qz,qp,qi,v2⟩
   refine ⟨gs',k2,E,h7.trans z0,?_,qp,qi,λx M b C st e h0 h1 hM hb hC b1 hn v1 hf ha=>?_⟩;{rw[Y3,Dc];have vo:u.1.length=R.length+11*L:=(by rw[l2,A.1.1]);have ve:k.1.length=u.1.length+12*L:=(by rw[l3,A.1.1]);have vw:r4.1.length=k.1.length+12*(L+1):=(by rw[l4,h3,A.1.1]);have vc:r5.1.length=r4.1.length+12*(L+1):=(by rw[l5,r.1]);have vu:r6.1.length=r5.1.length+1:=l6;have vp:r7.1.length=r6.1.length+1:=l7;have vb:r8.1.length=r7.1.length+1:=l8;have vq:r9.1.length=r8.1.length+1:=l9;have ea:h8.1.length=r9.1.length+1:=vt;have vy:b2.1.length=h8.1.length+1:=vd;have vz:n1.1.length=b2.1.length+1:=vx;omega}
   {
 rcases st with ⟨sf,sa⟩;have h6:o g x w0=false:=(by rw[f.2.2 x e w0 s1,h0]);have w2:o g x w1=true:=(by rw[f.2.2 x e w1 a0,h1]);have X:o R x w0=false:=(by rw[U.2.2 x e w0 h5,h6]);have h4:o R x w1=true:=(by rw[U.2.2 x e w1 w3,w2]);set y:Int:=∑i:F N,M n i*C i;have r0:a3 (u1.map (o R x))=b5 L y:=
  wb x (M n) C e h6 (λi=>by rw[a4 f e (K n i).2,b1 n i])
   (λi=>by rw[a4 f e (v i).2,v1 i])
 have b0:a3 (h9.map (o R x))=b5 L (b n*((2^b7 N:Nat):Int)):=
  C8 d R V L (bW n) ((hk n).m (f.trans U)) (b7 N) wx x (b n) X
   (by rw[a4 (f.trans U) e (hk n).2,hn n])
 have z1:a3 (u.2.map (o u.1 x))=b5 L (b n*((2^b7 N:Nat):Int)+b9 N):=by rw[hi x e,A.1.1,b0,D.2 x X h4,X];simp only[p5,X9,↓reduceIte,Z6,M6]
 have z2:a3 (k.2.map (o k.1 x))=b5 L (b n*((2^b7 N:Nat):Int)-b9 N):=by
  have:=p6 d u.1 I.1 (w1:=w1) (by have:=I.2.1;omega)
   h9 (f9 w0 w1 L (b9 N)) (by rw[A.1.1,D.1.1]) (A.1.m I).2 (D.1.m I).2
   x (b n*((2^b7 N:Nat):Int)) (b9 N) e (by rw[I.2.2 x e w1 m0,h4])
   (by rw[A.1.1,a4 I e A.1.2,b0])
   (by rw[A.1.1,a4 I e D.1.2,D.2 x X h4])
  rwa[A.1.1] at this
 rcases F4 hN hm M hM b hb C hC with ⟨_,_,_,t0,hs,hy⟩;have hh:o r4.1 x r4.2=decide (b n*((2^b7 N:Nat):Int)+b9 N<y):=by
  have:=qv x (b n*((2^b7 N:Nat):Int)+b9 N) y e
   (by rw[(I.trans Y).2.2 x e w0 V,X]) (by rw[(I.trans Y).2.2 x e w1 m0,h4])
   (by rw[h3,A.1.1];exact hs n) (by rw[h3,A.1.1];exact t0 n)
   (by rw[h3,A.1.1,a4 Y e wu,z1])
   (by rw[h3,A.1.1,a4 (I.trans Y) e r.2,r0])
  exact this
 have qu:o r5.1 x r5.2=decide (y<b n*((2^b7 N:Nat):Int)-b9 N):=by
  have:=qw x y (b n*((2^b7 N:Nat):Int)-b9 N) e
   (by rw[(I.trans (Y.trans e4)).2.2 x e w0 V,X])
   (by rw[(I.trans (Y.trans e4)).2.2 x e w1 m0,h4])
   (by rw[r.1];exact t0 n) (by rw[r.1];exact hy n)
   (by rw[r.1,a4 (I.trans (Y.trans e4)) e r.2,r0])
   (by rw[r.1,a4 e4 e we,z2])
  exact this
 have ht:o r6.1 x r6.2= !sf:=(by rw[qm x e,j2.2.2 x e fW w4,hf]);have hp:o r7.1 x r7.2= !decide (b n*((2^b7 N:Nat):Int)+b9 N<y):=(by rw[qs x e,(e5.trans e6).2.2 x e r4.2 hz,hh]);have ww:o r8.1 x r8.2=(!sf&&decide (b n*((2^b7 N:Nat):Int)+b9 N<y)):=(by rw[qk x e,e7.2.2 x e r6.2 hr,ht,(e5.trans (e6.trans e7)).2.2 x e r4.2 hz,hh]);have qg:o r9.1 x r9.2=(!decide (b n*((2^b7 N:Nat):Int)+b9 N<y)&&decide (y<b n*((2^b7 N:Nat):Int)-b9 N)):=(by rw[qo x e,e8.2.2 x e r7.2 hu,hp,(e6.trans (e7.trans e8)).2.2 x e r5.2 qb,qu]);have qd:o h8.1 x h8.2=(!sf&&(!decide (b n*((2^b7 N:Nat):Int)+b9 N<y)&&decide (y<b n*((2^b7 N:Nat):Int)-b9 N))):=by rw[wm x e,(e7.trans (e8.trans e9)).2.2 x e r6.2 hr,ht,qg]
 let h:J × (F N->Int):=
  if sf then (sf,sa)
  else if b n*((2^b7 N:Nat):Int)+b9 N<y then (true,λj=>M n j)
  else if y<b n*((2^b7 N:Nat):Int)-b9 N then (true,λj=> -M n j)
  else (sf,sa)
 have e0:o u0 x n1.2=h.1:=by
  rw[(eN.trans (eA.trans eB)).2.2 x e n1.2 wq,wv x e,(j2.trans (e6.trans (e7.trans (e8.trans (e9.trans (s2.trans u2)))))).2.2 x e fW w4,hf,va x e,(e9.trans s2).2.2 x e r8.2 hq,ww,qd];dsimp[h];cases sf
  {by_cases W:b n*(2:Int)^b7 N+b9 N<y;{simp only[Do,Dp,X9,↓reduceIte,W,Gv,Dt,Du,Dv,Dw,Dz,Ea]};{by_cases T:y<b n*(2:Int)^b7 N-b9 N;{simp only[Do,Dp,X9,↓reduceIte,W,T,Gw,Gv,Dt,Dv,Dx,Dz]};{simp only[Do,Dp,X9,↓reduceIte,W,T,Gw,Dt,Dy,Dv,Dz]}}};{simp only[↓reduceIte,Eb]}
 have v0:∀j,a3 ((aB j).map (o u0 x))=b5 L (h.2 j):=λj=>by
  rw[qh x j e,(u2.trans (c0.trans (eN.trans eA))).2.2 x e h8.2 qf,qd,qx x j e,(e9.trans (s2.trans (u2.trans (c0.trans eN)))).2.2 x e r8.2 hq,ww,a4 (S.trans eN) e (H j).2,ha j,a4 (f.trans (S.trans eN)) e (K n j).2,b1 n j,a4 eA e (y0 j).1.2,(y0 j).2 x (M n j) e h0 h1 (b1 n j)];dsimp[h];cases sf
  {by_cases W:b n*(2:Int)^b7 N+b9 N<y;{simp only[Do,Dp,X9,↓reduceIte,W,Gv,Dt,Du,Dv,Dw]};{by_cases T:y<b n*(2:Int)^b7 N-b9 N;{simp only[Do,Dp,X9,↓reduceIte,W,T,Gw,Gv,Dt,Dv,Dx]};{simp only[Do,Dp,X9,↓reduceIte,W,T,Gw,Dt,Dy,Dv]}}};{simp only[↓reduceIte,Du,Dw,X9]}
 simpa[Y6,h,y] using v2 x M b C h e h0 h1 hM hb hC b1 hn v1 e0 v0}
 let zW:F N->G Nat:=λ_=>f9 w0 w1 L 0;have wy:∀i,a5 d Q L (zW i):=λ_=>(f8 d Q s1 a0 L 0).1;rcases qa (Ow N) Q w0 zW (a9.refl hv) s1 wy with
  ⟨R,f1,a1,U,l1,vi,vh,qt⟩
 rcases qc (Ow R0) R f1 a1 U vi vh with
  ⟨vk,f2,a2,I,l2,vg,vs,hi⟩
 refine ⟨vk,f2,a2,U.trans I,by dsimp only[j8,L] at l1 l2 ⊢;simp only[Z9] at l1 l2;omega,
  vg,vs,λx M b C e h0 h1 hM hb hC b1 hn v1=>?_⟩
 rcases qt x C (false,λ_=>0) e h0 h1 hC v1 h0
  (λi=>(f8 d Q s1 a0 L 0).2 x h0 h1) with ⟨wz,wl⟩
 exact hi x M b C _ e h0 h1 hM hb hC b1 hn v1 wz wl
def q3 (N R0:Nat):Nat:=
 let L:=d8 N
 let K:=q7 N
 j8 N R0+N*j3 N L+j3 N L+
 K*(60*K*K+28*K+13)+15*L*L+
 N*(48*L+L*(28*(L+1)+13)+4+12*L)+
 15*L*L+15*L*L+
 N*(N*(3*(15*L*L)+12*L+48*L+L*(28*(L+1)+13)+4))+
 N*(4*L)+N*(N*(4*L))
set_option maxHeartbeats 1600000 in
lemma P4 (e N R0 m w0 w1:Nat)(hN:2<=N)(hm:m<=N)(U:G Z)(hv:d4 e U)(h8:w0<e+U.length)(w3:w1<e+U.length)(MW:F R0->F N->G Nat)(vk:∀s i,a5 e U (d8 N) (MW s i))(bW:F R0->G Nat)(vs:∀s,a5 e U (d8 N) (bW s))(CW:F N->G Nat)(y:∀i,a5 e U (d8 N) (CW i))(QW:F N->F N->G Nat)(w4:∀i j,a5 e U (d8 N) (QW i j)):∃(gs':G Z) (CW':F N->G Nat) (QW':F N->F N->G Nat),a9 e U gs'/\gs'.length<=U.length+q3 N R0/\(∀i,a5 e gs' (d8 N) (CW' i))/\(∀i j,a5 e gs' (d8 N) (QW' i j))/\∀(x:G J) (M:F R0->F N->Int) (b:F R0->Int) (st:G9 N),x.length=e->o U x w0=false->o U x w1=true->(∀s i,(M s i).natAbs<=2)->(∀s,|b s|<=2*(N:Int)*(m:Int))->(∀i,|st.1 i|<=(2^(5504*N*N):Int))->(∀i j,|st.2 i j| < (2^(d8 N-1):Int))->((k0 m M b st.1).1=true->
 let a:=(k0 m M b st.1).2;let d:F N->Int:=λi=>∑j:F N,st.2 i j*a j
 let γ:=∑i:F N,a i*d i
 0<γ/\(∀i,|d i| < (2^(d8 N-1):Int))/\|γ| < (2^(d8 N-1):Int)/\(γ.toNat*2^(3*b7 N)<2^(d8 N))/\0<(Nat.sqrt (γ.toNat*2^(3*b7 N)):Int)/\(∀i,|d i*((2^(2*b7 N):Nat):Int)| < (2^(d8 N-1):Int))/\
 |((N+1:Nat):Int)*(Nat.sqrt (γ.toNat*2^(3*b7 N)):Int)| < (2^(d8 N-1):Int)/\
 |8*((N*N-1:Nat):Int)*((N+1:Nat):Int)*γ| < (2^(d8 N-1):Int)/\(∀i j,|((8*N*N+1:Nat):Int)*(((N+1:Nat):Int)*γ*st.2 i j-2*d i*d j)| < (2^(d8 N-1):Int)))->
 (∀s i,a3 ((MW s i).map (o U x))=b5 (d8 N) (M s i))->
 (∀s,a3 ((bW s).map (o U x))=b5 (d8 N) (b s))->
 (∀i,a3 ((CW i).map (o U x))=b5 (d8 N) (st.1 i))->
 (∀i j,a3 ((QW i j).map (o U x))=b5 (d8 N) (st.2 i j))->
 (∀i,a3 ((CW' i).map (o gs' x))=b5 (d8 N) ((p7 m M b st).1 i))/\
 (∀i j,a3 ((QW' i j).map (o gs' x))=b5 (d8 N) ((p7 m M b st).2 i j)):=by
 set L:=d8 N;set K:=q7 N;have qe:1<=L:=by dsimp[L,d8,q7];nlinarith
 have va:L=2*K:=rfl;have vq:3*b7 N<=L:=by dsimp[L,d8,q7,b7];nlinarith
 have qq:2*b7 N<=L:=by dsimp[L,d8,q7,b7];nlinarith
 rcases L3 e N R0 m w0 w1 hN hm U hv h8 w3 MW vk bW vs CW y with
  ⟨qx,P,aW,e1,l1,hr,k2,qz⟩
 rcases c8 (M:=N) (α:=G Nat) e (j3 N L)
  (λgs' i w=>a5 e gs' L w/\∀(x:G J) (qRow a:F N->Int),x.length=e->o U x w0=false->(∀j,a3 ((QW i j).map (o U x))=b5 L (qRow j))->(∀j,a3 ((aW j).map (o qx x))=b5 L (a j))->a3 (w.map (o gs' x))=b5 L (∑j:F N,qRow j*a j))
  (λi w he ⟨T,k1⟩=>⟨T.m he,λx qR a g h0 hq ha=>by
   rw[a4 he g T.2,k1 x qR a g h0 hq ha]⟩)
  qx e1.1
  (λQ i k=>by
   rcases F9 e N L w0 Q k.1 (by have:=(e1.trans k).2.1;omega)
    (QW i) aW (λj=>(w4 i j).m (e1.trans k)) (λj=>(k2 j).m k) with
    ⟨V,dw,ed,ld,ep,vx⟩
   refine ⟨V,dw,ed,ld,ep,λx qR a g h0 hq ha=>?_⟩
   exact vx x qR a g (by rw[(e1.trans k).2.2 x g w0 h8,h0])
    (λj=>by rw[a4 (e1.trans k) g (w4 i j).2,hq j])
    (λj=>by rw[a4 k g (k2 j).2,ha j])) with
  ⟨r6,dW,e2,l2,r⟩
 rcases F9 e N L w0 r6 e2.1 (by have:=(e1.trans e2).2.1;omega)
  aW dW (λi=>(k2 i).m e2) (λi=>(r i).1) with
  ⟨h6,kb,e3,l3,okγ,evγ⟩
 have a1:=e1.trans (e2.trans e3);have c0:w0<e+h6.length:=by have:=a1.2.1;omega
 have wi:w1<e+h6.length:=by have:=a1.2.1;omega
 have qsγ:=y3 e h6 c0 L kb okγ (3*b7 N) vq;rcases Q8 e K h6 e3.1 c0 wi (q6 w0 kb (3*b7 N))
  (by rw[qsγ.1.1,va]) qsγ.1.2 with ⟨e4,l4,hh,wm,wp⟩
 set r4:=N2 e h6 w0 w1 K (q6 w0 kb (3*b7 N));have hl:=a1.trans e4;have s0:w0<e+r4.1.length:=by have:=hl.2.1;omega
 have wh:w1<e+r4.1.length:=by have:=hl.2.1;omega
 have hf:=L5 e r4.1 s0 K L (by dsimp[L,d8];omega) r4.2 ⟨hh,wm⟩;set c2:=r4.2++Ox (L-K) w0;have Y:=f8 e r4.1 s0 wh L ((N+1:Nat):Int);rcases p3 e r4.1 e4.1 s0 (f9 w0 w1 L ((N+1:Nat):Int)) c2
  (by rw[Y.1.1,hf.1.1]) Y.1.2 hf.1.2 with ⟨e5,l5,wk,vp,es⟩
 set r5:=u7 e r4.1 w0 (f9 w0 w1 L ((N+1:Nat):Int)) c2;have ww:=hl.trans e5;rcases c8 (M:=N) (α:=G Nat) e (48*L+L*(28*(L+1)+13)+4+12*L)
  (λgs' i w=>a5 e gs' L w/\∀(x:G J) (ci R sDen:Int),x.length=e->o U x w0=false->o U x w1=true->
   |R*((2^(2*b7 N):Nat):Int)| < (2^(L-1):Int)->
   |sDen| < (2^(L-1):Int)->sDen≠0->a3 ((CW i).map (o U x))=b5 L ci->a3 ((dW i).map (o r6 x))=b5 L R->a3 (r5.2.map (o r5.1 x))=b5 L sDen->a3 (w.map (o gs' x))=b5 L (ci-tdiv (R*((2^(2*b7 N):Nat):Int)) sDen))
  (λi w he ⟨T,k1⟩=>⟨T.m he,λx ci R sD g h0 h1 r0 wb wd hc hd hs=>by
   rw[a4 he g T.2,k1 x ci R sD g h0 h1 r0 wb wd hc hd hs]⟩)
  r5.1 e5.1
  (λQ i k=>by
   have h5:=ww.trans k;have a2:w0<e+Q.length:=by have:=h5.2.1;omega
   have vj:w1<e+Q.length:=by have:=h5.2.1;omega
   have C:=y3 e Q a2 L (dW i) ((r i).1.m (e3.trans (e4.trans (e5.trans k)))) (2*b7 N) qq;rcases K4 e Q k.1 a2 vj (q6 w0 (dW i) (2*b7 N)) r5.2
    (by rw[C.1.1];exact qe) (by rw[C.1.1,wk,Y.1.1]) C.1.2
    (λw hw=>by have:=vp w hw;have:=k.2.1;omega) with ⟨w5,wg,e0,s2,j1⟩
   set a0:=O2 e Q w0 w1 (q6 w0 (dW i) (2*b7 N)) r5.2;rcases n5 e a0.1 w5.1 (w1:=w1) (by have:=w5.2.1;omega)
    (CW i) a0.2 (by rw[(y i).1,e0,C.1.1]) ((y i).m (h5.trans w5)).2 s2 with
    ⟨r3,wa,s1,hk,_⟩
   refine ⟨_,_,w5.trans r3,by rw[wa,(y i).1,wg,C.1.1];omega,
    ⟨by rw[s1,(y i).1],hk⟩,λx ci R sD g h0 h1 r0 wb wd hc hd hs=>?_⟩
   have wu:o Q x w0=false:=(by rw[h5.2.2 x g w0 h8,h0]);have ej:o Q x w1=true:=(by rw[h5.2.2 x g w1 w3,h1]);have hq:a3 (a0.2.map (o a0.1 x))=b5 L (tdiv (R*((2^(2*b7 N):Nat):Int)) sD):=by
    have qc:a3 ((q6 w0 (dW i) (2*b7 N)).map (o Q x))=b5 L (R*((2^(2*b7 N):Nat):Int)):=
     C8 e Q a2 L (dW i)
      ((r i).1.m (e3.trans (e4.trans (e5.trans k)))) (2*b7 N) qq x R wu
      (by rw[a4 (e3.trans (e4.trans (e5.trans k))) g (r i).1.2,hd])
    have:=j1 x (R*((2^(2*b7 N):Nat):Int)) sD g wu ej
     (by rw[C.1.1];exact r0) (by rw[C.1.1];exact wb) wd
     (by rw[C.1.1];exact qc)
     (by rw[C.1.1,a4 k g vp,hs])
    rwa[C.1.1] at this
   have:=p6 e a0.1 w5.1 (w1:=w1) (by have:=w5.2.1;omega)
    (CW i) a0.2 (by rw[(y i).1,e0,C.1.1]) ((y i).m (h5.trans w5)).2 s2
    x ci (tdiv (R*((2^(2*b7 N):Nat):Int)) sD) g (by rw[(h5.trans w5).2.2 x g w1 w3,h1])
    (by rw[(y i).1,a4 (h5.trans w5) g (y i).2,hc]) (by rw[(y i).1];exact hq)
   rwa[(y i).1] at this) with ⟨r2,eb,e6,l6,m0⟩
 have r9:=ww.trans e6;have j2:w0<e+r2.length:=by have:=r9.2.1;omega
 have qv:w1<e+r2.length:=by have:=r9.2.1;omega
 have E:=f8 e r2 j2 qv L (8*((N*N-1:Nat):Int)*((N+1:Nat):Int));rcases p3 e r2 e6.1 j2 (f9 w0 w1 L (8*((N*N-1:Nat):Int)*((N+1:Nat):Int))) kb
  (by rw[E.1.1,okγ.1]) E.1.2 (okγ.m (e4.trans (e5.trans e6))).2 with ⟨e7,l7,wy,wq,en⟩
 set r7:=u7 e r2 w0 (f9 w0 w1 L (8*((N*N-1:Nat):Int)*((N+1:Nat):Int))) kb;have c1:w0<e+r7.1.length:=by have:=e7.2.1;omega
 have qy:w1<e+r7.1.length:=by have:=e7.2.1;omega
 have f:=f8 e r7.1 c1 qy L ((N+1:Nat):Int);rcases p3 e r7.1 e7.1 c1 (f9 w0 w1 L ((N+1:Nat):Int)) kb
  (by rw[f.1.1,okγ.1]) f.1.2 (okγ.m (e4.trans (e5.trans (e6.trans e7)))).2 with
  ⟨e8,l8,H,vb,vw⟩
 set r8:=u7 e r7.1 w0 (f9 w0 w1 L ((N+1:Nat):Int)) kb;have vi:=r9.trans (e7.trans e8);have ql:=3*(15*L*L)+12*L+48*L+L*(28*(L+1)+13)+4;rcases c8 (M:=N) (α:=F N->G Nat) e (N*(3*(15*L*L)+12*L+48*L+L*(28*(L+1)+13)+4))
  (λgs' i S=>(∀j,a5 e gs' L (S j))/\∀(j:F N) (x:G J) (D R dj γ:Int),x.length=e->o U x w0=false->o U x w1=true->
   |((8*N*N+1:Nat):Int)*(((N+1:Nat):Int)*γ*D-2*R*dj)| < (2^(L-1):Int)->
   |8*((N*N-1:Nat):Int)*((N+1:Nat):Int)*γ| < (2^(L-1):Int)->8*((N*N-1:Nat):Int)*((N+1:Nat):Int)*γ≠0->a3 ((QW i j).map (o U x))=b5 L D->a3 ((dW i).map (o r6 x))=b5 L R->a3 ((dW j).map (o r6 x))=b5 L dj->a3 (kb.map (o h6 x))=b5 L γ->a3 ((S j).map (o gs' x))=b5 L (tdiv (((8*N*N+1:Nat):Int)*(((N+1:Nat):Int)*γ*D-2*R*dj)) (8*((N*N-1:Nat):Int)*((N+1:Nat):Int)*γ)))
  (λi S he ⟨T,k1⟩=>⟨λj=>(T j).m he,λj x D R dj γ g h0 h1 hn r0 b2 hq d0 hp hγ=>by
   rw[a4 he g (T j).2,k1 j x D R dj γ g h0 h1 hn r0 b2 hq d0 hp hγ]⟩)
  r8.1 e8.1
  (λQ i k=>by
   rcases c8 (M:=N) (α:=G Nat) e (3*(15*L*L)+12*L+48*L+L*(28*(L+1)+13)+4) (λgs' j w=>a5 e gs' L w/\∀(x:G J) (D R dj γ:Int),x.length=e->o U x w0=false->o U x w1=true->
    |((8*N*N+1:Nat):Int)*(((N+1:Nat):Int)*γ*D-2*R*dj)| < (2^(L-1):Int)->
    |8*((N*N-1:Nat):Int)*((N+1:Nat):Int)*γ| < (2^(L-1):Int)->8*((N*N-1:Nat):Int)*((N+1:Nat):Int)*γ≠0->a3 ((QW i j).map (o U x))=b5 L D->a3 ((dW i).map (o r6 x))=b5 L R->a3 ((dW j).map (o r6 x))=b5 L dj->a3 (kb.map (o h6 x))=b5 L γ->a3 (w.map (o gs' x))=b5 L (tdiv (((8*N*N+1:Nat):Int)*(((N+1:Nat):Int)*γ*D-2*R*dj)) (8*((N*N-1:Nat):Int)*((N+1:Nat):Int)*γ)))
    (λj w he ⟨T,k1⟩=>⟨T.m he,λx D R dj γ g h0 h1 hn r0 b2 hq d0 hp hγ=>by
     rw[a4 he g T.2,k1 x D R dj γ g h0 h1 hn r0 b2 hq d0 hp hγ]⟩)
    Q k.1
    (λV j u0=>by
     have A:=vi.trans (k.trans u0);have n1:=e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (k.trans u0))))));have wv:=e8.trans (k.trans u0);have wl:w0<e+V.length:=by have:=A.2.1;omega
     have ex:w1<e+V.length:=by have:=A.2.1;omega
     rcases p3 e V u0.1 wl r8.2 (QW i j) (by rw[H,f.1.1,(w4 i j).1])
      (λw hw=>by have:=vb w hw;have:=(k.trans u0).2.1;omega)
      ((w4 i j).m A).2 with ⟨B,et,I,hi,vo⟩
     set h7:=u7 e V w0 r8.2 (QW i j);have v2:=y3 e h7.1 (w0:=w0) (by have:=B.2.1;omega) L (dW i) ((r i).1.m (n1.trans B)) 1 qe;rcases p3 e h7.1 B.1 (w0:=w0) (by have:=B.2.1;omega)
      (q6 w0 (dW i) 1) (dW j) (by rw[v2.1.1,(r j).1.1]) v2.1.2
      ((r j).1.m (n1.trans B)).2 with ⟨h2,vz,j0,qm,wn⟩
     set v1:=u7 e h7.1 w0 (q6 w0 (dW i) 1) (dW j);rcases n5 e v1.1 h2.1 (w1:=w1) (by have:=(B.trans h2).2.1;omega)
      h7.2 v1.2 (by rw[I,H,f.1.1,j0,v2.1.1])
      (λw hw=>by have:=hi w hw;have:=h2.2.1;omega) qm with ⟨r3,wa,s1,hk,_⟩
     set X:=o3 e v1.1 w1 h7.2 v1.2;have qp:w0<e+X.1.length:=by have:=(B.trans (h2.trans r3)).2.1;omega
     have vm:w1<e+X.1.length:=by have:=(B.trans (h2.trans r3)).2.1;omega
     have v:=f8 e X.1 qp vm L ((8*N*N+1:Nat):Int);rcases p3 e X.1 r3.1 qp (f9 w0 w1 L ((8*N*N+1:Nat):Int)) X.2
      (by rw[v.1.1,s1,I,H,f.1.1]) v.1.2 hk with ⟨ve,ek,z,vc,wx⟩
     set hg:=u7 e X.1 w0 (f9 w0 w1 L ((8*N*N+1:Nat):Int)) X.2;have w2:=B.trans (h2.trans (r3.trans ve));rcases K4 e hg.1 ve.1 (w0:=w0) (w1:=w1) (by have:=w2.2.1;omega) (by have:=w2.2.1;omega)
      hg.2 r7.2 (by rw[z,v.1.1];exact qe) (by rw[z,v.1.1,wy,E.1.1])
      vc (λw hw=>by have:=wq w hw;have:=(wv.trans w2).2.1;omega) with
      ⟨w5,wg,e0,s2,j1⟩
     refine ⟨_,_,w2.trans w5,?_,⟨by rw[e0,z,v.1.1],s2⟩,
      λx D R dj γ g h0 h1 hn r0 b2 hq d0 hp hγ=>?_⟩
     {have hj:h7.1.length=V.length+15*L*L:=(by rw[et,H,f.1.1]);have vh:v1.1.length=h7.1.length+15*L*L:=(by rw[vz,v2.1.1]);have ey:X.1.length=v1.1.length+12*L:=(by rw[wa,I,H,f.1.1]);have ez:hg.1.length=X.1.length+15*L*L:=(by rw[ek,v.1.1]);rw[wg,z,v.1.1];omega}
     . have qj:o r2 x w0=false:=(by rw[r9.2.2 x g w0 h8,h0]);have wr:o r2 x w1=true:=(by rw[r9.2.2 x g w1 w3,h1]);have qh:o r7.1 x w0=false:=(by rw[(r9.trans e7).2.2 x g w0 h8,h0]);have vd:o r7.1 x w1=true:=(by rw[(r9.trans e7).2.2 x g w1 w3,h1]);have ew:o V x w0=false:=(by rw[A.2.2 x g w0 h8,h0]);have ka:o V x w1=true:=(by rw[A.2.2 x g w1 w3,h1]);have u1:a3 (r7.2.map (o r7.1 x))=b5 L (8*((N*N-1:Nat):Int)*((N+1:Nat):Int)*γ):=(by rw[en x g qj,E.1.1,E.2 x qj wr,a4 (e4.trans (e5.trans e6)) g okγ.2,hγ,<- t9]);have qa:a3 (r8.2.map (o r8.1 x))=b5 L (((N+1:Nat):Int)*γ):=(by rw[vw x g qh,f.1.1,f.2 x qh vd,a4 (e4.trans (e5.trans (e6.trans e7))) g okγ.2,hγ,<- t9]);have hy:a3 (h7.2.map (o h7.1 x))=b5 L (((N+1:Nat):Int)*γ*D):=by
        rw[vo x g ew,H,f.1.1,a4 (k.trans u0) g vb,qa,
         a4 A g (w4 i j).2,hq,<- t9]
       have ht:a3 (v1.2.map (o v1.1 x))=b5 L (2*R*dj):=by
        have qn:o h7.1 x w0=false:=(by rw[(A.trans B).2.2 x g w0 h8,h0]);have vl:=C8 e h7.1 (w0:=w0) (by have:=B.2.1;omega) L (dW i)
         ((r i).1.m (n1.trans B)) 1 qe x R qn (by rw[a4 (n1.trans B) g (r i).1.2,d0])
        rw[wn x g qn,v2.1.1,vl,a4 (n1.trans B) g (r j).1.2,hp,<- t9];congr 1;push_cast;ring
       have qd:a3 (X.2.map (o X.1 x))=b5 L (((N+1:Nat):Int)*γ*D-2*R*dj):=by
        have:=p6 e v1.1 h2.1 (w1:=w1) (by have:=(B.trans h2).2.1;omega)
         h7.2 v1.2 (by rw[I,H,f.1.1,j0,v2.1.1])
         (λw hw=>by have:=hi w hw;have:=h2.2.1;omega) qm
         x (((N+1:Nat):Int)*γ*D) (2*R*dj) g (by rw[(A.trans (B.trans h2)).2.2 x g w1 w3,h1])
         (by rw[I,H,f.1.1,a4 h2 g hi,hy])
         (by rw[I,H,f.1.1];exact ht)
        rwa[I,H,f.1.1] at this
       have hz:a3 (hg.2.map (o hg.1 x))=b5 L (((8*N*N+1:Nat):Int)*(((N+1:Nat):Int)*γ*D-2*R*dj)):=by have wt:o X.1 x w0=false:=(by rw[(A.trans (B.trans (h2.trans r3))).2.2 x g w0 h8,h0]);have er:o X.1 x w1=true:=(by rw[(A.trans (B.trans (h2.trans r3))).2.2 x g w1 w3,h1]);rw[wx x g wt,v.1.1,v.2 x wt er,qd,<- t9]
       have:=j1 x (((8*N*N+1:Nat):Int)*(((N+1:Nat):Int)*γ*D-2*R*dj))
        (8*((N*N-1:Nat):Int)*((N+1:Nat):Int)*γ) g
        (by rw[(A.trans w2).2.2 x g w0 h8,h0]) (by rw[(A.trans w2).2.2 x g w1 w3,h1])
        (by rw[z,v.1.1];exact hn) (by rw[z,v.1.1];exact r0) b2
        (by rw[z,v.1.1];exact hz)
        (by rw[z,v.1.1,a4 (wv.trans w2) g wq,u1])
       rwa[z,v.1.1] at this) with ⟨V,S,eB,lB,qk⟩
   exact ⟨V,S,eB,lB,λj=>(qk j).1,λj=>(qk j).2⟩) with
  ⟨qt,vf,e9,l9,l0⟩
 have f2:=vi.trans e9;have vt:P<e+qt.length:=by have:=(e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans e9))))))).2.1;omega
 rcases p0 e N L P qt e9.1 vt eb CW
  (λi=>(m0 i).1.m (e7.trans (e8.trans e9))) (λi=>(y i).m f2) with
  ⟨wo,CW',qr,ef,i1,qi⟩
 rcases c8 (M:=N) (α:=F N->G Nat) e (N*(4*L))
  (λgs' i S=>(∀j,a5 e gs' L (S j))/\∀(x:G J) (j:F N),x.length=e->a3 ((S j).map (o gs' x))=if o qx x P then a3 ((vf i j).map (o qt x)) else a3 ((QW i j).map (o U x)))
  (λi S he ⟨T,k1⟩=>⟨λj=>(T j).m he,λx j g=>by rw[a4 he g (T j).2,k1 x j g]⟩)
  wo qr.1
  (λQ i k=>by
   have t0:=qr.trans k;rcases p0 e N L P Q k.1 (by have:=t0.2.1;omega)
    (vf i) (QW i) (λj=>((l0 i).1 j).m t0) (λj=>(w4 i j).m (f2.trans t0)) with
    ⟨V,rW,em,lm,eu,vy⟩
   refine ⟨V,rW,em,lm,eu,λx j g=>?_⟩
   rw[vy x j g,(e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans t0)))))))).2.2 x g P hr,a4 t0 g ((l0 i).1 j).2,a4 (f2.trans t0) g (w4 i j).2]) with
  ⟨vr,QW',qg,vu,b1⟩
 refine ⟨vr,CW',QW',f2.trans (qr.trans qg),?_,λi=>(i1 i).m qg,λi j=>(b1 i).1 j,λx M b st g h0 h1 hM hb hC hQ vn ea vv qu qw=>?_⟩;{have eg:r4.1.length=h6.length+K*(60*K*K+28*K+13):=l4;have ei:r5.1.length=r4.1.length+15*L*L:=(by rw[l5,Y.1.1]);have ec:r7.1.length=r2.length+15*L*L:=(by rw[l7,E.1.1]);have eh:r8.1.length=r7.1.length+15*L*L:=(by rw[l8,f.1.1]);dsimp only[q3,L,K] at l1 l2 l3 eg ei l6 ec eh l9 ef vu ⊢;omega}
 . rcases qz x M b st.1 g h0 h1 hM hb hC ea vv qu with ⟨h9,ho⟩;cases v0:(k0 m M b st.1).1
   {have wf:p7 m M b st=st:=(by simp[p7,v0]);rw[wf];constructor;{intro i;rw[a4 qg g (i1 i).2,qi x i g,(e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans e9))))))).2.2 x g P hr,h9,v0,a4 f2 g (y i).2,qu i];rfl};{intro i j;rw[(b1 i).2 x j g,h9,v0,qw i j];rfl}}
   {
 rcases vn v0 with ⟨hkd,eo,hkc,hke,qf,i0,u2,z0,z1⟩;set a:=(k0 m M b st.1).2;set d:F N->Int:=λi=>∑j:F N,st.2 i j*a j;set γ:Int:=∑i:F N,a i*d i;set h3:=Nat.sqrt (γ.toNat*2^(3*b7 N));have r1:∀i,a3 ((dW i).map (o r6 x))=b5 L (d i):=λi=>
  (r i).2 x (st.2 i) a g h0 (qw i) ho
 have hγ_ev:a3 (kb.map (o h6 x))=b5 L γ:=
  evγ x a d g (by rw[(e1.trans e2).2.2 x g w0 h8,h0])
   (λi=>by rw[a4 e2 g (k2 i).2,ho i]) r1
 have qo:o h6 x w0=false:=(by rw[a1.2.2 x g w0 h8,h0]);have ws:o h6 x w1=true:=(by rw[a1.2.2 x g w1 w3,h1]);have f1:o r4.1 x w0=false:=(by rw[hl.2.2 x g w0 h8,h0]);have wj:o r4.1 x w1=true:=(by rw[hl.2.2 x g w1 w3,h1]);have hγ_nat:b5 L γ=γ.toNat:=by
  have we:γ.toNat<2^L:=by have:1<=2^(3*b7 N):=Dh;nlinarith
  have ee:0<=γ:=Fv hkd;set u:=γ.toNat;have hu:γ=(u:Int):=(Aa ee).symm;rw[hu,m7,X8 we]
 have wc:a3 ((q6 w0 kb (3*b7 N)).map (o h6 x))=γ.toNat*2^(3*b7 N):=(by rw[qsγ.2 x qo,hγ_ev,hγ_nat,De,X8 hke]);have i2:a3 (r4.2.map (o r4.1 x))=h3:=by rcases wp x g qo ws with ⟨vg,wz⟩;rw[wc] at vg wz;exact H5 vg wz
 have z2:a3 (c2.map (o r4.1 x))=b5 L (h3:Int):=by
  rw[hf.2 x f1,i2,m7];have we:h3<2^L:=by have hj:=k3 (r4.2.map (o r4.1 x));rw[Af,hh,i2] at hj;exact Ft hj (Y1 (by omega) (by dsimp[L,d8];omega))
  exact (X8 we).symm
 have y0:a3 (r5.2.map (o r5.1 x))=b5 L (((N+1:Nat):Int)*(h3:Int)):=(by rw[es x g f1,Y.1.1,Y.2 x f1 wj,z2,t9]);have qb:p7 m M b st=(λi=>st.1 i-tdiv (d i*((2^(2*b7 N):Nat):Int)) (((N+1:Nat):Int)*(h3:Int)),λi j=>tdiv (((8*N*N+1:Nat):Int)*(((N+1:Nat):Int)*γ*st.2 i j-2*d i*d j)) (8*((N*N-1:Nat):Int)*((N+1:Nat):Int)*γ)):=by dsimp only[p7];have hγn:¬ γ<=0:=not_le.mpr hkd;have el:h3≠0:=(by omega);simp[v0,a,d,γ,h3,hγn,el]
 rw[qb];constructor
 {
 intro i;rw[a4 qg g (i1 i).2,qi x i g,(e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans e9))))))).2.2 x g P hr,h9,v0];simp only[↓reduceIte];rw[a4 (e7.trans (e8.trans e9)) g (m0 i).1.2];exact (m0 i).2 x (st.1 i) (d i) (((N+1:Nat):Int)*(h3:Int)) g h0 h1
  (i0 i) u2 (Hv (Hu (by positivity) qf)) (qu i) (r1 i) y0}
 {
 intro i j;rw[(b1 i).2 x j g,h9,v0];simp only[↓reduceIte];have b0:8*((N*N-1:Nat):Int)*((N+1:Nat):Int)*γ≠0:=by have h4:4<=N*N:=Cs hN hN;have hj:(0:Int)<((N*N-1:Nat):Int):=(by exact_mod_cast (show 0<N*N-1 by omega));have vh:(0:Int)<((N+1:Nat):Int):=(by exact_mod_cast (show 0<N+1 by omega));exact Hv (Hu (Hu (Hu (by norm_num) hj) vh) hkd)
 exact (l0 i).2 j x (st.2 i j) (d i) (d j) γ g h0 h1 (z1 i j) z0 b0
  (qw i j) (r1 i) (r1 j) hγ_ev}}
def x1 (N R0:Nat):Nat:=y2 N*q3 N R0+N*(11*d8 N)
lemma Q7 (d N R0 m w0 w1:Nat)(hN:2<=N)(hm:m<=N)(h:G Z)(hv:d4 d h)(B:w0<d+h.length)(C:w1<d+h.length)(MW:F R0->F N->G Nat)(V:∀s i,a5 d h (d8 N) (MW s i))(bW:F R0->G Nat)(Y:∀s,a5 d h (d8 N) (bW s)):∃(gs':G Z) (cntW:F N->G Nat),a9 d h gs'/\gs'.length<=h.length+x1 N R0/\(∀i,a5 d gs' (m+2) (cntW i))/\∀(x:G J) (M:F R0->F N->Int) (b:F R0->Int) (cstar:F N->Nat),x.length=d->o h x w0=false->o h x w1=true->(∀s i,(M s i).natAbs<=2)->(∀i,cstar i<=m)->(∀s,(∑i:F N,M s i*(cstar i:Int))=b s)->(∀u:F N->O,(∀i,0<=u i)->(∀s,(∑i:F N,(M s i:O)*u i)=(b s:O))->∀i,u i=(cstar i:O))->(∀s i,a3 ((MW s i).map (o h x))=b5 (d8 N) (M s i))->(∀s,a3 ((bW s).map (o h x))=b5 (d8 N) (b s))->∀i,a3 ((cntW i).map (o gs' x))=cstar i:=by
 set L:=d8 N;have v1:b7 N+(m+2)<=L:=by dsimp[L,d8,q7,b7];nlinarith
 have T:∀t ≤ y2 N,∃(gs':G Z) (CW':F N->G Nat) (QW':F N->F N->G Nat),a9 d h gs'/\gs'.length<=h.length+t*q3 N R0/\(∀i,a5 d gs' L (CW' i))/\(∀i j,a5 d gs' L (QW' i j))/\∀(x:G J) (M:F R0->F N->Int) (b:F R0->Int) (cstar:F N->Nat),x.length=d->o h x w0=false->o h x w1=true->(∀s i,(M s i).natAbs<=2)->(∀i,cstar i<=m)->(∀s,(∑i:F N,M s i*(cstar i:Int))=b s)->(∀u:F N->O,(∀i,0<=u i)->(∀s,(∑i:F N,(M s i:O)*u i)=(b s:O))->∀i,u i=(cstar i:O))->(∀s i,a3 ((MW s i).map (o h x))=b5 L (M s i))->(∀s,a3 ((bW s).map (o h x))=b5 L (b s))->
  let st:=(List.range t).foldl (λst _=>p7 m M b st) (B7 N)
  (∀i,a3 ((CW' i).map (o gs' x))=b5 L (st.1 i))/\
  (∀i j,a3 ((QW' i j).map (o gs' x))=b5 L (st.2 i j)):=by
  intro t
  induction t with
  | zero=>
   intro _;refine ⟨h,λ_=>f9 w0 w1 L 0,λi j=>if i=j then f9 w0 w1 L (((4*N^4:Nat):Int)*((2^b7 N:Nat):Int)) else f9 w0 w1 L 0,
    a9.refl hv,by simp,
    λ_=>(f8 d h B C L 0).1,
    λi j=>by dsimp only;split_ifs <;> exact (f8 d h B C L _).1,
    λx M b cstar _ D E _ _ _ _ _ _=>?_⟩
   refine ⟨λi=>by simpa[B7] using (f8 d h B C L 0).2 x D E,
    λi j=>by dsimp only[List.range_zero,List.foldl_nil,B7];split_ifs <;> exact (f8 d h B C L _).2 x D E⟩
  | succ t ih=>
   intro r2;rcases ih (by omega) with ⟨S,I,l8,r,l1,g,e5,h4⟩;rcases P4 d N R0 m w0 w1 hN hm S r.1 (by have:=r.2.1;omega) (by have:=r.2.1;omega)
    MW (λs i=>(V s i).m r) bW (λs=>(Y s).m r) I g l8 e5 with
    ⟨h6,m0,l3,e2,l2,e3,v0,l7⟩
   refine ⟨h6,m0,l3,r.trans e2,by rw[Dc];omega,e3,v0,
    λx M b cstar v D E hM e f k U Q=>?_⟩
   have h5:∀s,|b s|<=2*(N:Int)*(m:Int):=λs=>by
    rw[<-f s]
    calc |∑i:F N,M s i*(cstar i:Int)|<=∑i:F N,|M s i*(cstar i:Int)|:=Ac _ _
     _<=∑_i:F N,2*(m:Int):=Z5 (λi _=>by
          rw[Gr,Gp (Jy _)];have l0:|M s i|<=2:=by rw[Fb];exact_mod_cast hM s i
          exact Ii l0 (by exact_mod_cast e i) (Jy _) (by norm_num))
     _=2*(N:Int)*(m:Int):=by simp;ring
   have H:=(N7 hN m hm M hM b cstar e f k).2.2.2 t (by omega);rcases h4 x M b cstar v D E hM e f k U Q with ⟨e8,l6⟩;have h3:=l7 x M b ((List.range t).foldl (λst _=>p7 m M b st) (B7 N))
    v (by rw[r.2.2 x v w0 B,D]) (by rw[r.2.2 x v w1 C,E])
    hM h5 H.1 H.2.1 H.2.2
    (λs i=>by rw[a4 r v (V s i).2,U s i])
    (λs=>by rw[a4 r v (Y s).2,Q s]) e8 l6
   simpa[Lm,Ck] using h3
 rcases T (y2 N) Hi with ⟨S,I,_,r,l1,g,_,h4⟩;rcases c8 (M:=N) (α:=G Nat) d (11*L)
  (λgs' i w=>a5 d gs' (m+2) w/\∀(x:G J) (z:Int) (c:Nat),x.length=d->o h x w0=false->o h x w1=true->0<z+((2^(b7 N-1):Nat):Int)->|z+((2^(b7 N-1):Nat):Int)| < (2^(L-1):Int)->J1 N z=c->c<=m->a3 ((I i).map (o S x))=b5 L z->a3 (w.map (o gs' x))=c)
  (λi w he ⟨w4,l5⟩=>⟨w4.m he,λx z c v D E hp ha hr hc hz=>by
   rw[a4 he v w4.2,l5 x z c v D E hp ha hr hc hz]⟩)
  S r.1
  (λA i y=>by
   have X:w0<d+A.length:=by have:=(r.trans y).2.1;omega
   have w5:w1<d+A.length:=by have:=(r.trans y).2.1;omega
   have n:=f8 d A X w5 L ((2^(b7 N-1):Nat):Int);rcases p2 d (I i) (f9 w0 w1 L ((2^(b7 N-1):Nat):Int))
    (by rw[(g i).1,n.1.1]) A w0 y.1 ((g i).m y).2 n.1.2 X with
    ⟨l9,k1,h2,e0,h9⟩
   set R:=m6 d A (I i) (f9 w0 w1 L ((2^(b7 N-1):Nat):Int)) w0;set P:=(R.2.drop (b7 N)).take (m+2);refine ⟨R.1,P,l9,by rw[k1,(g i).1],
    ⟨by simp[P,h2,(g i).1];omega,λw hw=>e0 w (List.mem_of_mem_drop (Js hw))⟩,
    λx z c v D E hp ha hr hc hz=>?_⟩
   have e6:o A x w0=false:=(by rw[(r.trans y).2.2 x v w0 B,D]);have k2:o A x w1=true:=(by rw[(r.trans y).2.2 x v w1 C,E]);have e4:a3 (R.2.map (o R.1 x))=(z+((2^(b7 N-1):Nat):Int)).toNat:=by
    rw[h9 x v,(g i).1,a4 y v (g i).2,hz,n.2 x e6 k2,e6];simp only[p5,X9,↓reduceIte,Z6];rw[<-M6];have v2:(z+((2^(b7 N-1):Nat):Int)).toNat<2^L:=by
     have e7:=(Iv.mp ha).2;have e9:(2^(L-1):Int)<=((2^L:Nat):Int):=by have h8:2^(L-1)<=2^L:=Y1 (by omega) (Oi _ _);exact_mod_cast h8
     have r1:z+((2^(b7 N-1):Nat):Int)<((2^L:Nat):Int):=Ft e7 e9;omega
    set u:=(z+((2^(b7 N-1):Nat):Int)).toNat;have hu:z+((2^(b7 N-1):Nat):Int)=(u:Int):=(Aa (Fv hp)).symm;rw[hu,m7,X8 v2]
   have K:(z+((2^(b7 N-1):Nat):Int)).toNat/2^b7 N=c:=by rw[<-hr];unfold J1;have l4:0<=z+((2^(b7 N-1):Nat):Int):=Fv hp;set u:=(z+((2^(b7 N-1):Nat):Int)).toNat;have hu:z+((2^(b7 N-1):Nat):Int)=(u:Int):=(Aa l4).symm;rw[hu,<- Int.natCast_ediv,Km]
   have h7:c<2^(m+2):=Fu hc (Hj Y2 (Ae (by omega) (by omega)));simp only[P,Ky,List.map_drop,N3,U3,e4,K,X8 h7]) with
  ⟨h6,cntW,e2,l2,W⟩
 refine ⟨h6,cntW,r.trans e2,by dsimp only[x1,L] at l1 l2 ⊢;omega,λi=>(W i).1,
  λx M b cstar v D E hM e f k U Q i=>?_⟩
 rcases N7 hN m hm M hM b cstar e f k with ⟨r0,w2,w3,_⟩;exact (W i).2 x ((p8 m M b).1 i) (cstar i) v D E (w2 i) (w3 i) (r0 i) (e i)
  ((h4 x M b cstar v D E hM e f k U Q).1 i)
lemma R7 {d:Nat}{b:G Z}{w0:Nat}{v:G Nat}(e:a5 d b 2 v){x:G J}{a:F 3}(f:a3 (v.map (o b x))=a.val):o b x (v.getD 0 w0)=decide (a=1)/\o b x (v.getD 1 w0)=decide (a=2):=by
 match i:v with
 | [u0,u1]=>
  simp only[Oe,Of,Ab,By,a3] at f ⊢;cases g:o b x u0 <;> cases h:o b x u1 <;>
   simp only[g,h,p5,X9,↓reduceIte] at f ⊢ <;>
   fin_cases a <;> simp_all
 | [] | [_] | _ :: _ :: _ :: _=>have:=e.1;simp at this
lemma L8 {k:Nat}(v:F k->F 3):b4 v=if s3 (-v) then -v else v:=by
 rcases d5 v with f|⟨d,b⟩|⟨b,d⟩
 . subst f;have e:¬ s3 (-(0:F k->F 3)):=by rw[Hm];exact λh=>u8 h rfl
   simp[b4,e]
 {simp[b4,d,b]};{simp[b4,b,d]}
lemma R1 {k:Nat}(v:F k->F 3):((Ow k).foldl (λ(st:J × J) (i:F k)=>(st.1||(decide (v i=1)||decide (v i=2)),st.2||(!st.1&&decide (v i=2)))) (false,false)).2=decide (s3 (-v)):=by
 have x:∀n ≤ k,((Ow k).take n).foldl (λ(st:J × J) (i:F k)=>(st.1||(decide (v i=1)||decide (v i=2)),st.2||(!st.1&&decide (v i=2)))) (false,false)=(decide (∃i:F k,i.val<n/\v i≠0),decide (∃i:F k,i.val<n/\v i=2/\∀f <  i,v f=0)):=by
  intro n
  induction n with
  | zero=>intro _;simp
  | succ n H=>
   intro E;have z:(Ow k).take (n+1)=(Ow k).take n++[⟨n,E⟩]:=by
    apply Cp;{simp;omega}
    {
 intro i C j;simp only[Ov,Ci];by_cases y:i<n;{rw[Np (by rw[Bw,Z9];omega)];simp}
 {
 have B:i=n:=by simp at C;omega
 subst B;rw[Nn (by rw[Bw,Z9];omega)];simp}}
   rw[z,Ck,H (by omega),Y6,Cj];set e:F k:=⟨n,E⟩;ext
   {
 dsimp only;have A:(decide (v e=1)||decide (v e=2))=decide (v e≠0):=by rcases y7 (v e) with h|h|h <;> simp[h]
 rw[A];have g:((∃i:F k,i.val<n/\v i≠0)\/v e≠0)↔(∃i:F k,i.val<n+1/\v i≠0):=by constructor;{rintro (⟨i,y,w⟩|w);{exact ⟨i,by omega,w⟩};{exact ⟨e,by simp[e],w⟩}};{rintro ⟨i,y,w⟩;by_cases s:i.val<n;{exact Or.inl ⟨i,s,w⟩};{have:i=e:=Ag (by dsimp[e];omega);subst this;exact Or.inr w}}
 rw[Ec];simp only[Bool.or_eq_true,Gz];exact g}
   {
 dsimp only;have g:((∃i:F k,i.val<n/\v i=2/\∀f <  i,v f=0)\/(¬ ∃i:F k,i.val<n/\v i≠0)/\v e=2)↔(∃i:F k,i.val<n+1/\v i=2/\∀f <  i,v f=0):=by
  constructor
  {
 rintro (⟨i,y,j,b⟩|⟨u,j⟩);{exact ⟨i,by omega,j,b⟩}
 {
 refine ⟨e,by simp[e],j,λf d=>?_⟩
 by_contra r;exact u ⟨f,d,r⟩}}
  {rintro ⟨i,y,j,b⟩;by_cases s:i.val<n;{exact Or.inl ⟨i,s,j,b⟩};{have:i=e:=Ag (by dsimp[e];omega);subst this;exact Or.inr ⟨λ⟨f,d,r⟩=>r (b f d),j⟩}}
 rw[Ec];simp only[Bool.or_eq_true,Bool.and_eq_true,Ed,Gz,decide_eq_false_iff_not];exact g}
 have D:=x k Hi;rw[Cq (by simp)] at D;rw[D];dsimp only;congr 1;apply propext;constructor;{rintro ⟨i,_,j,b⟩;refine ⟨i,by simp[j];decide,λf d=>by simp[b f d]⟩}
 . rintro ⟨i,C,b⟩;refine ⟨i,i.isLt,?_,λf d=>?_⟩
   {
 have:=C;simp only[Fj] at this;rcases y7 (v i) with h|h|h
 {rw[h] at this;exact Hh this (by decide)};{rw[h] at this;exact Hh this (by decide)};{exact h}}
   {
 have:=b f d;simp only[Fj] at this;rcases y7 (v f) with h|h|h
 {exact h};{rw[h] at this;exact Hh this (by decide)};{rw[h] at this;exact Hh this (by decide)}}
def u6 (k:Nat):Nat:=k*5+k*8
lemma Q9 (b k w0:Nat)(C:G Z)(hv:d4 b C)(H:w0<b+C.length)(D:F k->G Nat)(f:∀i,a5 b C 2 (D i)):∃(gs':G Z) (outW:F k->G Nat),a9 b C gs'/\gs'.length<=C.length+u6 k/\(∀i,a5 b gs' 2 (outW i))/\∀(x:G J) (v:F k->F 3),x.length=b->o C x w0=false->(∀i,a3 ((D i).map (o C x))=(v i).val)->∀i,a3 ((outW i).map (o gs' x))=(b4 v i).val:=by
 have Y:∀(is:G (F k)) (d:G Z) (seenW e:Nat),a9 b C d->seenW<b+d.length->e<b+d.length->∃(gs':G Z) (seenW' firstW':Nat),a9 b d gs'/\gs'.length<=d.length+is.length*5/\seenW'<b+gs'.length/\firstW'<b+gs'.length/\∀(x:G J) (v:F k->F 3) (y:J × J),x.length=b->(∀i,a3 ((D i).map (o C x))=(v i).val)->o d x seenW=y.1->o d x e=y.2->
  let h8:=is.foldl (λ(y:J × J) (i:F k)=>
   (y.1||(decide (v i=1)||decide (v i=2)),y.2||(!y.1&&decide (v i=2)))) y
  o gs' x seenW'=h8.1/\o gs' x firstW'=h8.2:=by
  intro is
  induction is with
  | nil=>
   intro d V fW r I h1;exact ⟨d,V,fW,a9.refl r.1,by simp,I,h1,λ_ _ _ _ _ hs hf=>⟨hs,hf⟩⟩
  | cons n s2 ih=>
   intro d V fW r I h1;have U:w0<b+d.length:=by have:=r.2.1;omega
   set b0:=(D n).getD 0 w0;set T:=(D n).getD 1 w0;have e0:b0<b+d.length:=k5 ((f n).m r).2 U;have w1:T<b+d.length:=k5 ((f n).m r).2 U;rcases o8 b d r.1 b0 T e0 w1 with ⟨z,l1,l9,X⟩;set E:=D1 b d b0 T;rcases i9 b E.1 z.1 V (by have:=z.2.1;omega) with ⟨B,l2,l7,l6⟩;set R:=q8 b E.1 V;rcases f5 b R.1 B.1 R.2 T l7 (by have:=(z.trans B).2.1;omega) with ⟨S,l3,v1,r6⟩;set Q:=i6 b R.1 R.2 T;rcases o8 b Q.1 S.1 fW Q.2 (by have:=(z.trans (B.trans S)).2.1;omega) v1 with ⟨e4,l4,w4,e9⟩;set r4:=D1 b Q.1 fW Q.2;rcases o8 b r4.1 e4.1 V E.2 (by have:=(z.trans (B.trans (S.trans e4))).2.1;omega)
    (by have:=(B.trans (S.trans e4)).2.1;omega) with ⟨e5,l5,e8,l0⟩
   set r5:=D1 b r4.1 V E.2;have h4:=z.trans (B.trans (S.trans (e4.trans e5)));rcases ih r5.1 r5.2 r4.2 (r.trans h4) e8 (by have:=e5.2.1;omega) with
    ⟨gs',s1,m0,h2,r8,w5,r7,L⟩
   refine ⟨gs',s1,m0,h4.trans h2,?_,w5,r7,λx v y g h hs hf=>?_⟩;{have u2:E.1.length=d.length+1:=l1;have u1:R.1.length=E.1.length+1:=l2;have u0:Q.1.length=R.1.length+1:=l3;have y0:r4.1.length=Q.1.length+1:=l4;have t0:r5.1.length=r4.1.length+1:=l5;simp only[Y3,Dc];omega}
   {
 rcases R7 (w0:=w0) (f n) (h n) with ⟨w2,v0⟩;have N:o d x b0=decide (v n=1):=(by rw[r.2.2 x g b0 (k5 (f n).2 H),w2]);have A:o d x T=decide (v n=2):=(by rw[r.2.2 x g T (k5 (f n).2 H),v0]);have w3:o E.1 x E.2=(decide (v n=1)||decide (v n=2)):=by rw[X x g,N,A]
 have r9:o R.1 x R.2= !y.1:=(by rw[l6 x g,z.2.2 x g V I,hs]);have r0:o Q.1 x Q.2=(!y.1&&decide (v n=2)):=(by rw[r6 x g,r9,(z.trans B).2.2 x g T w1,A]);have e6:o r5.1 x r4.2=(y.2||(!y.1&&decide (v n=2))):=(by rw[e5.2.2 x g r4.2 w4,e9 x g,(z.trans (B.trans S)).2.2 x g fW h1,hf,r0]);have v2:o r5.1 x r5.2=(y.1||(decide (v n=1)||decide (v n=2))):=(by rw[l0 x g,(z.trans (B.trans (S.trans e4))).2.2 x g V I,hs,(B.trans (S.trans e4)).2.2 x g E.2 l9,w3]);simpa[Y6] using L x v (y.1||(decide (v n=1)||decide (v n=2)),y.2||(!y.1&&decide (v n=2))) g h v2 e6}
 rcases Y (Ow k) C w0 w0 (a9.refl hv) H H with
  ⟨h6,_,e,z,l1,_,e7,X⟩
 rcases c8 (M:=k) (α:=G Nat) b 8
  (λgs' i w=>a5 b gs' 2 w/\∀(x:G J) (v:F k->F 3),x.length=b->o C x w0=false->(∀j,a3 ((D j).map (o C x))=(v j).val)->a3 (w.map (o gs' x))=(b4 v i).val)
  (λi w he ⟨h5,k1⟩=>⟨h5.m he,λx v g h0 h=>by
   rw[a4 he g h5.2,k1 x v g h0 h]⟩)
  h6 z.1
  (λh3 i P=>by
   have s:=z.trans P;have h9:w0<b+h3.length:=by have:=s.2.1;omega
   have u:=C6 b h3 h9 (D i) ((f i).m s);rcases g4 b e (M8 w0 (D i)) (D i) (by rw[u.1.1,(f i).1])
    h3 P.1 (by have:=P.2.1;omega) u.1.2 ((f i).m s).2 with
    ⟨em,lm,h7,l8,s0⟩
   refine ⟨_,_,em,by rw[lm,u.1.1],⟨by rw[h7,u.1.1],l8⟩,λx v g h0 h=>?_⟩
   have K:o h6 x e=decide (s3 (-v)):=by have:=(X x v (false,false) g h h0 h0).2;simpa[R1] using this
   rw[s0 x g,P.2.2 x g e e7,K,L8];by_cases hp:s3 (-v);{simp only[hp,Gv,↓reduceIte];exact u.2 x (v i) (by rw[a4 s g (f i).2,h i])}
   . simp only[hp,Gw,X9,↓reduceIte];rw[a4 s g (f i).2,h i]) with ⟨k2,outW,B,l2,W⟩
 refine ⟨k2,outW,z.trans B,?_,λi=>(W i).1,λx v g h0 h i=>(W i).2 x v g h0 h⟩
 dsimp only[u6];simp only[Z9] at l1;omega
def s4 (N k:Nat):Nat:=N*(N*(k*11+k)+N+1)
lemma O4 (b N k w0 w1:Nat)(n:G Z)(hv:d4 b n)(R:w0<b+n.length)(h3:w1<b+n.length)(d:F N->F k->G Nat)(h:∀idx i,a5 b n 2 (d idx i)):∃(gs':G Z) (isFirstW:F N->Nat),a9 b n gs'/\gs'.length<=n.length+s4 N k/\(∀idx,isFirstW idx<b+gs'.length)/\∀(x:G J) (cand:F N->F k->F 3),x.length=b->o n x w0=false->o n x w1=true->(∀idx i,a3 ((d idx i).map (o n x))=(cand idx i).val)->∀idx,o gs' x (isFirstW idx)=decide (∀idx':F N,idx'.val< idx.val->cand idx'≠cand idx):=by
 rcases c8 (M:=N) (α:=Nat) b (N*(k*11+k)+N+1)
  (λgs' idx w=>w<b+gs'.length/\∀(x:G J) (cand:F N->F k->F 3),x.length=b->o n x w0=false->o n x w1=true->(∀j i,a3 ((d j i).map (o n x))=(cand j i).val)->o gs' x w=decide (∀idx':F N,idx'.val< idx.val->cand idx'≠cand idx))
  (λidx w K ⟨y,A⟩=>⟨by have:=K.2.1;omega,λx cand e r u s=>by
   rw[K.2.2 x e w y,A x cand e r u s]⟩)
  n hv
  (λh8 idx I=>by
   rcases c8 (M:=N) (α:=Nat) b (k*11+k) (λgs' idx' w=>w<b+gs'.length/\∀(x:G J) (cand:F N->F k->F 3),x.length=b->o n x w0=false->o n x w1=true->(∀j i,a3 ((d j i).map (o n x))=(cand j i).val)->o gs' x w=decide (idx'.val< idx.val/\cand idx'=cand idx))
    (λidx' w K ⟨y,A⟩=>⟨by have:=K.2.1;omega,λx cand e r u s=>by
     rw[K.2.2 x e w y,A x cand e r u s]⟩)
    h8 I.1
    (λz idx' Q=>by
     have E:=I.trans Q;by_cases H:idx'.val< idx.val
     {
 rcases c8 (M:=k) (α:=Nat) b 11
  (λgs' i w=>w<b+gs'.length/\∀(x:G J) (cand:F N->F k->F 3),
   x.length=b->o n x w0=false->o n x w1=true->
   (∀j i0,a3 ((d j i0).map (o n x))=(cand j i0).val)->
   o gs' x w=decide (cand idx' i=cand idx i))
  (λi w K ⟨y,A⟩=>⟨by have:=K.2.1;omega,λx cand e r u s=>by
   rw[K.2.2 x e w y,A x cand e r u s]⟩)
  z Q.1
  (λh2 i T=>by
   have f:=E.trans T;rcases q2 b h2 T.1 (w0:=w0) (by have:=f.2.1;omega)
    (d idx' i) (d idx i) (by rw[(h idx' i).1,(h idx i).1])
    ((h idx' i).m f).2 ((h idx i).m f).2 with ⟨h4,Y,w2,V⟩
   refine ⟨_,_,h4,by rw[Y,(h idx' i).1],w2,λx cand e r _ s=>?_⟩
   rw[V x e (by rw[f.2.2 x e w0 R,r]),
    a4 f e (h idx' i).2,a4 f e (h idx i).2,
    s idx' i,s idx i]
   simp[Fc]) with ⟨h9,L,W,lA,C⟩
 rcases J0 b ((Ow k).map L) h9 w1 W.1
  (by have:=(E.trans W).2.1;omega)
  (λw y=>by rcases Ca.mp y with ⟨i,_,rfl⟩;exact (C i).1) with
  ⟨ea,la,wa,h6⟩
 refine ⟨_,_,W.trans ea,by simp only[Af,Z9] at la;omega,wa,
  λx cand e r u s=>?_⟩
 rw[h6 x e,(E.trans W).2.2 x e w1 h3,u,Dv];simp only[H,Fn];by_cases v:cand idx'=cand idx;{simp only[v,Gv];rw[Lz];intro w y;rcases Ca.mp y with ⟨i,_,rfl⟩;rw[(C i).2 x cand e r u s,v];simp};{simp only[v,Gw];rw[Ee];intro g;apply v;funext i;have hi:=Lz.mp g (L i) (Ca.mpr ⟨i,Cd i,rfl⟩);rw[(C i).2 x cand e r u s] at hi;exact Ha hi}}
     . refine ⟨z,w0,a9.refl Q.1,by omega,by have:=E.2.1;omega,
        λx cand e r _ _=>by rw[E.2.2 x e w0 R,r];simp[H]⟩) with
    ⟨z,B,X,l1,D⟩
   rcases x9 b ((Ow N).map B) z w0 X.1
    (by have:=(I.trans X).2.1;omega)
    (λw y=>by rcases Ca.mp y with ⟨idx',_,rfl⟩;exact (D idx').1) with
    ⟨eo,lo,wo,h5⟩
   set ro:=y4 b z w0 ((Ow N).map B);rcases i9 b ro.1 eo.1 ro.2 wo with ⟨en,ln,wn,h7⟩;refine ⟨_,_,X.trans (eo.trans en),by
    have w3:ro.1.length=z.length+N:=(by simpa using lo);omega,wn,λx cand e r u s=>?_⟩
   rw[h7 x e,h5 x e,(I.trans X).2.2 x e w0 R,r,Dz];by_cases g:∀idx':F N,idx'.val< idx.val->cand idx'≠cand idx;{rw[Gx g,Ed];rw[Cl];intro w y;rcases Ca.mp y with ⟨idx',_,rfl⟩;rw[(D idx').2 x cand e r u s];by_cases S:idx'.val< idx.val/\cand idx'=cand idx;{exact Hh S.2 (g idx' S.1)};{rw[Gy S];decide}}
   . rw[Gy g,Bool.not_eq_false'];push Not at g;rcases g with ⟨idx',H,v⟩;rw[Cm];refine ⟨B idx',Ca.mpr ⟨idx',Cd idx',rfl⟩,?_⟩
     rw[(D idx').2 x cand e r u s];simp[H,v]) with ⟨gs',isFirstW,f,U,P⟩
 exact ⟨gs',isFirstW,f,U,λidx=>(P idx).1,λx cand e r u s idx=>(P idx).2 x cand e r u s⟩
def n6 {k m N:Nat}(d:F N->F k->F 3)(e:F N->Nat):F m->F k->F 3:=
 ((Ow N).foldl (λ(st:(F m->F k->F 3) × Nat) idx=>
  let b:=st.2+e idx
  (λj=>if st.2<=j.val/\j.val<b then d idx else st.1 j,b)) (λ_ _=>0,0)).1
lemma I2 {α:Type}[DecidableEq α]{m:Nat}(f g:F m->α)(h:∀a,(univ.filter (λj:F m=>f j=a)).card=(univ.filter (λj:F m=>g j=a)).card):∃π:Perm (F m),∀j,f j=g (π j):=by
 let b:∀a:α,{j:F m // f j=a} ≃ {j:F m // g j=a}:=λa=>
  Fintype.equivOfCardEq (by simpa[Fintype.card_subtype] using h a)
 let e:Perm (F m):=(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight b).trans (Equiv.sigmaFiberEquiv g));refine ⟨e,λj=>?_⟩
 have d:g (e j)=g (b (f j) ⟨j,rfl⟩).1:=rfl;rw[d,(b (f j) ⟨j,rfl⟩).2]
lemma E9 {k m N:Nat}(A:F k->F m->F 3)(g:F N->F k->F 3)(w3:∀idx,d6 (g idx))(s:F N->Nat)(w1:∑idx:F N,s idx=m)(w4:∀u:F k->F 3,d6 u->(∑idx∈univ.filter (λidx=>g idx=u),s idx)=i4 A u):∃(π:Perm (F m)) (keep:F m->J),∀j i,n6 g s j i=if keep j then A i (π j) else -A i (π j):=by
 let e:Nat->Nat:=λn=>∑idx∈univ.filter (λidx:F N=>idx.val<n),s idx;have f:∀(n:Nat) (Q:n<N),e (n+1)=e n+s ⟨n,Q⟩:=λn Q=>by
  have E:univ.filter (λidx:F N=>idx.val<n+1)=insert ⟨n,Q⟩ (univ.filter (λidx:F N=>idx.val<n)):=by ext idx;simp only[X4,X5,Fn,Bm,Fc];omega
  have e0:(⟨n,Q⟩:F N)∉univ.filter (λidx:F N=>idx.val<n):=(by simp);dsimp[e];rw[E,Au e0,Fy]
 have r:∀{a b:Nat},a<=b->e a<=e b:=λl1=>
  Az (λidx V=>by simp only[X4,X5,Fn] at V ⊢;omega)
 have v:e N=m:=by
  have E:univ.filter (λidx:F N=>idx.val<N)=univ:=by ext idx;simp[idx.isLt]
  dsimp[e];rw[E,w1]
 let y:=λ(W:(F m->F k->F 3) × Nat) (idx:F N)=>
  let H:=W.2+s idx
  (λj=>if W.2<=j.val/\j.val<H then g idx else W.1 j,H)
 have h3:∀n ≤ N,
  let W:=((Ow N).take n).foldl y (λ_ _=>0,0)
  W.2=e n/\
  (∀j:F m,j.val<e n->∃idx:F N,idx.val<n/\e idx.val<=j.val/\j.val<e idx.val+s idx/\W.1 j=g idx)/\
  (∀j:F m,e n<=j.val->W.1 j=0):=by
  intro n
  induction n with
  | zero=>
   intro _;refine ⟨by simp[e],λj M=>by simp[e] at M,λ_ _=>rfl⟩
  | succ n ih=>
   intro Q;rcases ih (by omega) with ⟨D,v1,v2⟩;have w5:(Ow N).take (n+1)=(Ow N).take n++[⟨n,Q⟩]:=by
    apply Cp;{simp;omega}
    {
 intro i C h7;simp only[Ov,Ci];by_cases hi:i<n;{rw[Np (by rw[Bw,Z9];omega)];simp}
 {
 have e2:i=n:=by simp at C;omega
 subst e2;rw[Nn (by rw[Bw,Z9];omega)];simp}}
   dsimp only;rw[w5,Ck,Y6,Cj];dsimp only[y];rw[D,<- f n Q];refine ⟨rfl,λj M=>?_,λj M=>?_⟩;{by_cases e7:j.val<e n;{have K:¬ (e n<=j.val/\j.val<e (n+1)):=(by omega);simp only[K,↓reduceIte];rcases v1 j e7 with ⟨idx,V,C,h7,P⟩;exact ⟨idx,by omega,C,h7,P⟩};{have e4:e n<=j.val/\j.val<e (n+1):=⟨by omega,M⟩;simp only[e4,and_self,↓reduceIte];exact ⟨⟨n,Q⟩,Y7 n,by dsimp only;omega,by dsimp only;rw[<-f n Q];exact M,rfl⟩}};{have K:¬ (e n<=j.val/\j.val<e (n+1)):=(by omega);simp only[K,↓reduceIte];exact v2 j (Fr (r (Nat.le_succ n)) M)}
 rcases h3 N Hi with ⟨_,z,_⟩;rw[Cq (by simp)] at z;have x:∀j:F m,∃! idx:F N,e idx.val<=j.val/\j.val<e idx.val+s idx:=by
  intro j;rcases z j (by rw[v];exact j.isLt) with ⟨idx,_,C,D,_⟩;refine ⟨idx,⟨C,D⟩,λidx' ⟨l0,k1⟩=>?_⟩
  by_contra h5;rcases Jc (Fin.val_ne_of_ne h5) with e8|e9
  {
 have:e idx'.val+s idx'<=e idx.val:=by rw[<-f idx'.val idx'.isLt];exact r (by omega)
 omega}
  {
 have:e idx.val+s idx<=e idx'.val:=by rw[<-f idx.val idx.isLt];exact r (by omega)
 omega}
 have w2:∀(j:F m) (idx:F N),e idx.val<=j.val->j.val<e idx.val+s idx->n6 g s j=g idx:=by
  intro j idx C D;rcases z j (by rw[v];exact j.isLt) with ⟨U,_,e1,e3,h8⟩;have v0:idx=U:=by rcases x j with ⟨u,_,hu⟩;exact (hu idx ⟨C,D⟩).trans (hu U ⟨e1,e3⟩).symm
  subst v0;exact h8
 have B:∀u:F k->F 3,(univ.filter (λj:F m=>n6 g s j=u)).card=(univ.filter (λj:F m=>b4 (i8 A j)=u)).card:=by
  intro u;let I:F N->Fs (F m):=λidx=>univ.filter (λj:F m=>e idx.val<=j.val/\j.val<e idx.val+s idx);have L:∀idx:F N,(I idx).card=s idx:=λidx=>by
   have k2:e idx.val+s idx<=m:=by rw[<-v,<- f idx.val idx.isLt];exact r (by omega)
   have h9:(I idx).card=(Finset.range (s idx)).card:=by
    refine Ax (λ(j:F m) _=>j.val-e idx.val)
     (λj M=>by simp only[I,X4,X5,Fn] at M;simp;omega)
     (λj1 T j2 S P=>by
      simp only[I,X4,X5,Fn] at T S;exact Ag (by omega))
     (λd hd=>by
      simp only[Bc] at hd;refine ⟨⟨e idx.val+d,by omega⟩,by simp[I];omega,by simp⟩)
   simpa using h9
  have h4:Set.PairwiseDisjoint (↑(univ.filter (λidx:F N=>g idx=u)):Set (F N)) I:=by intro i1 _ i2 _ h5;dsimp[Function.onFun];rw[Ao];intro j T S;simp only[I,X4,X5,Fn] at T S;rcases x j with ⟨w,_,hw⟩;exact h5 ((hw i1 T).trans (hw i2 S).symm)
  have R:(univ.filter (λidx:F N=>g idx=u)).biUnion I=univ.filter (λj:F m=>n6 g s j=u):=by ext j;simp only[Ba,X4,X5,Fn,I];constructor;{rintro ⟨idx,hc,C,D⟩;rw[w2 j idx C D,hc]};{intro P;rcases z j (by rw[v];exact j.isLt) with ⟨idx,_,C,D,Y⟩;exact ⟨idx,Y.symm.trans P,C,D⟩}
  have h6:(univ.filter (λj:F m=>n6 g s j=u)).card=∑idx∈univ.filter (λidx:F N=>g idx=u),s idx:=by rw[<-R,Finset.card_biUnion h4];exact X7 rfl (λidx _=>L idx)
  rw[h6];by_cases X:d6 u;{exact w4 u X}
  {
 have C:univ.filter (λidx:F N=>g idx=u)=∅:=by ext idx;simp only[X4,X5,Fn,Bg,Fp];intro h;exact X (h▸w3 idx)
 have D:univ.filter (λj:F m=>b4 (i8 A j)=u)=∅:=by ext j;simp only[X4,X5,Fn,Bg,Fp];intro h;exact X (h▸f7 (i8 A j))
 rw[C,D];simp}
 rcases I2 (n6 g s) (λj=>b4 (i8 A j)) B with ⟨π,hπ⟩;let keep:F m->J:=λj=>decide (s3 (i8 A (π j))\/i8 A (π j)=0);refine ⟨π,keep,λj i=>?_⟩
 have M:=Hg (hπ j) i;rw[M];dsimp[keep];rcases d5 (i8 A (π j)) with h0|⟨hp,w0⟩|⟨w0,hp⟩
 {have e6:A i (π j)=0:=Hg h0 i;simp[b4,h0,e6]};{simp[b4,hp,i8]};{have e5:i8 A (π j)≠0:=λh0=>u8 hp (by rw[h0,Hm]);simp[b4,w0,hp,e5,i8]}
def k9 (N m k:Nat):Nat:=N*(11*(m+2)+m*(24*(m+3)+2+k*8))
lemma I6 (b N m k w0 w1:Nat)(C:G Z)(hv:d4 b C)(h2:w0<b+C.length)(a2:w1<b+C.length)(z:F N->F k->G Nat)(P:∀idx i,a5 b C 2 (z idx i))(K:F N->G Nat)(B:∀idx,a5 b C (m+2) (K idx)):∃(gs':G Z) (outW:F m->F k->G Nat),a9 b C gs'/\gs'.length<=C.length+k9 N m k/\(∀j i,a5 b gs' 2 (outW j i))/\∀(x:G J) (cand:F N->F k->F 3) (cnt:F N->Nat),x.length=b->o C x w0=false->o C x w1=true->(∑idx:F N,cnt idx=m)->(∀idx i,a3 ((z idx i).map (o C x))=(cand idx i).val)->(∀idx,a3 ((K idx).map (o C x))=cnt idx)->∀j i,a3 ((outW j i).map (o gs' x))=(n6 cand cnt j i).val:=by
 let y:=λ(cand:F N->F k->F 3) (cnt:F N->Nat)
  (h:(F m->F k->F 3) × Nat) (idx:F N)=>
  let s:=h.2+cnt idx
  (λj=>if h.2<=j.val/\j.val<s then cand idx else h.1 j,s)
 have k2:∀(is:G (F N)) (r:G Z) (f:F m->F k->G Nat) (e:G Nat),a9 b C r->(∀j i,a5 b r 2 (f j i))->a5 b r (m+2) e->∃(gs':G Z) (I:F m->F k->G Nat) (s:G Nat),a9 b r gs'/\gs'.length<=r.length+is.length*(11*(m+2)+m*(24*(m+3)+2+k*8))/\(∀j i,a5 b gs' 2 (I j i))/\a5 b gs' (m+2) s/\∀(x:G J) (cand:F N->F k->F 3) (cnt:F N->Nat) (h:(F m->F k->F 3) × Nat),x.length=b->o C x w0=false->o C x w1=true->h.2+(is.map cnt).sum<=m->(∀idx i,a3 ((z idx i).map (o C x))=(cand idx i).val)->(∀idx,a3 ((K idx).map (o C x))=cnt idx)->(∀j i,a3 ((f j i).map (o r x))=(h.1 j i).val)->a3 (e.map (o r x))=h.2->
  let r7:=is.foldl (y cand cnt) h
  (∀j i,a3 ((I j i).map (o gs' x))=(r7.1 j i).val)/\
  a3 (s.map (o gs' x))=r7.2:=by
  intro is
  induction is with
  | nil=>
   intro r f e E V A;exact ⟨r,f,e,a9.refl E.1,by simp,V,A,
    λ_ _ _ _ _ _ _ _ _ _ ho hp=>⟨ho,hp⟩⟩
  | cons d f2 ih=>
   intro r f e E V A;have s0:w0<b+r.length:=by have:=E.2.1;omega
   rcases p2 b e (K d) (by rw[A.1,(B d).1]) r w0 E.1
    A.2 ((B d).m E).2 s0 with ⟨S,z0,k1,r9,e6⟩
   set H:=m6 b r e (K d) w0;have g:a5 b H.1 (m+2) H.2:=⟨by rw[k1,A.1],r9⟩;rcases c8 (M:=m) (α:=F k->G Nat) b (24*(m+3)+2+k*8)
    (λgs' j Q=>(∀i,a5 b gs' 2 (Q i))/\∀(x:G J) (cand:F N->F k->F 3) (cnt:F N->Nat) (h:(F m->F k->F 3) × Nat),x.length=b->o C x w0=false->o C x w1=true->h.2+cnt d<=m->(∀idx i,a3 ((z idx i).map (o C x))=(cand idx i).val)->(∀idx,a3 ((K idx).map (o C x))=cnt idx)->(∀j' i,a3 ((f j' i).map (o r x))=(h.1 j' i).val)->a3 (e.map (o r x))=h.2->∀i,a3 ((Q i).map (o gs' x))=((if h.2<=j.val/\j.val<h.2+cnt d then cand d else h.1 j) i).val)
    (λj Q he ⟨h4,l5⟩=>⟨λi=>(h4 i).m he,
     λx cand cnt h n h0 h1 h3 hc v ho hp i=>by
      rw[a4 he n (h4 i).2,l5 x cand cnt h n h0 h1 h3 hc v ho hp i]⟩)
    H.1 S.1
    (λU j T=>by
     have R:=E.trans (S.trans T);have h8:w0<b+U.length:=by have:=R.2.1;omega
     have h6:w1<b+U.length:=by have:=R.2.1;omega
     have L:=b6 b U h8 h6 (m+2) j.val;rcases u9 b U T.1 h8 h6 (b3 w0 w1 (m+2) j.val) e
      (by rw[L.1,A.1]) L.2.1 (A.m (S.trans T)).2 with ⟨W,l1,b2,u2⟩
     set r1:=y5 b U w0 w1 (b3 w0 w1 (m+2) j.val) e;rcases i9 b r1.1 W.1 r1.2 b2 with ⟨e2,l2,a1,a0⟩;set r2:=q8 b r1.1 r1.2;rcases u9 b r2.1 e2.1 (w0:=w0) (w1:=w1) (by have:=(W.trans e2).2.1;omega)
      (by have:=(W.trans e2).2.1;omega) (b3 w0 w1 (m+2) j.val) H.2
      (by rw[L.1,g.1]) (λw hw=>by have:=L.2.1 w hw;have:=(W.trans e2).2.1;omega)
      (g.m (T.trans (W.trans e2))).2 with ⟨e3,l3,u0,c0⟩
     set r3:=y5 b r2.1 w0 w1 (b3 w0 w1 (m+2) j.val) H.2;rcases f5 b r3.1 e3.1 r2.2 r3.2 (by have:=e3.2.1;omega) u0 with ⟨e4,l4,s2,z1⟩;set r4:=i6 b r3.1 r2.2 r3.2;have v0:=W.trans (e2.trans (e3.trans e4));rcases c8 (M:=k) (α:=G Nat) b 8 (λgs' i w=>a5 b gs' 2 w/\∀(x:G J),x.length=b->a3 (w.map (o gs' x))=if o r4.1 x r4.2 then a3 ((z d i).map (o C x)) else a3 ((f j i).map (o r x)))
      (λi w he ⟨h4,l5⟩=>⟨h4.m he,λx n=>by rw[a4 he n h4.2,l5 x n]⟩)
      r4.1 e4.1
      (λz2 i X=>by
       have h5:=R.trans (v0.trans X);rcases g4 b r4.2 (z d i) (f j i) (by rw[(P d i).1,(V j i).1])
        z2 X.1 (by have:=X.2.1;omega) ((P d i).m h5).2
        ((V j i).m (S.trans (T.trans (v0.trans X)))).2 with ⟨em,lm,r6,b0,c2⟩
       refine ⟨_,_,em,by rw[lm,(P d i).1],⟨by rw[r6,(P d i).1],b0⟩,λx n=>?_⟩
       rw[c2 x n,X.2.2 x n r4.2 s2,a4 h5 n (P d i).2,
        a4 (S.trans (T.trans (v0.trans X))) n (V j i).2]
       cases o r4.1 x r4.2 <;> rfl) with ⟨b1,Q,eC,lC,e7⟩
     refine ⟨b1,Q,v0.trans eC,?_,λi=>(e7 i).1,
      λx cand cnt h n h0 h1 h3 hc v ho hp i=>?_⟩
     {have i2:r1.1.length=U.length+12*(m+3):=(by rw[l1,L.1]);have i1:r2.1.length=r1.1.length+1:=l2;have i0:r3.1.length=r2.1.length+12*(m+3):=(by rw[l3,L.1]);have j0:r4.1.length=r3.1.length+1:=l4;omega}
     . have e0:o U x w0=false:=(by rw[R.2.2 x n w0 h2,h0]);have w4:o U x w1=true:=(by rw[R.2.2 x n w1 a2,h1]);have h7:j.val<2^(m+2):=Hj j.isLt (Hj Y2 (Ae (by omega) (by omega)));have u:h.2+cnt d<2^(m+2):=Fu h3 (Hj Y2 (Ae (by omega) (by omega)));have D:a3 (H.2.map (o H.1 x))=h.2+cnt d:=by
        rw[e6 x n,A.1,hp,a4 E n (B d).2,v d,
         E.2.2 x n w0 h2,h0]
        simp only[p5,X9,↓reduceIte,Z6,X8 u]
       have v2:o r1.1 x r1.2=decide (j.val<h.2):=by
        rw[u2 x n e0 w4,L.2.2 x e0 w4,X8 h7,
         a4 (S.trans T) n A.2,hp]
       have v1:o r2.1 x r2.2=decide (h.2<=j.val):=by rw[a0 x n,v2];by_cases e9:h.2<=j.val;{simp[e9,show ¬ (j.val<h.2) by omega]};{simp[e9,show j.val<h.2 by omega]}
       have w3:o r3.1 x r3.2=decide (j.val<h.2+cnt d):=by
        have r0:o r2.1 x w0=false:=(by rw[(W.trans e2).2.2 x n w0 h8,e0]);have r5:o r2.1 x w1=true:=(by rw[(W.trans e2).2.2 x n w1 h6,w4]);rw[c0 x n r0 r5,a4 (W.trans e2) n L.2.1,L.2.2 x e0 w4,
         X8 h7,a4 (T.trans (W.trans e2)) n g.2,D]
       have w2:o r4.1 x r4.2=decide (h.2<=j.val/\j.val<h.2+cnt d):=by rw[z1 x n,e3.2.2 x n r2.2 a1,v1,w3];by_cases t0:h.2<=j.val <;> by_cases u1:j.val<h.2+cnt d <;> simp[t0,u1]
       rw[(e7 i).2 x n,w2,hc d i,ho j i];by_cases d0:h.2<=j.val/\j.val<h.2+cnt d <;> simp[d0]) with ⟨l0,e8,W,l1,h9⟩
   rcases ih l0 e8 H.2 (E.trans (S.trans W)) (λj i=>(h9 j).1 i) (g.m W) with
    ⟨gs',I,s,l6,c1,l8,y0,w5⟩
   refine ⟨gs',I,s,(S.trans W).trans l6,?_,l8,y0,λx cand cnt h n h0 h1 h3 hc v ho hp=>?_⟩;{have f1:H.1.length=r.length+11*(m+2):=(by rw[z0,A.1]);rw[Y3,Dc];omega}
   {
 simp only[Ab,Mn] at h3;have u:h.2+cnt d<2^(m+2):=Fu (by omega:h.2+cnt d<=m)
  (Hj Y2 (Ae (by omega) (by omega)))
 have D:a3 (H.2.map (o l0 x))=h.2+cnt d:=by rw[a4 W n g.2,e6 x n,A.1,hp,a4 E n (B d).2,v d,E.2.2 x n w0 h2,h0];simp only[p5,X9,↓reduceIte,Z6,X8 u]
 have Y:∀j i,a3 ((e8 j i).map (o l0 x))=((y cand cnt h d).1 j i).val:=λj i=>(h9 j).2 x cand cnt h n h0 h1 (by omega) hc v ho hp i;simpa[Y6,y] using
  w5 x cand cnt (y cand cnt h d) n h0 h1 (by dsimp[y];omega) hc v Y D}
 let f:F m->F k->G Nat:=λ_ _=>Ox 2 w0;let e:G Nat:=Ox (m+2) w0;have V:∀j i,a5 b C 2 (f j i):=λ_ _=>
  ⟨by simp[f],λw hw=>by simp[f] at hw;exact hw▸h2⟩
 have A:a5 b C (m+2) e:=⟨by simp[e],λw hw=>by simp[e] at hw;exact hw▸h2⟩;rcases k2 (Ow N) C f e (a9.refl hv) V A with
  ⟨gs',I,_,m0,e5,l8,_,l7⟩
 refine ⟨gs',I,m0,by dsimp[k9];simp only[Z9] at e5;exact e5,
  l8,λx cand cnt n h0 h1 s1 hc v=>?_⟩
 have l9:((Ow N).map cnt).sum=m:=by rw[<-Kv];exact s1
 have r8:=(l7 x cand cnt (λ_ _=>0,0) n h0 h1 (by omega) hc v
  (λ_ _=>by simp[f,h0,a3,p5])
  (by simp[e,h0,b8])).1
 exact r8
def i7 {k m:Nat}(B:Fs (F k))(A:F k->F m->F 3):F k->F m->F 3:=λi j=>if i∈B then A i j else 0
def F8 {k m:Nat}(h:1<=m)(f d:Fs (F k))(g e:F m->F k->F 3)(b:F (2*m^2))(i:F k):F 3:=
 if i∈f then
  g ⟨(b.val/2)/m,by have hlt:b.val<2*(m*m):=(by rw[<-sq];exact b.isLt);exact Cu (by omega)⟩ i
 else if i∈d then
  let v:=e ⟨(b.val/2) % m,Ct _ (by omega)⟩ i
  if b.val % 2=0 then v else -v
 else 0
def s8 {k m:Nat}(e:1<=m)(g d:Fs (F k))(h f:F m->F k->F 3)(b:F (2*m^2)):F k->F 3:=b4 (F8 e g d h f b)
def q4 {k m:Nat}(d:1<=m)(f b:Fs (F k))(g e:F m->F k->F 3)(w:F (4*m^2)):F k->F 3:=
 let c:=s8 d f b g e ⟨w.val/2,by have:=w.isLt;omega⟩
 if w.val % 2=0 then c else -c
def j5 {k N:Nat}(b:F N->F k->F 3)(d:F N):J:=decide (∀idx':F N,idx'.val<d.val->b idx'≠b d)
def q0 {k m N:Nat}(e:F k->F m->F 3)(b:F N->F k->F 3)(d:F N):Nat:=if j5 b d then i4 e (b d) else 0
def z9 {k m:Nat}(f:F (2*m^2)->F k->F 3)(e:k7 (4*m^2) ((F k->F 4) × (F (4*m^2)->J)))(s:F (4*m^2+2*m^2))(b:F (2*m^2)):Int:=
 if hs:s.val<4*m^2 then
  let c:F (4*m^2):=⟨s.val,hs⟩
  if e.a c then
   ((p5 ((e.t c).2 ⟨2*b.val,by have:=b.isLt;omega⟩)+
    p5 ((e.t c).2 ⟨2*b.val+1,by have:=b.isLt;omega⟩):Nat):Int)
  else 0
 else
  let d:F (2*m^2):=⟨s.val-4*m^2,by have:=s.isLt;omega⟩
  if b=d/\j5 f d=false then 1 else 0
def C5 {k m:Nat}(A:F k->F m->F 3)(b:k7 (4*m^2) ((F k->F 4) × (F (4*m^2)->J)))(s:F (4*m^2+2*m^2)):Int:=
 if hs:s.val<4*m^2 then
  let c:F (4*m^2):=⟨s.val,hs⟩
  if b.a c then (j4 A (a8 (b.t c).1) (f0 (b.t c).1):Int) else 0
 else 0
lemma L9 {k W:Nat}(b:F W->F k->F 3)(q:F k->F 4)(w:F W):g5 b q w=1↔∀i∈a8 q,b w i=f0 q i:=by
 unfold g5 a8 f0;split_ifs with h
 . simp only[true_iff];intro i e;simp only[X4,X5,Fn] at e;rcases h i with f|n
   {exact Hh f e}
   {
 have d:(q i).val<3:=by have:=(q i).isLt;have:(q i).val≠3:=λj=>e (Ag j);omega
 simp only[d,↓reduceDIte];exact Ag n.symm}
 . simp only[zero_ne_one,false_iff];intro g;apply h;intro i;by_cases f:q i=3;{exact Or.inl f}
   {
 right
 have e:=g i (by simp[f]);have d:(q i).val<3:=by have:=(q i).isLt;have:(q i).val≠3:=λj=>f (Ag j);omega
 simp only[d,↓reduceDIte] at e;exact (Hf Fin.val e).symm}
lemma C2 {k m r p:Nat}(e2:1<=m)(qb:r<=k)(hn:r=k\/m<o0 r)[hp:Fact p.Prime](r9:2^((4*m^2)*(4*m^2))<p)(A:F k->F m->F 3)(P K:Fs (F k))(hm:Disjoint P K)(n:G (F k))(f2:n.Nodup)(h6:∀i,i∈n↔i∈P∪K)(U1 U2:F m->F k->F 3)(qd qe:Perm (F m))(k1 k2:F m->J)(hk:∀j i,U1 j i=if i∈P then (if k1 j then A i (qd j) else -A i (qd j)) else 0)(hz:∀j i,U2 j i=if i∈K then (if k2 j then A i (qe j) else -A i (qe j)) else 0):
 let N:=2*m^2;let W:=4*m^2;let cand:=s8 e2 P K U1 U2;let rows:=q4 e2 P K U1 U2;let tab:=J5 p r rows n ⟨r,Y7 r⟩;let AB:=i7 (P∪K) A;let M:=z9 cand tab;let b:=C5 A tab
 let cstar:=q0 AB cand
 (∀s i,(M s i).natAbs<=2)/\
 (∀i,cstar i<=m)/\
 (∀s,(∑i:F N,M s i*(cstar i:Int))=b s)/\
 (∀u:F N->O,(∀i,0<=u i)->(∀s,(∑i:F N,(M s i:O)*u i)=(b s:O))->∀i,u i=(cstar i:O))/\
 (∑i:F N,cstar i=m)/\
 (∀u:F k->F 3,d6 u->
  (∑i∈univ.filter (λi=>cand i=u),cstar i)=i4 AB u):=by
 let N:=2*m^2;let W:=4*m^2;let cand:=s8 e2 P K U1 U2;let rows:=q4 e2 P K U1 U2;let tab:=J5 p r rows n ⟨r,Y7 r⟩;let AB:=i7 (P∪K) A;let M:=z9 cand tab;let b:=C5 A tab;let cstar:=q0 AB cand;have v0:∀d,d6 (cand d):=λd=>f7 _;have g:∀d i,i∉P∪K->cand d i=0:=λd i f=>by have a0:i∉P:=λh=>f (Finset.mem_union_left K h);have b1:i∉K:=λh=>f (Finset.mem_union_right P h);have s1:F8 e2 P K U1 U2 d i=0:=(by simp[F8,a0,b1]);dsimp[cand,s8];rw[L8];split_ifs <;> simp[s1]
 have r2:∀j:F m,∃d:F N,cand d=b4 (i8 AB j):=by
  intro j;set R:=qd.symm j;set j2:=qe.symm j;set sg:Nat:=if k1 R=k2 j2 then 0 else 1;have h8:2*(R.val*m+j2.val)+sg<N:=by
   have h1:R.val*m+j2.val< m*m:=by
    have:=R.isLt;have:=j2.isLt
    calc R.val*m+j2.val<R.val*m+m:=Nat.add_lt_add_left this _
     _=(R.val+1)*m:=by ring
     _<=m*m:=Y5 m (by omega)
   have z2:sg<=1:=by dsimp[sg];split_ifs <;> omega
   dsimp[N];nlinarith
  refine ⟨⟨2*(R.val*m+j2.val)+sg,h8⟩,?_⟩
  have r3:(2*(R.val*m+j2.val)+sg)/2=R.val*m+j2.val:=by
   have z2:sg<2:=by dsimp[sg];split_ifs <;> omega
   omega
  have t0:(2*(R.val*m+j2.val)+sg) % 2=sg:=by
   have z2:sg<2:=by dsimp[sg];split_ifs <;> omega
   omega
  have hq:(R.val*m+j2.val)/m=R.val:=(by rw[Df,De,Cw _ _ (by omega),Cv j2.isLt,Da]);have s0:(R.val*m+j2.val) % m=j2.val:=(by rw[Df,De,Cx,X8 j2.isLt]);have e6:F8 e2 P K U1 U2 ⟨2*(R.val*m+j2.val)+sg,h8⟩=if k1 R then i8 AB j else -i8 AB j:=by
   funext i;dsimp[F8,i8,AB,i7];simp only[r3,hq,s0,t0];by_cases l2:i∈P;{have c2:=hk R i;simp only[l2,↓reduceIte,Am,true_or,Fi,R] at c2 ⊢;rw[c2];cases k1 (qd.symm j) <;> simp[i8,AB,i7,l2]}
   {
 by_cases l7:i∈K
 {
 have j0:=hz j2 i;simp only[l2,l7,↓reduceIte,Am,or_true,Fi,j2] at j0 ⊢;rw[j0];dsimp[sg,R,j2];rcases Ef (k1 (qd.symm j)) with a1|a1 <;>
  rcases Ef (k2 (qe.symm j)) with i2|i2 <;>
  simp[a1,i2,i8,AB,i7,l7]}
 {simp only[l2,l7,↓reduceIte,Am,or_self];cases k1 R <;> simp[i8,AB,i7,l2,l7]}}
  dsimp[cand,s8];rw[e6];cases k1 R
  {exact B0 (i8 AB j)};{rfl}
 have x:∀u:F k->F 3,(∃d:F N,cand d=u)->∃! d:F N,j5 cand d=true/\cand d=u:=by
  intro u ht;let S:=univ.filter (λd:F N=>cand d=u);have C:S.Nonempty:=by rcases ht with ⟨d,f⟩;exact ⟨d,by simp[S,f]⟩
  set i0:=S.min' C;have V:cand i0=u:=(X4.mp (Bh S C)).2;have w0:j5 cand i0=true:=by simp only[j5,Gz];intro b0 r1 h7;have e5:=Bi S b0 (X4.mpr ⟨X5 _,h7.trans V⟩);exact Fw e5 r1
  refine ⟨i0,⟨w0,V⟩,λd ⟨w2,h7⟩=>?_⟩
  by_contra i1;simp only[j5,Gz] at w2;rcases Jc (Fin.val_ne_of_ne i1) with r1|hr
  {have e5:=Bi S d (X4.mpr ⟨X5 _,h7⟩);exact Fw e5 r1};{exact w2 i0 hr (V.trans h7.symm)}
 have Y:∀u:F k->F 3,d6 u->(∑i∈univ.filter (λi:F N=>cand i=u),cstar i)=i4 AB u:=by
  intro u _;by_cases y0:i4 AB u=0;{rw[y0];apply An;intro d Q;have hc:cand d=u:=(X4.mp Q).2;simp[cstar,q0,hc,y0]}
  {
 have b2:∃j:F m,b4 (i8 AB j)=u:=by have he:0<(univ.filter (λj:F m=>b4 (i8 AB j)=u)).card:=Dk y0;rcases Ap.mp he with ⟨j,hj⟩;exact ⟨j,(X4.mp hj).2⟩
 rcases b2 with ⟨j,rfl⟩;rcases x (b4 (i8 AB j)) (r2 j) with ⟨i0,⟨hh,c1⟩,m0⟩;rw[Ad i0];{simp[cstar,q0,hh,c1]}
 {
 intro d Q C;have h7:cand d=b4 (i8 AB j):=(X4.mp Q).2;have E:j5 cand d=false:=by
  cases hf:j5 cand d
  {rfl};{exact Hh (m0 d ⟨hf,h7⟩) C}
 simp[cstar,q0,E]}
 {intro l0;exact Hh (X4.mpr ⟨X5 i0,c1⟩) l0}}
 have h9:∑d:F N,cstar d=m:=by
  rw[<-G3 AB];have H:Set.PairwiseDisjoint (↑(univ.filter (λu:F k->F 3=>d6 u)):Set (F k->F 3)) (λu=>univ.filter (λd:F N=>cand d=u)):=by intro u1 _ u2 _ C;dsimp[Function.onFun];rw[Ao];intro d h1 h2;exact C ((X4.mp h1).2.symm.trans (X4.mp h2).2)
  have X:(univ.filter (λu:F k->F 3=>d6 u)).biUnion (λu=>univ.filter (λd:F N=>cand d=u))=univ:=by ext d;simp only[Ba,X4,X5,Fn,Fo];exact ⟨cand d,v0 d,rfl⟩
  calc ∑d:F N,cstar d
   =∑u∈univ.filter (λu:F k->F 3=>d6 u),
        ∑d∈univ.filter (λd:F N=>cand d=u),cstar d:=by rw[<-Av H,X]
   _=∑u∈univ.filter (λu:F k->F 3=>d6 u),i4 AB u:=X7 rfl (λu hu=>Y u (X4.mp hu).2)
 have B:∀(I:Fs (F k)) (c:F k->F 3),(∑d:F N,d3 (cand d) I c*cstar d)=j4 AB I c:=by
  intro I c;rw[x7 AB I c];have H:Set.PairwiseDisjoint (↑(univ.filter (λu:F k->F 3=>d6 u)):Set (F k->F 3)) (λu=>univ.filter (λd:F N=>cand d=u)):=by intro u1 _ u2 _ C;dsimp[Function.onFun];rw[Ao];intro d h1 h2;exact C ((X4.mp h1).2.symm.trans (X4.mp h2).2)
  have X:(univ.filter (λu:F k->F 3=>d6 u)).biUnion (λu=>univ.filter (λd:F N=>cand d=u))=univ:=by ext d;simp only[Ba,X4,X5,Fn,Fo];exact ⟨cand d,v0 d,rfl⟩
  calc ∑d:F N,d3 (cand d) I c*cstar d
   =∑u∈univ.filter (λu:F k->F 3=>d6 u),
        ∑d∈univ.filter (λd:F N=>cand d=u),d3 (cand d) I c*cstar d:=by rw[<-Av H,X]
   _=∑u∈univ.filter (λu:F k->F 3=>d6 u),
        d3 u I c*∑d∈univ.filter (λd:F N=>cand d=u),cstar d:=by
         refine X7 rfl (λu _=>?_)
         rw[Z1];refine X7 rfl (λd Q=>?_)
         rw[(X4.mp Q).2]
   _=∑u∈univ.filter (λu:F k->F 3=>d6 u),d3 u I c*i4 AB u:=X7 rfl (λu hu=>by rw[Y u (X4.mp hu).2])
 have n1:=(M7 p r rows n f2).1 ⟨r,Y7 r⟩;have y:∀(q:F k->F 4) (d:F N),g5 rows q ⟨2*d.val,by have:=d.isLt;omega⟩+
  g5 rows q ⟨2*d.val+1,by have:=d.isLt;omega⟩=
   d3 (cand d) (a8 q) (f0 q):=λq d=>by
  have h0:rows ⟨2*d.val,by have:=d.isLt;omega⟩=cand d:=by dsimp[rows,q4,cand];simp[Dr _ (by omega:0<2)]
  have h1:rows ⟨2*d.val+1,by have:=d.isLt;omega⟩= -cand d:=by dsimp[rows,q4,cand];have hd:(2*d.val+1)/2=d.val:=(by omega);have hy:(2*d.val+1) % 2=1:=(by omega);simp[hd,hy]
  have ha:g5 rows q ⟨2*d.val,by have:=d.isLt;omega⟩=
   if ∀i∈a8 q,cand d i=f0 q i then 1 else 0:=by
   have f:=L9 rows q ⟨2*d.val,by have:=d.isLt;omega⟩;rw[h0] at f;have e5:=x8 rows q ⟨2*d.val,by have:=d.isLt;omega⟩;split_ifs with h;{exact f.mpr h};{by_contra C;exact h (f.mp (by omega))}
  have hb:g5 rows q ⟨2*d.val+1,by have:=d.isLt;omega⟩=
   if ∀i∈a8 q,-cand d i=f0 q i then 1 else 0:=by
   have f:=L9 rows q ⟨2*d.val+1,by have:=d.isLt;omega⟩;rw[h1] at f;have e5:=x8 rows q ⟨2*d.val+1,by have:=d.isLt;omega⟩;split_ifs with h;{exact f.mpr h};{by_contra C;exact h (f.mp (by omega))}
  rw[ha,hb];rfl
 have T:∀(c:F W) (d:F N),tab.a c=true->M ⟨c.val,by have:=c.isLt;omega⟩ d=
  (d3 (cand d) (a8 (tab.t c).1) (f0 (tab.t c).1):Int):=λc d h5=>by
  have l5:c.val<4*m^2:=c.isLt;dsimp[M,z9,W];simp only[l5,↓reduceDIte,h5,↓reduceIte];have f1:=(n1.1 c).2.2;rw[f1 ⟨2*d.val,by have:=d.isLt;omega⟩,f1 ⟨2*d.val+1,by have:=d.isLt;omega⟩];have hg:∀w:F W,p5 (decide (g5 rows (tab.t c).1 w=1))=g5 rows (tab.t c).1 w:=λw=>by have:=x8 rows (tab.t c).1 w;unfold p5;split_ifs with h;{exact (Ha h).symm};{have C:g5 rows (tab.t c).1 w≠1:=Hb (Ee.mpr h);omega}
  rw[hg,hg];exact_mod_cast y (tab.t c).1 d
 have h4:∀(I:Fs (F k)) (t:F k->F 3),(∀i∈I,i∈P∪K)->j4 A I t=j4 AB I t:=λI t hI=>by
  unfold j4;congr 1
  {
 congr 1;ext j;simp only[X4,X5,Fn,AB,i7]
 exact ⟨λh i f=>by have L:=hI i f;simpa[L] using h i f,
  λh i f=>by have L:=hI i f;simpa[L] using h i f⟩}
  {
 congr 1;ext j;simp only[X4,X5,Fn,AB,i7]
 exact ⟨λh i f=>by have L:=hI i f;simpa[L] using h i f,
  λh i f=>by have L:=hI i f;simpa[L] using h i f⟩}
 have r4:∀s d,(M s d).natAbs<=2:=λs d=>by
  dsimp[M,z9];split_ifs with hs
  {
 have h1:p5 ((tab.t ⟨s.val,hs⟩).2 ⟨2*d.val,by have:=d.isLt;omega⟩)<=1:=by unfold p5;split_ifs <;> omega
 have h2:p5 ((tab.t ⟨s.val,hs⟩).2 ⟨2*d.val+1,by have:=d.isLt;omega⟩)<=1:=by unfold p5;split_ifs <;> omega
 rw[<-Mt,Ez];omega}
  {simp};{simp};{simp}
 have r0:∀d,cstar d<=m:=λd=>by dsimp[cstar,q0];split_ifs;{exact (Y9 (Al _ _)).trans (by simp)};{omega}
 have w5:∀s,(∑d:F N,M s d*(cstar d:Int))=b s:=λs=>by
  by_cases hs:s.val<W
  {
 set c:F W:=⟨s.val,hs⟩;by_cases h5:tab.a c=true
 {
 have r6:s=⟨c.val,by have:=c.isLt;omega⟩:=Ag rfl;rw[r6];have d0:(∑d:F N,M ⟨c.val,by have:=c.isLt;omega⟩ d*(cstar d:Int))=
  ((∑d:F N,d3 (cand d) (a8 (tab.t c).1) (f0 (tab.t c).1)*cstar d:Nat):Int):=by
  push_cast;refine X7 rfl (λd _=>by rw[T c d h5])
 rw[d0,B];have z0:∀i∈a8 (tab.t c).1,i∈P∪K:=λi f=>by rw[<-h6 i];by_contra l0;have h3:=(n1.1 c).1 i l0;rw[a8,X4] at f;exact f.2 h3
 have l5:c.val<4*m^2:=c.isLt;dsimp[b,C5,W];simp only[l5,↓reduceDIte,h5,↓reduceIte];exact Hf (Nat.cast:Nat->Int) (h4 _ _ z0).symm}
 {have r5:tab.a c=false:=Ee.mpr h5;have l5:s.val<4*m^2:=hs;dsimp[M,z9,b,C5,W];simp[l5,c,r5]}}
  {set e:F N:=⟨s.val-W,by have:=s.isLt;omega⟩;have qa:¬ s.val<4*m^2:=hs;dsimp[M,z9,b,C5,W];simp only[qa,↓reduceDIte];apply An;intro d _;split_ifs with h;{rcases h with ⟨rfl,E⟩;simp[cstar,q0,E]};{simp}}
 refine ⟨r4,r0,w5,λu s2 l1=>?_,h9,Y⟩
 have v1:∀e:F N,j5 cand e=false->u e=0:=λe E=>by have w1:=l1 ⟨W+e.val,by have:=e.isLt;omega⟩;have a2:¬ (4*m^2+e.val<4*m^2):=(by omega);dsimp[M,z9,b,C5,W,cand] at w1;simp only[a2,↓reduceDIte] at w1;have r1:e.val<2*m^2:=e.isLt;have r8:(⟨4*m^2+e.val-4*m^2,by omega⟩:F (2*m^2))=e:=Ag (Dn _ _);dsimp[cand] at E;simp only[r8,E,and_true] at w1;simpa using w1
 have e7:∀I:Fs (F k),I.card<=r->∀c:F k->F 3,(∑d:F N,(d3 (cand d) I c:O)*u d)=(j4 AB I c:O):=by
  intro I hI c;by_cases U:∃i0∈I,i0∉P∪K/\c i0≠0
  {
 rcases U with ⟨i0,w3,e8,w4⟩;have hl:(∑d:F N,(d3 (cand d) I c:O)*u d)=0:=by
  apply An;intro d _;have h0:cand d i0=0:=g d i0 e8;have qc:d3 (cand d) I c=0:=by unfold d3;have h1:¬ ∀i∈I,cand d i=c i:=λh=>w4 ((h i0 w3).symm.trans h0);have h2:¬ ∀i∈I,-cand d i=c i:=λh=>w4 ((h i0 w3).symm.trans (by simp[h0]));simp[h1,h2]
  simp[qc]
 have s0:j4 AB I c=0:=by
  unfold j4;have h1:univ.filter (λj:F m=>∀i∈I,AB i j=c i)=∅:=by ext j;simp only[X4,X5,Fn,Bg,Fp];intro h;have:=h i0 w3;simp[AB,i7,e8] at this;exact w4 this.symm
  have h2:univ.filter (λj:F m=>∀i∈I,-AB i j=c i)=∅:=by ext j;simp only[X4,X5,Fn,Bg,Fp];intro h;have:=h i0 w3;simp[AB,i7,e8] at this;exact w4 this.symm
  rw[h1,h2];simp
 rw[hl,s0];simp}
  {
 push Not at U;set I':Fs (F k):=I∩(P∪K);have l3:∀i∈I',i∈n:=λi f=>(h6 i).mpr (Bj.mp f).2;have e3:I'.card<=r:=(Y9 Finset.inter_subset_left).trans hI;have l9:∀d:F N,d3 (cand d) I c=d3 (cand d) I' c:=λd=>by
  unfold d3;have h1:(∀i∈I,cand d i=c i)↔(∀i∈I',cand d i=c i):=by constructor;{intro h i f;exact h i (Bj.mp f).1};{intro h i f;by_cases z:i∈P∪K;{exact h i (Bj.mpr ⟨f,z⟩)};{rw[g d i z,U i f z]}}
  have h2:(∀i∈I,-cand d i=c i)↔(∀i∈I',-cand d i=c i):=by constructor;{intro h i f;exact h i (Bj.mp f).1};{intro h i f;by_cases z:i∈P∪K;{exact h i (Bj.mpr ⟨f,z⟩)};{rw[g d i z,Hm,U i f z]}}
  simp[h1,h2]
 have l8:j4 AB I c=j4 AB I' c:=by
  unfold j4;congr 1
  {
 congr 1;ext j;simp only[X4,X5,Fn]
 refine ⟨λh i f=>h i (Bj.mp f).1,λh i f=>?_⟩
 by_cases z:i∈P∪K;{exact h i (Bj.mpr ⟨f,z⟩)};{simp[AB,i7,z,U i f z]}}
  {
 congr 1;ext j;simp only[X4,X5,Fn]
 refine ⟨λh i f=>h i (Bj.mp f).1,λh i f=>?_⟩
 by_cases z:i∈P∪K;{exact h i (Bj.mpr ⟨f,z⟩)};{simp[AB,i7,z,U i f z]}}
 have l4:=Q2 p r r9 rows n f2 I' l3 e3 c;rw[Bt] at l4;rcases l4 with ⟨α,hα⟩;have v2:∀d:F N,(d3 (cand d) I' c:O)=∑t:{c0:F W // tab.a c0=true},α t*(M ⟨t.1.val,by have:=t.1.isLt;omega⟩ d:O):=λd=>by
  have h0:=Hg hα ⟨2*d.val,by have:=d.isLt;omega⟩;have h1:=Hg hα ⟨2*d.val+1,by have:=d.isLt;omega⟩;simp only[Ak,Ah,Hc] at h0 h1;have e9:a8 (E8 I' c)=I':=by ext i;rw[a8,X4];simp only[X5,Fn,E8];by_cases f:i∈I';{simp only[f,↓reduceIte,Fo];intro h3;have hv:(c i).val=3:=Hf Fin.val h3;have:=(c i).isLt;omega};{simp[f]}
  have D:∀i∈I',f0 (E8 I' c) i=c i:=λi f=>by dsimp[f0,E8];simp only[f,↓reduceIte,(c i).isLt,↓reduceDIte]
  have u0:d3 (cand d) (a8 (E8 I' c)) (f0 (E8 I' c))=d3 (cand d) I' c:=by rw[e9];unfold d3;have ha:(∀i∈I',cand d i=f0 (E8 I' c) i)↔(∀i∈I',cand d i=c i):=⟨λh i f=>(h i f).trans (D i f),λh i f=>(h i f).trans (D i f).symm⟩;have hb:(∀i∈I',-cand d i=f0 (E8 I' c) i)↔(∀i∈I',-cand d i=c i):=⟨λh i f=>(h i f).trans (D i f),λh i f=>(h i f).trans (D i f).symm⟩;simp[ha,hb]
  have e0:(d3 (cand d) I' c:O)=(g5 rows (E8 I' c) ⟨2*d.val,by have:=d.isLt;omega⟩:O)+
   (g5 rows (E8 I' c) ⟨2*d.val+1,by have:=d.isLt;omega⟩:O):=by
   rw[<-u0,<- y (E8 I' c) d];push_cast;rfl
  rw[e0,<- h0,<- h1,<- Aq];refine X7 rfl (λt _=>?_)
  rw[<-mul_add,T t.1 d t.2,<- y (tab.t t.1).1 d];push_cast;ring
 have e4:∀v:F N->O,(∑d:F N,(d3 (cand d) I' c:O)*v d)=∑t:{c0:F W // tab.a c0=true},α t*(∑d:F N,(M ⟨t.1.val,by have:=t.1.isLt;omega⟩ d:O)*v d):=λv=>by
  calc ∑d:F N,(d3 (cand d) I' c:O)*v d
   =∑d:F N,(∑t:{c0:F W // tab.a c0=true},
        α t*(M ⟨t.1.val,by have:=t.1.isLt;omega⟩ d:O))*v d:=
        X7 rfl (λd _=>by rw[v2 d])
   _=∑d:F N,∑t:{c0:F W // tab.a c0=true},
        α t*((M ⟨t.1.val,by have:=t.1.isLt;omega⟩ d:O)*v d):=
        X7 rfl (λd _=>by rw[As];refine X7 rfl (λt _=>by ring))
   _=∑t:{c0:F W // tab.a c0=true},∑d:F N,
        α t*((M ⟨t.1.val,by have:=t.1.isLt;omega⟩ d:O)*v d):=Bb
   _=∑t:{c0:F W // tab.a c0=true},
        α t*(∑d:F N,(M ⟨t.1.val,by have:=t.1.isLt;omega⟩ d:O)*v d):=
        X7 rfl (λt _=>by rw[<-Z1])
 have e1:∀s,(∑d:F N,(M s d:O)*(cstar d:O))=(b s:O):=λs=>by have:=Hf (Int.cast:Int->O) (w5 s);simpa using this
 calc (∑d:F N,(d3 (cand d) I c:O)*u d)
  =∑d:F N,(d3 (cand d) I' c:O)*u d:=X7 rfl (λd _=>by rw[l9 d])
  _=∑t:{c0:F W // tab.a c0=true},α t*(b ⟨t.1.val,by have:=t.1.isLt;omega⟩:O):=by rw[e4 u];exact X7 rfl (λt _=>by rw[l1])
  _=∑d:F N,(d3 (cand d) I' c:O)*(cstar d:O):=by rw[e4 (λd=>(cstar d:O))];exact X7 rfl (λt _=>by rw[e1])
  _=(j4 AB I' c:O):=by have:=Hf (Nat.cast:Nat->O) (B I' c);simpa using this
  _=(j4 AB I c:O):=by rw[l8]}
 have hx:=S9 AB hn qb cand u s2 e7;intro e;by_cases hf:j5 cand e=true
 . have l6:=hx (cand e) (v0 e);have z1:univ.filter (λd:F N=>b4 (cand d)=cand e)=univ.filter (λd:F N=>cand d=cand e):=by ext d;have hc:b4 (cand d)=cand d:=v0 d;simp[hc]
   rw[z1] at l6;have r7:(∑d∈univ.filter (λd:F N=>cand d=cand e),u d)=u e:=by
    rw[Ad e]
    {
 intro d Q C;have h7:cand d=cand e:=(X4.mp Q).2;have E:j5 cand d=false:=by
  cases ho:j5 cand d
  {rfl};{exfalso;rcases x (cand e) ⟨e,rfl⟩ with ⟨w,_,hw⟩;exact C ((hw d ⟨ho,h7⟩).trans (hw e ⟨hf,rfl⟩).symm)}
 exact v1 d E}
    {intro l0;exact Hh (X4.mpr ⟨X5 e,(rfl:cand e=cand e)⟩) l0}
   rw[r7] at l6;change u e=(cstar e:O);simp[cstar,q0,hf,l6]
 {have E:j5 cand e=false:=Ee.mpr hf;change u e=(cstar e:O);simp[cstar,q0,E,v1 e E]}
def n2 (k m r Lp b:Nat):Nat:=
 let N:=2*m^2
 let W:=4*m^2
 N*u6 k+C4 W k r Lp b+W*(3^r*o6 k r)
lemma N8 (b k m r Lp p w0 w1:Nat)(I:1<=m)(hr:0<r)(w3:0<p)(e0:p<2^Lp)(l6:1<=Lp)(B1 B2:Fs (F k))(y:G (F k))(g:G Z)(hv:d4 b g)(H:w0<b+g.length)(h3:w1<b+g.length)(h9 h8:F m->F k->G Nat)(l4:∀j i,a5 b g 2 (h9 j i))(v1:∀j i,a5 b g 2 (h8 j i)):∃(gs':G Z) (candW:F (2*m^2)->F k->G Nat) (tabW:n8 (4*m^2) k) (expWs:F (4*m^2)->F (3^r)->F k->G Nat) (ohWs:F (4*m^2)->F (r+1)->Nat),a9 b g gs'/\gs'.length<=g.length+n2 k m r Lp y.length/\(∀idx i,a5 b gs' 2 (candW idx i))/\g6 b (4*m^2) k Lp gs' tabW/\(∀c e i,a5 b gs' 2 (expWs c e i))/\(∀c t,ohWs c t<b+gs'.length)/\(∀(x:G J),x.length=b->o g x w0=false->o g x w1=true->∀c e,(univ.filter (λi:F k=>a3 ((expWs c e i).map (o gs' x))≠3)).card<=r)/\(∀(x:G J) (U1 U2:F m->F k->F 3),x.length=b->o g x w0=false->o g x w1=true->(∀j i,a3 ((h9 j i).map (o g x))=(U1 j i).val)->(∀j i,a3 ((h8 j i).map (o g x))=(U2 j i).val)->
 let cand:=s8 I B1 B2 U1 U2
 let tab:=J5 p r (q4 I B1 B2 U1 U2) y ⟨r,Y7 r⟩
 (∀idx i,a3 ((candW idx i).map (o gs' x))=(cand idx i).val)/\g1 gs' x tabW tab/\(∀c e i,a3 ((expWs c e i).map (o gs' x))=(c3 r (tab.t c).1 e.val i).val)/\
 (∀c t,o gs' x (ohWs c t)=decide (min (a8 (tab.t c).1).card r=t.val))):=by
 let N:=2*m^2;let W:=4*m^2
 let L:F N->F k->G Nat:=λidx i=>
  if i∈B1 then
   h9 ⟨(idx.val/2)/m,by have v0:idx.val<2*(m*m):=(by rw[<-sq];exact idx.isLt);exact Cu (by omega)⟩ i
  else if i∈B2 then
   let v:=h8 ⟨(idx.val/2) % m,Ct _ (by omega)⟩ i
   if idx.val % 2=0 then v else M8 w0 v
  else b3 w0 w1 2 0
 have h2:∀idx i,a5 b g 2 (L idx i):=λidx i=>by dsimp[L];split_ifs;{exact l4 _ i};{exact v1 _ i};{exact (C6 b g H _ (v1 _ i)).1};{exact ⟨(b6 b g H h3 2 0).1,(b6 b g H h3 2 0).2.1⟩}
 have h4:∀(x:G J) (U1 U2:F m->F k->F 3),o g x w0=false->o g x w1=true->(∀j i,a3 ((h9 j i).map (o g x))=(U1 j i).val)->(∀j i,a3 ((h8 j i).map (o g x))=(U2 j i).val)->∀idx i,a3 ((L idx i).map (o g x))=(F8 I B1 B2 U1 U2 idx i).val:=by intro x U1 U2 n s X K idx i;dsimp[L,F8];split_ifs;{exact X _ i};{exact K _ i};{exact (C6 b g H _ (v1 _ i)).2 x _ (K _ i)};{rw[(b6 b g H h3 2 0).2.2 x n s];rfl}
 rcases c8 (M:=N) (α:=F k->G Nat) b (u6 k)
  (λgs' idx vW=>(∀i,a5 b gs' 2 (vW i))/\∀(x:G J) (U1 U2:F m->F k->F 3),x.length=b->o g x w0=false->o g x w1=true->(∀j i,a3 ((h9 j i).map (o g x))=(U1 j i).val)->(∀j i,a3 ((h8 j i).map (o g x))=(U2 j i).val)->∀i,a3 ((vW i).map (o gs' x))=(s8 I B1 B2 U1 U2 idx i).val)
  (λidx vW he ⟨e5,l5⟩=>⟨λi=>(e5 i).m he,
   λx U1 U2 f n s X K i=>by rw[a4 he f (e5 i).2,l5 x U1 U2 f n s X K i]⟩)
  g hv
  (λw2 idx D=>by
   rcases Q9 b k w0 w2 D.1 (by have:=D.2.1;omega)
    (L idx) (λi=>(h2 idx i).m D) with ⟨R,cW,eB,lB,l0,k1⟩
   refine ⟨R,cW,eB,lB,l0,λx U1 U2 f n s X K i=>?_⟩
   exact k1 x (F8 I B1 B2 U1 U2 idx) f (by rw[D.2.2 x f w0 H,n])
    (λi0=>by rw[a4 D f (h2 idx i0).2,h4 x U1 U2 n s X K idx i0]) i) with
  ⟨V,candW,e1,l1,z⟩
 let A:F W->F k->G Nat:=λw i=>
  let v:=candW ⟨w.val/2,by have:=w.isLt;omega⟩ i
  if w.val % 2=0 then v else M8 w0 v
 have h5:∀w i,a5 b V 2 (A w i):=λw i=>by dsimp[A];split_ifs;{exact (z _).1 i};{exact (C6 b V (by have:=e1.2.1;omega) _ ((z _).1 i)).1}
 rcases U4 b W k r Lp p w0 w1 V e1.1 (by have:=e1.2.1;omega) (by have:=e1.2.1;omega)
  w3 e0 l6 A h5 y with ⟨e2,l2,e9,e6⟩
 set Q:=U5 b W k r Lp p w0 w1 A y V;set tabW:=Q.2 ⟨r,Y7 r⟩;have h:g6 b W k Lp Q.1 tabW:=e9 ⟨r,Y7 r⟩;rcases c8 (M:=W) (α:=(F (3^r)->F k->G Nat) × (F (r+1)->Nat)) b
  (3^r*o6 k r)
  (λgs' c d=>(∀e i,a5 b gs' 2 (d.1 e i))/\(∀t,d.2 t<b+gs'.length)/\(∀x:G J,x.length=b->o g x w0=false->o g x w1=true->∀e,(univ.filter (λi:F k=>a3 ((d.1 e i).map (o gs' x))≠3)).card<=r)/\(∀(x:G J) (q:F k->F 4),x.length=b->o g x w0=false->o g x w1=true->(∀i,a3 (((tabW.t c).q i).map (o Q.1 x))=(q i).val)->(∀e i,a3 ((d.1 e i).map (o gs' x))=(c3 r q e.val i).val)/\(∀t,o gs' x (d.2 t)=decide (min (a8 q).card r=t.val))))
  (λ{w2 R} c d he ⟨C,S,U,P⟩=>
   ⟨λe i=>(C e i).m he,λt=>by have:=he.2.1;have:=S t;omega,
    λx f n s e=>by
     have h6:univ.filter (λi:F k=>a3 ((d.1 e i).map (o R x))≠3)=univ.filter (λi:F k=>a3 ((d.1 e i).map (o w2 x))≠3):=by congr 1;funext i;rw[a4 he f (C e i).2]
     rw[h6];exact U x f n s e,
    λx q f n s hq=>⟨λe i=>by rw[a4 he f (C e i).2,(P x q f n s hq).1 e i],
     λt=>by rw[he.2.2 x f (d.2 t) (S t),(P x q f n s hq).2 t]⟩⟩)
  Q.1 e2.1
  (λw2 c D=>by
   rcases c8 (M:=3^r) (α:=(F k->G Nat) × (F (r+1)->Nat)) b (o6 k r) (λgs' e d=>(∀i,a5 b gs' 2 (d.1 i))/\(∀t,d.2 t<b+gs'.length)/\(∀x:G J,x.length=b->o g x w0=false->o g x w1=true->(univ.filter (λi:F k=>a3 ((d.1 i).map (o gs' x))≠3)).card<=r)/\(∀(x:G J) (q:F k->F 4),x.length=b->o g x w0=false->o g x w1=true->(∀i,a3 (((tabW.t c).q i).map (o Q.1 x))=(q i).val)->(∀i,a3 ((d.1 i).map (o gs' x))=(c3 r q e.val i).val)/\(∀t,o gs' x (d.2 t)=decide (min (a8 q).card r=t.val)))) (λe d he ⟨C,S,U,P⟩=>
    ⟨λi=>(C i).m he,λt=>by have:=he.2.1;have:=S t;omega,
     λx f n s=>by simpa[a4 he f (C _).2] using U x f n s,
     λx q f n s hq=>⟨λi=>by rw[a4 he f (C i).2,(P x q f n s hq).1 i],
      λt=>by rw[he.2.2 x f (d.2 t) (S t),(P x q f n s hq).2 t]⟩⟩)
    w2 D.1
    (λR e h7=>by
     have E:=(e1.trans e2).trans (D.trans h7);rcases M3 b k r hr w0 w1 R h7.1 (by have:=E.2.1;omega) (by have:=E.2.1;omega)
      (tabW.t c).q (λi=>((h.2.2 c).1 i).m (D.trans h7)) e.val with
      ⟨ee,le,e7,e4,e8⟩
     set re:=G2 b k r w0 w1 R (tabW.t c).q e.val;refine ⟨re.1,(re.2.1,re.2.2),ee,le,e7,e4,λx f n s=>?_,λx q f n s hq=>?_⟩
     {
 let qx:F k->F 4:=λi=>⟨a3 (((tabW.t c).q i).map (o Q.1 x)),by
  have v0:=k3 (((tabW.t c).q i).map (o Q.1 x));rw[Af,((h.2.2 c).1 i).1] at v0;exact v0⟩
 have v2:=(e8 x qx f (by rw[E.2.2 x f w0 H,n]) (by rw[E.2.2 x f w1 h3,s])
  (λi=>by rw[a4 (D.trans h7) f ((h.2.2 c).1 i).2])).1
 have h6:univ.filter (λi:F k=>a3 ((re.2.1 i).map (o re.1 x))≠3)=univ.filter (λi:F k=>c3 r qx e.val i≠3):=by ext i;simp only[X4,X5,Fn,v2 i,Fq,Fc];rfl
 rw[h6];exact D2 r qx e.val}
     . exact e8 x q f (by rw[E.2.2 x f w0 H,n]) (by rw[E.2.2 x f w1 h3,s])
        (λi=>by rw[a4 (D.trans h7) f ((h.2.2 c).1 i).2,hq i])) with
    ⟨R,w4,eB,lB,hE⟩
   refine ⟨R,(λe=>(w4 e).1,(w4 ⟨0,by positivity⟩).2),eB,lB,
    λe i=>(hE e).1 i,(hE ⟨0,by positivity⟩).2.1,
    λx f n s e=>(hE e).2.2.1 x f n s,
    λx q f n s hq=>⟨λe i=>((hE e).2.2.2 x q f n s hq).1 i,
     ((hE ⟨0,by positivity⟩).2.2.2 x q f n s hq).2⟩⟩) with
  ⟨k2,w5,e3,l3,T⟩
 refine ⟨k2,candW,tabW,λc=>(w5 c).1,λc=>(w5 c).2,
  e1.trans (e2.trans e3),by dsimp only[n2,N,W] at l1 l2 l3 ⊢;omega,
  λidx i=>((z idx).1 i).m (e2.trans e3),h.m e3,λc e i=>(T c).1 e i,λc t=>(T c).2.1 t,λx f n s c e=>(T c).2.2.1 x f n s e,λx U1 U2 f n s X K=>?_⟩
 have u:∀idx i,a3 ((candW idx i).map (o V x))=(s8 I B1 B2 U1 U2 idx i).val:=λidx i=>(z idx).2 x U1 U2 f n s X K i;have Y:∀w i,a3 ((A w i).map (o V x))=(q4 I B1 B2 U1 U2 w i).val:=λw i=>by dsimp[A,q4];split_ifs;{exact u _ i};{exact (C6 b V (by have:=e1.2.1;omega) _ ((z _).1 i)).2 x _ (u _ i)}
 have B:g1 Q.1 x tabW (J5 p r (q4 I B1 B2 U1 U2) y ⟨r,Y7 r⟩):=
  e6 x (q4 I B1 B2 U1 U2) f (by rw[e1.2.2 x f w0 H,n])
   (by rw[e1.2.2 x f w1 h3,s]) Y ⟨r,Y7 r⟩
 refine ⟨λidx i=>by rw[a4 (e2.trans e3) f ((z idx).1 i).2,u idx i],
  B.m h e3 f,λc e i=>((T c).2.2.2 x _ f n s (B.2.2 c).1).1 e i,λc t=>((T c).2.2.2 x _ f n s (B.2.2 c).1).2 t⟩
def m8 (k m r:Nat):Nat:=
 let N:=2*m^2;let W:=4*m^2
 let L:=d8 N
 s4 N k+W*g2 k m r+
 W*(N*7)+W*(4*L)+N*1+
 x1 N (W+N)+k9 N m k+m*(k*4)
lemma J8 (d k m r Lp p w0 w1:Nat)(r9:1<=m)(wu:c4 m r<=d8 (2*m^2))(E:G Z)(hv:d4 d E)(h4:w0<d+E.length)(c0:w1<d+E.length)(h5:F (2*m^2)->F k->G Nat)(X:∀idx i,a5 d E 2 (h5 idx i))(u:n8 (4*m^2) k)(n:g6 d (4*m^2) k Lp E u)(h8:F (4*m^2)->F (3^r)->F k->G Nat)(r2:∀c e i,a5 d E 2 (h8 c e i))(w4:F (4*m^2)->F (r+1)->Nat)(z0:∀c t,w4 c t<d+E.length)(r4:F (4*m^2)->F (3^r)->G Nat)(r3:∀c e,a5 d E (m+1) (r4 c e)):∃(gs':G Z) (outW:F m->F k->G Nat),a9 d E gs'/\gs'.length<=E.length+m8 k m r/\(∀j i,a5 d gs' 2 (outW j i))/\(∀(x:G J),x.length=d->∀j i,a3 ((outW j i).map (o gs' x))<3)/\(∀(x:G J) (A:F k->F m->F 3) (B1 B2:Fs (F k)) (coords:G (F k)) (U1 U2:F m->F k->F 3) (π1 π2:Perm (F m)) (k1 k2:F m->J),x.length=d->o E x w0=false->o E x w1=true->r<=k->(r=k\/m<o0 r)->p.Prime->2^((4*m^2)*(4*m^2))<p->Disjoint B1 B2->coords.Nodup->(∀i,i∈coords↔i∈B1∪B2)->(∀j i,U1 j i=if i∈B1 then (if k1 j then A i (π1 j) else -A i (π1 j)) else 0)->(∀j i,U2 j i=if i∈B2 then (if k2 j then A i (π2 j) else -A i (π2 j)) else 0)->
 let cand:=s8 r9 B1 B2 U1 U2
 let tab:=J5 p r (q4 r9 B1 B2 U1 U2) coords ⟨r,Y7 r⟩
 (∀idx i,a3 ((h5 idx i).map (o E x))=(cand idx i).val)->g1 E x u tab->(∀c e i,a3 ((h8 c e i).map (o E x))=(c3 r (tab.t c).1 e.val i).val)->(∀c t,o E x (w4 c t)=decide (min (a8 (tab.t c).1).card r=t.val))->(∀c e,a3 ((r4 c e).map (o E x))=(univ.filter (λs:F m->J=>∀i,c3 r (tab.t c).1 e.val i=3\/(c3 r (tab.t c).1 e.val i).val=(∑j:F m,if s j then A i j else -A i j).val)).card)->(∀j i,a3 ((outW j i).map (o gs' x))=(n6 cand (q0 (i7 (B1∪B2) A) cand) j i).val)/\∃(π:Perm (F m)) (keep:F m->J),∀j i,a3 ((outW j i).map (o gs' x))=
  (if i∈B1∪B2 then (if keep j then A i (π j) else -A i (π j)) else 0).val):=by
 let N:=2*m^2;let W:=4*m^2;let L:=d8 N;have qs:2<=N:=by dsimp[N];nlinarith
 have wf:m<=N:=by dsimp[N];nlinarith
 have ql:2<=L:=by dsimp[L,d8,q7];nlinarith
 rcases O4 d N k w0 w1 E hv h4 c0 h5 X with
  ⟨ht,Q,e1,l1,z1,qk⟩
 rcases c8 (M:=W) (α:=G Nat) d (g2 k m r)
  (λgs' c w=>a5 d gs' (c4 m r) w/\∀(x:G J) (q:F k->F 4) (m0:F (3^r)->Nat),x.length=d->o E x w0=false->o E x w1=true->(a8 q).card<=r->(∀i,a3 (((u.t c).q i).map (o E x))=(q i).val)->(∀e i,a3 ((h8 c e i).map (o E x))=(c3 r q e.val i).val)->(∀t,o E x (w4 c t)=decide (min (a8 q).card r=t.val))->(∀e,a3 ((r4 c e).map (o E x))=m0 e/\m0 e<=2^m)->a3 (w.map (o gs' x))=F7 m r q m0)
  (λc w he ⟨D,P⟩=>⟨D.m he,λx q m0 f T h1 hc hq hn ho ha=>by
   rw[a4 he f D.2,P x q m0 f T h1 hc hq hn ho ha]⟩)
  ht e1.1
  (λR c C=>by
   have y:=e1.trans C;rcases E2 d k m r w0 w1 R C.1 (by have:=y.2.1;omega) (by have:=y.2.1;omega)
    (u.t c).q (λi=>((n.2.2 c).1 i).m y) (h8 c) (λe i=>(r2 c e i).m y)
    (w4 c) (λt=>by have:=y.2.1;have:=z0 c t;omega)
    (r4 c) (λe=>(r3 c e).m y) with ⟨ef,lf,qz,qt⟩
   refine ⟨_,_,ef,lf,qz,λx q m0 f T h1 hc hq hn ho ha=>?_⟩
   exact qt x q m0 f (by rw[y.2.2 x f w0 h4,T]) (by rw[y.2.2 x f w1 c0,h1]) hc
    (λi=>by rw[a4 y f ((n.2.2 c).1 i).2,hq i])
    (λe i=>by rw[a4 y f (r2 c e i).2,hn e i])
    (λt=>by rw[y.2.2 x f (w4 c t) (z0 c t),ho t])
    (λe=>⟨by rw[a4 y f (r3 c e).2,(ha e).1],(ha e).2⟩)) with
  ⟨j1,b2,e2,l2,j2⟩
 have qm:=e1.trans e2;rcases c8 (M:=W) (α:=F N->G Nat) d (N*7)
  (λgs' c B=>(∀idx,a5 d gs' L (B idx))/\∀(x:G J) (v:J) (g:F W->J),x.length=d->o E x w0=false->o E x (u.a c)=v->(∀w,o E x ((u.t c).o w)=g w)->∀idx,a3 ((B idx).map (o gs' x))=
   b5 L (if v then ((p5 (g ⟨2*idx.val,by have:=idx.isLt;omega⟩)+
    p5 (g ⟨2*idx.val+1,by have:=idx.isLt;omega⟩):Nat):Int) else 0))
  (λc B he ⟨D,P⟩=>⟨λidx=>(D idx).m he,λx v g f T ha ho idx=>by
   rw[a4 he f (D idx).2,P x v g f T ha ho idx]⟩)
  j1 e2.1
  (λR c C=>by
   rcases c8 (M:=N) (α:=G Nat) d 7 (λgs' idx w=>a5 d gs' L w/\∀(x:G J) (v:J) (g:F W->J),x.length=d->o E x w0=false->o E x (u.a c)=v->(∀w0_,o E x ((u.t c).o w0_)=g w0_)->a3 (w.map (o gs' x))=
    b5 L (if v then ((p5 (g ⟨2*idx.val,by have:=idx.isLt;omega⟩)+
     p5 (g ⟨2*idx.val+1,by have:=idx.isLt;omega⟩):Nat):Int) else 0))
    (λidx w he ⟨D,P⟩=>⟨D.m he,λx v g f T ha ho=>by
     rw[a4 he f D.2,P x v g f T ha ho]⟩)
    R C.1
    (λh9 idx r7=>by
     have H:=qm.trans (C.trans r7);set u0:=(u.t c).o ⟨2*idx.val,by have:=idx.isLt;omega⟩;set u1:=(u.t c).o ⟨2*idx.val+1,by have:=idx.isLt;omega⟩;rcases f5 d h9 r7.1 (u.a c) u0 (by have:=H.2.1;have:=n.1 c;omega)
      (by have:=H.2.1;have:=(n.2.2 c).2 ⟨2*idx.val,by have:=idx.isLt;omega⟩;omega) with
      ⟨r8,qq,qc,hu⟩
     set S:=i6 d h9 (u.a c) u0;rcases f5 d S.1 r8.1 (u.a c) u1
      (by have:=(H.trans r8).2.1;have:=n.1 c;omega)
      (by have:=(H.trans r8).2.1;have:=(n.2.2 c).2 ⟨2*idx.val+1,by have:=idx.isLt;omega⟩;omega) with
      ⟨r6,qv,qj,qa⟩
     set U:=i6 d S.1 (u.a c) u1;rcases E6 d U.1 r6.1 S.2 U.2 (by have:=r6.2.1;omega) qj with ⟨ex,lx,wx,wo⟩;set rx:=K0 d U.1 S.2 U.2;rcases f5 d rx.1 ex.1 S.2 U.2 (by have:=(r6.trans ex).2.1;omega)
      (by have:=ex.2.1;omega) with ⟨ec,lc,wc,wb⟩
     set rc:=i6 d rx.1 S.2 U.2;have u2:=r8.trans (r6.trans (ex.trans ec));set r5:=[rx.2,rc.2]++Ox (L-2) w0;refine ⟨rc.1,r5,u2,by
      have wg:S.1.length=h9.length+1:=qq;have qr:U.1.length=S.1.length+1:=qv;have wy:rx.1.length=U.1.length+4:=lx;have wz:rc.1.length=rx.1.length+1:=lc;omega,
      ⟨by simp[r5];omega,λw hw=>by
       simp only[r5,Cc,Cb,Ce,or_false,Z3] at hw;rcases hw with (rfl|rfl)|⟨_,rfl⟩
       {have:=ec.2.1;omega};{exact wc}
       . have:=(H.trans u2).2.1;omega⟩,
      λx v g f T ha ho=>?_⟩
     have qd:o S.1 x S.2=(v&&g ⟨2*idx.val,by have:=idx.isLt;omega⟩):=by
      rw[hu x f,H.2.2 x f (u.a c) (n.1 c),ha,
       H.2.2 x f u0 ((n.2.2 c).2 _),ho]
     have qf:o U.1 x U.2=(v&&g ⟨2*idx.val+1,by have:=idx.isLt;omega⟩):=by
      rw[qa x f,(H.trans r8).2.2 x f (u.a c) (n.1 c),ha,
       (H.trans r8).2.2 x f u1 ((n.2.2 c).2 _),ho]
     have wm:o rc.1 x rx.2=xor (v&&g ⟨2*idx.val,by have:=idx.isLt;omega⟩)
      (v&&g ⟨2*idx.val+1,by have:=idx.isLt;omega⟩):=by
      rw[ec.2.2 x f rx.2 wx,wo x f,r6.2.2 x f S.2 qc,qd,qf]
     have qy:o rc.1 x rc.2=((v&&g ⟨2*idx.val,by have:=idx.isLt;omega⟩)&&
      (v&&g ⟨2*idx.val+1,by have:=idx.isLt;omega⟩)):=by
      rw[wb x f,(r6.trans ex).2.2 x f S.2 qc,qd,ex.2.2 x f U.2 qj,qf]
     have wi:o rc.1 x w0=false:=(by rw[(H.trans u2).2.2 x f w0 h4,T]);simp only[r5,Bz,Ab,By,Z0,wi,
      g9,b8,Db,Z6,a3,wm,qy]
     have wj:2<2^L:=by have:2^2<=2^L:=Y1 (by omega) ql;omega
     have i1:b5 L 0=0:=(by simp[b5]);have hl:b5 L 1=1:=(by rw[<-Int.natCast_one,m7,X8 (by omega)]);have we:b5 L 2=2:=(by rw[show (2:Int)=((2:Nat):Int) from rfl,m7,X8 wj]);cases v <;> cases g ⟨2*idx.val,by have:=idx.isLt;omega⟩ <;>
      cases g ⟨2*idx.val+1,by have:=idx.isLt;omega⟩ <;>
      simp[p5,i1,hl,we]) with
    ⟨h9,B,eB,lB,w5⟩
   exact ⟨h9,B,eB,lB,λidx=>(w5 idx).1,
    λx v g f T ha ho idx=>(w5 idx).2 x v g f T ha ho⟩) with
  ⟨wk,j0,e3,l3,l9⟩
 have hp:=qm.trans e3;rcases c8 (M:=W) (α:=G Nat) d (4*L)
  (λgs' c w=>a5 d gs' L w/\∀(x:G J) (v:J) (val:Nat),x.length=d->o E x w0=false->o E x (u.a c)=v->a3 ((b2 c).map (o j1 x))=val->val<2^L->a3 (w.map (o gs' x))=b5 L (if v then (val:Int) else 0))
  (λc w he ⟨D,P⟩=>⟨D.m he,λx v val f T ha hv hj=>by
   rw[a4 he f D.2,P x v val f T ha hv hj]⟩)
  wk e3.1
  (λR c C=>by
   have y:=hp.trans C;have f1:w0<d+R.length:=by have:=y.2.1;omega
   have v0:=L5 d R f1 (c4 m r) L wu (b2 c) ((j2 c).1.m (e3.trans C));have r0:a5 d R L (Ox L w0):=⟨by simp,λw hw=>by simp at hw;exact hw.2▸f1⟩;rcases g4 d (u.a c) (b2 c++Ox (L-c4 m r) w0)
    (Ox L w0) (by rw[v0.1.1,r0.1]) R C.1
    (by have:=y.2.1;have:=n.1 c;omega) v0.1.2 r0.2 with
    ⟨em,lm,hz,wr,wd⟩
   refine ⟨_,_,em,by rw[lm,v0.1.1],⟨by rw[hz,v0.1.1],wr⟩,λx v val f T ha hv hj=>?_⟩
   have qe:o R x w0=false:=(by rw[y.2.2 x f w0 h4,T]);rw[wd x f,y.2.2 x f (u.a c) (n.1 c),ha];cases v
   {simp only[X9,↓reduceIte,Z0,qe,b8,m7];exact (Nat.zero_mod _).symm}
   . simp only[↓reduceIte];rw[v0.2 x qe,a4 (e3.trans C) f (j2 c).1.2,hv,m7,X8 hj]) with
  ⟨wh,hd,e4,l4,l0⟩
 have wp:=hp.trans e4;rcases c8 (M:=N) (α:=Nat) d 1
  (λgs' idx w=>w<d+gs'.length/\∀x:G J,x.length=d->o gs' x w= !o ht x (Q idx))
  (λidx w he ⟨hw,P⟩=>⟨by have:=he.2.1;omega,λx f=>by rw[he.2.2 x f w hw,P x f]⟩)
  wh e4.1
  (λR idx C=>by
   rcases i9 d R C.1 (Q idx)
    (by have:=(e2.trans (e3.trans (e4.trans C))).2.1;have:=z1 idx;omega) with ⟨en,ln,wn,wv⟩
   refine ⟨_,_,en,by omega,wn,λx f=>?_⟩
   rw[wv x f,(e2.trans (e3.trans (e4.trans C))).2.2 x f (Q idx) (z1 idx)]) with
  ⟨h2,Y,e5,l5,qb⟩
 have K:=wp.trans e5;have h7:w0<d+h2.length:=by have:=K.2.1;omega
 let MW:F (W+N)->F N->G Nat:=λs idx=>
  if hs:s.val<W then j0 ⟨s.val,hs⟩ idx
  else if idx=⟨s.val-W,by have:=s.isLt;omega⟩ then [Y idx]++Ox (L-1) w0
  else Ox L w0
 let bW:F (W+N)->G Nat:=λs=>
  if hs:s.val<W then hd ⟨s.val,hs⟩ else Ox L w0
 have hy:∀s idx,a5 d h2 L (MW s idx):=λs idx=>by
  dsimp[MW];split_ifs;{exact ((l9 _).1 idx).m (e4.trans e5)}
  {
 refine ⟨by simp;omega,λw hw=>by
  simp only[Cc,Cb,Ce,or_false,Z3] at hw;rcases hw with rfl|⟨_,rfl⟩
  {exact (qb idx).1}
  . exact h7⟩}
  {exact ⟨by simp,λw hw=>by simp at hw;exact hw.2▸h7⟩}
 have qn:∀s,a5 d h2 L (bW s):=λs=>by dsimp[bW];split_ifs;{exact (l0 _).1.m e5};{exact ⟨by simp,λw hw=>by simp at hw;exact hw.2▸h7⟩}
 rcases Q7 d N (W+N) m w0 w1 qs wf h2 e5.1 h7 (by have:=K.2.1;omega)
  MW hy bW qn with ⟨qh,f2,e6,l6,d0,hf⟩
 rcases I6 d N m k w0 w1 qh e6.1 (by have:=(K.trans e6).2.1;omega)
  (by have:=(K.trans e6).2.1;omega) h5 (λidx i=>(X idx i).m (K.trans e6))
  f2 d0 with ⟨e9,z,e7,l7,V,hi⟩
 rcases c8 (M:=m) (α:=F k->G Nat) d (k*4)
  (λgs' j B=>(∀i,a5 d gs' 2 (B i))/\(∀x:G J,x.length=d->∀i,a3 ((B i).map (o gs' x))<3/\(a3 ((z j i).map (o e9 x))<3->a3 ((B i).map (o gs' x))=a3 ((z j i).map (o e9 x)))))
  (λj B he ⟨D,P⟩=>⟨λi=>(D i).m he,λx f i=>by
   rw[a4 he f (D i).2];exact P x f i⟩)
  e9 e7.1
  (λR j C=>by
   rcases c8 (M:=k) (α:=G Nat) d 4 (λgs' i w=>a5 d gs' 2 w/\∀x:G J,x.length=d->a3 (w.map (o gs' x))<3/\(a3 ((z j i).map (o e9 x))<3->a3 (w.map (o gs' x))=a3 ((z j i).map (o e9 x))))
    (λi w he ⟨D,P⟩=>⟨D.m he,λx f=>by
     rw[a4 he f D.2];exact P x f⟩)
    R C.1
    (λh9 i r7=>by
     rcases Q0 d h9 r7.1 (z j i) ((V j i).m (C.trans r7)) with
      ⟨ws,v',eC,lC,wl,qx⟩
     refine ⟨ws,v',eC,lC,wl,λx f=>?_⟩
     have h:=qx x f;rwa[a4 (C.trans r7) f (V j i).2] at h) with
    ⟨h9,B,eB,lB,w5⟩
   exact ⟨h9,B,eB,lB,λi=>(w5 i).1,λx f i=>(w5 i).2 x f⟩) with
  ⟨qg,outW,e8,l8,t0⟩
 refine ⟨qg,outW,K.trans (e6.trans (e7.trans e8)),?_,λj i=>(t0 j).1 i,λx f j i=>((t0 j).2 x f i).1,λx A B1 B2 coords U1 U2 va vb k1 k2 f T h1 ww wa s1 hk n1 qi s2 qw wt r1 h6 hg qo hm=>?_⟩;{dsimp only[m8,N,W,L] at l1 l2 l3 l4 l5 l6 l7 l8 ⊢;omega}
 . haveI:Fact p.Prime:=⟨s1⟩
   set cand:=s8 r9 B1 B2 U1 U2;set tab:=J5 p r (q4 r9 B1 B2 U1 U2) coords ⟨r,Y7 r⟩;set AB:=i7 (B1∪B2) A;set M:=z9 cand tab;set b:=C5 A tab;set I:=q0 AB cand;rcases C2 r9 ww wa hk A B1 B2 n1 coords qi s2 U1 U2 va vb k1 k2 qw wt with
    ⟨i2,a2,c2,hh,v1,b0⟩
   have wq:=(M7 p r (q4 r9 B1 B2 U1 U2) coords qi).1 ⟨r,Y7 r⟩;have a1:∀s idx,a3 ((MW s idx).map (o h2 x))=b5 L (M s idx):=λs idx=>by
    dsimp[MW,M,z9,W];by_cases hs:s.val<4*m^2
    {
 simp only[hs,↓reduceDIte];rw[a4 (e4.trans e5) f ((l9 ⟨s.val,hs⟩).1 idx).2];exact (l9 ⟨s.val,hs⟩).2 x (tab.a ⟨s.val,hs⟩) (tab.t ⟨s.val,hs⟩).2 f T
  (h6.1 ⟨s.val,hs⟩) (h6.2.2 ⟨s.val,hs⟩).2 idx}
    {
 simp only[hs,↓reduceDIte];by_cases i0:idx=⟨s.val-4*m^2,by have:=s.isLt;omega⟩
 {
 simp only[i0,↓reduceIte,Fn];have v2:o h2 x w0=false:=(by rw[K.2.2 x f w0 h4,T]);have c1:o h2 x (Y ⟨s.val-4*m^2,by have:=s.isLt;omega⟩)=
  !j5 cand ⟨s.val-4*m^2,by have:=s.isLt;omega⟩:=by
  rw[(qb _).2 x f,qk x cand f T h1 r1 _];rfl
 simp only[Ab,Z0,v2,b8,Db,Z6,a3,c1];have qu:1<2^L:=by have:2^2<=2^L:=Y1 (by omega) ql;omega
 have i1:b5 L 0=0:=(by simp[b5]);have hl:b5 L 1=1:=(by rw[<-Int.natCast_one,m7,X8 qu]);cases j5 cand ⟨s.val-4*m^2,by have:=s.isLt;omega⟩ <;>
  simp[p5,i1,hl]}
 {simp only[i0,↓reduceIte,false_and];have v2:o h2 x w0=false:=(by rw[K.2.2 x f w0 h4,T]);simp[v2,b8,b5]}}
   have a0:∀s,a3 ((bW s).map (o h2 x))=b5 L (b s):=λs=>by
    dsimp[bW,b,C5,W];by_cases hs:s.val<4*m^2
    {
 simp only[hs,↓reduceDIte];set c:F W:=⟨s.val,hs⟩;have w3:(a8 (tab.t c).1).card<=r:=(wq.1 c).2.1
 let w2:F (3^r)->Nat:=λe=>
  (univ.filter (λsv:F m->J=>∀i,c3 r (tab.t c).1 e.val i=3\/(c3 r (tab.t c).1 e.val i).val=(∑j:F m,if sv j then A i j else -A i j).val)).card
 have y0:∀e,w2 e<=2^m:=λe=>by
  calc w2 e<=(univ:Fs (F m->J)).card:=Y9 (Al _ _)
   _=2^m:=by simp
 have z2:a3 ((b2 c).map (o j1 x))=j4 A (a8 (tab.t c).1) (f0 (tab.t c).1):=by rw[(j2 c).2 x (tab.t c).1 w2 f T h1 w3 (h6.2.2 c).1 (hg c) (qo c) (λe=>⟨hm c e,y0 e⟩)];exact z7 A (tab.t c).1 w3 w2 (λ_=>rfl)
 have b1:j4 A (a8 (tab.t c).1) (f0 (tab.t c).1)<2^L:=by
  have wg:j4 A (a8 (tab.t c).1) (f0 (tab.t c).1)<=2*m:=by unfold j4;have ha:(univ.filter (λj:F m=>∀i∈a8 (tab.t c).1,A i j=f0 (tab.t c).1 i)).card<=m:=(Y9 (Al _ _)).trans (by simp);have hb:(univ.filter (λj:F m=>∀i∈a8 (tab.t c).1,-A i j=f0 (tab.t c).1 i)).card<=m:=(Y9 (Al _ _)).trans (by simp);omega
  have qr:2*m<2^L:=by
   have:2*m<=2*N:=(by omega);have:2*N<2^L:=by
    have:N<2^N:=Y2;have:2*N<2^(N+1):=by rw[Gl];omega
    exact Ft this (Y1 (by omega) (by dsimp[L,d8,q7];nlinarith))
   omega
  omega
 rw[a4 e5 f (l0 c).1.2];exact (l0 c).2 x (tab.a c) (j4 A (a8 (tab.t c).1) (f0 (tab.t c).1))
  f T (h6.1 c) z2 b1}
    {simp only[hs,↓reduceDIte];have v2:o h2 x w0=false:=(by rw[K.2.2 x f w0 h4,T]);simp[v2,b8,b5]}
   have s0:∀idx,a3 ((f2 idx).map (o qh x))=I idx:=
    hf x M b I f (by rw[K.2.2 x f w0 h4,T]) (by rw[K.2.2 x f w1 c0,h1])
     i2 a2 c2 hh a1 a0
   have e0:∀j i,a3 ((z j i).map (o e9 x))=(n6 cand I j i).val:=
    hi x cand I f (by rw[(K.trans e6).2.2 x f w0 h4,T])
     (by rw[(K.trans e6).2.2 x f w1 c0,h1]) v1
     (λidx i=>by rw[a4 (K.trans e6) f (X idx i).2,r1 idx i]) s0
   have h3:∀j i,a3 ((outW j i).map (o qg x))=(n6 cand I j i).val:=λj i=>by
    have hr:a3 ((z j i).map (o e9 x))<3:=by rw[e0 j i];exact (n6 cand I j i).isLt
    rw[((t0 j).2 x f i).2 hr,e0 j i]
   rcases E9 AB cand (λidx=>f7 _) I v1 b0 with ⟨π,keep,qp⟩;refine ⟨h3,π,keep,λj i=>?_⟩
   rw[h3 j i,qp j i];dsimp[AB,i7];split_ifs <;> simp
lemma D4:∀n:Nat,1<=n->n+1<=2^n
 | 0,h=>by omega
 | 1,_=>by decide
 | n+2,_=>by have ih:=D4 (n+1) (by omega);rw[Gl];omega
lemma G0 {k m r:Nat}(I:0<r)(E:r<=k)(e:o0 (r-1)<=m):1<=m/\1<=k/\r<=2*m/\3^r<=16*m^2/\c4 m r<=d8 (2*m^2):=by
 have y:1<=m:=Fr (V5 (r-1)) e;have u:1<=k:=(by omega);have f:r<=2*m:=by
  by_cases g:r=1;{omega}
  {
 by_cases H:r=2;{omega}
 {
 set b:=r-1;have w:2<=b:=(by omega);have C:b+1<=2^b:=D4 b (by omega);have B:b+1<=2*o0 b:=by
  unfold o0;have d:b≠0:=(by omega);simp only[d,↓reduceIte];split_ifs with i
  {
 have:2*2^(b-1)=2^b:=by conv_rhs=>rw[show b=(b-1)+1 by omega,Gl]
 omega}
  {
 have j:2^(b-1)=2*2^(b-2):=by conv_lhs=>rw[show b-1=(b-2)+1 by omega,Gl]
 have K:2^b=2*2^(b-1):=by conv_lhs=>rw[show b=(b-1)+1 by omega,Gl]
 omega}
 omega}}
 have z:3^r<=16*m^2:=by
  have v:3^r<=4^r:=Z7 (by decide) r;have s:4^r<=16*(o0 (r-1))^2:=by
   by_cases g:r=1;{subst g;decide}
   {
 set b:=r-1;have D:1<=b:=(by omega);have n:r=b+1:=(by omega);rw[n];unfold o0;have d:b≠0:=(by omega);simp only[d,↓reduceIte];split_ifs with i
 {
 have j:(2^(b-1))^2=4^(b-1):=by rw[<-Gn,Fx,Gn];norm_num
 rw[j]
 exact le_of_eq (calc 4^(b+1)=4^((b-1)+2):=by congr 1;omega
  _=16*4^(b-1):=by rw[Gm];ring)}
 {
 have w:2<=b:=(by omega);have j:(3*2^(b-2))^2=9*4^(b-2):=by rw[Go,<- Gn,Fx (b-2),Gn];norm_num
 rw[j]
 calc 4^(b+1)=4^((b-2)+3):=by congr 1;omega
  _=64*4^(b-2):=by rw[Gm];ring
  _<=16*(9*4^(b-2)):=by nlinarith}}
  have h:(o0 (r-1))^2<=m^2:=Z7 e 2;exact Fr v (Fr s (Cr 16 h))
 have A:c4 m r<=d8 (2*m^2):=by
  have x:m<=m^2:=by rw[sq];nlinarith
  unfold c4 d8 q7;nlinarith
 exact ⟨y,u,f,z,A⟩
def i5 (k t b:Nat):Fs (F k):=univ.filter (λi:F k=>b*2^t<=i.val/\i.val<(b+1)*2^t)
def C0 (k t b:Nat):G (F k):=(Ow k).filter (λi:F k=>decide (b*2^t<=i.val/\i.val<(b+1)*2^t))
lemma N9 (k t b:Nat):(C0 k t b).Nodup:=(Od k).filter _
lemma I7 (k t b:Nat):(C0 k t b).length<=k:=(List.length_filter_le _ _).trans (by simp)
lemma L0 (k t b:Nat)(i:F k):i∈C0 k t b↔i∈i5 k t b:=by simp[C0,i5]
lemma T6 {k:Nat}(b:F k):i5 k 0 b.val={b}:=by ext i;simp only[i5,X4,X5,Fn,Gj,Gc,Z8,Fc];omega
lemma T5 (k t b:Nat):Disjoint (i5 k t (2*b)) (i5 k t (2*b+1)):=by rw[Ao];intro i e d;simp only[i5,X4,X5,Fn] at e d;omega
lemma J3 (k t b:Nat):i5 k t (2*b)∪i5 k t (2*b+1)=i5 k (t+1) b:=by ext i;simp only[Am,i5,X4,X5,Fn,Gk];have d:2*b*2^t=b*(2^t*2):=(by ring);have f:(2*b+1+1)*2^t=(b+1)*(2^t*2):=(by ring);have g:(2*b+1)*2^t=2*b*2^t+2^t:=(by ring);have h:(2*b+1+1)*2^t=(2*b+1)*2^t+2^t:=(by ring);have e:0<2^t:=Di t;omega
lemma K6 {k t b:Nat}(d:d1 k t<=b):i5 k t b=∅:=by
 ext i;simp only[i5,X4,X5,Fn,Bg,Fp];have h:0<2^t:=Di t;have f:k<=d1 k t*2^t:=by unfold d1;have e:=Cz (k+(2^t-1)) (2^t);have g:=Ct (k+(2^t-1)) h;rw[De] at e;omega
 have j:d1 k t*2^t<=b*2^t:=Y5 _ d;have:=i.isLt;omega
lemma U6 {k:Nat}(b:1<=k):i5 k (clog 2 k) 0=univ:=by ext i;simp only[i5,X4,X5,Fn,Gd,Gh,Gb,Nb,Fo];exact Ft i.isLt (Nat.le_pow_clog (by omega) k)
lemma T4 (k t:Nat):d1 k t<=k:=by
 unfold d1;by_cases d:k=0;{subst d;simp}
 . have e:1<=k:=(by omega);have f:1<=2^t:=Dh;have b:k+(2^t-1)<(k+1)*2^t:=by have:k*1<=k*2^t:=Cr k f;rw[Dd,Gb];omega
   exact Dl.mp ((Dm (by omega)).mpr b)
lemma A4 {k t b:Nat}(d:b<d1 k (t+1)):2*b<d1 k t:=by rw[R2] at d;omega
lemma A5 {n:Nat}(f:F n->G J):(ofFn f).flatten.length=∑i:F n,(f i).length:=by
 induction n with
 | zero=>simp
 | succ n b=>
  rw[Cn,Co,Bu,b,Fd]
lemma A3 {n:Nat}(f:F n->G J)(g:F n)(j:Nat)(k:j<(f g).length):(ofFn f).flatten.getD ((∑i∈univ.filter (λi:F n=>i.val<g.val),(f i).length)+j) false=(f g).getD j false:=by
 induction n with
 | zero=>exact Fin.elim0 g
 | succ n u=>
  rw[Cn,Co];revert k;refine Fin.cases ?_ ?_ g
  {
 intro k;have h:univ.filter (λi:F (n+1)=>i.val<(0:F (n+1)).val)=∅:=by ext i;simp
 rw[h,Finset.sum_empty,Da];simp only[Y4,Cf k]}
  {
 intro b k;have e:(∑i∈univ.filter (λi:F (n+1)=>i.val<b.succ.val),(f i).length)=(f 0).length+∑i∈univ.filter (λi:F n=>i.val<b.val),(f i.succ).length:=by
  have d:univ.filter (λi:F (n+1)=>i.val<b.succ.val)=insert 0 ((univ.filter (λi:F n=>i.val<b.val)).map ⟨Fin.succ,Jq n⟩):=by
   ext i;refine Fin.cases ?_ ?_ i
   {simp};{intro v;simp[Fin.succ_lt_succ_iff]}
  have r:(0:F (n+1))∉(univ.filter (λi:F n=>i.val<b.val)).map ⟨Fin.succ,Jq n⟩:=(by simp);rw[d,Au r,Finset.sum_map];rfl
 rw[e,Dg];have s:(f 0).length<=(f 0).length+((∑i∈univ.filter (λi:F n=>i.val<b.val),(f i.succ).length)+j):=Nat.le_add_right _ _;rw[Y4,Cg s,Dn];exact u (λi=>f i.succ) b k}
def w9 (k m r:Nat)(t:F (1+clog 2 k)):Nat:=
 ∑t'∈univ.filter (λt':F (1+clog 2 k)=>t'.val<t.val),
  d1 k t'.val*(4*m^2)*3^r
def p1 (k m r:Nat)(t:F (1+clog 2 k))(a:F (d1 k t.val*(4*m^2)*3^r)):G Nat:=(Ow (m+1)).map (λj=>(w9 k m r t+a.val)*(m+1)+j.val)
def c7 {k m r:Nat}(u:Nat)(h:(t:F (1+clog 2 k))->F (d1 k t.val*(4*m^2)*3^r)->F (2^m+1)):G J:=
 (ofFn (λt:F (1+clog 2 k)=>
  (ofFn (λa:F (d1 k t.val*(4*m^2)*3^r)=>
   ofFn (λj:F (m+1)=>decide (t.val<u)&&(h t a).val.testBit j.val))).flatten)).flatten++
  [false,true]
lemma S5 {k m r:Nat}(u:Nat)(e f:(t:F (1+clog 2 k))->F (d1 k t.val*(4*m^2)*3^r)->F (2^m+1))(d:∀t:F (1+clog 2 k),t.val<u->e t=f t):c7 u e=c7 u f:=by
 unfold c7;congr 1;congr 1;congr 1;funext t
 by_cases b:t.val<u;{simp[b,d t b]};{simp[b]}
lemma j7 {k m r:Nat}(u:Nat)(h:(t:F (1+clog 2 k))->F (d1 k t.val*(4*m^2)*3^r)->F (2^m+1)):
 let slots:=∑t:F (1+clog 2 k),d1 k t.val*(4*m^2)*3^r
 (c7 u h).length=slots*(m+1)+2/\
 (c7 u h).getD (slots*(m+1)) false=false/\
 (c7 u h).getD (slots*(m+1)+1) false=true/\
 (∀t a,∀w∈p1 k m r t a,w<slots*(m+1))/\
 (∀t a,t.val<u->
  a3 ((p1 k m r t a).map (λw=>(c7 u h).getD w false))=(h t a).val):=by
 let R:=1+clog 2 k;let s:F R->Nat:=λt=>d1 k t.val*(4*m^2)*3^r;let slots:=∑t:F R,s t
 let n:(t:F R)->F (s t)->G J:=λt a=>
  ofFn (λj:F (m+1)=>decide (t.val<u)&&(h t a).val.testBit j.val)
 let b:F R->G J:=λt=>(ofFn (n t)).flatten;have i:∀t a,(n t a).length=m+1:=λt a=>by simp[n]
 have g:∀t,(b t).length=s t*(m+1):=λt=>by dsimp[b];rw[A5];simp[i]
 have e:(ofFn b).flatten.length=slots*(m+1):=by rw[A5];simp only[g,<- As];rfl
 have A:(c7 u h).length=slots*(m+1)+2:=by change ((ofFn b).flatten++[false,true]).length=slots*(m+1)+2;rw[Bu,e];simp
 have W:(c7 u h).getD (slots*(m+1)) false=false:=by change ((ofFn b).flatten++[false,true]).getD (slots*(m+1)) false=false;rw[Y4,Cg (by omega),e,Nat.sub_self];rfl
 have T:(c7 u h).getD (slots*(m+1)+1) false=true:=by
  change ((ofFn b).flatten++[false,true]).getD (slots*(m+1)+1) false=true;rw[Y4,Cg (by omega),e,
   show slots*(m+1)+1-slots*(m+1)=1 by omega];rfl
 have D:∀(t:F R) (a:F (s t)),w9 k m r t+a.val<slots:=λt a=>by have L:insert t (univ.filter (λt':F R=>t'.val<t.val))⊆univ:=Ay _;have Y:t∉univ.filter (λt':F R=>t'.val<t.val):=(by simp);have N:=Az L (f:=s);rw[Au Y] at N;have X:=a.isLt;change w9 k m r t+a.val<∑t':F R,s t';dsimp[s,R] at N X ⊢;unfold w9;omega
 have v:∀t a,∀w∈p1 k m r t a,w<slots*(m+1):=λt a w hw=>by simp only[p1,Ca,Cd,Fn] at hw;rcases hw with ⟨j,rfl⟩;have I:=D t a;have h2:=j.isLt;have h3:(w9 k m r t+a.val+1)*(m+1)<=slots*(m+1):=Y5 _ I;rw[Dd,Gb] at h3;omega
 refine ⟨A,W,T,v,λt a V=>?_⟩
 have M:∀j:F (m+1),(c7 u h).getD ((w9 k m r t+a.val)*(m+1)+j.val) false=(h t a).val.testBit j.val:=by
  intro j;have x:(w9 k m r t+a.val)*(m+1)+j.val<(ofFn b).flatten.length:=by rw[e];exact v t a _ (by simp[p1])
  have I:(c7 u h).getD ((w9 k m r t+a.val)*(m+1)+j.val) false=(ofFn b).flatten.getD ((w9 k m r t+a.val)*(m+1)+j.val) false:=by change ((ofFn b).flatten++[false,true]).getD _ false=_;rw[Y4,Y4,Cf x]
  rw[I];have y:(∑t'∈univ.filter (λt':F R=>t'.val<t.val),(b t').length)=w9 k m r t*(m+1):=by simp only[g,<- As];rfl
  have z:(w9 k m r t+a.val)*(m+1)+j.val=(∑t'∈univ.filter (λt':F R=>t'.val<t.val),(b t').length)+(a.val*(m+1)+j.val):=by rw[y,Dd];omega
  have E:a.val*(m+1)+j.val<(b t).length:=by rw[g];have X:=a.isLt;have hj:=j.isLt;have:(a.val+1)*(m+1)<=s t*(m+1):=Y5 _ X;rw[Dd,Gb] at this;omega
  rw[z,A3 b t _ E];have C:(∑H∈univ.filter (λH:F (s t)=>H.val<a.val),(n t H).length)=a.val*(m+1):=by
   simp only[i,At,Hc];congr 1
   have Q:(univ.filter (λH:F (s t)=>H.val<a.val)).card=(Finset.range a.val).card:=
    Ax (λH _=>H.val)
     (λH P=>by simp at P ⊢;exact P)
     (λa1 _ a2 _ S=>Ag S)
     (λd U=>by simp at U;exact ⟨⟨d,Hj U a.isLt⟩,by simp only[X4,X5,Fn];exact U,rfl⟩)
   simpa using Q
  dsimp[b];rw[<-C,A3 (n t) a j.val (by rw[i];exact j.isLt)];simp only[n,Y4,List.getElem?_ofFn,j.isLt,↓reduceDIte,Fm,V,Gv,Dv]
 have B:(p1 k m r t a).map (λw=>(c7 u h).getD w false)=ofFn (λj:F (m+1)=>(h t a).val.testBit j.val):=by apply Cp;{simp[p1]};{intro h0 I h2;simp only[p1,Ch,Ci,List.getElem_ofFn];exact M ⟨h0,by simpa[p1] using I⟩}
 rw[B,v8];have K:(h t a).val<2^(m+1):=by have I:=(h t a).isLt;have h2:1<=2^m:=Dh;rw[Gl];omega
 exact X8 K
def v6 {B W E:Nat}(b:F B)(c:F W)(e:F E):F (B*W*E):=
 ⟨(b.val*W+c.val)*E+e.val,by
  have hb:=b.isLt;have hc:=c.isLt;have he:=e.isLt;have h1:b.val*W+c.val<B*W:=by have:(b.val+1)*W<=B*W:=Y5 W hb;rw[Dd,Gb] at this;omega
  have d:(b.val*W+c.val+1)*E<=B*W*E:=Y5 E h1;rw[Dd,Gb] at d;omega⟩
def T9 {B W E:Nat}(d:0<W)(b:0<E)(a:F (B*W*E)):F B:=
 ⟨(a.val/E)/W,by
  have h1:a.val<E*(B*W):=Ds a.isLt (De _ _);have h2:a.val/E<W*B:=Ds (Cu h1) (De _ _);exact Cu h2⟩
def V4 {B W E:Nat}(b:0<W)(a:F (B*W*E)):F W:=⟨(a.val/E) % W,Ct _ b⟩
def T8 {B W E:Nat}(b:0<E)(a:F (B*W*E)):F E:=⟨a.val % E,Ct _ b⟩
lemma U8 {B W E:Nat}(g:0<W)(h:0<E)(b:F B)(c:F W)(e:F E):T9 g h (v6 b c e)=b/\V4 g (v6 b c e)=c/\T8 h (v6 b c e)=e:=by have d:((b.val*W+c.val)*E+e.val)/E=b.val*W+c.val:=(by rw[Df,De _ E,Cw _ _ h,Cv e.isLt,Da]);have f:((b.val*W+c.val)*E+e.val) % E=e.val:=(by rw[Df,De _ E,Cx,X8 e.isLt]);refine ⟨Ag ?_,Ag ?_,Ag ?_⟩;{dsimp[T9,v6];rw[d,Df,De _ W,Cw _ _ g,Cv c.isLt,Da]};{dsimp[V4,v6];rw[d,Df,De _ W,Cx,X8 c.isLt]};{dsimp[T8,v6];exact f}
def s9 {k:Nat}(b:F k):F k->F 4:=update (λ_=>(3:F 4)) b 1
lemma A7 {k:Nat}(b:F k):a8 (s9 b)={b}:=by ext i;rw[a8,X4,Z8];simp only[X5,Fn,s9];by_cases h:i=b;{subst h;rw[Y8];simp only[Fo];decide};{rw[X6 h];simp[h]}
lemma S7 {k m:Nat}(A:F k->F m->F 3)(b:F k):j4 A (a8 (s9 b)) (f0 (s9 b))=(univ.filter (λj:F m=>A b j≠0)).card:=by
 rw[A7 b];have g:f0 (s9 b) b=1:=(by simp[f0,s9]);unfold j4;have n:univ.filter (λj:F m=>∀i∈({b}:Fs (F k)),A i j=f0 (s9 b) i)=univ.filter (λj:F m=>A b j=1):=by ext j;simp[g]
 have r:univ.filter (λj:F m=>∀i∈({b}:Fs (F k)),-A i j=f0 (s9 b) i)=univ.filter (λj:F m=>A b j=2):=by ext j;simp only[X4,X5,Fn,Z8,forall_eq,g];rcases y7 (A b j) with h|h|h <;> simp[h] <;> decide
 rw[n,r];have d:Disjoint (univ.filter (λj:F m=>A b j=1)) (univ.filter (λj:F m=>A b j=2)):=by rw[Ao];intro j f e;simp only[X4,X5,Fn] at f e;rw[f] at e;exact Hh e (by decide)
 rw[<-Aw d];congr 1;ext j
 simp only[Am,X4,X5,Fn];rcases y7 (A b j) with h|h|h <;> simp[h]
lemma V6 {k m:Nat}(A:F k->F m->F 3)(b:F k):
 let nz:=(univ.filter (λj:F m=>A b j≠0)).card
 ∃(π:Perm (F m)) (keep:F m->J),
  ∀j i,(if i=b/\j.val<nz then (1:F 3) else 0)=
   if i∈i5 k 0 b.val then (if keep j then A i (π j) else -A i (π j)) else 0:=by
 set nz:=(univ.filter (λj:F m=>A b j≠0)).card;have n:nz<=m:=(Y9 (Al _ _)).trans (by simp);have r:∀v:J,(univ.filter (λj:F m=>decide (j.val<nz)=v)).card=(univ.filter (λj:F m=>decide (A b j≠0)=v)).card:=by
  have E:(univ.filter (λj:F m=>decide (j.val<nz)=true)).card=nz:=by
   have w:(univ.filter (λj:F m=>decide (j.val<nz)=true)).card=(Finset.range nz).card:=
    Ax (λj _=>j.val)
     (λj H=>by simp at H ⊢;exact H)
     (λK _ L _ C=>Ag C)
     (λd s=>by simp at s;exact ⟨⟨d,Ft s n⟩,by simp[s],rfl⟩)
   simpa using w
  have x:(univ.filter (λj:F m=>decide (A b j≠0)=true)).card=nz:=(by simp[nz]);have g:∀(f:F m->J),(univ.filter (λj=>f j=true)).card+(univ.filter (λj=>f j=false)).card=m:=by
   intro f;have s:Disjoint (univ.filter (λj=>f j=true)) (univ.filter (λj=>f j=false)):=by rw[Ao];intro j z y;simp at z y;rw[z] at y;exact Bool.noConfusion y
   have I:univ.filter (λj=>f j=true)∪univ.filter (λj=>f j=false)=univ:=by ext j;simp only[Am,X4,X5,Fn,Fo];cases f j <;> simp
   rw[<-Aw s,I];simp
  intro v;cases v
  {have z:=g (λj:F m=>decide (j.val<nz));have y:=g (λj:F m=>decide (A b j≠0));rw[E] at z;rw[x] at y;omega};{rw[E,x]}
 rcases I2 (λj:F m=>decide (j.val<nz)) (λj:F m=>decide (A b j≠0)) r with ⟨π,hπ⟩;refine ⟨π,λj=>decide (A b (π j)=1),λj i=>?_⟩
 rw[T6 b];by_cases u:i=b
 . subst u;have e:=hπ j;simp only[Z8,↓reduceIte,Fn];rcases y7 (A i (π j)) with h|h|h
   {simp only[h,Fq,Hk,Gw] at e;have B:¬ j.val<nz:=Hb e;simp[h,B]};{simp only[h,Fq,Hd,Hl,Gv] at e;have D:j.val<nz:=Ha e;simp[h,D]};{simp only[h,Fq,Fin.reduceEq,Hl,Gv] at e;have D:j.val<nz:=Ha e;simp[h,D];decide}
 {simp[u]}
def x2 (k m r:Nat):Nat:=k*(g2 k m r+m*(12*(c4 m r+1)))
lemma K9 (d k m r w0 w1:Nat)(hr:0<r)(D:G Z)(hv:d4 d D)(Y:w0<d+D.length)(e2:w1<d+D.length)(y:F k->F (3^r)->G Nat)(H:∀b e,a5 d D (m+1) (y b e)):∃(gs':G Z) (U0W:F k->F m->F k->G Nat),a9 d D gs'/\gs'.length<=D.length+x2 k m r/\(∀b j i,a5 d gs' 2 (U0W b j i))/\(∀(x:G J),x.length=d->o D x w0=false->∀b j i,a3 ((U0W b j i).map (o gs' x))<3)/\(∀(x:G J) (A:F k->F m->F 3),x.length=d->o D x w0=false->o D x w1=true->(∀b e,a3 ((y b e).map (o D x))=(univ.filter (λs:F m->J=>∀i,c3 r (s9 b) e.val i=3\/(c3 r (s9 b) e.val i).val=(∑j:F m,if s j then A i j else -A i j).val)).card)->∀b j i,a3 ((U0W b j i).map (o gs' x))=(if i=b/\j.val<(univ.filter (λj':F m=>A b j'≠0)).card then (1:F 3) else 0).val):=by
 let Lf:=c4 m r;rcases c8 (M:=k) (α:=F m->F k->G Nat) d
  (g2 k m r+m*(12*(Lf+1)))
  (λgs' b g=>(∀j i,a5 d gs' 2 (g j i))/\(∀x:G J,x.length=d->o D x w0=false->∀j i,a3 ((g j i).map (o gs' x))<3)/\(∀(x:G J) (A:F k->F m->F 3),x.length=d->o D x w0=false->o D x w1=true->(∀e,a3 ((y b e).map (o D x))=(univ.filter (λs:F m->J=>∀i,c3 r (s9 b) e.val i=3\/(c3 r (s9 b) e.val i).val=(∑j:F m,if s j then A i j else -A i j).val)).card)->∀j i,a3 ((g j i).map (o gs' x))=(if i=b/\j.val<(univ.filter (λj':F m=>A b j'≠0)).card then (1:F 3) else 0).val))
  (λb g he ⟨h7,v0,v2⟩=>
   ⟨λj i=>(h7 j i).m he,
    λx h z j i=>by rw[a4 he h (h7 j i).2];exact v0 x h z j i,
    λx A h z V ha j i=>by rw[a4 he h (h7 j i).2];exact v2 x A h z V ha j i⟩)
  D hv
  (λf b v=>by
   have u:w0<d+f.length:=by have:=v.2.1;omega
   have n:w1<d+f.length:=by have:=v.2.1;omega
   let qW:F k->G Nat:=λi=>b3 w0 w1 2 (s9 b i).val;let E:F (3^r)->F k->G Nat:=λe i=>b3 w0 w1 2 (c3 r (s9 b) e.val i).val;let P:F (r+1)->Nat:=λt=>if t.val=1 then w1 else w0;have e3:∀i,a5 d f 2 (qW i):=λi=>
    ⟨(b6 d f u n 2 _).1,(b6 d f u n 2 _).2.1⟩
   have W:∀e i,a5 d f 2 (E e i):=λe i=>
    ⟨(b6 d f u n 2 _).1,(b6 d f u n 2 _).2.1⟩
   have w2:∀t,P t<d+f.length:=λt=>by dsimp[P];split_ifs <;> assumption
   rcases E2 d k m r w0 w1 f v.1 u n qW e3 E W P w2 (y b) (λe=>(H b e).m v) with ⟨ef,lf,h9,e7⟩;set rf:=G1 d k m r w0 w1 f qW E P (y b);rcases c8 (M:=m) (α:=Nat) d (12*(Lf+1)) (λgs' j w=>w<d+gs'.length/\∀(x:G J) (n1:Nat),x.length=d->o D x w0=false->o D x w1=true->a3 (rf.2.map (o rf.1 x))=n1->o gs' x w=decide (j.val<n1))
    (λj w he ⟨hw,e8⟩=>⟨by have:=he.2.1;omega,λx n1 h z V hn=>by
     rw[he.2.2 x h w hw,e8 x n1 h z V hn]⟩)
    rf.1 ef.1
    (λN j h4=>by
     have K:=(v.trans ef).trans h4;have h6:w0<d+N.length:=by have:=K.2.1;omega
     have h5:w1<d+N.length:=by have:=K.2.1;omega
     have h3:=b6 d N h6 h5 Lf j.val;rcases u9 d N h4.1 h6 h5 (b3 w0 w1 Lf j.val) rf.2
      (by rw[h3.1,h9.1]) h3.2.1 (h9.m h4).2 with ⟨eu,lu,wu,e9⟩
     refine ⟨_,_,eu,by rw[lu,h3.1],wu,λx n1 h z V hn=>?_⟩
     have e4:o N x w0=false:=(by rw[K.2.2 x h w0 Y,z]);have v1:o N x w1=true:=(by rw[K.2.2 x h w1 e2,V]);have h8:j.val<2^Lf:=Hj j.isLt (Hj Y2
      (Ae (by omega) (by dsimp[Lf,c4];omega)))
     rw[e9 x h e4 v1,h3.2.2 x e4 v1,X8 h8,
      a4 h4 h h9.2,hn]) with ⟨R,U,e1,l1,e0⟩
   let g:F m->F k->G Nat:=λj i=>if i=b then [U j,w0] else [w0,w0];have S:w0<d+R.length:=by have:=(v.trans (ef.trans e1)).2.1;omega
   refine ⟨R,g,ef.trans e1,by omega,λj i=>by
    dsimp[g];split_ifs;{exact ⟨rfl,λw hw=>by simp at hw;rcases hw with rfl|rfl;exact (e0 j).1;exact S⟩}
    . exact ⟨rfl,λw hw=>by simp at hw;exact hw▸S⟩,
    λx h z j i=>by
     have C:o R x w0=false:=(by rw[(v.trans (ef.trans e1)).2.2 x h w0 Y,z]);dsimp[g];split_ifs;{simp only[Ab,By,C,a3,p5];cases o R x (U j) <;> simp}
     . simp[C,a3,p5],
    λx A h z V ha j i=>?_⟩
   have L:o f x w0=false:=(by rw[v.2.2 x h w0 Y,z]);have I:o f x w1=true:=(by rw[v.2.2 x h w1 e2,V]);have C:o R x w0=false:=by rw[(v.trans (ef.trans e1)).2.2 x h w0 Y,z]
   let T:F (3^r)->Nat:=λe=>
    (univ.filter (λs:F m->J=>∀i,c3 r (s9 b) e.val i=3\/
     (c3 r (s9 b) e.val i).val=(∑j:F m,if s j then A i j else -A i j).val)).card
   have B:(a8 (s9 b)).card<=r:=by rw[A7];simp;omega
   have h2:a3 (rf.2.map (o rf.1 x))=(univ.filter (λj':F m=>A b j'≠0)).card:=by
    rw[e7 x (s9 b) T h L I B
     (λi=>by rw[(b6 d f u n 2 _).2.2 x L I,show (2:Nat)^2=4 by decide,X8 (s9 b i).isLt])
     (λe i=>by rw[(b6 d f u n 2 _).2.2 x L I,show (2:Nat)^2=4 by decide,X8 (c3 r (s9 b) e.val i).isLt])
     (λt=>by
      dsimp[P];rw[A7,Finset.card_singleton,Ng (by omega)];by_cases e5:t.val=1 <;> simp[e5,L,I,eq_comm])
     (λe=>⟨by rw[a4 v h (H b e).2,ha e],
      (Y9 (Al _ _)).trans (by simp)⟩),
     z7 A (s9 b) B T (λ_=>rfl),
     S7 A b]
   have X:=(e0 j).2 x _ h z V h2;dsimp[g];by_cases w5:i=b;{simp only[w5,↓reduceIte,Fn,Ab,By,C,X,a3,p5];by_cases e6:j.val<(univ.filter (λj':F m=>A b j'≠0)).card <;> simp[e6]}
   . simp[w5,C,a3,p5]) with ⟨gs',U0W,w3,w4,Q⟩
 exact ⟨gs',U0W,w3,w4,λb=>(Q b).1,λx h z b=>(Q b).2.1 x h z,λx A h z V ha b=>(Q b).2.2 x A h z V (ha b)⟩
def y9 (k m r Lp:Nat):Nat:=k*(n2 k m r Lp k+m8 k m r)+x2 k m r
lemma d2 {M a b e d:Nat}(j:2<=M)(g:a<=M^e)(f:b<=M^d):a+b<=M^(max e d+1):=by have h:a<=M^max e d:=Fr g (Y1 (by omega) (le_max_left _ _));have i:b<=M^max e d:=Fr f (Y1 (by omega) (le_max_right _ _));rw[Gk];nlinarith
lemma a6 {M a b d e:Nat}(f:a<=M^d)(g:b<=M^e):a*b<=M^(d+e):=by rw[Gm];exact Cs f g
lemma c5 {M a b d:Nat}(g:1<=M)(e:a<=M^b)(f:b<=d):a<=M^d:=Fr e (Y1 g f)
lemma n7 {M c e:Nat}(d:2<=M)(b:c<=2^e):c<=M^e:=Fr b (Z7 d e)
lemma X1 (n:Nat)(b:1<=n):y2 n<=16384*((n*n)*(n*n)):=by unfold y2;have d:1<=n*n:=Cs b b;have e:n*n<=(n*n)*(n*n):=Nat.le_mul_self (n*n);nlinarith
lemma V2 (n:Nat)(b:1<=n):m5 n<=256*(n*n):=by unfold m5;nlinarith
lemma V0 (n:Nat)(b:1<=n):m3 n<=128*n:=by unfold m3;nlinarith
lemma W2 (w k b:Nat)(e:1<=w)(d:1<=b):m1 w k b<=32*(w*b)+8*k:=by unfold m1;nlinarith
lemma V9 (w k b:Nat):p4 w k b<=w*(4*(w*16+j6 w k b)):=by unfold p4;generalize j6 w k b=g;have d:3*(w*12+g)<=4*(w*16+g):=(by omega);exact Cr w d
lemma W0 (m r M:Nat)(d:m+2<=M):f4 m r<=3^r*(64*c4 m r)+32*(M*c4 m r):=by
 unfold f4;dsimp only;have b:r+1<=c4 m r:=by unfold c4;omega
 generalize c4 m r=Lf at b ⊢;generalize 3^r=E;nlinarith
lemma X0 (k m r:Nat):g2 k m r<=3^r*(f4 m r+64*c4 m r+128*k)+16*(3^r*c4 m r)+64*(c4 m r*c4 m r):=by
 unfold g2 n3;dsimp only;have b:4<=c4 m r:=by unfold c4;omega
 generalize c4 m r=Lf at b ⊢;generalize 3^r=E;generalize f4 m r=F1;nlinarith
lemma W4 (n l:Nat)(f:1<=n)(d:1<=l):j3 n l<=32*(n*(l*l)):=by unfold j3;have b:15*l*l+11*l<=32*(l*l):=(by nlinarith);have e:=Cr n b;linarith
lemma V8 (n b:Nat)(i:1<=n):j8 n b<=64*(n*(n*d8 n))+b*(j3 n (d8 n)+128*(n*d8 n)):=by
 unfold j8;dsimp only;have d:1<=d8 n:=by unfold d8 q7;nlinarith
 generalize d8 n=L at d ⊢;generalize j3 n L=S;have f:24*(L+1)+7+2*(n*(4*L))<=64*(n*L):=(by nlinarith);have g:S+23*L+24*(L+1)+7+n*(12*L)+2*(n*(4*L))<=S+128*(n*L):=(by nlinarith);have h:=Cr n f;have e:=Cr b g;linarith
lemma W6 (n h:Nat)(f:1<=n):q3 n h<=j8 n h+2*(n*j3 n (d8 n))+128*(q7 n*(q7 n*q7 n))+512*(n*(n*(d8 n*d8 n))):=by
 unfold q3;dsimp only;have i:1<=q7 n:=by unfold q7;nlinarith
 have r:1<=d8 n:=by unfold d8;omega
 generalize q7 n=K at i ⊢;generalize d8 n=L at r ⊢;generalize j3 n L=S;have w:n*S+S<=2*(n*S):=(by nlinarith);have d:60*K*K+28*K+13<=128*(K*K):=(by nlinarith);have v:K*(60*K*K+28*K+13)<=128*(K*(K*K)):=by have:=Cr K d;linarith
 have u:15*L*L+15*L*L+15*L*L<=45*(n*(n*(L*L))):=by have g:1<=n*n:=Cs f f;have:=Y5 (L*L) g;linarith
 have b:48*L+L*(28*(L+1)+13)+4+12*L+4*L<=150*(L*L):=(by nlinarith);have y:n*(48*L+L*(28*(L+1)+13)+4+12*L)+n*(4*L)<=150*(n*(n*(L*L))):=by have j:=Cr n b;have s:n*(L*L)<=n*(n*(L*L)):=Cr n (Ks _ f);linarith
 have e:3*(15*L*L)+12*L+48*L+L*(28*(L+1)+13)+4+4*L<=200*(L*L):=(by nlinarith);have x:n*(n*(3*(15*L*L)+12*L+48*L+L*(28*(L+1)+13)+4))+n*(n*(4*L))<=200*(n*(n*(L*L))):=by have k:=Cr n (Cr n e);linarith
 linarith
lemma W7 (n k:Nat)(f:1<=n)(d:1<=k):s4 n k<=16*(n*(n*k)):=by unfold s4;have b:n*(k*11+k)+n+1<=16*(n*k):=(by nlinarith);have e:=Cr n b;linarith
lemma W8 (n m k M:Nat)(f:1<=m)(e:1<=k)(g:m+k+2<=M):k9 n m k<=64*(n*(M*(M*M))):=by unfold k9;have b:11*(m+2)+m*(24*(m+3)+2+k*8)<=64*(M*M):=(by nlinarith);have d:M*M<=M*(M*M):=Ks (M*M) (by omega);have h:=Cr n (Fr b (Cr 64 d));linarith
lemma X3 (w n l m k:Nat)(e:1<=w)(h:1<=n)(d:1<=l):w*(n*7)+w*(4*l)+n*1+m*(k*4)<=16*(w*(n*l))+4*(m*k):=by
 have f:n*7<=7*(n*l):=by have:=Mc n d;linarith
 have g:4*l<=4*(n*l):=by have:=Ks l h;linarith
 have j:n*1<=w*(n*l):=by have a:=Mc n d;have b:=Ks (n*l) e;linarith
 have i:=Cr w (Ko f g);linarith
lemma X2 (m b:Nat)(e:1<=b):m*(12*(b+1))<=32*(m*b):=by have d:12*(b+1)<=32*b:=(by omega);have f:=Cr m d;linarith
lemma O1 {k m r:Nat}(hr:0<r)(r8:r<=k)(r7:o0 (r-1)<=m):(1+clog 2 k)*y9 k m r ((4*m^2)*(4*m^2)+2)<=(k+m+2)^100:=by
 rcases G0 hr r8 r7 with ⟨r1,e5,s2,S,_⟩;set M:=k+m+2;set N:=2*m^2;set W:=4*m^2;set e:=W*W+2;set h:=c4 m r;set K:=q7 N;set L:=d8 N;have d:2<=M:=(by omega);have b:1<=M:=(by omega);have z:1<=N:=by dsimp[N];nlinarith
 have k1:1<=W:=by dsimp[W];nlinarith
 have B:1<=e:=by dsimp[e];omega
 have l6:1<=h:=by dsimp[h,c4];omega
 have u0:1<=K:=by dsimp[K,q7];nlinarith
 have e1:1<=L:=by dsimp[L,d8];omega
 have k2:K<=8192*(N*N):=by dsimp[K,q7];rw[Fz];exact Y5 _ (by omega)
 have e7:y2 N<=16384*((N*N)*(N*N)):=X1 N z;have w0:m5 e<=256*(e*e):=V2 e B;have h8:m3 e<=128*e:=V0 e B;have Q:o5 W e<=8*e+W*(2*m5 e+m3 e+4*e):=by unfold o5;omega
 have D:m1 W k e<=32*(W*e)+8*k:=W2 W k e k1 B;have H:p4 W k e<=W*(4*(W*16+j6 W k e)):=V9 W k e;have w3:q5 r<=32*M:=by unfold q5;dsimp[M];omega
 have I:f4 m r<=3^r*(64*h)+32*(M*h):=W0 m r M (by dsimp[M];omega);have h9:g2 k m r<=3^r*(f4 m r+64*h+128*k)+16*(3^r*h)+64*(h*h):=X0 k m r;have w1:j3 N L<=32*(N*(L*L)):=W4 N L z e1;have h4:j8 N (W+N)<=64*(N*(N*L))+(W+N)*(j3 N L+128*(N*L)):=V8 N (W+N) z;have v0:q3 N (W+N)<=j8 N (W+N)+2*(N*j3 N L)+128*(K*(K*K))+512*(N*(N*(L*L))):=W6 N (W+N) z;have w2:s4 N k<=16*(N*(N*k)):=W7 N k z e5;have w4:k9 N m k<=64*(N*(M*(M*M))):=W8 N m k M r1 e5 (by dsimp[M];omega);have V:W*(N*7)+W*(4*L)+N*1+m*(k*4)<=16*(W*(N*L))+4*(m*k):=X3 W N L m k k1 z e1;have P:m*(12*(h+1))<=32*(m*h):=X2 m h l6;have C:2<=M^1:=n7 d (by norm_num);have h0:4<=M^2:=n7 d (by norm_num);have h7:8<=M^3:=n7 d (by norm_num);have e2:11<=M^4:=n7 d (by norm_num);have n:16<=M^4:=n7 d (by norm_num);have w:32<=M^5:=n7 d (by norm_num);have y:64<=M^6:=n7 d (by norm_num);have v:128<=M^7:=n7 d (by norm_num);have v1:256<=M^8:=n7 d (by norm_num);have h6:512<=M^9:=n7 d (by norm_num);have Y:8192<=M^13:=n7 d (by norm_num);have A:16384<=M^14:=n7 d (by norm_num);have j:M<=M^1:=(by rw[Gi]);have u:k<=M^1:=by rw[Gi];omega
 have e8:m<=M^1:=by rw[Gi];omega
 have v2:r+1<=M^1:=by rw[Gi];omega
 have h5:m^2<=M^2:=Z7 (by omega) 2;have R:3^r<=M^6:=c5 b (Fr S (a6 n h5)) (by decide);have f:N<=M^3:=c5 b (a6 C h5) (by decide);have g:W<=M^4:=c5 b (a6 h0 h5) (by decide);have l0:W+N<=M^5:=c5 b (d2 d g f) (by decide);have s:e<=M^9:=c5 b (d2 d (a6 g g) C) (by decide);have i:h<=M^4:=by
  have X:h<=8*M:=by dsimp[h,c4,M];omega
  exact c5 b (Fr X (a6 h7 j)) (by decide)
 have w5:N*N<=M^6:=c5 b (a6 f f) (by decide);have U:K<=M^19:=c5 b (Fr k2 (a6 Y w5)) (by decide);have x:L<=M^20:=c5 b (show 2*K<=_ from a6 C U) (by decide);have l8:y2 N<=M^26:=c5 b (Fr e7 (a6 A (a6 w5 w5))) (by decide);have r3:m5 e<=M^26:=c5 b (Fr w0 (a6 v1 (a6 s s))) (by decide);have r5:m3 e<=M^16:=c5 b (Fr h8 (a6 v s)) (by decide);have l5:o5 W e<=M^34:=by have E:2*m5 e<=M^27:=c5 b (a6 C r3) (by decide);have hb:m3 e+4*e<=M^17:=c5 b (d2 d r5 (a6 h0 s)) (by decide);have T:2*m5 e+m3 e+4*e<=M^28:=Fr (by omega) (c5 b (d2 d E hb) (by decide));exact c5 b (Fr Q (d2 d (a6 h7 s) (a6 g T))) (by decide)
 have r2:z6 W e<=M^38:=c5 b (a6 g l5) (by decide);have e6:m1 W k e<=M^20:=c5 b (Fr D (d2 d (a6 w (a6 g s)) (a6 h7 u))) (by decide);have e4:j6 W k e<=M^39:=c5 b (d2 d r2 (a6 g e6)) (by decide);have l3:p4 W k e<=M^46:=by have h2:W*16+j6 W k e<=M^40:=c5 b (d2 d (a6 g n) e4) (by decide);exact c5 b (Fr H (a6 g (a6 h0 h2))) (by decide)
 have e9:t7 W k r e<=M^47:=c5 b (a6 v2 l3) (by decide);have e0:C4 W k r e k<=M^49:=c5 b (d2 d e4 (a6 u e9)) (by decide);have s1:o6 k r<=M^7:=c5 b (a6 u (Fr w3 (a6 w j))) (by decide);have s0:n2 k m r e k<=M^51:=by have X:N*u6 k<=M^8:=c5 b (a6 f (Fr (by unfold u6;omega:u6 k<=16*k) (a6 n u))) (by decide);have h2:W*(3^r*o6 k r)<=M^17:=c5 b (a6 g (a6 R s1)) (by decide);unfold n2;exact c5 b (d2 d (d2 d X e0) h2) (by decide)
 have l2:f4 m r<=M^17:=c5 b (Fr I (d2 d (a6 R (a6 y i)) (a6 w (a6 j i)))) (by decide);have l1:g2 k m r<=M^26:=by have E:f4 m r+64*h+128*k<=M^19:=c5 b (d2 d (d2 d l2 (a6 y i)) (a6 v u)) (by decide);have hb:16*(3^r*h)+64*(h*h)<=M^15:=c5 b (d2 d (a6 n (a6 R i)) (a6 y (a6 i i))) (by decide);have h2:3^r*(f4 m r+64*h+128*k)+(16*(3^r*h)+64*(h*h))<=M^26:=c5 b (d2 d (a6 R E) hb) (by decide);exact Fr h9 (by rw[Dg];exact h2)
 have l7:j3 N L<=M^48:=c5 b (Fr w1 (a6 w (a6 f (a6 x x)))) (by decide);have e3:j8 N (W+N)<=M^55:=by have E:64*(N*(N*L))<=M^32:=c5 b (a6 y (a6 f (a6 f x))) (by decide);have hb:j3 N L+128*(N*L)<=M^49:=c5 b (d2 d l7 (a6 v (a6 f x))) (by decide);exact c5 b (Fr h4 (d2 d E (a6 l0 hb))) (by decide)
 have m0:q3 N (W+N)<=M^66:=by have E:j8 N (W+N)+2*(N*j3 N L)<=M^56:=c5 b (d2 d e3 (a6 C (a6 f l7))) (by decide);have hb:128*(K*(K*K))<=M^64:=c5 b (a6 v (a6 U (a6 U U))) (by decide);have hc:512*(N*(N*(L*L)))<=M^55:=c5 b (a6 h6 (a6 f (a6 f (a6 x x)))) (by decide);exact c5 b (Fr v0 (d2 d (d2 d E hb) hc)) (by decide)
 have r0:x1 N (W+N)<=M^93:=by have X:N*(11*L)<=M^27:=c5 b (a6 f (a6 e2 x)) (by decide);unfold x1;exact c5 b (d2 d (a6 l8 m0) X) (by decide)
 have r4:m8 k m r<=M^95:=by
  have X:s4 N k<=M^11:=c5 b (Fr w2 (a6 n (a6 f (a6 f u)))) (by decide);have h2:k9 N m k<=M^12:=c5 b (Fr w4 (a6 y (a6 f (a6 j (a6 j j))))) (by decide);have h3:W*g2 k m r+W*(N*7)+W*(4*L)+N*1+m*(k*4)<=M^33:=by have E:W*g2 k m r<=M^30:=c5 b (a6 g l1) (by decide);have hb:W*(N*7)+W*(4*L)+N*1+m*(k*4)<=M^32:=c5 b (Fr V (d2 d (a6 n (a6 g (a6 f x))) (a6 h0 (a6 e8 u)))) (by decide);have t0:=c5 b (d2 d E hb) (by decide:max 30 32+1<=33);linarith
  have l4:m8 k m r<=(s4 N k+k9 N m k)+(W*g2 k m r+W*(N*7)+W*(4*L)+N*1+m*(k*4))+x1 N (W+N):=by unfold m8;dsimp[N,W,L];omega
  exact c5 b (Fr l4 (d2 d (d2 d (d2 d X h2) h3) r0)) (by decide)
 have l9:x2 k m r<=M^28:=by have X:m*(12*(h+1))<=M^10:=c5 b (Fr P (a6 w (a6 e8 i))) (by decide);unfold x2;exact c5 b (a6 u (d2 d l1 X)) (by decide)
 have r9:y9 k m r e<=M^98:=by unfold y9;exact c5 b (d2 d (a6 u (d2 d s0 r4)) l9) (by decide)
 have r6:1+clog 2 k<=M^1:=by have:=P8 k;rw[Gi];omega
 exact c5 b (a6 r6 r9) (by decide)
lemma T3 (k m r p:Nat)(hr:0<r)(qf:r<=k)(wp:o0 (r-1)<=m)(qt:r=k\/m<o0 r)(h6:p.Prime)(u2:2^((4*m^2)*(4*m^2))<p)(wq:p<=2*2^((4*m^2)*(4*m^2))):
 let R:=1+clog 2 k;let cap:F R->Nat:=λt=>d1 k t.val*(4*m^2)*3^r;let slots:=∑t:F R,cap t;let N_in:=slots*(m+1)+2
 let Lp:=(4*m^2)*(4*m^2)+2
 ∃(gs:G Z)
  (askW:(t:F R)->F (cap t)->F k->G Nat)
  (UW:(t:F R)->F (d1 k t.val)->F m->F k->G Nat),
  d4 N_in gs/\gs.length<=R*y9 k m r Lp/\
  (∀t a i,a5 N_in gs 2 (askW t a i))/\
  (∀t b j i,a5 N_in gs 2 (UW t b j i))/\
  (∀(x:G J),x.length=N_in->x.getD (slots*(m+1)) false=false->x.getD (slots*(m+1)+1) false=true->(∀t a,(univ.filter (λi:F k=>a3 ((askW t a i).map (o gs x))≠3)).card<=r)/\(∀t b j i,a3 ((UW t b j i).map (o gs x))<3))/\
  (∀(A:F k->F m->F 3) (h:(t:F R)->F (cap t)->F (2^m+1)),(∀t a,(h t a).val=(univ.filter (λs:F m->J=>∀i,a3 ((askW t a i).map (o gs (c7 t.val h)))=3\/a3 ((askW t a i).map (o gs (c7 t.val h)))=(∑j:F m,if s j then A i j else -A i j).val)).card)->∀(t:Nat) (ht:t<R),∃U:F (d1 k t)->F m->F k->F 3,(∀b,∃(π:Perm (F m)) (keep:F m->J),∀j i,U b j i=if i∈i5 k t b.val then (if keep j then A i (π j) else -A i (π j)) else 0)/\(∀u,t<u->∀b j i,
   a3 ((UW ⟨t,ht⟩ b j i).map (o gs (c7 u h)))=(U b j i).val)):=by
 rcases G0 hr qf wp with ⟨z0,wv,_,_,wo⟩;let R:=1+clog 2 k;let cap:F R->Nat:=λt=>d1 k t.val*(4*m^2)*3^r;let slots:=∑t:F R,cap t;let N_in:=slots*(m+1)+2;let Y:=slots*(m+1);let w1:=slots*(m+1)+1;let Lp:=(4*m^2)*(4*m^2)+2;have y:0<4*m^2:=(by nlinarith);have D:0<3^r:=(by positivity);have j0:0<p:=h6.pos;have qi:p<2^Lp:=by
  have:2*2^((4*m^2)*(4*m^2))<2^Lp:=by dsimp[Lp];rw[Gm];have:0<2^((4*m^2)*(4*m^2)):=(by positivity);omega
  omega
 have wd:1<=Lp:=by dsimp[Lp];omega
 have e6:∀(t0:Nat) (hc:t0<=R),∃(gs:G Z) (askW:∀t:F R,t.val<t0->F (cap t)->F k->G Nat) (UW:∀t:F R,t.val<t0->F (d1 k t.val)->F m->F k->G Nat),d4 N_in gs/\gs.length<=t0*y9 k m r Lp/\(∀t ht a i,a5 N_in gs 2 (askW t ht a i))/\(∀t ht b j i,a5 N_in gs 2 (UW t ht b j i))/\(∀(x:G J),x.length=N_in->x.getD Y false=false->x.getD w1 false=true->(∀t ht a,(univ.filter (λi:F k=>a3 ((askW t ht a i).map (o gs x))≠3)).card<=r)/\(∀t ht b j i,a3 ((UW t ht b j i).map (o gs x))<3))/\(∀(A:F k->F m->F 3) (h:(t:F R)->F (cap t)->F (2^m+1)),(∀t ht a,(h t a).val=(univ.filter (λs:F m->J=>∀i,a3 ((askW t ht a i).map (o gs (c7 t.val h)))=3\/a3 ((askW t ht a i).map (o gs (c7 t.val h)))=(∑j:F m,if s j then A i j else -A i j).val)).card)->∀(t:Nat) (ht:t<t0),∃U:F (d1 k t)->F m->F k->F 3,(∀b,∃(π:Perm (F m)) (keep:F m->J),∀j i,U b j i=if i∈i5 k t b.val then (if keep j then A i (π j) else -A i (π j)) else 0)/\(∀u,t<u->∀b j i,a3 ((UW ⟨t,Ft ht hc⟩ ht b j i).map (o gs (c7 u h)))=(U b j i).val)):=by
  intro t0
  induction t0 with
  | zero=>
   intro _;refine ⟨[],λ_ h=>Hh h (Dj _),λ_ h=>Hh h (Dj _),
    P7 N_in,by simp,λ_ h=>Hh h (Dj _),
    λ_ h=>Hh h (Dj _),λ_ _ _ _=>⟨λ_ h=>Hh h (Dj _),λ_ h=>Hh h (Dj _)⟩,λ_ _ _ _ h=>Hh h (Dj _)⟩
  | succ t0 ih=>
   intro hc;cases t0 with
   | zero=>
    have wn:0<R:=(by omega);let n:F R:=⟨0,wn⟩;have hi:d1 k 0=k:=R5 k;let w3:F (d1 k 0)->F k:=λb=>⟨b.val,Ds b.isLt hi⟩;let d0:F k->F (d1 k 0):=λb=>⟨b.val,by rw[hi];exact b.isLt⟩
    let h7:F k->F (3^r)->G Nat:=λb e=>
     p1 k m r n (v6 (d0 b) ⟨0,y⟩ e)
    have s2:∀b e,a5 N_in [] (m+1) (h7 b e):=λb e=>
     ⟨by simp[h7,p1],λw hw=>by
      have:=(j7 (k:=k) (m:=m) (r:=r) 0 (λ_ _=>0)).2.2.2.1 n _ w hw;dsimp[N_in,slots,cap,R];omega⟩
    rcases K9 N_in k m r Y w1 hr [] (P7 N_in)
     (by dsimp[Y,N_in];omega) (by dsimp[w1,N_in];omega) h7 s2 with
     ⟨H,wk,e1,l1,qh,c0,f1⟩
    let h3:F (cap n)->F k->G Nat:=λa i=>
     let b:=w3 (T9 y D a);let c:=V4 y a
     let e:=T8 D a
     if c.val=0 then b3 Y w1 2 (c3 r (s9 b) e.val i).val
     else b3 Y w1 2 3
    have h8:Y<N_in+H.length:=by dsimp[Y,N_in];omega
    have v1:w1<N_in+H.length:=by dsimp[w1,N_in];omega
    have r4:∀a i,a5 N_in H 2 (h3 a i):=λa i=>by
     dsimp[h3];split_ifs <;>
      exact ⟨(b6 N_in H h8 v1 2 _).1,(b6 N_in H h8 v1 2 _).2.1⟩
    refine ⟨H,
     λt ht=>by have w2:t=n:=Ag (by dsimp[n];omega);exact w2▸h3,
     λt ht=>by have w2:t=n:=Ag (by dsimp[n];omega);exact w2▸(λb=>wk (w3 b)),
     e1.1,by simp only[Gb,List.length_nil,Da] at l1 ⊢;unfold y9;omega,
     λt ht a i=>by have w2:t=n:=Ag (by dsimp[n];omega);subst w2;exact r4 a i,
     λt ht b j i=>by have w2:t=n:=Ag (by dsimp[n];omega);subst w2;exact qh (w3 b) j i,
     λx hx Q V=>?_,
     λA h e2 t ht=>?_⟩
    {
 have hd:o H x Y=false:=(by rw[i3 N_in H x hx (by dsimp[Y,N_in];omega),Q]);have hg:o H x w1=true:=(by rw[i3 N_in H x hx (by dsimp[w1,N_in];omega),V]);refine ⟨λt ht a=>?_,λt ht b j i=>?_⟩
 {
 have w2:t=n:=Ag (by dsimp[n];omega);subst w2;dsimp only[h3];by_cases wg:(V4 y a).val=0
 {
 simp only[wg,↓reduceIte];have S:univ.filter (λi:F k=>a3 ((b3 Y w1 2 (c3 r (s9 (w3 (T9 y D a))) (T8 D a).val i).val).map (o H x))≠3)=univ.filter (λi:F k=>c3 r (s9 (w3 (T9 y D a))) (T8 D a).val i≠3):=by
  ext i;simp only[X4,X5,Fn,(b6 N_in H h8 v1 2 _).2.2 x hd hg,
   show (2:Nat)^2=4 by decide,X8 (c3 r _ _ i).isLt,Fq,Fc];rfl
 rw[S];exact D2 r _ _}
 {
 simp only[wg,↓reduceIte];have S:univ.filter (λi:F k=>a3 ((b3 Y w1 2 3).map (o H x))≠3)=∅:=by ext i;simp[(b6 N_in H h8 v1 2 3).2.2 x hd hg]
 rw[S];simp}}
 {have w2:t=n:=Ag (by dsimp[n];omega);subst w2;exact c0 x hx (by rw[i3 N_in [] x hx (by dsimp[Y,N_in];omega),Q]) (w3 b) j i}}
    {
 have s0:t=0:=(by omega);subst s0;refine ⟨λb j i=>if i=w3 b/\j.val<(univ.filter (λj':F m=>A (w3 b) j'≠0)).card then (1:F 3) else 0,λb=>V6 A (w3 b),λu hu b j i=>?_⟩
 have f2:=j7 (k:=k) (m:=m) (r:=r) 0 h;have l2:=j7 (k:=k) (m:=m) (r:=r) u h;have qs:o H (c7 0 h) Y=false:=(by rw[i3 N_in H _ f2.1 (by dsimp[Y,N_in];omega),f2.2.1]);have ql:o H (c7 0 h) w1=true:=(by rw[i3 N_in H _ f2.1 (by dsimp[w1,N_in];omega),f2.2.2.1]);have wa:o [] (c7 u h) Y=false:=(by rw[i3 N_in [] _ l2.1 (by dsimp[Y,N_in];omega),l2.2.1]);have qv:o [] (c7 u h) w1=true:=(by rw[i3 N_in [] _ l2.1 (by dsimp[w1,N_in];omega),l2.2.2.1]);have e7:∀(b':F k) (e:F (3^r)),a3 ((h7 b' e).map (o [] (c7 u h)))=(univ.filter (λs:F m->J=>∀i,c3 r (s9 b') e.val i=3\/(c3 r (s9 b') e.val i).val=(∑j:F m,if s j then A i j else -A i j).val)).card:=by
  intro b' e;set a0:=v6 (d0 b') ⟨0,y⟩ e;have a1:(h7 b' e).map (o [] (c7 u h))=(p1 k m r n a0).map (λw=>(c7 u h).getD w false):=by apply Y0;intro w hw;exact i3 N_in [] _ l2.1 (Hj (l2.2.2.2.1 n a0 w hw) (by dsimp[N_in,slots,cap,R];omega))
  rw[a1,l2.2.2.2.2 n a0 hu,e2 n (by dsimp[n];omega) a0];congr 1;ext s;simp only[X4,X5,Fn]
  refine He (λi'=>?_)
  have w4:=U8 y D (d0 b') ⟨0,y⟩ e;have qd:a3 ((h3 a0 i').map (o H (c7 0 h)))=(c3 r (s9 b') e.val i').val:=by
   dsimp only[h3];rw[w4.2.1,w4.1,w4.2.2];have r3:w3 (d0 b')=b':=Ag rfl;rw[r3];simp only[↓reduceIte];rw[(b6 N_in H h8 v1 2 _).2.2 _ qs ql,
    show (2:Nat)^2=4 by decide,X8 (c3 r _ _ _).isLt]
  rw[qd];simp[Fc]
 exact f1 (c7 u h) A l2.1 wa qv e7 (w3 b) j i}
   | succ d=>
    have z2:d+1<R:=(by omega);let B:F R:=⟨d,by omega⟩;let f:F R:=⟨d+1,z2⟩;rcases ih (by omega) with ⟨X,I,r7,ha,wi,T,h0,N,e4⟩;let qj:=λt (ht:t.val<d+1)=>I t ht;let E:F (d1 k d)->F m->F k->G Nat:=r7 B (by dsimp[B];omega);have g:∀b j i,a5 N_in X 2 (E b j i):=λb j i=>h0 B (by dsimp[B];omega) b j i;let L:=n2 k m r Lp k+m8 k m r;rcases c8 (M:=d1 k (d+1))
     (α:=(F (4*m^2)->F (3^r)->F k->G Nat) × (F m->F k->G Nat))
     N_in L
     (λl8 b P=>
      (∀c e i,a5 N_in l8 2 (P.1 c e i))/\(∀j i,a5 N_in l8 2 (P.2 j i))/\(∀x:G J,x.length=N_in->x.getD Y false=false->x.getD w1 false=true->(∀c e,(univ.filter (λi:F k=>a3 ((P.1 c e i).map (o l8 x))≠3)).card<=r)/\(∀j i,a3 ((P.2 j i).map (o l8 x))<3))/\(∀(A:F k->F m->F 3) (h:(t:F R)->F (cap t)->F (2^m+1)) (U:F (d1 k d)->F m->F k->F 3),(∀b',∃(π:Perm (F m)) (keep:F m->J),∀j i,U b' j i=if i∈i5 k d b'.val then (if keep j then A i (π j) else -A i (π j)) else 0)->(∀u,d<u->∀b' j i,a3 ((E b' j i).map (o X (c7 u h)))=(U b' j i).val)->(∀c e,(h f (v6 b c e)).val=(univ.filter (λs:F m->J=>∀i,a3 ((P.1 c e i).map (o l8 (c7 (d+1) h)))=3\/a3 ((P.1 c e i).map (o l8 (c7 (d+1) h)))=(∑j:F m,if s j then A i j else -A i j).val)).card)->∃v2:F m->F k->F 3,(∃(π:Perm (F m)) (keep:F m->J),∀j i,v2 j i=if i∈i5 k (d+1) b.val then (if keep j then A i (π j) else -A i (π j)) else 0)/\(∀u,d+1<u->∀j i,a3 ((P.2 j i).map (o l8 (c7 u h)))=(v2 j i).val)))
     (λ{v gsB} b P he ⟨r6,b0,hh,qn⟩=>
      ⟨λc e i=>(r6 c e i).m he,λj i=>(b0 j i).m he,λx hx Q V=>
       ⟨λc e=>by
        have S:univ.filter (λi:F k=>a3 ((P.1 c e i).map (o gsB x))≠3)=univ.filter (λi:F k=>a3 ((P.1 c e i).map (o v x))≠3):=by congr 1;funext i;rw[a4 he hx (r6 c e i).2]
        rw[S];exact (hh x hx Q V).1 c e,
        λj i=>by rw[a4 he hx (b0 j i).2];exact (hh x hx Q V).2 j i⟩,
       λA h U l4 W l5=>by
        have qc:∀c e,(h f (v6 b c e)).val=(univ.filter (λs:F m->J=>∀i,a3 ((P.1 c e i).map (o v (c7 (d+1) h)))=3\/a3 ((P.1 c e i).map (o v (c7 (d+1) h)))=(∑j:F m,if s j then A i j else -A i j).val)).card:=λc e=>by
         rw[l5 c e];congr 1;ext s;simp only[X4,X5,Fn]
         refine He (λi=>?_)
         rw[a4 he (j7 (d+1) h).1 (r6 c e i).2]
        rcases qn A h U l4 W qc with ⟨v2,qr,qk⟩;exact ⟨v2,qr,λu hu j i=>by
         rw[a4 he (j7 u h).1 (b0 j i).2,qk u hu j i]⟩⟩)
     X ha
     (λv b v0=>by
      have wf:2*b.val<d1 k d:=A4 b.isLt;have r1:Y<N_in+v.length:=by dsimp[Y,N_in];omega
      have m0:w1<N_in+v.length:=by dsimp[w1,N_in];omega
      by_cases wr:2*b.val+1<d1 k d
      {
 let b1:F (d1 k d):=⟨2*b.val,wf⟩;let b2:F (d1 k d):=⟨2*b.val+1,wr⟩;let B1:=i5 k d (2*b.val);let B2:=i5 k d (2*b.val+1);let z:=C0 k (d+1) b.val;rcases N8 N_in k m r Lp p Y w1 z0 hr j0 qi wd B1 B2 z v v0.1 r1 m0 (E b1) (E b2) (λj i=>(g b1 j i).m v0) (λj i=>(g b2 j i).m v0) with
  ⟨e0,hk,wb,e8,qm,eM,lM,u0,i1,h5,hz,c1,l0⟩
 let w5:F (4*m^2)->F (3^r)->G Nat:=λc e=>
  p1 k m r f (v6 b c e)
 have z1:∀c e,a5 N_in e0 (m+1) (w5 c e):=λc e=>
  ⟨by simp[w5,p1],λw hw=>by
   have:=(j7 (k:=k) (m:=m) (r:=r) 0 (λ_ _=>0)).2.2.2.1 f _ w hw;dsimp[N_in,slots,cap,R];omega⟩
 rcases J8 N_in k m r Lp p Y w1 z0 wo e0 eM.1
  (by dsimp[Y,N_in];omega) (by dsimp[w1,N_in];omega)
  hk u0 wb i1 e8 h5 qm hz w5 z1 with
  ⟨qp,qu,eD,lD,j1,y0,r5⟩
 refine ⟨qp,(e8,qu),eM.trans eD,?_,λc e i=>(h5 c e i).m eD,j1,
  λx hx Q V=>?_,λA h U l4 W l5=>?_⟩
 {
 have ws:z.length<=k:=I7 k (d+1) b.val;have wu:n2 k m r Lp z.length<=n2 k m r Lp k:=by unfold n2 C4;dsimp only;have:z.length*t7 (4*m^2) k r Lp<=k*t7 (4*m^2) k r Lp:=Y5 _ ws;omega
 dsimp only[L];omega}
 {
 have hq:o v x Y=false:=(by rw[i3 N_in v x hx (by dsimp[Y,N_in];omega),Q]);have hm:o v x w1=true:=(by rw[i3 N_in v x hx (by dsimp[w1,N_in];omega),V]);refine ⟨λc e=>?_,λj i=>y0 x hx j i⟩
 have S:univ.filter (λi:F k=>a3 ((e8 c e i).map (o qp x))≠3)=univ.filter (λi:F k=>a3 ((e8 c e i).map (o e0 x))≠3):=by congr 1;funext i;rw[a4 eD hx (h5 c e i).2]
 rw[S];exact c1 x hx hq hm c e}
 {
 rcases l4 b1 with ⟨ww,k1,c2⟩;rcases l4 b2 with ⟨wx,k2,we⟩;have r9:Disjoint B1 B2:=T5 k d b.val;have r0:B1∪B2=i5 k (d+1) b.val:=J3 k d b.val;have qw:z.Nodup:=N9 k (d+1) b.val;have l3:∀i,i∈z↔i∈B1∪B2:=λi=>by rw[r0];exact L0 k (d+1) b.val i
 set a2:=s8 z0 B1 B2 (U b1) (U b2);set qe:=J5 p r (q4 z0 B1 B2 (U b1) (U b2)) z ⟨r,Y7 r⟩;set v2:=n6 a2 (q0 (i7 (B1∪B2) A) a2)
 haveI:Fact p.Prime:=⟨h6⟩
 rcases C2 z0 qf qt u2 A B1 B2 r9 z qw l3 (U b1) (U b2)
  ww wx k1 k2 c2 we with ⟨_,_,_,_,u1,i2⟩
 rcases E9 (i7 (B1∪B2) A) a2 (λ_=>f7 _) _ u1 i2 with
  ⟨π,keep,wh⟩
 refine ⟨v2,⟨π,keep,λj i=>by
  dsimp only[v2];rw[wh j i];dsimp[i7];rw[r0];split_ifs <;> simp⟩,λu hu=>?_⟩
 have h4:=j7 (k:=k) (m:=m) (r:=r) (d+1) h;have C:=j7 (k:=k) (m:=m) (r:=r) u h;have hs:o v (c7 (d+1) h) Y=false:=(by rw[i3 N_in v _ h4.1 (by dsimp[Y,N_in];omega),h4.2.1]);have hn:o v (c7 (d+1) h) w1=true:=(by rw[i3 N_in v _ h4.1 (by dsimp[w1,N_in];omega),h4.2.2.1]);have qb:=l0 (c7 (d+1) h) (U b1) (U b2) h4.1 hs hn
  (λj i=>by rw[a4 v0 h4.1 (g b1 j i).2,W (d+1) (by omega) b1 j i])
  (λj i=>by rw[a4 v0 h4.1 (g b2 j i).2,W (d+1) (by omega) b2 j i])
 have qa:o v (c7 u h) Y=false:=(by rw[i3 N_in v _ C.1 (by dsimp[Y,N_in];omega),C.2.1]);have hp:o v (c7 u h) w1=true:=(by rw[i3 N_in v _ C.1 (by dsimp[w1,N_in];omega),C.2.2.1]);have e5:=l0 (c7 u h) (U b1) (U b2) C.1 qa hp
  (λj i=>by rw[a4 v0 C.1 (g b1 j i).2,W u (by omega) b1 j i])
  (λj i=>by rw[a4 v0 C.1 (g b2 j i).2,W u (by omega) b2 j i])
 have qg:o e0 (c7 u h) Y=false:=(by rw[i3 N_in e0 _ C.1 (by dsimp[Y,N_in];omega),C.2.1]);have ho:o e0 (c7 u h) w1=true:=(by rw[i3 N_in e0 _ C.1 (by dsimp[w1,N_in];omega),C.2.2.1]);have e7:∀c e,a3 ((w5 c e).map (o e0 (c7 u h)))=(univ.filter (λs:F m->J=>∀i,c3 r (qe.t c).1 e.val i=3\/(c3 r (qe.t c).1 e.val i).val=(∑j:F m,if s j then A i j else -A i j).val)).card:=by
  intro c e;have a1:(w5 c e).map (o e0 (c7 u h))=(p1 k m r f (v6 b c e)).map (λw=>(c7 u h).getD w false):=by apply Y0;intro w hw;exact i3 N_in e0 _ C.1 (Hj (C.2.2.2.1 f _ w hw) (by dsimp[N_in,slots,cap,R];omega))
  rw[a1,C.2.2.2.2 f (v6 b c e) hu,l5 c e];congr 1;ext s;simp only[X4,X5,Fn]
  refine He (λi'=>?_)
  rw[a4 eD h4.1 (h5 c e i').2,qb.2.2.1 c e i'];dsimp only[qe];simp[Fc]
 exact (r5 (c7 u h) A B1 B2 z (U b1) (U b2) ww wx k1 k2
  C.1 qg ho qf qt h6 u2 r9 qw l3 c2 we
  e5.1 e5.2.1 e5.2.2.1 e5.2.2.2 e7).1}}
      . let b1:F (d1 k d):=⟨2*b.val,wf⟩;refine ⟨v,(λ_ _ _=>b3 Y w1 2 3,E b1),a9.refl v0.1,by omega,
         λ_ _ _=>⟨(b6 N_in v r1 m0 2 3).1,(b6 N_in v r1 m0 2 3).2.1⟩,
         λj i=>(g b1 j i).m v0,
         λx hx Q V=>?_,λA h U l4 W _=>?_⟩
        {
 have hq:o v x Y=false:=(by rw[i3 N_in v x hx (by dsimp[Y,N_in];omega),Q]);have hm:o v x w1=true:=(by rw[i3 N_in v x hx (by dsimp[w1,N_in];omega),V]);refine ⟨λ_ _=>?_,λj i=>by
  rw[a4 v0 hx (g b1 j i).2];exact (N x hx Q V).2 B (by dsimp[B];omega) b1 j i⟩
 have S:univ.filter (λi:F k=>a3 ((b3 Y w1 2 3).map (o v x))≠3)=∅:=by ext i;simp[(b6 N_in v r1 m0 2 3).2.2 x hq hm]
 rw[S];simp}
        . have hl:i5 k d (2*b.val+1)=∅:=K6 (by omega);have qq:i5 k (d+1) b.val=i5 k d (2*b.val):=(by rw[<-J3,hl,Finset.union_empty]);rcases l4 b1 with ⟨ww,k1,c2⟩;exact ⟨U b1,⟨ww,k1,λj i=>by rw[qq];exact c2 j i⟩,
           λu hu j i=>by rw[a4 v0 (j7 u h).1 (g b1 j i).2];exact W u (by omega) b1 j i⟩) with
     ⟨l6,h2,h9,wt,e9⟩
    let l9:F (cap f)->F k->G Nat:=λa i=>
     (h2 (T9 y D a)).1 (V4 y a) (T8 D a) i
    let qx:F (d1 k (d+1))->F m->F k->G Nat:=λb=>(h2 b).2;refine ⟨l6,λt ht=>if K:t.val<d+1 then I t K
     else (show t=f from Ag (by dsimp[f];omega))▸l9,
     λt ht=>if K:t.val<d+1 then r7 t K
      else (show t=f from Ag (by dsimp[f];omega))▸qx,
     h9.1,?_,
     λt ht a i=>by
      dsimp only;split_ifs with K;{exact (T t K a i).m h9}
      . have l7:t=f:=Ag (by dsimp[f];omega);subst l7;exact (e9 _).1 _ _ i,
     λt ht b j i=>by
      dsimp only;split_ifs with K;{exact (h0 t K b j i).m h9}
      . have l7:t=f:=Ag (by dsimp[f];omega);subst l7;exact (e9 b).2.1 j i,
     λx hx Q V=>⟨λt ht a=>?_,λt ht b j i=>?_⟩,
     λA h e2 t ht=>?_⟩
    {
 have i0:d1 k (d+1)<=k:=T4 k (d+1);have h1:d1 k (d+1)*L<=y9 k m r Lp:=by unfold y9;dsimp[L];have:=Y5 (n2 k m r Lp k+m8 k m r) i0;omega
 rw[Dc];omega}
    {
 dsimp only;split_ifs with K
 {
 have S:univ.filter (λi:F k=>a3 ((I t K a i).map (o l6 x))≠3)=univ.filter (λi:F k=>a3 ((I t K a i).map (o X x))≠3):=by congr 1;funext i;rw[a4 h9 hx (T t K a i).2]
 rw[S];exact (N x hx Q V).1 t K a}
 {have l7:t=f:=Ag (by dsimp[f];omega);subst l7;exact ((e9 _).2.2.1 x hx Q V).1 _ _}}
    {dsimp only;split_ifs with K;{rw[a4 h9 hx (h0 t K b j i).2];exact (N x hx Q V).2 t K b j i};{have l7:t=f:=Ag (by dsimp[f];omega);subst l7;exact ((e9 b).2.2.1 x hx Q V).2 j i}}
    {
 have e3:∀t' (s1:t'.val<d+1) a,(h t' a).val=(univ.filter (λs:F m->J=>∀i,a3 ((I t' s1 a i).map (o X (c7 t'.val h)))=3\/a3 ((I t' s1 a i).map (o X (c7 t'.val h)))=(∑j:F m,if s j then A i j else -A i j).val)).card:=λt' s1 a=>by
  have hf:=e2 t' (by omega) a;simp only[s1,↓reduceDIte] at hf;rw[hf];congr 1;ext s;simp only[X4,X5,Fn]
  refine He (λi=>?_)
  rw[a4 h9 (j7 t'.val h).1 (T t' s1 a i).2]
 by_cases K:t<d+1
 {
 rcases e4 A h e3 t K with ⟨U,l4,wl⟩;refine ⟨U,l4,λu hu b j i=>?_⟩
 simp only[K,↓reduceDIte];rw[a4 h9 (j7 u h).1 (h0 ⟨t,Ft K (by omega)⟩ K b j i).2,
  wl u hu b j i]}
 {
 have hj:t=d+1:=(by omega);subst hj;rcases e4 A h e3 d (by omega) with ⟨UP,qy,qz⟩;have j2:∀b:F (d1 k (d+1)),∃v2:F m->F k->F 3,(∃(π:Perm (F m)) (keep:F m->J),∀j i,v2 j i=if i∈i5 k (d+1) b.val then (if keep j then A i (π j) else -A i (π j)) else 0)/\(∀u,d+1<u->∀j i,a3 (((h2 b).2 j i).map (o l6 (c7 u h)))=(v2 j i).val):=by
  intro b;refine (e9 b).2.2.2 A h UP qy qz (λc e=>?_)
  have hf:=e2 f (by omega) (v6 b c e);have r8:¬ (f.val<d+1):=by dsimp[f];omega
  simp only[r8,↓reduceDIte] at hf;rw[hf];congr 1;ext s;simp only[X4,X5,Fn]
  refine He (λi=>?_)
  have w4:=U8 y D b c e;dsimp only[l9];rw[w4.1,w4.2.1,w4.2.2]
 choose U_all r2 using j2;refine ⟨U_all,λb=>(r2 b).1,λu hu b j i=>?_⟩
 have r8:¬ (d+1<d+1):=(by omega);simp only[r8,↓reduceDIte];exact (r2 b).2 u hu j i}}
 rcases e6 R Hi with ⟨gs,hy,wm,hv,wj,n1,qo,hb,wc⟩;refine ⟨gs,λt=>hy t t.isLt,λt=>wm t t.isLt,hv,wj,λt=>n1 t t.isLt,λt=>qo t t.isLt,λx hx Q V=>⟨λt=>(hb x hx Q V).1 t t.isLt,λt=>(hb x hx Q V).2 t t.isLt⟩,λA h e2 t ht=>wc A h (λt' _ a=>e2 t' a) t ht⟩
end
end PEqualNP.Outside.L_lib_1856_aux
open PEqualNP.Outside.L_lib_1856_aux in
theorem PEqualNP.Outside.L_lib_1856 : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ D : Nat, ∀ (k m r : Nat),
  let price := fun (b : Nat) =>
    if b = 0 then 1 else if b % 2 = 1 then 2^(b-1) else 3*2^(b-2)
  0 < r → r ≤ k → price (r-1) ≤ m → (r = k ∨ m < price r) →
  let Mat := Fin k → Fin m → Fin 3
  let R := 1 + Nat.clog 2 k
  let cap := fun (t : Fin R) => ((k+(2^t.val-1))/2^t.val)*(4*m^2)*3^r
  let Hist := (t : Fin R) → Fin (cap t) → Fin (2^m+1)
  let slots := ∑ t : Fin R, cap t
  let pack := fun (u : Nat) (h : Hist) =>
    (List.ofFn (fun t : Fin R => (List.ofFn (fun a : Fin (cap t) =>
      List.ofFn (fun j : Fin (m+1) => decide (t.val < u) && (h t a).val.testBit j.val))).flatten)).flatten ++ [false,true]
  let has := fun (u : Nat) (f : Hist → Bool) => ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (slots*(m+1)+2) C ∧
    C.output < slots*(m+1)+2+C.size ∧ C.size ≤ (k+m+2)^D ∧
    ∀ h, C.eval (pack u h) = f h
  let raw := fun (A : Mat) (q : Fin k → Fin 4) =>
    (Finset.univ.filter (fun s : Fin m → Bool => ∀ i, q i = 3 ∨
      (q i).val = (∑ j : Fin m, if s j then A i j else -A i j).val)).card
  slots ≤ (3*k+1)*(4*m^2)*3^r ∧
  ∃ (ask : (t : Fin R) → Hist → Fin (cap t) → Fin k → Fin 4) (decode : Hist → Mat),
    (∀ t h a, (Finset.univ.filter (fun i => ask t h a i ≠ 3)).card ≤ r) ∧
    (∀ t a i (l : Fin 2), has t.val (fun h => (ask t h a i).val.testBit l.val)) ∧
    (∀ i j (l : Fin 2), has R (fun h => (decode h i j).val.testBit l.val)) ∧
    ∀ A : Mat, let follows := fun (h : Hist) =>
      ∀ t a, (h t a).val = raw A (ask t h a)
    (∃ h : Hist, follows h) ∧ (∀ h : Hist, follows h →
      ∃ (π : Equiv.Perm (Fin m)) (keep : Fin m → Bool),
        ∀ i j, decode h i j = if keep j then A i (π j) else -A i (π j))
) := by
 refine ⟨100,λk m r hr w1 e9 e8=>?_⟩
 have z:∀b,(@ite Nat (b=0) (Classical.propDecidable _) 1 (@ite Nat (b % 2=1) (Classical.propDecidable _) (2^(b-1)) (3*2^(b-2))))=o0 b:=λb=>by unfold o0;by_cases h0:b=0;{simp[h0]};{by_cases T:b % 2=1 <;> simp[h0,T]}
 have L:o0 (r-1)<=m:=by dsimp only at e9;rwa[<-z (r-1)]
 have w2:r=k\/m<o0 r:=by dsimp only at e8;rwa[<-z r]
 refine ⟨W3 k m r,?_⟩
 rcases G0 hr w1 L with ⟨l0,w5,_,_,_⟩;rcases N0 (4*m^2) with ⟨p,S,h6,h8⟩;rcases T3 k m r p hr w1 L w2 S h6 h8 with
  ⟨K,C,UW,hv,k2,E,h3,Y,v1⟩
 let R:=1+Nat.clog 2 k;let X:Fin R->Nat:=λt=>((k+(2^t.val-1))/2^t.val)*(4*m^2)*3^r;let H:=(t:Fin R)->Fin (X t)->Fin (2^m+1);let e5:=∑t:Fin R,X t;have D:K.length<=(k+m+2)^100:=le_trans k2 (O1 hr w1 L);have B:∀(u:Nat) (h:H),(List.ofFn (λt:Fin R=>(List.ofFn (λa:Fin (X t)=>List.ofFn (λj:Fin (m+1)=>@decide (t.val<u) (Classical.propDecidable _)&&(h t a).val.testBit j.val))).flatten)).flatten++[false,true]=c7 u h:=λu h=>by
  unfold c7;congr 1;congr 1;congr 1;funext t;congr 1;congr 1;funext a;congr 1;funext j
  congr 1;exact congrArg (@decide (t.val<u)) (Subsingleton.elim _ _)
 have g:∀(b:Bool) (x y:Fin 3),@ite (Fin 3) (b=true) (Classical.propDecidable _) x y=if b then x else y:=λb x y=>by cases b <;> simp
 let e:Fin R:=⟨Nat.clog 2 k,by omega⟩;have e0:d1 k e.val=1:=R6 w5;let d:Fin (d1 k e.val):=⟨0,by omega⟩
 let w:(t:Fin R)->H->Fin (X t)->Fin k->Fin 4:=λt h a i=>
  ⟨a3 ((C t a i).map (o K (c7 t.val h))),
   by
    have w4:=k3
     ((C t a i).map (o K (c7 t.val h)))
    rw[List.length_map,(E t a i).1] at w4;exact w4⟩
 let v:H->Fin k->Fin m->Fin 3:=λh i j=>
  ⟨a3 ((UW e d j i).map (o K (c7 R h))),
   by
    have h5:=j7 (k:=k) (m:=m) (r:=r) R h;exact (Y _ h5.1 h5.2.1 h5.2.2.1).2 e d j i⟩
 refine ⟨w,v,?_,?_,?_,?_⟩;{intro t h a;have h9:=j7 (k:=k) (m:=m) (r:=r) t.val h;have e6:=(Y _ h9.1 h9.2.1 h9.2.2.1).1 t a;convert e6 using 1;congr 1;ext i;simp[w,Fin.ext_iff]}
 . intro t a i l;have hl:l.val<(C t a i).length:=by rw[(E t a i).1];exact l.isLt
   let f:=(C t a i)[l.val]'hl;refine ⟨⟨K,f⟩,hv.1,hv.2,(E t a i).2 f (List.getElem_mem hl),D,λh=>?_⟩
   show o K _ f=(w t h a i).val.testBit l.val;dsimp only;rw[B t.val h];have h7:=f6
    (bs:=(C t a i).map (o K (c7 t.val h)))
    (i:=l.val) (by simp[hl])
   simpa[w,f] using h7.symm
 . intro i j l;have hl:l.val<(UW e d j i).length:=by rw[(h3 e d j i).1];exact l.isLt
   let f:=(UW e d j i)[l.val]'hl;refine ⟨⟨K,f⟩,hv.1,hv.2,(h3 e d j i).2 f (List.getElem_mem hl),D,λh=>?_⟩
   show o K _ f=(v h i j).val.testBit l.val;dsimp only;rw[B R h];have h7:=f6
    (bs:=(UW e d j i).map (o K (c7 R h)))
    (i:=l.val) (by simp[hl])
   simpa[v,f] using h7.symm
 . intro A
   let N:=λ(q:Fin k->Fin 4)=>
    (Finset.univ.filter (λs:Fin m->Bool=>∀i,q i=3\/(q i).val=(∑j:Fin m,if s j then A i j else -A i j).val)).card
   have P:∀(q:Fin k->Fin 4) (instF:Fintype (Fin m->Bool)) (instD:DecidablePred (λs:Fin m->Bool=>∀i,q i=3\/(q i).val=(∑j:Fin m,@ite (Fin 3) (s j=true) (Classical.propDecidable _) (A i j) (-A i j)).val)),(@Finset.filter (Fin m->Bool) _ instD (@Finset.univ _ instF)).card=N q:=λq instF instD=>by
    congr 1;ext s;simp only[Finset.mem_filter,Finset.mem_univ,true_and]
    refine forall_congr' (λi=>?_);simp only[g]
   have Q:∀q,N q<2^m+1:=λq=>by have:N q<=(Finset.univ:Finset (Fin m->Bool)).card:=Finset.card_le_card (Finset.filter_subset _ _);simp at this;omega
   constructor
   {
 have e2:∀n ≤ R,∃h:H,∀t:Fin R,t.val<n->∀a,(h t a).val=N (w t h a):=by
  intro n
  induction n with
  | zero=>
   intro _;exact ⟨λ_ _=>0,λ_ ht=>absurd ht (Nat.not_lt_zero _)⟩
  | succ n ih=>
   intro e4;rcases ih (by omega) with ⟨h0,e1⟩;let tN:Fin R:=⟨n,e4⟩
   let T:H:=λt a=>
    if V:t=tN then ⟨N (w t h0 a),Q _⟩ else h0 t a
   have W:∀u ≤ n,c7 u T=c7 u h0:=λu hu=>by
    apply S5;intro t ht;funext a;dsimp[T];have e7:t≠tN:=λh=>by subst h;dsimp[tN] at ht;omega
    simp[e7]
   refine ⟨T,λt ht a=>?_⟩
   have I:c7 t.val T=c7 t.val h0:=W t.val (by omega);have M:w t T a=w t h0 a:=by funext i;apply Fin.ext;dsimp[w];rw[I]
   rw[M];by_cases V:t=tN;{simp[T,V]};{simp only[T,V,↓reduceDIte];exact e1 t (by have:t.val≠n:=λh=>V (Fin.ext h);omega) a}
 rcases e2 R le_rfl with ⟨h,hh⟩;exact ⟨h,λt a=>by dsimp only;exact (hh t t.isLt a).trans (P (w t h a) _ _).symm⟩}
   {
 intro h w3;have h4:∀t a,(h t a).val=(Finset.univ.filter (λs:Fin m->Bool=>∀i,a3 ((C t a i).map (o K (c7 t.val h)))=3\/a3 ((C t a i).map (o K (c7 t.val h)))=(∑j:Fin m,if s j then A i j else -A i j).val)).card:=by
  intro t a;rw[w3 t a];dsimp only;congr 1;ext s;simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  refine forall_congr' (λi=>?_)
  simp only[w,Fin.ext_iff,g];rfl
 rcases v1 A h h4 (Nat.clog 2 k) (by omega) with ⟨U,k1,e3⟩;rcases k1 d with ⟨π,v2,w0⟩;refine ⟨π,v2,λi j=>?_⟩
 apply Fin.ext;have T:=e3 R (by omega) d j i;have h2:=w0 j i;have v0:i∈i5 k (Nat.clog 2 k) 0:=by rw[U6 w5];exact Finset.mem_univ i
 simp only[d,v0,↓reduceIte] at h2;rw[g];simpa[v,e,d,h2] using T}
