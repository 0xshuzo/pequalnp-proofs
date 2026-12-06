import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171443_aux
open Finset
open PEqualNP.UniformTemplate PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def tri (h:ℕ):ℕ:=h*(h - 1)/2
lemma X7 (h:ℕ):tri (h+1)=tri h+h:=by
 unfold tri
 have h1:(h+1)*(h+1 - 1)=h*(h - 1)+h*2:=by
  cases h with
  | zero=>rfl
  | succ k=>simp only [Nat.add_sub_cancel]; ring
 rw [h1,Nat.add_mul_div_right _ _ (by norm_num:0 < 2)]
lemma Yi:Monotone tri :=
 monotone_nat_of_le_succ (fun n=>by rw [X7]; omega)
lemma Xq (u v:ℕ):pairIdx u v=tri (max u v)+min u v:=rfl
lemma Vs (u v:ℕ):pairIdx u v=pairIdx v u:=by
 rw [Xq,Xq,max_comm,min_comm]
lemma Vi {N i j:ℕ} (hij:i < j) (hj:j < N):pairIdx i j < tri N:=by
 rw [Xq,max_eq_right hij.le,min_eq_left hij.le];have h:=Yi (show j+1<=N by omega);rw [X7] at h;omega
def Jf (l:List Bool) (i j:ℕ):Bool :=
 l.getD (pairIdx i j) false
def Vx {N:ℕ} (x:Fin (tri N)->Bool) (i j:ℕ):Bool :=
 Jf (List.ofFn x) i j
lemma Wq {N:ℕ} (x:Fin (tri N)->Bool) (i j:ℕ) :
  Vx x i j=Vx x j i:=by
 simp only [Vx,Jf,Vs]
lemma z9 {N:ℕ} {x z:Fin (tri N)->Bool}
  (h:∀ b,x b=true->z b=true) (i j:ℕ)
  (hx:Vx x i j=true):Vx z i j=true:=by
 simp only [Vx,Jf,List.getD_eq_getElem?_getD] at hx ⊢
 by_cases hlt:pairIdx i j < tri N
 ·
  have hlenx:(List.ofFn x).length=tri N:=List.length_ofFn
  have hlenz:(List.ofFn z).length=tri N:=List.length_ofFn
  rw [List.getElem?_eq_getElem (hlt.trans_eq hlenx.symm)] at hx
  rw [List.getElem?_eq_getElem (hlt.trans_eq hlenz.symm)]
  simp only [Option.getD_some,List.getElem_ofFn] at hx ⊢
  exact h ⟨pairIdx i j,hlt⟩ hx
 ·
  have hlenx:(List.ofFn x).length=tri N:=List.length_ofFn
  rw [List.getElem?_eq_none (by omega)] at hx
  simp at hx
def Xa {N:ℕ} (A:Fin N->Fin N->ℝ):Prop :=
 ∀ i j:Fin N,A i j=A j i
def Vb {N:ℕ} (A:Fin N->Fin N->ℝ) (v:Fin N->ℝ):ℝ :=
 ∑ i:Fin N,∑ j:Fin N,v i*A i j*v j
def Yj {N:ℕ} (A:Fin N->Fin N->ℝ):Prop :=
 Xa A∧∀ v:Fin N->ℝ,0<=Vb A v
lemma y7 {N:ℕ} (A B:Fin N->Fin N->ℝ) (v:Fin N->ℝ) :
  Vb (fun i j=>A i j+B i j) v=Vb A v+Vb B v:=by
 simp only [Vb,mul_add,add_mul,sum_add_distrib]
lemma K5 {N:ℕ} (A B:Fin N->Fin N->ℝ) (v:Fin N->ℝ) :
  Vb (fun i j=>A i j - B i j) v=Vb A v - Vb B v:=by
 simp only [Vb,mul_sub,sub_mul,sum_sub_distrib]
lemma y5 {N:ℕ} (c:ℝ) (A:Fin N->Fin N->ℝ) (v:Fin N->ℝ) :
  Vb (fun i j=>c*A i j) v=c*Vb A v:=by
 simp only [Vb,mul_sum]
 refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
 ring
lemma Zh {N:ℕ} (u v:Fin N->ℝ) :
  Vb (fun i j=>u i*u j) v=(∑ i:Fin N,v i*u i)^2:=by
 simp only [Vb,sq,sum_mul,mul_sum]
 refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
 ring
lemma Ki {N:ℕ} (A:Fin N->Fin N->ℝ) (k:Fin N) :
  Vb A (fun i=>if i=k then (1:ℝ) else 0)=A k k:=by
 simp only [Vb]
 rw [sum_eq_single k]
 ·
  rw [sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro hk; exact (hk (mem_univ k)).elim
 ·
  intro i _ hik
  refine sum_eq_zero fun j _=>?_
  simp [hik]
 · intro hk; exact (hk (mem_univ k)).elim
lemma K6 {N:ℕ} (A:Fin N->Fin N->ℝ) (hS:Xa A) (k l:Fin N) (hkl:k≠l) (t:ℝ) :
  Vb A (fun i=>(if i=k then t else 0)+(if i=l then (1:ℝ) else 0)) =
   t^2*A k k+2*t*A k l+A l l:=by
 have h0:∀ i j:Fin N,
   ((if i=k then t else 0)+(if i=l then (1:ℝ) else 0))*A i j *
   ((if j=k then t else 0)+(if j=l then (1:ℝ) else 0)) =
   (if i=k∧j=k then t^2*A k k else 0) +
   (if i=k∧j=l then t*A k l else 0) +
   (if i=l∧j=k then t*A l k else 0) +
   (if i=l∧j=l then A l l else 0):=by
  intro i j
  by_cases hik:i=k<;>by_cases hil:i=l <;>
  by_cases hjk:j=k<;>by_cases hjl:j=l
  all_goals subst_vars; try exact (hkl rfl).elim
  all_goals simp_all; try ring
 simp only [Vb,h0,sum_add_distrib]
 have s1:(∑ i:Fin N,∑ j:Fin N,if i=k∧j=k then t^2*A k k else 0)=t^2*A k k:=by
  rw [sum_eq_single k]
  ·
   rw [sum_eq_single k]
   · simp
   · intro j _ hj; simp [hj]
   · intro h; exact (h (mem_univ k)).elim
  · intro i _ hi; exact sum_eq_zero fun j _=>by simp [hi]
  · intro hk; exact (hk (mem_univ k)).elim
 have s2:(∑ i:Fin N,∑ j:Fin N,if i=k∧j=l then t*A k l else 0)=t*A k l:=by
  rw [sum_eq_single k]
  ·
   rw [sum_eq_single l]
   · simp
   · intro j _ hj; simp [hj]
   · intro h; exact (h (mem_univ l)).elim
  · intro i _ hi; exact sum_eq_zero fun j _=>by simp [hi]
  · intro hk; exact (hk (mem_univ k)).elim
 have s3:(∑ i:Fin N,∑ j:Fin N,if i=l∧j=k then t*A l k else 0)=t*A l k:=by
  rw [sum_eq_single l]
  ·
   rw [sum_eq_single k]
   · simp
   · intro j _ hj; simp [hj]
   · intro h; exact (h (mem_univ k)).elim
  · intro i _ hi; exact sum_eq_zero fun j _=>by simp [hi]
  · intro hl; exact (hl (mem_univ l)).elim
 have s4:(∑ i:Fin N,∑ j:Fin N,if i=l∧j=l then A l l else 0)=A l l:=by
  rw [sum_eq_single l]
  ·
   rw [sum_eq_single l]
   · simp
   · intro j _ hj; simp [hj]
   · intro h; exact (h (mem_univ l)).elim
  · intro i _ hi; exact sum_eq_zero fun j _=>by simp [hi]
  · intro hl; exact (hl (mem_univ l)).elim
 rw [s1,s2,s3,s4,hS l k]; ring
lemma Ya {N:ℕ} {A:Fin N->Fin N->ℝ} (hA:Yj A) (k:Fin N) :
  0<=A k k:=by
 have h:=hA.2 (fun i=>if i=k then (1:ℝ) else 0)
 rwa [Ki] at h
lemma X5 {N:ℕ} {A:Fin N->Fin N->ℝ} (hA:Yj A)
  (k:Fin N) (hk:A k k=0) (l:Fin N):A k l=0:=by
 by_cases hkl:k=l
 · subst hkl; exact hk
 ·
  by_contra hne
  set t:ℝ:=-(A l l+1)/(2*A k l)
  have hq:=hA.2 (fun i=>(if i=k then t else 0)+(if i=l then (1:ℝ) else 0))
  rw [K6 A hA.1 k l hkl t,hk] at hq
  have hmul:2*t*A k l=-(A l l+1):=by
   dsimp only [t];have h2:(2*A k l:ℝ)≠0:=mul_ne_zero two_ne_zero hne;field_simp [h2]
  linarith
lemma Zy:∀ {N:ℕ} (A:Fin N->Fin N->ℝ),
  Yj A->∃ u:Fin N->Fin N->ℝ,∀ i j:Fin N,A i j=∑ k:Fin N,u k i*u k j
 | 0,_,_=>⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
 | N+1,A,hA=>by
  have ha0:0<=A 0 0:=Ya hA 0;rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
  ·
   have ha_zero:A 0 0=0:=ha_eq.symm;have hrow:∀ j:Fin (N+1),A 0 j=0:=X5 hA 0 ha_zero;let A':Fin N->Fin N->ℝ:=fun i j=>A i.succ j.succ
   have hA':Yj A':=by
    refine ⟨fun i j=>hA.1 i.succ j.succ,fun v=>?_⟩;have hq:=hA.2 (Fin.cons 0 v)
    have heq:Vb A (Fin.cons 0 v)=Vb A' v:=by
     simp only [Vb,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,zero_mul,
      mul_zero,sum_const_zero,zero_add]
     rfl
    linarith
   obtain ⟨u',hu'⟩:=Zy A' hA';refine ⟨Fin.cons (fun _=>0) (fun k=>Fin.cons 0 (u' k)),fun i j=>?_⟩;refine Fin.cases ?_ (fun i'=>?_) i
   ·
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,zero_mul,
     sum_const_zero,zero_add]
    exact hrow j
   ·
    refine Fin.cases ?_ (fun j'=>?_) j
    ·
     simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_zero,
      sum_const_zero,zero_add]
     rw [hA.1 i'.succ 0];exact hrow i'.succ
    ·
     simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,zero_mul,zero_add];exact hu' i' j'
  ·
   let w:Fin (N+1)->ℝ:=fun j=>A 0 j/Real.sqrt (A 0 0);let B:Fin (N+1)->Fin (N+1)->ℝ:=fun i j=>A i j - w i*w j;have hsq:Real.sqrt (A 0 0)*Real.sqrt (A 0 0)=A 0 0:=Real.mul_self_sqrt ha_pos.le
   have hBsymm:Xa B:=fun i j=>by
    dsimp only [B,w]; rw [hA.1 i j]; ring
   have hB0:∀ j:Fin (N+1),B 0 j=0:=by
    intro j;dsimp only [B,w];have hne:Real.sqrt (A 0 0)≠0:=(Real.sqrt_pos.mpr ha_pos).ne'
    have h1:(A 0 0/Real.sqrt (A 0 0))*(A 0 j/Real.sqrt (A 0 0))=A 0 j:=by
     rw [div_mul_div_comm,hsq,mul_div_cancel_left₀ _ ha_pos.ne']
    linarith
   have hBpsd:Yj B:=by
    refine ⟨hBsymm,fun v=>?_⟩
    set s:ℝ:=∑ j:Fin (N+1),A 0 j*v j
    set c:ℝ:=s/A 0 0
    let v':Fin (N+1)->ℝ:=fun i=>v i - (if i=0 then c else 0);have hq':=hA.2 v'
    have hexpand:Vb A v'=Vb A v - 2*c*s+c^2*A 0 0:=by
     have hterm:∀ i j:Fin (N+1),
       v' i*A i j*v' j =
       v i*A i j*v j - (if i=0 then c*(A 0 j*v j) else 0) -
       (if j=0 then c*(A 0 i*v i) else 0) +
       (if i=0∧j=0 then c^2*A 0 0 else 0):=by
      intro i j;dsimp only [v']
      by_cases hi:i=0<;>by_cases hj:j=0
      · subst hi; subst hj; simp; ring
      · subst hi; simp [hj]; ring
      · subst hj; simp [hi,hA.1 i 0]; ring
      · simp [hi,hj]
     simp only [Vb,hterm,sum_add_distrib,sum_sub_distrib]
     have t1:(∑ i:Fin (N+1),∑ j:Fin (N+1),if i=0 then c*(A 0 j*v j) else 0)=c*s:=by
      rw [sum_eq_single 0]
      · simp [s,mul_sum]
      · intro i _ hi; exact sum_eq_zero fun j _=>by simp [hi]
      · intro h; exact (h (mem_univ 0)).elim
     have t2:(∑ i:Fin (N+1),∑ j:Fin (N+1),if j=0 then c*(A 0 i*v i) else 0)=c*s:=by
      have hinner:∀ i:Fin (N+1),
        (∑ j:Fin (N+1),if j=0 then c*(A 0 i*v i) else 0)=c*(A 0 i*v i):=by
       intro i;rw [sum_eq_single 0]
       · simp
       · intro j _ hj; simp [hj]
       · intro h; exact (h (mem_univ 0)).elim
      simp only [hinner,← mul_sum,s]
     have t3:(∑ i:Fin (N+1),∑ j:Fin (N+1),if i=0∧j=0 then c^2*A 0 0 else 0)=c^2*A 0 0:=by
      rw [sum_eq_single 0]
      ·
       rw [sum_eq_single 0]
       · simp
       · intro j _ hj; simp [hj]
       · intro h; exact (h (mem_univ 0)).elim
      · intro i _ hi; exact sum_eq_zero fun j _=>by simp [hi]
      · intro h; exact (h (mem_univ 0)).elim
     rw [t1,t2,t3]; ring
    have hwv:(∑ i:Fin (N+1),v i*w i)^2=s^2/A 0 0:=by
     have hsum:(∑ i:Fin (N+1),v i*w i)=s/Real.sqrt (A 0 0):=by
      simp only [w,s,sum_div];refine sum_congr rfl fun i _=>?_;ring
     rw [hsum,div_pow,Real.sq_sqrt ha_pos.le]
    have hquadB:Vb B v=Vb A v - s^2/A 0 0:=by
     change Vb (fun i j=>A i j - w i*w j) v=_;rw [K5,Zh,hwv]
    have halg:Vb A v - 2*c*s+c^2*A 0 0=Vb A v - s^2/A 0 0:=by
     dsimp only [c];have ha_ne:A 0 0≠0:=ha_pos.ne';field_simp [ha_ne];ring
    linarith
   let B':Fin N->Fin N->ℝ:=fun i j=>B i.succ j.succ
   have hB':Yj B':=by
    refine ⟨fun i j=>hBpsd.1 i.succ j.succ,fun v=>?_⟩;have hq:=hBpsd.2 (Fin.cons 0 v)
    have heq:Vb B (Fin.cons 0 v)=Vb B' v:=by
     simp only [Vb,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,zero_mul,
      mul_zero,sum_const_zero,zero_add]
     rfl
    linarith
   obtain ⟨u',hu'⟩:=Zy B' hB';refine ⟨Fin.cons w (fun k=>Fin.cons 0 (u' k)),fun i j=>?_⟩;refine Fin.cases ?_ (fun i'=>?_) i
   ·
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,zero_mul,
     sum_const_zero,add_zero]
    have:=hB0 j
    dsimp only [B] at this;linarith
   ·
    refine Fin.cases ?_ (fun j'=>?_) j
    ·
     simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_zero,
      sum_const_zero,add_zero]
     have:=hB0 i'.succ
     dsimp only [B] at this;rw [hA.1 i'.succ 0];linarith
    ·
     simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
     have:=hu' i' j'
     dsimp only [B',B] at this;linarith
lemma Kj {N:ℕ} {A B:Fin N->Fin N->ℝ} (hA:Yj A) (hB:Yj B) :
  0<=∑ i:Fin N,∑ j:Fin N,A i j*B i j:=by
 obtain ⟨u,hu⟩:=Zy A hA
 have hrew:(∑ i:Fin N,∑ j:Fin N,A i j*B i j) =
   ∑ k:Fin N,Vb B (u k):=by
  simp only [hu,sum_mul,Vb]
  rw [sum_comm]
  calc
   (∑ j:Fin N,∑ i:Fin N,∑ k:Fin N,u k i*u k j*B i j)
   _=∑ i:Fin N,∑ j:Fin N,∑ k:Fin N,u k i*u k j*B i j:=sum_comm
   _=∑ i:Fin N,∑ k:Fin N,∑ j:Fin N,u k i*u k j*B i j:=by
     refine sum_congr rfl fun i _=>sum_comm
   _=∑ k:Fin N,∑ i:Fin N,∑ j:Fin N,u k i*u k j*B i j:=sum_comm
   _=∑ k:Fin N,∑ i:Fin N,∑ j:Fin N,u k i*B i j*u k j:=by
     refine sum_congr rfl fun k _=>sum_congr rfl fun i _ =>
      sum_congr rfl fun j _=>by ring
 rw [hrew]
 exact sum_nonneg fun k _=>hB.2 (u k)
lemma Z5 {N:ℕ} {A:Fin N->Fin N->ℝ} (hA:Yj A)
  (htr:∑ i:Fin N,A i i=0):∀ i j:Fin N,A i j=0:=by
 have hdiag:∀ i:Fin N,A i i=0:=by
  intro i
  have hle:A i i<=∑ k:Fin N,A k k :=
   single_le_sum (fun k _=>Ya hA k) (mem_univ i)
  linarith [Ya hA i]
 intro i j
 exact X5 hA i (hdiag i) j
def Wu {N:ℕ} (x:Fin (tri N)->Bool) (X:Fin N->Fin N->ℝ):Prop :=
 Yj X∧(∑ i:Fin N,X i i=1) ∧
  (∀ i j:Fin N,i≠j->Vx x i j=false->X i j=0)
def Vp {N:ℕ} (X:Fin N->Fin N->ℝ):ℝ :=
 ∑ i:Fin N,∑ j:Fin N,X i j
def Wo {N:ℕ} (x:Fin (tri N)->Bool) (lam:ℝ) (M:Fin N->Fin N->ℝ):Prop :=
 Xa M∧(∀ i:Fin N,M i i=1) ∧
  (∀ i j:Fin N,i≠j->Vx x i j=true->M i j=1) ∧
  Yj (fun i j=>(if i=j then lam else 0) - M i j)
noncomputable def Vf (N:ℕ) (x:Fin (tri N)->Bool):ℝ :=
 if N=0 then 0 else sSup { r:ℝ | ∃ X,Wu x X∧r=Vp X }
noncomputable def W3 (N:ℕ) (x:Fin (tri N)->Bool):ℝ :=
 if N=0 then 0 else sInf { lam:ℝ | ∃ M,Wo x lam M }
lemma Yb {N:ℕ} {x:Fin (tri N)->Bool} {X M:Fin N->Fin N->ℝ} {lam:ℝ}
  (hX:Wu x X) (hM:Wo x lam M) :
  Vp X<=lam:=by
 have hf:=Kj hX.1 hM.2.2.2
 have hcalc:(∑ i:Fin N,∑ j:Fin N,X i j*((if i=j then lam else 0) - M i j)) =
   lam - Vp X:=by
  have hsplit:∀ i j:Fin N,
    X i j*((if i=j then lam else 0) - M i j) =
    (if i=j then lam*X i i else 0) - X i j:=by
   intro i j
   by_cases hij:i=j
   · subst hij; rw [hM.2.1 i]; simp; ring
   ·
    simp only [hij,↓reduceIte,zero_sub,mul_neg]
    cases he:Vx x i j
    · rw [hX.2.2 i j hij he]; simp
    · rw [hM.2.2.1 i j hij he]; ring
  simp only [hsplit,sum_sub_distrib]
  have hdiag:(∑ i:Fin N,∑ j:Fin N,if i=j then lam*X i i else 0)=lam:=by
   have h1:∀ i:Fin N,(∑ j:Fin N,if i=j then lam*X i i else 0)=lam*X i i:=by
    intro i;rw [sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact (h (mem_univ i)).elim
   simp only [h1,← mul_sum,hX.2.1,mul_one]
  rw [hdiag]; rfl
 linarith
lemma Wp {N:ℕ} (hN:1<=N) (x:Fin (tri N)->Bool) :
  ∃ X,Wu x X∧Vp X=1:=by
 let X:Fin N->Fin N->ℝ:=fun i j=>if i=j then (1:ℝ)/(N:ℝ) else 0
 have hNpos:(0:ℝ) < (N:ℝ):=by exact_mod_cast hN
 refine ⟨X,⟨⟨fun i j=>by dsimp only [X]; by_cases h:i=j<;>simp [h,eq_comm],fun v=>?_⟩,?_,?_⟩,?_⟩
 ·
  simp only [Vb,X]
  refine sum_nonneg fun i _=>?_
  rw [sum_eq_single i]
  ·
   simp only [↓reduceIte]
   have:v i*(1/(N:ℝ))*v i=(v i)^2/(N:ℝ):=by ring
   rw [this]; exact div_nonneg (sq_nonneg _) hNpos.le
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact (hi (mem_univ i)).elim
 ·
  simp only [X,↓reduceIte,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_one_div_cancel hNpos.ne'
 · intro i j hij _; simp [X,hij]
 ·
  simp only [Vp,X]
  have h1:∀ i:Fin N,(∑ j:Fin N,if i=j then (1:ℝ)/(N:ℝ) else 0)=1/(N:ℝ):=by
   intro i;rw [sum_eq_single i]
   · simp
   · intro j _ hj; simp [Ne.symm hj]
   · intro h; exact (h (mem_univ i)).elim
  simp only [h1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_one_div_cancel hNpos.ne'
lemma Yv {N:ℕ} (x:Fin (tri N)->Bool) (q:ℕ) (col:Fin N->Fin q)
  (hcol:∀ i j:Fin N,i≠j->Vx x i j=true->col i≠col j) :
  Wo x (q:ℝ) (fun i j=>if col i=col j then (1:ℝ) - (q:ℝ)+(if i=j then (q:ℝ) else 0) else 1):=by
 let M:Fin N->Fin N->ℝ:=fun i j =>
  if col i=col j then (1:ℝ) - (q:ℝ)+(if i=j then (q:ℝ) else 0) else 1
 refine ⟨fun i j=>?_,fun i=>?_,fun i j hij he=>?_,⟨fun i j=>?_,fun v=>?_⟩⟩
 ·
  dsimp only [M]
  by_cases hc:col i=col j<;>by_cases hij:i=j<;>simp [hc,hij,eq_comm]
 · simp [M]
 · simp [M,hcol i j hij he]
 ·
  dsimp only [M]
  by_cases hc:col i=col j<;>by_cases hij:i=j<;>simp [hc,hij,eq_comm]
 ·
  have hentry:∀ i j:Fin N,
    (if i=j then (q:ℝ) else 0) - M i j =
    (if col i=col j then (q:ℝ) else 0) - 1:=by
   intro i j;dsimp only [M]
   by_cases hc:col i=col j<;>by_cases hij:i=j<;>simp [hc,hij]<;>ring
  have hq_rew:Vb (fun i j=>(if i=j then (q:ℝ) else 0) - M i j) v =
    (∑ i:Fin N,∑ j:Fin N,v i*(if col i=col j then (q:ℝ) else 0)*v j) -
    (∑ i:Fin N,∑ j:Fin N,v i*v j):=by
   unfold Vb;rw [← sum_sub_distrib];refine sum_congr rfl fun i _=>?_;rw [← sum_sub_distrib];refine sum_congr rfl fun j _=>?_;dsimp only;rw [hentry i j]; ring
  rw [hq_rew]
  let s:Fin q->ℝ:=fun c=>∑ i:Fin N,if col i=c then v i else 0
  have hpart1:(∑ i:Fin N,∑ j:Fin N,v i*(if col i=col j then (q:ℝ) else 0)*v j) =
    (q:ℝ)*∑ c:Fin q,(s c)^2:=by
   have h1:∀ c:Fin q,(s c)^2 =
     ∑ i:Fin N,∑ j:Fin N,if col i=c∧col j=c then v i*v j else 0:=by
    intro c;rw [sq,sum_mul];refine sum_congr rfl fun i _=>?_;rw [mul_sum];refine sum_congr rfl fun j _=>?_
    by_cases hi:col i=c<;>by_cases hj:col j=c<;>simp [hi,hj]
   simp only [h1,mul_sum]
   calc
    (∑ i:Fin N,∑ j:Fin N,v i*(if col i=col j then (q:ℝ) else 0)*v j)
    _=∑ i:Fin N,∑ j:Fin N,∑ c:Fin q,
       (q:ℝ)*(if col i=c∧col j=c then v i*v j else 0):=by
      refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
      by_cases hc:col i=col j
      ·
       rw [sum_eq_single (col i)]
       · simp [hc]; ring
       · intro c _ hci; simp [Ne.symm hci]
       · intro h; exact (h (mem_univ _)).elim
      ·
       simp only [hc,↓reduceIte,mul_zero,zero_mul]
       symm
       refine sum_eq_zero fun c _=>?_;have hnot:¬ (col i=c∧col j=c):=fun ⟨h1,h2⟩=>hc (h1.trans h2.symm);simp [hnot]
    _=∑ i:Fin N,∑ c:Fin q,∑ j:Fin N,
       (q:ℝ)*(if col i=c∧col j=c then v i*v j else 0) :=
      sum_congr rfl fun i _=>sum_comm
    _=∑ c:Fin q,∑ i:Fin N,∑ j:Fin N,
       (q:ℝ)*(if col i=c∧col j=c then v i*v j else 0):=sum_comm
  have hpart2:(∑ i:Fin N,∑ j:Fin N,v i*v j)=(∑ c:Fin q,s c)^2:=by
   have htot:(∑ c:Fin q,s c)=∑ i:Fin N,v i:=by
    simp only [s];rw [sum_comm];refine sum_congr rfl fun i _=>?_;rw [sum_eq_single (col i)]
    · simp
    · intro c _ hci; simp [Ne.symm hci]
    · intro h; exact (h (mem_univ _)).elim
   rw [htot,sq,sum_mul]
   refine sum_congr rfl fun i _=>by rw [mul_sum]
  rw [hpart1,hpart2]
  have hcs:(∑ c:Fin q,s c)^2<=(q:ℝ)*∑ c:Fin q,(s c)^2:=by
   have hsq:0<=∑ c:Fin q,∑ d:Fin q,(s c - s d)^2 :=
    sum_nonneg fun c _=>sum_nonneg fun d _=>sq_nonneg _
   have hexp:(∑ c:Fin q,∑ d:Fin q,(s c - s d)^2) =
     2*((q:ℝ)*(∑ c:Fin q,(s c)^2) - (∑ c:Fin q,s c)^2):=by
    have h1:∀ c d:Fin q,(s c - s d)^2=(s c)^2 - 2*(s c*s d)+(s d)^2 :=
     fun c d=>by ring
    simp only [h1,sum_add_distrib,sum_sub_distrib,sum_const,
     card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,← sum_mul]
    ring
   linarith
  linarith
lemma X8 {N:ℕ} (x:Fin (tri N)->Bool) :
  ∃ M,Wo x (N:ℝ) M :=
 ⟨_,Yv x N id (fun _ _ hij _=>hij)⟩
lemma Ww {N:ℕ} (x:Fin (tri N)->Bool) :
  BddAbove { r:ℝ | ∃ X,Wu x X∧r=Vp X }:=by
 obtain ⟨M,hM⟩:=X8 x
 exact ⟨(N:ℝ),fun r ⟨X,hX,hr⟩=>hr ▸ Yb hX hM⟩
lemma Y1 {N:ℕ} (hN:1<=N) (x:Fin (tri N)->Bool) :
  BddBelow { lam:ℝ | ∃ M,Wo x lam M }:=by
 obtain ⟨X,hX,hobj⟩:=Wp hN x
 exact ⟨1,fun lam ⟨M,hM⟩=>hobj ▸ Yb hX hM⟩
lemma Yk (N:ℕ) (x:Fin (tri N)->Bool) :
  Vf N x<=W3 N x:=by
 unfold Vf W3
 split_ifs with hN
 · exact le_rfl
 ·
  have hN1:1<=N:=Nat.pos_of_ne_zero hN
  obtain ⟨X0,hX0,_⟩:=Wp hN1 x
  obtain ⟨M0,hM0⟩:=X8 x
  refine csSup_le ⟨Vp X0,X0,hX0,rfl⟩ ?_
  rintro r ⟨X,hX,rfl⟩
  exact le_csInf ⟨(N:ℝ),M0,hM0⟩ fun lam ⟨M,hM⟩=>Yb hX hM
lemma Wz {N:ℕ} (hN:1<=N) (x:Fin (tri N)->Bool) :
  1<=Vf N x:=by
 unfold Vf
 have hne:N≠0:=by omega
 simp only [hne,↓reduceIte]
 obtain ⟨X0,hX0,hobj⟩:=Wp hN x
 exact hobj ▸ le_csSup (Ww x) ⟨X0,hX0,rfl⟩
lemma W1 (N:ℕ) (x:Fin (tri N)->Bool) :
  Vf N x=W3 N x:=by
 by_cases hN0:N=0
 · simp [Vf,W3,hN0]
 have hN1:1<=N:=Nat.pos_of_ne_zero hN0
 apply le_antisymm (Yk N x)
 set lam:ℝ:=W3 N x
 have hlam_ge1:1<=lam:=(Wz hN1 x).trans (Yk N x)
 have hlam_pos:0 < lam:=by linarith
 let E:=Fin N->Fin N->ℝ
 let S:Set E:={ M:E | ∃ ε:ℝ,0 < ε ∧
  ∀ v:Fin N->ℝ,ε*(∑ i:Fin N,(v i)^2) <=
   ∑ i:Fin N,∑ j:Fin N,v i*((if i=j then lam else 0) - M i j)*v j }
 let T:Set E:={ M:E | Xa M∧(∀ i:Fin N,M i i=1) ∧
  (∀ i j:Fin N,i≠j->Vx x i j=true->M i j=1) }
 have hS_conv:Convex ℝ S:=by
  intro M₁ ⟨ε₁,hε₁,h1⟩ M₂ ⟨ε₂,hε₂,h2⟩ a b ha hb hab
  have hεpos:0 < a*ε₁+b*ε₂:=by
   rcases eq_or_lt_of_le ha with rfl | ha'<;>nlinarith
  refine ⟨a*ε₁+b*ε₂,hεpos,fun v=>?_⟩
  have hlin:(∑ i:Fin N,∑ j:Fin N,v i*((if i=j then lam else 0) - (a • M₁+b • M₂) i j)*v j) =
    a*(∑ i:Fin N,∑ j:Fin N,v i*((if i=j then lam else 0) - M₁ i j)*v j) +
    b*(∑ i:Fin N,∑ j:Fin N,v i*((if i=j then lam else 0) - M₂ i j)*v j):=by
   simp only [mul_sum,← sum_add_distrib];refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_;have hcomb:(a • M₁+b • M₂) i j=a*M₁ i j+b*M₂ i j:=rfl;rw [hcomb]
   have hlam_ab:(if i=j then lam else 0)=a*(if i=j then lam else 0)+b*(if i=j then lam else 0):=by
    split_ifs<;>nlinarith
   conv_lhs=>rw [hlam_ab]
   ring
  rw [hlin];nlinarith [h1 v,h2 v]
 have hS_open:IsOpen S:=by
  rw [Metric.isOpen_iff];intro M ⟨ε,hε,hM⟩
  have hNpos:(0:ℝ) < (N:ℝ):=by exact_mod_cast hN1
  have hrpos:0 < ε/(2*(N:ℝ)):=div_pos hε (mul_pos two_pos hNpos);refine ⟨ε/(2*(N:ℝ)),hrpos,fun M' hdist=>?_⟩;refine ⟨ε/2,half_pos hε,fun v=>?_⟩
  have hEntry:∀ i j:Fin N,|M' i j - M i j| < ε/(2*(N:ℝ)):=by
   intro i j;have h1:dist (M' i) (M i) < ε/(2*(N:ℝ)):=(dist_pi_lt_iff hrpos).mp hdist i;have h2:dist (M' i j) (M i j) < ε/(2*(N:ℝ)):=(dist_pi_lt_iff hrpos).mp h1 j
   rwa [Real.dist_eq] at h2
  have hdiff:∑ i:Fin N,∑ j:Fin N,v i*(M' i j - M i j)*v j <=
    (ε/2)*∑ i:Fin N,(v i)^2:=by
   have h1:∑ i:Fin N,∑ j:Fin N,v i*(M' i j - M i j)*v j <=
     ∑ i:Fin N,∑ j:Fin N,(ε/(2*(N:ℝ)))*(|v i| * |v j|):=by
    refine sum_le_sum fun i _=>sum_le_sum fun j _=>?_
    calc
     v i*(M' i j - M i j)*v j
     _<=|v i*(M' i j - M i j)*v j|:=le_abs_self _
     _=|M' i j - M i j| * (|v i| * |v j|):=by rw [abs_mul,abs_mul]; ring
     _<=(ε/(2*(N:ℝ)))*(|v i| * |v j|) :=
       mul_le_mul_of_nonneg_right (hEntry i j).le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
   have h2:(∑ i:Fin N,∑ j:Fin N,(ε/(2*(N:ℝ)))*(|v i| * |v j|)) =
     (ε/(2*(N:ℝ)))*(∑ i:Fin N,|v i|)^2:=by
    have hsq:(∑ i:Fin N,|v i|)^2=∑ i:Fin N,∑ j:Fin N,|v i| * |v j|:=by
     rw [sq,sum_mul]
     refine sum_congr rfl fun i _=>by rw [mul_sum]
    rw [hsq,mul_sum]
    refine sum_congr rfl fun i _=>by rw [mul_sum]
   have hcs:(∑ i:Fin N,|v i|)^2<=(N:ℝ)*∑ i:Fin N,(v i)^2:=by
    have hsq:0<=∑ i:Fin N,∑ j:Fin N,(|v i| - |v j|)^2 :=
     sum_nonneg fun i _=>sum_nonneg fun j _=>sq_nonneg _
    have hexp:(∑ i:Fin N,∑ j:Fin N,(|v i| - |v j|)^2) =
      2*((N:ℝ)*(∑ i:Fin N,(v i)^2) - (∑ i:Fin N,|v i|)^2):=by
     have ha:∀ i j:Fin N,(|v i| - |v j|)^2=(v i)^2 - 2*(|v i| * |v j|)+(v j)^2 :=
      fun i j=>by rw [sub_sq,sq_abs,sq_abs]; ring
     simp only [ha,sum_add_distrib,sum_sub_distrib,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,← sum_mul]
     ring
    linarith
   calc
    ∑ i:Fin N,∑ j:Fin N,v i*(M' i j - M i j)*v j
    _<=(ε/(2*(N:ℝ)))*(∑ i:Fin N,|v i|)^2:=h1.trans_eq h2
    _<=(ε/(2*(N:ℝ)))*((N:ℝ)*∑ i:Fin N,(v i)^2) :=
      mul_le_mul_of_nonneg_left hcs hrpos.le
    _=(ε/2)*∑ i:Fin N,(v i)^2:=by field_simp [hNpos.ne']
  have hsplit:(∑ i:Fin N,∑ j:Fin N,v i*((if i=j then lam else 0) - M' i j)*v j) =
    (∑ i:Fin N,∑ j:Fin N,v i*((if i=j then lam else 0) - M i j)*v j) -
    (∑ i:Fin N,∑ j:Fin N,v i*(M' i j - M i j)*v j):=by
   simp only [← sum_sub_distrib]
   refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring
  linarith [hM v]
 have hT_conv:Convex ℝ T:=by
  intro M₁ h1 M₂ h2 a b _ _ hab;have hcomb:∀ i j:Fin N,(a • M₁+b • M₂) i j=a*M₁ i j+b*M₂ i j:=fun _ _=>rfl;refine ⟨fun i j=>?_,fun i=>?_,fun i j hij he=>?_⟩
  · rw [hcomb,hcomb,h1.1 i j,h2.1 i j]
  · rw [hcomb,h1.2.1 i,h2.2.1 i]; linarith
  · rw [hcomb,h1.2.2 i j hij he,h2.2.2 i j hij he]; linarith
 have hDisj:Disjoint S T:=by
  rw [Set.disjoint_left];intro M ⟨ε,hε,hS⟩ ⟨hSym,hDiag,hEdge⟩
  have hDf:Wo x (lam - ε) M:=by
   refine ⟨hSym,hDiag,hEdge,⟨fun i j=>?_,fun v=>?_⟩⟩
   ·
    by_cases hij:i=j
    · subst hij; rfl
    · simp [hij,Ne.symm hij,hSym i j]
   ·
    have hq:Vb (fun i j=>(if i=j then lam - ε else 0) - M i j) v =
      (∑ i:Fin N,∑ j:Fin N,v i*((if i=j then lam else 0) - M i j)*v j) -
      ε*(∑ i:Fin N,(v i)^2):=by
     have hd:ε*(∑ i:Fin N,(v i)^2) =
       ∑ i:Fin N,∑ j:Fin N,v i*(if i=j then ε else 0)*v j:=by
      simp only [mul_sum];refine sum_congr rfl fun i _=>?_;rw [sum_eq_single i]
      · simp; ring
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact (hi (mem_univ i)).elim
     rw [hd];simp only [Vb,← sum_sub_distrib];refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
     by_cases hij:i=j<;>simp [hij]<;>ring
    linarith [hS v]
  have hle:lam<=lam - ε:=by
   have:W3 N x<=lam - ε:=by
    unfold W3;simp only [hN0,↓reduceIte];exact csInf_le (Y1 hN1 x) ⟨M,hDf⟩
   exact this
  linarith
 obtain ⟨f,u,hfS,hfT⟩:=geometric_hahn_banach_open hS_conv hS_open hT_conv hDisj
 let basis:Fin N->Fin N->E:=fun a b i j=>if i=a∧j=b then (1:ℝ) else 0
 let X:Fin N->Fin N->ℝ:=fun a b=>f (basis a b)
 have hf_eq:∀ M:E,f M=∑ a:Fin N,∑ b:Fin N,X a b*M a b:=by
  intro M
  have hM_eq:M=∑ a:Fin N,∑ b:Fin N,M a b • basis a b:=by
   ext i j
   have h1:(∑ a:Fin N,∑ b:Fin N,M a b • basis a b) i j =
     ∑ a:Fin N,∑ b:Fin N,M a b*(if i=a∧j=b then (1:ℝ) else 0):=by
    dsimp only [E];rw [Finset.sum_apply,Finset.sum_apply];refine sum_congr rfl fun a _=>?_;rw [Finset.sum_apply,Finset.sum_apply];rfl
   rw [h1]
   symm
   rw [sum_eq_single i]
   ·
    rw [sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hj; exact (hj (mem_univ j)).elim
   · intro a _ ha; exact sum_eq_zero fun b _=>by simp [Ne.symm ha]
   · intro hi; exact (hi (mem_univ i)).elim
  conv_lhs=>rw [hM_eq]
  simp only [map_sum,map_smul,smul_eq_mul,X];refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>mul_comm _ _
 have hXsymm:Xa X:=by
  intro a b
  have hskew:∀ t:ℝ,t • (basis a b - basis b a) ∈ S:=by
   intro t;refine ⟨lam,hlam_pos,fun v=>?_⟩
   have h0:(∑ i:Fin N,∑ j:Fin N,v i*(t • (basis a b - basis b a)) i j*v j)=0:=by
    have hsm:∀ i j:Fin N,(t • (basis a b - basis b a)) i j =
      t*basis a b i j - t*basis b a i j:=fun i j=>by
     change t*(basis a b i j - basis b a i j)=_; ring
    simp only [hsm,mul_sub,sub_mul,sum_sub_distrib,basis]
    have s1:(∑ i:Fin N,∑ j:Fin N,v i*(t*(if i=a∧j=b then (1:ℝ) else 0))*v j) =
      t*v a*v b:=by
     rw [sum_eq_single a]
     ·
      rw [sum_eq_single b]
      · simp only [and_self,↓reduceIte,mul_one]; ring
      · intro j _ hj; simp [hj]
      · intro hb; exact (hb (mem_univ b)).elim
     · intro i _ hi; exact sum_eq_zero fun j _=>by simp [hi]
     · intro ha; exact (ha (mem_univ a)).elim
    have s2:(∑ i:Fin N,∑ j:Fin N,v i*(t*(if i=b∧j=a then (1:ℝ) else 0))*v j) =
      t*v b*v a:=by
     rw [sum_eq_single b]
     ·
      rw [sum_eq_single a]
      · simp only [and_self,↓reduceIte,mul_one]; ring
      · intro j _ hj; simp [hj]
      · intro ha; exact (ha (mem_univ a)).elim
     · intro i _ hi; exact sum_eq_zero fun j _=>by simp [hi]
     · intro hb; exact (hb (mem_univ b)).elim
    rw [s1,s2]; ring
   have h1:(∑ i:Fin N,∑ j:Fin N,v i*((if i=j then lam else 0) - (t • (basis a b - basis b a)) i j)*v j) =
     lam*∑ i:Fin N,(v i)^2:=by
    have hdiag:(∑ i:Fin N,∑ j:Fin N,v i*(if i=j then lam else 0)*v j) =
      lam*∑ i:Fin N,(v i)^2:=by
     simp only [mul_sum];refine sum_congr rfl fun i _=>?_;rw [sum_eq_single i]
     · simp; ring
     · intro j _ hji; simp [Ne.symm hji]
     · intro hi; exact (hi (mem_univ i)).elim
    have hsp:(∑ i:Fin N,∑ j:Fin N,v i*((if i=j then lam else 0) - (t • (basis a b - basis b a)) i j)*v j) =
      (∑ i:Fin N,∑ j:Fin N,v i*(if i=j then lam else 0)*v j) -
      (∑ i:Fin N,∑ j:Fin N,v i*(t • (basis a b - basis b a)) i j*v j):=by
     simp only [← sum_sub_distrib]
     refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring
    rw [hsp,hdiag,h0,sub_zero]
   linarith
  have hlt:∀ t:ℝ,t*(X a b - X b a) < u:=by
   intro t
   have:=hfS _ (hskew t)
   rwa [map_smul,map_sub,smul_eq_mul] at this
  by_contra hne
  have hne':X a b - X b a≠0:=sub_ne_zero.mpr hne
  have:=hlt (u/(X a b - X b a)+(if 0 < X a b - X b a then 1 else -1))
  split_ifs at this with hpos
  ·
   have:(u/(X a b - X b a)+1)*(X a b - X b a)=u+(X a b - X b a):=by
    field_simp [hne']
   linarith
  ·
   have hneg:X a b - X b a < 0:=lt_of_le_of_ne (not_lt.mp hpos) hne'
   have:(u/(X a b - X b a)+-1)*(X a b - X b a)=u - (X a b - X b a):=by
    field_simp [hne']; ring
   linarith
 have hXpsd:Yj X:=by
  refine ⟨hXsymm,fun v=>?_⟩
  by_contra hneg
  push_neg at hneg
  have hmem:∀ t:ℝ,0 < t->(fun i j:Fin N=>-t*(v i*v j)) ∈ S:=by
   intro t ht;refine ⟨lam,hlam_pos,fun w=>?_⟩
   have h1:(∑ i:Fin N,∑ j:Fin N,w i*((if i=j then lam else 0) - (-t*(v i*v j)))*w j) =
     lam*(∑ i:Fin N,(w i)^2)+t*(∑ i:Fin N,w i*v i)^2:=by
    have hsp:∀ i j:Fin N,w i*((if i=j then lam else 0) - (-t*(v i*v j)))*w j =
      w i*(if i=j then lam else 0)*w j+t*(w i*(v i*v j)*w j) :=
     fun i j=>by ring
    simp only [hsp,sum_add_distrib,← mul_sum]
    have hdiag:(∑ i:Fin N,∑ j:Fin N,w i*(if i=j then lam else 0)*w j) =
      lam*∑ i:Fin N,(w i)^2:=by
     simp only [mul_sum];refine sum_congr rfl fun i _=>?_;rw [sum_eq_single i]
     · simp; ring
     · intro j _ hji; simp [Ne.symm hji]
     · intro hi; exact (hi (mem_univ i)).elim
    rw [hdiag]
    have hrk:(∑ i:Fin N,∑ j:Fin N,w i*(v i*v j)*w j)=(∑ i:Fin N,w i*v i)^2 :=
     Zh v w
    rw [hrk]
   rw [h1];nlinarith [sq_nonneg (∑ i:Fin N,w i*v i)]
  set t:ℝ:=(|u|+1)/(-Vb X v)
  have ht:0 < t:=div_pos (by positivity) (by linarith);have hlt:=hfS _ (hmem t ht);rw [hf_eq] at hlt
  have heq:(∑ a:Fin N,∑ b:Fin N,X a b*(-t*(v a*v b)))=-t*Vb X v:=by
   simp only [Vb,mul_sum]
   refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>by ring
  rw [heq] at hlt
  have hmul:-t*Vb X v=|u|+1:=by
   dsimp only [t]
   have hne:-Vb X v≠0:=by linarith
   have:-((|u|+1)/(-Vb X v))*Vb X v =
     (|u|+1)/(-Vb X v)*(-Vb X v):=by ring
   rw [this,div_mul_cancel₀ _ hne]
  linarith [le_abs_self u]
 have hXzero:∀ a b:Fin N,a≠b->Vx x a b=false->X a b=0:=by
  intro a b hab hedge
  have hmem:∀ t:ℝ,(fun i j:Fin N=>(1:ℝ)+t*((basis a b) i j+(basis b a) i j)) ∈ T:=by
   intro t;refine ⟨fun i j=>?_,fun i=>?_,fun i j hij he=>?_⟩
   ·
    simp only [basis];have h3:(j=a∧i=b)↔(i=b∧j=a):=and_comm;have h4:(j=b∧i=a)↔(i=a∧j=b):=and_comm;simp only [h3,h4,add_comm]
   ·
    have h1:¬ (i=a∧i=b):=fun ⟨ha,hb⟩=>hab (ha.symm.trans hb);have h2:¬ (i=b∧i=a):=fun ⟨hb,ha⟩=>hab (ha.symm.trans hb);simp [basis,h1,h2]
   ·
    have h1:¬ (i=a∧j=b):=by
     rintro ⟨rfl,rfl⟩; rw [hedge] at he; cases he
    have h2:¬ (i=b∧j=a):=by
     rintro ⟨rfl,rfl⟩; rw [Wq,hedge] at he; cases he
    simp [basis,h1,h2]
  have hge:∀ t:ℝ,u<=Vp X+2*t*X a b:=by
   intro t
   have:=hfT _ (hmem t)
   rw [hf_eq] at this
   have heq:(∑ i:Fin N,∑ j:Fin N,X i j*(1+t*(basis a b i j+basis b a i j))) =
     Vp X+2*t*X a b:=by
    have hsp:∀ i j:Fin N,
      X i j*(1+t*(basis a b i j+basis b a i j)) =
      X i j+t*(X i j*basis a b i j)+t*(X i j*basis b a i j) :=
     fun i j=>by ring
    simp only [hsp,sum_add_distrib,← mul_sum]
    have s1:(∑ i:Fin N,∑ j:Fin N,X i j*basis a b i j)=X a b:=by
     rw [sum_eq_single a]
     ·
      rw [sum_eq_single b]
      · simp [basis]
      · intro j _ hj; simp [basis,hj]
      · intro hb; exact (hb (mem_univ b)).elim
     · intro i _ hi; exact sum_eq_zero fun j _=>by simp [basis,hi]
     · intro ha; exact (ha (mem_univ a)).elim
    have s2:(∑ i:Fin N,∑ j:Fin N,X i j*basis b a i j)=X b a:=by
     rw [sum_eq_single b]
     ·
      rw [sum_eq_single a]
      · simp [basis]
      · intro j _ hj; simp [basis,hj]
      · intro ha; exact (ha (mem_univ a)).elim
     · intro i _ hi; exact sum_eq_zero fun j _=>by simp [basis,hi]
     · intro hb; exact (hb (mem_univ b)).elim
    rw [s1,s2,hXsymm b a];unfold Vp; ring
   linarith
  by_contra hne
  set t:ℝ:=(u - Vp X - 1)/(2*X a b)
  have h2:2*X a b≠0:=mul_ne_zero two_ne_zero hne;have h1:=hge t
  have hmul:2*t*X a b=u - Vp X - 1:=by
   dsimp only [t]; field_simp [h2]
  linarith
 have h0S:(0:E) ∈ S:=by
  refine ⟨lam,hlam_pos,fun v=>?_⟩
  have hdiag:(∑ i:Fin N,∑ j:Fin N,v i*((if i=j then lam else 0) - (0:E) i j)*v j) =
    lam*∑ i:Fin N,(v i)^2:=by
   have hz:∀ i j:Fin N,(0:E) i j=0:=fun _ _=>rfl;simp only [hz,sub_zero,mul_sum];refine sum_congr rfl fun i _=>?_;rw [sum_eq_single i]
   · simp only [↓reduceIte]; ring
   · intro j _ hji; simp [Ne.symm hji]
   · intro hi; exact (hi (mem_univ i)).elim
  linarith
 have hJT:(fun _ _:Fin N=>(1:ℝ)) ∈ T:=⟨fun _ _=>rfl,fun _=>rfl,fun _ _ _ _=>rfl⟩
 have hu_pos:0 < u:=by
  have:=hfS 0 h0S; simpa using this
 have hobj_ge_u:u<=Vp X:=by
  have:=hfT _ hJT
  rw [hf_eq] at this
  simpa [Vp] using this
 have htr_pos:0 < ∑ i:Fin N,X i i:=by
  have hnn:0<=∑ i:Fin N,X i i:=sum_nonneg fun i _=>Ya hXpsd i;rcases eq_or_lt_of_le hnn with h0 | hpos
  ·
   have hX0:=Z5 hXpsd h0.symm
   have hpo:Vp X=0:=by simp [Vp,hX0]
   linarith
  · exact hpos
 have hlam_tr:lam*(∑ i:Fin N,X i i)<=u:=by
  by_contra hgt
  push_neg at hgt
  set ε:ℝ:=min (lam/2) ((lam*(∑ i:Fin N,X i i) - u)/(2*∑ i:Fin N,X i i))
  have hε_pos:0 < ε:=lt_min (half_pos hlam_pos) (div_pos (by linarith) (by linarith))
  have hmem:(fun i j:Fin N=>if i=j then lam - ε else 0) ∈ S:=by
   refine ⟨ε,hε_pos,fun v=>?_⟩
   have hdiag:(∑ i:Fin N,∑ j:Fin N,v i*((if i=j then lam else 0) - (if i=j then lam - ε else 0))*v j) =
     ε*∑ i:Fin N,(v i)^2:=by
    simp only [mul_sum];refine sum_congr rfl fun i _=>?_;rw [sum_eq_single i]
    · simp only [↓reduceIte]; ring
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact (hi (mem_univ i)).elim
   linarith
  have hlt:=hfS _ hmem;rw [hf_eq] at hlt
  have heq:(∑ a:Fin N,∑ b:Fin N,X a b*(if a=b then lam - ε else 0)) =
    (lam - ε)*(∑ i:Fin N,X i i):=by
   have h1:∀ a:Fin N,(∑ b:Fin N,X a b*(if a=b then lam - ε else 0))=X a a*(lam - ε):=by
    intro a;rw [sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro ha; exact (ha (mem_univ a)).elim
   simp only [h1];rw [← sum_mul,mul_comm]
  rw [heq] at hlt;have hε_le:ε<=(lam*(∑ i:Fin N,X i i) - u)/(2*∑ i:Fin N,X i i):=min_le_right _ _
  have hε_mul:ε*(∑ i:Fin N,X i i)<=(lam*(∑ i:Fin N,X i i) - u)/2:=by
   have:=mul_le_mul_of_nonneg_right hε_le htr_pos.le
   have hne:∑ i:Fin N,X i i≠0:=htr_pos.ne'
   have hsimp:(lam*(∑ i:Fin N,X i i) - u)/(2*∑ i:Fin N,X i i)*(∑ i:Fin N,X i i) =
     (lam*(∑ i:Fin N,X i i) - u)/2:=by field_simp [hne]
   linarith
  linarith
 set tr:ℝ:=∑ i:Fin N,X i i
 let X':Fin N->Fin N->ℝ:=fun i j=>X i j/tr
 have hX':Wu x X':=by
  refine ⟨⟨fun i j=>by dsimp only [X']; rw [hXsymm i j],fun v=>?_⟩,?_,?_⟩
  ·
   have hq:Vb X' v=(1/tr)*Vb X v:=by
    simp only [X',div_eq_inv_mul,Vb,mul_sum]
    refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring
   rw [hq]; exact mul_nonneg (one_div_nonneg.mpr htr_pos.le) (hXpsd.2 v)
  ·
   change ∑ i:Fin N,X i i/tr=1;rw [← sum_div]; exact div_self htr_pos.ne'
  · intro i j hij he; simp [X',hXzero i j hij he]
 have hobj':lam<=Vp X':=by
  have h1:Vp X'=Vp X/tr:=by
   change (∑ i:Fin N,∑ j:Fin N,X i j/tr)=(∑ i:Fin N,∑ j:Fin N,X i j)/tr;rw [sum_div];refine sum_congr rfl fun i _=>(sum_div _ _ _).symm
  rw [h1,le_div_iff₀ htr_pos];linarith
 have hleP:Vp X'<=Vf N x:=by
  unfold Vf;simp only [hN0,↓reduceIte];exact le_csSup (Ww x) ⟨X',hX',rfl⟩
 linarith
lemma Y7 {N:ℕ} (x:Fin (tri N)->Bool) (K:Finset (Fin N))
  (hK:∀ i ∈ K,∀ j ∈ K,i≠j->Vx x i j=true) :
  (K.card:ℝ)<=Vf N x:=by
 by_cases hK0:K.card=0
 ·
  rw [hK0,Nat.cast_zero]
  by_cases hN0:N=0
  · simp [Vf,hN0]
  · exact zero_le_one.trans (Wz (Nat.pos_of_ne_zero hN0) x)
 have hKpos:0 < K.card:=Nat.pos_of_ne_zero hK0
 have hNpos:0 < N:=by
  obtain ⟨v,_⟩:=card_pos.mp hKpos;exact Nat.pos_of_ne_zero (fun h0=>Fin.elim0 (h0 ▸ v))
 have hN0:N≠0:=hNpos.ne'
 have hKr:(0:ℝ) < (K.card:ℝ):=by exact_mod_cast hKpos
 let u:Fin N->ℝ:=fun i=>if i ∈ K then 1/Real.sqrt (K.card:ℝ) else 0
 let X:Fin N->Fin N->ℝ:=fun i j=>u i*u j
 have hX:Wu x X:=by
  refine ⟨⟨fun i j=>mul_comm _ _,fun v=>?_⟩,?_,?_⟩
  · rw [Zh]; exact sq_nonneg _
  ·
   simp only [X,u]
   have h1:∀ i:Fin N,(if i ∈ K then (1:ℝ)/Real.sqrt (K.card:ℝ) else 0) *
     (if i ∈ K then (1:ℝ)/Real.sqrt (K.card:ℝ) else 0) =
     if i ∈ K then (1:ℝ)/(K.card:ℝ) else 0:=by
    intro i
    split_ifs
    · rw [div_mul_div_comm,one_mul,Real.mul_self_sqrt hKr.le]
    · simp
   simp only [h1,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul];exact mul_one_div_cancel hKr.ne'
  ·
   intro i j hij he;dsimp only [X,u]
   by_cases hi:i ∈ K<;>by_cases hj:j ∈ K
   · rw [hK i hi j hj hij] at he; cases he
   · simp [hj]
   · simp [hi]
   · simp [hi]
 have hobj:Vp X=(K.card:ℝ):=by
  have h1:Vp X=(∑ i:Fin N,u i)^2:=by
   unfold Vp;rw [sq,sum_mul];refine sum_congr rfl fun i _=>?_;rw [mul_sum]
  rw [h1]
  have h2:∑ i:Fin N,u i=(K.card:ℝ)/Real.sqrt (K.card:ℝ):=by
   simp only [u,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,
    mul_one_div]
  rw [h2,div_pow,Real.sq_sqrt hKr.le,sq,mul_div_cancel_right₀ _ hKr.ne']
 unfold Vf
 simp only [hN0,↓reduceIte]
 exact hobj ▸ le_csSup (Ww x) ⟨X,hX,rfl⟩
lemma Ql {N:ℕ} (x:Fin (tri N)->Bool) (q:ℕ) (col:Fin N->Fin q)
  (hcol:∀ i j:Fin N,i≠j->Vx x i j=true->col i≠col j) :
  Vf N x<=(q:ℝ):=by
 rw [W1]
 unfold W3
 split_ifs with hN0
 · exact Nat.cast_nonneg q
 · exact csInf_le (Y1 (Nat.pos_of_ne_zero hN0) x) ⟨_,Yv x q col hcol⟩
lemma Q6 {N:ℕ} (x z:Fin (tri N)->Bool) (π:Equiv.Perm (Fin N))
  (hπ:∀ i j:Fin N,i≠j->Vx z (π i) (π j)=Vx x i j) :
  Vf N z=Vf N x:=by
 have hle:∀ (x₁ z₁:Fin (tri N)->Bool) (σ:Equiv.Perm (Fin N)),
   (∀ i j:Fin N,i≠j->Vx z₁ (σ i) (σ j)=Vx x₁ i j) ->
   Vf N x₁<=Vf N z₁:=by
  intro x₁ z₁ σ hσ
  unfold Vf
  split_ifs with hN0
  · exact le_rfl
  ·
   have hN1:1<=N:=Nat.pos_of_ne_zero hN0;obtain ⟨X0,hX0,_⟩:=Wp hN1 x₁;refine csSup_le ⟨Vp X0,X0,hX0,rfl⟩ ?_
   rintro r ⟨X,hX,rfl⟩
   let Y:Fin N->Fin N->ℝ:=fun i j=>X (σ.symm i) (σ.symm j)
   have hY:Wu z₁ Y:=by
    refine ⟨⟨fun i j=>hX.1.1 _ _,fun v=>?_⟩,?_,?_⟩
    ·
     have heq:Vb Y v=Vb X (fun i=>v (σ i)):=by
      simp only [Vb,Y];refine Equiv.sum_comp σ (fun i=>∑ j:Fin N,v i*X (σ.symm i) (σ.symm j)*v j) |>.symm.trans ?_;refine sum_congr rfl fun i _=>?_;refine (Equiv.sum_comp σ (fun j=>v (σ i)*X (σ.symm (σ i)) (σ.symm j)*v j)).symm.trans ?_
      simp
     rw [heq]; exact hX.1.2 _
    ·
     dsimp only [Y];rw [Equiv.sum_comp σ.symm (fun i=>X i i)];exact hX.2.1
    ·
     intro i j hij he;have hne:σ.symm i≠σ.symm j:=fun h=>hij (σ.symm.injective h)
     have he':Vx x₁ (σ.symm i) (σ.symm j)=false:=by
      have:=hσ (σ.symm i) (σ.symm j) hne
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at this;exact this.symm.trans he
     exact hX.2.2 _ _ hne he'
   have hobj:Vp Y=Vp X:=by
    simp only [Vp,Y];rw [Equiv.sum_comp σ.symm (fun i=>∑ j:Fin N,X i (σ.symm j))];refine sum_congr rfl fun i _=>Equiv.sum_comp σ.symm (fun j=>X i j)
   exact hobj ▸ le_csSup (Ww z₁) ⟨Y,hY,rfl⟩
 apply le_antisymm
 ·
  exact hle z x π.symm (fun i j hij=>by
   have:=hπ (π.symm i) (π.symm j) (fun h=>hij (π.symm.injective h))
   simpa using this.symm)
 · exact hle x z π hπ
lemma Kr {N:ℕ} (x z:Fin (tri N)->Bool)
  (hm:∀ b,x b=true->z b=true) :
  Vf N x<=Vf N z:=by
 unfold Vf
 split_ifs with hN0
 · exact le_rfl
 ·
  have hN1:1<=N:=Nat.pos_of_ne_zero hN0
  obtain ⟨X0,hX0,_⟩:=Wp hN1 x
  refine csSup_le ⟨Vp X0,X0,hX0,rfl⟩ ?_
  rintro r ⟨X,hX,rfl⟩
  have hXz:Wu z X:=by
   refine ⟨hX.1,hX.2.1,fun i j hij hz=>?_⟩;apply hX.2.2 i j hij
   cases hx:Vx x i j
   · rfl
   · have:=z9 hm i j hx; rw [this] at hz; cases hz
  exact le_csSup (Ww z) ⟨X,hXz,rfl⟩
lemma Ks {N:ℕ} (hN:1<=N)
  (x:Fin (tri N)->Bool) (z:Fin (tri (N+1))->Bool)
  (hsub:∀ i j:ℕ,i < j->j < N->Vx z i j=Vx x i j)
  (huniv:∀ i:ℕ,i < N->Vx z i N=true) :
  Vf (N+1) z=Vf N x+1:=by
 have hN0:N≠0:=by omega
 have hsub':∀ i j:Fin N,i≠j->Vx z i.castSucc j.castSucc=Vx x i j:=by
  intro i j hij;rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hsub i j hlt j.isLt
  · rw [Wq z,Wq x]; exact hsub j i hgt i.isLt
 apply le_antisymm
 ·
  rw [W1 (N+1) z,W1 N x];unfold W3;simp only [Nat.succ_ne_zero,hN0,↓reduceIte];obtain ⟨M0,hM0⟩:=X8 x
  have hle:sInf { lam:ℝ | ∃ M,Wo z lam M } - 1 <=
    sInf { lam:ℝ | ∃ M,Wo x lam M }:=by
   refine le_csInf ⟨(N:ℝ),M0,hM0⟩ ?_
   rintro lam ⟨M,hM⟩
   have hlam1:1<=lam:=by
    obtain ⟨X0,hX0,hobj0⟩:=Wp hN x;exact hobj0 ▸ Yb hX0 hM
   have hlam_pos:0 < lam:=by linarith
   let M':Fin (N+1)->Fin (N+1)->ℝ:=fun i j =>
    Fin.lastCases 1 (fun i'=>Fin.lastCases 1 (fun j'=>((lam+1)/lam)*M i' j' - 1/lam) j) i
   have hM':Wo z (lam+1) M':=by
    refine ⟨fun i j=>?_,fun i=>?_,fun i j=>?_,⟨fun i j=>?_,fun v=>?_⟩⟩
    ·
     refine Fin.lastCases ?_ (fun i'=>?_) i<;>refine Fin.lastCases ?_ (fun j'=>?_) j
     · simp [M']
     · simp [M']
     · simp [M']
     · simp only [M',Fin.lastCases_castSucc]; rw [hM.1 i' j']
    ·
     refine Fin.lastCases ?_ (fun i'=>?_) i
     · simp [M']
     ·
      simp only [M',Fin.lastCases_castSucc,hM.2.1 i',mul_one];field_simp [hlam_pos.ne']; ring
    ·
     refine Fin.lastCases ?_ (fun i'=>?_) i
     ·
      refine Fin.lastCases ?_ (fun j'=>?_) j
      · intro hij _; exact (hij rfl).elim
      · intro _ _; simp [M']
     ·
      refine Fin.lastCases ?_ (fun j'=>?_) j
      · intro _ _; simp [M']
      ·
       intro hij he;simp only [M',Fin.lastCases_castSucc];have hne':i'≠j':=fun h=>hij (congrArg Fin.castSucc h)
       have he':Vx x i' j'=true:=by rwa [← hsub' i' j' hne']
       rw [hM.2.2.1 i' j' hne' he',mul_one];field_simp [hlam_pos.ne']; ring
    ·
     refine Fin.lastCases ?_ (fun i'=>?_) i<;>refine Fin.lastCases ?_ (fun j'=>?_) j
     · simp [M']
     · simp [M',(Fin.castSucc_ne_last _).symm,Fin.castSucc_ne_last]
     · simp [M',(Fin.castSucc_ne_last _).symm,Fin.castSucc_ne_last]
     ·
      simp only [M',Fin.lastCases_castSucc,Fin.castSucc_inj]
      by_cases h:i'=j'<;>simp [h,Ne.symm,hM.1 i' j']
    ·
     let u:Fin N->ℝ:=fun i=>v i.castSucc;let w:ℝ:=v (Fin.last N)
     have hdecomp:Vb (fun i j=>(if i=j then lam+1 else 0) - M' i j) v =
       ((lam+1)/lam)*Vb (fun i j=>(if i=j then lam else 0) - M i j) u +
       (1/lam)*((∑ i:Fin N,u i) - lam*w)^2:=by
      have hne_lc:∀ i:Fin N,Fin.last N≠i.castSucc:=fun i=>(Fin.castSucc_ne_last i).symm
      simp only [Vb,Fin.sum_univ_castSucc,M',Fin.lastCases_last,Fin.lastCases_castSucc,
       Fin.castSucc_inj,Fin.castSucc_ne_last,hne_lc,↓reduceIte,u,w,sum_add_distrib]
      have h1:(∑ i:Fin N,∑ j:Fin N,
        v i.castSucc*((if i=j then lam+1 else 0) - (((lam+1)/lam)*M i j - 1/lam))*v j.castSucc) =
        ((lam+1)/lam)*(∑ i:Fin N,∑ j:Fin N,v i.castSucc*((if i=j then lam else 0) - M i j)*v j.castSucc) +
        (1/lam)*(∑ i:Fin N,v i.castSucc)^2:=by
       have hsq:(∑ i:Fin N,v i.castSucc)^2=∑ i:Fin N,∑ j:Fin N,v i.castSucc*v j.castSucc:=by
        rw [sq,sum_mul]; exact sum_congr rfl fun i _=>by rw [mul_sum]
       rw [hsq,mul_sum,mul_sum,← sum_add_distrib];refine sum_congr rfl fun i _=>?_;rw [mul_sum,mul_sum,← sum_add_distrib];refine sum_congr rfl fun j _=>?_
       by_cases hij:i=j<;>simp [hij]<;>field_simp [hlam_pos.ne']<;>ring
      have h2:(∑ i:Fin N,v i.castSucc*(0 - 1)*v (Fin.last N))=-(∑ i:Fin N,v i.castSucc)*v (Fin.last N):=by
       rw [← sum_mul,← sum_neg_distrib]
       exact congrArg (·*v (Fin.last N)) (sum_congr rfl fun i _=>by ring)
      have h3:(∑ j:Fin N,v (Fin.last N)*(0 - 1)*v j.castSucc)=-(∑ j:Fin N,v j.castSucc)*v (Fin.last N):=by
       have hsw:∀ j:Fin N,v (Fin.last N)*(0 - 1)*v j.castSucc=(-v j.castSucc)*v (Fin.last N) :=
        fun j=>by ring
       simp only [hsw,← sum_mul,sum_neg_distrib]
      rw [h1,h2,h3];field_simp [hlam_pos.ne'];ring
     rw [hdecomp];have hq1:0<=Vb (fun i j=>(if i=j then lam else 0) - M i j) u:=hM.2.2.2.2 u;have hq2:0<=((∑ i:Fin N,u i) - lam*w)^2:=sq_nonneg _;have hc1:0<=(lam+1)/lam:=div_nonneg (by linarith) hlam_pos.le
     have hc2:0<=1/lam:=one_div_nonneg.mpr hlam_pos.le;nlinarith
   have:=csInf_le (Y1 (by omega) z) ⟨M',hM'⟩
   linarith
  linarith
 ·
  unfold Vf;simp only [Nat.succ_ne_zero,hN0,↓reduceIte];obtain ⟨X0,hX0,_⟩:=Wp hN x
  have hle:sSup { r:ℝ | ∃ X,Wu x X∧r=Vp X } <=
    sSup { r:ℝ | ∃ X,Wu z X∧r=Vp X } - 1:=by
   refine csSup_le ⟨Vp X0,X0,hX0,rfl⟩ ?_
   rintro r ⟨X,hX,rfl⟩
   set s:ℝ:=Vp X
   have hs0:0<=s:=by
    have h:=hX.1.2 (fun _=>1)
    simpa [Vb,s,Vp] using h
   have hs1_pos:0 < s+1:=by linarith
   let rowSum:Fin N->ℝ:=fun i=>∑ j:Fin N,X i j
   let X':Fin (N+1)->Fin (N+1)->ℝ:=fun i j =>
    Fin.lastCases (Fin.lastCases (1/(s+1)) (fun j'=>rowSum j'/(s+1)) j)
     (fun i'=>Fin.lastCases (rowSum i'/(s+1)) (fun j'=>(s/(s+1))*X i' j') j) i
   have hX':Wu z X':=by
    refine ⟨⟨fun i j=>?_,fun v=>?_⟩,?_,?_⟩
    ·
     refine Fin.lastCases ?_ (fun i'=>?_) i<;>refine Fin.lastCases ?_ (fun j'=>?_) j
     · simp [X']
     · simp [X']
     · simp [X']
     · simp only [X',Fin.lastCases_castSucc]; rw [hX.1.1 i' j']
    ·
     let u:Fin N->ℝ:=fun i=>v i.castSucc;let w:ℝ:=v (Fin.last N)
     have huX1:∑ i:Fin N,u i*rowSum i=∑ i:Fin N,∑ j:Fin N,u i*X i j*1:=by
      simp only [rowSum,mul_sum,mul_one]
     have hcsX:(∑ i:Fin N,u i*rowSum i)^2<=Vb X u*s:=by
      have hq_all:∀ t:ℝ,0<=Vb X (fun i=>u i+t):=fun t=>hX.1.2 _
      have hexp:∀ t:ℝ,Vb X (fun i=>u i+t) =
        Vb X u+2*t*(∑ i:Fin N,u i*rowSum i)+t^2*s:=by
       intro t
       have h1:∀ i j:Fin N,(u i+t)*X i j*(u j+t) =
         u i*X i j*u j+t*(u i*X i j)+t*(u j*X j i)+t^2*X i j:=by
        intro i j; rw [hX.1.1 j i]; ring
       simp only [Vb,h1,sum_add_distrib,← mul_sum];have hr1:(∑ i:Fin N,u i*∑ j:Fin N,X i j)=∑ i:Fin N,u i*rowSum i:=rfl
       have hr2:(∑ i:Fin N,∑ j:Fin N,u j*X j i)=∑ i:Fin N,u i*rowSum i:=by
        rw [sum_comm];simp only [rowSum,mul_sum]
       have hs_eq:(∑ i:Fin N,∑ j:Fin N,X i j)=s:=rfl;rw [hr1,hr2,hs_eq]; ring
      rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
      ·
       by_contra hgt
       push_neg at hgt
       have hne:∑ i:Fin N,u i*rowSum i≠0:=by
        intro h0; rw [h0,zero_pow two_ne_zero] at hgt;have hq0:0<=Vb X u:=hX.1.2 u;nlinarith [hs_zero]
       have hq:=hq_all (-(Vb X u+1)/(2*∑ i:Fin N,u i*rowSum i));rw [hexp,← hs_zero] at hq;have h2:2*∑ i:Fin N,u i*rowSum i≠0:=mul_ne_zero two_ne_zero hne
       have hmul:2*(-(Vb X u+1)/(2*∑ i:Fin N,u i*rowSum i)) *
         (∑ i:Fin N,u i*rowSum i)=-(Vb X u+1):=by field_simp [h2]
       linarith
      ·
       have hq:=hq_all (-(∑ i:Fin N,u i*rowSum i)/s);rw [hexp] at hq;have hmul:=mul_nonneg hq hs_pos.le;have hs_ne:s≠0:=hs_pos.ne'
       have halg:(Vb X u+2*(-(∑ i:Fin N,u i*rowSum i)/s)*(∑ i:Fin N,u i*rowSum i) +
         (-(∑ i:Fin N,u i*rowSum i)/s)^2*s)*s =
         Vb X u*s - (∑ i:Fin N,u i*rowSum i)^2:=by
        field_simp [hs_ne]; ring
       linarith
     have hqX':Vb X' v=(1/(s+1))*(s*Vb X u+2*w*(∑ i:Fin N,u i*rowSum i)+w^2):=by
      simp only [Vb,Fin.sum_univ_castSucc,X',Fin.lastCases_last,Fin.lastCases_castSucc,u,w,
       sum_add_distrib]
      have h1:(∑ i:Fin N,∑ j:Fin N,v i.castSucc*((s/(s+1))*X i j)*v j.castSucc) =
        (s/(s+1))*∑ i:Fin N,∑ j:Fin N,v i.castSucc*X i j*v j.castSucc:=by
       simp only [mul_sum]
       refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring
      have h2:(∑ i:Fin N,v i.castSucc*(rowSum i/(s+1))*v (Fin.last N)) =
        (1/(s+1))*(v (Fin.last N)*∑ i:Fin N,v i.castSucc*rowSum i):=by
       simp only [mul_sum]
       refine sum_congr rfl fun i _=>by ring
      have h3:(∑ j:Fin N,v (Fin.last N)*(rowSum j/(s+1))*v j.castSucc) =
        (1/(s+1))*(v (Fin.last N)*∑ j:Fin N,v j.castSucc*rowSum j):=by
       simp only [mul_sum]
       refine sum_congr rfl fun j _=>by ring
      rw [h1,h2,h3]; ring
     rw [hqX'];refine mul_nonneg (one_div_nonneg.mpr hs1_pos.le) ?_;have hsq:0<=((∑ i:Fin N,u i*rowSum i)+w)^2:=sq_nonneg _;nlinarith
    ·
     simp only [Fin.sum_univ_castSucc,X',Fin.lastCases_last,Fin.lastCases_castSucc,
      ← mul_sum,hX.2.1,mul_one]
     field_simp [hs1_pos.ne']
    ·
     intro i j;refine Fin.lastCases ?_ (fun i'=>?_) i
     ·
      refine Fin.lastCases ?_ (fun j'=>?_) j
      · intro hij _; exact (hij rfl).elim
      ·
       intro _ he;have h:=huniv j' j'.isLt;rw [Fin.val_last,Fin.coe_castSucc,Wq] at he;rw [h] at he; cases he
     ·
      refine Fin.lastCases ?_ (fun j'=>?_) j
      ·
       intro _ he;have h:=huniv i' i'.isLt;rw [Fin.val_last,Fin.coe_castSucc] at he;rw [h] at he; cases he
      ·
       intro hij he;simp only [X',Fin.lastCases_castSucc];have hne':i'≠j':=fun h=>hij (congrArg Fin.castSucc h)
       have he':Vx x i' j'=false:=by rwa [← hsub' i' j' hne']
       rw [hX.2.2 i' j' hne' he',mul_zero]
   have hobj':Vp X'=s+1:=by
    simp only [Vp,Fin.sum_univ_castSucc,X',Fin.lastCases_last,Fin.lastCases_castSucc,
     sum_add_distrib]
    have h1:(∑ i:Fin N,∑ j:Fin N,(s/(s+1))*X i j)=(s/(s+1))*s:=by
     simp only [← mul_sum]; rfl
    have h2:(∑ i:Fin N,rowSum i/(s+1))=s/(s+1):=by
     rw [← sum_div]; rfl
    rw [h1,h2];field_simp [hs1_pos.ne']
   have hle':s+1<=sSup { r:ℝ | ∃ X,Wu z X∧r=Vp X } :=
    hobj' ▸ le_csSup (Ww z) ⟨X',hX',rfl⟩
   linarith
  linarith
lemma Q7 {N₁ N₂:ℕ} (hN:N₁=N₂)
  (x:Fin (tri N₁)->Bool) (y:Fin (tri N₂)->Bool)
  (he:∀ i j:ℕ,i < j->j < N₁->Vx x i j=Vx y i j) :
  Vf N₁ x=Vf N₂ y:=by
 subst hN
 apply Q6 y x (Equiv.refl _)
 intro i j hij
 simp only [Equiv.refl_apply]
 rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
 · exact he i j hlt j.isLt
 · rw [Wq x,Wq y]; exact he j i hgt i.isLt
lemma Qm {N₁ N₂:ℕ}
  (x:Fin (tri N₁)->Bool) (y:Fin (tri N₂)->Bool) (z:Fin (tri (N₁+N₂))->Bool)
  (hunion:∀ i j:ℕ,i < j->j < N₁+N₂->Vx z i j =
   if j < N₁ then Vx x i j else if i < N₁ then false else Vx y (i - N₁) (j - N₁)) :
  Vf (N₁+N₂) z=max (Vf N₁ x) (Vf N₂ y):=by
 have hz_left:∀ i j:Fin N₁,i≠j->Vx z (Fin.castAdd N₂ i) (Fin.castAdd N₂ j)=Vx x i j:=by
  intro i j hij;rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  ·
   have h:=hunion i j hlt (by omega);simp only [Fin.coe_castAdd,j.isLt,↓reduceIte] at h ⊢;exact h
  ·
   rw [Wq z,Wq x];have h:=hunion j i hgt (by omega);simp only [Fin.coe_castAdd,i.isLt,↓reduceIte] at h ⊢;exact h
 have hz_right:∀ i j:Fin N₂,i≠j->Vx z (Fin.natAdd N₁ i) (Fin.natAdd N₁ j)=Vx y i j:=by
  intro i j hij;rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  ·
   have h:=hunion (N₁+i) (N₁+j) (by omega) (by omega)
   have h1:¬ (N₁+(j:ℕ) < N₁):=by omega
   have h2:¬ (N₁+(i:ℕ) < N₁):=by omega
   simp only [Fin.coe_natAdd,h1,h2,↓reduceIte,Nat.add_sub_cancel_left] at h ⊢;exact h
  ·
   rw [Wq z,Wq y];have h:=hunion (N₁+j) (N₁+i) (by omega) (by omega)
   have h1:¬ (N₁+(i:ℕ) < N₁):=by omega
   have h2:¬ (N₁+(j:ℕ) < N₁):=by omega
   simp only [Fin.coe_natAdd,h1,h2,↓reduceIte,Nat.add_sub_cancel_left] at h ⊢;exact h
 have hz_cross:∀ (i:Fin N₁) (j:Fin N₂),Vx z (Fin.castAdd N₂ i) (Fin.natAdd N₁ j)=false:=by
  intro i j;have h:=hunion i (N₁+j) (by omega) (by omega)
  have h1:¬ (N₁+(j:ℕ) < N₁):=by omega
  simp only [Fin.coe_castAdd,Fin.coe_natAdd,h1,i.isLt,↓reduceIte] at h ⊢;exact h
 have hcast_ne_nat:∀ (i:Fin N₁) (j:Fin N₂),Fin.castAdd N₂ i≠Fin.natAdd N₁ j:=by
  intro i j h; have:=congrArg Fin.val h; simp at this; omega
 apply le_antisymm
 ·
  by_cases h1:N₁=0
  ·
   subst h1
   have hz_eq:Vf (0+N₂) z=Vf N₂ y :=
    Q7 (Nat.zero_add N₂) z y (fun i j hij hj=>by
     have h:=hunion i j hij hj
     simp only [Nat.not_lt_zero,↓reduceIte,Nat.sub_zero] at h
     exact h)
   rw [hz_eq];exact le_max_right _ _
  by_cases h2:N₂=0
  ·
   subst h2
   have hz_eq:Vf (N₁+0) z=Vf N₁ x :=
    Q7 (Nat.add_zero N₁) z x (fun i j hij hj=>by
     have h:=hunion i j hij hj
     have hj':j < N₁:=by omega
     simp only [hj',↓reduceIte] at h
     exact h)
   rw [hz_eq];exact le_max_left _ _
  have hN1:1<=N₁:=Nat.pos_of_ne_zero h1;have hN2:1<=N₂:=Nat.pos_of_ne_zero h2
  have hN12:N₁+N₂≠0:=by omega
  rw [W1 (N₁+N₂) z,W1 N₁ x,W1 N₂ y];unfold W3;simp only [h1,h2,hN12,↓reduceIte]
  have hpair:∀ lam₁ lam₂:ℝ,(∃ M₁,Wo x lam₁ M₁)->(∃ M₂,Wo y lam₂ M₂) ->
    sInf { lam:ℝ | ∃ M,Wo z lam M }<=max lam₁ lam₂:=by
   rintro lam₁ lam₂ ⟨M₁,hM₁⟩ ⟨M₂,hM₂⟩
   let M:Fin (N₁+N₂)->Fin (N₁+N₂)->ℝ:=fun i j =>
    Fin.addCases (fun i₁=>Fin.addCases (fun j₁=>M₁ i₁ j₁) (fun _=>0) j)
     (fun i₂=>Fin.addCases (fun _=>0) (fun j₂=>M₂ i₂ j₂) j) i
   have hM:Wo z (max lam₁ lam₂) M:=by
    refine ⟨fun i j=>?_,fun i=>?_,fun i j=>?_,⟨fun i j=>?_,fun v=>?_⟩⟩
    ·
     refine Fin.addCases (fun i₁=>?_) (fun i₂=>?_) i <;>
     refine Fin.addCases (fun j₁=>?_) (fun j₂=>?_) j
     · simp only [M,Fin.addCases_left]; exact hM₁.1 i₁ j₁
     · simp [M]
     · simp [M]
     · simp only [M,Fin.addCases_right]; exact hM₂.1 i₂ j₂
    · refine Fin.addCases (fun i₁=>?_) (fun i₂=>?_) i<;>simp [M,hM₁.2.1,hM₂.2.1]
    ·
     refine Fin.addCases (fun i₁=>?_) (fun i₂=>?_) i <;>
     refine Fin.addCases (fun j₁=>?_) (fun j₂=>?_) j
     ·
      intro hij he;simp only [M,Fin.addCases_left];have hne:i₁≠j₁:=fun h=>hij (congrArg (Fin.castAdd N₂) h)
      have he':Vx x i₁ j₁=true:=by rwa [← hz_left i₁ j₁ hne]
      exact hM₁.2.2.1 i₁ j₁ hne he'
     · intro _ he; rw [hz_cross i₁ j₂] at he; cases he
     · intro _ he; rw [Wq,hz_cross j₁ i₂] at he; cases he
     ·
      intro hij he;simp only [M,Fin.addCases_right];have hne:i₂≠j₂:=fun h=>hij (congrArg (Fin.natAdd N₁) h)
      have he':Vx y i₂ j₂=true:=by rwa [← hz_right i₂ j₂ hne]
      exact hM₂.2.2.1 i₂ j₂ hne he'
    ·
     refine Fin.addCases (fun i₁=>?_) (fun i₂=>?_) i <;>
     refine Fin.addCases (fun j₁=>?_) (fun j₂=>?_) j
     ·
      simp only [M,Fin.addCases_left,Fin.castAdd_inj]
      by_cases h:i₁=j₁<;>simp [h,Ne.symm,hM₁.1 i₁ j₁]
     ·
      have hne1:=hcast_ne_nat i₁ j₂;simp [M,hne1,hne1.symm]
     ·
      have hne1:=(hcast_ne_nat j₁ i₂).symm;simp [M,hne1,hne1.symm]
     ·
      simp only [M,Fin.addCases_right,Fin.natAdd_inj]
      by_cases h:i₂=j₂<;>simp [h,Ne.symm,hM₂.1 i₂ j₂]
    ·
     let v₁:Fin N₁->ℝ:=fun i=>v (Fin.castAdd N₂ i);let v₂:Fin N₂->ℝ:=fun i=>v (Fin.natAdd N₁ i)
     have hq:Vb (fun i j=>(if i=j then max lam₁ lam₂ else 0) - M i j) v =
       Vb (fun i j=>(if i=j then lam₁ else 0) - M₁ i j) v₁ +
       (max lam₁ lam₂ - lam₁)*(∑ i:Fin N₁,(v₁ i)^2) +
       Vb (fun i j=>(if i=j then lam₂ else 0) - M₂ i j) v₂ +
       (max lam₁ lam₂ - lam₂)*(∑ i:Fin N₂,(v₂ i)^2):=by
      simp only [Vb,Fin.sum_univ_add,M,Fin.addCases_left,Fin.addCases_right,
       Fin.castAdd_inj,Fin.natAdd_inj,v₁,v₂]
      have hc1:∀ i:Fin N₁,(∑ j:Fin N₂,v (Fin.castAdd N₂ i) *
        ((if Fin.castAdd N₂ i=Fin.natAdd N₁ j then max lam₁ lam₂ else 0) - 0)*v (Fin.natAdd N₁ j))=0:=by
       intro i; refine sum_eq_zero fun j _=>?_;simp [hcast_ne_nat i j]
      have hc2:∀ i:Fin N₂,(∑ j:Fin N₁,v (Fin.natAdd N₁ i) *
        ((if Fin.natAdd N₁ i=Fin.castAdd N₂ j then max lam₁ lam₂ else 0) - 0)*v (Fin.castAdd N₂ j))=0:=by
       intro i; refine sum_eq_zero fun j _=>?_;simp [(hcast_ne_nat j i).symm]
      simp only [hc1,hc2,sum_const_zero,add_zero,zero_add]
      have hd1:(∑ i:Fin N₁,∑ j:Fin N₁,v (Fin.castAdd N₂ i)*((if i=j then max lam₁ lam₂ else 0) - M₁ i j)*v (Fin.castAdd N₂ j)) =
        (∑ i:Fin N₁,∑ j:Fin N₁,v (Fin.castAdd N₂ i)*((if i=j then lam₁ else 0) - M₁ i j)*v (Fin.castAdd N₂ j)) +
        (max lam₁ lam₂ - lam₁)*(∑ i:Fin N₁,(v (Fin.castAdd N₂ i))^2):=by
       have hs:(max lam₁ lam₂ - lam₁)*(∑ i:Fin N₁,(v (Fin.castAdd N₂ i))^2) =
         ∑ i:Fin N₁,∑ j:Fin N₁,v (Fin.castAdd N₂ i)*(if i=j then max lam₁ lam₂ - lam₁ else 0)*v (Fin.castAdd N₂ j):=by
        simp only [mul_sum];refine sum_congr rfl fun i _=>?_;rw [sum_eq_single i]
        · simp; ring
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact (hi (mem_univ i)).elim
       rw [hs,← sum_add_distrib];refine sum_congr rfl fun i _=>?_;rw [← sum_add_distrib];refine sum_congr rfl fun j _=>?_
       by_cases hij:i=j<;>simp [hij]<;>ring
      have hd2:(∑ i:Fin N₂,∑ j:Fin N₂,v (Fin.natAdd N₁ i)*((if i=j then max lam₁ lam₂ else 0) - M₂ i j)*v (Fin.natAdd N₁ j)) =
        (∑ i:Fin N₂,∑ j:Fin N₂,v (Fin.natAdd N₁ i)*((if i=j then lam₂ else 0) - M₂ i j)*v (Fin.natAdd N₁ j)) +
        (max lam₁ lam₂ - lam₂)*(∑ i:Fin N₂,(v (Fin.natAdd N₁ i))^2):=by
       have hs:(max lam₁ lam₂ - lam₂)*(∑ i:Fin N₂,(v (Fin.natAdd N₁ i))^2) =
         ∑ i:Fin N₂,∑ j:Fin N₂,v (Fin.natAdd N₁ i)*(if i=j then max lam₁ lam₂ - lam₂ else 0)*v (Fin.natAdd N₁ j):=by
        simp only [mul_sum];refine sum_congr rfl fun i _=>?_;rw [sum_eq_single i]
        · simp; ring
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact (hi (mem_univ i)).elim
       rw [hs,← sum_add_distrib];refine sum_congr rfl fun i _=>?_;rw [← sum_add_distrib];refine sum_congr rfl fun j _=>?_
       by_cases hij:i=j<;>simp [hij]<;>ring
      rw [hd1,hd2]; ring
     rw [hq];have hq1:=hM₁.2.2.2.2 v₁;have hq2:=hM₂.2.2.2.2 v₂;have hs1:0<=∑ i:Fin N₁,(v₁ i)^2:=sum_nonneg fun i _=>sq_nonneg _;have hs2:0<=∑ i:Fin N₂,(v₂ i)^2:=sum_nonneg fun i _=>sq_nonneg _
     nlinarith [le_max_left lam₁ lam₂,le_max_right lam₁ lam₂]
   exact csInf_le (Y1 (by omega) z) ⟨M,hM⟩
  by_contra hgt
  push_neg at hgt
  set sZ:ℝ:=sInf { lam:ℝ | ∃ M,Wo z lam M }
  set sX:ℝ:=sInf { lam:ℝ | ∃ M,Wo x lam M }
  set sY:ℝ:=sInf { lam:ℝ | ∃ M,Wo y lam M }
  set ε:ℝ:=(sZ - max sX sY)/2
  have hε:0 < ε:=div_pos (sub_pos.mpr hgt) two_pos;have hgt':max sX sY < sZ:=hgt;obtain ⟨M₁0,hM₁0⟩:=X8 x;obtain ⟨M₂0,hM₂0⟩:=X8 y;have hneX:{ lam:ℝ | ∃ M,Wo x lam M }.Nonempty:=⟨(N₁:ℝ),⟨M₁0,hM₁0⟩⟩
  have hneY:{ lam:ℝ | ∃ M,Wo y lam M }.Nonempty:=⟨(N₂:ℝ),⟨M₂0,hM₂0⟩⟩;obtain ⟨lam₁,hlam₁,hlt1'⟩:=exists_lt_of_csInf_lt hneX (show sX < sX+ε by linarith);obtain ⟨lam₂,hlam₂,hlt2'⟩:=exists_lt_of_csInf_lt hneY (show sY < sY+ε by linarith)
  have hle:sZ<=max lam₁ lam₂:=hpair lam₁ lam₂ hlam₁ hlam₂
  have hmax:max lam₁ lam₂ < max sX sY+ε :=
   max_lt (lt_of_lt_of_le hlt1' (by linarith [le_max_left sX sY]))
      (lt_of_lt_of_le hlt2' (by linarith [le_max_right sX sY]))
  have hε_eq:ε=(sZ - max sX sY)/2:=rfl;linarith [hgt',hle,hmax,hε_eq]
 ·
  refine max_le ?_ ?_
  ·
   by_cases h1:N₁=0
   ·
    rw [show Vf N₁ x=0 by simp [Vf,h1]]
    by_cases h12:N₁+N₂=0
    · simp [Vf,h12]
    · exact zero_le_one.trans (Wz (Nat.pos_of_ne_zero h12) z)
   ·
    have hN1:1<=N₁:=Nat.pos_of_ne_zero h1
    have h12:N₁+N₂≠0:=by omega
    unfold Vf;simp only [h1,h12,↓reduceIte];obtain ⟨X0,hX0,_⟩:=Wp hN1 x;refine csSup_le ⟨Vp X0,X0,hX0,rfl⟩ ?_
    rintro r ⟨X,hX,rfl⟩
    let X':Fin (N₁+N₂)->Fin (N₁+N₂)->ℝ:=fun i j =>
     Fin.addCases (fun i₁=>Fin.addCases (fun j₁=>X i₁ j₁) (fun _=>0) j) (fun _=>0) i
    have hX':Wu z X':=by
     refine ⟨⟨fun i j=>?_,fun v=>?_⟩,?_,?_⟩
     ·
      refine Fin.addCases (fun i₁=>?_) (fun i₂=>?_) i <;>
      refine Fin.addCases (fun j₁=>?_) (fun j₂=>?_) j
      · simp only [X',Fin.addCases_left]; exact hX.1.1 i₁ j₁
      · simp [X']
      · simp [X']
      · simp [X']
     ·
      have hq:Vb X' v=Vb X (fun i=>v (Fin.castAdd N₂ i)):=by
       simp [Vb,Fin.sum_univ_add,X']
      rw [hq]; exact hX.1.2 _
     · simp [Fin.sum_univ_add,X',hX.2.1]
     ·
      intro i j;refine Fin.addCases (fun i₁=>?_) (fun i₂=>?_) i <;>
      refine Fin.addCases (fun j₁=>?_) (fun j₂=>?_) j
      ·
       intro hij he;simp only [X',Fin.addCases_left];have hne:i₁≠j₁:=fun h=>hij (congrArg (Fin.castAdd N₂) h)
       have he':Vx x i₁ j₁=false:=by rwa [← hz_left i₁ j₁ hne]
       exact hX.2.2 i₁ j₁ hne he'
      · intro _ _; simp [X']
      · intro _ _; simp [X']
      · intro _ _; simp [X']
    have hobj':Vp X'=Vp X:=by
     simp [Vp,Fin.sum_univ_add,X']
    exact hobj' ▸ le_csSup (Ww z) ⟨X',hX',rfl⟩
  ·
   by_cases h2:N₂=0
   ·
    rw [show Vf N₂ y=0 by simp [Vf,h2]]
    by_cases h12:N₁+N₂=0
    · simp [Vf,h12]
    · exact zero_le_one.trans (Wz (Nat.pos_of_ne_zero h12) z)
   ·
    have hN2:1<=N₂:=Nat.pos_of_ne_zero h2
    have h12:N₁+N₂≠0:=by omega
    unfold Vf;simp only [h2,h12,↓reduceIte];obtain ⟨X0,hX0,_⟩:=Wp hN2 y;refine csSup_le ⟨Vp X0,X0,hX0,rfl⟩ ?_
    rintro r ⟨X,hX,rfl⟩
    let X':Fin (N₁+N₂)->Fin (N₁+N₂)->ℝ:=fun i j =>
     Fin.addCases (fun _=>0) (fun i₂=>Fin.addCases (fun _=>0) (fun j₂=>X i₂ j₂) j) i
    have hX':Wu z X':=by
     refine ⟨⟨fun i j=>?_,fun v=>?_⟩,?_,?_⟩
     ·
      refine Fin.addCases (fun i₁=>?_) (fun i₂=>?_) i <;>
      refine Fin.addCases (fun j₁=>?_) (fun j₂=>?_) j
      · simp [X']
      · simp [X']
      · simp [X']
      · simp only [X',Fin.addCases_right]; exact hX.1.1 i₂ j₂
     ·
      have hq:Vb X' v=Vb X (fun i=>v (Fin.natAdd N₁ i)):=by
       simp [Vb,Fin.sum_univ_add,X']
      rw [hq]; exact hX.1.2 _
     · simp [Fin.sum_univ_add,X',hX.2.1]
     ·
      intro i j;refine Fin.addCases (fun i₁=>?_) (fun i₂=>?_) i <;>
      refine Fin.addCases (fun j₁=>?_) (fun j₂=>?_) j
      · intro _ _; simp [X']
      · intro _ _; simp [X']
      · intro _ _; simp [X']
      ·
       intro hij he;simp only [X',Fin.addCases_right];have hne:i₂≠j₂:=fun h=>hij (congrArg (Fin.natAdd N₁) h)
       have he':Vx y i₂ j₂=false:=by rwa [← hz_right i₂ j₂ hne]
       exact hX.2.2 i₂ j₂ hne he'
    have hobj':Vp X'=Vp X:=by
     simp [Vp,Fin.sum_univ_add,X']
    exact hobj' ▸ le_csSup (Ww z) ⟨X',hX',rfl⟩
lemma K7 {N:ℕ} (hN:1<=N)
  (x:Fin (tri N)->Bool) (z:Fin (tri (N+1))->Bool)
  (hsub:∀ i j:ℕ,i < j->j < N->Vx z i j=Vx x i j)
  (hiso:∀ i:ℕ,i < N->Vx z i N=false) :
  Vf (N+1) z=Vf N x:=by
 let y:Fin (tri 1)->Bool:=fun i=>Fin.elim0 i
 have hu:=Qm x y z (fun i j hij hj=>by
  by_cases hjN:j < N
  · simp only [hjN,↓reduceIte]; exact hsub i j hij hjN
  ·
   have hj_eq:j=N:=by omega
   rw [hj_eq] at hij ⊢
   have hiN:i < N:=hij
   simp only [lt_irrefl,hiN,↓reduceIte]
   exact hiso i hiN)
 have hy1:Vf 1 y=1:=by
  apply le_antisymm
  ·
   have h:=Ql y 1 (fun _=>0) (fun i j hij _=>(hij (Subsingleton.elim i j)).elim)
   simpa using h
  · exact Wz le_rfl y
 rw [hu,hy1,max_eq_left (Wz hN x)]
def Wb (N:ℕ):ℕ :=
 match N with
 | 0=>1
 | n+1=>Wb n+tri n+3
lemma Km (N:ℕ):1<=Wb N:=by
 cases N with
 | zero=>simp [Wb]
 | succ n=>simp only [Wb]; omega
lemma Kt (N:ℕ):Wb N<=(N+1)^3+1:=by
 induction N with
 | zero=>simp [Wb]
 | succ n ih =>
  simp only [Wb]
  have htri:tri n<=n*n:=by
   unfold tri;exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  have hcub:(n+1+1)^3=(n+1)^3+3*(n*n)+9*n+7:=by ring
  omega
lemma Wf (N:ℕ) (a L:ℝ) (hL:0 < L) (hLle:L<=1/2) :
  ∃ k:ℕ,k < 8*2^(tri N) ∧
   ∀ (x:Fin (tri N)->Bool) (m:ℤ),
    ∀ α:ℝ,a+(k:ℝ)*(L/(8*2^(tri N)))<=α ->
     α<=a+((k:ℝ)+1)*(L/(8*2^(tri N))) ->
     L/(8*2^(tri N))<=|Vf N x+α - (m:ℝ)|:=by
 set M:ℕ:=2^(tri N)
 set K:ℕ:=8*M
 set step:ℝ:=L/(8*(2:ℝ)^(tri N))
 have hKcast:(K:ℝ)=8*(2:ℝ)^(tri N):=by simp [K,M]
 have hKpos:(0:ℝ) < (K:ℝ):=by positivity
 have hstep_eqK:step=L/(K:ℝ):=by rw [hKcast]
 have hstep_pos:0 < step:=by rw [hstep_eqK]; exact div_pos hL hKpos
 have hstep_le:step<=L/8:=by
  rw [hstep_eqK]
  have h1:(8:ℝ)<=(K:ℝ):=by
   have:1<=M:=Nat.one_le_pow _ _ (by omega)
   exact_mod_cast (show 8<=8*M by omega)
  exact div_le_div_of_nonneg_left hL.le (by norm_num) h1
 let badFor (x:Fin (tri N)->Bool):Finset (Fin K) :=
  let r1:ℝ:=(Int.floor (a+Vf N x):ℝ) - Vf N x;let r2:ℝ:=((Int.floor (a+Vf N x)+1:ℤ):ℝ) - Vf N x;let i1:ℤ:=Int.floor ((r1 - a)/step);let i2:ℤ:=Int.floor ((r2 - a)/step)
  (univ:Finset (Fin K)).filter fun k =>
   (i1 - 1<=(k:ℤ)∧(k:ℤ)<=i1+1)∨(i2 - 1<=(k:ℤ)∧(k:ℤ)<=i2+1)
 let bad:Finset (Fin K) :=
  (univ:Finset (Fin (tri N)->Bool)).biUnion badFor
 have hcard_each:∀ x:Fin (tri N)->Bool,(badFor x).card<=6:=by
  intro x
  set r1:ℝ:=(Int.floor (a+Vf N x):ℝ) - Vf N x
  set r2:ℝ:=((Int.floor (a+Vf N x)+1:ℤ):ℝ) - Vf N x
  set i1:ℤ:=Int.floor ((r1 - a)/step)
  set i2:ℤ:=Int.floor ((r2 - a)/step)
  have hsub:(badFor x).image (fun k:Fin K=>(k:ℤ)) ⊆
    {i1 - 1,i1,i1+1,i2 - 1,i2,i2+1}:=by
   intro z hz;rcases mem_image.mp hz with ⟨k,hk,rfl⟩
   have h1:(i1 - 1<=(k:ℤ)∧(k:ℤ)<=i1+1)∨(i2 - 1<=(k:ℤ)∧(k:ℤ)<=i2+1) :=
    (mem_filter.mp hk).2
   simp only [mem_insert,mem_singleton];rcases h1 with ⟨ha,hb⟩ | ⟨ha,hb⟩<;>omega
  have hinj:Set.InjOn (fun k:Fin K=>(k:ℤ)) (badFor x):=by
   intro k₁ _ k₂ _ h; exact Fin.ext (Int.ofNat.inj h)
  calc
   (badFor x).card=((badFor x).image (fun k:Fin K=>(k:ℤ))).card :=
     (card_image_of_injOn hinj).symm
   _<=({i1 - 1,i1,i1+1,i2 - 1,i2,i2+1}:Finset ℤ).card:=card_le_card hsub
   _<=6:=by
     refine (card_insert_le _ _).trans ?_;refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_);refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_);refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
     refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_);simp
 have hbad_lt:bad.card < K:=by
  have h1:bad.card<=∑ _x:Fin (tri N)->Bool,6 :=
   (card_biUnion_le).trans (sum_le_sum fun x _=>hcard_each x)
  have h2:(∑ _x:Fin (tri N)->Bool,6)=6*M:=by
   simp [M,Fintype.card_pi,mul_comm]
  have hMpos:0 < M:=Nat.pow_pos (by omega);omega
 have hex:∃ k:Fin K,k ∉ bad:=by
  by_contra hall
  push_neg at hall
  have hsub:(univ:Finset (Fin K)) ⊆ bad:=fun k _=>hall k;have hle:=card_le_card hsub;simp at hle;omega
 obtain ⟨k,hk_not⟩:=hex
 have hk_not_x:∀ x:Fin (tri N)->Bool,k ∉ badFor x:=by
  intro x hmem;exact hk_not (mem_biUnion.mpr ⟨x,mem_univ x,hmem⟩)
 refine ⟨k.val,k.isLt,fun x m α hα1 hα2=>?_⟩
 change a+(k.val:ℝ)*step<=α at hα1
 change α<=a+((k.val:ℝ)+1)*step at hα2
 change step<=|Vf N x+α - (m:ℝ)|
 have hα_ge_a:a<=α:=by
  have:0<=(k.val:ℝ)*step:=mul_nonneg (Nat.cast_nonneg _) hstep_pos.le
  linarith
 have hα_le_aL:α<=a+L:=by
  have hk1:((k.val:ℝ)+1)<=(K:ℝ):=by exact_mod_cast Nat.succ_le_of_lt k.isLt
  have hmul:((k.val:ℝ)+1)*step<=L:=by
   rw [hstep_eqK]
   calc
    ((k.val:ℝ)+1)*(L/(K:ℝ))
    _<=(K:ℝ)*(L/(K:ℝ)):=mul_le_mul_of_nonneg_right hk1 (div_pos hL hKpos).le
    _=L:=mul_div_cancel₀ L hKpos.ne'
  linarith
 set fl:ℤ:=Int.floor (a+Vf N x)
 have hfl_le:(fl:ℝ)<=a+Vf N x:=Int.floor_le _
 have hfl_lt:a+Vf N x < (fl:ℝ)+1:=Int.lt_floor_add_one _
 have hnot_bad:=hk_not_x x
 simp only [badFor,mem_filter,mem_univ,true_and,not_or,not_and,not_le] at hnot_bad
 have hfar:∀ (r:ℝ),(∀ (idx:ℤ),idx=Int.floor ((r - a)/step) ->
   (idx - 1<=(k.val:ℤ)->idx+1 < (k.val:ℤ))) ->
   step<=|α - r|:=by
  intro r hcond
  set idx:ℤ:=Int.floor ((r - a)/step)
  have h1:(idx:ℝ)<=(r - a)/step:=Int.floor_le _;have h2:(r - a)/step < (idx:ℝ)+1:=Int.lt_floor_add_one _
  have hr1:a+(idx:ℝ)*step<=r:=by
   have:=(le_div_iff₀ hstep_pos).mp h1; linarith
  have hr2:r < a+((idx:ℝ)+1)*step:=by
   have:=(div_lt_iff₀ hstep_pos).mp h2; linarith
  by_cases hle:idx - 1<=(k.val:ℤ)
  ·
   have hgt:idx+1 < (k.val:ℤ):=hcond idx rfl hle
   have hge:((idx:ℝ)+2)<=(k.val:ℝ):=by exact_mod_cast (show idx+2<=(k.val:ℤ) by omega)
   have hdiff:step<=α - r:=by nlinarith
   exact hdiff.trans (le_abs_self _)
  ·
   push_neg at hle
   have hle2:((k.val:ℝ)+2)<=(idx:ℝ):=by exact_mod_cast (show (k.val:ℤ)+2<=idx by omega)
   have hdiff:step<=r - α:=by nlinarith
   rw [abs_sub_comm];exact hdiff.trans (le_abs_self _)
 by_cases hm1:m=fl
 ·
  subst hm1;have h:=hfar ((fl:ℝ) - Vf N x) (fun idx hidx hle=>hidx ▸ hnot_bad.1 (hidx ▸ hle))
  have heq:Vf N x+α - (fl:ℝ)=α - ((fl:ℝ) - Vf N x):=by ring
  rwa [heq]
 ·
  by_cases hm2:m=fl+1
  ·
   subst hm2;have h:=hfar (((fl+1:ℤ):ℝ) - Vf N x) (fun idx hidx hle=>hidx ▸ hnot_bad.2 (hidx ▸ hle))
   have heq:Vf N x+α - ((fl+1:ℤ):ℝ)=α - (((fl+1:ℤ):ℝ) - Vf N x):=by ring
   rwa [heq]
  ·
   by_cases hm_lt:m < fl
   ·
    have hm_le:(m:ℝ)+1<=(fl:ℝ):=by exact_mod_cast (show m+1<=fl by omega)
    have hdiff:step<=Vf N x+α - (m:ℝ):=by linarith
    exact hdiff.trans (le_abs_self _)
   ·
    have hm_ge:(fl:ℝ)+2<=(m:ℝ):=by exact_mod_cast (show fl+2<=m by omega)
    have hdiff:step<=(m:ℝ) - (Vf N x+α):=by linarith
    rw [show |Vf N x+α - (m:ℝ)|=|(m:ℝ) - (Vf N x+α)| by rw [abs_sub_comm]];exact hdiff.trans (le_abs_self _)
lemma Xm (N:ℕ):(1/2:ℝ)^(Wb N)<=1/2:=by
 calc
  (1/2:ℝ)^(Wb N)<=(1/2:ℝ)^1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Km N)
  _=1/2:=pow_one _
noncomputable def Wm:ℕ->ℝ
 | 0=>1/4
 | N+1 =>
  let a:=Wm N
  let L:ℝ:=(1/2:ℝ)^(Wb N)
  let k:=Classical.choose (Wf N a L (pow_pos (by norm_num) _) (Xm N))
  a+(k:ℝ)*(L/(8*2^(tri N)))
lemma Kc (N:ℕ) :
  ((1/2:ℝ)^(Wb N))/(8*(2:ℝ)^(tri N))=(1/2:ℝ)^(Wb (N+1)):=by
 simp only [Wb,pow_add,one_div,inv_pow]
 have h1:(8:ℝ)=(2:ℝ)^3:=by norm_num
 rw [h1]
 field_simp
lemma Zq (N:ℕ) :
  Wm N<=Wm (N+1) ∧
  Wm (N+1)+(1/2:ℝ)^(Wb (N+1))<=Wm N+(1/2:ℝ)^(Wb N):=by
 set a:=Wm N
 set L:ℝ:=(1/2:ℝ)^(Wb N)
 have hspec:=Classical.choose_spec (Wf N a L (pow_pos (by norm_num) _) (Xm N))
 set k:=Classical.choose (Wf N a L (pow_pos (by norm_num) _) (Xm N))
 have hstep_eq:L/(8*(2:ℝ)^(tri N))=(1/2:ℝ)^(Wb (N+1)):=Kc N
 have hstep_pos:0 < L/(8*(2:ℝ)^(tri N)):=by
  rw [hstep_eq]; exact pow_pos (by norm_num) _
 have hdef:Wm (N+1)=a+(k:ℝ)*(L/(8*(2:ℝ)^(tri N))):=rfl
 refine ⟨?_,?_⟩
 · rw [hdef]; nlinarith [Nat.cast_nonneg (α:=ℝ) k]
 ·
  rw [hdef,← hstep_eq]
  have hk1:((k:ℝ)+1)<=(8*(2:ℝ)^(tri N)):=by
   have hlt:k < 8*2^(tri N):=hspec.1
   have:k+1<=8*2^(tri N):=Nat.succ_le_of_lt hlt
   exact_mod_cast this
  have hKpos:(0:ℝ) < 8*(2:ℝ)^(tri N):=by positivity
  have hmul:((k:ℝ)+1)*(L/(8*(2:ℝ)^(tri N)))<=L:=by
   calc
    ((k:ℝ)+1)*(L/(8*(2:ℝ)^(tri N)))
    _<=(8*(2:ℝ)^(tri N))*(L/(8*(2:ℝ)^(tri N))) :=
      mul_le_mul_of_nonneg_right hk1 hstep_pos.le
    _=L:=mul_div_cancel₀ L hKpos.ne'
  linarith
lemma Zi (m n:ℕ) :
  Wm m<=Wm n+(1/2:ℝ)^(Wb n):=by
 have hmono:Monotone Wm:=monotone_nat_of_le_succ fun k=>(Zq k).1
 have hanti:Antitone (fun k=>Wm k+(1/2:ℝ)^(Wb k)) :=
  antitone_nat_of_succ_le fun k=>(Zq k).2
 rcases le_total m n with hmn | hnm
 ·
  calc
   Wm m<=Wm n:=hmono hmn
   _<=Wm n+(1/2:ℝ)^(Wb n):=by linarith [pow_pos (by norm_num:(0:ℝ) < 1/2) (Wb n)]
 ·
  calc
   Wm m<=Wm m+(1/2:ℝ)^(Wb m):=by linarith [pow_pos (by norm_num:(0:ℝ) < 1/2) (Wb m)]
   _<=Wm n+(1/2:ℝ)^(Wb n):=hanti hnm
noncomputable def V5:ℝ:=sSup (Set.range Wm)
lemma Yt (N:ℕ) :
  Wm N<=V5∧V5<=Wm N+(1/2:ℝ)^(Wb N):=by
 have hbdd:BddAbove (Set.range Wm) :=
  ⟨Wm 0+(1/2:ℝ)^(Wb 0),by rintro _ ⟨m,rfl⟩; exact Zi m 0⟩
 refine ⟨le_csSup hbdd ⟨N,rfl⟩,csSup_le ⟨Wm 0,⟨0,rfl⟩⟩ ?_⟩
 rintro _ ⟨m,rfl⟩
 exact Zi m N
lemma alphaGood_bounds:(1/4:ℝ)<=V5∧V5<=3/4:=by
 have h:=Yt 0;simp only [Wm,Wb,pow_one] at h;constructor<;>linarith
lemma Q8 (N:ℕ) (x:Fin (tri N)->Bool) (m:ℤ) :
  (1/2:ℝ)^((N+2)^3+1)<=|Vf N x+V5 - (m:ℝ)|:=by
 set a:=Wm N
 set L:ℝ:=(1/2:ℝ)^(Wb N)
 have hspec:=Classical.choose_spec (Wf N a L (pow_pos (by norm_num) _) (Xm N))
 set k:=Classical.choose (Wf N a L (pow_pos (by norm_num) _) (Xm N))
 have hin:=Yt (N+1)
 have hstep_eq:L/(8*(2:ℝ)^(tri N))=(1/2:ℝ)^(Wb (N+1)):=Kc N
 have hdef:Wm (N+1)=a+(k:ℝ)*(L/(8*(2:ℝ)^(tri N))):=rfl
 have hα1:a+(k:ℝ)*(L/(8*(2:ℝ)^(tri N)))<=V5:=hdef ▸ hin.1
 have hα2:V5<=a+((k:ℝ)+1)*(L/(8*(2:ℝ)^(tri N))):=by
  have:=hin.2
  rw [hdef,← hstep_eq] at this;linarith
 have hdist:=hspec.2 x m V5 hα1 hα2
 rw [hstep_eq] at hdist
 have hexp:Wb (N+1)<=(N+2)^3+1:=Kt (N+1)
 exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp).trans hdist
noncomputable def muVal (N:ℕ) (x:Fin (tri N)->Bool):ℕ :=
 Nat.floor (Vf N x+V5)
lemma muVal_clique (N:ℕ) (x:Fin (tri N)->Bool) (K:Finset (Fin N))
  (hK:∀ i ∈ K,∀ j ∈ K,i≠j->Vx x i j=true) :
  K.card<=muVal N x:=by
 unfold muVal
 refine Nat.le_floor ?_
 have h1:=Y7 x K hK
 have h2:=alphaGood_bounds.1
 linarith
lemma muVal_color (N:ℕ) (x:Fin (tri N)->Bool) (q:ℕ) (col:Fin N->Fin q)
  (hcol:∀ i j:Fin N,i≠j->Vx x i j=true->col i≠col j) :
  muVal N x<=q:=by
 unfold muVal
 have h1:=Ql x q col hcol
 have h2:=alphaGood_bounds.2
 have hlt:Vf N x+V5 < (q:ℝ)+1:=by linarith
 exact Nat.lt_succ_iff.mp (Nat.floor_lt' (Nat.succ_ne_zero q) |>.mpr (by exact_mod_cast hlt))
lemma muVal_perm (N:ℕ) (x z:Fin (tri N)->Bool) (π:Equiv.Perm (Fin N))
  (hπ:∀ i j:Fin N,i≠j->Vx z (π i) (π j)=Vx x i j) :
  muVal N z=muVal N x:=by
 unfold muVal
 rw [Q6 x z π hπ]
lemma muVal_mono (N:ℕ) (x z:Fin (tri N)->Bool)
  (hm:∀ b,x b=true->z b=true) :
  muVal N x<=muVal N z:=by
 unfold muVal
 exact Nat.floor_mono (by linarith [Kr x z hm])
lemma muVal_univ (N:ℕ) (hN:1<=N)
  (x:Fin (tri N)->Bool) (z:Fin (tri (N+1))->Bool)
  (hsub:∀ i j:ℕ,i < j->j < N->Vx z i j=Vx x i j)
  (huniv:∀ i:ℕ,i < N->Vx z i N=true) :
  muVal (N+1) z=muVal N x+1:=by
 unfold muVal
 rw [Ks hN x z hsub huniv]
 have hnn:0<=Vf N x+V5:=by
  linarith [Wz hN x,alphaGood_bounds.1]
 have heq:Vf N x+1+V5=(Vf N x+V5)+1:=by ring
 rw [heq,Nat.floor_add_one hnn]
lemma muVal_iso (N:ℕ) (hN:1<=N)
  (x:Fin (tri N)->Bool) (z:Fin (tri (N+1))->Bool)
  (hsub:∀ i j:ℕ,i < j->j < N->Vx z i j=Vx x i j)
  (hiso:∀ i:ℕ,i < N->Vx z i N=false) :
  muVal (N+1) z=muVal N x:=by
 unfold muVal
 rw [K7 hN x z hsub hiso]
lemma muVal_union (N₁ N₂:ℕ)
  (x:Fin (tri N₁)->Bool) (y:Fin (tri N₂)->Bool) (z:Fin (tri (N₁+N₂))->Bool)
  (hunion:∀ i j:ℕ,i < j->j < N₁+N₂->Vx z i j =
   if j < N₁ then Vx x i j else if i < N₁ then false else Vx y (i - N₁) (j - N₁)) :
  muVal (N₁+N₂) z=max (muVal N₁ x) (muVal N₂ y):=by
 unfold muVal
 rw [Qm x y z hunion,← max_add_add_right]
 exact Monotone.map_max Nat.floor_mono
def Jo (n:ℕ) (gates:List Gate):Prop :=
 ∀ (idx:ℕ) (h:idx < gates.length),∀ w ∈ gates[idx].inputs,w < n+idx
def Comp (n k s:ℕ) (f:(Fin n->Bool)->(Fin k->Bool)):Prop :=
 ∃ (gates:List Gate) (out:Fin k->ℕ),
  FanInTwo ⟨gates,0⟩ ∧
  Jo n gates ∧
  gates.length<=s ∧
  (∀ j:Fin k,out j < n+gates.length) ∧
  ∀ (x:Fin n->Bool) (j:Fin k),
   (Circuit.wires ⟨gates,0⟩ (List.ofFn x)).getD (out j) false=f x j
lemma Jp (g₁ g₂:List Gate) (x:List Bool) :
  Circuit.wires ⟨g₁ ++ g₂,0⟩ x=Circuit.wires ⟨g₂,0⟩ (Circuit.wires ⟨g₁,0⟩ x):=by
 simp only [Circuit.wires,List.foldl_append]
lemma Jq (gates:List Gate) (x:List Bool) :
  (Circuit.wires ⟨gates,0⟩ x).length=x.length+gates.length:=by
 induction gates generalizing x with
 | nil=>simp [Circuit.wires]
 | cons g gs ih =>
  simp only [Circuit.wires,List.foldl_cons,List.length_cons] at ih ⊢
  rw [ih,List.length_append,List.length_singleton]
  omega
lemma Wn (gates:List Gate) (x:List Bool) (i:ℕ) (hi:i < x.length) :
  (Circuit.wires ⟨gates,0⟩ x).getD i false=x.getD i false:=by
 induction gates generalizing x with
 | nil=>rfl
 | cons g gs ih =>
  simp only [Circuit.wires,List.foldl_cons] at ih ⊢
  have hlt:i < (x ++ [g.op.eval (g.inputs.map fun w=>x.getD w false)]).length:=by
   rw [List.length_append,List.length_singleton]; omega
  rw [ih _ hlt]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hi]
def W4 (σ:ℕ->ℕ) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map σ⟩
lemma Qn (gates:List Gate) (w₁ y:List Bool) (σ:ℕ->ℕ)
  (hwf:Jo y.length gates)
  (hσ_lt:∀ i < y.length,σ i < w₁.length)
  (hσ_in:∀ i < y.length,w₁.getD (σ i) false=y.getD i false)
  (hσ_out:∀ j,σ (y.length+j)=w₁.length+j) :
  ∀ j < gates.length,
   (Circuit.wires ⟨gates.map (W4 σ),0⟩ w₁).getD (w₁.length+j) false =
   (Circuit.wires ⟨gates,0⟩ y).getD (y.length+j) false:=by
 induction gates generalizing w₁ y σ with
 | nil=>intro j hj; simp at hj
 | cons g gs ih =>
  intro j hj
  simp only [List.map_cons,Circuit.wires,List.foldl_cons]
  have hwf0:∀ w ∈ g.inputs,w < y.length:=by
   have h:=hwf 0 (by simp)
   simpa using h
  have hval:(W4 σ g).op.eval ((W4 σ g).inputs.map fun i=>w₁.getD i false) =
    g.op.eval (g.inputs.map fun i=>y.getD i false):=by
   dsimp only [W4];congr 1;rw [List.map_map];refine List.map_congr_left fun w hw=>?_;exact hσ_in w (hwf0 w hw)
  set b:Bool:=g.op.eval (g.inputs.map fun i=>y.getD i false)
  rw [hval]
  cases j with
  | zero =>
   have h1:(Circuit.wires ⟨gs.map (W4 σ),0⟩ (w₁ ++ [b])).getD w₁.length false =
     (w₁ ++ [b]).getD w₁.length false :=
    Wn _ _ w₁.length (by simp)
   have h2:(Circuit.wires ⟨gs,0⟩ (y ++ [b])).getD y.length false =
     (y ++ [b]).getD y.length false :=
    Wn _ _ y.length (by simp)
   change (Circuit.wires ⟨gs.map (W4 σ),0⟩ (w₁ ++ [b])).getD (w₁.length+0) false =
    (Circuit.wires ⟨gs,0⟩ (y ++ [b])).getD (y.length+0) false
   rw [Nat.add_zero,Nat.add_zero,h1,h2];simp [List.getD_eq_getElem?_getD]
  | succ j' =>
   have hwf':Jo (y ++ [b]).length gs:=by
    intro idx hidx w hw;have h:=hwf (idx+1) (by simp; omega) w (by simpa using hw);simp only [List.length_append,List.length_singleton];omega
   have hσ_lt':∀ i < (y ++ [b]).length,σ i < (w₁ ++ [b]).length:=by
    intro i hi;simp only [List.length_append,List.length_singleton] at hi ⊢
    by_cases hilt:i < y.length
    · have:=hσ_lt i hilt; omega
    ·
     have hi_eq:i=y.length:=by omega
     subst hi_eq;have hσ0:=hσ_out 0;rw [Nat.add_zero,Nat.add_zero] at hσ0;omega
   have hσ_in':∀ i < (y ++ [b]).length,(w₁ ++ [b]).getD (σ i) false=(y ++ [b]).getD i false:=by
    intro i hi;simp only [List.length_append,List.length_singleton] at hi
    by_cases hilt:i < y.length
    ·
     have h1:=hσ_in i hilt;have hlt:=hσ_lt i hilt
     simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hilt,
      List.getElem?_append_left hlt]
     simpa [List.getD_eq_getElem?_getD] using h1
    ·
     have hi_eq:i=y.length:=by omega
     subst hi_eq;have hσ0:=hσ_out 0;rw [Nat.add_zero,Nat.add_zero] at hσ0;rw [hσ0];simp [List.getD_eq_getElem?_getD]
   have hσ_out':∀ k,σ ((y ++ [b]).length+k)=(w₁ ++ [b]).length+k:=by
    intro k;simp only [List.length_append,List.length_singleton]
    have:=hσ_out (k+1)
    have h1:y.length+1+k=y.length+(k+1):=by omega
    have h2:w₁.length+1+k=w₁.length+(k+1):=by omega
    rw [h1,h2,this]
   have hrec:=ih (w₁ ++ [b]) (y ++ [b]) σ hwf' hσ_lt' hσ_in' hσ_out' j' (by simp at hj; omega);simp only [List.length_append,List.length_singleton] at hrec
   have h1:w₁.length+(j'+1)=w₁.length+1+j':=by omega
   have h2:y.length+(j'+1)=y.length+1+j':=by omega
   rw [h1,h2];exact hrec
lemma Comp.mono {n k s₁ s₂:ℕ} {f:(Fin n->Bool)->(Fin k->Bool)}
  (hs:s₁<=s₂) (h:Comp n k s₁ f):Comp n k s₂ f:=by
 rcases h with ⟨g,o,hfit,hwf,hlen,ho,hev⟩
 exact ⟨g,o,hfit,hwf,hlen.trans hs,ho,hev⟩
lemma Comp.ext {n k s:ℕ} {f g:(Fin n->Bool)->(Fin k->Bool)}
  (hfg:∀ x j,f x j=g x j) (hf:Comp n k s f):Comp n k s g:=by
 rcases hf with ⟨gs,o,hfit,hwf,hlen,ho,hev⟩
 exact ⟨gs,o,hfit,hwf,hlen,ho,fun x j=>(hev x j).trans (hfg x j)⟩
lemma Comp.id (n:ℕ):Comp n n 0 (fun x=>x):=by
 refine ⟨[],fun j=>j.val,fun g hg=>by simp at hg,fun idx h=>by simp at h,le_rfl,
  fun j=>by simp [j.isLt],fun x j=>?_⟩
 simp [Circuit.wires,List.getD_eq_getElem?_getD,j.isLt]
lemma Comp.const (n k:ℕ) (c:Fin k->Bool):Comp n k 2 (fun _=>c):=by
 let gs:List Gate:=[⟨.and,[]⟩,⟨.or,[]⟩];refine ⟨gs,fun j=>if c j then n else n+1,?_,?_,by decide,fun j=>?_,fun x j=>?_⟩
 ·
  intro g hg;simp only [gs,List.mem_cons,List.not_mem_nil,or_false] at hg;rcases hg with rfl | rfl<;>simp
 ·
  intro idx h w hw
  have:idx=0∨idx=1:=by simp [gs] at h; omega
  rcases this with rfl | rfl<;>simp [gs] at hw
 ·
  dsimp only
  split_ifs<;>simp [gs]<;>omega
 ·
  have hlen:(List.ofFn x).length=n:=List.length_ofFn
  have hw:Circuit.wires ⟨gs,0⟩ (List.ofFn x)=List.ofFn x ++ [true,false]:=by
   simp [gs,Circuit.wires,GateOp.eval]
  rw [hw];dsimp only
  cases hc:c j
  ·
   simp only [Bool.false_eq_true,↓reduceIte,List.getD_eq_getElem?_getD]
   have hge:(List.ofFn x).length<=n+1:=by omega
   rw [List.getElem?_append_right hge,hlen];simp
  ·
   simp only [↓reduceIte,List.getD_eq_getElem?_getD]
   have hge:(List.ofFn x).length<=n:=by omega
   rw [List.getElem?_append_right hge,hlen];simp
lemma Comp.proj {n k m s:ℕ} {f:(Fin n->Bool)->(Fin k->Bool)}
  (π:Fin m->Fin k) (hf:Comp n k s f) :
  Comp n m s (fun x j=>f x (π j)):=by
 rcases hf with ⟨gs,o,hfit,hwf,hlen,ho,hev⟩
 exact ⟨gs,fun j=>o (π j),hfit,hwf,hlen,fun j=>ho (π j),fun x j=>hev x (π j)⟩
lemma Comp.toHasCircuitSize {n s:ℕ} {f:(Fin n->Bool)->Bool}
  (h:Comp n 1 s (fun x _=>f x)):HasCircuitSize n f s:=by
 rcases h with ⟨gs,o,hfit,_,hlen,_,hev⟩
 refine ⟨⟨gs,o 0⟩,hfit,hlen,fun x=>hev x 0⟩
lemma Comp.comp {n k m s₁ s₂:ℕ} {f:(Fin n->Bool)->(Fin k->Bool)}
  {g:(Fin k->Bool)->(Fin m->Bool)}
  (hf:Comp n k s₁ f) (hg:Comp k m s₂ g) :
  Comp n m (s₁+s₂) (fun x=>g (f x)):=by
 rcases hf with ⟨g₁,o₁,hfit₁,hwf₁,hlen₁,ho₁,hev₁⟩
 rcases hg with ⟨g₂,o₂,hfit₂,hwf₂,hlen₂,ho₂,hev₂⟩
 let σ:ℕ->ℕ:=fun i=>if h:i < k then o₁ ⟨i,h⟩ else (n+g₁.length)+(i - k)
 let gates:=g₁ ++ g₂.map (W4 σ)
 refine ⟨gates,fun j=>σ (o₂ j),?_,?_,?_,?_,?_⟩
 ·
  intro gate hmem
  simp only [gates,List.mem_append,List.mem_map] at hmem
  rcases hmem with h1 | ⟨gate₂,h2,rfl⟩
  · exact hfit₁ gate h1
  ·
   obtain ⟨hop,hlen⟩:=hfit₂ gate₂ h2;exact ⟨hop,by simp [W4,hlen]⟩
 ·
  intro idx hidx w hw
  simp only [gates,List.length_append,List.length_map] at hidx
  by_cases h1:idx < g₁.length
  ·
   have hget:gates[idx]=g₁[idx]:=List.getElem_append_left h1;rw [hget] at hw;exact hwf₁ idx h1 w hw
  ·
   have h2:idx - g₁.length < g₂.length:=by omega
   have hget:gates[idx]=W4 σ (g₂[idx - g₁.length]):=by
    dsimp only [gates];rw [List.getElem_append_right (by omega),List.getElem_map]
   rw [hget] at hw;simp only [W4,List.mem_map] at hw;rcases hw with ⟨u,hu,rfl⟩;have hu_lt:=hwf₂ (idx - g₁.length) h2 u hu;dsimp only [σ]
   split_ifs with huk
   · exact (ho₁ ⟨u,huk⟩).trans_le (by omega)
   · omega
 · simp only [gates,List.length_append,List.length_map]; omega
 ·
  intro j
  have ho:=ho₂ j
  simp only [gates,List.length_append,List.length_map]
  dsimp only [σ]
  split_ifs with hlt
  · exact (ho₁ ⟨o₂ j,hlt⟩).trans_le (by omega)
  · omega
 ·
  intro x j
  dsimp only [gates]
  rw [Jp]
  set w₁:=Circuit.wires ⟨g₁,0⟩ (List.ofFn x)
  have hw₁_len:w₁.length=n+g₁.length:=by
   rw [Jq,List.length_ofFn]
  have hσ_lt:∀ i < (List.ofFn (f x)).length,σ i < w₁.length:=by
   intro i hi;rw [List.length_ofFn] at hi;simp only [σ,hi,↓reduceDIte,hw₁_len];exact ho₁ ⟨i,hi⟩
  have hσ_in:∀ i < (List.ofFn (f x)).length,w₁.getD (σ i) false=(List.ofFn (f x)).getD i false:=by
   intro i hi;rw [List.length_ofFn] at hi;simp only [σ,hi,↓reduceDIte];rw [hev₁ x ⟨i,hi⟩];simp [List.getD_eq_getElem?_getD,hi]
  have hσ_out:∀ r,σ ((List.ofFn (f x)).length+r)=w₁.length+r:=by
   intro r;rw [List.length_ofFn,hw₁_len]
   have hnot:¬ (k+r < k):=by omega
   simp only [σ,hnot,↓reduceDIte,Nat.add_sub_cancel_left]
  have ho:=ho₂ j
  by_cases hlt:o₂ j < k
  ·
   have hσlt:σ (o₂ j) < w₁.length:=by
    simp only [σ,hlt,↓reduceDIte,hw₁_len]; exact ho₁ ⟨o₂ j,hlt⟩
   rw [Wn _ _ _ hσlt];have h1:=hσ_in (o₂ j) (by rw [List.length_ofFn]; exact hlt);have h2:=Wn g₂ (List.ofFn (f x)) (o₂ j) (by rw [List.length_ofFn]; exact hlt);rw [h1,← h2,hev₂ (f x) j]
  ·
   set r:=o₂ j - k
   have hr:r < g₂.length:=by omega
   have hσ_eq:σ (o₂ j)=w₁.length+r:=by
    simp only [σ,hlt,↓reduceDIte,hw₁_len,r]
   have hwf₂':Jo (List.ofFn (f x)).length g₂:=by rwa [List.length_ofFn]
   have hrem:=Qn g₂ w₁ (List.ofFn (f x)) σ hwf₂' hσ_lt hσ_in hσ_out r hr;rw [hσ_eq,hrem,List.length_ofFn]
   have ho_eq:k+r=o₂ j:=by omega
   rw [ho_eq,hev₂ (f x) j]
lemma Comp.pair {n k₁ k₂ s₁ s₂:ℕ}
  {f₁:(Fin n->Bool)->(Fin k₁->Bool)}
  {f₂:(Fin n->Bool)->(Fin k₂->Bool)}
  (h₁:Comp n k₁ s₁ f₁) (h₂:Comp n k₂ s₂ f₂) :
  Comp n (k₁+k₂) (s₁+s₂) (fun x=>Fin.append (f₁ x) (f₂ x)):=by
 rcases h₁ with ⟨g₁,o₁,hfit₁,hwf₁,hlen₁,ho₁,hev₁⟩
 rcases h₂ with ⟨g₂,o₂,hfit₂,hwf₂,hlen₂,ho₂,hev₂⟩
 let σ:ℕ->ℕ:=fun i=>if i < n then i else (n+g₁.length)+(i - n)
 let gates:=g₁ ++ g₂.map (W4 σ)
 refine ⟨gates,Fin.addCases o₁ (fun j₂=>σ (o₂ j₂)),?_,?_,?_,?_,?_⟩
 ·
  intro gate hmem
  simp only [gates,List.mem_append,List.mem_map] at hmem
  rcases hmem with h1 | ⟨gate₂,h2,rfl⟩
  · exact hfit₁ gate h1
  ·
   obtain ⟨hop,hlen⟩:=hfit₂ gate₂ h2;exact ⟨hop,by simp [W4,hlen]⟩
 ·
  intro idx hidx w hw
  simp only [gates,List.length_append,List.length_map] at hidx
  by_cases h1:idx < g₁.length
  ·
   have hget:gates[idx]=g₁[idx]:=List.getElem_append_left h1;rw [hget] at hw;exact hwf₁ idx h1 w hw
  ·
   have h2:idx - g₁.length < g₂.length:=by omega
   have hget:gates[idx]=W4 σ (g₂[idx - g₁.length]):=by
    dsimp only [gates];rw [List.getElem_append_right (by omega),List.getElem_map]
   rw [hget] at hw;simp only [W4,List.mem_map] at hw;rcases hw with ⟨u,hu,rfl⟩;have hu_lt:=hwf₂ (idx - g₁.length) h2 u hu;dsimp only [σ]
   split_ifs<;>omega
 · simp only [gates,List.length_append,List.length_map]; omega
 ·
  intro j
  simp only [gates,List.length_append,List.length_map]
  refine Fin.addCases (fun j₁=>?_) (fun j₂=>?_) j
  · simp only [Fin.addCases_left]; exact (ho₁ j₁).trans_le (by omega)
  ·
   simp only [Fin.addCases_right,σ]
   have:=ho₂ j₂
   split_ifs<;>omega
 ·
  intro x j
  dsimp only [gates]
  rw [Jp]
  set w₁:=Circuit.wires ⟨g₁,0⟩ (List.ofFn x)
  have hw₁_len:w₁.length=n+g₁.length:=by rw [Jq,List.length_ofFn]
  refine Fin.addCases (fun j₁=>?_) (fun j₂=>?_) j
  ·
   simp only [Fin.addCases_left,Fin.append_left];have ho:=ho₁ j₁;rw [Wn _ _ _ (by omega)];exact hev₁ x j₁
  ·
   simp only [Fin.addCases_right,Fin.append_right]
   have hσ_lt:∀ i < (List.ofFn x).length,σ i < w₁.length:=by
    intro i hi; rw [List.length_ofFn] at hi; simp only [σ,hi,↓reduceIte,hw₁_len]; omega
   have hσ_in:∀ i < (List.ofFn x).length,w₁.getD (σ i) false=(List.ofFn x).getD i false:=by
    intro i hi
    have hi':i < n:=by rwa [List.length_ofFn] at hi
    simp only [σ,hi',↓reduceIte];exact Wn g₁ (List.ofFn x) i hi
   have hσ_out:∀ r,σ ((List.ofFn x).length+r)=w₁.length+r:=by
    intro r; rw [List.length_ofFn,hw₁_len]
    have hnot:¬ (n+r < n):=by omega
    simp only [σ,hnot,↓reduceIte,Nat.add_sub_cancel_left]
   have ho:=ho₂ j₂
   by_cases hlt:o₂ j₂ < n
   ·
    have hσlt:σ (o₂ j₂) < w₁.length:=by simp only [σ,hlt,↓reduceIte,hw₁_len]; omega
    rw [Wn _ _ _ hσlt];have h1:=hσ_in (o₂ j₂) (by rw [List.length_ofFn]; exact hlt);have h2:=Wn g₂ (List.ofFn x) (o₂ j₂) (by rw [List.length_ofFn]; exact hlt);rw [h1,← h2,hev₂ x j₂]
   ·
    set r:=o₂ j₂ - n
    have hr:r < g₂.length:=by omega
    have hσ_eq:σ (o₂ j₂)=w₁.length+r:=by simp only [σ,hlt,↓reduceIte,hw₁_len,r]
    have hwf₂':Jo (List.ofFn x).length g₂:=by rwa [List.length_ofFn]
    have hrem:=Qn g₂ w₁ (List.ofFn x) σ hwf₂' hσ_lt hσ_in hσ_out r hr;rw [hσ_eq,hrem,List.length_ofFn]
    have ho_eq:n+r=o₂ j₂:=by omega
    rw [ho_eq,hev₂ x j₂]
def V2 {k:ℕ}:(T:ℕ)->((i:Fin T)->(Fin k->Bool)->(Fin k->Bool)) ->
  (Fin k->Bool)->(Fin k->Bool)
 | 0,_,x=>x
 | T+1,step,x=>step (Fin.last T) (V2 T (fun i=>step i.castSucc) x)
lemma Comp.y8 {k s:ℕ} :
  ∀ (T:ℕ) (step:(i:Fin T)->(Fin k->Bool)->(Fin k->Bool)),
   (∀ i:Fin T,Comp k k s (step i)) ->
   Comp k k (T*s) (V2 T step)
 | 0,_,_=>by simp only [Nat.zero_mul,V2]; exact Comp.id k
 | T+1,step,hstep=>by
  have hprev:=Comp.y8 T (fun i=>step i.castSucc) (fun i=>hstep i.castSucc);have hlast:=hstep (Fin.last T);have hcomp:=Comp.comp hprev hlast;exact Comp.mono (by rw [Nat.succ_mul]) hcomp
lemma Comp.y9:Comp 2 1 1 (fun x _=>x 0 && x 1):=by
 refine ⟨[⟨.and,[0,1]⟩],fun _=>2,?_,?_,le_rfl,fun _=>by simp,fun x _=>?_⟩
 · intro g hg; simp at hg; subst hg; simp
 ·
  intro idx h w hw; have:idx=0:=by simp at h; omega
  subst this; simp at hw; omega
 · simp [Circuit.wires,GateOp.eval,List.getD_eq_getElem?_getD]
lemma Comp.or1:Comp 2 1 1 (fun x _=>x 0 || x 1):=by
 refine ⟨[⟨.or,[0,1]⟩],fun _=>2,?_,?_,le_rfl,fun _=>by simp,fun x _=>?_⟩
 · intro g hg; simp at hg; subst hg; simp
 ·
  intro idx h w hw; have:idx=0:=by simp at h; omega
  subst this; simp at hw; omega
 · simp [Circuit.wires,GateOp.eval,List.getD_eq_getElem?_getD]
lemma Comp.x0:Comp 1 1 1 (fun x _=>!(x 0)):=by
 refine ⟨[⟨.not,[0]⟩],fun _=>1,?_,?_,le_rfl,fun _=>by simp,fun x _=>?_⟩
 · intro g hg; simp at hg; subst hg; simp
 ·
  intro idx h w hw; have:idx=0:=by simp at h; omega
  subst this; simp at hw; omega
 · simp [Circuit.wires,GateOp.eval,List.getD_eq_getElem?_getD]
lemma Comp.x1:Comp 3 1 4 (fun x _=>if x 0 then x 1 else x 2):=by
 refine ⟨[⟨.not,[0]⟩,⟨.and,[0,1]⟩,⟨.and,[3,2]⟩,⟨.or,[4,5]⟩],fun _=>6,
  ?_,?_,le_rfl,fun _=>by simp,fun x _=>?_⟩
 ·
  intro g hg; simp only [List.mem_cons,List.not_mem_nil,or_false] at hg;rcases hg with rfl | rfl | rfl | rfl<;>simp
 ·
  intro idx h w hw
  have:idx=0∨idx=1∨idx=2∨idx=3:=by simp at h; omega
  rcases this with rfl | rfl | rfl | rfl<;>simp at hw<;>omega
 ·
  cases h0:x 0<;>cases h1:x 1<;>cases h2:x 2 <;>
   simp [Circuit.wires,GateOp.eval,List.getD_eq_getElem?_getD,h0,h1,h2]
lemma Comp.x2:Comp 2 1 5 (fun x _=>xor (x 0) (x 1)):=by
 refine ⟨[⟨.not,[0]⟩,⟨.not,[1]⟩,⟨.and,[0,3]⟩,⟨.and,[2,1]⟩,⟨.or,[4,5]⟩],fun _=>6,
  ?_,?_,le_rfl,fun _=>by simp,fun x _=>?_⟩
 ·
  intro g hg; simp only [List.mem_cons,List.not_mem_nil,or_false] at hg;rcases hg with rfl | rfl | rfl | rfl | rfl<;>simp
 ·
  intro idx h w hw
  have:idx=0∨idx=1∨idx=2∨idx=3∨idx=4:=by simp at h; omega
  rcases this with rfl | rfl | rfl | rfl | rfl<;>simp at hw<;>omega
 ·
  cases h0:x 0<;>cases h1:x 1 <;>
   simp [Circuit.wires,GateOp.eval,List.getD_eq_getElem?_getD,h0,h1]
lemma Comp.bit {n s₁ s₂:ℕ} {a b:(Fin n->Bool)->Bool}
  (ha:Comp n 1 s₁ (fun x _=>a x)) (hb:Comp n 1 s₂ (fun x _=>b x)) :
  Comp n 1 (s₁+s₂+1) (fun x _=>a x && b x) ∧
  Comp n 1 (s₁+s₂+1) (fun x _=>a x || b x) ∧
  Comp n 1 (s₁+s₂+5) (fun x _=>xor (a x) (b x)):=by
 have hp:Comp n 2 (s₁+s₂) (fun x=>Fin.append (fun _:Fin 1=>a x) (fun _:Fin 1=>b x)) :=
  Comp.pair ha hb
 have h0:∀ x,Fin.append (fun _:Fin 1=>a x) (fun _:Fin 1=>b x) 0=a x:=fun x =>
  Fin.append_left (fun _:Fin 1=>a x) (fun _:Fin 1=>b x) 0
 have h1:∀ x,Fin.append (fun _:Fin 1=>a x) (fun _:Fin 1=>b x) 1=b x:=fun x =>
  Fin.append_right (fun _:Fin 1=>a x) (fun _:Fin 1=>b x) 0
 refine ⟨?_,?_,?_⟩
 · exact Comp.ext (fun x _=>by rw [h0 x,h1 x]) (Comp.comp hp Comp.y9)
 · exact Comp.ext (fun x _=>by rw [h0 x,h1 x]) (Comp.comp hp Comp.or1)
 · exact Comp.ext (fun x _=>by rw [h0 x,h1 x]) (Comp.comp hp Comp.x2)
lemma Comp.x3 {n s:ℕ} {a:(Fin n->Bool)->Bool}
  (ha:Comp n 1 s (fun x _=>a x)) :
  Comp n 1 (s+1) (fun x _=>!(a x)) :=
 Comp.ext (fun x _=>rfl) (Comp.comp ha Comp.x0)
lemma Comp.x4 {n sc s₁ s₂:ℕ} {c a b:(Fin n->Bool)->Bool}
  (hc:Comp n 1 sc (fun x _=>c x))
  (ha:Comp n 1 s₁ (fun x _=>a x))
  (hb:Comp n 1 s₂ (fun x _=>b x)) :
  Comp n 1 (sc+s₁+s₂+4) (fun x _=>if c x then a x else b x):=by
 have h1:=Comp.pair (Comp.pair hc ha) hb
 have h2:=Comp.comp h1 Comp.x1
 refine Comp.ext (fun x _=>?_) h2
 simp only [Fin.append]
 rfl
lemma Comp.x5 {n s:ℕ} :
  ∀ (k:ℕ) (f:Fin k->(Fin n->Bool)->Bool),
   (∀ j:Fin k,Comp n 1 s (fun x _=>f j x)) ->
   Comp n k (k*s) (fun x j=>f j x)
 | 0,_,_=>by
  refine ⟨[],fun j=>Fin.elim0 j,fun g hg=>by simp at hg,fun idx h=>by simp at h,
   Nat.zero_le _,fun j=>Fin.elim0 j,fun _ j=>Fin.elim0 j⟩
 | k+1,f,hf=>by
  have hprev:=Comp.x5 k (fun j=>f j.castSucc) (fun j=>hf j.castSucc);have hlast:=hf (Fin.last k);have hp:=Comp.pair hprev hlast;refine Comp.ext (fun x j=>?_) (Comp.mono (by rw [Nat.succ_mul]) hp);refine Fin.lastCases ?_ (fun j'=>?_) j
  ·
   change Fin.append (fun i:Fin k=>f i.castSucc x) (fun _:Fin 1=>f (Fin.last k) x) (Fin.natAdd k 0)=_;rw [Fin.append_right]
  ·
   change Fin.append (fun i:Fin k=>f i.castSucc x) (fun _:Fin 1=>f (Fin.last k) x) (Fin.castAdd 1 j')=_;rw [Fin.append_left]
lemma Comp.x6 {n k sc s₁ s₂:ℕ}
  {c:(Fin n->Bool)->Bool} {a b:(Fin n->Bool)->(Fin k->Bool)}
  (hc:Comp n 1 sc (fun x _=>c x))
  (ha:Comp n k s₁ a) (hb:Comp n k s₂ b) :
  Comp n k (sc+s₁+s₂+4*k) (fun x j=>if c x then a x j else b x j):=by
 have hpack:=Comp.pair (Comp.pair hc ha) hb
 have hmux:Comp (1+k+k) k (4*k) (fun y j =>
   if y (Fin.castAdd k (Fin.castAdd k 0)) then
    y (Fin.castAdd k (Fin.natAdd 1 j))
   else
    y (Fin.natAdd (1+k) j)):=by
  have htab:=Comp.x5 k (s:=4)
   (fun j y=>if y (Fin.castAdd k (Fin.castAdd k 0)) then
    y (Fin.castAdd k (Fin.natAdd 1 j))
   else
    y (Fin.natAdd (1+k) j))
   (fun j=>by
    let π:Fin 3->Fin (1+k+k):=fun i =>
     match i.val with
     | 0=>Fin.castAdd k (Fin.castAdd k 0)
     | 1=>Fin.castAdd k (Fin.natAdd 1 j)
     | _=>Fin.natAdd (1+k) j
    have hp:Comp (1+k+k) 3 0 (fun y i=>y (π i)):=Comp.proj π (Comp.id _)
    exact Comp.mono (by omega) (Comp.comp hp Comp.x1))
  exact Comp.mono (by rw [Nat.mul_comm]) htab
 refine Comp.ext (fun x j=>?_) (Comp.comp hpack hmux)
 simp only [Fin.append_left,Fin.append_right]
lemma Vk {m n:ℕ} (u:Fin m->Bool) (v:Fin n->Bool) :
  (fun i:Fin m=>Fin.append u v (Fin.castAdd n i))=u :=
 funext (fun i=>Fin.append_left u v i)
lemma Vj {m n:ℕ} (u:Fin m->Bool) (v:Fin n->Bool) :
  (fun i:Fin n=>Fin.append u v (Fin.natAdd m i))=v :=
 funext (fun i=>Fin.append_right u v i)
lemma Zj {B:ℕ} (x:Fin (B+B)->Bool) :
  x=Fin.append (fun j:Fin B=>x (Fin.castAdd B j)) (fun j:Fin B=>x (Fin.natAdd B j)):=by
 funext k
 refine Fin.addCases (fun j=>?_) (fun j=>?_) k
 · rw [Fin.append_left]
 · rw [Fin.append_right]
lemma Comp.x7 {n k s:ℕ} :
  ∀ (m:ℕ) (f:Fin m->(Fin n->Bool)->(Fin k->Bool)),
   (∀ i:Fin m,Comp n k s (f i)) ->
   Comp n (m*k) (m*s) (fun x idx =>
    f ⟨idx.val/k,Nat.div_lt_of_lt_mul (Nat.mul_comm m k ▸ idx.isLt)⟩ x
     ⟨idx.val % k,Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hk0=>by
      have hlt:(idx:ℕ) < m*k:=idx.isLt
      simp only [hk0,Nat.mul_zero] at hlt; omega))⟩)
 | 0,_,_=>by
  refine ⟨[],fun j=>Fin.elim0 (by simpa using j),fun g hg=>by simp at hg,
   fun idx h=>by simp at h,Nat.zero_le _,fun j=>Fin.elim0 (by simpa using j),
   fun _ j=>Fin.elim0 (by simpa using j)⟩
 | m+1,f,hf=>by
  have hprev:=Comp.x7 m (fun i=>f i.castSucc) (fun i=>hf i.castSucc);have hlast:=hf (Fin.last m);have hp:=Comp.pair hprev hlast;let castEq:Fin ((m+1)*k) ≃ Fin (m*k+k):=finCongr (Nat.succ_mul m k);have hproj:=Comp.proj castEq hp
  refine Comp.ext (fun x idx=>?_) (Comp.mono (by rw [Nat.succ_mul]) hproj)
  by_cases hk0:k=0
  · exfalso; have hlt:(idx:ℕ) < (m+1)*k:=idx.isLt; simp only [hk0,Nat.mul_zero] at hlt; omega
  have hkpos:0 < k:=Nat.pos_of_ne_zero hk0
  set v:ℕ:=idx.val with hv
  have hv_lt:v < (m+1)*k:=idx.isLt
  by_cases hlt:v < m*k
  ·
   have hcast:castEq idx=Fin.castAdd k ⟨v,hlt⟩:=Fin.ext rfl;rw [hcast,Fin.append_left];rfl
  ·
   have hge:m*k<=v:=Nat.le_of_not_lt hlt
   have hsub:v - m*k < k:=by
    have:(m+1)*k=m*k+k:=Nat.succ_mul m k
    omega
   have hcast:castEq idx=Fin.natAdd (m*k) ⟨v - m*k,hsub⟩:=by
    apply Fin.ext; simp [castEq,hv]; omega
   rw [hcast,Fin.append_right]
   have h1:v=(v - m*k)+k*m:=by
    have:k*m=m*k:=Nat.mul_comm k m
    omega
   have hdiv:v/k=m:=by
    rw [h1,Nat.add_mul_div_left _ _ hkpos,Nat.div_eq_of_lt hsub,Nat.zero_add]
   have hmod:v % k=v - m*k:=by
    conv_lhs=>rw [h1]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hsub]
   congr 1
   · apply Fin.ext; exact hdiv.symm
   · apply Fin.ext; exact hmod.symm
def Vc {B:ℕ} (v:Fin B->Bool):ℕ :=
 ∑ i:Fin B,if v i then 2^(i:ℕ) else 0
lemma y4 (v:Fin 0->Bool):Vc v=0:=rfl
lemma W2 {B:ℕ} (v:Fin (B+1)->Bool) :
  Vc v=Vc (fun i:Fin B=>v i.castSucc) +
   (if v (Fin.last B) then 2^B else 0):=by
 unfold Vc
 rw [Fin.sum_univ_castSucc]
 simp only [Fin.val_castSucc,Fin.val_last]
lemma Xr {B:ℕ} (v:Fin B->Bool):Vc v < 2^B:=by
 induction B with
 | zero=>simp [Vc]
 | succ B ih =>
  rw [W2,pow_succ];have h:=ih (fun i:Fin B=>v i.castSucc)
  cases v (Fin.last B)<;>simp<;>omega
def Yw (B:ℕ) (a:ℕ):Fin B->Bool :=
 fun i=>a.testBit (i:ℕ)
lemma Xk:∀ (B a:ℕ),Vc (Yw B a)=a % 2^B
 | 0,a=>by simp [Vc,pow_zero,Nat.mod_one]
 | B+1,a=>by
  rw [W2];have ih:=Xk B a;have h1:(fun i:Fin B=>Yw (B+1) a i.castSucc)=Yw B a:=rfl;rw [h1,ih]
  have htest:Yw (B+1) a (Fin.last B)=decide ((a/2^B) % 2=1):=by
   simp only [Yw,Fin.val_last,Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.one_and_eq_mod_two];have hlt:(a/2^B) % 2 < 2:=Nat.mod_lt _ (by omega);rcases (by omega:(a/2^B) % 2=0∨(a/2^B) % 2=1) with h0 | h1'
   · simp [h0]
   · simp [h1']
  rw [htest]
  have hmod:a % 2^(B+1)=a % 2^B+2^B*((a/2^B) % 2):=by
   have hdiv1:=Nat.div_add_mod a (2^B);have hdiv2:=Nat.div_add_mod (a/2^B) 2;have hlt1:a % 2^B < 2^B:=Nat.mod_lt _ (Nat.pow_pos (by omega));have hlt2:(a/2^B) % 2 < 2:=Nat.mod_lt _ (by omega)
   have hlt3:a % 2^B+2^B*((a/2^B) % 2) < 2^(B+1):=by
    rw [pow_succ]; nlinarith
   have hdecomp:a=2^(B+1)*((a/2^B)/2)+(a % 2^B+2^B*((a/2^B) % 2)):=by
    rw [pow_succ]; nlinarith
   conv_lhs=>rw [hdecomp]
   rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hlt3]
  rw [hmod];have hlt2:(a/2^B) % 2 < 2:=Nat.mod_lt _ (by omega);rcases (by omega:(a/2^B) % 2=0∨(a/2^B) % 2=1) with h0 | h1'
  · simp [h0]
  · simp [h1']
lemma Zp {B a:ℕ} (ha:a < 2^B) :
  Vc (Yw B a)=a:=by
 rw [Xk,Nat.mod_eq_of_lt ha]
def Wx:(B:ℕ)->(Fin (B+B+1)->Bool)->(Fin (B+1)->Bool)
 | 0,x=>fun _=>x 0
 | B+1,x =>
  let a:Fin (B+1)->Bool:=fun i=>x (Fin.castAdd 1 (Fin.castAdd (B+1) i))
  let b:Fin (B+1)->Bool:=fun i=>x (Fin.castAdd 1 (Fin.natAdd (B+1) i))
  let cin:Bool:=x (Fin.natAdd (B+1+(B+1)) 0)
  let subIn:Fin (B+B+1)->Bool :=
   Fin.append (Fin.append (fun i:Fin B=>a i.castSucc) (fun i:Fin B=>b i.castSucc)) (fun _=>cin)
  let prev:=Wx B subIn
  let cmid:=prev (Fin.last B)
  let atop:=a (Fin.last B)
  let btop:=b (Fin.last B)
  let st:=xor (xor atop btop) cmid
  let cout:=(atop && btop) || (cmid && (atop || btop))
  Fin.snoc (Fin.snoc (fun i:Fin B=>prev i.castSucc) st) cout
lemma Z6:∀ (B:ℕ) (a b:Fin B->Bool) (cin:Bool),
  let res:=Wx B (Fin.append (Fin.append a b) (fun _=>cin))
  Vc (fun i:Fin B=>res i.castSucc)+(if res (Fin.last B) then 2^B else 0) =
   Vc a+Vc b+(if cin then 1 else 0)
 | 0,a,b,cin=>by
  simp [Wx,Vc]
  cases cin<;>rfl
 | B+1,a,b,cin=>by
  dsimp only;have ih:=Z6 B (fun i=>a i.castSucc) (fun i=>b i.castSucc) cin
  set res:=Wx (B+1) (Fin.append (Fin.append a b) (fun _=>cin))
  have hsub:∀ i:Fin (B+1),Fin.append (Fin.append a b) (fun _=>cin) (Fin.castAdd 1 (Fin.castAdd (B+1) i))=a i:=by
   intro i; exact (Fin.append_left (Fin.append a b) (fun _=>cin) (Fin.castAdd (B+1) i)).trans (Fin.append_left a b i)
  have hsub2:∀ i:Fin (B+1),Fin.append (Fin.append a b) (fun _=>cin) (Fin.castAdd 1 (Fin.natAdd (B+1) i))=b i:=by
   intro i; exact (Fin.append_left (Fin.append a b) (fun _=>cin) (Fin.natAdd (B+1) i)).trans (Fin.append_right a b i)
  have hcin:Fin.append (Fin.append a b) (fun _=>cin) (Fin.natAdd (B+1+(B+1)) (0:Fin 1))=cin:=by
   exact Fin.append_right (Fin.append a b) (fun _=>cin) (0:Fin 1)
  set prev:=Wx B (Fin.append (Fin.append (fun i:Fin B=>a i.castSucc) (fun i:Fin B=>b i.castSucc)) (fun _=>cin))
  have hres_eq:res=Fin.snoc (Fin.snoc (fun i:Fin B=>prev i.castSucc)
    (xor (xor (a (Fin.last B)) (b (Fin.last B))) (prev (Fin.last B))))
    ((a (Fin.last B) && b (Fin.last B)) || (prev (Fin.last B) && (a (Fin.last B) || b (Fin.last B)))):=by
   change Wx (B+1) _=_;unfold Wx;dsimp only;simp only [hsub,hsub2,hcin];rfl
  rw [hres_eq]
  have hcast:(fun i:Fin (B+1) =>
    Fin.snoc (α:=fun _=>Bool) (Fin.snoc (α:=fun _=>Bool) (fun j:Fin B=>prev j.castSucc)
     (xor (xor (a (Fin.last B)) (b (Fin.last B))) (prev (Fin.last B))))
     ((a (Fin.last B) && b (Fin.last B)) || (prev (Fin.last B) && (a (Fin.last B) || b (Fin.last B)))) i.castSucc) =
    Fin.snoc (α:=fun _=>Bool) (fun j:Fin B=>prev j.castSucc)
     (xor (xor (a (Fin.last B)) (b (Fin.last B))) (prev (Fin.last B))):=by
   funext i; exact Fin.snoc_castSucc _ _ i
  rw [hcast,Fin.snoc_last,W2,W2 a,W2 b,Fin.snoc_last]
  have hlo:(fun i:Fin B=>Fin.snoc (α:=fun _=>Bool) (fun j:Fin B=>prev j.castSucc)
    (xor (xor (a (Fin.last B)) (b (Fin.last B))) (prev (Fin.last B))) i.castSucc) =
    (fun j:Fin B=>prev j.castSucc):=by
   funext i; exact Fin.snoc_castSucc _ _ i
  rw [hlo,pow_succ]
  cases ha:a (Fin.last B)<;>cases hb:b (Fin.last B)<;>cases hc:prev (Fin.last B) <;>
   simp [ha,hb,hc] at ih ⊢<;>omega
lemma Z7:∀ B:ℕ,Comp (B+B+1) (B+1) (16*B) (Wx B)
 | 0=>Comp.ext (fun _ j=>by fin_cases j; rfl) (Comp.id (0+1))
 | B+1=>by
  let πsub:Fin (B+B+1)->Fin (B+1+(B+1)+1) :=
   Fin.addCases (Fin.addCases (fun i=>Fin.castAdd 1 (Fin.castAdd (B+1) i.castSucc))
    (fun i=>Fin.castAdd 1 (Fin.natAdd (B+1) i.castSucc)))
    (fun _=>Fin.natAdd (B+1+(B+1)) 0)
  have hprev:Comp (B+1+(B+1)+1) (B+1) (16*B)
    (fun x=>Wx B (fun j=>x (πsub j))) :=
   Comp.mono (by omega) (Comp.comp (Comp.proj πsub (Comp.id _)) (Z7 B))
  have hat:Comp (B+1+(B+1)+1) 1 0
    (fun x _=>x (Fin.castAdd 1 (Fin.castAdd (B+1) (Fin.last B)))) :=
   Comp.proj (fun _=>Fin.castAdd 1 (Fin.castAdd (B+1) (Fin.last B))) (Comp.id _)
  have hbt:Comp (B+1+(B+1)+1) 1 0
    (fun x _=>x (Fin.castAdd 1 (Fin.natAdd (B+1) (Fin.last B)))) :=
   Comp.proj (fun _=>Fin.castAdd 1 (Fin.natAdd (B+1) (Fin.last B))) (Comp.id _)
  have hpack:Comp (B+1+(B+1)+1) ((B+1)+2) (16*B)
    (fun x=>Fin.append (Wx B (fun j=>x (πsub j)))
     (Fin.append (fun _:Fin 1=>x (Fin.castAdd 1 (Fin.castAdd (B+1) (Fin.last B))))
      (fun _:Fin 1=>x (Fin.castAdd 1 (Fin.natAdd (B+1) (Fin.last B)))))) :=
   Comp.mono (by omega) (Comp.pair hprev (Comp.pair hat hbt))
  have hstep:Comp ((B+1)+2) (B+2) 16 (fun y =>
    let cmid:=y (Fin.castAdd 2 (Fin.last B))
    let atop:=y (Fin.natAdd (B+1) 0)
    let btop:=y (Fin.natAdd (B+1) 1)
    Fin.snoc (Fin.snoc (fun i:Fin B=>y (Fin.castAdd 2 i.castSucc)) (xor (xor atop btop) cmid))
     ((atop && btop) || (cmid && (atop || btop)))):=by
   have hlo:Comp ((B+1)+2) B 0 (fun y i=>y (Fin.castAdd 2 i.castSucc)) :=
    Comp.proj (fun i=>Fin.castAdd 2 i.castSucc) (Comp.id _)
   have hcm:Comp ((B+1)+2) 1 0 (fun y _=>y (Fin.castAdd 2 (Fin.last B))) :=
    Comp.proj (fun _=>Fin.castAdd 2 (Fin.last B)) (Comp.id _)
   have ha1:Comp ((B+1)+2) 1 0 (fun y _=>y (Fin.natAdd (B+1) 0)) :=
    Comp.proj (fun _=>Fin.natAdd (B+1) 0) (Comp.id _)
   have hb1:Comp ((B+1)+2) 1 0 (fun y _=>y (Fin.natAdd (B+1) 1)) :=
    Comp.proj (fun _=>Fin.natAdd (B+1) 1) (Comp.id _)
   have haxb:=(Comp.bit ha1 hb1).2.2;have hst:=(Comp.bit haxb hcm).2.2;have hab:=(Comp.bit ha1 hb1).1;have haob:=(Comp.bit ha1 hb1).2.1;have hcab:=(Comp.bit hcm haob).1;have hcout:=(Comp.bit hab hcab).2.1
   have hcomb:=Comp.pair (Comp.pair hlo hst) hcout;refine Comp.ext (fun y j=>?_) (Comp.mono (by omega) hcomb);refine Fin.lastCases ?_ (fun j'=>?_) j
   ·
    rw [Fin.snoc_last];change Fin.append _ _ (Fin.natAdd (B+1) 0)=_;rw [Fin.append_right]
   ·
    rw [Fin.snoc_castSucc];change Fin.append _ _ (Fin.castAdd 1 j')=_;rw [Fin.append_left];refine Fin.lastCases ?_ (fun j''=>?_) j'
    ·
     rw [Fin.snoc_last];change Fin.append _ _ (Fin.natAdd B 0)=_;rw [Fin.append_right]
    ·
     rw [Fin.snoc_castSucc];change Fin.append _ _ (Fin.castAdd 1 j'')=_;rw [Fin.append_left]
  refine Comp.ext (fun x j=>?_) (Comp.mono (by omega) (Comp.comp hpack hstep))
  have hπ:(fun j:Fin (B+B+1)=>x (πsub j)) =
    Fin.append (Fin.append (fun i:Fin B=>x (Fin.castAdd 1 (Fin.castAdd (B+1) i.castSucc)))
     (fun i:Fin B=>x (Fin.castAdd 1 (Fin.natAdd (B+1) i.castSucc))))
     (fun _=>x (Fin.natAdd (B+1+(B+1)) 0)):=by
   funext idx;refine Fin.addCases (fun i1=>?_) (fun i2=>?_) idx
   ·
    rw [Fin.append_left];dsimp only [πsub];rw [Fin.addCases_left];refine Fin.addCases (fun j1=>?_) (fun j2=>?_) i1
    · rw [Fin.append_left,Fin.addCases_left]
    · rw [Fin.append_right,Fin.addCases_right]
   · simp only [Fin.append_right,πsub,Fin.addCases_right]
  have h0:Fin.append (fun _:Fin 1=>x (Fin.castAdd 1 (Fin.castAdd (B+1) (Fin.last B))))
    (fun _:Fin 1=>x (Fin.castAdd 1 (Fin.natAdd (B+1) (Fin.last B)))) 0 =
    x (Fin.castAdd 1 (Fin.castAdd (B+1) (Fin.last B))) :=
   Fin.append_left _ _ 0
  have h1:Fin.append (fun _:Fin 1=>x (Fin.castAdd 1 (Fin.castAdd (B+1) (Fin.last B))))
    (fun _:Fin 1=>x (Fin.castAdd 1 (Fin.natAdd (B+1) (Fin.last B)))) 1 =
    x (Fin.castAdd 1 (Fin.natAdd (B+1) (Fin.last B))) :=
   Fin.append_right _ _ 0
  simp only [Fin.append_left,Fin.append_right,h0,h1,hπ];rfl
def Qy (B:ℕ) (a b:Fin B->Bool):Fin B->Bool :=
 fun i=>Wx B (Fin.append (Fin.append a b) (fun _=>false)) i.castSucc
lemma Yl {B:ℕ} (a b:Fin B->Bool) (h:Vc a+Vc b < 2^B) :
  Vc (Qy B a b)=Vc a+Vc b:=by
 have hs:=Z6 B a b false
 simp only [Bool.false_eq_true,↓reduceIte,add_zero] at hs
 cases hc:Wx B (Fin.append (Fin.append a b) (fun _=>false)) (Fin.last B)
 · simp only [hc,Bool.false_eq_true,↓reduceIte,add_zero] at hs; exact hs
 · simp only [hc,↓reduceIte] at hs; omega
lemma Jr (B:ℕ):Comp (B+B) B (16*B+2)
  (fun x=>Qy B (fun i=>x (Fin.castAdd B i)) (fun i=>x (Fin.natAdd B i))):=by
 have hc:Comp (B+B) 1 2 (fun _ _=>false):=Comp.const _ 1 (fun _=>false)
 have hp:=Comp.pair (Comp.id (B+B)) hc
 have hadd:=Comp.comp hp (Z7 B)
 have hproj:=Comp.proj Fin.castSucc hadd
 refine Comp.ext (fun x i=>?_) (Comp.mono (by omega) hproj)
 have heq:Fin.append x (fun _:Fin 1=>false) =
   Fin.append (Fin.append (fun j:Fin B=>x (Fin.castAdd B j)) (fun j:Fin B=>x (Fin.natAdd B j)))
    (fun _:Fin 1=>false):=by
  congr 1; exact Zj x
 simp only [Qy,heq]
def V9:(B:ℕ)->(Fin (B+B+1)->Bool)->(Fin (B+1)->Bool)
 | 0,x=>fun _=>x 0
 | B+1,x =>
  let a:Fin (B+1)->Bool:=fun i=>x (Fin.castAdd 1 (Fin.castAdd (B+1) i))
  let b:Fin (B+1)->Bool:=fun i=>x (Fin.castAdd 1 (Fin.natAdd (B+1) i))
  let bin:Bool:=x (Fin.natAdd (B+1+(B+1)) 0)
  let subIn:Fin (B+B+1)->Bool :=
   Fin.append (Fin.append (fun i:Fin B=>a i.castSucc) (fun i:Fin B=>b i.castSucc)) (fun _=>bin)
  let prev:=V9 B subIn
  let bmid:=prev (Fin.last B)
  let atop:=a (Fin.last B)
  let btop:=b (Fin.last B)
  let dt:=xor (xor atop btop) bmid
  let bout:=(!atop && btop) || (bmid && (!atop || btop))
  Fin.snoc (Fin.snoc (fun i:Fin B=>prev i.castSucc) dt) bout
lemma Ym:∀ (B:ℕ) (a b:Fin B->Bool) (bin:Bool),
  let res:=V9 B (Fin.append (Fin.append a b) (fun _=>bin))
  Vc (fun i:Fin B=>res i.castSucc)+Vc b+(if bin then 1 else 0) =
   Vc a+(if res (Fin.last B) then 2^B else 0)
 | 0,a,b,bin=>by
  simp [V9,Vc]
  cases bin<;>rfl
 | B+1,a,b,bin=>by
  dsimp only;have ih:=Ym B (fun i=>a i.castSucc) (fun i=>b i.castSucc) bin
  set res:=V9 (B+1) (Fin.append (Fin.append a b) (fun _=>bin))
  have hsub:∀ i:Fin (B+1),Fin.append (Fin.append a b) (fun _=>bin) (Fin.castAdd 1 (Fin.castAdd (B+1) i))=a i:=by
   intro i; exact (Fin.append_left (Fin.append a b) (fun _=>bin) (Fin.castAdd (B+1) i)).trans (Fin.append_left a b i)
  have hsub2:∀ i:Fin (B+1),Fin.append (Fin.append a b) (fun _=>bin) (Fin.castAdd 1 (Fin.natAdd (B+1) i))=b i:=by
   intro i; exact (Fin.append_left (Fin.append a b) (fun _=>bin) (Fin.natAdd (B+1) i)).trans (Fin.append_right a b i)
  have hbin:Fin.append (Fin.append a b) (fun _=>bin) (Fin.natAdd (B+1+(B+1)) (0:Fin 1))=bin:=by
   exact Fin.append_right (Fin.append a b) (fun _=>bin) (0:Fin 1)
  set prev:=V9 B (Fin.append (Fin.append (fun i:Fin B=>a i.castSucc) (fun i:Fin B=>b i.castSucc)) (fun _=>bin))
  have hres_eq:res=Fin.snoc (Fin.snoc (fun i:Fin B=>prev i.castSucc)
    (xor (xor (a (Fin.last B)) (b (Fin.last B))) (prev (Fin.last B))))
    ((!(a (Fin.last B)) && b (Fin.last B)) || (prev (Fin.last B) && (!(a (Fin.last B)) || b (Fin.last B)))):=by
   change V9 (B+1) _=_;unfold V9;dsimp only;simp only [hsub,hsub2,hbin];rfl
  rw [hres_eq]
  have hcast:(fun i:Fin (B+1) =>
    Fin.snoc (α:=fun _=>Bool) (Fin.snoc (α:=fun _=>Bool) (fun j:Fin B=>prev j.castSucc)
     (xor (xor (a (Fin.last B)) (b (Fin.last B))) (prev (Fin.last B))))
     ((!(a (Fin.last B)) && b (Fin.last B)) || (prev (Fin.last B) && (!(a (Fin.last B)) || b (Fin.last B)))) i.castSucc) =
    Fin.snoc (α:=fun _=>Bool) (fun j:Fin B=>prev j.castSucc)
     (xor (xor (a (Fin.last B)) (b (Fin.last B))) (prev (Fin.last B))):=by
   funext i; exact Fin.snoc_castSucc _ _ i
  rw [hcast,Fin.snoc_last,W2,W2 a,W2 b,Fin.snoc_last]
  have hlo:(fun i:Fin B=>Fin.snoc (α:=fun _=>Bool) (fun j:Fin B=>prev j.castSucc)
    (xor (xor (a (Fin.last B)) (b (Fin.last B))) (prev (Fin.last B))) i.castSucc) =
    (fun j:Fin B=>prev j.castSucc):=by
   funext i; exact Fin.snoc_castSucc _ _ i
  rw [hlo,pow_succ]
  cases ha:a (Fin.last B)<;>cases hb:b (Fin.last B)<;>cases hc:prev (Fin.last B) <;>
   simp [ha,hb,hc] at ih ⊢<;>omega
lemma Yn:∀ B:ℕ,Comp (B+B+1) (B+1) (18*B) (V9 B)
 | 0=>Comp.ext (fun _ j=>by fin_cases j; rfl) (Comp.id (0+1))
 | B+1=>by
  let πsub:Fin (B+B+1)->Fin (B+1+(B+1)+1) :=
   Fin.addCases (Fin.addCases (fun i=>Fin.castAdd 1 (Fin.castAdd (B+1) i.castSucc))
    (fun i=>Fin.castAdd 1 (Fin.natAdd (B+1) i.castSucc)))
    (fun _=>Fin.natAdd (B+1+(B+1)) 0)
  have hprev:Comp (B+1+(B+1)+1) (B+1) (18*B)
    (fun x=>V9 B (fun j=>x (πsub j))) :=
   Comp.mono (by omega) (Comp.comp (Comp.proj πsub (Comp.id _)) (Yn B))
  have hat:Comp (B+1+(B+1)+1) 1 0
    (fun x _=>x (Fin.castAdd 1 (Fin.castAdd (B+1) (Fin.last B)))) :=
   Comp.proj (fun _=>Fin.castAdd 1 (Fin.castAdd (B+1) (Fin.last B))) (Comp.id _)
  have hbt:Comp (B+1+(B+1)+1) 1 0
    (fun x _=>x (Fin.castAdd 1 (Fin.natAdd (B+1) (Fin.last B)))) :=
   Comp.proj (fun _=>Fin.castAdd 1 (Fin.natAdd (B+1) (Fin.last B))) (Comp.id _)
  have hpack:Comp (B+1+(B+1)+1) ((B+1)+2) (18*B)
    (fun x=>Fin.append (V9 B (fun j=>x (πsub j)))
     (Fin.append (fun _:Fin 1=>x (Fin.castAdd 1 (Fin.castAdd (B+1) (Fin.last B))))
      (fun _:Fin 1=>x (Fin.castAdd 1 (Fin.natAdd (B+1) (Fin.last B)))))) :=
   Comp.mono (by omega) (Comp.pair hprev (Comp.pair hat hbt))
  have hstep:Comp ((B+1)+2) (B+2) 18 (fun y =>
    let bmid:=y (Fin.castAdd 2 (Fin.last B))
    let atop:=y (Fin.natAdd (B+1) 0)
    let btop:=y (Fin.natAdd (B+1) 1)
    Fin.snoc (Fin.snoc (fun i:Fin B=>y (Fin.castAdd 2 i.castSucc)) (xor (xor atop btop) bmid))
     ((!atop && btop) || (bmid && (!atop || btop)))):=by
   have hlo:Comp ((B+1)+2) B 0 (fun y i=>y (Fin.castAdd 2 i.castSucc)) :=
    Comp.proj (fun i=>Fin.castAdd 2 i.castSucc) (Comp.id _)
   have hbm:Comp ((B+1)+2) 1 0 (fun y _=>y (Fin.castAdd 2 (Fin.last B))) :=
    Comp.proj (fun _=>Fin.castAdd 2 (Fin.last B)) (Comp.id _)
   have ha1:Comp ((B+1)+2) 1 0 (fun y _=>y (Fin.natAdd (B+1) 0)) :=
    Comp.proj (fun _=>Fin.natAdd (B+1) 0) (Comp.id _)
   have hb1:Comp ((B+1)+2) 1 0 (fun y _=>y (Fin.natAdd (B+1) 1)) :=
    Comp.proj (fun _=>Fin.natAdd (B+1) 1) (Comp.id _)
   have hna1:=Comp.x3 ha1;have haxb:=(Comp.bit ha1 hb1).2.2;have hdt:=(Comp.bit haxb hbm).2.2;have hnab:=(Comp.bit hna1 hb1).1;have hnaob:=(Comp.bit hna1 hb1).2.1;have hbab:=(Comp.bit hbm hnaob).1;have hbout:=(Comp.bit hnab hbab).2.1
   have hcomb:=Comp.pair (Comp.pair hlo hdt) hbout;refine Comp.ext (fun y j=>?_) (Comp.mono (by omega) hcomb);refine Fin.lastCases ?_ (fun j'=>?_) j
   ·
    rw [Fin.snoc_last];change Fin.append _ _ (Fin.natAdd (B+1) 0)=_;rw [Fin.append_right]
   ·
    rw [Fin.snoc_castSucc];change Fin.append _ _ (Fin.castAdd 1 j')=_;rw [Fin.append_left];refine Fin.lastCases ?_ (fun j''=>?_) j'
    ·
     rw [Fin.snoc_last];change Fin.append _ _ (Fin.natAdd B 0)=_;rw [Fin.append_right]
    ·
     rw [Fin.snoc_castSucc];change Fin.append _ _ (Fin.castAdd 1 j'')=_;rw [Fin.append_left]
  refine Comp.ext (fun x j=>?_) (Comp.mono (by omega) (Comp.comp hpack hstep))
  have hπ:(fun j:Fin (B+B+1)=>x (πsub j)) =
    Fin.append (Fin.append (fun i:Fin B=>x (Fin.castAdd 1 (Fin.castAdd (B+1) i.castSucc)))
     (fun i:Fin B=>x (Fin.castAdd 1 (Fin.natAdd (B+1) i.castSucc))))
     (fun _=>x (Fin.natAdd (B+1+(B+1)) 0)):=by
   funext idx;refine Fin.addCases (fun i1=>?_) (fun i2=>?_) idx
   ·
    rw [Fin.append_left];dsimp only [πsub];rw [Fin.addCases_left];refine Fin.addCases (fun j1=>?_) (fun j2=>?_) i1
    · rw [Fin.append_left,Fin.addCases_left]
    · rw [Fin.append_right,Fin.addCases_right]
   · simp only [Fin.append_right,πsub,Fin.addCases_right]
  have h0:Fin.append (fun _:Fin 1=>x (Fin.castAdd 1 (Fin.castAdd (B+1) (Fin.last B))))
    (fun _:Fin 1=>x (Fin.castAdd 1 (Fin.natAdd (B+1) (Fin.last B)))) 0 =
    x (Fin.castAdd 1 (Fin.castAdd (B+1) (Fin.last B))) :=
   Fin.append_left _ _ 0
  have h1:Fin.append (fun _:Fin 1=>x (Fin.castAdd 1 (Fin.castAdd (B+1) (Fin.last B))))
    (fun _:Fin 1=>x (Fin.castAdd 1 (Fin.natAdd (B+1) (Fin.last B)))) 1 =
    x (Fin.castAdd 1 (Fin.natAdd (B+1) (Fin.last B))) :=
   Fin.append_right _ _ 0
  simp only [Fin.append_left,Fin.append_right,h0,h1,hπ];rfl
def Qz (B:ℕ) (a b:Fin B->Bool):Fin B->Bool :=
 fun i=>V9 B (Fin.append (Fin.append a b) (fun _=>false)) i.castSucc
def J5 (B:ℕ) (a b:Fin B->Bool):Bool :=
 V9 B (Fin.append (Fin.append a b) (fun _=>false)) (Fin.last B)
def Xc (B:ℕ) (a b:Fin B->Bool):Bool :=
 !(J5 B b a)
lemma Kd {B:ℕ} (a b:Fin B->Bool) :
  J5 B a b=decide (Vc a < Vc b):=by
 have hs:=Ym B a b false
 simp only [Bool.false_eq_true,↓reduceIte,add_zero] at hs
 have hda:=Xr (fun i:Fin B=>V9 B (Fin.append (Fin.append a b) (fun _=>false)) i.castSucc)
 have ha:=Xr a
 have hb:=Xr b
 unfold J5
 cases h:V9 B (Fin.append (Fin.append a b) (fun _=>false)) (Fin.last B)
 ·
  simp only [h,Bool.false_eq_true,↓reduceIte,add_zero] at hs
  simp [show ¬ (Vc a < Vc b) by omega]
 ·
  simp only [h,↓reduceIte] at hs
  simp [show Vc a < Vc b by omega]
lemma Xx {B:ℕ} (a b:Fin B->Bool) :
  Xc B a b=decide (Vc a<=Vc b):=by
 rw [Xc,Kd]
 by_cases h:Vc a<=Vc b
 · simp [h,show ¬ (Vc b < Vc a) by omega]
 · simp [h,show Vc b < Vc a by omega]
lemma Xs {B:ℕ} (a b:Fin B->Bool) (h:Vc b<=Vc a) :
  Vc (Qz B a b)=Vc a - Vc b:=by
 have hs:=Ym B a b false
 simp only [Bool.false_eq_true,↓reduceIte,add_zero] at hs
 have hlt:=Kd a b
 have hbf:V9 B (Fin.append (Fin.append a b) (fun _=>false)) (Fin.last B)=false:=by
  change J5 B a b=false;rw [hlt]; simp [show ¬ (Vc a < Vc b) by omega]
 simp only [hbf,Bool.false_eq_true,↓reduceIte,add_zero] at hs
 unfold Qz
 omega
lemma Js (B:ℕ):Comp (B+B) B (18*B+2)
  (fun x=>Qz B (fun i=>x (Fin.castAdd B i)) (fun i=>x (Fin.natAdd B i))):=by
 have hc:Comp (B+B) 1 2 (fun _ _=>false):=Comp.const _ 1 (fun _=>false)
 have hp:=Comp.pair (Comp.id (B+B)) hc
 have hsub:=Comp.comp hp (Yn B)
 have hproj:=Comp.proj Fin.castSucc hsub
 refine Comp.ext (fun x i=>?_) (Comp.mono (by omega) hproj)
 have heq:Fin.append x (fun _:Fin 1=>false) =
   Fin.append (Fin.append (fun j:Fin B=>x (Fin.castAdd B j)) (fun j:Fin B=>x (Fin.natAdd B j)))
    (fun _:Fin 1=>false):=by
  congr 1; exact Zj x
 simp only [Qz,heq]
lemma z4 (B:ℕ):Comp (B+B) 1 (18*B+2)
  (fun x _=>J5 B (fun i=>x (Fin.castAdd B i)) (fun i=>x (Fin.natAdd B i))):=by
 have hc:Comp (B+B) 1 2 (fun _ _=>false):=Comp.const _ 1 (fun _=>false)
 have hp:=Comp.pair (Comp.id (B+B)) hc
 have hsub:=Comp.comp hp (Yn B)
 have hproj:=Comp.proj (fun _:Fin 1=>Fin.last B) hsub
 refine Comp.ext (fun x _=>?_) (Comp.mono (by omega) hproj)
 have heq:Fin.append x (fun _:Fin 1=>false) =
   Fin.append (Fin.append (fun j:Fin B=>x (Fin.castAdd B j)) (fun j:Fin B=>x (Fin.natAdd B j)))
    (fun _:Fin 1=>false):=by
  congr 1; exact Zj x
 simp only [J5,heq]
lemma Xy (B:ℕ):Comp (B+B) 1 (18*B+3)
  (fun x _=>Xc B (fun i=>x (Fin.castAdd B i)) (fun i=>x (Fin.natAdd B i))):=by
 let swap:Fin (B+B)->Fin (B+B):=Fin.addCases (Fin.natAdd B) (Fin.castAdd B)
 have hsw:=Comp.comp (Comp.proj swap (Comp.id _)) (z4 B)
 have hnot:=Comp.x3 hsw
 refine Comp.ext (fun x _=>?_) (Comp.mono (by omega) hnot)
 have h1:(fun i:Fin B=>x (swap (Fin.castAdd B i)))=fun i=>x (Fin.natAdd B i):=by
  funext i; dsimp only [swap]; rw [Fin.addCases_left]
 have h2:(fun i:Fin B=>x (swap (Fin.natAdd B i)))=fun i=>x (Fin.castAdd B i):=by
  funext i; dsimp only [swap]; rw [Fin.addCases_right]
 simp only [Xc,h1,h2]
def V7 (B k:ℕ) (a:Fin B->Bool):Fin (2*B)->Bool :=
 fun i=>if h:k<=i.val∧i.val - k < B then a ⟨i.val - k,h.2⟩ else false
lemma Wh {B k:ℕ} (hk:k<=B) (a:Fin B->Bool) :
  Vc (V7 B k a)=Vc a*2^k:=by
 unfold Vc V7
 rw [sum_mul]
 let f:Fin B->Fin (2*B):=fun j=>⟨j.val+k,by omega⟩
 have hf_inj:Function.Injective f:=by
  intro j₁ j₂ h; apply Fin.ext; have:=congrArg Fin.val h; dsimp only [f] at this; omega
 have hsum:(∑ i:Fin (2*B),if (if h:k<=i.val∧i.val - k < B then a ⟨i.val - k,h.2⟩ else false) then 2^i.val else 0) =
   ∑ i ∈ univ.image f,if (if h:k<=i.val∧i.val - k < B then a ⟨i.val - k,h.2⟩ else false) then 2^i.val else 0:=by
  symm
  refine sum_subset (subset_univ _) fun i _ hi=>?_
  by_cases hcond:k<=i.val∧i.val - k < B
  ·
   exfalso; apply hi
   refine mem_image.mpr ⟨⟨i.val - k,hcond.2⟩,mem_univ _,?_⟩;apply Fin.ext; dsimp only [f]; omega
  · simp [hcond]
 rw [hsum,sum_image (fun x _ y _ h=>hf_inj h)]
 refine sum_congr rfl fun j _=>?_
 have hcond:k<=(f j).val∧(f j).val - k < B:=by dsimp only [f]; omega
 rw [dif_pos hcond]
 have hsub:(⟨(f j).val - k,hcond.2⟩:Fin B)=j:=by apply Fin.ext; dsimp only [f]; omega
 rw [hsub]
 cases a j
 · simp
 · simp [f,pow_add]
lemma Ye (B k:ℕ):Comp B (2*B) 2 (V7 B k):=by
 have hpair:=Comp.pair (Comp.id B) (Comp.const B 1 (fun _=>false))
 let π:Fin (2*B)->Fin (B+1):=fun i =>
  if h:k<=i.val∧i.val - k < B then Fin.castAdd 1 ⟨i.val - k,h.2⟩ else Fin.natAdd B 0
 have hproj:=Comp.proj π hpair;refine Comp.ext (fun a i=>?_) (Comp.mono (by omega) hproj);dsimp only [V7,π]
 split_ifs with h
 · exact Fin.append_left _ _ _
 · exact Fin.append_right _ _ _
def Zr (B:ℕ):(k:ℕ)->k<=B->(Fin B->Bool)->(Fin B->Bool)->(Fin (2*B)->Bool)
 | 0,_,_,_=>fun _=>false
 | k+1,hk,a,b =>
  let prev:=Zr B k (by omega) a b
  let added:=Qy (2*B) prev (V7 B k a)
  fun i=>if b ⟨k,hk⟩ then added i else prev i
def W0 (B:ℕ) (a b:Fin B->Bool):Fin (2*B)->Bool :=
 Zr B B le_rfl a b
lemma Zt (B:ℕ) :
  ∀ (k:ℕ) (hk:k<=B) (a b:Fin B->Bool),
   Vc (Zr B k hk a b) =
    Vc a*(∑ i:Fin k,if b ⟨i.val,by omega⟩ then 2^i.val else 0)
 | 0,_,a,b=>by simp [Zr,Vc]
 | k+1,hk,a,b=>by
  have ih:=Zt B k (by omega) a b
  have hsum_k:(∑ i:Fin (k+1),if b ⟨i.val,by omega⟩ then 2^i.val else 0) =
    (∑ i:Fin k,if b ⟨i.val,by omega⟩ then 2^i.val else 0) +
    (if b ⟨k,hk⟩ then 2^k else 0):=by
   rw [Fin.sum_univ_castSucc]; rfl
  have hlt_k:(∑ i:Fin k,if b ⟨i.val,by omega⟩ then 2^i.val else 0) < 2^k:=by
   let b':Fin k->Bool:=fun i=>b ⟨i.val,by omega⟩;exact Xr b'
  have ha_lt:Vc a < 2^B:=Xr a
  have hsum_lt:Vc (Zr B k (by omega) a b)+Vc (V7 B k a) < 2^(2*B):=by
   rw [ih,Wh (by omega)]
   have h1:(∑ i:Fin k,if b ⟨i.val,by omega⟩ then 2^i.val else 0)+2^k<=2^B:=by
    have h2k:2^k+2^k=2^(k+1):=by rw [pow_succ]; omega
    have hpow:2^(k+1)<=2^B:=Nat.pow_le_pow_right (by omega) hk;omega
   have h2:Vc a*((∑ i:Fin k,if b ⟨i.val,by omega⟩ then 2^i.val else 0)+2^k) < 2^B*2^B:=by
    calc
     Vc a*((∑ i:Fin k,if b ⟨i.val,by omega⟩ then 2^i.val else 0)+2^k)
     _<=Vc a*2^B:=Nat.mul_le_mul_left _ h1
     _ < 2^B*2^B:=Nat.mul_lt_mul_of_pos_right ha_lt (Nat.pow_pos (by omega))
   rw [mul_add,← pow_add,show B+B=2*B by omega] at h2;exact h2
  dsimp only [Zr]
  cases hb:b ⟨k,hk⟩
  ·
   simp only [Bool.false_eq_true,↓reduceIte];rw [ih,hsum_k,hb]; simp
  ·
   simp only [↓reduceIte];rw [Yl _ _ hsum_lt,ih,Wh (by omega),hsum_k,hb];simp [mul_add]
lemma Xt {B:ℕ} (a b:Fin B->Bool) :
  Vc (W0 B a b)=Vc a*Vc b:=by
 unfold W0
 rw [Zt B B le_rfl a b]
 rfl
lemma Jt (B:ℕ) :
  ∀ (k:ℕ) (hk:k<=B),
   Comp (B+B) (2*B) (k*(40*B+6)+2)
    (fun x=>Zr B k hk (fun i=>x (Fin.castAdd B i)) (fun i=>x (Fin.natAdd B i)))
 | 0,_=>by
  exact Comp.mono (by omega) (Comp.const (B+B) (2*B) (fun _=>false))
 | k+1,hk=>by
  have hprev:=Jt B k (by omega);have ha:Comp (B+B) B 0 (fun x i=>x (Fin.castAdd B i)):=Comp.proj (Fin.castAdd B) (Comp.id _)
  have hsh:Comp (B+B) (2*B) 2 (fun x=>V7 B k (fun i=>x (Fin.castAdd B i))) :=
   Comp.mono (by omega) (Comp.comp ha (Ye B k))
  have hcond:Comp (B+B) 1 0 (fun x _=>x (Fin.natAdd B ⟨k,hk⟩)) :=
   Comp.proj (fun _=>Fin.natAdd B ⟨k,hk⟩) (Comp.id _)
  have hstate:=Comp.pair (Comp.pair hprev hsh) hcond
  have hstep:Comp (2*B+2*B+1) (2*B) (40*B+4) (fun y =>
    let p:Fin (2*B)->Bool:=fun i=>y (Fin.castAdd 1 (Fin.castAdd (2*B) i))
    let s:Fin (2*B)->Bool:=fun i=>y (Fin.castAdd 1 (Fin.natAdd (2*B) i))
    let c:Bool:=y (Fin.natAdd (2*B+2*B) 0)
    fun i=>if c then Qy (2*B) p s i else p i):=by
   have hp0:Comp (2*B+2*B+1) (2*B) 0 (fun y i=>y (Fin.castAdd 1 (Fin.castAdd (2*B) i))) :=
    Comp.proj (fun i=>Fin.castAdd 1 (Fin.castAdd (2*B) i)) (Comp.id _)
   have hps:Comp (2*B+2*B+1) (2*B+2*B) 0 (fun y i=>y (Fin.castAdd 1 i)) :=
    Comp.proj (Fin.castAdd 1) (Comp.id _)
   have hadd:=Comp.comp hps (Jr (2*B))
   have hc0:Comp (2*B+2*B+1) 1 0 (fun y _=>y (Fin.natAdd (2*B+2*B) 0)) :=
    Comp.proj (fun _=>Fin.natAdd (2*B+2*B) 0) (Comp.id _)
   exact Comp.mono (by omega) (Comp.x6 hc0 hadd hp0)
  have hres:=Comp.comp hstate hstep;refine Comp.ext (fun x i=>?_) (Comp.mono (by nlinarith) hres);simp only [Zr,Fin.append_left,Fin.append_right]
lemma Qb (B:ℕ):Comp (B+B) (2*B) (40*B*B+6*B+2)
  (fun x=>W0 B (fun i=>x (Fin.castAdd B i)) (fun i=>x (Fin.natAdd B i))):=by
 exact Comp.mono (by nlinarith) (Jt B B le_rfl)
def W5 {B:ℕ} (q:Fin B->Bool) (r:ℕ):Fin B->Bool :=
 fun i=>if i.val=r then true else q i
lemma Z8 {B r:ℕ} (hr:r < B) (q:Fin B->Bool) (hq:q ⟨r,hr⟩=false) :
  Vc (W5 q r)=Vc q+2^r:=by
 unfold Vc W5
 let rF:Fin B:=⟨r,hr⟩
 have h1:=add_sum_erase univ (fun i:Fin B=>if (if i.val=r then true else q i) then 2^i.val else 0) (mem_univ rF)
 have h2:=add_sum_erase univ (fun i:Fin B=>if q i then 2^i.val else 0) (mem_univ rF)
 have heq:∑ i ∈ univ.erase rF,(if (if i.val=r then true else q i) then 2^i.val else 0) =
   ∑ i ∈ univ.erase rF,(if q i then 2^i.val else 0):=by
  refine sum_congr rfl fun i hi=>?_
  have hne:i.val≠r:=fun h=>(mem_erase.mp hi).1 (Fin.ext h)
  simp [hne]
 rw [← h1,← h2,heq]
 simp [rF,hq]; omega
def Ze (B:ℕ):(r:ℕ)->r<=B->(Fin (2*B)->Bool)->(Fin B->Bool)->(Fin B->Bool)->(Fin B->Bool)
 | 0,_,_,_,q=>q
 | r+1,hr,a,b,q =>
  let cand:=W5 q r
  let ok:=Xc (2*B) (W0 B cand b) a
  let q':=fun i=>if ok then cand i else q i
  Ze B r (by omega) a b q'
def Qc (B:ℕ) (a:Fin (2*B)->Bool) (b:Fin B->Bool):Fin B->Bool :=
 Ze B B le_rfl a b (fun _=>false)
lemma Yo (B:ℕ) :
  ∀ (r:ℕ) (hr:r<=B) (a:Fin (2*B)->Bool) (b q:Fin B->Bool),
   (∀ i:Fin B,i.val < r->q i=false) ->
   Vc q*Vc b<=Vc a ->
   Vc a < (Vc q+2^r)*Vc b ->
   Vc (Ze B r hr a b q)*Vc b<=Vc a ∧
   Vc a < (Vc (Ze B r hr a b q)+1)*Vc b
 | 0,_,a,b,q,_,hle,hlt=>by
  simp only [Ze,pow_zero] at hlt ⊢; exact ⟨hle,hlt⟩
 | r+1,hr,a,b,q,hzero,hle,hlt=>by
  dsimp only [Ze];have hqr:q ⟨r,by omega⟩=false:=hzero ⟨r,by omega⟩ (by simp);have hcand:Vc (W5 q r)=Vc q+2^r:=Z8 (by omega) q hqr
  have hok:Xc (2*B) (W0 B (W5 q r) b) a =
    decide ((Vc q+2^r)*Vc b<=Vc a):=by
   rw [Xx,Xt,hcand]
  rw [hok]
  by_cases hcond:(Vc q+2^r)*Vc b<=Vc a
  ·
   simp only [hcond,decide_true,↓reduceIte];refine Yo B r (by omega) a b (W5 q r) (fun i hi=>?_) ?_ ?_
   ·
    have hne:i.val≠r:=by omega
    simp [W5,hne,hzero i (by omega)]
   · rwa [hcand]
   ·
    rw [hcand];rw [pow_succ] at hlt;nlinarith
  ·
   simp only [hcond,decide_false,Bool.false_eq_true,↓reduceIte];refine Yo B r (by omega) a b q (fun i hi=>hzero i (by omega)) hle (by omega)
lemma Zu {B:ℕ} (a:Fin (2*B)->Bool) (b:Fin B->Bool)
  (hb:0 < Vc b) (hfit:Vc a < 2^B*Vc b) :
  Vc (Qc B a b)=Vc a/Vc b:=by
 have h0:Vc (fun _:Fin B=>false)=0:=by simp [Vc]
 have ⟨h1,h2⟩:=Yo B B le_rfl a b (fun _=>false) (fun _ _=>rfl)
  (by rw [h0,zero_mul]; exact Nat.zero_le _) (by rw [h0,zero_add]; exact hfit)
 have hq:Vc (Qc B a b)<=Vc a/Vc b :=
  (Nat.le_div_iff_mul_le hb).mpr h1
 have hq2:Vc a/Vc b < Vc (Qc B a b)+1 :=
  (Nat.div_lt_iff_lt_mul hb).mpr h2
 omega
lemma Ju (B:ℕ) :
  ∀ (r:ℕ) (hr:r<=B),
   Comp (2*B+B+B) B (r*(40*B*B+50*B+14))
    (fun x=>Ze B r hr
     (fun i=>x (Fin.castAdd B (Fin.castAdd B i)))
     (fun i=>x (Fin.castAdd B (Fin.natAdd (2*B) i)))
     (fun i=>x (Fin.natAdd (2*B+B) i)))
 | 0,_=>by
  simp only [Nat.zero_mul,Ze];exact Comp.proj (Fin.natAdd (2*B+B)) (Comp.id _)
 | r+1,hr=>by
  have hstep:Comp (2*B+B+B) (2*B+B+B) (40*B*B+50*B+14) (fun x =>
    let a:Fin (2*B)->Bool:=fun i=>x (Fin.castAdd B (Fin.castAdd B i))
    let b:Fin B->Bool:=fun i=>x (Fin.castAdd B (Fin.natAdd (2*B) i))
    let q:Fin B->Bool:=fun i=>x (Fin.natAdd (2*B+B) i)
    let cand:=W5 q r
    let ok:=Xc (2*B) (W0 B cand b) a
    let q':=fun i=>if ok then cand i else q i
    Fin.append (Fin.append a b) q'):=by
   have ha:Comp (2*B+B+B) (2*B) 0 (fun x i=>x (Fin.castAdd B (Fin.castAdd B i))) :=
    Comp.proj (fun i=>Fin.castAdd B (Fin.castAdd B i)) (Comp.id _)
   have hb:Comp (2*B+B+B) B 0 (fun x i=>x (Fin.castAdd B (Fin.natAdd (2*B) i))) :=
    Comp.proj (fun i=>Fin.castAdd B (Fin.natAdd (2*B) i)) (Comp.id _)
   have hq:Comp (2*B+B+B) B 0 (fun x i=>x (Fin.natAdd (2*B+B) i)) :=
    Comp.proj (Fin.natAdd (2*B+B)) (Comp.id _)
   have hcand:Comp (2*B+B+B) B 2 (fun x=>W5 (fun i=>x (Fin.natAdd (2*B+B) i)) r):=by
    have hp:=Comp.pair hq (Comp.const _ 1 (fun _=>true));let π:Fin B->Fin (B+1):=fun i=>if i.val=r then Fin.natAdd B 0 else Fin.castAdd 1 i;refine Comp.ext (fun x i=>?_) (Comp.mono (by omega) (Comp.proj π hp))
    dsimp only [W5,π]; split_ifs<;>simp [Fin.append_left,Fin.append_right]
   have hmul:Comp (2*B+B+B) (2*B) (40*B*B+6*B+4)
     (fun x=>W0 B (W5 (fun i=>x (Fin.natAdd (2*B+B) i)) r)
      (fun i=>x (Fin.castAdd B (Fin.natAdd (2*B) i)))):=by
    have hp:=Comp.pair hcand hb;refine Comp.ext (fun x i=>?_) (Comp.mono (by omega) (Comp.comp hp (Qb B)));rw [Vk,Vj]
   have hok:Comp (2*B+B+B) 1 (40*B*B+42*B+7)
     (fun x _=>Xc (2*B) (W0 B (W5 (fun i=>x (Fin.natAdd (2*B+B) i)) r)
      (fun i=>x (Fin.castAdd B (Fin.natAdd (2*B) i))))
      (fun i=>x (Fin.castAdd B (Fin.castAdd B i)))):=by
    have hp:=Comp.pair hmul ha;refine Comp.ext (fun x _=>?_) (Comp.mono (by omega) (Comp.comp hp (Xy (2*B))));rw [Vk,Vj]
   have hq':=Comp.x6 hok hcand hq;exact Comp.mono (by omega) (Comp.pair (Comp.pair ha hb) hq')
  have hrec:=Ju B r (by omega);have hcomp:=Comp.comp hstep hrec;refine Comp.ext (fun x i=>?_) (Comp.mono (by nlinarith) hcomp);simp only [Ze,Fin.append_left,Fin.append_right]
lemma K8 (B:ℕ):Comp (2*B+B) B (B*(40*B*B+50*B+14)+2)
  (fun x=>Qc B (fun i=>x (Fin.castAdd B i)) (fun i=>x (Fin.natAdd (2*B) i))):=by
 have hp:=Comp.pair (Comp.id (2*B+B)) (Comp.const (2*B+B) B (fun _=>false))
 refine Comp.ext (fun x i=>?_) (Comp.mono (by omega) (Comp.comp hp (Ju B B le_rfl)))
 simp only [Qc,Fin.append_left,Fin.append_right]
def Xz (B:ℕ):(r:ℕ)->r<=B->(Fin (2*B)->Bool)->(Fin B->Bool)->(Fin B->Bool)
 | 0,_,_,q=>q
 | r+1,hr,a,q =>
  let cand:=W5 q r
  let ok:=Xc (2*B) (W0 B cand cand) a
  let q':=fun i=>if ok then cand i else q i
  Xz B r (by omega) a q'
def Zk (B:ℕ) (a:Fin (2*B)->Bool):Fin B->Bool :=
 Xz B B le_rfl a (fun _=>false)
lemma Yf (B:ℕ) :
  ∀ (r:ℕ) (hr:r<=B) (a:Fin (2*B)->Bool) (q:Fin B->Bool),
   (∀ i:Fin B,i.val < r->q i=false) ->
   Vc q*Vc q<=Vc a ->
   Vc a < (Vc q+2^r)*(Vc q+2^r) ->
   Vc (Xz B r hr a q)*Vc (Xz B r hr a q)<=Vc a ∧
   Vc a < (Vc (Xz B r hr a q)+1)*(Vc (Xz B r hr a q)+1)
 | 0,_,a,q,_,hle,hlt=>by
  simp only [Xz,pow_zero] at hlt ⊢; exact ⟨hle,hlt⟩
 | r+1,hr,a,q,hzero,hle,hlt=>by
  dsimp only [Xz];have hqr:q ⟨r,by omega⟩=false:=hzero ⟨r,by omega⟩ (by simp);have hcand:Vc (W5 q r)=Vc q+2^r:=Z8 (by omega) q hqr
  have hok:Xc (2*B) (W0 B (W5 q r) (W5 q r)) a =
    decide ((Vc q+2^r)*(Vc q+2^r)<=Vc a):=by
   rw [Xx,Xt,hcand]
  rw [hok]
  by_cases hcond:(Vc q+2^r)*(Vc q+2^r)<=Vc a
  ·
   simp only [hcond,decide_true,↓reduceIte];refine Yf B r (by omega) a (W5 q r) (fun i hi=>?_) ?_ ?_
   ·
    have hne:i.val≠r:=by omega
    simp [W5,hne,hzero i (by omega)]
   · rwa [hcand]
   ·
    rw [hcand];rw [pow_succ] at hlt;nlinarith
  ·
   simp only [hcond,decide_false,Bool.false_eq_true,↓reduceIte];refine Yf B r (by omega) a q (fun i hi=>hzero i (by omega)) hle (by omega)
lemma Jg {B:ℕ} (a:Fin (2*B)->Bool) :
  Vc (Zk B a)=Nat.sqrt (Vc a):=by
 have h0:Vc (fun _:Fin B=>false)=0:=by simp [Vc]
 have hlt:Vc a < 2^B*2^B:=by
  have h:=Xr a
  have hpow:2^(2*B)=2^B*2^B:=by rw [show 2*B=B+B by omega,pow_add]
  omega
 have ⟨h1,h2⟩:=Yf B B le_rfl a (fun _=>false) (fun _ _=>rfl)
  (by rw [h0]; exact Nat.zero_le _) (by rw [h0,zero_add]; exact hlt)
 have hs1:Vc (Zk B a)<=Nat.sqrt (Vc a):=Nat.le_sqrt.mpr h1
 have hs2:Nat.sqrt (Vc a) < Vc (Zk B a)+1:=Nat.sqrt_lt.mpr h2
 omega
lemma Q9 (B:ℕ) :
  ∀ (r:ℕ) (hr:r<=B),
   Comp (2*B+B) B (r*(40*B*B+50*B+16))
    (fun x=>Xz B r hr
     (fun i=>x (Fin.castAdd B i))
     (fun i=>x (Fin.natAdd (2*B) i)))
 | 0,_=>by
  simp only [Nat.zero_mul,Xz];exact Comp.proj (Fin.natAdd (2*B)) (Comp.id _)
 | r+1,hr=>by
  have hstep:Comp (2*B+B) (2*B+B) (40*B*B+50*B+16) (fun x =>
    let a:Fin (2*B)->Bool:=fun i=>x (Fin.castAdd B i)
    let q:Fin B->Bool:=fun i=>x (Fin.natAdd (2*B) i)
    let cand:=W5 q r
    let ok:=Xc (2*B) (W0 B cand cand) a
    let q':=fun i=>if ok then cand i else q i
    Fin.append a q'):=by
   have ha:Comp (2*B+B) (2*B) 0 (fun x i=>x (Fin.castAdd B i)) :=
    Comp.proj (Fin.castAdd B) (Comp.id _)
   have hq:Comp (2*B+B) B 0 (fun x i=>x (Fin.natAdd (2*B) i)) :=
    Comp.proj (Fin.natAdd (2*B)) (Comp.id _)
   have hcand:Comp (2*B+B) B 2 (fun x=>W5 (fun i=>x (Fin.natAdd (2*B) i)) r):=by
    have hp:=Comp.pair hq (Comp.const _ 1 (fun _=>true));let π:Fin B->Fin (B+1):=fun i=>if i.val=r then Fin.natAdd B 0 else Fin.castAdd 1 i;refine Comp.ext (fun x i=>?_) (Comp.mono (by omega) (Comp.proj π hp))
    dsimp only [W5,π]; split_ifs<;>simp [Fin.append_left,Fin.append_right]
   have hmul:Comp (2*B+B) (2*B) (40*B*B+6*B+6)
     (fun x=>W0 B (W5 (fun i=>x (Fin.natAdd (2*B) i)) r)
      (W5 (fun i=>x (Fin.natAdd (2*B) i)) r)):=by
    have hp:=Comp.pair hcand hcand;refine Comp.ext (fun x i=>?_) (Comp.mono (by omega) (Comp.comp hp (Qb B)));rw [Vk,Vj]
   have hok:Comp (2*B+B) 1 (40*B*B+42*B+9)
     (fun x _=>Xc (2*B) (W0 B (W5 (fun i=>x (Fin.natAdd (2*B) i)) r)
      (W5 (fun i=>x (Fin.natAdd (2*B) i)) r))
      (fun i=>x (Fin.castAdd B i))):=by
    have hp:=Comp.pair hmul ha;refine Comp.ext (fun x _=>?_) (Comp.mono (by omega) (Comp.comp hp (Xy (2*B))));rw [Vk,Vj]
   have hq':=Comp.x6 hok hcand hq;exact Comp.mono (by omega) (Comp.pair ha hq')
  have hrec:=Q9 B r (by omega);have hcomp:=Comp.comp hstep hrec;refine Comp.ext (fun x i=>?_) (Comp.mono (by nlinarith) hcomp);simp only [Xz,Fin.append_left,Fin.append_right]
lemma Ku (B:ℕ):Comp (2*B) B (B*(40*B*B+50*B+16)+2) (Zk B):=by
 have hp:=Comp.pair (Comp.id (2*B)) (Comp.const (2*B) B (fun _=>false));refine Comp.ext (fun x i=>?_) (Comp.mono (by omega) (Comp.comp hp (Q9 B B le_rfl)));simp only [Zk,Fin.append_left,Fin.append_right]
def Vu {B:ℕ} (x:Fin (1+B)->Bool):Bool:=x (Fin.castAdd B 0)
def Vg {B:ℕ} (x:Fin (1+B)->Bool):Fin B->Bool:=fun i=>x (Fin.natAdd 1 i)
def Y4 {B:ℕ} (s:Bool) (m:Fin B->Bool):Fin (1+B)->Bool :=
 Fin.append (fun _:Fin 1=>s) m
lemma Kv {B:ℕ} (s:Bool) (m:Fin B->Bool):Vu (Y4 s m)=s:=by
 unfold Vu Y4; exact Fin.append_left _ _ 0
lemma Qd {B:ℕ} (s:Bool) (m:Fin B->Bool):Vg (Y4 s m)=m:=by
 funext i; unfold Vg Y4; exact Fin.append_right _ _ i
def Vh {B:ℕ} (x:Fin (1+B)->Bool):ℤ :=
 if Vu x then -(Vc (Vg x):ℤ) else (Vc (Vg x):ℤ)
noncomputable def Va {B:ℕ} (P:ℕ) (x:Fin (1+B)->Bool):ℝ :=
 (Vh x:ℝ)/(2:ℝ)^P
def X9 (B:ℕ) (z:ℤ):Fin (1+B)->Bool :=
 Y4 (decide (z < 0)) (Yw B z.natAbs)
lemma V3 {B:ℕ} (s:Bool) (m:Fin B->Bool) :
  Vh (Y4 s m)=if s then -(Vc m:ℤ) else (Vc m:ℤ):=by
 simp only [Vh,Kv,Qd]
lemma Zl {B:ℕ} (z:ℤ) (hz:z.natAbs < 2^B) :
  Vh (X9 B z)=z:=by
 unfold X9
 rw [V3,Zp hz]
 rcases z with n | n<;>simp<;>omega
def W6 {B:ℕ} (x:Fin (1+B)->Bool):Fin (1+B)->Bool :=
 Y4 (!(Vu x)) (Vg x)
lemma Jv {B:ℕ} (x:Fin (1+B)->Bool) :
  Vh (W6 x)=-Vh x:=by
 unfold W6
 rw [V3,Vh]
 cases Vu x<;>simp
lemma Wt {B:ℕ} (P:ℕ) (x:Fin (1+B)->Bool) :
  Va P (W6 x)=-Va P x:=by
 simp only [Va,Jv,Int.cast_neg,neg_div]
lemma Ke (B:ℕ):Comp (1+B) (1+B) 1 (W6 (B:=B)):=by
 have hs:Comp (1+B) 1 0 (fun x _=>Vu x):=Comp.proj (fun _=>Fin.castAdd B 0) (Comp.id _);have hns:=Comp.x3 hs;have hm:Comp (1+B) B 0 (fun x=>Vg x):=Comp.proj (Fin.natAdd 1) (Comp.id _);exact Comp.mono (by omega) (Comp.pair hns hm)
def Qo {B:ℕ} (x:Fin (1+B)->Bool):Fin (1+B)->Bool :=
 Y4 false (Vg x)
lemma K9 {B:ℕ} (x:Fin (1+B)->Bool) :
  Vh (Qo x)=|Vh x|:=by
 unfold Qo
 rw [V3,Vh]
 cases Vu x<;>simp
lemma Ja {B:ℕ} (P:ℕ) (x:Fin (1+B)->Bool) :
  Va P (Qo x)=|Va P x|:=by
 simp only [Va,K9,Int.cast_abs,abs_div,abs_of_pos (pow_pos (by norm_num:(0:ℝ) < 2) P)]
lemma z5 (B:ℕ):Comp (1+B) (1+B) 2 (Qo (B:=B)):=by
 have hf:=Comp.const (1+B) 1 (fun _=>false);have hm:Comp (1+B) B 0 (fun x=>Vg x):=Comp.proj (Fin.natAdd 1) (Comp.id _);exact Comp.mono (by omega) (Comp.pair hf hm)
def Xp {B:ℕ} (a b:Fin (1+B)->Bool):Bool :=
 let sa:=Vu a
 let sb:=Vu b
 let ma:=Vg a
 let mb:=Vg b
 let z0:Fin B->Bool:=fun _=>false
 if xor sa sb then
  if sa then true else (Xc B ma z0 && Xc B mb z0)
 else
  if sa then Xc B mb ma else Xc B ma mb
lemma y0 {B:ℕ} (a b:Fin (1+B)->Bool) :
  Xp a b=decide (Vh a<=Vh b):=by
 have hz:Vc (fun _:Fin B=>false)=0:=by simp [Vc]
 unfold Xp Vh
 cases hsa:Vu a<;>cases hsb:Vu b
 · simp [Xx]
 ·
  simp only [Bool.bne_true,Bool.not_false,↓reduceIte,Bool.false_eq_true,Xx,hz,
   Nat.le_zero,decide_eq_true_eq]
  by_cases h1:Vc (Vg a)=0∧Vc (Vg b)=0
  · simp [h1.1,h1.2]
  ·
   have hnot:¬ ((Vc (Vg a):ℤ)<=-(Vc (Vg b):ℤ)):=by omega
   simp [hnot];intro ha; exact fun hb=>h1 ⟨ha,hb⟩
 ·
  simp only [Bool.bne_false,↓reduceIte]
  have hle:-(Vc (Vg a):ℤ)<=(Vc (Vg b):ℤ):=by omega
  simp [hle]
 ·
  simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte,Xx]
  simp [Int.neg_le_neg_iff]
lemma Xi {B:ℕ} (P:ℕ) (a b:Fin (1+B)->Bool) :
  Xp a b=decide (Va P a<=Va P b):=by
 rw [y0]
 have hpos:(0:ℝ) < (2:ℝ)^P:=pow_pos (by norm_num) P
 simp only [Va,div_le_div_iff_of_pos_right hpos,Int.cast_le]
lemma y1 (B:ℕ):Comp ((1+B)+(1+B)) 1 (80*B+40)
  (fun x _=>Xp (fun i=>x (Fin.castAdd (1+B) i)) (fun i=>x (Fin.natAdd (1+B) i))):=by
 let aOf (x:Fin ((1+B)+(1+B))->Bool):=fun i=>x (Fin.castAdd (1+B) i)
 let bOf (x:Fin ((1+B)+(1+B))->Bool):=fun i=>x (Fin.natAdd (1+B) i)
 have hsa:Comp _ 1 0 (fun x _=>Vu (aOf x)) :=
  Comp.proj (fun _=>Fin.castAdd (1+B) (Fin.castAdd B 0)) (Comp.id _)
 have hsb:Comp _ 1 0 (fun x _=>Vu (bOf x)) :=
  Comp.proj (fun _=>Fin.natAdd (1+B) (Fin.castAdd B 0)) (Comp.id _)
 have hma:Comp _ B 0 (fun x=>Vg (aOf x)) :=
  Comp.proj (fun i=>Fin.castAdd (1+B) (Fin.natAdd 1 i)) (Comp.id _)
 have hmb:Comp _ B 0 (fun x=>Vg (bOf x)) :=
  Comp.proj (fun i=>Fin.natAdd (1+B) (Fin.natAdd 1 i)) (Comp.id _)
 have hz0:=Comp.const ((1+B)+(1+B)) B (fun _=>false)
 have htr:=Comp.const ((1+B)+(1+B)) 1 (fun _=>true)
 have hle_ab:Comp _ 1 (18*B+3) (fun x _=>Xc B (Vg (aOf x)) (Vg (bOf x))) :=
  Comp.ext (fun x _=>by rw [Vk,Vj])
   (Comp.mono (by omega) (Comp.comp (Comp.pair hma hmb) (Xy B)))
 have hle_ba:Comp _ 1 (18*B+3) (fun x _=>Xc B (Vg (bOf x)) (Vg (aOf x))) :=
  Comp.ext (fun x _=>by rw [Vk,Vj])
   (Comp.mono (by omega) (Comp.comp (Comp.pair hmb hma) (Xy B)))
 have hle_a0:Comp _ 1 (18*B+5) (fun x _=>Xc B (Vg (aOf x)) (fun _=>false)) :=
  Comp.ext (fun x _=>by rw [Vk,Vj])
   (Comp.mono (by omega) (Comp.comp (Comp.pair hma hz0) (Xy B)))
 have hle_b0:Comp _ 1 (18*B+5) (fun x _=>Xc B (Vg (bOf x)) (fun _=>false)) :=
  Comp.ext (fun x _=>by rw [Vk,Vj])
   (Comp.mono (by omega) (Comp.comp (Comp.pair hmb hz0) (Xy B)))
 have hboth0:=(Comp.bit hle_a0 hle_b0).1
 have hxor:=(Comp.bit hsa hsb).2.2
 have hbr1:=Comp.x4 hsa htr hboth0
 have hbr2:=Comp.x4 hsa hle_ba hle_ab
 have hres:=Comp.x4 hxor hbr1 hbr2
 exact Comp.mono (by omega) hres
def Xj {B:ℕ} (a b:Fin (1+B)->Bool):Fin (1+B)->Bool :=
 let sa:=Vu a
 let sb:=Vu b
 let ma:=Vg a
 let mb:=Vg b
 if xor sa sb then
  if Xc B mb ma then Y4 sa (Qz B ma mb)
  else Y4 sb (Qz B mb ma)
 else
  Y4 sa (Qy B ma mb)
lemma Jw {B:ℕ} (a b:Fin (1+B)->Bool)
  (hfit:(Vh a+Vh b).natAbs < 2^B) :
  Vh (Xj a b)=Vh a+Vh b:=by
 unfold Xj
 cases hsa:Vu a<;>cases hsb:Vu b
 ·
  simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte,V3,hsa]
  have hsum:Vc (Vg a)+Vc (Vg b) < 2^B:=by
   simp only [Vh,hsa,hsb,Bool.false_eq_true,↓reduceIte] at hfit;omega
  rw [Yl _ _ hsum]
  simp only [Vh,hsa,hsb,Bool.false_eq_true,↓reduceIte]; omega
 ·
  simp only [Bool.bne_true,Bool.not_false,↓reduceIte,Xx]
  by_cases hle:Vc (Vg b)<=Vc (Vg a)
  ·
   simp only [hle,decide_true,↓reduceIte,V3,hsa,Bool.false_eq_true];rw [Xs _ _ hle];simp only [Vh,hsa,hsb,Bool.false_eq_true,↓reduceIte]; omega
  ·
   simp only [hle,decide_false,Bool.false_eq_true,↓reduceIte,V3,hsb];rw [Xs _ _ (by omega)];simp only [Vh,hsa,hsb,Bool.false_eq_true,↓reduceIte]; omega
 ·
  simp only [Bool.bne_false,↓reduceIte,Xx]
  by_cases hle:Vc (Vg b)<=Vc (Vg a)
  ·
   simp only [hle,decide_true,↓reduceIte,V3,hsa];rw [Xs _ _ hle];simp only [Vh,hsa,hsb,Bool.false_eq_true,↓reduceIte]; omega
  ·
   simp only [hle,decide_false,Bool.false_eq_true,↓reduceIte,V3,hsb,Bool.false_eq_true];rw [Xs _ _ (by omega)];simp only [Vh,hsa,hsb,Bool.false_eq_true,↓reduceIte]; omega
 ·
  simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte,V3,hsa]
  have hsum:Vc (Vg a)+Vc (Vg b) < 2^B:=by
   simp only [Vh,hsa,hsb,↓reduceIte] at hfit;omega
  rw [Yl _ _ hsum]
  simp only [Vh,hsa,hsb,↓reduceIte]; omega
lemma Jb {B:ℕ} (P:ℕ) (a b:Fin (1+B)->Bool)
  (hfit:(Vh a+Vh b).natAbs < 2^B) :
  Va P (Xj a b)=Va P a+Va P b:=by
 simp only [Va,Jw a b hfit,Int.cast_add,add_div]
lemma Kf (B:ℕ):Comp ((1+B)+(1+B)) (1+B) (80*B+40)
  (fun x=>Xj (fun i=>x (Fin.castAdd (1+B) i)) (fun i=>x (Fin.natAdd (1+B) i))):=by
 let aOf (x:Fin ((1+B)+(1+B))->Bool):=fun i=>x (Fin.castAdd (1+B) i)
 let bOf (x:Fin ((1+B)+(1+B))->Bool):=fun i=>x (Fin.natAdd (1+B) i)
 have hsa:Comp _ 1 0 (fun x _=>Vu (aOf x)) :=
  Comp.proj (fun _=>Fin.castAdd (1+B) (Fin.castAdd B 0)) (Comp.id _)
 have hsb:Comp _ 1 0 (fun x _=>Vu (bOf x)) :=
  Comp.proj (fun _=>Fin.natAdd (1+B) (Fin.castAdd B 0)) (Comp.id _)
 have hma:Comp _ B 0 (fun x=>Vg (aOf x)) :=
  Comp.proj (fun i=>Fin.castAdd (1+B) (Fin.natAdd 1 i)) (Comp.id _)
 have hmb:Comp _ B 0 (fun x=>Vg (bOf x)) :=
  Comp.proj (fun i=>Fin.natAdd (1+B) (Fin.natAdd 1 i)) (Comp.id _)
 have hxor:=(Comp.bit hsa hsb).2.2
 have hle_ba:Comp _ 1 (18*B+3) (fun x _=>Xc B (Vg (bOf x)) (Vg (aOf x))) :=
  Comp.ext (fun x _=>by rw [Vk,Vj])
   (Comp.mono (by omega) (Comp.comp (Comp.pair hmb hma) (Xy B)))
 have hadd:=Comp.pair hsa (Comp.ext (fun x i=>by rw [Vk,Vj])
   (Comp.comp (Comp.pair hma hmb) (Jr B)))
 have hsub1:=Comp.pair hsa (Comp.ext (fun x i=>by rw [Vk,Vj])
   (Comp.comp (Comp.pair hma hmb) (Js B)))
 have hsub2:=Comp.pair hsb (Comp.ext (fun x i=>by rw [Vk,Vj])
   (Comp.comp (Comp.pair hmb hma) (Js B)))
 have hdiff:=Comp.x6 hle_ba hsub1 hsub2
 have hres:=Comp.x6 hxor hdiff hadd
 refine Comp.ext (fun x j=>?_) (Comp.mono (by omega) hres)
 dsimp only [Xj,aOf,bOf,Y4]
 split_ifs<;>rfl
def Wj {B:ℕ} (a b:Fin (1+B)->Bool):Fin (1+B)->Bool :=
 Xj a (W6 b)
lemma y6 {B:ℕ} (P:ℕ) (a b:Fin (1+B)->Bool)
  (hfit:(Vh a - Vh b).natAbs < 2^B) :
  Va P (Wj a b)=Va P a - Va P b:=by
 unfold Wj
 have hfit':(Vh a+Vh (W6 b)).natAbs < 2^B:=by
  rw [Jv]; exact hfit
 rw [Jb P a (W6 b) hfit',Wt]; ring
lemma z6 (B:ℕ):Comp ((1+B)+(1+B)) (1+B) (80*B+42)
  (fun x=>Wj (fun i=>x (Fin.castAdd (1+B) i)) (fun i=>x (Fin.natAdd (1+B) i))):=by
 have ha:Comp _ (1+B) 0 (fun x i=>x (Fin.castAdd (1+B) i)):=Comp.proj (Fin.castAdd (1+B)) (Comp.id _)
 have hb:Comp _ (1+B) 0 (fun x i=>x (Fin.natAdd (1+B) i)):=Comp.proj (Fin.natAdd (1+B)) (Comp.id _)
 have hnb:=Comp.comp hb (Ke B)
 have hres:=Comp.comp (Comp.pair ha hnb) (Kf B)
 refine Comp.ext (fun x j=>?_) (Comp.mono (by omega) hres)
 simp only [Wj,Fin.append_left,Fin.append_right]
def Ve (B P:ℕ) (hPB:P<=B) (a b:Fin (1+B)->Bool):Fin (1+B)->Bool :=
 let prod:=W0 B (Vg a) (Vg b)
 let mag:Fin B->Bool:=fun i=>prod ⟨i.val+P,by omega⟩
 Y4 (xor (Vu a) (Vu b)) mag
lemma Jh {B P:ℕ} (hPB:P<=B) (a b:Fin (1+B)->Bool)
  (hfit:Vc (Vg a)*Vc (Vg b)/2^P < 2^B) :
  |Va P (Ve B P hPB a b) - Va P a*Va P b|<=(1/2:ℝ)^P:=by
 set prod:=W0 B (Vg a) (Vg b)
 set mag:Fin B->Bool:=fun i=>prod ⟨i.val+P,by omega⟩
 have hprod:Vc prod=Vc (Vg a)*Vc (Vg b):=Xt _ _
 have hmag:Vc mag=Vc prod/2^P:=by
  have hsplit:Vc prod =
    (∑ i:Fin P,if prod ⟨i.val,by omega⟩ then 2^i.val else 0) +
    2^P*(∑ j:Fin (2*B - P),if prod ⟨j.val+P,by omega⟩ then 2^j.val else 0):=by
   unfold Vc
   have hsum_add:(∑ i:Fin (2*B),if prod i then 2^i.val else 0) =
     (∑ i:Fin (P+(2*B - P)),if prod ⟨i.val,by omega⟩ then 2^i.val else 0):=by
    let e:Fin (2*B) ≃ Fin (P+(2*B - P)):=finCongr (by omega);refine (Equiv.sum_comp e.symm _).symm.trans ?_;refine sum_congr rfl fun i _=>?_;congr 1
   rw [hsum_add,Fin.sum_univ_add,mul_sum];congr 1;refine sum_congr rfl fun j _=>?_
   have hj:(Fin.natAdd P j).val=j.val+P:=by simp [Nat.add_comm]
   simp only [hj]
   cases prod ⟨j.val+P,by omega⟩<;>simp [pow_add,mul_comm]
  have hltP:(∑ i:Fin P,if prod ⟨i.val,by omega⟩ then 2^i.val else 0) < 2^P :=
   Xr (fun i:Fin P=>prod ⟨i.val,by omega⟩)
  have hdiv:Vc prod/2^P=∑ j:Fin (2*B - P),if prod ⟨j.val+P,by omega⟩ then 2^j.val else 0:=by
   conv_lhs=>rw [hsplit]
   rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)),Nat.div_eq_of_lt hltP,Nat.zero_add]
  have hhi_zero:∀ j:Fin (2*B - P),B<=j.val->prod ⟨j.val+P,by omega⟩=false:=by
   intro j hj
   by_contra hne
   have ht:prod ⟨j.val+P,by omega⟩=true:=by cases h:prod ⟨j.val+P,by omega⟩<;>simp_all
   have hge:2^j.val<=∑ j':Fin (2*B - P),if prod ⟨j'.val+P,by omega⟩ then 2^j'.val else 0:=by
    have hmem:=single_le_sum (f:=fun j':Fin (2*B - P)=>if prod ⟨j'.val+P,by omega⟩ then 2^j'.val else 0)
     (fun _ _=>Nat.zero_le _) (mem_univ j)
    simpa [ht] using hmem
   have hpow:2^B<=2^j.val:=Nat.pow_le_pow_right (by omega) hj
   have hfit':Vc prod/2^P < 2^B:=by rwa [hprod]
   rw [hdiv] at hfit';omega
  rw [hdiv];unfold Vc mag
  have hsum_split:(∑ j:Fin (2*B - P),if prod ⟨j.val+P,by omega⟩ then 2^j.val else 0) =
    (∑ j:Fin (B+(2*B - P - B)),if prod ⟨j.val+P,by omega⟩ then 2^j.val else 0):=by
   let e:Fin (2*B - P) ≃ Fin (B+(2*B - P - B)):=finCongr (by omega);refine (Equiv.sum_comp e.symm _).symm.trans ?_;refine sum_congr rfl fun j _=>?_;congr 1
  rw [hsum_split,Fin.sum_univ_add]
  have hz:(∑ j:Fin (2*B - P - B),if prod ⟨(Fin.natAdd B j).val+P,by omega⟩ then 2^(Fin.natAdd B j).val else 0)=0:=by
   refine sum_eq_zero fun j _=>?_;have h0:=hhi_zero ⟨B+j.val,by omega⟩ (by simp);simp [Fin.val_natAdd,h0]
  rw [hz,add_zero];rfl
 set A:ℕ:=Vc (Vg a)
 set C:ℕ:=Vc (Vg b)
 set Q:ℕ:=(A*C)/2^P
 have hQ:Vc mag=Q:=hmag.trans (by rw [hprod])
 have hdiv_bound:(Q:ℝ)*(2:ℝ)^P<=(A:ℝ)*(C:ℝ) ∧
   (A:ℝ)*(C:ℝ) < ((Q:ℝ)+1)*(2:ℝ)^P:=by
  have h1:Q*2^P<=A*C:=Nat.div_mul_le_self _ _
  have h2:A*C < (Q+1)*2^P:=by
   have hm1:2^P*Q+(A*C) % 2^P=A*C:=Nat.div_add_mod (A*C) (2^P);have hm2:(A*C) % 2^P < 2^P:=Nat.mod_lt (A*C) (Nat.pow_pos (by omega:0 < 2) (n:=P));nlinarith
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
 have h2P:(0:ℝ) < (2:ℝ)^P:=pow_pos (by norm_num) P
 have hdiff_nat:|(Q:ℝ)/(2:ℝ)^P - ((A:ℝ)/(2:ℝ)^P)*((C:ℝ)/(2:ℝ)^P)|<=(1/2:ℝ)^P:=by
  have hrew:(Q:ℝ)/(2:ℝ)^P - ((A:ℝ)/(2:ℝ)^P)*((C:ℝ)/(2:ℝ)^P) =
    ((Q:ℝ)*(2:ℝ)^P - (A:ℝ)*(C:ℝ))/((2:ℝ)^P*(2:ℝ)^P):=by
   field_simp [h2P.ne']
  rw [hrew,abs_div,abs_of_pos (mul_pos h2P h2P),one_div,inv_pow,div_le_iff₀ (mul_pos h2P h2P)]
  have habs:|(Q:ℝ)*(2:ℝ)^P - (A:ℝ)*(C:ℝ)|<=(2:ℝ)^P:=by
   rw [abs_le]; constructor<;>linarith
  have hmul:((2:ℝ)^P)⁻¹*((2:ℝ)^P*(2:ℝ)^P)=(2:ℝ)^P:=by
   field_simp [h2P.ne']
  linarith
 unfold Ve Va
 rw [V3]
 simp only [Vh]
 cases hsa:Vu a<;>cases hsb:Vu b
 ·
  simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte,Int.cast_natCast];change |(Vc mag:ℝ)/(2:ℝ)^P - ((A:ℝ)/(2:ℝ)^P)*((C:ℝ)/(2:ℝ)^P)|<=_;rw [hQ]; exact hdiff_nat
 ·
  simp only [Bool.bne_true,Bool.not_false,↓reduceIte,Bool.false_eq_true,Int.cast_neg,Int.cast_natCast];change |(-(Vc mag:ℝ))/(2:ℝ)^P - ((A:ℝ)/(2:ℝ)^P)*((-(C:ℝ))/(2:ℝ)^P)|<=_
  rw [hQ,show (-(Q:ℝ))/(2:ℝ)^P - ((A:ℝ)/(2:ℝ)^P)*((-(C:ℝ))/(2:ℝ)^P) =
    -((Q:ℝ)/(2:ℝ)^P - ((A:ℝ)/(2:ℝ)^P)*((C:ℝ)/(2:ℝ)^P)) by ring,abs_neg]
  exact hdiff_nat
 ·
  simp only [Bool.bne_false,↓reduceIte,Bool.false_eq_true,Int.cast_neg,Int.cast_natCast];change |(-(Vc mag:ℝ))/(2:ℝ)^P - ((-(A:ℝ))/(2:ℝ)^P)*((C:ℝ)/(2:ℝ)^P)|<=_
  rw [hQ,show (-(Q:ℝ))/(2:ℝ)^P - ((-(A:ℝ))/(2:ℝ)^P)*((C:ℝ)/(2:ℝ)^P) =
    -((Q:ℝ)/(2:ℝ)^P - ((A:ℝ)/(2:ℝ)^P)*((C:ℝ)/(2:ℝ)^P)) by ring,abs_neg]
  exact hdiff_nat
 ·
  simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte,Int.cast_neg,Int.cast_natCast];change |(Vc mag:ℝ)/(2:ℝ)^P - ((-(A:ℝ))/(2:ℝ)^P)*((-(C:ℝ))/(2:ℝ)^P)|<=_
  rw [hQ,show (-(A:ℝ))/(2:ℝ)^P*((-(C:ℝ))/(2:ℝ)^P) =
    ((A:ℝ)/(2:ℝ)^P)*((C:ℝ)/(2:ℝ)^P) by ring]
  exact hdiff_nat
lemma J6 (B P:ℕ) (hPB:P<=B) :
  Comp ((1+B)+(1+B)) (1+B) (40*B*B+6*B+10)
   (fun x=>Ve B P hPB (fun i=>x (Fin.castAdd (1+B) i)) (fun i=>x (Fin.natAdd (1+B) i))):=by
 have hsa:Comp _ 1 0 (fun x _=>Vu (fun i=>x (Fin.castAdd (1+B) i))) :=
  Comp.proj (fun _=>Fin.castAdd (1+B) (Fin.castAdd B 0)) (Comp.id _)
 have hsb:Comp _ 1 0 (fun x _=>Vu (fun i=>x (Fin.natAdd (1+B) i))) :=
  Comp.proj (fun _=>Fin.natAdd (1+B) (Fin.castAdd B 0)) (Comp.id _)
 have hma:Comp _ B 0 (fun x=>Vg (fun i=>x (Fin.castAdd (1+B) i))) :=
  Comp.proj (fun i=>Fin.castAdd (1+B) (Fin.natAdd 1 i)) (Comp.id _)
 have hmb:Comp _ B 0 (fun x=>Vg (fun i=>x (Fin.natAdd (1+B) i))) :=
  Comp.proj (fun i=>Fin.natAdd (1+B) (Fin.natAdd 1 i)) (Comp.id _)
 have hxor:=(Comp.bit hsa hsb).2.2
 have hprod:=Comp.comp (Comp.pair hma hmb) (Qb B)
 have hmag:=Comp.proj (fun i:Fin B=>(⟨i.val+P,by omega⟩:Fin (2*B))) hprod
 refine Comp.ext (fun x j=>?_) (Comp.mono (by omega) (Comp.pair hxor hmag))
 simp only [Ve,Y4,Vk,Vj]
def Wc (B P:ℕ) (hPB:P<=B) (a b:Fin (1+B)->Bool):Fin (1+B)->Bool :=
 let num:=V7 B P (Vg a)
 let mag:=Qc B num (Vg b)
 Y4 (xor (Vu a) (Vu b)) mag
lemma Ji {B P:ℕ} (hPB:P<=B) (a b:Fin (1+B)->Bool)
  (hb:0 < Vc (Vg b))
  (hfit:Vc (Vg a)*2^P < 2^B*Vc (Vg b)) :
  |Va P (Wc B P hPB a b) - Va P a/Va P b|<=(1/2:ℝ)^P:=by
 set A:ℕ:=Vc (Vg a)
 set C:ℕ:=Vc (Vg b)
 have hnum:Vc (V7 B P (Vg a))=A*2^P:=Wh hPB _
 have hQ:Vc (Qc B (V7 B P (Vg a)) (Vg b))=(A*2^P)/C:=by
  rw [Zu _ _ hb (by rwa [hnum]),hnum]
 set Q:ℕ:=(A*2^P)/C
 have hCpos:(0:ℝ) < (C:ℝ):=by exact_mod_cast hb
 have h2P:(0:ℝ) < (2:ℝ)^P:=pow_pos (by norm_num) P
 have hdiv_bound:(Q:ℝ)*(C:ℝ)<=(A:ℝ)*(2:ℝ)^P ∧
   (A:ℝ)*(2:ℝ)^P < ((Q:ℝ)+1)*(C:ℝ):=by
  have h1:Q*C<=A*2^P:=Nat.div_mul_le_self _ _
  have h2:A*2^P < (Q+1)*C:=by
   have hm1:C*Q+(A*2^P) % C=A*2^P:=Nat.div_add_mod (A*2^P) C;have hm2:(A*2^P) % C < C:=Nat.mod_lt (A*2^P) hb;nlinarith
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
 have hdiff_nat:|(Q:ℝ)/(2:ℝ)^P - ((A:ℝ)/(2:ℝ)^P)/((C:ℝ)/(2:ℝ)^P)|<=(1/2:ℝ)^P:=by
  have hrew:(Q:ℝ)/(2:ℝ)^P - ((A:ℝ)/(2:ℝ)^P)/((C:ℝ)/(2:ℝ)^P) =
    ((Q:ℝ)*(C:ℝ) - (A:ℝ)*(2:ℝ)^P)/((2:ℝ)^P*(C:ℝ)):=by
   field_simp [h2P.ne',hCpos.ne']
  rw [hrew,abs_div,abs_of_pos (mul_pos h2P hCpos),one_div,inv_pow,div_le_iff₀ (mul_pos h2P hCpos)]
  have habs:|(Q:ℝ)*(C:ℝ) - (A:ℝ)*(2:ℝ)^P|<=(C:ℝ):=by
   rw [abs_le]; constructor<;>linarith
  have hmul:((2:ℝ)^P)⁻¹*((2:ℝ)^P*(C:ℝ))=(C:ℝ):=by
   field_simp [h2P.ne']
  linarith
 unfold Wc Va
 rw [V3]
 simp only [Vh]
 cases hsa:Vu a<;>cases hsb:Vu b
 ·
  simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte,Int.cast_natCast];change |(Vc _:ℝ)/(2:ℝ)^P - ((A:ℝ)/(2:ℝ)^P)/((C:ℝ)/(2:ℝ)^P)|<=_;rw [hQ]; exact hdiff_nat
 ·
  simp only [Bool.bne_true,Bool.not_false,↓reduceIte,Bool.false_eq_true,Int.cast_neg,Int.cast_natCast];change |(-(Vc _:ℝ))/(2:ℝ)^P - ((A:ℝ)/(2:ℝ)^P)/((-(C:ℝ))/(2:ℝ)^P)|<=_
  rw [hQ,show (-(Q:ℝ))/(2:ℝ)^P - ((A:ℝ)/(2:ℝ)^P)/((-(C:ℝ))/(2:ℝ)^P) =
    -((Q:ℝ)/(2:ℝ)^P - ((A:ℝ)/(2:ℝ)^P)/((C:ℝ)/(2:ℝ)^P)) by ring,abs_neg]
  exact hdiff_nat
 ·
  simp only [Bool.bne_false,↓reduceIte,Bool.false_eq_true,Int.cast_neg,Int.cast_natCast];change |(-(Vc _:ℝ))/(2:ℝ)^P - ((-(A:ℝ))/(2:ℝ)^P)/((C:ℝ)/(2:ℝ)^P)|<=_
  rw [hQ,show (-(Q:ℝ))/(2:ℝ)^P - ((-(A:ℝ))/(2:ℝ)^P)/((C:ℝ)/(2:ℝ)^P) =
    -((Q:ℝ)/(2:ℝ)^P - ((A:ℝ)/(2:ℝ)^P)/((C:ℝ)/(2:ℝ)^P)) by ring,abs_neg]
  exact hdiff_nat
 ·
  simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte,Int.cast_neg,Int.cast_natCast];change |(Vc _:ℝ)/(2:ℝ)^P - ((-(A:ℝ))/(2:ℝ)^P)/((-(C:ℝ))/(2:ℝ)^P)|<=_
  rw [hQ,show ((-(A:ℝ))/(2:ℝ)^P)/((-(C:ℝ))/(2:ℝ)^P) =
    ((A:ℝ)/(2:ℝ)^P)/((C:ℝ)/(2:ℝ)^P) by ring]
  exact hdiff_nat
lemma J7 (B P:ℕ) (hPB:P<=B) :
  Comp ((1+B)+(1+B)) (1+B) (B*(40*B*B+50*B+14)+12)
   (fun x=>Wc B P hPB (fun i=>x (Fin.castAdd (1+B) i)) (fun i=>x (Fin.natAdd (1+B) i))):=by
 have hsa:Comp _ 1 0 (fun x _=>Vu (fun i=>x (Fin.castAdd (1+B) i))) :=
  Comp.proj (fun _=>Fin.castAdd (1+B) (Fin.castAdd B 0)) (Comp.id _)
 have hsb:Comp _ 1 0 (fun x _=>Vu (fun i=>x (Fin.natAdd (1+B) i))) :=
  Comp.proj (fun _=>Fin.natAdd (1+B) (Fin.castAdd B 0)) (Comp.id _)
 have hma:Comp _ B 0 (fun x=>Vg (fun i=>x (Fin.castAdd (1+B) i))) :=
  Comp.proj (fun i=>Fin.castAdd (1+B) (Fin.natAdd 1 i)) (Comp.id _)
 have hmb:Comp _ B 0 (fun x=>Vg (fun i=>x (Fin.natAdd (1+B) i))) :=
  Comp.proj (fun i=>Fin.natAdd (1+B) (Fin.natAdd 1 i)) (Comp.id _)
 have hxor:=(Comp.bit hsa hsb).2.2
 have hnum:=Comp.comp hma (Ye B P)
 have hmag:=Comp.comp (Comp.pair hnum hmb) (K8 B)
 refine Comp.ext (fun x j=>?_) (Comp.mono (by omega) (Comp.pair hxor hmag))
 simp only [Wc,Y4,Vk,Vj]
def X3 (B P:ℕ) (hPB:P<=B) (a:Fin (1+B)->Bool):Fin (1+B)->Bool :=
 Y4 false (Zk B (V7 B P (Vg a)))
lemma Q1 {B P:ℕ} (hPB:P<=B) (a:Fin (1+B)->Bool)
  (ha:0<=Va P a) :
  |Va P (X3 B P hPB a) - Real.sqrt (Va P a)|<=(1/2:ℝ)^P:=by
 set A:ℕ:=Vc (Vg a)
 have h2P:(0:ℝ) < (2:ℝ)^P:=pow_pos (by norm_num) P
 have ha_eq:Va P a=(A:ℝ)/(2:ℝ)^P:=by
  unfold Va Vh at ha ⊢
  cases hs:Vu a
  · simp [hs,A]
  ·
   simp only [hs,↓reduceIte,Int.cast_neg,Int.cast_natCast] at ha ⊢
   have hA0:(A:ℝ)=0:=by
    have h1:(-(A:ℝ)) ≥ 0:=by
     have:=mul_nonneg ha h2P.le
     rwa [div_mul_cancel₀ _ h2P.ne'] at this
    linarith [Nat.cast_nonneg (α:=ℝ) A]
   have hA0':Vc (Vg a)=0:=by exact_mod_cast hA0
   simp [hA0',A]
 have hsh:Vc (V7 B P (Vg a))=A*2^P:=Wh hPB _
 set Q:ℕ:=Nat.sqrt (A*2^P)
 have hQ:Vc (Zk B (V7 B P (Vg a)))=Q:=by
  rw [Jg,hsh]
 have hq1:(Q:ℝ)^2<=(A:ℝ)*(2:ℝ)^P:=by
  have:Q*Q<=A*2^P:=Nat.sqrt_le (A*2^P)
  rw [sq]; exact_mod_cast this
 have hq2:(A:ℝ)*(2:ℝ)^P < ((Q:ℝ)+1)^2:=by
  have:A*2^P < (Q+1)*(Q+1):=Nat.lt_succ_sqrt (A*2^P)
  rw [sq]; exact_mod_cast this
 have hsqrt_ge:(Q:ℝ)<=Real.sqrt ((A:ℝ)*(2:ℝ)^P):=by
  rw [Real.le_sqrt (Nat.cast_nonneg Q) (by positivity)]; exact hq1
 have hsqrt_lt:Real.sqrt ((A:ℝ)*(2:ℝ)^P) < (Q:ℝ)+1:=by
  rw [Real.sqrt_lt' (by positivity)]; exact hq2
 have hsqrt_eq:Real.sqrt (Va P a)=Real.sqrt ((A:ℝ)*(2:ℝ)^P)/(2:ℝ)^P:=by
  rw [ha_eq,Real.sqrt_div (Nat.cast_nonneg A)]
  have hmul:Real.sqrt ((A:ℝ)*(2:ℝ)^P)=Real.sqrt (A:ℝ)*Real.sqrt ((2:ℝ)^P) :=
   Real.sqrt_mul (Nat.cast_nonneg A) _
  rw [hmul]
  have hsq:Real.sqrt ((2:ℝ)^P)*Real.sqrt ((2:ℝ)^P)=(2:ℝ)^P :=
   Real.mul_self_sqrt h2P.le
  have hne:Real.sqrt ((2:ℝ)^P)≠0:=(Real.sqrt_pos.mpr h2P).ne';field_simp [hne,h2P.ne'];rw [sq,hsq]
 unfold X3 Va
 rw [V3]
 simp only [Bool.false_eq_true,↓reduceIte,Int.cast_natCast]
 change |(Vc _:ℝ)/(2:ℝ)^P - Real.sqrt (Va P a)|<=_
 rw [hQ,hsqrt_eq,← sub_div,abs_div,abs_of_pos h2P,one_div,inv_pow,div_le_iff₀ h2P]
 have habs:|(Q:ℝ) - Real.sqrt ((A:ℝ)*(2:ℝ)^P)|<=1:=by
  rw [abs_le]; constructor<;>linarith
 have hmul:((2:ℝ)^P)⁻¹*(2:ℝ)^P=1:=inv_mul_cancel₀ h2P.ne'
 linarith
lemma Jx (B P:ℕ) (hPB:P<=B) :
  Comp (1+B) (1+B) (B*(40*B*B+50*B+16)+10) (X3 B P hPB):=by
 have hf:=Comp.const (1+B) 1 (fun _=>false)
 have hm:Comp _ B 0 (fun x=>Vg x):=Comp.proj (Fin.natAdd 1) (Comp.id _)
 have hsh:=Comp.comp hm (Ye B P)
 have hsq:=Comp.comp hsh (Ku B)
 exact Comp.mono (by omega) (Comp.pair hf hsq)
lemma Comp.x6' {n k sc s₁ s₂:ℕ}
  {c:(Fin n->Bool)->Bool} {a b:(Fin n->Bool)->(Fin k->Bool)}
  (hc:Comp n 1 sc (fun x _=>c x))
  (ha:Comp n k s₁ a) (hb:Comp n k s₂ b) :
  Comp n k (sc+s₁+s₂+4*k) (fun x=>if c x then a x else b x) :=
 Comp.ext (fun x j=>by split_ifs<;>rfl) (Comp.x6 hc ha hb)
def Vq {k w:ℕ} (v:Fin k->Fin w->Bool):Fin (k*w)->Bool :=
 fun idx=>let p:=finProdFinEquiv.symm idx; v p.1 p.2
def Vl {k w:ℕ} (x:Fin (k*w)->Bool) (i:Fin k) (j:Fin w):Bool :=
 x (finProdFinEquiv (i,j))
lemma Vz {k w:ℕ} (v:Fin k->Fin w->Bool) :
  Vl (Vq v)=v:=by
 funext i j
 simp [Vl,Vq]
lemma V8 {k w:ℕ} (x:Fin (k*w)->Bool) :
  Vq (Vl x)=x:=by
 funext idx
 unfold Vq Vl
 exact congrArg x (Equiv.apply_symm_apply finProdFinEquiv idx)
lemma Comp.x8 {n k w s:ℕ} {f:(Fin n->Bool)->(Fin (k*w)->Bool)}
  (i:Fin k) (hf:Comp n (k*w) s f) :
  Comp n w s (fun x=>Vl (f x) i) :=
 Comp.proj (fun j=>finProdFinEquiv (i,j)) hf
lemma Comp.x9 {n w s:ℕ} :
  ∀ {k:ℕ} {f:Fin k->(Fin n->Bool)->(Fin w->Bool)},
   (∀ i:Fin k,Comp n w s (f i)) ->
   Comp n (k*w) (k*s) (fun x=>Vq (fun i=>f i x))
 | 0,f,_=>by
  refine ⟨[],fun j=>Fin.elim0 (by simpa using j),fun _ hg=>by simp at hg,
   fun _ h=>by simp at h,Nat.zero_le _,fun j=>Fin.elim0 (by simpa using j),
   fun _ j=>Fin.elim0 (by simpa using j)⟩
 | k+1,f,hf=>by
  have hprev:=Comp.x9 (k:=k) (f:=fun i=>f i.castSucc) (fun i=>hf i.castSucc);have hlast:=hf (Fin.last k);have hp:=Comp.pair hprev hlast;have hcast:(k+1)*w=k*w+w:=Nat.succ_mul k w
  let π:Fin ((k+1)*w)->Fin (k*w+w):=fun idx=>⟨idx.1,hcast ▸ idx.2⟩;have hproj:=Comp.proj π (Comp.mono (s₂:=(k+1)*s) (Nat.succ_mul k s).ge hp);refine Comp.ext (fun x idx=>?_) hproj;dsimp only [Vq,π]
  set p:=finProdFinEquiv.symm idx
  have hidx_val:idx.1=p.1.1*w+p.2.1:=by
   have hp_eq:finProdFinEquiv p=idx:=Equiv.apply_symm_apply finProdFinEquiv idx;rw [← hp_eq]; simp [finProdFinEquiv]; ring
  by_cases hlt:p.1.1 < k
  ·
   have hlt2:idx.1 < k*w:=by
    rw [hidx_val]
    have:p.1.1+1<=k:=hlt
    calc
     p.1.1*w+p.2.1 < p.1.1*w+w:=Nat.add_lt_add_left p.2.2 _
     _=(p.1.1+1)*w:=by ring
     _<=k*w:=Nat.mul_le_mul_right w this
   have heq:(⟨idx.1,hcast ▸ idx.2⟩:Fin (k*w+w))=Fin.castAdd w ⟨idx.1,hlt2⟩ :=
    Fin.ext rfl
   rw [heq,Fin.append_left];dsimp only [Vq]
   have hsymm:finProdFinEquiv.symm (⟨idx.1,hlt2⟩:Fin (k*w))=(⟨p.1.1,hlt⟩,p.2):=by
    apply finProdFinEquiv.injective;rw [Equiv.apply_symm_apply];apply Fin.ext;simp only [finProdFinEquiv,Equiv.coe_fn_mk,Fin.val_mk];linarith
   rw [hsymm];rfl
  ·
   have hp1:p.1=Fin.last k:=Fin.ext (by have:=p.1.2; simp [Fin.last]; omega)
   have hge:k*w<=idx.1:=by rw [hidx_val,hp1]; exact Nat.le_add_right _ _
   have heq:(⟨idx.1,hcast ▸ idx.2⟩:Fin (k*w+w))=Fin.natAdd (k*w) p.2:=by
    apply Fin.ext; simp [Fin.natAdd,hidx_val,hp1]
   rw [heq,Fin.append_right,hp1]
lemma Comp.w0 {n k₁ k₂ s₁ s₂:ℕ}
  {a:(Fin n->Bool)->(Fin k₁->Bool)}
  {g:(Fin n->Bool)->(Fin k₁->Bool)->(Fin k₂->Bool)}
  (ha:Comp n k₁ s₁ a)
  (hg:Comp (n+k₁) k₂ s₂ (fun xy=>g (fun i=>xy (Fin.castAdd k₁ i)) (fun i=>xy (Fin.natAdd n i)))) :
  Comp n k₂ (s₁+s₂) (fun x=>g x (a x)):=by
 have hp:=Comp.pair (Comp.id n) ha
 have hc:=Comp.comp hp hg
 refine Comp.ext (fun x j=>?_) (Comp.mono (by omega) hc)
 have h1:(fun i:Fin n=>Fin.append x (a x) (Fin.castAdd k₁ i))=x:=Vk x (a x)
 have h2:(fun i:Fin k₁=>Fin.append x (a x) (Fin.natAdd n i))=a x:=Vj x (a x)
 rw [h1,h2]
def Xf (B:ℕ):ℕ:=80*B+42
def Y8 (B:ℕ):ℕ:=80*B+40
def Yc (B:ℕ):ℕ:=40*B*B+44*B+12
def Q0 (B:ℕ):ℕ:=B*(40*B*B+50*B+14)+12
def Kn (B:ℕ):ℕ:=B*(40*B*B+50*B+16)+10
lemma Comp.w5 {n B s₁ s₂:ℕ} {a b:(Fin n->Bool)->(Fin (1+B)->Bool)}
  (ha:Comp n (1+B) s₁ a) (hb:Comp n (1+B) s₂ b) :
  Comp n (1+B) (s₁+s₂+Xf B) (fun x=>Xj (a x) (b x)):=by
 have hc:=Comp.comp (Comp.pair ha hb) (Kf B)
 refine Comp.ext (fun x j=>?_) (Comp.mono (by unfold Xf; omega) hc)
 simp only [Vk,Vj]
lemma Comp.w6 {n B s₁ s₂:ℕ} {a b:(Fin n->Bool)->(Fin (1+B)->Bool)}
  (ha:Comp n (1+B) s₁ a) (hb:Comp n (1+B) s₂ b) :
  Comp n (1+B) (s₁+s₂+Xf B) (fun x=>Wj (a x) (b x)):=by
 have hc:=Comp.comp (Comp.pair ha hb) (z6 B)
 refine Comp.ext (fun x j=>?_) (Comp.mono (by unfold Xf; omega) hc)
 simp only [Vk,Vj]
lemma Comp.w7 {n B s:ℕ} {a:(Fin n->Bool)->(Fin (1+B)->Bool)}
  (ha:Comp n (1+B) s a) :
  Comp n (1+B) (s+1) (fun x=>W6 (a x)) :=
 Comp.comp ha (Ke B)
lemma Comp.w8 {n B s:ℕ} {a:(Fin n->Bool)->(Fin (1+B)->Bool)}
  (ha:Comp n (1+B) s a) :
  Comp n (1+B) (s+2) (fun x=>Qo (a x)) :=
 Comp.mono (by omega) (Comp.comp ha (z5 B))
lemma Comp.w9 {n B s₁ s₂:ℕ} {a b:(Fin n->Bool)->(Fin (1+B)->Bool)}
  (ha:Comp n (1+B) s₁ a) (hb:Comp n (1+B) s₂ b) :
  Comp n 1 (s₁+s₂+Y8 B) (fun x _=>Xp (a x) (b x)):=by
 have hc:=Comp.comp (Comp.pair ha hb) (y1 B)
 refine Comp.ext (fun x j=>?_) (Comp.mono (by unfold Y8; omega) hc)
 simp only [Vk,Vj]
lemma Comp.v3 {n B P s₁ s₂:ℕ} (hPB:P<=B) {a b:(Fin n->Bool)->(Fin (1+B)->Bool)}
  (ha:Comp n (1+B) s₁ a) (hb:Comp n (1+B) s₂ b) :
  Comp n (1+B) (s₁+s₂+Yc B) (fun x=>Ve B P hPB (a x) (b x)):=by
 have hc:=Comp.comp (Comp.pair ha hb) (J6 B P hPB)
 refine Comp.ext (fun x j=>?_) (Comp.mono (by unfold Yc; omega) hc)
 simp only [Vk,Vj]
lemma Comp.v4 {n B P s₁ s₂:ℕ} (hPB:P<=B) {a b:(Fin n->Bool)->(Fin (1+B)->Bool)}
  (ha:Comp n (1+B) s₁ a) (hb:Comp n (1+B) s₂ b) :
  Comp n (1+B) (s₁+s₂+Q0 B) (fun x=>Wc B P hPB (a x) (b x)):=by
 have hc:=Comp.comp (Comp.pair ha hb) (J7 B P hPB)
 refine Comp.ext (fun x j=>?_) (Comp.mono (by unfold Q0; omega) hc)
 simp only [Vk,Vj]
lemma Comp.v5 {n B P s:ℕ} (hPB:P<=B) {a:(Fin n->Bool)->(Fin (1+B)->Bool)}
  (ha:Comp n (1+B) s a) :
  Comp n (1+B) (s+Kn B) (fun x=>X3 B P hPB (a x)) :=
 Comp.mono (by unfold Kn; omega) (Comp.comp ha (Jx B P hPB))
def Yg (B:ℕ):∀ {k:ℕ},(Fin k->Fin (1+B)->Bool)->(Fin (1+B)->Bool)
 | 0,_=>X9 B 0
 | k+1,v=>Xj (Yg B (fun i:Fin k=>v i.castSucc)) (v (Fin.last k))
lemma Yu {B:ℕ} :
  ∀ {k:ℕ} (v:Fin k->Fin (1+B)->Bool),
   (∑ i:Fin k,(Vh (v i)).natAbs) < 2^B ->
   Vh (Yg B v)=∑ i:Fin k,Vh (v i)
 | 0,_,_=>by simp [Yg,X9,V3,Xk]
 | k+1,v,hbound=>by
  have hsplit:∑ i:Fin (k+1),(Vh (v i)).natAbs =
    (∑ i:Fin k,(Vh (v i.castSucc)).natAbs)+(Vh (v (Fin.last k))).natAbs :=
   Fin.sum_univ_castSucc _
  have hprev_lt:(∑ i:Fin k,(Vh (v i.castSucc)).natAbs) < 2^B:=by omega
  have ih:=Yu (fun i:Fin k=>v i.castSucc) hprev_lt
  have hfit:(Vh (Yg B (fun i:Fin k=>v i.castSucc))+Vh (v (Fin.last k))).natAbs < 2^B:=by
   rw [ih]
   calc
    ((∑ i:Fin k,Vh (v i.castSucc))+Vh (v (Fin.last k))).natAbs
    _<=(∑ i:Fin k,Vh (v i.castSucc)).natAbs+(Vh (v (Fin.last k))).natAbs :=
     Int.natAbs_add_le _ _
    _<=(∑ i:Fin k,(Vh (v i.castSucc)).natAbs)+(Vh (v (Fin.last k))).natAbs :=
     Nat.add_le_add_right (Int.natAbs_sum_le _ _) _
    _ < 2^B:=by omega
  rw [Yg,Jw _ _ hfit,ih,Fin.sum_univ_castSucc]
lemma Yp {B P:ℕ} {k:ℕ} (v:Fin k->Fin (1+B)->Bool)
  (hbound:∑ i:Fin k,|Va P (v i)| < (2:ℝ)^B/(2:ℝ)^P) :
  Va P (Yg B v)=∑ i:Fin k,Va P (v i):=by
 have h2P:(0:ℝ) < (2:ℝ)^P:=pow_pos (by norm_num) P
 have habs_eq:∀ i:Fin k,|Va P (v i)|=((Vh (v i)).natAbs:ℝ)/(2:ℝ)^P:=by
  intro i; unfold Va; rw [abs_div,abs_of_pos h2P,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
 have hnat:(∑ i:Fin k,(Vh (v i)).natAbs) < 2^B:=by
  have h1:((∑ i:Fin k,(Vh (v i)).natAbs:ℕ):ℝ) < ((2^B:ℕ):ℝ):=by
   rw [Nat.cast_sum]
   have h2:(∑ i:Fin k,((Vh (v i)).natAbs:ℝ))/(2:ℝ)^P < (2:ℝ)^B/(2:ℝ)^P:=by
    rw [sum_div]
    convert hbound using 1
    exact sum_congr rfl (fun i _=>(habs_eq i).symm)
   have h3:=(div_lt_div_iff_of_pos_right h2P).mp h2
   simpa using h3
  exact_mod_cast h1
 unfold Va
 rw [Yu v hnat,Int.cast_sum,sum_div]
lemma Comp.v6 {n B s:ℕ} :
  ∀ {k:ℕ} {f:Fin k->(Fin n->Bool)->(Fin (1+B)->Bool)},
   (∀ i:Fin k,Comp n (1+B) s (f i)) ->
   Comp n (1+B) (k*(s+Xf B)+2) (fun x=>Yg B (fun i=>f i x))
 | 0,_,_=>Comp.mono (by omega) (Comp.const n (1+B) (X9 B 0))
 | k+1,f,hf=>by
  have hprev:=Comp.v6 (k:=k) (f:=fun i=>f i.castSucc) (fun i=>hf i.castSucc);have hlast:=hf (Fin.last k);exact Comp.mono (by rw [Nat.succ_mul]; omega) (Comp.w5 hprev hlast)
def Wr (m:ℕ) (c:ℝ) (P:Fin m->Fin m->ℝ):Prop :=
 Xa P∧0 < c∧∀ v:Fin m->ℝ,c*∑ i,(v i)^2<=Vb P v
lemma Vr {m:ℕ} {c:ℝ} {P:Fin m->Fin m->ℝ}
  (hP:Wr m c P):Yj P :=
 ⟨hP.1,fun v=>le_trans (mul_nonneg hP.2.1.le (sum_nonneg (fun _ _=>sq_nonneg _))) (hP.2.2 v)⟩
lemma Ws {m:ℕ} {P:Fin m->Fin m->ℝ}
  (hSym:Xa P) (hPSD:Yj P) (u v:Fin m->ℝ) :
  (∑ i,∑ j,u i*P i j*v j)^2<=Vb P u*Vb P v:=by
 set a:=Vb P u
 set b:=∑ i,∑ j,u i*P i j*v j
 set c:=Vb P v
 have ha:0<=a:=hPSD.2 u
 have hc:0<=c:=hPSD.2 v
 have hquad:∀ t:ℝ,0<=t^2*a+2*t*b+c:=by
  intro t;have h:=hPSD.2 (fun i=>t*u i+v i)
  have hexp:Vb P (fun i=>t*u i+v i)=t^2*a+2*t*b+c:=by
   have hsym_sum:∑ i,∑ j,v i*P i j*u j=b:=by
    rw [sum_comm]
    exact sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>by
     rw [hSym j i]; ring))
   have h1:Vb P (fun i=>t*u i+v i) =
     t^2*(∑ i,∑ j,u i*P i j*u j) +
     t*(∑ i,∑ j,u i*P i j*v j) +
     t*(∑ i,∑ j,v i*P i j*u j) +
     (∑ i,∑ j,v i*P i j*v j):=by
    unfold Vb;simp only [mul_sum];rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib];refine sum_congr rfl (fun i _=>?_);rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl (fun j _=>by ring)
   rw [h1,hsym_sum];change t^2*a+t*b+t*b+c=t^2*a+2*t*b+c;ring
  linarith
 by_cases ha0:a=0
 ·
  rw [ha0,zero_mul]
  have hb0:b=0:=by
   by_contra hne
   have h:=hquad (-(c+1)/(2*b));rw [ha0,mul_zero,zero_add] at h
   have hcancel:2*(-(c+1)/(2*b))*b=-(c+1):=by field_simp [hne]
   linarith
  rw [hb0]; norm_num
 ·
  have ha_pos:0 < a:=lt_of_le_of_ne ha (Ne.symm ha0);have h:=hquad (-b/a)
  have hsimp:(-b/a)^2*a+2*(-b/a)*b+c=(a*c - b^2)/a:=by
   field_simp [ha_pos.ne']; ring
  rw [hsimp,div_nonneg_iff] at h;rcases h with ⟨h1,_⟩ | ⟨_,h2⟩
  · linarith
  · linarith
lemma Qe {m:ℕ} {A B:Fin m->Fin m->ℝ}
  (hSymA:Xa A) (hPSDA:Yj A)
  (hLe:∀ v,Vb A v<=Vb B v)
  (u v w:Fin m->ℝ)
  (hu:∀ i,∑ j,A i j*u j=w i)
  (hv:∀ i,∑ j,B i j*v j=w i) :
  Vb B v<=Vb A u:=by
 have h0:0<=Vb A (fun i=>u i - v i):=hPSDA.2 (fun i=>u i - v i)
 have h1:Vb A (fun i=>u i - v i) =
   Vb A u - 2*(∑ i,∑ j,v i*A i j*u j)+Vb A v:=by
  have hsym_uv:∑ i,∑ j,u i*A i j*v j=∑ i,∑ j,v i*A i j*u j:=by
   rw [sum_comm]
   exact sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>by
    rw [hSymA j i]; ring))
  have hexp:Vb A (fun i=>u i - v i) =
    (∑ i,∑ j,u i*A i j*u j) - (∑ i,∑ j,u i*A i j*v j) -
    (∑ i,∑ j,v i*A i j*u j)+(∑ i,∑ j,v i*A i j*v j):=by
   unfold Vb;rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib];refine sum_congr rfl (fun i _=>?_);rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
   refine sum_congr rfl (fun j _=>by ring)
  rw [hexp,hsym_uv]; unfold Vb; ring
 have hcross:∑ i,∑ j,v i*A i j*u j=Vb B v:=by
  have hL:∑ i,∑ j,v i*A i j*u j=∑ i,v i*w i:=by
   refine sum_congr rfl (fun i _=>?_);rw [← hu i,mul_sum]
   exact sum_congr rfl (fun j _=>by ring)
  have hR:Vb B v=∑ i,v i*w i:=by
   unfold Vb;refine sum_congr rfl (fun i _=>?_);rw [← hv i,mul_sum]
   exact sum_congr rfl (fun j _=>by ring)
  rw [hL,hR]
 have hABv:=hLe v
 linarith
lemma Zb {m:ℕ} (L:Matrix (Fin m) (Fin m) ℝ)
  (hL:∀ i j:Fin m,i < j->L i j=0) :
  Matrix.det L=∏ i:Fin m,L i i:=by
 rw [Matrix.det_apply]
 rw [sum_eq_single (1:Equiv.Perm (Fin m))]
 · simp
 ·
  intro σ _ hσ
  have hex:∃ i:Fin m,σ i < i:=by
   by_contra hall
   push_neg at hall
   have hsum:∑ i:Fin m,(σ i).1=∑ i:Fin m,i.1 :=
    Equiv.sum_comp σ (fun i:Fin m=>i.1)
   have heq:∀ i ∈ (univ:Finset (Fin m)),i.1=(σ i).1:=by
    have hle:∀ i ∈ (univ:Finset (Fin m)),i.1<=(σ i).1:=fun i _=>hall i;exact (sum_eq_sum_iff_of_le hle).mp hsum.symm
   apply hσ;ext i;exact (heq i (mem_univ i)).symm
  obtain ⟨i,hi⟩:=hex
  have hprod:∏ j:Fin m,L (σ j) j=0 :=
   prod_eq_zero (mem_univ i) (hL (σ i) i hi)
  simp [hprod]
 · intro h; exact absurd (mem_univ _) h
lemma Zv:∀ (m:ℕ) (c:ℝ) (P:Fin m->Fin m->ℝ),
  Wr m c P ->
  ∃ L:Matrix (Fin m) (Fin m) ℝ,
   (∀ i j:Fin m,i < j->L i j=0) ∧
   (∀ i:Fin m,0 < L i i) ∧
   Matrix.of P=L*L.transpose
 | 0,_,_,_ =>
  ⟨0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,by ext i; exact Fin.elim0 i⟩
 | m+1,c,P,⟨hSym,hc,hLow⟩=>by
  have h00_ge:c<=P 0 0:=by
   have h:=hLow (fun i=>if i=0 then 1 else 0);unfold Vb at h;simp at h;exact h
  have h00_pos:0 < P 0 0:=lt_of_lt_of_le hc h00_ge
  set s0:=Real.sqrt (P 0 0)
  have hs0_pos:0 < s0:=Real.sqrt_pos.mpr h00_pos;have hs0_sq:s0*s0=P 0 0:=Real.mul_self_sqrt h00_pos.le
  let S:Fin m->Fin m->ℝ:=fun i j =>
   P i.succ j.succ - P i.succ 0*P 0 j.succ/P 0 0
  have hS_pd:Wr m c S:=by
   refine ⟨fun i j=>?_,hc,fun y=>?_⟩
   · simp only [S,hSym i.succ j.succ,hSym i.succ 0,hSym 0 j.succ]; ring
   ·
    set t:=-(∑ j:Fin m,P 0 j.succ*y j)/P 0 0
    let v:Fin (m+1)->ℝ:=Fin.cons t y;have hv:=hLow v
    have hnorm:∑ i:Fin (m+1),(v i)^2=t^2+∑ i:Fin m,(y i)^2:=by
     rw [Fin.sum_univ_succ]; simp [v]
    have hquad_eq:Vb P v=Vb S y:=by
     unfold Vb;rw [Fin.sum_univ_succ];simp only [v,Fin.cons_zero,Fin.cons_succ]
     have hrow0:∑ j:Fin (m+1),t*P 0 j*(Fin.cons t y:Fin (m+1)->ℝ) j =
       t^2*P 0 0+t*∑ j:Fin m,P 0 j.succ*y j:=by
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero,Fin.cons_succ,mul_sum]
      have h1:∑ j:Fin m,t*P 0 j.succ*y j=∑ j:Fin m,t*(P 0 j.succ*y j) :=
       sum_congr rfl (fun j _=>by ring)
      rw [h1]; ring
     have hrows:∑ i:Fin m,∑ j:Fin (m+1),y i*P i.succ j*(Fin.cons t y:Fin (m+1)->ℝ) j =
       t*(∑ i:Fin m,P 0 i.succ*y i)+∑ i:Fin m,∑ j:Fin m,y i*P i.succ j.succ*y j:=by
      have hstep:∀ i:Fin m,∑ j:Fin (m+1),y i*P i.succ j*(Fin.cons t y:Fin (m+1)->ℝ) j =
        t*(P 0 i.succ*y i)+∑ j:Fin m,y i*P i.succ j.succ*y j:=by
       intro i; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero,Fin.cons_succ,hSym i.succ 0]; ring
      simp only [hstep,sum_add_distrib,← mul_sum]
     rw [hrow0,hrows]
     have hS_exp:∑ i:Fin m,∑ j:Fin m,y i*S i j*y j =
       (∑ i:Fin m,∑ j:Fin m,y i*P i.succ j.succ*y j) -
       (∑ i:Fin m,P 0 i.succ*y i)^2/P 0 0:=by
      have h1:∀ i:Fin m,∑ j:Fin m,y i*S i j*y j =
        (∑ j:Fin m,y i*P i.succ j.succ*y j) -
        (P 0 i.succ*y i)*(∑ j:Fin m,P 0 j.succ*y j)/P 0 0:=by
       intro i;simp only [S,mul_sub,sub_mul,sum_sub_distrib,mul_sum,sum_div];congr 1;refine sum_congr rfl (fun j _=>?_);rw [hSym i.succ 0]; ring
      simp only [h1,sum_sub_distrib,← sum_div,← sum_mul,sq]
     rw [hS_exp];have ht:t*P 0 0=-(∑ j:Fin m,P 0 j.succ*y j):=div_mul_cancel₀ _ h00_pos.ne';field_simp [h00_pos.ne']
     set q:=∑ j:Fin m,P 0 j.succ*y j
     have:t*P 0 0=-q:=ht
     nlinarith
    rw [hnorm,hquad_eq] at hv;nlinarith [sq_nonneg t]
  obtain ⟨Lsub,hLsub_tri,hLsub_pos,hLsub_eq⟩:=Zv m c S hS_pd
  let L:Matrix (Fin (m+1)) (Fin (m+1)) ℝ:=Matrix.of (fun i j =>
   Fin.cases (Fin.cases s0 (fun _=>0) j)
    (fun i'=>Fin.cases (P i'.succ 0/s0) (fun j'=>Lsub i' j') j) i)
  refine ⟨L,?_,?_,?_⟩
  ·
   intro i j;refine Fin.cases ?_ (fun i'=>?_) i
   ·
    refine Fin.cases ?_ (fun j'=>?_) j
    · intro hij; exact absurd hij (lt_irrefl _)
    · intro _; simp [L]
   ·
    refine Fin.cases ?_ (fun j'=>?_) j
    · intro hij; exact absurd hij (Fin.not_lt_zero _)
    ·
     intro hij; simp only [L,Matrix.of_apply,Fin.cases_succ];exact hLsub_tri i' j' (Fin.succ_lt_succ_iff.mp hij)
  ·
   intro i;refine Fin.cases ?_ (fun i'=>?_) i
   · simpa [L] using hs0_pos
   · simpa [L] using hLsub_pos i'
  ·
   ext i j;rw [Matrix.mul_apply,Fin.sum_univ_succ];refine Fin.cases ?_ (fun i'=>?_) i<;>refine Fin.cases ?_ (fun j'=>?_) j
   · simp [L,Matrix.transpose_apply,hs0_sq]
   ·
    simp [L,Matrix.transpose_apply,hSym 0 j'.succ];field_simp [hs0_pos.ne']
   ·
    simp [L,Matrix.transpose_apply];field_simp [hs0_pos.ne']
   ·
    simp only [Matrix.of_apply,L,Matrix.transpose_apply,Fin.cases_succ,Fin.cases_zero]
    have hsub:∑ x:Fin m,Lsub i' x*Lsub j' x=S i' j':=by
     have h:=congrFun (congrFun hLsub_eq i') j'
     simpa [Matrix.mul_apply,Matrix.transpose_apply] using h.symm
    rw [hsub];simp only [S,hSym 0 j'.succ];field_simp [hs0_pos.ne',h00_pos.ne'];rw [← hs0_sq]; ring
lemma Jc {m:ℕ} {c:ℝ} {P:Fin m->Fin m->ℝ}
  (hP:Wr m c P) (w:Fin m->ℝ) :
  ∃ u:Fin m->ℝ,∀ i,∑ j,P i j*u j=w i:=by
 obtain ⟨L,hL_tri,hL_pos,hL_eq⟩:=Zv m c P hP
 have hsolveL:∀ (k:ℕ) (hk:k<=m),∃ y:Fin k->ℝ,
   ∀ i:Fin k,∑ j:Fin k,L ⟨i.1,lt_of_lt_of_le i.2 hk⟩ ⟨j.1,lt_of_lt_of_le j.2 hk⟩*y j =
    w ⟨i.1,lt_of_lt_of_le i.2 hk⟩:=by
  intro k
  induction k with
  | zero=>intro _; exact ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
  | succ k ih =>
   intro hk;obtain ⟨yprev,hyprev⟩:=ih (Nat.le_of_succ_le hk)
   set idx:Fin m:=⟨k,hk⟩
   set yk:=(w idx - ∑ j:Fin k,L idx ⟨j.1,lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩*yprev j)/L idx idx
   refine ⟨Fin.snoc yprev yk,fun i=>?_⟩;rw [Fin.sum_univ_castSucc];refine Fin.lastCases ?_ (fun i'=>?_) i
   ·
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.val_last];have hne:L idx idx≠0:=(hL_pos idx).ne';change (∑ x:Fin k,L idx ⟨x.1,_⟩*yprev x)+L idx idx*yk=w idx;simp only [yk]; field_simp [hne]; ring
   ·
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc]
    have hzero:L ⟨i'.1,lt_of_lt_of_le i'.2 (Nat.le_of_succ_le hk)⟩ idx=0 :=
     hL_tri _ _ (Fin.mk_lt_mk.mpr i'.2)
    change (∑ x:Fin k,L ⟨i'.1,_⟩ ⟨x.1,_⟩*yprev x)+L ⟨i'.1,_⟩ idx*yk=w ⟨i'.1,_⟩;rw [hzero,zero_mul,add_zero];exact hyprev i'
 obtain ⟨y,hy⟩:=hsolveL m le_rfl
 have hsolveLt:∀ (k:ℕ) (hk:k<=m),∃ u:Fin k->ℝ,
   ∀ i:Fin k,∑ j:Fin k,L ⟨m - 1 - j.1,by omega⟩ ⟨m - 1 - i.1,by omega⟩*u j =
    y ⟨m - 1 - i.1,by omega⟩:=by
  intro k
  induction k with
  | zero=>intro _; exact ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
  | succ k ih =>
   intro hk;obtain ⟨uprev,huprev⟩:=ih (Nat.le_of_succ_le hk)
   set idx:Fin m:=⟨m - 1 - k,by omega⟩
   set uk:=(y idx - ∑ j:Fin k,L ⟨m - 1 - j.1,by omega⟩ idx*uprev j)/L idx idx
   refine ⟨Fin.snoc uprev uk,fun i=>?_⟩;rw [Fin.sum_univ_castSucc];refine Fin.lastCases ?_ (fun i'=>?_) i
   ·
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.val_last];have hne:L idx idx≠0:=(hL_pos idx).ne';change (∑ x:Fin k,L ⟨m - 1 - x.1,_⟩ idx*uprev x)+L idx idx*uk=y idx;simp only [uk]; field_simp [hne]; ring
   ·
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc]
    have hzero:L idx ⟨m - 1 - i'.1,by omega⟩=0 :=
     hL_tri _ _ (Fin.mk_lt_mk.mpr (by omega))
    change (∑ x:Fin k,L ⟨m - 1 - x.1,_⟩ ⟨m - 1 - i'.1,_⟩*uprev x) +
      L idx ⟨m - 1 - i'.1,_⟩*uk=y ⟨m - 1 - i'.1,_⟩
    rw [hzero,zero_mul,add_zero];exact huprev i'
 obtain ⟨urev,hurev⟩:=hsolveLt m le_rfl
 let u:Fin m->ℝ:=fun j=>urev ⟨m - 1 - j.1,by omega⟩
 refine ⟨u,fun i=>?_⟩
 have hPu:∑ j:Fin m,P i j*u j=∑ k:Fin m,L i k*(∑ j:Fin m,L j k*u j):=by
  have hPij:∀ j,P i j=∑ k:Fin m,L i k*L j k:=fun j=>by
   have h:=congrFun (congrFun hL_eq i) j
   simpa [Matrix.mul_apply,Matrix.transpose_apply] using h
  simp only [hPij,sum_mul];rw [sum_comm];refine sum_congr rfl (fun k _=>?_);rw [mul_sum]
  exact sum_congr rfl (fun j _=>by ring)
 rw [hPu]
 have hinner:∀ k:Fin m,∑ j:Fin m,L j k*u j=y k:=by
  intro k
  let e:Equiv.Perm (Fin m) :=
   {
    toFun:=fun j=>⟨m - 1 - j.1,by omega⟩
    invFun:=fun j=>⟨m - 1 - j.1,by omega⟩
    left_inv:=fun j=>Fin.ext (by dsimp only; omega)
    right_inv:=fun j=>Fin.ext (by dsimp only; omega) }
  rw [← Equiv.sum_comp e (fun j=>L j k*u j)];have hk:=hurev (e k);have hek:(⟨m - 1 - (e k).1,by omega⟩:Fin m)=k:=Fin.ext (by simp [e]; omega)
  have hsum_eq:∑ j:Fin m,L (e j) k*u (e j) =
    ∑ j:Fin m,L ⟨m - 1 - j.1,by omega⟩ ⟨m - 1 - (e k).1,by omega⟩*urev j:=by
   refine sum_congr rfl (fun j _=>?_)
   have h1:u (e j)=urev j:=by
    simp only [u,e];congr 1; exact Fin.ext (by change m - 1 - (m - 1 - j.1)=j.1; omega)
   rw [h1,hek]; rfl
  rw [hsum_eq,hk,hek]
 simp only [hinner]
 exact hy i
lemma Jd {m:ℕ} {c:ℝ} {P:Fin m->Fin m->ℝ}
  (hP:Wr m c P):0 < Matrix.det (Matrix.of P):=by
 obtain ⟨L,hL_tri,hL_pos,hL_eq⟩:=Zv m c P hP
 rw [hL_eq,Matrix.det_mul,Matrix.det_transpose,Zb L hL_tri]
 exact mul_self_pos.mpr (prod_pos (fun i _=>hL_pos i)).ne'
lemma Qp {m:ℕ} (A:Fin (m+1)->Fin (m+1)->ℝ)
  (hSym:Xa A) (h00:A 0 0≠0) :
  Matrix.det (Matrix.of A) =
   A 0 0*Matrix.det (Matrix.of (fun i j:Fin m=>A i.succ j.succ - A i.succ 0*A 0 j.succ/A 0 0)):=by
 let U:Matrix (Fin (m+1)) (Fin (m+1)) ℝ:=Matrix.of (fun i j =>
  Fin.cases (Fin.cases 1 (fun _=>0) j)
   (fun i'=>Fin.cases (A i'.succ 0/A 0 0) (fun j'=>if i'=j' then 1 else 0) j) i)
 let D:Matrix (Fin (m+1)) (Fin (m+1)) ℝ:=Matrix.of (fun i j =>
  Fin.cases (Fin.cases (A 0 0) (fun _=>0) j)
   (fun i'=>Fin.cases 0 (fun j'=>A i'.succ j'.succ - A i'.succ 0*A 0 j'.succ/A 0 0) j) i)
 have hfact:Matrix.of A=U*D*U.transpose:=by
  ext i j;rw [Matrix.mul_apply]
  have hUD:∀ r c:Fin (m+1),(U*D) r c =
    Fin.cases (Fin.cases (A 0 0) (fun _=>0) c)
     (fun r'=>Fin.cases (A r'.succ 0) (fun c'=>A r'.succ c'.succ - A r'.succ 0*A 0 c'.succ/A 0 0) c) r:=by
   intro r c;rw [Matrix.mul_apply,Fin.sum_univ_succ];refine Fin.cases ?_ (fun r'=>?_) r<;>refine Fin.cases ?_ (fun c'=>?_) c
   · simp [U,D]
   · simp [U,D]
   · simp [U,D]; exact div_mul_cancel₀ _ h00
   · simp [U,D]
  rw [Fin.sum_univ_succ];refine Fin.cases ?_ (fun i'=>?_) i<;>refine Fin.cases ?_ (fun j'=>?_) j
  · simp [hUD,U,Matrix.transpose_apply]
  ·
   simp [hUD,U,Matrix.transpose_apply,hSym 0 j'.succ];exact (mul_div_cancel₀ _ h00).symm
  · simp [hUD,U,Matrix.transpose_apply]
  ·
   simp only [Matrix.of_apply,hUD,U,Matrix.transpose_apply,Fin.cases_succ,Fin.cases_zero];simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,↓reduceIte];rw [hSym 0 j'.succ]; ring
 have hdetU:Matrix.det U=1:=by
  rw [Zb U]
  ·
   rw [Fin.prod_univ_succ];simp [U]
  ·
   intro i j;refine Fin.cases ?_ (fun i'=>?_) i<;>refine Fin.cases ?_ (fun j'=>?_) j
   · intro hij; exact absurd hij (lt_irrefl _)
   · intro _; simp [U]
   · intro hij; exact absurd hij (Fin.not_lt_zero _)
   ·
    intro hij; simp only [U,Matrix.of_apply,Fin.cases_succ,ite_eq_right_iff];intro heq; subst heq; exact absurd hij (lt_irrefl _)
 have hdetD:Matrix.det D=A 0 0 *
   Matrix.det (Matrix.of (fun i j:Fin m=>A i.succ j.succ - A i.succ 0*A 0 j.succ/A 0 0)):=by
  rw [Matrix.det_succ_row_zero D,Fin.sum_univ_succ]
  have hrest:∑ x:Fin m,(-1:ℝ)^(x.succ:ℕ)*D 0 x.succ*Matrix.det (D.submatrix Fin.succ x.succ.succAbove)=0:=by
   refine sum_eq_zero (fun x _=>?_);simp [D]
  rw [hrest,add_zero];simp only [Fin.val_zero,pow_zero,one_mul]
  have hD00:D 0 0=A 0 0:=by simp [D]
  rw [hD00];apply congrArg (A 0 0*·);apply congrArg Matrix.det;ext i j;simp [D,Matrix.submatrix_apply,Fin.succAbove_zero]
 rw [hfact,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hdetU,hdetD]
 ring
lemma Yx:∀ (m:ℕ) (c:ℝ) (A B:Fin m->Fin m->ℝ),
  Wr m c A->Xa B->(∀ v,Vb A v<=Vb B v) ->
  Matrix.det (Matrix.of A)<=Matrix.det (Matrix.of B)
 | 0,_,_,_,_,_,_=>by simp
 | m+1,c,A,B,⟨hSymA,hc,hLowA⟩,hSymB,hLe=>by
  have hA00_ge:c<=A 0 0:=by
   have h:=hLowA (fun i=>if i=0 then 1 else 0);unfold Vb at h; simp at h; exact h
  have hA00_pos:0 < A 0 0:=lt_of_lt_of_le hc hA00_ge
  have hA00_le_B00:A 0 0<=B 0 0:=by
   have h:=hLe (fun i=>if i=0 then 1 else 0);unfold Vb at h; simp at h; exact h
  have hB00_pos:0 < B 0 0:=lt_of_lt_of_le hA00_pos hA00_le_B00;let SA:Fin m->Fin m->ℝ:=fun i j=>A i.succ j.succ - A i.succ 0*A 0 j.succ/A 0 0;let SB:Fin m->Fin m->ℝ:=fun i j=>B i.succ j.succ - B i.succ 0*B 0 j.succ/B 0 0
  have hquad_schur:∀ (M:Fin (m+1)->Fin (m+1)->ℝ),Xa M->M 0 0≠0 ->
    ∀ (t:ℝ) (y:Fin m->ℝ),
     Vb M (Fin.cons t y) =
      M 0 0*(t+(∑ j:Fin m,M 0 j.succ*y j)/M 0 0)^2 +
      Vb (fun i j:Fin m=>M i.succ j.succ - M i.succ 0*M 0 j.succ/M 0 0) y:=by
   intro M hSymM hM00 t y;unfold Vb;rw [Fin.sum_univ_succ];simp only [Fin.cons_zero,Fin.cons_succ]
   have hrow0:∑ j:Fin (m+1),t*M 0 j*(Fin.cons t y:Fin (m+1)->ℝ) j =
     t^2*M 0 0+t*∑ j:Fin m,M 0 j.succ*y j:=by
    rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero,Fin.cons_succ,mul_sum]
    have h1:∑ j:Fin m,t*M 0 j.succ*y j=∑ j:Fin m,t*(M 0 j.succ*y j) :=
     sum_congr rfl (fun j _=>by ring)
    rw [h1]; ring
   have hrows:∑ i:Fin m,∑ j:Fin (m+1),y i*M i.succ j*(Fin.cons t y:Fin (m+1)->ℝ) j =
     t*(∑ i:Fin m,M 0 i.succ*y i)+∑ i:Fin m,∑ j:Fin m,y i*M i.succ j.succ*y j:=by
    have hstep:∀ i:Fin m,∑ j:Fin (m+1),y i*M i.succ j*(Fin.cons t y:Fin (m+1)->ℝ) j =
      t*(M 0 i.succ*y i)+∑ j:Fin m,y i*M i.succ j.succ*y j:=by
     intro i; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero,Fin.cons_succ,hSymM i.succ 0]; ring
    simp only [hstep,sum_add_distrib,← mul_sum]
   have hS_exp:∑ i:Fin m,∑ j:Fin m,y i*(M i.succ j.succ - M i.succ 0*M 0 j.succ/M 0 0)*y j =
     (∑ i:Fin m,∑ j:Fin m,y i*M i.succ j.succ*y j) -
     (∑ i:Fin m,M 0 i.succ*y i)^2/M 0 0:=by
    have h1:∀ i:Fin m,∑ j:Fin m,y i*(M i.succ j.succ - M i.succ 0*M 0 j.succ/M 0 0)*y j =
      (∑ j:Fin m,y i*M i.succ j.succ*y j) -
      (M 0 i.succ*y i)*(∑ j:Fin m,M 0 j.succ*y j)/M 0 0:=by
     intro i;simp only [mul_sub,sub_mul,sum_sub_distrib,mul_sum,sum_div];congr 1; refine sum_congr rfl (fun j _=>?_); rw [hSymM i.succ 0]; ring
    simp only [h1,sum_sub_distrib,← sum_div,← sum_mul,sq]
   rw [hrow0,hrows,hS_exp];field_simp [hM00]; ring
  have hSA_pd:Wr m c SA:=by
   refine ⟨fun i j=>?_,hc,fun y=>?_⟩
   · simp only [SA,hSymA i.succ j.succ,hSymA i.succ 0,hSymA 0 j.succ]; ring
   ·
    set tA:=-(∑ j:Fin m,A 0 j.succ*y j)/A 0 0
    have hv:=hLowA (Fin.cons tA y);rw [hquad_schur A hSymA hA00_pos.ne' tA y] at hv
    have htA:tA+(∑ j:Fin m,A 0 j.succ*y j)/A 0 0=0:=by
     simp only [tA]; ring
    rw [htA] at hv;rw [Fin.sum_univ_succ] at hv;simp only [Fin.cons_zero,Fin.cons_succ] at hv;nlinarith [sq_nonneg tA]
  have hSB_sym:Xa SB:=fun i j=>by
   simp only [SB,hSymB i.succ j.succ,hSymB i.succ 0,hSymB 0 j.succ]; ring
  have hS_le:∀ y:Fin m->ℝ,Vb SA y<=Vb SB y:=by
   intro y
   set tB:=-(∑ j:Fin m,B 0 j.succ*y j)/B 0 0
   have h1:=hLe (Fin.cons tB y);rw [hquad_schur A hSymA hA00_pos.ne' tB y,hquad_schur B hSymB hB00_pos.ne' tB y] at h1
   have htB:tB+(∑ j:Fin m,B 0 j.succ*y j)/B 0 0=0:=by
    simp only [tB]; ring
   rw [htB] at h1
   have hnn:0<=A 0 0*(tB+(∑ j:Fin m,A 0 j.succ*y j)/A 0 0)^2 :=
    mul_nonneg hA00_pos.le (sq_nonneg _)
   nlinarith
  have hdetS_le:=Yx m c SA SB hSA_pd hSB_sym hS_le;have hdetSA_pos:0 < Matrix.det (Matrix.of SA):=Jd hSA_pd;rw [Qp A hSymA hA00_pos.ne',Qp B hSymB hB00_pos.ne'];exact mul_le_mul hA00_le_B00 hdetS_le hdetSA_pos.le hB00_pos.le
lemma Qi {m:ℕ} (hm:0 < m) (w:Fin m->ℝ) (hw:∑ i,(w i)^2=1) (β:ℝ) :
  Matrix.det (Matrix.of (fun i j:Fin m=>(if i=j then (1:ℝ) else 0) - β*w i*w j))=1 - β:=by
 let i0:Fin m:=⟨0,hm⟩
 let σ:ℝ:=if w i0<=0 then 1 else -1
 have hσ2:σ*σ=1:=by simp only [σ]; split_ifs<;>norm_num
 have hσw:σ*w i0<=0:=by
  simp only [σ]; split_ifs with h
  · linarith
  · linarith
 let u:Fin m->ℝ:=fun i=>w i - (if i=i0 then σ else 0)
 have hu2:∑ i:Fin m,(u i)^2=2*(1 - σ*w i0):=by
  have h1:∀ i:Fin m,(u i)^2=(w i)^2 - 2*w i*(if i=i0 then σ else 0)+(if i=i0 then 1 else 0):=by
   intro i; simp only [u]; split_ifs<;>nlinarith [hσ2]
  simp only [h1,sum_add_distrib,sum_sub_distrib,hw];simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte];ring
 have hu2_pos:0 < ∑ i:Fin m,(u i)^2:=by linarith
 set d:=∑ i:Fin m,(u i)^2
 let H:Matrix (Fin m) (Fin m) ℝ:=Matrix.of (fun i j=>(if i=j then (1:ℝ) else 0) - 2/d*u i*u j)
 have hH2:H*H=1:=by
  ext i j;rw [Matrix.mul_apply]
  have hexp:∀ k:Fin m,H i k*H k j =
    (if i=k then (if k=j then (1:ℝ) else 0) else 0) -
    (if i=k then 2/d*u k*u j else 0) -
    (if k=j then 2/d*u i*u k else 0) +
    (2/d)^2*u i*u j*(u k)^2:=by
   intro k; simp only [H,Matrix.of_apply]; split_ifs<;>ring
  simp only [hexp,sum_add_distrib,sum_sub_distrib,← mul_sum]
  have h1:∑ k:Fin m,(if i=k then (if k=j then (1:ℝ) else 0) else 0)=if i=j then 1 else 0:=by
   simp
  have h2:∑ k:Fin m,(if i=k then 2/d*u k*u j else 0)=2/d*u i*u j:=by simp
  have h3:∑ k:Fin m,(if k=j then 2/d*u i*u k else 0)=2/d*u i*u j:=by simp
  rw [h1,h2,h3]
  change (if i=j then (1:ℝ) else 0) - 2/d*u i*u j - 2/d*u i*u j+(2/d)^2*u i*u j*d =
   if i=j then 1 else 0
  field_simp [hu2_pos.ne']; ring
 have hHw:∀ i:Fin m,∑ k:Fin m,H i k*w k=if i=i0 then σ else 0:=by
  intro i
  have huw:∑ k:Fin m,u k*w k=1 - σ*w i0:=by
   have h1:∀ k:Fin m,u k*w k=(w k)^2 - (if k=i0 then σ*w k else 0):=by
    intro k; simp only [u]; split_ifs<;>ring
   simp only [h1,sum_sub_distrib,hw,sum_ite_eq',mem_univ,↓reduceIte]
  have hstep:∀ k:Fin m,H i k*w k=(if i=k then w k else 0) - (2/d*u i)*(u k*w k):=by
   intro k; simp only [H,Matrix.of_apply]; split_ifs<;>ring
  simp only [hstep,sum_sub_distrib,← mul_sum,huw];simp only [sum_ite_eq,mem_univ,↓reduceIte]
  have hd_eq:2/d*(1 - σ*w i0)=1:=by
   have:d=2*(1 - σ*w i0):=hu2
   rw [this]; field_simp [show (1 - σ*w i0)≠0 by linarith]
  calc
   w i - 2/d*u i*(1 - σ*w i0)
   _=w i - u i*(2/d*(1 - σ*w i0)):=by ring
   _=w i - u i*1:=by rw [hd_eq]
   _=if i=i0 then σ else 0:=by simp only [u]; ring
 let M:Matrix (Fin m) (Fin m) ℝ:=Matrix.of (fun i j=>(if i=j then (1:ℝ) else 0) - β*w i*w j)
 let D:Matrix (Fin m) (Fin m) ℝ:=Matrix.diagonal (fun i=>if i=i0 then 1 - β else 1)
 have hHMH:H*M*H=D:=by
  ext i j
  have hHsym:∀ a b,H a b=H b a:=fun a b=>by
   simp only [H,Matrix.of_apply,eq_comm]; ring
  have hM_eq:M=1 - β • Matrix.of (fun a b=>w a*w b):=by
   ext a b; simp [M,Matrix.one_apply]; ring
  rw [hM_eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hH2]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
   Matrix.one_apply,D,Matrix.diagonal_apply]
  have hrank1:(H*Matrix.of (fun a b=>w a*w b)*H) i j =
    (if i=i0 then σ else 0)*(if j=i0 then σ else 0):=by
   rw [Matrix.mul_apply]
   have h1:∀ k:Fin m,(H*Matrix.of (fun a b=>w a*w b)) i k=(if i=i0 then σ else 0)*w k:=by
    intro k; rw [Matrix.mul_apply]
    have:∑ x:Fin m,H i x*(w x*w k)=(∑ x:Fin m,H i x*w x)*w k:=by
     rw [sum_mul]; exact sum_congr rfl (fun x _=>by ring)
    simpa [Matrix.of_apply,hHw i] using this
   simp only [h1]
   have:∑ x:Fin m,(if i=i0 then σ else 0)*w x*H x j =
     (if i=i0 then σ else 0)*∑ x:Fin m,H j x*w x:=by
    rw [mul_sum]; exact sum_congr rfl (fun x _=>by rw [hHsym x j]; ring)
   rw [this,hHw j]
  rw [hrank1]
  by_cases hi:i=i0<;>by_cases hj:j=i0
  · subst hi; subst hj; simp [hσ2]
  · subst hi; simp [hj,Ne.symm hj]
  · subst hj; simp [hi]
  · simp [hi,hj]
 have hdetH2:Matrix.det H*Matrix.det H=1:=by
  rw [← Matrix.det_mul,hH2,Matrix.det_one]
 have hdetD:Matrix.det D=1 - β:=by
  rw [Matrix.det_diagonal];rw [prod_eq_single i0]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (mem_univ _) h
 have hdetHMH:Matrix.det (H*M*H)=Matrix.det D:=congrArg Matrix.det hHMH
 rw [Matrix.det_mul,Matrix.det_mul,hdetD] at hdetHMH
 calc
  Matrix.det M=(Matrix.det H*Matrix.det H)*Matrix.det M:=by rw [hdetH2,one_mul]
  _=Matrix.det H*Matrix.det M*Matrix.det H:=by ring
  _=1 - β:=hdetHMH
lemma Kw {m:ℕ} (hm:0 < m) {c:ℝ} {P:Fin m->Fin m->ℝ}
  (hP:Wr m c P) (g:Fin m->ℝ) (hg:0 < Vb P g) (β:ℝ) :
  let s:=Real.sqrt (Vb P g)
  let b:=fun i:Fin m=>(∑ j,P i j*g j)/s
  Matrix.det (Matrix.of (fun i j=>P i j - β*b i*b j))=(1 - β)*Matrix.det (Matrix.of P):=by
 intro s b
 have hs_pos:0 < s:=Real.sqrt_pos.mpr hg
 have hs_sq:s*s=Vb P g:=Real.mul_self_sqrt hg.le
 obtain ⟨L,_,_,hL_eq⟩:=Zv m c P hP
 let w:Fin m->ℝ:=fun k=>(∑ j,L j k*g j)/s
 have hw_norm:∑ k:Fin m,(w k)^2=1:=by
  have hnum:∑ k:Fin m,(∑ j,L j k*g j)^2=Vb P g:=by
   have hPij:∀ i j,P i j=∑ k:Fin m,L i k*L j k:=fun i j=>by
    have h:=congrFun (congrFun hL_eq i) j
    simpa [Matrix.mul_apply,Matrix.transpose_apply] using h
   unfold Vb;simp only [hPij,mul_sum,sum_mul]
   trans ∑ k:Fin m,∑ i:Fin m,∑ j:Fin m,g i*(L i k*L j k)*g j
   ·
    refine sum_congr rfl (fun k _=>?_);rw [sq,sum_mul];refine sum_congr rfl (fun i _=>?_);rw [mul_sum]
    exact sum_congr rfl (fun j _=>by ring)
   ·
    rw [sum_comm];refine sum_congr rfl (fun i _=>?_);rw [sum_comm]
  simp only [w,div_pow,← sum_div,hnum];rw [sq,hs_sq,div_self hg.ne']
 have hb_eq:∀ i:Fin m,b i=∑ k:Fin m,L i k*w k:=by
  intro i;simp only [b,w]
  have hPij:∀ j,P i j=∑ k:Fin m,L i k*L j k:=fun j=>by
   have h:=congrFun (congrFun hL_eq i) j
   simpa [Matrix.mul_apply,Matrix.transpose_apply] using h
  simp only [hPij,sum_mul];rw [sum_comm,sum_div];refine sum_congr rfl (fun k _=>?_);rw [← mul_div_assoc,mul_sum];congr 1
  exact sum_congr rfl (fun j _=>by ring)
 let M:Matrix (Fin m) (Fin m) ℝ:=Matrix.of (fun a d=>(if a=d then (1:ℝ) else 0) - β*w a*w d)
 have hfact:Matrix.of (fun i j=>P i j - β*b i*b j)=L*M*L.transpose:=by
  ext i j;rw [Matrix.mul_apply]
  have hPij:P i j=∑ k:Fin m,L i k*L j k:=by
   have h:=congrFun (congrFun hL_eq i) j
   simpa [Matrix.mul_apply,Matrix.transpose_apply] using h
  have hLM:∀ k:Fin m,(L*M) i k=L i k - β*b i*w k:=by
   intro k;rw [Matrix.mul_apply]
   have h1:∀ x:Fin m,L i x*M x k=(if x=k then L i x else 0) - (β*w k)*(L i x*w x):=by
    intro x; simp only [M,Matrix.of_apply]; split_ifs<;>ring
   simp only [h1,sum_sub_distrib,← mul_sum,sum_ite_eq',mem_univ,↓reduceIte];rw [← hb_eq i]; ring
  simp only [hLM,Matrix.transpose_apply,Matrix.of_apply,sub_mul,sum_sub_distrib,hPij];congr 1;rw [hb_eq j,mul_sum]
  exact sum_congr rfl (fun k _=>by ring)
 rw [hfact,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Qi hm w hw_norm β,
  hL_eq,Matrix.det_mul,Matrix.det_transpose]
 ring
lemma Zz {m:ℕ} {c r:ℝ} {P:Fin m->Fin m->ℝ} {z zstar:Fin m->ℝ}
  (hP:Wr m c P) (hr:0 < r)
  (hBall:∀ y:Fin m->ℝ,∑ i,(y i - zstar i)^2<=r^2 ->
   ∃ u:Fin m->ℝ,(∀ i,∑ j,P i j*u j=y i - z i)∧Vb P u<=1) :
  r^(2*m)<=Matrix.det (Matrix.of P):=by
 let R2I:Fin m->Fin m->ℝ:=fun i j=>if i=j then r^2 else 0
 have hR2I_pd:Wr m (r^2) R2I:=by
  refine ⟨fun i j=>by simp [R2I,eq_comm],sq_pos_of_pos hr,fun v=>?_⟩
  unfold Vb
  have h1:∀ i:Fin m,∑ j:Fin m,v i*R2I i j*v j=r^2*(v i)^2:=by
   intro i; simp only [R2I,mul_ite,mul_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]; ring
  simp only [h1,← mul_sum]; exact le_refl _
 have hLoew:∀ v:Fin m->ℝ,Vb R2I v<=Vb P v:=by
  intro v
  have hR2v:Vb R2I v=r^2*∑ i,(v i)^2:=by
   unfold Vb
   have h1:∀ i:Fin m,∑ j:Fin m,v i*R2I i j*v j=r^2*(v i)^2:=by
    intro i; simp only [R2I,mul_ite,mul_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]; ring
   simp only [h1,← mul_sum]
  rw [hR2v]
  by_cases hv0:∑ i,(v i)^2=0
  · rw [hv0,mul_zero]; exact (Vr hP).2 v
  ·
   have hv_pos:0 < ∑ i,(v i)^2 :=
    lt_of_le_of_ne (sum_nonneg (fun _ _=>sq_nonneg _)) (Ne.symm hv0)
   set nv:=Real.sqrt (∑ i,(v i)^2)
   have hnv_pos:0 < nv:=Real.sqrt_pos.mpr hv_pos;have hnv_sq:nv^2=∑ i,(v i)^2:=Real.sq_sqrt hv_pos.le;let yp:Fin m->ℝ:=fun i=>zstar i+r/nv*v i;let ym:Fin m->ℝ:=fun i=>zstar i - r/nv*v i
   have hyp_in:∑ i,(yp i - zstar i)^2<=r^2:=by
    have h1:∀ i,(yp i - zstar i)^2=(r/nv)^2*(v i)^2:=fun i=>by simp [yp]; ring
    simp only [h1,← mul_sum,← hnv_sq];rw [div_pow,div_mul_cancel₀ _ (sq_pos_of_pos hnv_pos).ne']
   have hym_in:∑ i,(ym i - zstar i)^2<=r^2:=by
    have h1:∀ i,(ym i - zstar i)^2=(r/nv)^2*(v i)^2:=fun i=>by simp [ym]; ring
    simp only [h1,← mul_sum,← hnv_sq];rw [div_pow,div_mul_cancel₀ _ (sq_pos_of_pos hnv_pos).ne']
   obtain ⟨up,hup_eq,hup_q⟩:=hBall yp hyp_in
   obtain ⟨um,hum_eq,hum_q⟩:=hBall ym hym_in
   let u:Fin m->ℝ:=fun i=>(up i - um i)/2
   have hu_eq:∀ i,∑ j,P i j*u j=r/nv*v i:=by
    intro i
    have h1:∑ j,P i j*u j=(∑ j,P i j*up j - ∑ j,P i j*um j)/2:=by
     simp only [u,← sum_sub_distrib,sum_div]
     exact sum_congr rfl (fun j _=>by ring)
    rw [h1,hup_eq i,hum_eq i]; simp only [yp,ym]; ring
   have hu_q:Vb P u<=1:=by
    have hpar:Vb P (fun i=>up i - um i)+Vb P (fun i=>up i+um i) =
      2*Vb P up+2*Vb P um:=by
     unfold Vb;simp only [mul_sum];rw [← sum_add_distrib,← sum_add_distrib];refine sum_congr rfl (fun i _=>?_);rw [← sum_add_distrib,← sum_add_distrib]
     refine sum_congr rfl (fun j _=>by ring)
    have h4:Vb P u=Vb P (fun i=>up i - um i)/4:=by
     unfold Vb; simp only [u,sum_div];refine sum_congr rfl (fun i _=>?_)
     exact sum_congr rfl (fun j _=>by ring)
    have hnn:0<=Vb P (fun i=>up i+um i):=(Vr hP).2 _;linarith
   have hcs:=Ws hP.1 (Vr hP) u v
   have hcross:∑ i,∑ j,u i*P i j*v j=r*nv:=by
    have h1:∑ i,∑ j,u i*P i j*v j=∑ i,v i*(∑ j,P i j*u j):=by
     rw [sum_comm];refine sum_congr rfl (fun i _=>?_);rw [mul_sum]
     exact sum_congr rfl (fun j _=>by rw [hP.1 j i]; ring)
    rw [h1];simp only [hu_eq]
    have h2:∑ i:Fin m,v i*(r/nv*v i)=r/nv*∑ i:Fin m,(v i)^2:=by
     rw [mul_sum]; exact sum_congr rfl (fun i _=>by ring)
    rw [h2,← hnv_sq]; field_simp [hnv_pos.ne']
   rw [hcross] at hcs
   have hmul_sq:(r*nv)^2=r^2*∑ i,(v i)^2:=by rw [mul_pow,hnv_sq]
   nlinarith [(Vr hP).2 v]
 have hdet:=Yx m (r^2) R2I P hR2I_pd hP.1 hLoew
 have hdetR2I:Matrix.det (Matrix.of R2I)=r^(2*m):=by
  have hdiag:Matrix.of R2I=Matrix.diagonal (fun _:Fin m=>r^2):=by
   ext i j; simp [R2I,Matrix.diagonal_apply]
  rw [hdiag,Matrix.det_diagonal,prod_const,card_univ,Fintype.card_fin,← pow_mul]
 linarith
lemma Xu:∀ (N:ℕ) (e:Fin (tri N)),
  ∃ p:Fin N × Fin N,p.1 < p.2∧pairIdx p.1.1 p.2.1=e.1
 | 0,e=>Fin.elim0 (by simpa [tri] using e)
 | N+1,e=>by
  have he:e.1 < tri N+N:=by rw [← X7]; exact e.2
  by_cases hlt:e.1 < tri N
  ·
   obtain ⟨⟨i,j⟩,hij,heq⟩:=Xu N ⟨e.1,hlt⟩;exact ⟨(i.castSucc,j.castSucc),hij,heq⟩
  ·
   refine ⟨(⟨e.1 - tri N,by omega⟩,Fin.last N),?_,?_⟩
   · exact Fin.mk_lt_mk.mpr (by omega)
   ·
    dsimp only;rw [Xq,Fin.val_last]
    have hlt2:e.1 - tri N < N:=by omega
    rw [max_eq_right hlt2.le,min_eq_left hlt2.le];omega
lemma z7 {i₁ j₁ i₂ j₂:ℕ} (h1:i₁ < j₁) (h2:i₂ < j₂)
  (heq:pairIdx i₁ j₁=pairIdx i₂ j₂):i₁=i₂∧j₁=j₂:=by
 rw [Xq,Xq,max_eq_right h1.le,min_eq_left h1.le,
  max_eq_right h2.le,min_eq_left h2.le] at heq
 have hj:j₁=j₂:=by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  ·
   have hle:tri (j₁+1)<=tri j₂:=Yi (Nat.succ_le_of_lt hlt);rw [X7] at hle; omega
  ·
   have hle:tri (j₂+1)<=tri j₁:=Yi (Nat.succ_le_of_lt hgt);rw [X7] at hle; omega
 subst hj; exact ⟨by omega,rfl⟩
noncomputable def Vo (N:ℕ) (e:Fin (tri N)):Fin N × Fin N :=
 Classical.choose (Xu N e)
lemma Y5 (N:ℕ) (e:Fin (tri N)):(Vo N e).1 < (Vo N e).2 :=
 (Classical.choose_spec (Xu N e)).1
lemma Xn (N:ℕ) (e:Fin (tri N)) :
  pairIdx (Vo N e).1.1 (Vo N e).2.1=e.1 :=
 (Classical.choose_spec (Xu N e)).2
lemma X6 {N:ℕ} {i j:Fin N} (hij:i < j) :
  Vo N ⟨pairIdx i.1 j.1,Vi hij j.2⟩=(i,j):=by
 have h:=z7 (Y5 N ⟨pairIdx i.1 j.1,Vi hij j.2⟩) hij
  (Xn N ⟨pairIdx i.1 j.1,Vi hij j.2⟩)
 exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
def Vv (B:ℕ):Fin (1+B)->Bool:=X9 B 0
def Wa (B P:ℕ):Fin (1+B)->Bool:=X9 B ((2^P:ℕ):ℤ)
lemma V1 (B P:ℕ):Va P (Vv B)=0:=by
 unfold Vv Va X9;rw [V3]; simp [Xk]
lemma Vw {B P:ℕ} (hPB:P < B):Va P (Wa B P)=1:=by
 unfold Wa Va
 have hlt:(((2^P:ℕ):ℤ)).natAbs < 2^B:=by
  simpa using Nat.pow_lt_pow_right (by norm_num:1 < 2) hPB
 rw [Zl _ hlt];push_cast;exact div_self (pow_pos (by norm_num:(0:ℝ) < 2) P).ne'
lemma V6 {B P:ℕ} (hPB:P<=B) (r:ℝ)
  (hr:|r|+1 < (2:ℝ)^(B - P)) :
  ∃ a:Fin (1+B)->Bool,|Va P a - r|<=(1/2:ℝ)^P:=by
 set k:ℤ:=Int.floor (r*(2:ℝ)^P)
 have h2P:(0:ℝ) < (2:ℝ)^P:=pow_pos (by norm_num) P
 have hk1:(k:ℝ)<=r*(2:ℝ)^P:=Int.floor_le _
 have hk2:r*(2:ℝ)^P < (k:ℝ)+1:=Int.lt_floor_add_one _
 have hk_abs:(k.natAbs:ℝ) < (2:ℝ)^B:=by
  have h1:|(k:ℝ)|<=|r| * (2:ℝ)^P+1:=by
   rw [abs_le];have hr1:=neg_abs_le r;have hr2:=le_abs_self r
   have hm1:-|r| * (2:ℝ)^P<=r*(2:ℝ)^P:=by nlinarith
   have hm2:r*(2:ℝ)^P<=|r| * (2:ℝ)^P:=by nlinarith
   constructor<;>linarith
  have h2:(2:ℝ)^(B - P)*(2:ℝ)^P=(2:ℝ)^B:=by
   rw [← pow_add,Nat.sub_add_cancel hPB]
  have h3:(k.natAbs:ℝ)=|(k:ℝ)|:=by
   rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  have h4:(1:ℝ)<=(2:ℝ)^P:=one_le_pow₀ (by norm_num);nlinarith
 have hk_lt:k.natAbs < 2^B:=by exact_mod_cast hk_abs
 refine ⟨X9 B k,?_⟩
 unfold Va
 rw [Zl k hk_lt]
 have hdiff:|(k:ℝ)/(2:ℝ)^P - r|=|(k:ℝ) - r*(2:ℝ)^P|/(2:ℝ)^P:=by
  calc
   |(k:ℝ)/(2:ℝ)^P - r|
   _=|((k:ℝ) - r*(2:ℝ)^P)/(2:ℝ)^P|:=by rw [sub_div,mul_div_cancel_right₀ _ h2P.ne']
   _=|(k:ℝ) - r*(2:ℝ)^P|/(2:ℝ)^P:=by rw [abs_div,abs_of_pos h2P]
 rw [hdiff,one_div,inv_pow,div_le_iff₀ h2P]
 have hinv:((2:ℝ)^P)⁻¹*(2:ℝ)^P=1:=inv_mul_cancel₀ h2P.ne'
 rw [hinv,abs_le]
 constructor<;>linarith
lemma Xl {B P:ℕ} (hPB:P<=B) (a b:Fin (1+B)->Bool)
  (h:|Va P a|+|Va P b| < (2:ℝ)^(B - P)) :
  Va P (Xj a b)=Va P a+Va P b:=by
 have h2P:(0:ℝ) < (2:ℝ)^P:=pow_pos (by norm_num) P
 have h2B:(2:ℝ)^(B - P)*(2:ℝ)^P=(2:ℝ)^B:=by
  rw [← pow_add,Nat.sub_add_cancel hPB]
 have hfit:(Vh a+Vh b).natAbs < 2^B:=by
  have h1:(((Vh a+Vh b).natAbs:ℕ):ℝ) < ((2^B:ℕ):ℝ):=by
   have hcast:((Vh a+Vh b).natAbs:ℝ)=|(Vh a:ℝ)+(Vh b:ℝ)|:=by
    rw [← Int.cast_add,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
   rw [hcast]
   have ha:|(Vh a:ℝ)|=|Va P a| * (2:ℝ)^P:=by
    unfold Va; rw [abs_div,abs_of_pos h2P,div_mul_cancel₀ _ h2P.ne']
   have hb:|(Vh b:ℝ)|=|Va P b| * (2:ℝ)^P:=by
    unfold Va; rw [abs_div,abs_of_pos h2P,div_mul_cancel₀ _ h2P.ne']
   have htri:=abs_add_le (Vh a:ℝ) (Vh b:ℝ)
   have hmul:(|Va P a|+|Va P b|)*(2:ℝ)^P < (2:ℝ)^B:=by
    rw [← h2B]; exact mul_lt_mul_of_pos_right h h2P
   push_cast; linarith
  exact_mod_cast h1
 exact Jb P a b hfit
lemma Wd {B P:ℕ} (hPB:P<=B) (a b:Fin (1+B)->Bool)
  (h:|Va P a|+|Va P b| < (2:ℝ)^(B - P)) :
  Va P (Wj a b)=Va P a - Va P b:=by
 unfold Wj
 rw [Xl hPB a (W6 b) (by rw [Wt,abs_neg]; exact h),Wt]
 ring
lemma V4 {B P:ℕ} (hPB:P<=B) (a b:Fin (1+B)->Bool)
  (h:|Va P a| * |Va P b| < (2:ℝ)^(B - P)) :
  |Va P (Ve B P hPB a b) - Va P a*Va P b|<=(1/2:ℝ)^P:=by
 have h2P:(0:ℝ) < (2:ℝ)^P:=pow_pos (by norm_num) P
 have h2B:(2:ℝ)^(B - P)*(2:ℝ)^P=(2:ℝ)^B:=by
  rw [← pow_add,Nat.sub_add_cancel hPB]
 have hma:(Vc (Vg a):ℝ)=|Va P a| * (2:ℝ)^P:=by
  unfold Va Vh; cases Vu a <;>
   simp [abs_div,abs_of_pos h2P,div_mul_cancel₀ _ h2P.ne']
 have hmb:(Vc (Vg b):ℝ)=|Va P b| * (2:ℝ)^P:=by
  unfold Va Vh; cases Vu b <;>
   simp [abs_div,abs_of_pos h2P,div_mul_cancel₀ _ h2P.ne']
 have hfit:Vc (Vg a)*Vc (Vg b)/2^P < 2^B:=by
  have hlt:(Vc (Vg a)*Vc (Vg b):ℝ) < (2:ℝ)^B*(2:ℝ)^P:=by
   rw [hma,hmb,← h2B];have hmul:=mul_lt_mul_of_pos_right h (mul_pos h2P h2P);linarith
  have hnat:Vc (Vg a)*Vc (Vg b) < 2^B*2^P:=by exact_mod_cast hlt
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (2^P)]; exact hnat)
 exact Jh hPB a b hfit
lemma Z0 {B P:ℕ} (hPB:P<=B) (a b:Fin (1+B)->Bool)
  (hb:Va P b=0) :
  Va P (Ve B P hPB a b)=0:=by
 have h2P:(0:ℝ) < (2:ℝ)^P:=pow_pos (by norm_num) P
 have hmb0:Vc (Vg b)=0:=by
  unfold Va Vh at hb
  cases hs:Vu b<;>simp [hs,h2P.ne'] at hb
  · exact hb
  · exact hb
 have hprod0:Vc (W0 B (Vg a) (Vg b))=0:=by
  rw [Xt,hmb0,Nat.mul_zero]
 have hprod_bits:∀ k:Fin (2*B),W0 B (Vg a) (Vg b) k=false:=by
  intro k
  by_contra hne
  have ht:W0 B (Vg a) (Vg b) k=true:=Bool.eq_true_of_not_eq_false hne
  have hpos:0 < Vc (W0 B (Vg a) (Vg b)):=by
   have hge:2^k.1<=Vc (W0 B (Vg a) (Vg b)):=by
    unfold Vc;have hmem:k ∈ (univ:Finset (Fin (2*B))):=mem_univ k
    have:=single_le_sum (f:=fun i:Fin (2*B)=>if W0 B (Vg a) (Vg b) i then 2^i.1 else 0)
     (fun _ _=>Nat.zero_le _) hmem
    simpa [ht] using this
   exact lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hge
  omega
 have hmag0:Vc (Vg (Ve B P hPB a b))=0:=by
  unfold Ve Vc;rw [Qd]
  exact sum_eq_zero (fun i _=>by simp [hprod_bits ⟨i.1+P,by omega⟩])
 unfold Va Vh
 rw [hmag0]; cases Vu _<;>simp
lemma Zc {B P:ℕ} (hPB:P<=B) (a b:Fin (1+B)->Bool)
  (hb:Va P b≠0)
  (h:|Va P a|/|Va P b| < (2:ℝ)^(B - P)) :
  |Va P (Wc B P hPB a b) - Va P a/Va P b|<=(1/2:ℝ)^P:=by
 have h2P:(0:ℝ) < (2:ℝ)^P:=pow_pos (by norm_num) P
 have h2B:(2:ℝ)^(B - P)*(2:ℝ)^P=(2:ℝ)^B:=by
  rw [← pow_add,Nat.sub_add_cancel hPB]
 have hma:(Vc (Vg a):ℝ)=|Va P a| * (2:ℝ)^P:=by
  unfold Va Vh; cases Vu a <;>
   simp [abs_div,abs_of_pos h2P,div_mul_cancel₀ _ h2P.ne']
 have hmb:(Vc (Vg b):ℝ)=|Va P b| * (2:ℝ)^P:=by
  unfold Va Vh; cases Vu b <;>
   simp [abs_div,abs_of_pos h2P,div_mul_cancel₀ _ h2P.ne']
 have hmb_pos:0 < Vc (Vg b):=by
  have:(0:ℝ) < (Vc (Vg b):ℝ):=by rw [hmb]; exact mul_pos (abs_pos.mpr hb) h2P
  exact_mod_cast this
 have hfit:Vc (Vg a)*2^P < 2^B*Vc (Vg b):=by
  have hlt:(Vc (Vg a)*2^P:ℝ) < (2:ℝ)^B*(Vc (Vg b):ℝ):=by
   rw [hma,hmb,← h2B]
   have h1:|Va P a| < (2:ℝ)^(B - P)*|Va P b| :=
    (div_lt_iff₀ (abs_pos.mpr hb)).mp h
   have h2:=mul_lt_mul_of_pos_right h1 (mul_pos h2P h2P);linarith
  exact_mod_cast hlt
 exact Ji hPB a b hmb_pos hfit
lemma Z1 {B P:ℕ} (hPB:P < B) (a b:Fin (1+B)->Bool)
  (hb:Va P b≠0) (hle:|Va P a|<=|Va P b|) :
  |Va P (Wc B P hPB.le a b)|<=1:=by
 have h2P:(0:ℝ) < (2:ℝ)^P:=pow_pos (by norm_num) P
 have hma:(Vc (Vg a):ℝ)=|Va P a| * (2:ℝ)^P:=by
  unfold Va Vh; cases Vu a <;>
   simp [abs_div,abs_of_pos h2P,div_mul_cancel₀ _ h2P.ne']
 have hmb:(Vc (Vg b):ℝ)=|Va P b| * (2:ℝ)^P:=by
  unfold Va Vh; cases Vu b <;>
   simp [abs_div,abs_of_pos h2P,div_mul_cancel₀ _ h2P.ne']
 have hmb_pos:0 < Vc (Vg b):=by
  have:(0:ℝ) < (Vc (Vg b):ℝ):=by rw [hmb]; exact mul_pos (abs_pos.mpr hb) h2P
  exact_mod_cast this
 have hle_nat:Vc (Vg a)<=Vc (Vg b):=by
  have:(Vc (Vg a):ℝ)<=(Vc (Vg b):ℝ):=by
   rw [hma,hmb]; exact mul_le_mul_of_nonneg_right hle h2P.le
  exact_mod_cast this
 have hdiv_le:Vc (Vg a)*2^P/Vc (Vg b)<=2^P:=by
  rw [Nat.div_le_iff_le_mul_add_pred hmb_pos]
  calc
   Vc (Vg a)*2^P
   _<=Vc (Vg b)*2^P:=Nat.mul_le_mul_right _ hle_nat
   _<=Vc (Vg b)*2^P+(Vc (Vg b) - 1):=Nat.le_add_right _ _
 have hfit_div:Vc (V7 B P (Vg a)) < 2^B*Vc (Vg b):=by
  rw [Wh hPB.le];have hpow:2^P < 2^B:=Nat.pow_lt_pow_right (by norm_num) hPB
  calc
   Vc (Vg a)*2^P
   _<=Vc (Vg b)*2^P:=Nat.mul_le_mul_right _ hle_nat
   _ < Vc (Vg b)*2^B:=Nat.mul_lt_mul_of_pos_left hpow hmb_pos
   _=2^B*Vc (Vg b):=Nat.mul_comm _ _
 have hq:Vc (Vg (Wc B P hPB.le a b)) =
   Vc (Vg a)*2^P/Vc (Vg b):=by
  unfold Wc;rw [Qd,Zu _ _ hmb_pos hfit_div,Wh hPB.le]
 have hq_le:(Vc (Vg (Wc B P hPB.le a b)):ℝ)<=(2:ℝ)^P:=by
  rw [hq]; exact_mod_cast hdiv_le
 unfold Va Vh
 cases Vu _<;>simp only [Bool.false_eq_true,↓reduceIte,Int.cast_neg,Int.cast_natCast,
  abs_div,abs_neg,abs_of_pos h2P,div_le_one h2P]
 · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hq_le
 · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hq_le
def Xg:∀ {k:ℕ},(Fin k->Bool)->Bool
 | 0,_=>false
 | k+1,p=>Xg (fun i:Fin k=>p i.castSucc) || p (Fin.last k)
lemma Y9 {k:ℕ} (p:Fin k->Bool) :
  Xg p=true↔∃ i:Fin k,p i=true:=by
 induction k with
 | zero=>simp [Xg]
 | succ k ih =>
  simp only [Xg,Bool.or_eq_true,ih]
  constructor
  ·
   rintro (⟨i,hi⟩ | hlast)
   · exact ⟨i.castSucc,hi⟩
   · exact ⟨Fin.last k,hlast⟩
  ·
   rintro ⟨i,hi⟩
   revert hi;refine Fin.lastCases (fun hi=>Or.inr hi) (fun i' hi=>Or.inl ⟨i',hi⟩) i
lemma Comp.v7 {n s:ℕ} :
  ∀ {k:ℕ} {p:Fin k->(Fin n->Bool)->Bool},
   (∀ i:Fin k,Comp n 1 s (fun x _=>p i x)) ->
   Comp n 1 (k*(s+1)+2) (fun x _=>Xg (fun i=>p i x))
 | 0,_,_=>Comp.mono (by omega) (Comp.const n 1 (fun _=>false))
 | k+1,p,hp=>by
  have hprev:=Comp.v7 (k:=k) (p:=fun i=>p i.castSucc) (fun i=>hp i.castSucc);have hlast:=hp (Fin.last k);exact Comp.mono (by rw [Nat.succ_mul]; omega) (Comp.bit hprev hlast).2.1
def Wy {w:ℕ} (dflt:Fin w->Bool) :
  ∀ {k:ℕ},(Fin k->Bool)->(Fin k->Fin w->Bool)->(Fin w->Bool)
 | 0,_,_=>dflt
 | k+1,p,v =>
  if Xg (fun i:Fin k=>p i.castSucc) then
   Wy dflt (fun i:Fin k=>p i.castSucc) (fun i:Fin k=>v i.castSucc)
  else if p (Fin.last k) then v (Fin.last k) else dflt
lemma X4 {w:ℕ} (dflt:Fin w->Bool) :
  ∀ {k:ℕ} (p:Fin k->Bool) (v:Fin k->Fin w->Bool),
   Xg p=true->∃ i:Fin k,p i=true∧Wy dflt p v=v i
 | 0,p,_,h=>by simp [Xg] at h
 | k+1,p,v,h=>by
  unfold Wy
  by_cases hp:Xg (fun i:Fin k=>p i.castSucc)=true
  ·
   simp only [hp,↓reduceIte];obtain ⟨i,hi,heq⟩:=X4 dflt (fun i:Fin k=>p i.castSucc) (fun i:Fin k=>v i.castSucc) hp;exact ⟨i.castSucc,hi,heq⟩
  ·
   have hp':Xg (fun i:Fin k=>p i.castSucc)=false:=Bool.eq_false_iff.mpr hp
   have hlast:p (Fin.last k)=true:=by
    simp only [Xg,hp',Bool.false_or] at h; exact h
   simp only [hp',Bool.false_eq_true,↓reduceIte,hlast];exact ⟨Fin.last k,hlast,rfl⟩
lemma Comp.v8 {n w sp sv:ℕ} (dflt:Fin w->Bool) :
  ∀ {k:ℕ} {p:Fin k->(Fin n->Bool)->Bool} {v:Fin k->(Fin n->Bool)->(Fin w->Bool)},
   (∀ i:Fin k,Comp n 1 sp (fun x _=>p i x)) ->
   (∀ i:Fin k,Comp n w sv (v i)) ->
   Comp n w (k*(k*(sp+1)+sp+sv+8*w+10)+2)
    (fun x=>Wy dflt (fun i=>p i x) (fun i=>v i x))
 | 0,_,_,_,_=>Comp.mono (by omega) (Comp.const n w dflt)
 | k+1,p,v,hp,hv=>by
  have hprev:=Comp.v8 (k:=k) dflt (fun i=>hp i.castSucc) (fun i=>hv i.castSucc);have hany:=Comp.v7 (k:=k) (fun i=>hp i.castSucc);have hlastP:=hp (Fin.last k);have hlastV:=hv (Fin.last k);have hdflt:=Comp.const n w dflt
  have hbr:=Comp.x6 hlastP hlastV hdflt;have hres:=Comp.x6 hany hprev hbr;refine Comp.ext (fun x j=>?_) (Comp.mono ?_ hres)
  ·
   change (if Xg (fun i:Fin k=>p i.castSucc x) then
     Wy dflt (fun i:Fin k=>p i.castSucc x) (fun i:Fin k=>v i.castSucc x) j
    else if p (Fin.last k) x then v (Fin.last k) x j else dflt j) =
    Wy dflt (fun i=>p i x) (fun i=>v i x) j
   simp only [Wy]
   split_ifs<;>rfl
  ·
   zify;have hk:(0:ℤ)<=k:=Nat.cast_nonneg k;have hsp:(0:ℤ)<=sp:=Nat.cast_nonneg sp;have hsv:(0:ℤ)<=sv:=Nat.cast_nonneg sv;have hw:(0:ℤ)<=w:=Nat.cast_nonneg w;nlinarith [sq_nonneg (k:ℤ)]
def Vt {r c w:ℕ} (M:Fin r->Fin c->Fin w->Bool):Fin (r*(c*w))->Bool :=
 Vq (fun i=>Vq (M i))
def Vm {r c w:ℕ} (x:Fin (r*(c*w))->Bool) (i:Fin r) (j:Fin c):Fin w->Bool :=
 Vl (Vl x i) j
lemma Wv {r c w:ℕ} (M:Fin r->Fin c->Fin w->Bool) :
  Vm (Vt M)=M:=by
 funext i j; simp [Vm,Vt,Vz]
lemma Yq {r c w:ℕ} (x:Fin (r*(c*w))->Bool):Vt (Vm x)=x:=by
 unfold Vt Vm
 have:(fun i=>Vq (Vl (Vl x i)))=Vl x:=by
  funext i; exact V8 _
 rw [this,V8]
lemma Comp.v9 {n r c w s:ℕ} {f:(Fin n->Bool)->(Fin (r*(c*w))->Bool)}
  (i:Fin r) (j:Fin c) (hf:Comp n (r*(c*w)) s f) :
  Comp n w s (fun x=>Vm (f x) i j) :=
 Comp.x8 j (Comp.x8 i hf)
lemma Comp.u1 {n r c w s:ℕ} {f:Fin r->Fin c->(Fin n->Bool)->(Fin w->Bool)}
  (hf:∀ i j,Comp n w s (f i j)) :
  Comp n (r*(c*w)) (r*(c*s)) (fun x=>Vt (fun i j=>f i j x)) :=
 Comp.x9 (fun i=>Comp.x9 (fun j=>hf i j))
def W7 {B:ℕ} (r0 R0:Fin (1+B)->Bool) (xe:Bool) (ze:Fin (1+B)->Bool):Bool :=
 !(Xp ze (if xe then r0 else R0))
def Zm {B:ℕ} (r0 R0:Fin (1+B)->Bool) (xe:Bool) (ze:Fin (1+B)->Bool):Bool :=
 !(Xp (W6 (if xe then r0 else R0)) ze)
def X1 {B:ℕ} (r0 R0:Fin (1+B)->Bool) (xe:Bool) (ze:Fin (1+B)->Bool):Bool :=
 W7 r0 R0 xe ze || Zm r0 R0 xe ze
def Qq {k B:ℕ} (r0 R0:Fin (1+B)->Bool) (x:Fin k->Bool) (z:Fin k->Fin (1+B)->Bool):Bool :=
 Xg (fun i=>X1 r0 R0 (x i) (z i))
def Qf {k B P:ℕ} (r0 R0:Fin (1+B)->Bool) (x:Fin k->Bool) (z:Fin k->Fin (1+B)->Bool) :
  Fin k->Fin (1+B)->Bool :=
 Vl (Wy (Vq (fun _:Fin k=>Vv B))
  (fun i=>X1 r0 R0 (x i) (z i))
  (fun i=>Vq (fun j:Fin k =>
   if j=i then (if W7 r0 R0 (x i) (z i) then Wa B P else W6 (Wa B P))
   else Vv B)))
lemma Kx {k B P:ℕ} (hPB:P < B) (r0 R0:Fin (1+B)->Bool)
  (x:Fin k->Bool) (z:Fin k->Fin (1+B)->Bool) :
  (Qq r0 R0 x z=false->∀ i:Fin k,|Va P (z i)|<=Va P (if x i then r0 else R0)) ∧
  (Qq r0 R0 x z=true ->
   (∑ i:Fin k,(Va P (Qf (P:=P) r0 R0 x z i))^2=1) ∧
   (∀ i:Fin k,|Va P (Qf (P:=P) r0 R0 x z i)|<=1) ∧
   ∀ y:Fin k->ℝ,(∀ i:Fin k,|y i|<=Va P (if x i then r0 else R0)) ->
    ∑ i:Fin k,Va P (Qf (P:=P) r0 R0 x z i)*(y i - Va P (z i)) < 0):=by
 constructor
 ·
  intro hfalse i
  have hni:X1 r0 R0 (x i) (z i)=false:=by
   by_contra hne
   have ht:X1 r0 R0 (x i) (z i)=true:=Bool.eq_true_of_not_eq_false hne;have ha:Qq r0 R0 x z=true:=(Y9 _).mpr ⟨i,ht⟩;rw [hfalse] at ha; cases ha
  simp only [X1,Bool.or_eq_false_iff,W7,Zm,Bool.not_eq_false'] at hni
  have h1:Va P (z i)<=Va P (if x i then r0 else R0):=by
   have:=hni.1; rwa [Xi P,decide_eq_true_eq] at this
  have h2:-Va P (if x i then r0 else R0)<=Va P (z i):=by
   have:=hni.2; rwa [Xi P,Wt,decide_eq_true_eq] at this
  rw [abs_le]; exact ⟨h2,h1⟩
 ·
  intro htrue
  obtain ⟨i0,hi0,hsel⟩:=X4 (Vq (fun _:Fin k=>Vv B))
   (fun i=>X1 r0 R0 (x i) (z i))
   (fun i=>Vq (fun j:Fin k =>
    if j=i then (if W7 r0 R0 (x i) (z i) then Wa B P else W6 (Wa B P))
    else Vv B)) htrue
  have hvec:∀ j:Fin k,Qf (P:=P) r0 R0 x z j =
    if j=i0 then (if W7 r0 R0 (x i0) (z i0) then Wa B P else W6 (Wa B P))
    else Vv B:=by
   intro j; unfold Qf; rw [hsel,Vz]
  set g0:=if W7 r0 R0 (x i0) (z i0) then Wa B P else W6 (Wa B P)
  have hg0_sq:(Va P g0)^2=1:=by
   simp only [g0]; split_ifs
   · rw [Vw hPB]; norm_num
   · rw [Wt,Vw hPB]; norm_num
  have hg0_abs:|Va P g0|<=1:=by
   simp only [g0]; split_ifs
   · rw [Vw hPB]; norm_num
   · rw [Wt,abs_neg,Vw hPB]; norm_num
  refine ⟨?_,?_,?_⟩
  ·
   rw [sum_eq_single i0]
   · simp [hvec i0,g0,hg0_sq]
   · intro j _ hj; simp [hvec j,hj,V1]
   · intro h; exact absurd (mem_univ _) h
  ·
   intro j; rw [hvec j]; split_ifs
   · exact hg0_abs
   · simp [V1]
  ·
   intro y hy;rw [sum_eq_single i0]
   ·
    rw [hvec i0]; simp only [↓reduceIte];have hyi:=hy i0; rw [abs_le] at hyi
    by_cases hp:W7 r0 R0 (x i0) (z i0)=true
    ·
     have hg1:Va P g0=1:=by simp only [g0,hp,↓reduceIte,Vw hPB]
     change Va P g0*(y i0 - Va P (z i0)) < 0;rw [hg1,one_mul]
     have hle:Xp (z i0) (if x i0 then r0 else R0)=false:=by
      unfold W7 at hp; simpa using hp
     rw [Xi P,decide_eq_false_iff_not,not_le] at hle;linarith [hyi.2]
    ·
     have hp':W7 r0 R0 (x i0) (z i0)=false:=Bool.eq_false_iff.mpr hp
     have hn:Zm r0 R0 (x i0) (z i0)=true:=by
      simp only [X1,hp',Bool.false_or] at hi0; exact hi0
     have hgm1:Va P g0=-1:=by
      simp only [g0,hp',Bool.false_eq_true,↓reduceIte,Wt,Vw hPB]
     change Va P g0*(y i0 - Va P (z i0)) < 0;rw [hgm1]
     have hle:Xp (W6 (if x i0 then r0 else R0)) (z i0)=false:=by
      unfold Zm at hn; simpa using hn
     rw [Xi P,Wt,decide_eq_false_iff_not,not_le] at hle;linarith [hyi.1]
   · intro j _ hj; simp [hvec j,hj,V1]
   · intro h; exact absurd (mem_univ _) h
lemma Ky (k B P:ℕ) (r0 R0:Fin (1+B)->Bool) :
  Comp (k+k*(1+B)) (1+k*(1+B))
   (k*(k*(200*B+120)+16*k*(1+B)+800*B+500)+20)
   (fun inp =>
    let x:Fin k->Bool:=fun i=>inp (Fin.castAdd (k*(1+B)) i)
    let z:Fin k->Fin (1+B)->Bool:=Vl (fun j=>inp (Fin.natAdd k j))
    Fin.append (fun _:Fin 1=>Qq r0 R0 x z) (Vq (Qf (P:=P) r0 R0 x z))):=by
 let nIn:=k+k*(1+B)
 have hxi:∀ i:Fin k,Comp nIn 1 0 (fun inp _=>inp (Fin.castAdd (k*(1+B)) i)):=fun i =>
  Comp.proj (fun _=>Fin.castAdd (k*(1+B)) i) (Comp.id nIn)
 have hzi:∀ i:Fin k,Comp nIn (1+B) 0
   (fun inp=>Vl (fun j=>inp (Fin.natAdd k j)) i):=fun i =>
  Comp.x8 i (Comp.proj (Fin.natAdd k) (Comp.id nIn))
 have hbd:∀ i:Fin k,Comp nIn (1+B) (4*(1+B)+4)
   (fun inp=>if inp (Fin.castAdd (k*(1+B)) i) then r0 else R0):=fun i =>
  Comp.mono (by omega) (Comp.x6' (hxi i) (Comp.const nIn (1+B) r0) (Comp.const nIn (1+B) R0))
 have hvPos:∀ i:Fin k,Comp nIn 1 (4*(1+B)+Y8 B+5)
   (fun inp _=>W7 r0 R0 (inp (Fin.castAdd (k*(1+B)) i)) (Vl (fun j=>inp (Fin.natAdd k j)) i)):=fun i =>
  Comp.mono (by omega) (Comp.x3 (Comp.w9 (hzi i) (hbd i)))
 have hvNeg:∀ i:Fin k,Comp nIn 1 (4*(1+B)+Y8 B+6)
   (fun inp _=>Zm r0 R0 (inp (Fin.castAdd (k*(1+B)) i)) (Vl (fun j=>inp (Fin.natAdd k j)) i)):=fun i =>
  Comp.mono (by omega) (Comp.x3 (Comp.w9 (Comp.w7 (hbd i)) (hzi i)))
 have hvBit:∀ i:Fin k,Comp nIn 1 (200*B+110)
   (fun inp _=>X1 r0 R0 (inp (Fin.castAdd (k*(1+B)) i)) (Vl (fun j=>inp (Fin.natAdd k j)) i)):=fun i =>
  Comp.mono (by unfold Y8; omega) (Comp.bit (hvPos i) (hvNeg i)).2.1
 have hany:=Comp.v7 hvBit
 have hcand:∀ i:Fin k,Comp nIn (k*(1+B)) (200*B+120)
   (fun inp=>Vq (fun j:Fin k =>
    if j=i then (if W7 r0 R0 (inp (Fin.castAdd (k*(1+B)) i))
      (Vl (fun j=>inp (Fin.natAdd k j)) i) then Wa B P else W6 (Wa B P))
    else Vv B)):=by
  intro i
  have hgi:Comp nIn (1+B) (200*B+115)
    (fun inp=>if W7 r0 R0 (inp (Fin.castAdd (k*(1+B)) i))
     (Vl (fun j=>inp (Fin.natAdd k j)) i) then Wa B P else W6 (Wa B P)) :=
   Comp.mono (by unfold Y8; omega)
    (Comp.x6' (hvPos i) (Comp.const nIn (1+B) (Wa B P)) (Comp.const nIn (1+B) (W6 (Wa B P))))
  have hzero:Comp nIn (1+B) 2 (fun _=>Vv B):=Comp.const nIn (1+B) (Vv B)
  have hpair:=Comp.pair hgi hzero
  let π:Fin (k*(1+B))->Fin ((1+B)+(1+B)):=fun idx =>
   let p:=finProdFinEquiv.symm idx
   if p.1=i then Fin.castAdd (1+B) p.2 else Fin.natAdd (1+B) p.2
  refine Comp.ext (fun inp idx=>?_) (Comp.mono (by omega) (Comp.proj π hpair))
  dsimp only [Vq,π]
  by_cases hpi:(finProdFinEquiv.symm idx).1=i
  · rw [if_pos hpi,if_pos hpi]; exact Fin.append_left _ _ _
  · rw [if_neg hpi,if_neg hpi]; exact Fin.append_right _ _ _
 have hsel:=Comp.v8 (Vq (fun _:Fin k=>Vv B)) hvBit hcand
 have hres:=Comp.pair hany hsel
 refine Comp.ext (fun inp j=>?_) (Comp.mono ?_ hres)
 · simp only [Qq,Qf,V8]
 ·
  zify
  have hk:(0:ℤ)<=k:=Nat.cast_nonneg k
  have hB:(0:ℤ)<=B:=Nat.cast_nonneg B
  nlinarith [sq_nonneg (k:ℤ),mul_nonneg (sq_nonneg (k:ℤ)) hB,mul_nonneg hk hB]
abbrev Wg (N B:ℕ):ℕ :=
 1+N*(1+B)+N*(N*(1+B))+N*(N*(1+B))
def W9 {N B:ℕ} (failed:Bool) (v:Fin N->Fin (1+B)->Bool)
  (S Bmat:Fin N->Fin N->Fin (1+B)->Bool):Fin (Wg N B)->Bool :=
 Fin.append (Fin.append (Fin.append (fun _:Fin 1=>failed) (Vq v)) (Vt S)) (Vt Bmat)
def We {N B:ℕ} (st:Fin (Wg N B)->Bool):Bool :=
 st (Fin.castAdd (N*(N*(1+B))) (Fin.castAdd (N*(N*(1+B))) (Fin.castAdd (N*(1+B)) (0:Fin 1))))
def Qr {N B:ℕ} (st:Fin (Wg N B)->Bool):Fin N->Fin (1+B)->Bool :=
 Vl (fun j=>st (Fin.castAdd (N*(N*(1+B))) (Fin.castAdd (N*(N*(1+B))) (Fin.natAdd 1 j))))
def Zd {N B:ℕ} (st:Fin (Wg N B)->Bool):Fin N->Fin N->Fin (1+B)->Bool :=
 Vm (fun j=>st (Fin.castAdd (N*(N*(1+B))) (Fin.natAdd (1+N*(1+B)) j)))
def X2 {N B:ℕ} (st:Fin (Wg N B)->Bool):Fin N->Fin N->Fin (1+B)->Bool :=
 Vm (fun j=>st (Fin.natAdd (1+N*(1+B)+N*(N*(1+B))) j))
lemma Z9 {N B:ℕ} (failed:Bool) (v:Fin N->Fin (1+B)->Bool)
  (S Bmat:Fin N->Fin N->Fin (1+B)->Bool) :
  We (W9 failed v S Bmat)=failed ∧
  Qr (W9 failed v S Bmat)=v ∧
  Zd (W9 failed v S Bmat)=S ∧
  X2 (W9 failed v S Bmat)=Bmat:=by
 refine ⟨?_,?_,?_,?_⟩
 ·
  unfold We W9
  rw [Fin.append_left,Fin.append_left,Fin.append_left]
 ·
  unfold Qr W9
  have h:(fun j=>Fin.append (Fin.append (Fin.append (fun _:Fin 1=>failed) (Vq v)) (Vt S)) (Vt Bmat)
    (Fin.castAdd (N*(N*(1+B))) (Fin.castAdd (N*(N*(1+B))) (Fin.natAdd 1 j))))=Vq v:=by
   funext j; rw [Fin.append_left,Fin.append_left,Fin.append_right]
  rw [h,Vz]
 ·
  unfold Zd W9
  have h:(fun j=>Fin.append (Fin.append (Fin.append (fun _:Fin 1=>failed) (Vq v)) (Vt S)) (Vt Bmat)
    (Fin.castAdd (N*(N*(1+B))) (Fin.natAdd (1+N*(1+B)) j)))=Vt S:=by
   funext j; rw [Fin.append_left,Fin.append_right]
  rw [h,Wv]
 ·
  unfold X2 W9
  have h:(fun j=>Fin.append (Fin.append (Fin.append (fun _:Fin 1=>failed) (Vq v)) (Vt S)) (Vt Bmat)
    (Fin.natAdd (1+N*(1+B)+N*(N*(1+B))) j))=Vt Bmat:=by
   funext j; exact Fin.append_right _ _ j
  rw [h,Wv]
abbrev SBW (N B:ℕ):ℕ:=N*(N*(1+B))+N*(N*(1+B))
def Y2 (N B:ℕ) (k j:Fin N) (sb:Fin (SBW N B)->Bool):Fin (SBW N B)->Bool :=
 let S:Fin N->Fin N->Fin (1+B)->Bool:=Vm (fun idx=>sb (Fin.castAdd (N*(N*(1+B))) idx))
 let Bmat:Fin N->Fin N->Fin (1+B)->Bool:=Vm (fun idx=>sb (Fin.natAdd (N*(N*(1+B))) idx))
 if k.1 < j.1 then
  let doSwap:=!(Xp (S j j) (S k k))
  let τ:=Equiv.swap k j
  let S':Fin N->Fin N->Fin (1+B)->Bool:=fun a b=>if doSwap then S (τ a) (τ b) else S a b
  let B':Fin N->Fin N->Fin (1+B)->Bool:=fun a b=>if doSwap then Bmat (τ a) b else Bmat a b
  Fin.append (Vt S') (Vt B')
 else sb
lemma z1 (N B:ℕ) (k j:Fin N) :
  Comp (SBW N B) (SBW N B) (Y8 B+4*SBW N B+10) (Y2 N B k j):=by
 by_cases hkj:k.1 < j.1
 ·
  let τ:=Equiv.swap k j
  have hS:Comp (SBW N B) (N*(N*(1+B))) 0
    (fun sb idx=>sb (Fin.castAdd (N*(N*(1+B))) idx)) :=
   Comp.proj (Fin.castAdd (N*(N*(1+B)))) (Comp.id _)
  have hB:Comp (SBW N B) (N*(N*(1+B))) 0
    (fun sb idx=>sb (Fin.natAdd (N*(N*(1+B))) idx)) :=
   Comp.proj (Fin.natAdd (N*(N*(1+B)))) (Comp.id _)
  have hdo:=Comp.x3 (Comp.w9 (Comp.v9 j j hS) (Comp.v9 k k hS))
  have hSsw:Comp (SBW N B) (N*(N*(1+B))) 0
    (fun sb=>Vt (fun a b=>Vm (fun idx=>sb (Fin.castAdd (N*(N*(1+B))) idx)) (τ a) (τ b))) :=
   Comp.mono (by simp) (Comp.u1 (fun a b=>Comp.v9 (τ a) (τ b) hS))
  have hBsw:Comp (SBW N B) (N*(N*(1+B))) 0
    (fun sb=>Vt (fun a b=>Vm (fun idx=>sb (Fin.natAdd (N*(N*(1+B))) idx)) (τ a) b)) :=
   Comp.mono (by simp) (Comp.u1 (fun a b=>Comp.v9 (τ a) b hB))
  have hsw:=Comp.pair hSsw hBsw
  have hmux:=Comp.x6' hdo hsw (Comp.id (SBW N B))
  refine Comp.ext (fun sb idx=>?_) (Comp.mono (by unfold SBW; omega) hmux)
  unfold Y2
  simp only [hkj,↓reduceIte]
  set doSw:=!(Xp (Vm (fun idx=>sb (Fin.castAdd (N*(N*(1+B))) idx)) j j)
   (Vm (fun idx=>sb (Fin.castAdd (N*(N*(1+B))) idx)) k k))
  cases hd:doSw
  ·
   simp only [Bool.false_eq_true,↓reduceIte]
   have hpack:Fin.append (Vt (Vm (fun idx=>sb (Fin.castAdd (N*(N*(1+B))) idx))))
     (Vt (Vm (fun idx=>sb (Fin.natAdd (N*(N*(1+B))) idx))))=sb:=by
    rw [Yq,Yq];funext idx';refine Fin.addCases (fun i=>?_) (fun i=>?_) idx'
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ i
   exact (congrFun hpack idx).symm
  ·
   simp only [↓reduceIte];rfl
 ·
  refine Comp.ext (fun sb idx=>?_) (Comp.mono (by omega) (Comp.id (SBW N B)))
  unfold Y2; simp [hkj]
def Yr (N B:ℕ) (k:Fin N) (sb:Fin (SBW N B)->Bool):Fin (SBW N B)->Bool :=
 V2 N (fun j=>Y2 N B k j) sb
lemma Jy (N B:ℕ) (k:Fin N) :
  Comp (SBW N B) (SBW N B) (N*(Y8 B+4*SBW N B+10)) (Yr N B k) :=
 Comp.y8 N (fun j=>Y2 N B k j) (fun j=>z1 N B k j)
lemma Jz {N B P:ℕ} (k:Fin N)
  (S Bmat:Fin N->Fin N->Fin (1+B)->Bool) :
  let out:=Yr N B k (Fin.append (Vt S) (Vt Bmat))
  let S1:=Vm (fun idx=>out (Fin.castAdd (N*(N*(1+B))) idx))
  let B1:=Vm (fun idx=>out (Fin.natAdd (N*(N*(1+B))) idx))
  ∃ τ:Equiv.Perm (Fin N),
   (∀ i:Fin N,i.1 < k.1->τ i=i) ∧
   (∀ a b:Fin N,S1 a b=S (τ a) (τ b)) ∧
   (∀ a b:Fin N,B1 a b=Bmat (τ a) b) ∧
   (∀ i:Fin N,k.1<=i.1->Va P (S1 i i)<=Va P (S1 k k)):=by
 have hloop:∀ (t:ℕ) (ht:t<=N),
   let out:=V2 t (fun j:Fin t=>Y2 N B k ⟨j.1,lt_of_lt_of_le j.2 ht⟩)
    (Fin.append (Vt S) (Vt Bmat))
   let St:=Vm (fun idx=>out (Fin.castAdd (N*(N*(1+B))) idx))
   let Bt:=Vm (fun idx=>out (Fin.natAdd (N*(N*(1+B))) idx))
   ∃ τ:Equiv.Perm (Fin N),
    (∀ i:Fin N,i.1 < k.1->τ i=i) ∧
    (∀ a b:Fin N,St a b=S (τ a) (τ b)) ∧
    (∀ a b:Fin N,Bt a b=Bmat (τ a) b) ∧
    (∀ i:Fin N,k.1<=i.1->i.1 < t->Va P (St i i)<=Va P (St k k)):=by
  intro t
  induction t with
  | zero =>
   intro _
   refine ⟨1,fun _ _=>rfl,fun a b=>?_,fun a b=>?_,fun i _ hi=>by omega⟩
   ·
    change Vm (fun idx=>Fin.append (Vt S) (Vt Bmat) (Fin.castAdd (N*(N*(1+B))) idx)) a b=S a b;rw [Vk,Wv]
   ·
    change Vm (fun idx=>Fin.append (Vt S) (Vt Bmat) (Fin.natAdd (N*(N*(1+B))) idx)) a b=Bmat a b;rw [Vj,Wv]
  | succ t ih =>
   intro ht
   obtain ⟨τ,hτ_fix,hSt,hBt,hmax⟩:=ih (Nat.le_of_succ_le ht)
   set prev:=V2 t (fun j:Fin t=>Y2 N B k ⟨j.1,lt_of_lt_of_le j.2 (Nat.le_of_succ_le ht)⟩)
    (Fin.append (Vt S) (Vt Bmat))
   set St:=Vm (fun idx=>prev (Fin.castAdd (N*(N*(1+B))) idx))
   set Bt:=Vm (fun idx=>prev (Fin.natAdd (N*(N*(1+B))) idx))
   set j:Fin N:=⟨t,ht⟩
   have hstep_eq:V2 (t+1) (fun j':Fin (t+1)=>Y2 N B k ⟨j'.1,lt_of_lt_of_le j'.2 ht⟩)
     (Fin.append (Vt S) (Vt Bmat))=Y2 N B k j prev:=rfl
   dsimp only
   rw [hstep_eq]
   unfold Y2
   by_cases hkj:k.1 < t
   ·
    have hkj':k.1 < j.1:=hkj;simp only [hkj',↓reduceIte]
    have hS1_eq:Vm (fun idx=>Fin.append
      (Vt (fun a b=>if !(Xp (St j j) (St k k)) then St (Equiv.swap k j a) (Equiv.swap k j b) else St a b))
      (Vt (fun a b=>if !(Xp (St j j) (St k k)) then Bt (Equiv.swap k j a) b else Bt a b))
      (Fin.castAdd (N*(N*(1+B))) idx)) =
      (fun a b=>if !(Xp (St j j) (St k k)) then St (Equiv.swap k j a) (Equiv.swap k j b) else St a b):=by
     rw [Vk,Wv]
    have hB1_eq:Vm (fun idx=>Fin.append
      (Vt (fun a b=>if !(Xp (St j j) (St k k)) then St (Equiv.swap k j a) (Equiv.swap k j b) else St a b))
      (Vt (fun a b=>if !(Xp (St j j) (St k k)) then Bt (Equiv.swap k j a) b else Bt a b))
      (Fin.natAdd (N*(N*(1+B))) idx)) =
      (fun a b=>if !(Xp (St j j) (St k k)) then Bt (Equiv.swap k j a) b else Bt a b):=by
     rw [Vj,Wv]
    change ∃ τ':Equiv.Perm (Fin N),_;rw [hS1_eq,hB1_eq]
    cases hdo:!(Xp (St j j) (St k k))
    ·
     simp only [Bool.false_eq_true,↓reduceIte];refine ⟨τ,hτ_fix,hSt,hBt,?_⟩;intro i hki hit
     by_cases hij:i=j
     ·
      subst hij
      have hle_t:Xp (St j j) (St k k)=true:=by simpa using hdo
      rwa [Xi P,decide_eq_true_eq] at hle_t
     · exact hmax i hki (by have:i.1≠t:=fun h=>hij (Fin.ext h); omega)
    ·
     simp only [↓reduceIte]
     refine ⟨τ*Equiv.swap k j,?_,fun a b=>by simp [hSt],fun a b=>by simp [hBt],?_⟩
     ·
      intro i hi
      have hne1:i≠k:=fun h=>by subst h; omega
      have hne2:i≠j:=fun h=>by subst h; omega
      simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2,hτ_fix i hi]
     ·
      intro i hki hit
      have hlt_real:Va P (St k k) < Va P (St j j):=by
       have hle_f:Xp (St j j) (St k k)=false:=by simpa using hdo
       rwa [Xi P,decide_eq_false_iff_not,not_le] at hle_f
      by_cases hij:i=j
      · subst hij; simp [Equiv.swap_apply_right,Equiv.swap_apply_left]; linarith
      ·
       by_cases hik:i=k
       · subst hik; simp [Equiv.swap_apply_left]
       ·
        have hilt:i.1 < t:=by
         have:i.1≠t:=fun h=>hij (Fin.ext h)
         omega
        simp only [Equiv.swap_apply_of_ne_of_ne hik hij,Equiv.swap_apply_left];exact (hmax i hki hilt).trans hlt_real.le
   ·
    have hkj':¬ (k.1 < j.1):=hkj;simp only [hkj',↓reduceIte];refine ⟨τ,hτ_fix,hSt,hBt,?_⟩;intro i hki hit
    by_cases hik:i=k
    · subst hik; exact le_refl _
    · omega
 obtain ⟨τ,h1,h2,h3,h4⟩:=hloop N le_rfl
 exact ⟨τ,h1,h2,h3,fun i hi=>h4 i hi i.2⟩
def Xo (N B P:ℕ) (hPB:P<=B) (thresh:Fin (1+B)->Bool) (k:Fin N)
  (st:Fin (Wg N B)->Bool):Fin (Wg N B)->Bool :=
 let sb1:=Yr N B k (Fin.append (Vt (Zd st)) (Vt (X2 st)))
 let S1:=Vm (fun idx=>sb1 (Fin.castAdd (N*(N*(1+B))) idx))
 let B1:=Vm (fun idx=>sb1 (Fin.natAdd (N*(N*(1+B))) idx))
 let pDiag:Fin N->Bool:=fun i=>decide (k.1<=i.1) && !(Xp thresh (S1 i i))
 let diagFail:=Xg pDiag
 let vDiag:Fin N->Fin (1+B)->Bool :=
  Vl (Wy (Vq (fun _:Fin N=>Vv B)) pDiag (fun i=>Vq (B1 i)))
 let pOff:Fin N->Bool:=fun j=>decide (k.1 < j.1) && !(Xp (Qo (S1 j k)) (S1 k k))
 let offFail:=Xg pOff
 let vOff:Fin N->Fin (1+B)->Bool :=
  Vl (Wy (Vq (fun _:Fin N=>Vv B)) pOff
   (fun j=>Vq (fun m=>if Vu (S1 j k) then Xj (B1 k m) (B1 j m) else Wj (B1 k m) (B1 j m))))
 let c:Fin N->Fin (1+B)->Bool:=fun i =>
  if k.1 < i.1 then Wc B P hPB (S1 i k) (S1 k k) else Vv B
 let S2:Fin N->Fin N->Fin (1+B)->Bool:=fun i j =>
  if k.1 < i.1∧k.1 < j.1 then Wj (S1 i j) (Ve B P hPB (c i) (S1 k j)) else S1 i j
 let B2:Fin N->Fin N->Fin (1+B)->Bool:=fun i m =>
  if k.1 < i.1 then Wj (B1 i m) (Ve B P hPB (c i) (B1 k m)) else B1 i m
 let newFail:=diagFail || offFail
 let newV:=if diagFail then vDiag else vOff
 if We st then st
 else W9 newFail newV S2 B2
def Qg (N B P:ℕ) (hPB:P<=B) (lam0 thresh:Fin (1+B)->Bool)
  (z:Fin (tri N)->Fin (1+B)->Bool):Fin (Wg N B)->Bool :=
 let S0:Fin N->Fin N->Fin (1+B)->Bool:=fun i j =>
  if h:i=j then Wj lam0 (Wa B P)
  else W6 (z ⟨pairIdx i.1 j.1,by
   rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
   · exact Vi hlt j.2
   · rw [Vs]; exact Vi hgt i.2⟩)
 let B0:Fin N->Fin N->Fin (1+B)->Bool:=fun i j =>
  if i=j then Wa B P else Vv B
 V2 N (Xo N B P hPB thresh) (W9 false (fun _=>Vv B) S0 B0)
lemma Kz (N B P:ℕ) (hPB:P<=B) (thresh:Fin (1+B)->Bool) (k:Fin N) :
  Comp (Wg N B) (Wg N B) (2000*(N+1)^3*(B+1)^3) (Xo N B P hPB thresh k):=by
 have hfail0:Comp (Wg N B) 1 0 (fun st _=>We st) :=
  Comp.proj (fun _=>Fin.castAdd (N*(N*(1+B))) (Fin.castAdd (N*(N*(1+B))) (Fin.castAdd (N*(1+B)) (0:Fin 1)))) (Comp.id _)
 have hS0:Comp (Wg N B) (N*(N*(1+B))) 0
   (fun st j=>st (Fin.castAdd (N*(N*(1+B))) (Fin.natAdd (1+N*(1+B)) j))) :=
  Comp.proj (fun j=>Fin.castAdd (N*(N*(1+B))) (Fin.natAdd (1+N*(1+B)) j)) (Comp.id _)
 have hB0:Comp (Wg N B) (N*(N*(1+B))) 0
   (fun st j=>st (Fin.natAdd (1+N*(1+B)+N*(N*(1+B))) j)) :=
  Comp.proj (fun j=>Fin.natAdd (1+N*(1+B)+N*(N*(1+B))) j) (Comp.id _)
 have hsb1:Comp (Wg N B) (SBW N B) (N*(Y8 B+4*SBW N B+10))
   (fun st=>Yr N B k (Fin.append (Vt (Zd st)) (Vt (X2 st)))):=by
  have hpair:=Comp.pair hS0 hB0
  have hc:=Comp.comp hpair (Jy N B k)
  refine Comp.ext (fun st idx=>?_) (Comp.mono (by omega) hc)
  simp only [Zd,X2,Yq]
 let mIn:=Wg N B+SBW N B
 have hst:Comp mIn (Wg N B) 0 (fun xy i=>xy (Fin.castAdd (SBW N B) i)) :=
  Comp.proj (Fin.castAdd (SBW N B)) (Comp.id mIn)
 have hS1:Comp mIn (N*(N*(1+B))) 0
   (fun xy idx=>xy (Fin.natAdd (Wg N B) (Fin.castAdd (N*(N*(1+B))) idx))) :=
  Comp.proj (fun idx=>Fin.natAdd (Wg N B) (Fin.castAdd (N*(N*(1+B))) idx)) (Comp.id mIn)
 have hB1:Comp mIn (N*(N*(1+B))) 0
   (fun xy idx=>xy (Fin.natAdd (Wg N B) (Fin.natAdd (N*(N*(1+B))) idx))) :=
  Comp.proj (fun idx=>Fin.natAdd (Wg N B) (Fin.natAdd (N*(N*(1+B))) idx)) (Comp.id mIn)
 have hcVec:Comp mIn (N*(1+B)) (N*(Q0 B+2))
   (fun xy=>Vq (fun i:Fin N =>
    if k.1 < i.1 then
     Wc B P hPB
      (Vm (fun idx=>xy (Fin.natAdd (Wg N B) (Fin.castAdd (N*(N*(1+B))) idx))) i k)
      (Vm (fun idx=>xy (Fin.natAdd (Wg N B) (Fin.castAdd (N*(N*(1+B))) idx))) k k)
    else Vv B)):=by
  refine Comp.x9 (fun i=>?_)
  by_cases hki:k.1 < i.1
  ·
   simp only [hki,↓reduceIte];exact Comp.mono (by omega) (Comp.v4 hPB (Comp.v9 i k hS1) (Comp.v9 k k hS1))
  ·
   simp only [hki,↓reduceIte];exact Comp.mono (by omega) (Comp.const mIn (1+B) (Vv B))
 let qIn:=mIn+N*(1+B)
 have hxy:Comp qIn mIn 0 (fun xyc i=>xyc (Fin.castAdd (N*(1+B)) i)) :=
  Comp.proj (Fin.castAdd (N*(1+B))) (Comp.id qIn)
 have hstQ:Comp qIn (Wg N B) 0 (fun xyc i=>xyc (Fin.castAdd (N*(1+B)) (Fin.castAdd (SBW N B) i))) :=
  Comp.comp hxy hst
 have hfailQ:Comp qIn 1 0 (fun xyc _=>We (fun i=>xyc (Fin.castAdd (N*(1+B)) (Fin.castAdd (SBW N B) i)))) :=
  Comp.comp hstQ hfail0
 have hS1Q:Comp qIn (N*(N*(1+B))) 0
   (fun xyc idx=>xyc (Fin.castAdd (N*(1+B)) (Fin.natAdd (Wg N B) (Fin.castAdd (N*(N*(1+B))) idx)))) :=
  Comp.comp hxy hS1
 have hB1Q:Comp qIn (N*(N*(1+B))) 0
   (fun xyc idx=>xyc (Fin.castAdd (N*(1+B)) (Fin.natAdd (Wg N B) (Fin.natAdd (N*(N*(1+B))) idx)))) :=
  Comp.comp hxy hB1
 have hcQ:Comp qIn (N*(1+B)) 0 (fun xyc j=>xyc (Fin.natAdd mIn j)) :=
  Comp.proj (Fin.natAdd mIn) (Comp.id qIn)
 have hpDiag:∀ i:Fin N,Comp qIn 1 (Y8 B+6)
   (fun xyc _=>decide (k.1<=i.1) && !(Xp thresh
    (Vm (fun idx=>xyc (Fin.castAdd (N*(1+B)) (Fin.natAdd (Wg N B) (Fin.castAdd (N*(N*(1+B))) idx)))) i i))):=by
  intro i
  have h1:=Comp.const qIn 1 (fun _=>decide (k.1<=i.1))
  have h2:=Comp.x3 (Comp.w9 (Comp.const qIn (1+B) thresh) (Comp.v9 i i hS1Q))
  exact Comp.mono (by omega) (Comp.bit h1 h2).1
 have hdiagFail:=Comp.v7 hpDiag
 have hvDiag:=Comp.v8 (Vq (fun _:Fin N=>Vv B)) hpDiag (fun i=>Comp.x8 i hB1Q)
 have hpOff:∀ j:Fin N,Comp qIn 1 (Y8 B+8)
   (fun xyc _=>decide (k.1 < j.1) && !(Xp
    (Qo (Vm (fun idx=>xyc (Fin.castAdd (N*(1+B)) (Fin.natAdd (Wg N B) (Fin.castAdd (N*(N*(1+B))) idx)))) j k))
    (Vm (fun idx=>xyc (Fin.castAdd (N*(1+B)) (Fin.natAdd (Wg N B) (Fin.castAdd (N*(N*(1+B))) idx)))) k k))):=by
  intro j
  have h1:=Comp.const qIn 1 (fun _=>decide (k.1 < j.1))
  have h2:=Comp.x3 (Comp.w9 (Comp.w8 (Comp.v9 j k hS1Q)) (Comp.v9 k k hS1Q))
  exact Comp.mono (by omega) (Comp.bit h1 h2).1
 have hoffFail:=Comp.v7 hpOff
 have hvOffCand:∀ j:Fin N,Comp qIn (N*(1+B)) (N*(2*Xf B+4*(1+B)))
   (fun xyc=>Vq (fun m =>
    if Vu (Vm (fun idx=>xyc (Fin.castAdd (N*(1+B)) (Fin.natAdd (Wg N B) (Fin.castAdd (N*(N*(1+B))) idx)))) j k) then
     Xj (Vm (fun idx=>xyc (Fin.castAdd (N*(1+B)) (Fin.natAdd (Wg N B) (Fin.natAdd (N*(N*(1+B))) idx)))) k m)
        (Vm (fun idx=>xyc (Fin.castAdd (N*(1+B)) (Fin.natAdd (Wg N B) (Fin.natAdd (N*(N*(1+B))) idx)))) j m)
    else
     Wj (Vm (fun idx=>xyc (Fin.castAdd (N*(1+B)) (Fin.natAdd (Wg N B) (Fin.natAdd (N*(N*(1+B))) idx)))) k m)
        (Vm (fun idx=>xyc (Fin.castAdd (N*(1+B)) (Fin.natAdd (Wg N B) (Fin.natAdd (N*(N*(1+B))) idx)))) j m))):=by
  intro j
  refine Comp.x9 (fun m=>?_)
  have hsgn:Comp qIn 1 0 (fun xyc _=>Vu (Vm (fun idx=>xyc (Fin.castAdd (N*(1+B)) (Fin.natAdd (Wg N B) (Fin.castAdd (N*(N*(1+B))) idx)))) j k)) :=
   Comp.proj (fun _=>Fin.castAdd B (0:Fin 1)) (Comp.v9 j k hS1Q)
  have hadd:=Comp.w5 (Comp.v9 k m hB1Q) (Comp.v9 j m hB1Q)
  have hsub:=Comp.w6 (Comp.v9 k m hB1Q) (Comp.v9 j m hB1Q)
  exact Comp.mono (by omega) (Comp.x6' hsgn hadd hsub)
 have hvOff:=Comp.v8 (Vq (fun _:Fin N=>Vv B)) hpOff hvOffCand
 have hnewFail:=(Comp.bit hdiagFail hoffFail).2.1
 have hnewV:=Comp.x6' hdiagFail hvDiag hvOff
 have hS2:Comp qIn (N*(N*(1+B))) (N*(N*(Yc B+Xf B)))
   (fun xyc=>Vt (fun i j =>
    if k.1 < i.1∧k.1 < j.1 then
     Wj (Vm (fun idx=>xyc (Fin.castAdd (N*(1+B)) (Fin.natAdd (Wg N B) (Fin.castAdd (N*(N*(1+B))) idx)))) i j)
      (Ve B P hPB (Vl (fun t=>xyc (Fin.natAdd mIn t)) i)
       (Vm (fun idx=>xyc (Fin.castAdd (N*(1+B)) (Fin.natAdd (Wg N B) (Fin.castAdd (N*(N*(1+B))) idx)))) k j))
    else Vm (fun idx=>xyc (Fin.castAdd (N*(1+B)) (Fin.natAdd (Wg N B) (Fin.castAdd (N*(N*(1+B))) idx)))) i j)):=by
  refine Comp.u1 (fun i j=>?_)
  by_cases hcond:k.1 < i.1∧k.1 < j.1
  ·
   simp only [hcond,↓reduceIte]
   exact Comp.mono (by omega) (Comp.w6 (Comp.v9 i j hS1Q)
    (Comp.v3 hPB (Comp.x8 i hcQ) (Comp.v9 k j hS1Q)))
  ·
   simp only [hcond,↓reduceIte];exact Comp.mono (by omega) (Comp.v9 i j hS1Q)
 have hB2:Comp qIn (N*(N*(1+B))) (N*(N*(Yc B+Xf B)))
   (fun xyc=>Vt (fun i m =>
    if k.1 < i.1 then
     Wj (Vm (fun idx=>xyc (Fin.castAdd (N*(1+B)) (Fin.natAdd (Wg N B) (Fin.natAdd (N*(N*(1+B))) idx)))) i m)
      (Ve B P hPB (Vl (fun t=>xyc (Fin.natAdd mIn t)) i)
       (Vm (fun idx=>xyc (Fin.castAdd (N*(1+B)) (Fin.natAdd (Wg N B) (Fin.natAdd (N*(N*(1+B))) idx)))) k m))
    else Vm (fun idx=>xyc (Fin.castAdd (N*(1+B)) (Fin.natAdd (Wg N B) (Fin.natAdd (N*(N*(1+B))) idx)))) i m)):=by
  refine Comp.u1 (fun i m=>?_)
  by_cases hcond:k.1 < i.1
  ·
   simp only [hcond,↓reduceIte]
   exact Comp.mono (by omega) (Comp.w6 (Comp.v9 i m hB1Q)
    (Comp.v3 hPB (Comp.x8 i hcQ) (Comp.v9 k m hB1Q)))
  ·
   simp only [hcond,↓reduceIte];exact Comp.mono (by omega) (Comp.v9 i m hB1Q)
 have hpackNext:=Comp.pair (Comp.pair (Comp.pair hnewFail hnewV) hS2) hB2
 have hmux:=Comp.x6' hfailQ hstQ hpackNext
 have hstage2:=Comp.comp (Comp.pair (Comp.id mIn) hcVec) hmux
 have hfull:=Comp.comp (Comp.pair (Comp.id (Wg N B)) hsb1) hstage2
 refine Comp.ext (fun st idx=>?_) (Comp.mono ?_ hfull)
 ·
  dsimp only [Xo,W9]
  simp only [Fin.append_left,Fin.append_right,Vz]
  have hpack_v:∀ (b:Bool) (u v:Fin (N*(1+B))->Bool),
    Vq (if b then Vl u else Vl v)=(if b then u else v):=by
   intro b u v; cases b<;>simp [V8]
  have hpack_b:∀ (f:Fin N->Fin N->Fin (1+B)->Bool) (i:Fin N),
    Vq (f i)=Vl (Vt f) i:=by
   intro f i; unfold Vt; rw [Vz]
  have hpack_b':∀ (x:Fin (N*(N*(1+B)))->Bool) (i:Fin N),
    Vq (Vm x i)=Vl x i:=by
   intro x i; unfold Vm; exact V8 _
  simp only [hpack_b',hpack_v]
 ·
  zify
  unfold Y8 Xf Yc Q0
  push_cast
  have hN:(0:ℤ)<=N:=Nat.cast_nonneg N
  have hB:(0:ℤ)<=B:=Nat.cast_nonneg B
  nlinarith [sq_nonneg ((N:ℤ)+1),sq_nonneg ((B:ℤ)+1),
   mul_nonneg hN hB,mul_nonneg (sq_nonneg (N:ℤ)) (sq_nonneg (B:ℤ)),
   mul_nonneg (pow_nonneg hN 3) hB,mul_nonneg hN (pow_nonneg hB 3),
   mul_nonneg (sq_nonneg (N:ℤ)) (pow_nonneg hB 3),
   mul_nonneg (pow_nonneg hN 3) (pow_nonneg hB 3)]
lemma z2 (N B P:ℕ) (hPB:P<=B) (lam0 thresh:Fin (1+B)->Bool) :
  Comp (tri N*(1+B)) (Wg N B) (2000*(N+1)^4*(B+1)^3+20*(N+1)^2*(B+1)+20)
   (fun zPack=>Qg N B P hPB lam0 thresh (Vl zPack)):=by
 let nIn:=tri N*(1+B)
 have hS0:Comp nIn (N*(N*(1+B))) (N*(N*2))
   (fun zPack=>Vt (fun i j:Fin N =>
    if h:i=j then Wj lam0 (Wa B P)
    else W6 (Vl zPack ⟨pairIdx i.1 j.1,by
     rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
     · exact Vi hlt j.2
     · rw [Vs]; exact Vi hgt i.2⟩))):=by
  refine Comp.u1 (fun i j=>?_)
  by_cases h:i=j
  ·
   simp only [h,↓reduceDIte]
   exact Comp.const nIn (1+B) (Wj lam0 (Wa B P))
  ·
   simp only [h,↓reduceDIte]
   exact Comp.mono (by omega) (Comp.w7 (Comp.x8 _ (Comp.id nIn)))
 have hB0:Comp nIn (N*(N*(1+B))) 2
   (fun _=>Vt (fun i j:Fin N=>if i=j then Wa B P else Vv B)) :=
  Comp.const nIn _ _
 have hf0:Comp nIn 1 2 (fun _ _=>false):=Comp.const nIn 1 (fun _=>false)
 have hv0:Comp nIn (N*(1+B)) 2 (fun _=>Vq (fun _:Fin N=>Vv B)) :=
  Comp.const nIn _ _
 have hinit:=Comp.pair (Comp.pair (Comp.pair hf0 hv0) hS0) hB0
 have hiter:Comp (Wg N B) (Wg N B) (N*(2000*(N+1)^3*(B+1)^3))
   (V2 N (Xo N B P hPB thresh)) :=
  Comp.y8 N (Xo N B P hPB thresh) (Kz N B P hPB thresh)
 have hfull:=Comp.comp hinit hiter
 refine Comp.ext (fun zPack idx=>rfl) (Comp.mono ?_ hfull)
 zify
 have hN:(0:ℤ)<=N:=Nat.cast_nonneg N
 have hB:(0:ℤ)<=B:=Nat.cast_nonneg B
 have h1:(N:ℤ)*(2000*((N:ℤ)+1)^3*((B:ℤ)+1)^3)<=2000*((N:ℤ)+1)^4*((B:ℤ)+1)^3:=by
  have hpow:(0:ℤ)<=((N:ℤ)+1)^3*((B:ℤ)+1)^3 :=
   mul_nonneg (pow_nonneg (by linarith) 3) (pow_nonneg (by linarith) 3)
  have hfact:2000*((N:ℤ)+1)^4*((B:ℤ)+1)^3 - (N:ℤ)*(2000*((N:ℤ)+1)^3*((B:ℤ)+1)^3) =
    2000*(((N:ℤ)+1)^3*((B:ℤ)+1)^3):=by ring
  linarith
 nlinarith [sq_nonneg (N:ℤ),sq_nonneg ((N:ℤ)+1),mul_nonneg (sq_nonneg ((N:ℤ)+1)) hB]
noncomputable def Zn (N:ℕ) (lam0:ℝ) (z:Fin (tri N)->ℝ) (i j:Fin N):ℝ :=
 if h:i=j then lam0 - 1
 else -z ⟨pairIdx i.1 j.1,by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
  · exact Vi hlt j.2
  · rw [Vs]; exact Vi hgt i.2⟩
lemma y3 (N:ℕ) (lam0:ℝ) (z:Fin (tri N)->ℝ):Xa (Zn N lam0 z):=by
 intro i j;unfold Zn
 by_cases h:i=j
 · subst h; simp
 ·
  have h':j≠i:=Ne.symm h;simp only [h,h',↓reduceDIte];congr 2; exact Fin.ext (Vs i.1 j.1)
lemma Yy (N:ℕ) (lam0:ℝ) (z:Fin (tri N)->ℝ) (v:Fin N->ℝ) :
  Vb (Zn N lam0 z) v =
   (lam0 - 1)*(∑ i:Fin N,(v i)^2) -
   ∑ e:Fin (tri N),(2*v (Vo N e).1*v (Vo N e).2)*z e:=by
 unfold Vb
 have hsplit:∀ i:Fin N,∑ j:Fin N,v i*Zn N lam0 z i j*v j =
   (lam0 - 1)*(v i)^2 +
   ∑ j:Fin N,if h:i=j then (0:ℝ) else
    -(v i*v j*z ⟨pairIdx i.1 j.1,by
     rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
     · exact Vi hlt j.2
     · rw [Vs]; exact Vi hgt i.2⟩):=by
  intro i
  have hdiag:(lam0 - 1)*(v i)^2=∑ j:Fin N,if i=j then (lam0 - 1)*(v i)^2 else 0:=by
   simp
  rw [hdiag,← sum_add_distrib]
  refine sum_congr rfl (fun j _=>?_)
  by_cases h:i=j
  · subst h; simp [Zn]; ring
  · simp only [h,↓reduceIte,↓reduceDIte,Zn,zero_add]; ring
 simp only [hsplit,sum_add_distrib,← mul_sum]
 have hoff:(∑ i:Fin N,∑ j:Fin N,if h:i=j then (0:ℝ) else
   -(v i*v j*z ⟨pairIdx i.1 j.1,by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
    · exact Vi hlt j.2
    · rw [Vs]; exact Vi hgt i.2⟩)) =
   -(∑ e:Fin (tri N),(2*v (Vo N e).1*v (Vo N e).2)*z e):=by
  have hlt_gt:∀ i:Fin N,(∑ j:Fin N,if h:i=j then (0:ℝ) else
    -(v i*v j*z ⟨pairIdx i.1 j.1,by
     rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
     · exact Vi hlt j.2
     · rw [Vs]; exact Vi hgt i.2⟩)) =
    (∑ j:Fin N,if h:i < j then -(v i*v j*z ⟨pairIdx i.1 j.1,Vi h j.2⟩) else 0) +
    (∑ j:Fin N,if h:j < i then -(v i*v j*z ⟨pairIdx j.1 i.1,Vi h i.2⟩) else 0):=by
   intro i;rw [← sum_add_distrib];refine sum_congr rfl (fun j _=>?_)
   by_cases hij:i=j
   · subst hij; simp
   ·
    rcases lt_or_gt_of_ne hij with hlt | hgt
    ·
     have hnot:¬ j < i:=not_lt.mpr hlt.le;simp only [hij,hlt,hnot,↓reduceDIte,add_zero]
    ·
     have hnot:¬ i < j:=not_lt.mpr hgt.le;simp only [hij,hgt,hnot,↓reduceDIte,zero_add]
     have he:(⟨pairIdx i.1 j.1,by rw [Vs]; exact Vi hgt i.2⟩:Fin (tri N)) =
       ⟨pairIdx j.1 i.1,Vi hgt i.2⟩:=Fin.ext (Vs i.1 j.1)
     rw [he]
  simp only [hlt_gt,sum_add_distrib]
  have hsym_half:(∑ i:Fin N,∑ j:Fin N,if h:j < i then -(v i*v j*z ⟨pairIdx j.1 i.1,Vi h i.2⟩) else 0) =
    ∑ i:Fin N,∑ j:Fin N,if h:i < j then -(v i*v j*z ⟨pairIdx i.1 j.1,Vi h j.2⟩) else 0:=by
   rw [sum_comm];refine sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>?_))
   split_ifs<;>ring
  rw [hsym_half]
  have hbij:(∑ i:Fin N,∑ j:Fin N,if h:i < j then v i*v j*z ⟨pairIdx i.1 j.1,Vi h j.2⟩ else 0) =
    ∑ e:Fin (tri N),v (Vo N e).1*v (Vo N e).2*z e:=by
   rw [← Fintype.sum_prod_type']
   rw [← sum_filter_of_ne (p:=fun p:Fin N × Fin N=>p.1 < p.2)
    (fun p _ hne=>by by_contra hnot; exact hne (dif_neg hnot))]
   symm
   refine sum_bij (fun e _=>Vo N e) ?_ ?_ ?_ ?_
   ·
    intro e _;exact mem_filter.mpr ⟨mem_univ _,Y5 N e⟩
   ·
    intro e₁ _ e₂ _ heq;apply Fin.ext;rw [← Xn N e₁,← Xn N e₂,heq]
   ·
    intro p hp;have hlt:p.1 < p.2:=(mem_filter.mp hp).2;refine ⟨⟨pairIdx p.1.1 p.2.1,Vi hlt p.2.2⟩,mem_univ _,?_⟩;exact X6 hlt
   ·
    intro e _;have hlt:=Y5 N e;rw [dif_pos hlt];congr 2; exact Fin.ext (Xn N e).symm
  have hneg_sum:(∑ i:Fin N,∑ j:Fin N,if h:i < j then -(v i*v j*z ⟨pairIdx i.1 j.1,Vi h j.2⟩) else 0) =
    -(∑ i:Fin N,∑ j:Fin N,if h:i < j then v i*v j*z ⟨pairIdx i.1 j.1,Vi h j.2⟩ else 0):=by
   simp only [← sum_neg_distrib];refine sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>?_))
   split_ifs<;>ring
  rw [hneg_sum,hbij]
  have h2:∑ e:Fin (tri N),(2*v (Vo N e).1*v (Vo N e).2)*z e =
    2*∑ e:Fin (tri N),v (Vo N e).1*v (Vo N e).2*z e:=by
   rw [mul_sum]; exact sum_congr rfl (fun e _=>by ring)
  rw [h2]; ring
 linarith
noncomputable def Vd {N B:ℕ} (P:ℕ) (A:Fin N->Fin N->ℝ)
  (Bmat:Fin N->Fin N->Fin (1+B)->Bool) (i j:Fin N):ℝ :=
 ∑ a:Fin N,∑ b:Fin N,Va P (Bmat i a)*A a b*Va P (Bmat j b)
lemma Zo {N B:ℕ} (P:ℕ) {A:Fin N->Fin N->ℝ} (hSym:Xa A)
  (Bmat:Fin N->Fin N->Fin (1+B)->Bool) (i j:Fin N) :
  Vd P A Bmat i j=Vd P A Bmat j i:=by
 unfold Vd
 rw [sum_comm]
 exact sum_congr rfl (fun a _=>sum_congr rfl (fun b _=>by rw [hSym b a]; ring))
lemma K0 {N:ℕ} (M:Fin N->Fin N->ℝ) (π:Equiv.Perm (Fin N))
  (hUnit:∀ r:Fin N,M r (π r)=1)
  (hTri:∀ r s:Fin N,r < s->M r (π s)=0) :
  ∀ w:Fin N->ℝ,∃ u:Fin N->ℝ,∀ a:Fin N,∑ r:Fin N,M r a*u r=w a:=by
 intro w
 have hsolve:∀ (k:ℕ) (hk:k<=N),∃ u:Fin k->ℝ,
   ∀ i:Fin k,∑ j:Fin k,M ⟨N - 1 - j.1,by omega⟩ (π ⟨N - 1 - i.1,by omega⟩)*u j =
    w (π ⟨N - 1 - i.1,by omega⟩):=by
  intro k
  induction k with
  | zero=>intro _; exact ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
  | succ k ih =>
   intro hk;obtain ⟨uprev,huprev⟩:=ih (Nat.le_of_succ_le hk)
   set idx:Fin N:=⟨N - 1 - k,by omega⟩
   set uk:=w (π idx) - ∑ j:Fin k,M ⟨N - 1 - j.1,by omega⟩ (π idx)*uprev j
   refine ⟨Fin.snoc uprev uk,fun i=>?_⟩;rw [Fin.sum_univ_castSucc];refine Fin.lastCases ?_ (fun i'=>?_) i
   ·
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.val_last];change (∑ x:Fin k,M ⟨N - 1 - x.1,_⟩ (π idx)*uprev x)+M idx (π idx)*uk=w (π idx);rw [hUnit idx,one_mul]; simp only [uk]; ring
   ·
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc]
    have hzero:M idx (π ⟨N - 1 - i'.1,by omega⟩)=0 :=
     hTri idx ⟨N - 1 - i'.1,by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    change (∑ x:Fin k,M ⟨N - 1 - x.1,_⟩ (π ⟨N - 1 - i'.1,_⟩)*uprev x) +
      M idx (π ⟨N - 1 - i'.1,_⟩)*uk=w (π ⟨N - 1 - i'.1,_⟩)
    rw [hzero,zero_mul,add_zero];exact huprev i'
 obtain ⟨urev,hurev⟩:=hsolve N le_rfl
 let u:Fin N->ℝ:=fun r=>urev ⟨N - 1 - r.1,by omega⟩
 refine ⟨u,fun a=>?_⟩
 let s:Fin N:=π.symm a
 have ha:π s=a:=Equiv.apply_symm_apply π a
 rw [← ha]
 let e:Equiv.Perm (Fin N) :=
  {
   toFun:=fun j=>⟨N - 1 - j.1,by omega⟩
   invFun:=fun j=>⟨N - 1 - j.1,by omega⟩
   left_inv:=fun j=>Fin.ext (by change N - 1 - (N - 1 - j.1)=j.1; omega)
   right_inv:=fun j=>Fin.ext (by change N - 1 - (N - 1 - j.1)=j.1; omega) }
 rw [← Equiv.sum_comp e (fun r=>M r (π s)*u r)]
 have hs:=hurev (e s)
 have hes:(⟨N - 1 - (e s).1,by omega⟩:Fin N)=s :=
  Fin.ext (by change N - 1 - (N - 1 - s.1)=s.1; omega)
 have hsum_eq:∑ j:Fin N,M (e j) (π s)*u (e j) =
   ∑ j:Fin N,M ⟨N - 1 - j.1,by omega⟩ (π ⟨N - 1 - (e s).1,by omega⟩)*urev j:=by
  refine sum_congr rfl (fun j _=>?_)
  have h1:u (e j)=urev j:=by
   simp only [u,e]; congr 1; exact Fin.ext (by change N - 1 - (N - 1 - j.1)=j.1; omega)
  rw [h1,hes]; rfl
 rw [hsum_eq,hs,hes]
lemma Jj {B P:ℕ} (a:Fin (1+B)->Bool) :
  (if Vu a then -(1:ℝ) else 1)*Va P a=|Va P a|:=by
 have h2P:(0:ℝ) < (2:ℝ)^P:=pow_pos (by norm_num) P
 unfold Va Vh
 cases hs:Vu a<;>simp [abs_div,abs_of_pos h2P]<;>ring
set_option maxHeartbeats 1200000 in
lemma K1 {N B P:ℕ} (hN:3<=N) (hPB:P < B)
  (lam0 thresh:Fin (1+B)->Bool) (z:Fin (tri N)->Fin (1+B)->Bool)
  (hlam_lo:(1:ℝ)<=Va P lam0)
  (hlam_hi:Va P lam0<=(N:ℝ)+1)
  (hthr_pos:0 < Va P thresh)
  (hz_bd:∀ e:Fin (tri N),|Va P (z e)|<=(N:ℝ)+2)
  (hOverflow:(3:ℝ)^(N+1)*(2*(N:ℝ)+4)+2 < (2:ℝ)^(B - P))
  (hPrec:(5:ℝ)^N*(32*(N:ℝ)^3*(3:ℝ)^(2*N)*(2*(N:ℝ)+4)*(1/2:ℝ)^P) <=
   Va P thresh/(16*(N:ℝ))) :
  let out:=Qg N B P hPB.le lam0 thresh z
  let A:=Zn N (Va P lam0) (fun e=>Va P (z e))
  (We out=false->Yj A) ∧
  (We out=true ->
   (1<=∑ m:Fin N,(Va P (Qr out m))^2) ∧
   (∀ m:Fin N,|Va P (Qr out m)|<=2*(3:ℝ)^N) ∧
   (Vb A (fun m=>Va P (Qr out m))<=2*Va P thresh)):=by
 set ε:ℝ:=(1/2:ℝ)^P
 have hε_pos:0 < ε:=pow_pos (by norm_num) P
 have hε_le1:ε<=1:=pow_le_one₀ (by norm_num) (by norm_num)
 set A:=Zn N (Va P lam0) (fun e=>Va P (z e))
 have hAsym:Xa A:=y3 N _ _
 have hA_bd:∀ a b:Fin N,|A a b|<=2*(N:ℝ)+4:=by
  intro a b; unfold A Zn; split_ifs with h
  · rw [abs_le]; constructor<;>linarith
  · rw [abs_neg]; exact (hz_bd _).trans (by linarith)
 set Merr:ℝ:=32*(N:ℝ)^3*(3:ℝ)^(2*N)*(2*(N:ℝ)+4)*ε
 have hMerr_nn:0<=Merr:=by positivity
 let η:ℕ->ℝ:=fun k=>((5:ℝ)^k - 1)*Merr
 have hη_nn:∀ k,0<=η k:=fun k =>
  mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hMerr_nn
 have hη_le:∀ k ≤ N,η k<=Va P thresh/(16*(N:ℝ)):=by
  intro k hk
  have h1:(5:ℝ)^k - 1<=(5:ℝ)^N:=by
   have:(5:ℝ)^k<=(5:ℝ)^N:=pow_le_pow_right₀ (by norm_num) hk
   linarith
  exact (mul_le_mul_of_nonneg_right h1 hMerr_nn).trans hPrec
 have hη_step:∀ k,5*η k+Merr<=η (k+1):=by
  intro k; simp only [η,pow_succ];nlinarith only [hMerr_nn]
 have hN_pos:(0:ℝ) < (N:ℝ):=by exact_mod_cast (by omega:0 < N)
 have h3pow_le:∀ k ≤ N,(3:ℝ)^k<=(3:ℝ)^N:=fun k hk=>pow_le_pow_right₀ (by norm_num) hk
 have hInv:∀ (t:ℕ) (ht:t<=N),
   let st:=V2 t (fun k:Fin t=>Xo N B P hPB.le thresh ⟨k.1,lt_of_lt_of_le k.2 ht⟩)
    (W9 false (fun _=>Vv B)
     (fun i j:Fin N =>
      if h:i=j then Wj lam0 (Wa B P)
      else W6 (z ⟨pairIdx i.1 j.1,by
       rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
       · exact Vi hlt j.2
       · rw [Vs]; exact Vi hgt i.2⟩))
     (fun i j:Fin N=>if i=j then Wa B P else Vv B))
   (We st=true ->
    (1<=∑ m:Fin N,(Va P (Qr st m))^2) ∧
    (∀ m:Fin N,|Va P (Qr st m)|<=2*(3:ℝ)^N) ∧
    (Vb A (fun m=>Va P (Qr st m))<=2*Va P thresh)) ∧
   (We st=false ->
    ∃ π:Equiv.Perm (Fin N),
     (∀ r:Fin N,Va P (X2 st r (π r))=1) ∧
     (∀ r s:Fin N,r < s->Va P (X2 st r (π s))=0) ∧
     (∀ r s:Fin N,t<=r.1->t<=s.1->r≠s->Va P (X2 st r (π s))=0) ∧
     (∀ r m:Fin N,|Va P (X2 st r m)|<=(3:ℝ)^t) ∧
     (∀ i j:Fin N,|Va P (Zd st i j)|<=(3:ℝ)^t*(2*(N:ℝ)+4)) ∧
     (∀ i:Fin N,i.1 < t->Va P thresh<=Va P (Zd st i i)) ∧
     (∀ i j:Fin N,t<=i.1->t<=j.1->|Va P (Zd st i j) - Vd P A (X2 st) i j|<=η t) ∧
     (∀ i:Fin N,i.1 < t->|Va P (Zd st i i) - Vd P A (X2 st) i i|<=η t) ∧
     (∀ i j:Fin N,min i.1 j.1 < t->i≠j->|Vd P A (X2 st) i j|<=η t)):=by
  intro t
  induction t with
  | zero =>
   intro _;dsimp only [V2]
   set st0:=W9 false (fun _=>Vv B)
    (fun i j:Fin N =>
     if h:i=j then Wj lam0 (Wa B P)
     else W6 (z ⟨pairIdx i.1 j.1,by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
      · exact Vi hlt j.2
      · rw [Vs]; exact Vi hgt i.2⟩))
    (fun i j:Fin N=>if i=j then Wa B P else Vv B)
   obtain ⟨hf,hv,hS,hB⟩:=Z9 false (fun _=>Vv B)
    (fun i j:Fin N =>
     if h:i=j then Wj lam0 (Wa B P)
     else W6 (z ⟨pairIdx i.1 j.1,by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
      · exact Vi hlt j.2
      · rw [Vs]; exact Vi hgt i.2⟩))
    (fun i j:Fin N=>if i=j then Wa B P else Vv B)
   change (We st0=true->_)∧(We st0=false->_)
   refine ⟨fun h=>by { rw [show We st0=false from hf] at h; cases h },fun _=>?_⟩
   refine ⟨1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   · intro r; rw [show X2 st0=_ from hB]; simp [Vw hPB]
   · intro r s hrs; rw [show X2 st0=_ from hB]; simp [ne_of_lt hrs,V1]
   · intro r s _ _ hne; rw [show X2 st0=_ from hB]; simp [hne,V1]
   ·
    intro r m; rw [show X2 st0=_ from hB]; simp only [pow_zero]; split_ifs
    · rw [Vw hPB]; norm_num
    · rw [V1]; norm_num
   ·
    intro i j; rw [show Zd st0=_ from hS]; simp only [pow_zero,one_mul]
    split_ifs with h
    ·
     have hfit:|Va P lam0|+|Va P (Wa B P)| < (2:ℝ)^(B - P):=by
      rw [Vw hPB,abs_one,abs_of_pos (by linarith:0 < Va P lam0)];have h3p:(1:ℝ)<=(3:ℝ)^(N+1):=one_le_pow₀ (by norm_num);nlinarith only [h3p,hlam_hi,hN_pos,hOverflow]
     rw [Wd hPB.le _ _ hfit,Vw hPB,abs_le];constructor<;>linarith
    · rw [Wt,abs_neg]; exact (hz_bd _).trans (by linarith)
   · intro i hi; omega
   ·
    intro i j _ _
    have hSeq:Va P (Zd st0 i j)=A i j:=by
     rw [show Zd st0=_ from hS];dsimp only;unfold A Zn; split_ifs with h
     ·
      have hfit:|Va P lam0|+|Va P (Wa B P)| < (2:ℝ)^(B - P):=by
       rw [Vw hPB,abs_one,abs_of_pos (by linarith:0 < Va P lam0)];have h3p:(1:ℝ)<=(3:ℝ)^(N+1):=one_le_pow₀ (by norm_num);nlinarith only [hlam_hi,h3p,hN_pos,hOverflow]
      rw [Wd hPB.le _ _ hfit,Vw hPB]
     · rw [Wt]
    have hQeq:Vd P A (X2 st0) i j=A i j:=by
     unfold Vd; rw [show X2 st0=_ from hB];rw [sum_eq_single i]
     ·
      rw [sum_eq_single j]
      · simp [Vw hPB]
      · intro b _ hb; simp [Ne.symm hb,V1]
      · intro h; exact absurd (mem_univ _) h
     ·
      intro a _ ha
      exact sum_eq_zero (fun b _=>by simp [Ne.symm ha,V1])
     · intro h; exact absurd (mem_univ _) h
    rw [hSeq,hQeq,sub_self,abs_zero]; exact hη_nn 0
   · intro i hi; omega
   · intro i j hmin _; omega
  | succ t ih =>
   intro ht;have ht_le:t<=N:=Nat.le_of_succ_le ht;obtain ⟨ihT,ihF⟩:=ih ht_le
   set prev:=V2 t (fun k:Fin t=>Xo N B P hPB.le thresh ⟨k.1,lt_of_lt_of_le k.2 ht_le⟩)
    (W9 false (fun _=>Vv B)
     (fun i j:Fin N =>
      if h:i=j then Wj lam0 (Wa B P)
      else W6 (z ⟨pairIdx i.1 j.1,by
       rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
       · exact Vi hlt j.2
       · rw [Vs]; exact Vi hgt i.2⟩))
     (fun i j:Fin N=>if i=j then Wa B P else Vv B))
   set k:Fin N:=⟨t,ht⟩
   have hnext_eq:V2 (t+1) (fun k':Fin (t+1)=>Xo N B P hPB.le thresh ⟨k'.1,lt_of_lt_of_le k'.2 ht⟩)
     (W9 false (fun _=>Vv B)
      (fun i j:Fin N =>
       if h:i=j then Wj lam0 (Wa B P)
       else W6 (z ⟨pairIdx i.1 j.1,by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
        · exact Vi hlt j.2
        · rw [Vs]; exact Vi hgt i.2⟩))
      (fun i j:Fin N=>if i=j then Wa B P else Vv B)) =
     Xo N B P hPB.le thresh k prev:=rfl
   dsimp only;rw [hnext_eq]
   by_cases hpf:We prev=true
   ·
    have hstay:Xo N B P hPB.le thresh k prev=prev:=by
     unfold Xo; simp [hpf]
    rw [hstay]
    exact ⟨fun _=>ihT hpf,fun hf=>by rw [hpf] at hf; cases hf⟩
   ·
    have hpf':We prev=false:=Bool.eq_false_iff.mpr hpf;obtain ⟨π,hB_unit,hB_tri,hB_act,hB_bd,hS_bd,hS_done,hErr_act,hErr_diag,hErr_off⟩:=ihF hpf';obtain ⟨τ,hτ_fix,hS1_eq,hB1_eq,hS1_max⟩:=Jz (P:=P) k (Zd prev) (X2 prev)
    set sb1:=Yr N B k (Fin.append (Vt (Zd prev)) (Vt (X2 prev)))
    set S1:=Vm (fun idx=>sb1 (Fin.castAdd (N*(N*(1+B))) idx))
    set B1:=Vm (fun idx=>sb1 (Fin.natAdd (N*(N*(1+B))) idx))
    let π1:Equiv.Perm (Fin N):=π*τ
    have hτ_ge:∀ r:Fin N,t<=r.1->t<=(τ r).1:=by
     intro r hr
     by_contra hlt
     have hlt':(τ r).1 < k.1:=by change (τ r).1 < t; omega
     have hfix:=hτ_fix (τ r) hlt'
     have:r=τ r:=τ.injective hfix.symm
     rw [this] at hr; omega
    have hB1_unit:∀ r:Fin N,Va P (B1 r (π1 r))=1:=fun r=>by
     rw [hB1_eq]; exact hB_unit (τ r)
    have hB1_tri:∀ r s:Fin N,r < s->Va P (B1 r (π1 s))=0:=by
     intro r s hrs;rw [hB1_eq];change Va P (X2 prev (τ r) (π (τ s)))=0
     by_cases hr:r.1 < t
     ·
      have hτr:τ r=r:=hτ_fix r hr;rw [hτr]
      by_cases hs:s.1 < t
      · rw [hτ_fix s hs]; exact hB_tri r s hrs
      · exact hB_tri r (τ s) (Fin.mk_lt_mk.mpr (lt_of_lt_of_le hr (hτ_ge s (by omega))))
     · exact hB_act (τ r) (τ s) (hτ_ge r (by omega)) (hτ_ge s (by omega)) (fun h=>ne_of_lt hrs (τ.injective h))
    have hB1_act:∀ r s:Fin N,t<=r.1->t<=s.1->r≠s->Va P (B1 r (π1 s))=0:=by
     intro r s hr hs hne;rw [hB1_eq];exact hB_act (τ r) (τ s) (hτ_ge r hr) (hτ_ge s hs) (fun h=>hne (τ.injective h))
    have hB1_bd:∀ r m:Fin N,|Va P (B1 r m)|<=(3:ℝ)^t:=fun r m=>by
     rw [hB1_eq]; exact hB_bd (τ r) m
    have hS1_bd:∀ i j:Fin N,|Va P (S1 i j)|<=(3:ℝ)^t*(2*(N:ℝ)+4):=fun i j=>by
     rw [hS1_eq]; exact hS_bd (τ i) (τ j)
    have hQ1_eq:∀ i j:Fin N,Vd P A B1 i j=Vd P A (X2 prev) (τ i) (τ j):=by
     intro i j; unfold Vd; simp only [hB1_eq]
    have hErr1_act:∀ i j:Fin N,t<=i.1->t<=j.1->|Va P (S1 i j) - Vd P A B1 i j|<=η t:=by
     intro i j hi hj; rw [hS1_eq,hQ1_eq]; exact hErr_act (τ i) (τ j) (hτ_ge i hi) (hτ_ge j hj)
    have hErr1_diag:∀ i:Fin N,i.1 < t->|Va P (S1 i i) - Vd P A B1 i i|<=η t:=by
     intro i hi; rw [hS1_eq,hQ1_eq,hτ_fix i hi]; exact hErr_diag i hi
    have hErr1_off:∀ i j:Fin N,min i.1 j.1 < t->i≠j->|Vd P A B1 i j|<=η t:=by
     intro i j hmin hne;rw [hQ1_eq]
     have hmin':min (τ i).1 (τ j).1 < t:=by
      rcases Nat.lt_or_ge i.1 t with hi | hi
      · rw [hτ_fix i hi]; exact lt_of_le_of_lt (min_le_left _ _) hi
      ·
       have hj:j.1 < t:=by omega
       rw [hτ_fix j hj]; exact lt_of_le_of_lt (min_le_right _ _) hj
     exact hErr_off (τ i) (τ j) hmin' (fun h=>hne (τ.injective h))
    have hS1_done:∀ i:Fin N,i.1 < t->Va P thresh<=Va P (S1 i i):=by
     intro i hi; rw [hS1_eq,hτ_fix i hi]; exact hS_done i hi
    set pDiag:Fin N->Bool:=fun i=>decide (k.1<=i.1) && !(Xp thresh (S1 i i))
    set diagFail:=Xg pDiag
    set vDiag:Fin N->Fin (1+B)->Bool :=
     Vl (Wy (Vq (fun _:Fin N=>Vv B)) pDiag (fun i=>Vq (B1 i)))
    set pOff:Fin N->Bool:=fun j=>decide (k.1 < j.1) && !(Xp (Qo (S1 j k)) (S1 k k))
    set offFail:=Xg pOff
    set vOff:Fin N->Fin (1+B)->Bool :=
     Vl (Wy (Vq (fun _:Fin N=>Vv B)) pOff
      (fun j=>Vq (fun m=>if Vu (S1 j k) then Xj (B1 k m) (B1 j m) else Wj (B1 k m) (B1 j m))))
    set c:Fin N->Fin (1+B)->Bool:=fun i =>
     if k.1 < i.1 then Wc B P hPB.le (S1 i k) (S1 k k) else Vv B
    set S2:Fin N->Fin N->Fin (1+B)->Bool:=fun i j =>
     if k.1 < i.1∧k.1 < j.1 then Wj (S1 i j) (Ve B P hPB.le (c i) (S1 k j)) else S1 i j
    set B2:Fin N->Fin N->Fin (1+B)->Bool:=fun i m =>
     if k.1 < i.1 then Wj (B1 i m) (Ve B P hPB.le (c i) (B1 k m)) else B1 i m
    have hstep_pack:Xo N B P hPB.le thresh k prev =
      W9 (diagFail || offFail) (if diagFail then vDiag else vOff) S2 B2:=by
     dsimp only [Xo];rw [if_neg hpf]
    rw [hstep_pack];obtain ⟨hF2,hV2,hS2_u,hB2_u⟩:=Z9 (diagFail || offFail) (if diagFail then vDiag else vOff) S2 B2;rw [hF2,hV2,hS2_u,hB2_u]
    have hηt_le:η t<=Va P thresh/16:=by
     have h1:=hη_le t ht_le
     have hN1:(1:ℝ)<=(N:ℝ):=by exact_mod_cast (by omega:1<=N)
     have hdiv:Va P thresh/(16*(N:ℝ))<=Va P thresh/16:=by
      rw [div_le_div_iff₀ (by linarith only [hN_pos]) (by norm_num)];nlinarith only [hthr_pos,hN1]
     linarith
    constructor
    ·
     intro hnewFail
     by_cases hdf:diagFail=true
     ·
      rw [if_pos hdf];obtain ⟨i0,hi0,hsel⟩:=X4 (Vq (fun _:Fin N=>Vv B)) pDiag (fun i=>Vq (B1 i)) hdf
      have hv_eq:vDiag=B1 i0:=by
       funext m; simp only [vDiag,hsel,Vz]
      rw [hv_eq];simp only [pDiag,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hi0;have hki0:t<=i0.1:=hi0.1
      have hSlt:Va P (S1 i0 i0) < Va P thresh:=by
       have h:=hi0.2; rwa [Xi P,decide_eq_false_iff_not,not_le] at h
      refine ⟨?_,?_,?_⟩
      ·
       have hsingle:(Va P (B1 i0 (π1 i0)))^2<=∑ m:Fin N,(Va P (B1 i0 m))^2 :=
        single_le_sum (f:=fun m:Fin N=>(Va P (B1 i0 m))^2)
         (fun m _=>sq_nonneg _) (mem_univ (π1 i0))
       rw [hB1_unit i0] at hsingle; linarith
      · intro m; exact (hB1_bd i0 m).trans (by nlinarith only [h3pow_le t ht_le,pow_nonneg (by norm_num:(0:ℝ)<=3) N])
      ·
       have hq:Vb A (fun m=>Va P (B1 i0 m))=Vd P A B1 i0 i0:=rfl;rw [hq];have herr:=hErr1_act i0 i0 hki0 hki0;rw [abs_le] at herr;linarith
     ·
      have hdf':diagFail=false:=Bool.eq_false_iff.mpr hdf
      have hof:offFail=true:=by
       simp only [hdf',Bool.false_or] at hnewFail; exact hnewFail
      rw [if_neg hdf]
      obtain ⟨j0,hj0,hsel⟩:=X4 (Vq (fun _:Fin N=>Vv B)) pOff
       (fun j=>Vq (fun m=>if Vu (S1 j k) then Xj (B1 k m) (B1 j m) else Wj (B1 k m) (B1 j m))) hof
      simp only [pOff,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hj0;have hkj0:t < j0.1:=hj0.1
      have hSabs_gt:Va P (S1 k k) < |Va P (S1 j0 k)|:=by
       have h:=hj0.2; rwa [Xi P,Ja,decide_eq_false_iff_not,not_le] at h
      set σ:ℝ:=if Vu (S1 j0 k) then -1 else 1
      have hσ2:σ*σ=1:=by simp only [σ]; split_ifs<;>norm_num
      have hσS:σ*Va P (S1 j0 k)=|Va P (S1 j0 k)|:=Jj _
      have hv_real:∀ m:Fin N,Va P (vOff m) =
        Va P (B1 k m) - σ*Va P (B1 j0 m):=by
       intro m
       have hv_m:vOff m=if Vu (S1 j0 k) then Xj (B1 k m) (B1 j0 m) else Wj (B1 k m) (B1 j0 m):=by
        simp only [vOff,hsel,Vz]
       rw [hv_m]
       have hfit:|Va P (B1 k m)|+|Va P (B1 j0 m)| < (2:ℝ)^(B - P):=by
        have h1:=hB1_bd k m; have h2:=hB1_bd j0 m;have h3:(3:ℝ)^t<=(3:ℝ)^(N+1):=pow_le_pow_right₀ (by norm_num) (by omega);nlinarith only [h1,h2,h3,hN_pos,hOverflow,pow_nonneg (by norm_num:(0:ℝ)<=3) (N+1)]
       simp only [σ]
       split_ifs
       · rw [Xl hPB.le _ _ hfit]; ring
       · rw [Wd hPB.le _ _ hfit]; ring
      refine ⟨?_,?_,?_⟩
      ·
       have hsingle:(Va P (vOff (π1 j0)))^2<=∑ m:Fin N,(Va P (vOff m))^2 :=
        single_le_sum (f:=fun m:Fin N=>(Va P (vOff m))^2)
         (fun m _=>sq_nonneg _) (mem_univ (π1 j0))
       rw [hv_real (π1 j0),hB1_tri k j0 (Fin.mk_lt_mk.mpr hkj0),hB1_unit j0] at hsingle
       have:(0 - σ*1)^2=1:=by nlinarith only [hσ2]
       linarith
      ·
       intro m; rw [hv_real m];have h1:=hB1_bd k m; have h2:=hB1_bd j0 m;have h3:=h3pow_le t ht_le
       have hσa:|σ|=1:=by simp only [σ]; split_ifs<;>norm_num
       calc
        |Va P (B1 k m) - σ*Va P (B1 j0 m)|
        _<=|Va P (B1 k m)|+|σ*Va P (B1 j0 m)|:=abs_sub _ _
        _=|Va P (B1 k m)|+|σ| * |Va P (B1 j0 m)|:=by rw [abs_mul]
        _<=2*(3:ℝ)^N:=by rw [hσa,one_mul]; linarith
      ·
       have hq_exp:Vb A (fun m=>Va P (vOff m)) =
         Vd P A B1 k k+Vd P A B1 j0 j0 - 2*σ*Vd P A B1 j0 k:=by
        have hsym_kj:Vd P A B1 k j0=Vd P A B1 j0 k:=Zo P hAsym B1 k j0;unfold Vb Vd at hsym_kj ⊢;simp only [hv_real]
        have hexp:∑ a:Fin N,∑ b:Fin N,(Va P (B1 k a) - σ*Va P (B1 j0 a))*A a b *
          (Va P (B1 k b) - σ*Va P (B1 j0 b)) =
          (∑ a,∑ b,Va P (B1 k a)*A a b*Va P (B1 k b)) +
          σ^2*(∑ a,∑ b,Va P (B1 j0 a)*A a b*Va P (B1 j0 b)) -
          σ*(∑ a,∑ b,Va P (B1 k a)*A a b*Va P (B1 j0 b)) -
          σ*(∑ a,∑ b,Va P (B1 j0 a)*A a b*Va P (B1 k b)):=by
         simp only [mul_sum];rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib];refine sum_congr rfl (fun a _=>?_);rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
         refine sum_congr rfl (fun b _=>by ring)
        rw [hexp,hsym_kj]
        have hσsq:σ^2=1:=by rw [sq]; exact hσ2
        rw [hσsq,one_mul]; ring
       rw [hq_exp];have hkk:=hErr1_act k k (le_refl t) (le_refl t);have hjj:=hErr1_act j0 j0 (by omega) (by omega);have hjk:=hErr1_act j0 k (by omega) (le_refl t);have hmax_jj:=hS1_max j0 (by omega);rw [abs_le] at hkk hjj hjk
       have hσjk:-2*σ*Vd P A B1 j0 k<=-2*|Va P (S1 j0 k)|+2*η t:=by
        have hdiff:abs (σ*Vd P A B1 j0 k - |Va P (S1 j0 k)|)<=η t:=by
         rw [← hσS,← mul_sub,abs_mul]
         have hσa:|σ|=1:=by simp only [σ]; split_ifs<;>norm_num
         rw [hσa,one_mul,abs_sub_comm];exact hErr1_act j0 k (by omega) (le_refl t)
        rw [abs_le] at hdiff; linarith
       linarith
    ·
     intro hnewFail;have hdf:diagFail=false:=(Bool.or_eq_false_iff.mp hnewFail).1;have hof:offFail=false:=(Bool.or_eq_false_iff.mp hnewFail).2
     have hdiag_ok:∀ i:Fin N,t<=i.1->Va P thresh<=Va P (S1 i i):=by
      intro i hi
      have hni:pDiag i=false:=by
       by_contra hne
       have ht':pDiag i=true:=Bool.eq_true_of_not_eq_false hne;have ha:diagFail=true:=(Y9 _).mpr ⟨i,ht'⟩;rw [hdf] at ha; cases ha
      simp only [pDiag,show k.1<=i.1 from hi,decide_true,Bool.true_and,Bool.not_eq_false'] at hni
      rwa [Xi P,decide_eq_true_eq] at hni
     have hoff_ok:∀ j:Fin N,t < j.1->|Va P (S1 j k)|<=Va P (S1 k k):=by
      intro j hj
      have hnj:pOff j=false:=by
       by_contra hne
       have ht':pOff j=true:=Bool.eq_true_of_not_eq_false hne;have ha:offFail=true:=(Y9 _).mpr ⟨j,ht'⟩;rw [hof] at ha; cases ha
      simp only [pOff,show k.1 < j.1 from hj,decide_true,Bool.true_and,Bool.not_eq_false'] at hnj
      rwa [Xi P,Ja,decide_eq_true_eq] at hnj
     have hSkk_ge:Va P thresh<=Va P (S1 k k):=hdiag_ok k (le_refl t);have hSkk_pos:0 < Va P (S1 k k):=lt_of_lt_of_le hthr_pos hSkk_ge
     have hc_bd:∀ i:Fin N,|Va P (c i)|<=1:=by
      intro i; simp only [c]; split_ifs with hki
      ·
       exact Z1 hPB (S1 i k) (S1 k k) hSkk_pos.ne'
        ((hoff_ok i hki).trans (le_abs_self _))
      · rw [V1,abs_zero]; norm_num
     have hc_err:∀ i:Fin N,t < i.1 ->
       |Va P (c i) - Va P (S1 i k)/Va P (S1 k k)|<=ε:=by
      intro i hki;simp only [c,show k.1 < i.1 from hki,↓reduceIte]
      have hdiv_lt:|Va P (S1 i k)|/|Va P (S1 k k)| < (2:ℝ)^(B - P):=by
       have hle1:|Va P (S1 i k)|/|Va P (S1 k k)|<=1:=by
        rw [div_le_one (abs_pos.mpr hSkk_pos.ne')];exact (hoff_ok i hki).trans (le_abs_self _)
       have h3p:(1:ℝ)<=(3:ℝ)^(N+1):=one_le_pow₀ (by norm_num);nlinarith only [hle1,h3p,hN_pos,hOverflow]
      exact Zc hPB.le (S1 i k) (S1 k k) hSkk_pos.ne' hdiv_lt
     have hB2_err:∀ i m:Fin N,t < i.1 ->
       |Va P (B2 i m) - (Va P (B1 i m) - Va P (c i)*Va P (B1 k m))|<=ε:=by
      intro i m hki;simp only [B2,show k.1 < i.1 from hki,↓reduceIte]
      have hmul_fit:|Va P (c i)| * |Va P (B1 k m)| < (2:ℝ)^(B - P):=by
       have h1:=hc_bd i; have h2:=hB1_bd k m;have h3:(3:ℝ)^t<=(3:ℝ)^(N+1):=pow_le_pow_right₀ (by norm_num) (by omega)
       have hprod_le:|Va P (c i)| * |Va P (B1 k m)|<=(3:ℝ)^t:=by
        calc
         |Va P (c i)| * |Va P (B1 k m)|
         _<=1*(3:ℝ)^t:=mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
         _=(3:ℝ)^t:=one_mul _
       nlinarith only [hprod_le,h3,hN_pos,hOverflow,pow_nonneg (by norm_num:(0:ℝ)<=3) (N+1)]
      have hmul_e:=V4 hPB.le (c i) (B1 k m) hmul_fit
      have hsub_fit:|Va P (B1 i m)|+|Va P (Ve B P hPB.le (c i) (B1 k m))| < (2:ℝ)^(B - P):=by
       have h1:=hB1_bd i m; have h2:=hB1_bd k m; have h3:=hc_bd i
       have h4:|Va P (Ve B P hPB.le (c i) (B1 k m))|<=(3:ℝ)^t+ε:=by
        rw [abs_le] at hmul_e
        have hp:|Va P (c i)*Va P (B1 k m)|<=(3:ℝ)^t:=by
         rw [abs_mul]; calc _<=1*(3:ℝ)^t:=mul_le_mul h3 h2 (abs_nonneg _) zero_le_one
          _=(3:ℝ)^t:=one_mul _
        rw [abs_le] at hp ⊢; constructor<;>linarith only [hmul_e.1,hmul_e.2,hp.1,hp.2]
       have h5:(3:ℝ)^t<=(3:ℝ)^N:=h3pow_le t ht_le
       have h6:(3:ℝ)^(N+1)=3*(3:ℝ)^N:=by rw [pow_succ]; ring
       nlinarith only [h1,h4,h5,h6,hε_le1,hN_pos,hOverflow,pow_nonneg (by norm_num:(0:ℝ)<=3) N]
      rw [Wd hPB.le _ _ hsub_fit]
      have:Va P (B1 i m) - Va P (Ve B P hPB.le (c i) (B1 k m)) -
        (Va P (B1 i m) - Va P (c i)*Va P (B1 k m)) =
        -(Va P (Ve B P hPB.le (c i) (B1 k m)) - Va P (c i)*Va P (B1 k m)):=by ring
      rw [this,abs_neg]; exact hmul_e
     have hS2_err:∀ i j:Fin N,t < i.1->t < j.1 ->
       |Va P (S2 i j) - (Va P (S1 i j) - Va P (c i)*Va P (S1 k j))|<=ε:=by
      intro i j hki hkj;simp only [S2,show k.1 < i.1∧k.1 < j.1 from ⟨hki,hkj⟩,and_self,↓reduceIte]
      have hmul_fit:|Va P (c i)| * |Va P (S1 k j)| < (2:ℝ)^(B - P):=by
       have h1:=hc_bd i; have h2:=hS1_bd k j;have h3:(3:ℝ)^t<=(3:ℝ)^(N+1):=pow_le_pow_right₀ (by norm_num) (by omega)
       have hprod_le:|Va P (c i)| * |Va P (S1 k j)|<=(3:ℝ)^t*(2*(N:ℝ)+4):=by
        calc
         _<=1*((3:ℝ)^t*(2*(N:ℝ)+4)):=mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
         _=_:=one_mul _
       nlinarith only [hprod_le,h3,hN_pos,hOverflow,pow_nonneg (by norm_num:(0:ℝ)<=3) (N+1)]
      have hmul_e:=V4 hPB.le (c i) (S1 k j) hmul_fit
      have hsub_fit:|Va P (S1 i j)|+|Va P (Ve B P hPB.le (c i) (S1 k j))| < (2:ℝ)^(B - P):=by
       have h1:=hS1_bd i j; have h2:=hS1_bd k j; have h3:=hc_bd i
       have h4:|Va P (Ve B P hPB.le (c i) (S1 k j))|<=(3:ℝ)^t*(2*(N:ℝ)+4)+ε:=by
        rw [abs_le] at hmul_e
        have hp:|Va P (c i)*Va P (S1 k j)|<=(3:ℝ)^t*(2*(N:ℝ)+4):=by
         rw [abs_mul]; calc _<=1*((3:ℝ)^t*(2*(N:ℝ)+4)):=mul_le_mul h3 h2 (abs_nonneg _) zero_le_one
          _=_:=one_mul _
        rw [abs_le] at hp ⊢; constructor<;>linarith only [hmul_e.1,hmul_e.2,hp.1,hp.2]
       have h5:(3:ℝ)^t<=(3:ℝ)^N:=h3pow_le t ht_le
       have h6:(3:ℝ)^(N+1)=3*(3:ℝ)^N:=by rw [pow_succ]; ring
       nlinarith only [h1,h4,h5,h6,hε_le1,hN_pos,hOverflow,pow_nonneg (by norm_num:(0:ℝ)<=3) N]
      rw [Wd hPB.le _ _ hsub_fit]
      have:Va P (S1 i j) - Va P (Ve B P hPB.le (c i) (S1 k j)) -
        (Va P (S1 i j) - Va P (c i)*Va P (S1 k j)) =
        -(Va P (Ve B P hPB.le (c i) (S1 k j)) - Va P (c i)*Va P (S1 k j)):=by ring
      rw [this,abs_neg]; exact hmul_e
     have hB2_col:∀ r s:Fin N,t < s.1->Va P (B2 r (π1 s))=Va P (B1 r (π1 s)):=by
      intro r s hs;simp only [B2]
      split_ifs with hkr
      ·
       have hk0:Va P (B1 k (π1 s))=0:=hB1_tri k s (Fin.mk_lt_mk.mpr hs)
       have hm0:Va P (Ve B P hPB.le (c r) (B1 k (π1 s)))=0 :=
        Z0 hPB.le _ _ hk0
       have hsub_fit:|Va P (B1 r (π1 s))|+|Va P (Ve B P hPB.le (c r) (B1 k (π1 s)))| < (2:ℝ)^(B - P):=by
        rw [hm0,abs_zero,add_zero];have h1:=hB1_bd r (π1 s);have h2:(3:ℝ)^t<=(3:ℝ)^(N+1):=pow_le_pow_right₀ (by norm_num) (by omega);nlinarith only [h1,h2,hN_pos,hOverflow,pow_nonneg (by norm_num:(0:ℝ)<=3) (N+1)]
       rw [Wd hPB.le _ _ hsub_fit,hm0,sub_zero]
      · rfl
     have hB2_bd:∀ r m:Fin N,|Va P (B2 r m)|<=(3:ℝ)^(t+1):=by
      intro r m
      by_cases hkr:t < r.1
      ·
       have he:=hB2_err r m hkr;rw [abs_le] at he;have h1:=hB1_bd r m; have h2:=hB1_bd k m; have h3:=hc_bd r
       have hp:|Va P (c r)*Va P (B1 k m)|<=(3:ℝ)^t:=by
        rw [abs_mul]; calc _<=1*(3:ℝ)^t:=mul_le_mul h3 h2 (abs_nonneg _) zero_le_one
         _=(3:ℝ)^t:=one_mul _
       rw [abs_le] at h1 hp ⊢;rw [pow_succ];have h3t:(1:ℝ)<=(3:ℝ)^t:=one_le_pow₀ (by norm_num);constructor<;>linarith
      ·
       have:B2 r m=B1 r m:=by simp only [B2]; exact if_neg (show ¬ k.1 < r.1 from hkr)
       rw [this]; exact (hB1_bd r m).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ t))
     have hS2_bd:∀ i j:Fin N,|Va P (S2 i j)|<=(3:ℝ)^(t+1)*(2*(N:ℝ)+4):=by
      intro i j
      by_cases hcond:t < i.1∧t < j.1
      ·
       have he:=hS2_err i j hcond.1 hcond.2;rw [abs_le] at he;have h1:=hS1_bd i j; have h2:=hS1_bd k j; have h3:=hc_bd i
       have hp:|Va P (c i)*Va P (S1 k j)|<=(3:ℝ)^t*(2*(N:ℝ)+4):=by
        rw [abs_mul]; calc _<=1*((3:ℝ)^t*(2*(N:ℝ)+4)):=mul_le_mul h3 h2 (abs_nonneg _) zero_le_one
         _=_:=one_mul _
       rw [abs_le] at h1 hp ⊢;rw [pow_succ];have h3t:(1:ℝ)<=(3:ℝ)^t:=one_le_pow₀ (by norm_num);constructor<;>nlinarith only [he.1,he.2,h1.1,h1.2,hp.1,hp.2,h3t,hε_le1,hN_pos]
      ·
       have:S2 i j=S1 i j:=by simp only [S2]; exact if_neg (show ¬ (k.1 < i.1∧k.1 < j.1) from hcond)
       rw [this];exact (hS1_bd i j).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ t)) (by linarith))
     have hQ2_diff:∀ i j:Fin N,
       let ui:Fin N->ℝ:=fun a=>if t < i.1 then Va P (B1 i a) - Va P (c i)*Va P (B1 k a) else Va P (B1 i a);let uj:Fin N->ℝ:=fun b=>if t < j.1 then Va P (B1 j b) - Va P (c j)*Va P (B1 k b) else Va P (B1 j b)
       |Vd P A B2 i j - ∑ a:Fin N,∑ b:Fin N,ui a*A a b*uj b| <=
        5*(N:ℝ)^2*(3:ℝ)^t*(2*(N:ℝ)+4)*ε:=by
      intro i j ui uj
      have hbi:∀ a:Fin N,|Va P (B2 i a) - ui a|<=ε:=by
       intro a; dsimp only [ui]; split_ifs with h
       · exact hB2_err i a h
       ·
        have:B2 i a=B1 i a:=by simp only [B2]; exact if_neg (show ¬ k.1 < i.1 from h)
        rw [this,sub_self,abs_zero]; exact hε_pos.le
      have hbj:∀ b:Fin N,|Va P (B2 j b) - uj b|<=ε:=by
       intro b; dsimp only [uj]; split_ifs with h
       · exact hB2_err j b h
       ·
        have:B2 j b=B1 j b:=by simp only [B2]; exact if_neg (show ¬ k.1 < j.1 from h)
        rw [this,sub_self,abs_zero]; exact hε_pos.le
      have hui:∀ a:Fin N,|ui a|<=2*(3:ℝ)^t:=by
       intro a; dsimp only [ui]; split_ifs
       ·
        have h1:=hB1_bd i a; have h2:=hB1_bd k a; have h3:=hc_bd i
        have:|Va P (c i)*Va P (B1 k a)|<=(3:ℝ)^t:=by
         rw [abs_mul]; calc _<=1*(3:ℝ)^t:=mul_le_mul h3 h2 (abs_nonneg _) zero_le_one
          _=_:=one_mul _
        linarith [abs_sub (Va P (B1 i a)) (Va P (c i)*Va P (B1 k a))]
       · linarith [hB1_bd i a,pow_nonneg (by norm_num:(0:ℝ)<=3) t]
      have huj:∀ b:Fin N,|uj b|<=2*(3:ℝ)^t:=by
       intro b; dsimp only [uj]; split_ifs
       ·
        have h1:=hB1_bd j b; have h2:=hB1_bd k b; have h3:=hc_bd j
        have:|Va P (c j)*Va P (B1 k b)|<=(3:ℝ)^t:=by
         rw [abs_mul]; calc _<=1*(3:ℝ)^t:=mul_le_mul h3 h2 (abs_nonneg _) zero_le_one
          _=_:=one_mul _
        linarith [abs_sub (Va P (B1 j b)) (Va P (c j)*Va P (B1 k b))]
       · linarith [hB1_bd j b,pow_nonneg (by norm_num:(0:ℝ)<=3) t]
      unfold Vd;rw [← sum_sub_distrib]
      have hterm:∀ a b:Fin N,
        |Va P (B2 i a)*A a b*Va P (B2 j b) - ui a*A a b*uj b| <=
         5*(3:ℝ)^t*(2*(N:ℝ)+4)*ε:=by
       intro a b
       set di:=Va P (B2 i a) - ui a
       set dj:=Va P (B2 j b) - uj b
       have hident:Va P (B2 i a)*A a b*Va P (B2 j b) - ui a*A a b*uj b =
         A a b*(di*uj b+ui a*dj+di*dj):=by
        simp only [di,dj]; ring
       rw [hident,abs_mul]
       have hbr:|di*uj b+ui a*dj+di*dj|<=5*(3:ℝ)^t*ε:=by
        have h1:|di*uj b|<=2*(3:ℝ)^t*ε:=by
         rw [abs_mul]; nlinarith only [hbi a,huj b,abs_nonneg di,abs_nonneg (uj b)]
        have h2:|ui a*dj|<=2*(3:ℝ)^t*ε:=by
         rw [abs_mul]; nlinarith only [hbj b,hui a,abs_nonneg dj,abs_nonneg (ui a)]
        have h3:|di*dj|<=(3:ℝ)^t*ε:=by
         rw [abs_mul];have h3t:(1:ℝ)<=(3:ℝ)^t:=one_le_pow₀ (by norm_num);have hdd:|di| * |dj|<=ε*ε:=mul_le_mul (hbi a) (hbj b) (abs_nonneg _) hε_pos.le;nlinarith only [hdd,h3t,hε_pos,hε_le1]
        calc
         |di*uj b+ui a*dj+di*dj|
         _<=|di*uj b+ui a*dj|+|di*dj|:=abs_add_le _ _
         _<=|di*uj b|+|ui a*dj|+|di*dj|:=by linarith [abs_add_le (di*uj b) (ui a*dj)]
         _<=5*(3:ℝ)^t*ε:=by linarith
       calc
        |A a b| * |di*uj b+ui a*dj+di*dj|
        _<=(2*(N:ℝ)+4)*(5*(3:ℝ)^t*ε) :=
         mul_le_mul (hA_bd a b) hbr (abs_nonneg _) (by linarith)
        _=5*(3:ℝ)^t*(2*(N:ℝ)+4)*ε:=by ring
      calc
       |∑ a:Fin N,((∑ b:Fin N,Va P (B2 i a)*A a b*Va P (B2 j b)) -
          ∑ b:Fin N,ui a*A a b*uj b)|
       _<=∑ a:Fin N,|(∑ b:Fin N,Va P (B2 i a)*A a b*Va P (B2 j b)) -
          ∑ b:Fin N,ui a*A a b*uj b|:=abs_sum_le_sum_abs _ _
       _<=∑ a:Fin N,∑ b:Fin N,|Va P (B2 i a)*A a b*Va P (B2 j b) -
          ui a*A a b*uj b|:=by
        refine sum_le_sum (fun a _=>?_);rw [← sum_sub_distrib];exact abs_sum_le_sum_abs _ _
       _<=∑ _a:Fin N,∑ _b:Fin N,5*(3:ℝ)^t*(2*(N:ℝ)+4)*ε :=
        sum_le_sum (fun a _=>sum_le_sum (fun b _=>hterm a b))
       _=5*(N:ℝ)^2*(3:ℝ)^t*(2*(N:ℝ)+4)*ε:=by
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
     have hM_dom:6*(N:ℝ)^2*(3:ℝ)^t*(2*(N:ℝ)+4)*ε +
       (3:ℝ)^t*(2*(N:ℝ)+4)*ε+ε<=Merr:=by
      have h3le:(3:ℝ)^t<=(3:ℝ)^(2*N):=pow_le_pow_right₀ (by norm_num) (by omega);have h1le3:(1:ℝ)<=(3:ℝ)^(2*N):=one_le_pow₀ (by norm_num)
      have hN1:(1:ℝ)<=(N:ℝ):=by exact_mod_cast (by omega:1<=N)
      have hN2:(N:ℝ)^2<=(N:ℝ)^3:=by nlinarith only [hN1]
      have h1N3:(1:ℝ)<=(N:ℝ)^3:=by nlinarith only [hN1,hN2]
      have hterm1:(3:ℝ)^t*(2*(N:ℝ)+4)<=(3:ℝ)^(2*N)*(2*(N:ℝ)+4) :=
       mul_le_mul_of_nonneg_right h3le (by linarith)
      have hterm2:(N:ℝ)^2*((3:ℝ)^t*(2*(N:ℝ)+4)) <=
        (N:ℝ)^3*((3:ℝ)^(2*N)*(2*(N:ℝ)+4)) :=
       mul_le_mul hN2 hterm1 (by positivity) (by positivity)
      have hterm3:(3:ℝ)^t*(2*(N:ℝ)+4) <=
        (N:ℝ)^3*((3:ℝ)^(2*N)*(2*(N:ℝ)+4)):=by
       have h1:=mul_le_mul_of_nonneg_right h1N3 (show 0<=(3:ℝ)^(2*N)*(2*(N:ℝ)+4) by positivity);linarith
      have hterm4:(1:ℝ)<=(N:ℝ)^3*((3:ℝ)^(2*N)*(2*(N:ℝ)+4)):=by
       have h1:(1:ℝ)<=(3:ℝ)^(2*N)*(2*(N:ℝ)+4):=by nlinarith only [h1le3,hN1]
       nlinarith only [h1N3,h1]
      dsimp only [Merr]
      have hsum_le:6*(N:ℝ)^2*(3:ℝ)^t*(2*(N:ℝ)+4) +
        (3:ℝ)^t*(2*(N:ℝ)+4)+1 <=
        32*(N:ℝ)^3*(3:ℝ)^(2*N)*(2*(N:ℝ)+4):=by linarith
      have hmul:=mul_le_mul_of_nonneg_right hsum_le hε_pos.le;linarith
     refine ⟨π1,?_,?_,?_,hB2_bd,hS2_bd,?_,?_,?_,?_⟩
     ·
      intro r
      by_cases hr:t < r.1
      · rw [hB2_col r r hr]; exact hB1_unit r
      ·
       have:B2 r (π1 r)=B1 r (π1 r):=by simp only [B2]; exact if_neg (show ¬ k.1 < r.1 from hr)
       rw [this]; exact hB1_unit r
     ·
      intro r s hrs
      by_cases hs:t < s.1
      · rw [hB2_col r s hs]; exact hB1_tri r s hrs
      ·
       have hr:¬ t < r.1:=by have:r.1 < s.1:=hrs; omega
       have:B2 r (π1 s)=B1 r (π1 s):=by simp only [B2]; exact if_neg (show ¬ k.1 < r.1 from hr)
       rw [this]; exact hB1_tri r s hrs
     ·
      intro r s hr hs hne;rw [hB2_col r s (by omega)];exact hB1_act r s (by omega) (by omega) hne
     ·
      intro i hi
      have:S2 i i=S1 i i:=by simp only [S2]; exact if_neg (show ¬ (k.1 < i.1∧k.1 < i.1) from by change ¬ (t < i.1∧t < i.1); omega)
      rw [this]
      by_cases hlt:i.1 < t
      · exact hS1_done i hlt
      ·
       have heq:i=k:=Fin.ext (by change i.1=t; omega);subst heq; exact hSkk_ge
     ·
      intro i j hi hj
      have hki:t < i.1:=by omega
      have hkj:t < j.1:=by omega
      have hS2e:=hS2_err i j hki hkj;have hQ2e:=hQ2_diff i j;dsimp only at hQ2e;have hci_e:=hc_err i hki;have hcj_e:=hc_err j hkj
      have hQ_exp:(∑ a:Fin N,∑ b:Fin N,
        (if t < i.1 then Va P (B1 i a) - Va P (c i)*Va P (B1 k a) else Va P (B1 i a)) *
        A a b *
        (if t < j.1 then Va P (B1 j b) - Va P (c j)*Va P (B1 k b) else Va P (B1 j b))) =
        Vd P A B1 i j - Va P (c i)*Vd P A B1 k j -
        Va P (c j)*Vd P A B1 i k +
        Va P (c i)*Va P (c j)*Vd P A B1 k k:=by
       simp only [hki,hkj,↓reduceIte];unfold Vd;simp only [mul_sum];rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib];refine sum_congr rfl (fun a _=>?_);rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
       refine sum_congr rfl (fun b _=>by ring)
      rw [hQ_exp] at hQ2e
      have hcancel_i:|Va P (S1 i k) - Va P (c i)*Va P (S1 k k)| <=
        (3:ℝ)^t*(2*(N:ℝ)+4)*ε:=by
       have h1:Va P (S1 i k) - Va P (c i)*Va P (S1 k k) =
         -(Va P (c i) - Va P (S1 i k)/Va P (S1 k k))*Va P (S1 k k):=by
        field_simp [hSkk_pos.ne']; ring
       rw [h1,abs_mul,abs_neg,abs_of_pos hSkk_pos];have hS:=hS1_bd k k;rw [abs_of_pos hSkk_pos] at hS;exact (mul_le_mul hci_e hS hSkk_pos.le hε_pos.le).trans_eq (mul_comm _ _)
      have halg:(Va P (S1 i j) - Va P (c i)*Va P (S1 k j)) -
        (Vd P A B1 i j - Va P (c i)*Vd P A B1 k j -
        Va P (c j)*Vd P A B1 i k +
        Va P (c i)*Va P (c j)*Vd P A B1 k k) =
        (Va P (S1 i j) - Vd P A B1 i j) -
        Va P (c i)*(Va P (S1 k j) - Vd P A B1 k j) +
        Va P (c j)*((Vd P A B1 i k - Va P (S1 i k)) +
         (Va P (S1 i k) - Va P (c i)*Va P (S1 k k)) +
         Va P (c i)*(Va P (S1 k k) - Vd P A B1 k k)):=by ring
      have hmain:|(Va P (S1 i j) - Va P (c i)*Va P (S1 k j)) -
        (Vd P A B1 i j - Va P (c i)*Vd P A B1 k j -
        Va P (c j)*Vd P A B1 i k +
        Va P (c i)*Va P (c j)*Vd P A B1 k k)| <=
        4*η t+(3:ℝ)^t*(2*(N:ℝ)+4)*ε:=by
       rw [halg];have e1:=hErr1_act i j (by omega) (by omega);have e2:=hErr1_act k j (le_refl t) (by omega)
       have e3:|Vd P A B1 i k - Va P (S1 i k)|<=η t:=by
        rw [abs_sub_comm]; exact hErr1_act i k (by omega) (le_refl t)
       have e4:=hErr1_act k k (le_refl t) (le_refl t);have bci:=hc_bd i; have bcj:=hc_bd j
       have hci2:|Va P (c i)*(Va P (S1 k j) - Vd P A B1 k j)|<=η t:=by
        rw [abs_mul]; calc _<=1*η t:=mul_le_mul bci e2 (abs_nonneg _) zero_le_one
         _=η t:=one_mul _
       have hci4:|Va P (c i)*(Va P (S1 k k) - Vd P A B1 k k)|<=η t:=by
        rw [abs_mul]; calc _<=1*η t:=mul_le_mul bci e4 (abs_nonneg _) zero_le_one
         _=η t:=one_mul _
       have hinner:|(Vd P A B1 i k - Va P (S1 i k)) +
         (Va P (S1 i k) - Va P (c i)*Va P (S1 k k)) +
         Va P (c i)*(Va P (S1 k k) - Vd P A B1 k k)| <=
         2*η t+(3:ℝ)^t*(2*(N:ℝ)+4)*ε:=by
        have h1:=abs_add_le ((Vd P A B1 i k - Va P (S1 i k)) +
         (Va P (S1 i k) - Va P (c i)*Va P (S1 k k)))
         (Va P (c i)*(Va P (S1 k k) - Vd P A B1 k k))
        have h2:=abs_add_le (Vd P A B1 i k - Va P (S1 i k))
         (Va P (S1 i k) - Va P (c i)*Va P (S1 k k))
        linarith
       have hcj_in:|Va P (c j)*((Vd P A B1 i k - Va P (S1 i k)) +
         (Va P (S1 i k) - Va P (c i)*Va P (S1 k k)) +
         Va P (c i)*(Va P (S1 k k) - Vd P A B1 k k))| <=
         2*η t+(3:ℝ)^t*(2*(N:ℝ)+4)*ε:=by
        rw [abs_mul]
        calc
         _<=1*(2*η t+(3:ℝ)^t*(2*(N:ℝ)+4)*ε) :=
          mul_le_mul bcj hinner (abs_nonneg _) zero_le_one
         _=_:=one_mul _
       have ht1:=abs_add_le ((Va P (S1 i j) - Vd P A B1 i j) -
        Va P (c i)*(Va P (S1 k j) - Vd P A B1 k j))
        (Va P (c j)*((Vd P A B1 i k - Va P (S1 i k)) +
         (Va P (S1 i k) - Va P (c i)*Va P (S1 k k)) +
         Va P (c i)*(Va P (S1 k k) - Vd P A B1 k k)))
       have ht2:=abs_sub (Va P (S1 i j) - Vd P A B1 i j)
        (Va P (c i)*(Va P (S1 k j) - Vd P A B1 k j))
       linarith
      have htri1:|Va P (S2 i j) - Vd P A B2 i j| <=
        |Va P (S2 i j) - (Va P (S1 i j) - Va P (c i)*Va P (S1 k j))| +
        |(Va P (S1 i j) - Va P (c i)*Va P (S1 k j)) -
         (Vd P A B1 i j - Va P (c i)*Vd P A B1 k j -
         Va P (c j)*Vd P A B1 i k +
         Va P (c i)*Va P (c j)*Vd P A B1 k k)| +
        |Vd P A B2 i j - (Vd P A B1 i j - Va P (c i)*Vd P A B1 k j -
         Va P (c j)*Vd P A B1 i k +
         Va P (c i)*Va P (c j)*Vd P A B1 k k)|:=by
       have:=abs_sub_le (Va P (S2 i j))
        (Va P (S1 i j) - Va P (c i)*Va P (S1 k j))
        (Vd P A B2 i j)
       have hthis:=abs_sub_le (Va P (S1 i j) - Va P (c i)*Va P (S1 k j))
        (Vd P A B1 i j - Va P (c i)*Vd P A B1 k j -
        Va P (c j)*Vd P A B1 i k +
        Va P (c i)*Va P (c j)*Vd P A B1 k k)
        (Vd P A B2 i j)
       have hcomm:=abs_sub_comm
        (Vd P A B1 i j - Va P (c i)*Vd P A B1 k j -
        Va P (c j)*Vd P A B1 i k +
        Va P (c i)*Va P (c j)*Vd P A B1 k k)
        (Vd P A B2 i j)
       linarith only [this,hthis,hcomm]
      have hstep:=hη_step t;have hηnn:=hη_nn t
      linarith only [htri1,hS2e,hmain,hQ2e,hM_dom,hstep,hηnn,hN_pos,hε_pos,
       show 0<=(N:ℝ)^2*(3:ℝ)^t*(2*(N:ℝ)+4)*ε by positivity]
     ·
      intro i hi
      have hSi:S2 i i=S1 i i:=by simp only [S2]; exact if_neg (show ¬ (k.1 < i.1∧k.1 < i.1) from by change ¬ (t < i.1∧t < i.1); omega)
      have hBi:∀ m,B2 i m=B1 i m:=fun m=>by simp only [B2]; exact if_neg (show ¬ k.1 < i.1 from by change ¬ t < i.1; omega)
      have hQi:Vd P A B2 i i=Vd P A B1 i i:=by
       unfold Vd; simp only [hBi]
      rw [hSi,hQi]
      have hle:η t<=η (t+1):=by linarith [hη_step t,hη_nn t]
      by_cases hlt:i.1 < t
      · exact (hErr1_diag i hlt).trans hle
      ·
       have heq:i=k:=Fin.ext (by change i.1=t; omega);subst heq; exact (hErr1_act k k (le_refl t) (le_refl t)).trans hle
     ·
      intro i j hmin hne
      have hle:η t<=η (t+1):=by linarith [hη_step t,hη_nn t]
      have hdone_case:∀ r s:Fin N,r.1 < t+1->r≠s->|Vd P A B2 r s|<=η (t+1):=by
       intro r s hr hrs
       by_cases hs:s.1 < t+1
       ·
        have hBr:∀ m,B2 r m=B1 r m:=fun m=>by simp only [B2]; exact if_neg (show ¬ k.1 < r.1 from by change ¬ t < r.1; omega)
        have hBs:∀ m,B2 s m=B1 s m:=fun m=>by simp only [B2]; exact if_neg (show ¬ k.1 < s.1 from by change ¬ t < s.1; omega)
        have hQrs:Vd P A B2 r s=Vd P A B1 r s:=by
         unfold Vd; simp only [hBr,hBs]
        rw [hQrs]
        have hmin_lt:min r.1 s.1 < t:=by
         have:r.1≠s.1:=Fin.val_ne_of_ne hrs; omega
        exact (hErr1_off r s hmin_lt hrs).trans hle
       ·
        have hks:t < s.1:=by omega
        have hQ2e:=hQ2_diff r s;dsimp only at hQ2e
        have hnotr:¬ t < r.1:=by omega
        have hQ_exp:(∑ a:Fin N,∑ b:Fin N,
          (if t < r.1 then Va P (B1 r a) - Va P (c r)*Va P (B1 k a) else Va P (B1 r a)) *
          A a b *
          (if t < s.1 then Va P (B1 s b) - Va P (c s)*Va P (B1 k b) else Va P (B1 s b))) =
          Vd P A B1 r s - Va P (c s)*Vd P A B1 r k:=by
         simp only [hnotr,hks,↓reduceIte];unfold Vd; simp only [mul_sum];rw [← sum_sub_distrib];refine sum_congr rfl (fun a _=>?_);rw [← sum_sub_distrib]
         refine sum_congr rfl (fun b _=>by ring)
        rw [hQ_exp] at hQ2e;have hstep:=hη_step t;have hηnn:=hη_nn t
        by_cases hrt:r.1 < t
        ·
         have e1:=hErr1_off r s (by omega) hrs
         have e2:=hErr1_off r k (by omega) (fun h=>by rw [h] at hrt; exact absurd hrt (lt_irrefl _))
         have hcs:=hc_bd s
         have hcs2:|Va P (c s)*Vd P A B1 r k|<=η t:=by
          rw [abs_mul]; calc _<=1*η t:=mul_le_mul hcs e2 (abs_nonneg _) zero_le_one
           _=η t:=one_mul _
         have h1:=abs_sub (Vd P A B1 r s) (Va P (c s)*Vd P A B1 r k);rw [abs_le] at hQ2e
         have h2:|Vd P A B2 r s|<=|Vd P A B1 r s - Va P (c s)*Vd P A B1 r k| +
           5*(N:ℝ)^2*(3:ℝ)^t*(2*(N:ℝ)+4)*ε:=by
          rw [abs_le]; constructor<;>linarith only [hQ2e.1,hQ2e.2,
           neg_abs_le (Vd P A B1 r s - Va P (c s)*Vd P A B1 r k),
           le_abs_self (Vd P A B1 r s - Va P (c s)*Vd P A B1 r k)]
         linarith only [h2,h1,e1,hcs2,hM_dom,hstep,hηnn,hε_pos,
          show 0<=(N:ℝ)^2*(3:ℝ)^t*(2*(N:ℝ)+4)*ε by positivity,
          show 0<=(3:ℝ)^t*(2*(N:ℝ)+4)*ε by positivity]
        ·
         have hrk:r=k:=Fin.ext (by change r.1=t; omega);subst hrk;have hsym_ks:Vd P A B1 k s=Vd P A B1 s k:=Zo P hAsym B1 k s;rw [hsym_ks] at hQ2e;have hcs_e:=hc_err s hks
         have hcancel_s:|Va P (S1 s k) - Va P (c s)*Va P (S1 k k)| <=
           (3:ℝ)^t*(2*(N:ℝ)+4)*ε:=by
          have h1:Va P (S1 s k) - Va P (c s)*Va P (S1 k k) =
            -(Va P (c s) - Va P (S1 s k)/Va P (S1 k k))*Va P (S1 k k):=by
           field_simp [hSkk_pos.ne']; ring
          rw [h1,abs_mul,abs_neg,abs_of_pos hSkk_pos];have hS:=hS1_bd k k; rw [abs_of_pos hSkk_pos] at hS;exact (mul_le_mul hcs_e hS hSkk_pos.le hε_pos.le).trans_eq (mul_comm _ _)
         have halg2:Vd P A B1 s k - Va P (c s)*Vd P A B1 k k =
           (Vd P A B1 s k - Va P (S1 s k)) +
           (Va P (S1 s k) - Va P (c s)*Va P (S1 k k)) +
           Va P (c s)*(Va P (S1 k k) - Vd P A B1 k k):=by ring
         have hbd2:|Vd P A B1 s k - Va P (c s)*Vd P A B1 k k| <=
           2*η t+(3:ℝ)^t*(2*(N:ℝ)+4)*ε:=by
          rw [halg2]
          have e1:|Vd P A B1 s k - Va P (S1 s k)|<=η t:=by
           rw [abs_sub_comm]; exact hErr1_act s k (by omega) (le_refl t)
          have e2:=hErr1_act k k (le_refl t) (le_refl t);have hcs:=hc_bd s
          have hcs2:|Va P (c s)*(Va P (S1 k k) - Vd P A B1 k k)|<=η t:=by
           rw [abs_mul]; calc _<=1*η t:=mul_le_mul hcs e2 (abs_nonneg _) zero_le_one
            _=η t:=one_mul _
          have ht1:=abs_add_le ((Vd P A B1 s k - Va P (S1 s k)) +
           (Va P (S1 s k) - Va P (c s)*Va P (S1 k k)))
           (Va P (c s)*(Va P (S1 k k) - Vd P A B1 k k))
          have ht2:=abs_add_le (Vd P A B1 s k - Va P (S1 s k))
           (Va P (S1 s k) - Va P (c s)*Va P (S1 k k))
          linarith only [ht1,ht2,e1,hcancel_s,hcs2]
         rw [abs_le] at hQ2e
         have h2:|Vd P A B2 k s|<=|Vd P A B1 s k - Va P (c s)*Vd P A B1 k k| +
           5*(N:ℝ)^2*(3:ℝ)^t*(2*(N:ℝ)+4)*ε:=by
          rw [abs_le]; constructor<;>linarith only [hQ2e.1,hQ2e.2,
           neg_abs_le (Vd P A B1 s k - Va P (c s)*Vd P A B1 k k),
           le_abs_self (Vd P A B1 s k - Va P (c s)*Vd P A B1 k k)]
         linarith only [h2,hbd2,hM_dom,hstep,hηnn,hε_pos,
          show 0<=(N:ℝ)^2*(3:ℝ)^t*(2*(N:ℝ)+4)*ε by positivity]
      rcases Nat.lt_or_ge i.1 (t+1) with hi | hi
      · exact hdone_case i j hi hne
      ·
       have hj:j.1 < t+1:=by omega
       rw [Zo P hAsym B2 i j];exact hdone_case j i hj (Ne.symm hne)
 obtain ⟨hT,hF⟩:=hInv N le_rfl
 refine ⟨fun hfalse=>?_,hT⟩
 obtain ⟨π,hB_unit,hB_tri,_,_,_,hS_done,_,hErr_diag,hErr_off⟩:=hF hfalse
 refine ⟨hAsym,fun w=>?_⟩
 set Bfin:=X2 (Qg N B P hPB.le lam0 thresh z)
 obtain ⟨u,hu⟩:=K0 (fun r a=>Va P (Bfin r a)) π hB_unit hB_tri w
 have hquad_u:Vb A w=∑ i:Fin N,∑ j:Fin N,u i*Vd P A Bfin i j*u j:=by
  unfold Vb Vd
  have h1:∀ a b:Fin N,w a*A a b*w b =
    ∑ i:Fin N,∑ j:Fin N,u i*(Va P (Bfin i a)*A a b*Va P (Bfin j b))*u j:=by
   intro a b; rw [← hu a,← hu b];rw [sum_mul,sum_mul];refine sum_congr rfl (fun i _=>?_);rw [mul_sum]
   exact sum_congr rfl (fun j _=>by ring)
  simp only [h1]
  calc
   (∑ a:Fin N,∑ b:Fin N,∑ i:Fin N,∑ j:Fin N,u i*(Va P (Bfin i a)*A a b*Va P (Bfin j b))*u j)
   _=∑ a:Fin N,∑ i:Fin N,∑ b:Fin N,∑ j:Fin N,u i*(Va P (Bfin i a)*A a b*Va P (Bfin j b))*u j :=
     sum_congr rfl (fun a _=>sum_comm)
   _=∑ i:Fin N,∑ a:Fin N,∑ b:Fin N,∑ j:Fin N,u i*(Va P (Bfin i a)*A a b*Va P (Bfin j b))*u j :=
     sum_comm
   _=∑ i:Fin N,∑ a:Fin N,∑ j:Fin N,∑ b:Fin N,u i*(Va P (Bfin i a)*A a b*Va P (Bfin j b))*u j :=
     sum_congr rfl (fun i _=>sum_congr rfl (fun a _=>sum_comm))
   _=∑ i:Fin N,∑ j:Fin N,∑ a:Fin N,∑ b:Fin N,u i*(Va P (Bfin i a)*A a b*Va P (Bfin j b))*u j :=
     sum_congr rfl (fun i _=>sum_comm)
   _=∑ i:Fin N,∑ j:Fin N,u i*(∑ a:Fin N,∑ b:Fin N,Va P (Bfin i a)*A a b*Va P (Bfin j b))*u j :=
     sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>by
      simp only [mul_sum,sum_mul]))
 rw [hquad_u]
 set Q:=Vd P A Bfin
 have hdiag_ge:∀ i:Fin N,Va P thresh - η N<=Q i i:=by
  intro i;have h1:Va P thresh<=Va P (Zd (Qg N B P hPB.le lam0 thresh z) i i):=hS_done i i.2;have h2:|Va P (Zd (Qg N B P hPB.le lam0 thresh z) i i) - Q i i|<=η N:=hErr_diag i i.2;rw [abs_le] at h2; linarith
 have hoff_le:∀ i j:Fin N,i≠j->-(η N*|u i| * |u j|)<=u i*Q i j*u j:=by
  intro i j hij;have h1:=hErr_off i j (by have:=i.2; omega) hij
  have h2:|u i*Q i j*u j|<=η N*|u i| * |u j|:=by
   rw [abs_mul,abs_mul]
   calc
    |u i| * |Q i j| * |u j|
    _<=|u i| * η N*|u j|:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (abs_nonneg _)
    _=η N*|u i| * |u j|:=by ring
  linarith [neg_abs_le (u i*Q i j*u j)]
 have hlow:(Va P thresh - η N)*(∑ i:Fin N,(u i)^2) -
   η N*(∑ i:Fin N,|u i|)^2<=∑ i:Fin N,∑ j:Fin N,u i*Q i j*u j:=by
  have hterm:∀ i j:Fin N,
    (if i=j then (Va P thresh - η N)*(u i)^2 else 0) - η N*|u i| * |u j| <=
     u i*Q i j*u j:=by
   intro i j; by_cases hij:i=j
   ·
    subst hij; simp only [↓reduceIte];have h1:=mul_le_mul_of_nonneg_right (hdiag_ge i) (sq_nonneg (u i));have h2:0<=η N*|u i| * |u i|:=mul_nonneg (mul_nonneg (hη_nn N) (abs_nonneg _)) (abs_nonneg _)
    have h3:u i*Q i i*u i=Q i i*(u i)^2:=by ring
    linarith only [h1,h2,h3]
   · simp only [hij,↓reduceIte,zero_sub]; exact hoff_le i j hij
  have hsum:=sum_le_sum (fun i (_:i ∈ univ)=>sum_le_sum (fun j (_:j ∈ univ)=>hterm i j))
  have hL:(∑ i:Fin N,∑ j:Fin N,((if i=j then (Va P thresh - η N)*(u i)^2 else 0) - η N*|u i| * |u j|)) =
    (Va P thresh - η N)*(∑ i:Fin N,(u i)^2) - η N*(∑ i:Fin N,|u i|)^2:=by
   simp only [sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte,← mul_sum];congr 1;rw [sq,mul_sum]
   trans ∑ i:Fin N,η N*(|u i| * ∑ j:Fin N,|u j|)
   · refine sum_congr rfl (fun i _=>?_); ring
   ·
    rw [← mul_sum]; congr 1;exact sum_congr rfl (fun i _=>mul_comm _ _)
  linarith
 have hcs:(∑ i:Fin N,|u i|)^2<=(N:ℝ)*∑ i:Fin N,(u i)^2:=by
  have h:=sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin N)) (fun _=>(1:ℝ)) (fun i=>|u i|)
  simpa [sq_abs] using h
 have hηN:=hη_le N le_rfl
 have hcoeff:0<=Va P thresh - η N - η N*(N:ℝ):=by
  have hN1:(1:ℝ)<=(N:ℝ):=by exact_mod_cast (by omega:1<=N)
  have hmul:η N*(N:ℝ)<=Va P thresh/16:=by
   have h1:=mul_le_mul_of_nonneg_right hηN hN_pos.le
   have h2:Va P thresh/(16*(N:ℝ))*(N:ℝ)=Va P thresh/16:=by
    field_simp [hN_pos.ne']
   linarith
  have hη_le16:η N<=Va P thresh/16:=by nlinarith only [hmul,hN1,hη_nn N]
  linarith only [hmul,hη_le16,hthr_pos]
 have hfinal:0<=(Va P thresh - η N - η N*(N:ℝ))*∑ i:Fin N,(u i)^2 :=
  mul_nonneg hcoeff (sum_nonneg (fun _ _=>sq_nonneg _))
 nlinarith only [hlow,hcs,hfinal,hη_nn N]
noncomputable def Xd (N B P:ℕ) (hPB:P<=B)
  (lam0 r0 R0 thresh:Fin (1+B)->Bool)
  (inp:Fin (tri N+tri N*(1+B))->Bool):Fin (1+tri N*(1+B))->Bool :=
 let x:Fin (tri N)->Bool:=fun e=>inp (Fin.castAdd (tri N*(1+B)) e)
 let z:Fin (tri N)->Fin (1+B)->Bool:=Vl (fun j=>inp (Fin.natAdd (tri N) j))
 let bv:=Qq r0 R0 x z
 let gBox:=Qf (P:=P) r0 R0 x z
 let zShift:Fin (tri N)->Fin (1+B)->Bool:=fun e =>
  if x e then Xj (Wa B P) (z e) else z e
 let ch:=Qg N B P hPB lam0 thresh zShift
 let cf:=We ch
 let cv:=Qr ch
 let gChol:Fin (tri N)->Fin (1+B)->Bool:=fun e =>
  let p:=Vo N e
  let prod:=Ve B P hPB (cv p.1) (cv p.2)
  Xj prod prod
 let feas:=!bv && !cf
 let gOut:=if bv then gBox else gChol
 Fin.append (fun _:Fin 1=>feas) (Vq gOut)
lemma Ko (N B P:ℕ) (hPB:P<=B)
  (lam0 r0 R0 thresh:Fin (1+B)->Bool) :
  Comp (tri N+tri N*(1+B)) (1+tri N*(1+B))
   (5000*(N+1)^4*(B+1)^3+500)
   (Xd N B P hPB lam0 r0 R0 thresh):=by
 let m:=tri N
 let nIn:=m+m*(1+B)
 have hbox:=Ky m B P r0 R0
 have hzPack:Comp nIn (m*(1+B)) 0 (fun inp j=>inp (Fin.natAdd m j)) :=
  Comp.proj (Fin.natAdd m) (Comp.id nIn)
 have hzShift:Comp nIn (m*(1+B)) (m*(Xf B+4*(1+B)+2))
   (fun inp=>Vq (fun e:Fin m =>
    if inp (Fin.castAdd (m*(1+B)) e) then Xj (Wa B P) (Vl (fun j=>inp (Fin.natAdd m j)) e)
    else Vl (fun j=>inp (Fin.natAdd m j)) e)):=by
  refine Comp.x9 (fun e=>?_)
  have hxe:Comp nIn 1 0 (fun inp _=>inp (Fin.castAdd (m*(1+B)) e)) :=
   Comp.proj (fun _=>Fin.castAdd (m*(1+B)) e) (Comp.id nIn)
  have hze:=Comp.x8 e hzPack
  have hadd:=Comp.w5 (Comp.const nIn (1+B) (Wa B P)) hze
  exact Comp.mono (by omega) (Comp.x6' hxe hadd hze)
 have hchol:=Comp.comp hzShift (z2 N B P hPB lam0 thresh)
 have hboth:=Comp.pair hbox hchol
 let qIn:=(1+m*(1+B))+Wg N B
 have hbv:Comp qIn 1 0 (fun y _=>y (Fin.castAdd (Wg N B) (Fin.castAdd (m*(1+B)) (0:Fin 1)))) :=
  Comp.proj (fun _=>Fin.castAdd (Wg N B) (Fin.castAdd (m*(1+B)) (0:Fin 1))) (Comp.id qIn)
 have hgBox:Comp qIn (m*(1+B)) 0 (fun y j=>y (Fin.castAdd (Wg N B) (Fin.natAdd 1 j))) :=
  Comp.proj (fun j=>Fin.castAdd (Wg N B) (Fin.natAdd 1 j)) (Comp.id qIn)
 have hcf:Comp qIn 1 0 (fun y _=>We (fun j=>y (Fin.natAdd (1+m*(1+B)) j))) :=
  Comp.proj (fun _=>Fin.natAdd (1+m*(1+B)) (Fin.castAdd (N*(N*(1+B))) (Fin.castAdd (N*(N*(1+B))) (Fin.castAdd (N*(1+B)) (0:Fin 1))))) (Comp.id qIn)
 have hcv:Comp qIn (N*(1+B)) 0 (fun y j=>y (Fin.natAdd (1+m*(1+B)) (Fin.castAdd (N*(N*(1+B))) (Fin.castAdd (N*(N*(1+B))) (Fin.natAdd 1 j))))) :=
  Comp.proj (fun j=>Fin.natAdd (1+m*(1+B)) (Fin.castAdd (N*(N*(1+B))) (Fin.castAdd (N*(N*(1+B))) (Fin.natAdd 1 j)))) (Comp.id qIn)
 have hgChol:Comp qIn (m*(1+B)) (m*(2*Yc B+Xf B))
   (fun y=>Vq (fun e:Fin m =>
    let p:=Vo N e
    let v:=Vl (fun j=>y (Fin.natAdd (1+m*(1+B)) (Fin.castAdd (N*(N*(1+B))) (Fin.castAdd (N*(N*(1+B))) (Fin.natAdd 1 j)))))
    let prod:=Ve B P hPB (v p.1) (v p.2)
    Xj prod prod)):=by
  refine Comp.x9 (fun e=>?_)
  have hprod:=Comp.v3 hPB (Comp.x8 (Vo N e).1 hcv) (Comp.x8 (Vo N e).2 hcv)
  exact Comp.mono (by omega) (Comp.w5 hprod hprod)
 have hfeas:=(Comp.bit (Comp.x3 hbv) (Comp.x3 hcf)).1
 have hgOut:=Comp.x6' hbv hgBox hgChol
 have hout:=Comp.pair hfeas hgOut
 have hfull:=Comp.comp hboth hout
 refine Comp.ext (fun inp j=>?_) (Comp.mono ?_ hfull)
 ·
  dsimp only [Xd]
  simp only [Fin.append_left,Fin.append_right,Vz,We,Qr]
  set b:=Qq r0 R0 (fun e=>inp (Fin.castAdd (m*(1+B)) e)) (Vl (fun j=>inp (Fin.natAdd m j)))
  cases b<;>rfl
 ·
  have hm_le:m<=N*N:=by
   dsimp only [m,tri]
   calc
    N*(N - 1)/2<=N*(N - 1):=Nat.div_le_self _ _
    _<=N*N:=Nat.mul_le_mul_left N (Nat.sub_le N 1)
  zify at hm_le ⊢
  unfold Yc Xf
  push_cast
  have hN:(0:ℤ)<=N:=Nat.cast_nonneg N
  have hB:(0:ℤ)<=B:=Nat.cast_nonneg B
  have hm:(0:ℤ)<=m:=Nat.cast_nonneg m
  have hm2:(m:ℤ)^2<=(N:ℤ)^4:=by nlinarith only [hm_le,hm,hN]
  have hm2B:(m:ℤ)^2*(B:ℤ)<=(N+1)^4*(B+1)^3:=by
   have h1:(N:ℤ)^4<=(N+1)^4:=by
    have hN2:(N:ℤ)^2<=(N+1)^2:=by nlinarith only [hN]
    nlinarith only [hN2,sq_nonneg (N:ℤ)]
   have h2:(B:ℤ)<=(B+1)^3:=by nlinarith only [hB,sq_nonneg (B:ℤ)]
   have h3:(m:ℤ)^2*(B:ℤ)<=(N:ℤ)^4*(B:ℤ):=mul_le_mul_of_nonneg_right hm2 hB;have h4:(N:ℤ)^4*(B:ℤ)<=(N+1)^4*(B:ℤ):=mul_le_mul_of_nonneg_right h1 hB
   have h5:(N+1)^4*(B:ℤ)<=(N+1)^4*(B+1)^3 :=
    mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith only [hN]) 4)
   linarith only [h3,h4,h5]
  have hmB2:(m:ℤ)*(B:ℤ)^2<=(N+1)^4*(B+1)^3:=by
   have h1:(m:ℤ)<=(N+1)^4:=by
    have hN2:(N:ℤ)^2<=(N+1)^2:=by nlinarith only [hN]
    have h1a:(1:ℤ)<=(N+1)^2:=by nlinarith only [hN]
    nlinarith only [hm_le,hN2,h1a,sq_nonneg ((N:ℤ)+1)]
   have h2:(B:ℤ)^2<=(B+1)^3:=by nlinarith only [hB,sq_nonneg (B:ℤ)]
   exact mul_le_mul h1 h2 (sq_nonneg _) (pow_nonneg (by linarith only [hN]) 4)
  have hN4B3:(1:ℤ)<=(N+1)^4*(B+1)^3 :=
   one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hN])) (one_le_pow₀ (by linarith only [hB]))
  have hm2_le:(m:ℤ)^2<=(N+1)^4*(B+1)^3:=by
   have hN2:(N:ℤ)^2<=(N+1)^2:=by nlinarith only [hN]
   have h1:(m:ℤ)^2<=(N+1)^4:=by nlinarith only [hm2,hN2,sq_nonneg (N:ℤ)]
   have h2:(1:ℤ)<=(B+1)^3:=one_le_pow₀ (by linarith only [hB]);nlinarith only [h1,h2,pow_nonneg (by linarith only [hN]:(0:ℤ)<=N+1) 4]
  have hmB_le:(m:ℤ)*(B:ℤ)<=(N+1)^4*(B+1)^3:=by
   have hN2:(N:ℤ)^2<=(N+1)^2:=by nlinarith only [hN]
   have h1a:(1:ℤ)<=(N+1)^2:=by nlinarith only [hN]
   have h1:(m:ℤ)<=(N+1)^4:=by nlinarith only [hm_le,hN2,h1a,sq_nonneg ((N:ℤ)+1)]
   have h2:(B:ℤ)<=(B+1)^3:=by nlinarith only [hB,sq_nonneg (B:ℤ)]
   exact mul_le_mul h1 h2 hB (pow_nonneg (by linarith only [hN]) 4)
  have hN2B_le:((N:ℤ)+1)^2*((B:ℤ)+1)<=(N+1)^4*(B+1)^3:=by
   have hsq1:(1:ℤ)<=((N:ℤ)+1)^2:=by nlinarith only [hN]
   have h1:((N:ℤ)+1)^2<=(N+1)^4:=by nlinarith only [hsq1,sq_nonneg ((N:ℤ)+1)]
   have h2:(B:ℤ)+1<=(B+1)^3:=by nlinarith only [hB,sq_nonneg ((B:ℤ)+1)]
   exact mul_le_mul h1 h2 (by linarith only [hB]) (pow_nonneg (by linarith only [hN]) 4)
  have hm_le':(m:ℤ)<=(N+1)^4*(B+1)^3:=by
   have hN2:(N:ℤ)^2<=(N+1)^2:=by nlinarith only [hN]
   have h1a:(1:ℤ)<=(N+1)^2:=by nlinarith only [hN]
   have h1:(m:ℤ)<=(N+1)^4:=by nlinarith only [hm_le,hN2,h1a,sq_nonneg ((N:ℤ)+1)]
   have h2:(1:ℤ)<=(B+1)^3:=one_le_pow₀ (by linarith only [hB]);nlinarith only [h1,h2,pow_nonneg (by linarith only [hN]:(0:ℤ)<=N+1) 4]
  linarith only [hm2B,hmB2,hN4B3,hm2_le,hmB_le,hN2B_le,hm_le']
set_option maxHeartbeats 1200000 in
lemma Za {N t B P:ℕ} (hN:3<=N) (ht_lo:2<=t) (ht_hi:t<=N) (hPB:P < B)
  (lam0 r0 R0 thresh:Fin (1+B)->Bool)
  (hlam0:|Va P lam0 - ((t:ℝ) - V5)|<=(1/2:ℝ)^((N+2)^3+1)/16)
  (hr0_lo:(1/2:ℝ)^((N+2)^3+1)/(8*(N:ℝ)^2)<=Va P r0)
  (hr0_hi:Va P r0<=(1/2:ℝ)^((N+2)^3+1)/(4*(N:ℝ)^2))
  (hR0_lo:(N:ℝ)+1<=Va P R0)
  (hR0_hi:Va P R0<=(N:ℝ)+2)
  (hthr_lo:(1/2:ℝ)^((N+2)^3+1)/16<=Va P thresh)
  (hthr_hi:Va P thresh<=(1/2:ℝ)^((N+2)^3+1)/8)
  (hOverflow:(3:ℝ)^(2*N+2)*(2*(N:ℝ)+4)+16 < (2:ℝ)^(B - P))
  (hPrec:(5:ℝ)^N*(32*(N:ℝ)^3*(3:ℝ)^(2*N)*(2*(N:ℝ)+4)*(1/2:ℝ)^P) <=
   (1/2:ℝ)^((N+2)^3+1)/(256*(N:ℝ)^2))
  (x:Fin (tri N)->Bool) (z:Fin (tri N)->Fin (1+B)->Bool) :
  let out:=Xd N B P hPB.le lam0 r0 R0 thresh (Fin.append x (Vq z))
  let feas:=out (Fin.castAdd (tri N*(1+B)) (0:Fin 1))
  let g:=Vl (fun j=>out (Fin.natAdd 1 j))
  (t<=muVal N x->feas=false) ∧
  (feas=false ->
   (1/(20*(N:ℝ)*((N:ℝ)+1)))^2<=∑ e:Fin (tri N),(Va P (g e))^2 ∧
   (∀ e:Fin (tri N),|Va P (g e)|<=8*(3:ℝ)^(2*N)+4)) ∧
  (∀ (μs:ℝ) (Ms:Fin N->Fin N->ℝ),Wo x μs Ms ->
   μs < (t:ℝ) - V5 - (3/4)*(1/2:ℝ)^((N+2)^3+1) ->
   let zstar:Fin (tri N)->ℝ:=fun e=>if x e then 0 else Ms (Vo N e).1 (Vo N e).2
   (∀ e:Fin (tri N),|zstar e|<=(N:ℝ)) ∧
   (feas=false ->
    ∀ y:Fin (tri N)->ℝ,
     ∑ e:Fin (tri N),(y e - zstar e)^2<=(Va P r0)^2 ->
     ∑ e:Fin (tri N),Va P (g e)*(y e - Va P (z e))<=0)):=by
 intro out feas g
 set δ:ℝ:=(1/2:ℝ)^((N+2)^3+1)
 have hδ_pos:0 < δ:=pow_pos (by norm_num) _
 have hδ_tiny:δ<=1/100:=by
  have h7:7<=(N+2)^3+1:=by
   have h5:5<=N+2:=by omega
   have h25:25<=(N+2)*(N+2):=Nat.mul_le_mul h5 h5
   have h125:125<=(N+2)^3:=by
    rw [pow_succ,pow_two]; exact Nat.mul_le_mul h25 h5
   omega
  have hpow:(1/2:ℝ)^((N+2)^3+1)<=(1/2:ℝ)^7 :=
   pow_le_pow_of_le_one (by norm_num) (by norm_num) h7
  norm_num at hpow; linarith
 have hN_pos:(0:ℝ) < (N:ℝ):=by exact_mod_cast (by omega:0 < N)
 have hN_ge3:(3:ℝ)<=(N:ℝ):=by exact_mod_cast hN
 have hN_ne0:N≠0:=by omega
 have hα:=alphaGood_bounds
 have hvP_nn:0<=Vf N x:=by
  have h1:=Y7 x ({⟨0,by omega⟩}:Finset (Fin N)) (by
   intro i hi j hj hij
   simp only [mem_singleton] at hi hj; exact absurd (hi.trans hj.symm) hij)
  simp only [card_singleton,Nat.cast_one] at h1;linarith
 have hlam_lo:(5/4:ℝ) - δ/16<=Va P lam0:=by
  have ht2:(2:ℝ)<=(t:ℝ):=by exact_mod_cast ht_lo
  rw [abs_le] at hlam0; linarith [hα.2]
 have hlam_lo':(5/4:ℝ) - 1/1600<=Va P lam0:=by linarith
 have hlam_hi:Va P lam0<=(N:ℝ)+1:=by
  have htN:(t:ℝ)<=(N:ℝ):=by exact_mod_cast ht_hi
  rw [abs_le] at hlam0; linarith [hα.1]
 have hthr_pos:0 < Va P thresh:=by linarith
 have hr0_pos:0 < Va P r0:=by
  have:0 < δ/(8*(N:ℝ)^2):=div_pos hδ_pos (by positivity)
  linarith
 have hm_le:(tri N:ℝ)<=(N:ℝ)^2:=by
  have hnat:tri N<=N*N:=by
   unfold tri
   calc
    N*(N - 1)/2<=N*(N - 1):=Nat.div_le_self _ _
    _<=N*N:=Nat.mul_le_mul_left N (Nat.sub_le N 1)
  exact_mod_cast (by simpa [sq] using hnat)
 set bv:=Qq r0 R0 x z
 set gBox:=Qf (P:=P) r0 R0 x z
 set zShift:Fin (tri N)->Fin (1+B)->Bool:=fun e =>
  if x e then Xj (Wa B P) (z e) else z e
 set ch:=Qg N B P hPB.le lam0 thresh zShift
 set cf:=We ch
 set cv:=Qr ch
 let gChol:Fin (tri N)->Fin (1+B)->Bool:=fun e =>
  let p:=Vo N e;let prod:=Ve B P hPB.le (cv p.1) (cv p.2)
  Xj prod prod
 have hfeas_eq:feas=(!bv && !cf):=by
  change Xd N B P hPB.le lam0 r0 R0 thresh (Fin.append x (Vq z))
   (Fin.castAdd (tri N*(1+B)) (0:Fin 1))=(!bv && !cf)
  unfold Xd;simp only [Fin.append_left,Fin.append_right,Vk,Vj,Vz];rfl
 have hg_eq:g=(if bv then gBox else gChol):=by
  have h1:(fun j=>Xd N B P hPB.le lam0 r0 R0 thresh (Fin.append x (Vq z)) (Fin.natAdd 1 j)) =
    Vq (if bv then gBox else gChol):=by
   funext j;unfold Xd;simp only [Fin.append_left,Fin.append_right,Vk,Vj,Vz];rfl
  change Vl (fun j=>Xd N B P hPB.le lam0 r0 R0 thresh (Fin.append x (Vq z)) (Fin.natAdd 1 j)) =
   if bv then gBox else gChol
  rw [h1,Vz]
 obtain ⟨hboxF,hboxT⟩:=Kx hPB r0 R0 x z
 have hzShift_real:bv=false->∀ e:Fin (tri N),
   Va P (zShift e)=(if x e then (1:ℝ) else 0)+Va P (z e) ∧
   |Va P (zShift e)|<=(N:ℝ)+2:=by
  intro hbv e;have hze:=hboxF hbv e
  have hr0_1:Va P r0<=1:=by
   have:δ/(4*(N:ℝ)^2)<=δ:=div_le_self hδ_pos.le (by nlinarith only [hN_ge3])
   linarith only [hr0_hi,hδ_tiny,this]
  cases hx:x e
  ·
   simp only [zShift,hx,Bool.false_eq_true,↓reduceIte,zero_add] at hze ⊢;exact ⟨trivial,hze.trans hR0_hi⟩
  ·
   simp only [zShift,hx,↓reduceIte] at hze ⊢
   have hfit:|Va P (Wa B P)|+|Va P (z e)| < (2:ℝ)^(B - P):=by
    rw [Vw hPB,abs_one];have h3p:(1:ℝ)<=(3:ℝ)^(2*N+2):=one_le_pow₀ (by norm_num);nlinarith only [hze,hr0_1,h3p,hN_ge3,hOverflow]
   rw [Xl hPB.le _ _ hfit,Vw hPB];refine ⟨rfl,?_⟩
   calc
    |1+Va P (z e)|<=|1|+|Va P (z e)|:=abs_add_le _ _
    _<=1+Va P r0:=by rw [abs_one]; linarith only [hze]
    _<=(N:ℝ)+2:=by linarith only [hr0_1,hN_ge3]
 have hchol_call:bv=false ->
   (cf=false->Yj (Zn N (Va P lam0) (fun e=>Va P (zShift e)))) ∧
   (cf=true ->
    (1<=∑ m:Fin N,(Va P (cv m))^2) ∧
    (∀ m:Fin N,|Va P (cv m)|<=2*(3:ℝ)^N) ∧
    (Vb (Zn N (Va P lam0) (fun e=>Va P (zShift e))) (fun m=>Va P (cv m)) <=
     2*Va P thresh)):=by
  intro hbv
  have hlam_1:(1:ℝ)<=Va P lam0:=by linarith only [hlam_lo']
  have hOver':(3:ℝ)^(N+1)*(2*(N:ℝ)+4)+2 < (2:ℝ)^(B - P):=by
   have h3le:(3:ℝ)^(N+1)<=(3:ℝ)^(2*N+2):=pow_le_pow_right₀ (by norm_num) (by omega);nlinarith only [h3le,hN_ge3,hOverflow]
  have hPrec':(5:ℝ)^N*(32*(N:ℝ)^3*(3:ℝ)^(2*N)*(2*(N:ℝ)+4)*(1/2:ℝ)^P) <=
    Va P thresh/(16*(N:ℝ)):=by
   have h1:δ/(256*(N:ℝ)^2)<=Va P thresh/(16*(N:ℝ)):=by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hNsq:(N:ℝ)<=(N:ℝ)^2:=by nlinarith only [hN_ge3]
    have hmul1:δ*(16*(N:ℝ))<=δ*(16*(N:ℝ)^2):=by nlinarith only [hNsq,hδ_pos]
    have hmul2:δ*(16*(N:ℝ)^2)<=Va P thresh*(256*(N:ℝ)^2):=by
     have:(δ/16)*(256*(N:ℝ)^2)=δ*(16*(N:ℝ)^2):=by ring
     have hm:=mul_le_mul_of_nonneg_right hthr_lo (by positivity:(0:ℝ)<=256*(N:ℝ)^2);linarith only [this,hm]
    linarith only [hmul1,hmul2]
   exact hPrec.trans h1
  exact K1 hN hPB lam0 thresh zShift hlam_1 hlam_hi hthr_pos
   (fun e=>(hzShift_real hbv e).2) hOver' hPrec'
 have hgChol_err:bv=false->cf=true ->
   ∀ e:Fin (tri N),
    |Va P (gChol e) - 2*Va P (cv (Vo N e).1)*Va P (cv (Vo N e).2)| <=
     2*(1/2:ℝ)^P ∧
    |Va P (gChol e)|<=8*(3:ℝ)^(2*N)+4:=by
  intro hbv hcf e;obtain ⟨_,hv_bd,_⟩:=(hchol_call hbv).2 hcf
  set p:=Vo N e
  set v1:=Va P (cv p.1)
  set v2:=Va P (cv p.2)
  have hv1:|v1|<=2*(3:ℝ)^N:=hv_bd p.1;have hv2:|v2|<=2*(3:ℝ)^N:=hv_bd p.2
  have hprod_le:|v1| * |v2|<=4*(3:ℝ)^(2*N):=by
   have hmul:|v1| * |v2|<=(2*(3:ℝ)^N)*(2*(3:ℝ)^N) :=
    mul_le_mul hv1 hv2 (abs_nonneg _) (by positivity)
   have hpow:(3:ℝ)^N*(3:ℝ)^N=(3:ℝ)^(2*N):=by rw [← pow_add,two_mul]
   linarith
  have h3pow:(3:ℝ)^(2*N)*9=(3:ℝ)^(2*N+2):=by
   rw [pow_add]; norm_num
  have hmul_fit:|v1| * |v2| < (2:ℝ)^(B - P):=by
   nlinarith only [hprod_le,h3pow,hN_ge3,hOverflow,pow_nonneg (by norm_num:(0:ℝ)<=3) (2*N)]
  have hmul_e:=V4 hPB.le (cv p.1) (cv p.2) hmul_fit
  set prod:=Ve B P hPB.le (cv p.1) (cv p.2)
  have hε1:(1/2:ℝ)^P<=1:=pow_le_one₀ (by norm_num) (by norm_num)
  have hprod_abs:|Va P prod|<=4*(3:ℝ)^(2*N)+1:=by
   rw [abs_le] at hmul_e
   have hvp:|v1*v2|<=4*(3:ℝ)^(2*N):=by rw [abs_mul]; exact hprod_le
   rw [abs_le] at hvp ⊢; constructor<;>linarith only [hmul_e.1,hmul_e.2,hvp.1,hvp.2,hε1]
  have hadd_fit:|Va P prod|+|Va P prod| < (2:ℝ)^(B - P):=by
   nlinarith only [hprod_abs,h3pow,hN_ge3,hOverflow,pow_nonneg (by norm_num:(0:ℝ)<=3) (2*N)]
  have hg_val:Va P (gChol e)=2*Va P prod:=by
   change Va P (Xj prod prod)=2*Va P prod;rw [Xl hPB.le prod prod hadd_fit]; ring
  rw [hg_val];refine ⟨?_,?_⟩
  ·
   have:2*Va P prod - 2*v1*v2=2*(Va P prod - v1*v2):=by ring
   rw [this,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2)];linarith
  · rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2)]; linarith
 have hε_tiny:(1/2:ℝ)^P<=δ/(8192*(N:ℝ)^5):=by
  have h1:(5:ℝ)^N ≥ 1:=one_le_pow₀ (by norm_num);have h2:(3:ℝ)^(2*N) ≥ 1:=one_le_pow₀ (by norm_num)
  have h3:(2*(N:ℝ)+4) ≥ 1:=by linarith
  have h4:(32:ℝ)*(N:ℝ)^3<=(5:ℝ)^N*(32*(N:ℝ)^3*(3:ℝ)^(2*N)*(2*(N:ℝ)+4)):=by
   have hprod:(1:ℝ)<=(5:ℝ)^N*((3:ℝ)^(2*N)*(2*(N:ℝ)+4)) :=
    one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le h2 h3)
   have hnn:0<=32*(N:ℝ)^3:=by positivity
   have hmul:=mul_le_mul_of_nonneg_left hprod hnn;linarith
  have h5:32*(N:ℝ)^3*(1/2:ℝ)^P<=δ/(256*(N:ℝ)^2):=by
   have:(5:ℝ)^N*(32*(N:ℝ)^3*(3:ℝ)^(2*N)*(2*(N:ℝ)+4)*(1/2:ℝ)^P) =
     ((5:ℝ)^N*(32*(N:ℝ)^3*(3:ℝ)^(2*N)*(2*(N:ℝ)+4)))*(1/2:ℝ)^P:=by ring
   nlinarith only [h4,hPrec,this,pow_nonneg (by norm_num:(0:ℝ)<=1/2) P]
  rw [le_div_iff₀ (by positivity)];have h6:=(le_div_iff₀ (by positivity:(0:ℝ) < 256*(N:ℝ)^2)).mp h5
  have h7:(1/2:ℝ)^P*(8192*(N:ℝ)^5)=32*(N:ℝ)^3*(1/2:ℝ)^P*(256*(N:ℝ)^2):=by ring
  linarith only [h6,h7]
 refine ⟨?_,?_,?_⟩
 ·
  intro hYes
  by_contra hne
  have hft:feas=true:=Bool.eq_true_of_not_eq_false hne;rw [hfeas_eq,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true'] at hft;obtain ⟨hbv,hcf⟩:=hft;have hPSD_A:Yj (Zn N (Va P lam0) (fun e=>Va P (zShift e))):=(hchol_call hbv).1 hcf
  let M0:Fin N->Fin N->ℝ:=fun i j =>
   if h:i=j then 1
   else if Vx x i j then 1
   else Va P (zShift ⟨pairIdx i.1 j.1,by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
    · exact Vi hlt j.2
    · rw [Vs]; exact Vi hgt i.2⟩)
  have hDual:Wo x (Va P lam0+(N:ℝ)*Va P r0) M0:=by
   refine ⟨?_,?_,?_,?_⟩
   ·
    intro i j; simp only [M0]; by_cases h:i=j
    · subst h; simp
    ·
     have h':j≠i:=Ne.symm h;simp only [h,h',↓reduceDIte,Wq x i j]
     split_ifs
     · rfl
     · congr 2; exact Fin.ext (Vs i.1 j.1)
   · intro i; simp [M0]
   · intro i j hij hedge; simp [M0,hij,hedge]
   ·
    refine ⟨?_,fun w=>?_⟩
    ·
     intro i j; simp only [M0]; by_cases h:i=j
     · subst h; simp
     ·
      have h':j≠i:=Ne.symm h;simp only [h,h',↓reduceIte,↓reduceDIte,Wq x i j]
      split_ifs
      · rfl
      · congr 3; exact Fin.ext (Vs i.1 j.1)
    ·
     have hA_w:=hPSD_A.2 w
     have hdiff_eq:Vb (fun i j=>(if i=j then Va P lam0+(N:ℝ)*Va P r0 else 0) - M0 i j) w -
       Vb (Zn N (Va P lam0) (fun e=>Va P (zShift e))) w =
       (N:ℝ)*Va P r0*(∑ i:Fin N,(w i)^2) +
       ∑ i:Fin N,∑ j:Fin N,w i*(if h:i=j then 0 else if Vx x i j then
        Va P (zShift ⟨pairIdx i.1 j.1,by
         rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
         · exact Vi hlt j.2
         · rw [Vs]; exact Vi hgt i.2⟩) - 1 else 0)*w j:=by
      unfold Vb
      have hdiag:(N:ℝ)*Va P r0*(∑ i:Fin N,(w i)^2) =
        ∑ i:Fin N,∑ j:Fin N,if i=j then (N:ℝ)*Va P r0*(w i)^2 else 0:=by
       rw [mul_sum]; refine sum_congr rfl (fun i _=>by simp)
      rw [hdiag,← sum_sub_distrib,← sum_add_distrib];refine sum_congr rfl (fun i _=>?_);rw [← sum_sub_distrib,← sum_add_distrib];refine sum_congr rfl (fun j _=>?_)
      by_cases h:i=j
      · subst h; simp [M0,Zn]; ring
      ·
       simp only [h,↓reduceIte,↓reduceDIte,M0,Zn]
       split_ifs<;>ring
     have herr_bd:|∑ i:Fin N,∑ j:Fin N,w i*(if h:i=j then 0 else if Vx x i j then
       Va P (zShift ⟨pairIdx i.1 j.1,by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
        · exact Vi hlt j.2
        · rw [Vs]; exact Vi hgt i.2⟩) - 1 else 0)*w j| <=
       Va P r0*(∑ i:Fin N,|w i|)^2:=by
      calc
       _<=∑ i:Fin N,∑ j:Fin N,|w i*(if h:i=j then 0 else if Vx x i j then
          Va P (zShift ⟨pairIdx i.1 j.1,by
           rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
           · exact Vi hlt j.2
           · rw [Vs]; exact Vi hgt i.2⟩) - 1 else 0)*w j| :=
         (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _=>abs_sum_le_sum_abs _ _))
       _<=∑ i:Fin N,∑ j:Fin N,Va P r0*(|w i| * |w j|):=by
        refine sum_le_sum (fun i _=>sum_le_sum (fun j _=>?_));rw [abs_mul,abs_mul]
        by_cases h:i=j
        ·
         subst h; simp only [↓reduceDIte,abs_zero,mul_zero,zero_mul];exact mul_nonneg hr0_pos.le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        ·
         simp only [h,↓reduceDIte]
         by_cases he:Vx x i j=true
         ·
          simp only [he,↓reduceIte]
          set e:Fin (tri N):=⟨pairIdx i.1 j.1,by
           rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
           · exact Vi hlt j.2
           · rw [Vs]; exact Vi hgt i.2⟩
          have hxe:x e=true:=by
           unfold Vx Jf at he;have hlen:(List.ofFn x).length=tri N:=List.length_ofFn;simp only [List.getD_eq_getElem?_getD] at he;rw [List.getElem?_eq_getElem (e.2.trans_eq hlen.symm)] at he
           simpa [e] using he
          have hze:=hboxF hbv e;simp only [hxe,↓reduceIte] at hze;have hzs:=(hzShift_real hbv e).1;simp only [hxe,↓reduceIte] at hzs
          have hsub1:Va P (zShift e) - 1=Va P (z e):=by linarith
          rw [hsub1]
          calc
           |w i| * |Va P (z e)| * |w j|
           _<=|w i| * Va P r0*|w j| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hze (abs_nonneg _)) (abs_nonneg _)
           _=Va P r0*(|w i| * |w j|):=by ring
         ·
          have he':Vx x i j=false:=Bool.eq_false_iff.mpr he;simp only [he',Bool.false_eq_true,↓reduceIte,abs_zero,mul_zero,zero_mul];exact mul_nonneg hr0_pos.le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
       _=Va P r0*(∑ i:Fin N,|w i|)^2:=by
        rw [sq,sum_mul,mul_sum]; refine sum_congr rfl (fun i _=>?_);simp only [mul_sum]
     have hcs:(∑ i:Fin N,|w i|)^2<=(N:ℝ)*∑ i:Fin N,(w i)^2:=by
      have h:=sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin N)) (fun _=>(1:ℝ)) (fun i=>|w i|)
      simpa [sq_abs] using h
     rw [abs_le] at herr_bd;nlinarith only [hA_w,hdiff_eq,herr_bd.1,hcs,hr0_pos]
  have hD_le:W3 N x<=Va P lam0+(N:ℝ)*Va P r0:=by
   unfold W3; rw [if_neg hN_ne0]
   exact csInf_le ⟨0,fun μ ⟨M,hM⟩=>by
    by_contra hlt; push Not at hlt
    have h1:=hM.2.2.2.2 (fun i=>if i=⟨0,by omega⟩ then 1 else 0)
    unfold Vb at h1; simp [hM.2.1] at h1; linarith⟩ ⟨M0,hDual⟩
  have hP_ge:(t:ℝ) - V5+δ<=Vf N x:=by
   have hfloor:(t:ℝ)<=Vf N x+V5:=by
    unfold muVal at hYes;exact (Nat.le_floor_iff (by linarith [hvP_nn,hα.1])).mp hYes
   have hsep:=Q8 N x (t:ℤ);simp only [Int.cast_natCast] at hsep;rw [abs_of_nonneg (by linarith)] at hsep;linarith
  rw [W1 N x] at hP_ge
  have hNr0:(N:ℝ)*Va P r0<=δ/4:=by
   have h1:=mul_le_mul_of_nonneg_left hr0_hi hN_pos.le
   have h2:(N:ℝ)*(δ/(4*(N:ℝ)^2))=δ/(4*(N:ℝ)):=by
    field_simp [hN_pos.ne']
   have h3:δ/(4*(N:ℝ))<=δ/4:=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hN_ge3,hδ_pos]
   linarith only [h1,h2,h3]
  rw [abs_le] at hlam0;linarith only [hD_le,hP_ge,hNr0,hlam0.2,hδ_pos]
 ·
  intro hfeas
  by_cases hbv:bv=true
  ·
   rw [hg_eq,if_pos hbv];obtain ⟨hnorm,hbd,_⟩:=hboxT hbv;refine ⟨?_,fun e=>(hbd e).trans (by linarith only [one_le_pow₀ (by norm_num:(1:ℝ)<=3) (n:=2*N)])⟩;rw [hnorm]
   have hge1:(1:ℝ)<=20*(N:ℝ)*((N:ℝ)+1):=by nlinarith only [hN_ge3]
   have hle1:1/(20*(N:ℝ)*((N:ℝ)+1))<=1:=div_le_one_of_le₀ hge1 (by linarith only [hge1])
   have hnn:0<=1/(20*(N:ℝ)*((N:ℝ)+1)):=by positivity
   nlinarith only [hle1,hnn]
  ·
   have hbv':bv=false:=Bool.eq_false_iff.mpr hbv
   have hcf:cf=true:=by
    rw [hfeas_eq,hbv'] at hfeas; simpa using hfeas
   rw [hg_eq,if_neg hbv];obtain ⟨hv_norm,hv_bd,hv_q⟩:=(hchol_call hbv').2 hcf;refine ⟨?_,fun e=>(hgChol_err hbv' hcf e).2⟩
   have hgz_exact:∑ e:Fin (tri N),(2*Va P (cv (Vo N e).1)*Va P (cv (Vo N e).2)) *
     Va P (zShift e) =
     (Va P lam0 - 1)*(∑ i:Fin N,(Va P (cv i))^2) -
     Vb (Zn N (Va P lam0) (fun e=>Va P (zShift e))) (fun i=>Va P (cv i)):=by
    linarith [Yy N (Va P lam0) (fun e=>Va P (zShift e)) (fun i=>Va P (cv i))]
   have hzs_bd:∀ e:Fin (tri N),|Va P (zShift e)|<=(N:ℝ)+2 :=
    fun e=>(hzShift_real hbv' e).2
   have hgz_approx:|∑ e:Fin (tri N),Va P (gChol e)*Va P (zShift e) -
     ∑ e:Fin (tri N),(2*Va P (cv (Vo N e).1)*Va P (cv (Vo N e).2)) *
      Va P (zShift e)|<=1/20:=by
    rw [← sum_sub_distrib]
    calc
     _<=∑ e:Fin (tri N),|(Va P (gChol e) -
        2*Va P (cv (Vo N e).1)*Va P (cv (Vo N e).2))*Va P (zShift e)|:=by
       refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun e _=>?_));rw [sub_mul]
     _<=∑ _e:Fin (tri N),(2*(1/2:ℝ)^P)*((N:ℝ)+2):=by
      refine sum_le_sum (fun e _=>?_);rw [abs_mul];exact mul_le_mul (hgChol_err hbv' hcf e).1 (hzs_bd e) (abs_nonneg _) (by positivity)
     _=(tri N:ℝ)*(2*(1/2:ℝ)^P*((N:ℝ)+2)):=by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
     _<=(N:ℝ)^2*(2*(δ/(8192*(N:ℝ)^5))*((N:ℝ)+2)):=by
      refine mul_le_mul hm_le ?_ (by positivity) (by positivity);nlinarith only [hε_tiny,hN_ge3]
     _<=1/20:=by
      have h1:(N:ℝ)^2*(2*(δ/(8192*(N:ℝ)^5))*((N:ℝ)+2)) =
        δ*((N:ℝ)+2)/(4096*(N:ℝ)^3):=by
       field_simp [hN_pos.ne']; ring
      rw [h1,div_le_iff₀ (by positivity)]
      have hN2:(9:ℝ)<=(N:ℝ)^2:=by nlinarith only [hN_ge3]
      have hN3:(N:ℝ)+2<=(N:ℝ)^3:=by nlinarith only [hN_ge3,hN2]
      nlinarith only [hδ_tiny,hδ_pos,hN3,hN_ge3]
   have hgz_ge:(1/10:ℝ)<=∑ e:Fin (tri N),Va P (gChol e)*Va P (zShift e):=by
    rw [abs_le] at hgz_approx
    have hq_le:2*Va P thresh<=1/40:=by linarith only [hthr_hi,hδ_tiny]
    nlinarith only [hlam_lo',hv_norm,hv_q,hgz_exact,hq_le,hgz_approx.1]
   have hcs:=sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin (tri N)))
    (fun e=>Va P (gChol e)) (fun e=>Va P (zShift e))
   have hz_norm:∑ e:Fin (tri N),(Va P (zShift e))^2<=(2*(N:ℝ)*((N:ℝ)+1))^2:=by
    have h1:∑ e:Fin (tri N),(Va P (zShift e))^2<=∑ _e:Fin (tri N),((N:ℝ)+2)^2:=by
     refine sum_le_sum (fun e _=>?_);rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (hzs_bd e) 2
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
    have h2:(tri N:ℝ)*((N:ℝ)+2)^2<=(N:ℝ)^2*((N:ℝ)+2)^2 :=
     mul_le_mul_of_nonneg_right hm_le (sq_nonneg _)
    have h3:((N:ℝ)+2)^2<=(2*((N:ℝ)+1))^2:=by nlinarith only [hN_ge3]
    have h4:(N:ℝ)^2*((N:ℝ)+2)^2<=(N:ℝ)^2*(2*((N:ℝ)+1))^2 :=
     mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    have h5:(N:ℝ)^2*(2*((N:ℝ)+1))^2=(2*(N:ℝ)*((N:ℝ)+1))^2:=by ring
    linarith only [h1,h2,h4,h5]
   have hsq_ge:(1/10:ℝ)^2<=(∑ e:Fin (tri N),(Va P (gChol e))^2) *
     (2*(N:ℝ)*((N:ℝ)+1))^2:=by
    have h1:(1/10:ℝ)^2<=(∑ e:Fin (tri N),Va P (gChol e)*Va P (zShift e))^2 :=
     pow_le_pow_left₀ (by norm_num) hgz_ge 2
    have h2:(∑ e:Fin (tri N),(Va P (gChol e))^2)*(∑ e:Fin (tri N),(Va P (zShift e))^2) <=
      (∑ e:Fin (tri N),(Va P (gChol e))^2)*(2*(N:ℝ)*((N:ℝ)+1))^2 :=
     mul_le_mul_of_nonneg_left hz_norm (sum_nonneg (fun _ _=>sq_nonneg _))
    linarith
   rw [div_pow,one_pow,div_le_iff₀ (by positivity)]
   have:(20*(N:ℝ)*((N:ℝ)+1))^2=100*(2*(N:ℝ)*((N:ℝ)+1))^2:=by ring
   rw [this]; linarith
 ·
  intro μs Ms hMs hμs_lt zstar
  have hMs_bd:∀ i j:Fin N,i≠j->|Ms i j|<=μs - 1:=by
   intro i j hij;have hp:=hMs.2.2.2.2 (fun a=>(if a=i then 1 else 0)+(if a=j then 1 else 0));have hm:=hMs.2.2.2.2 (fun a=>(if a=i then 1 else 0) - (if a=j then 1 else 0));have hMsym:=hMs.1;have hMdiag:=hMs.2.1
   have hexp_p:Vb (fun a b=>(if a=b then μs else 0) - Ms a b)
     (fun a=>(if a=i then 1 else 0)+(if a=j then 1 else 0)) =
     2*(μs - 1) - 2*Ms i j:=by
    unfold Vb
    have h1:∀ a:Fin N,∑ b:Fin N,
      ((if a=i then (1:ℝ) else 0)+(if a=j then 1 else 0))*((if a=b then μs else 0) - Ms a b) *
      ((if b=i then 1 else 0)+(if b=j then 1 else 0)) =
      ((if a=i then 1 else 0)+(if a=j then 1 else 0)) *
       (((if a=i then μs else 0) - Ms a i)+((if a=j then μs else 0) - Ms a j)):=by
     intro a
     have hsplit:∀ b:Fin N,
       ((if a=i then (1:ℝ) else 0)+(if a=j then 1 else 0))*((if a=b then μs else 0) - Ms a b) *
       ((if b=i then 1 else 0)+(if b=j then 1 else 0)) =
       (if b=i then ((if a=i then 1 else 0)+(if a=j then 1 else 0))*((if a=i then μs else 0) - Ms a i) else 0) +
       (if b=j then ((if a=i then 1 else 0)+(if a=j then 1 else 0))*((if a=j then μs else 0) - Ms a j) else 0):=by
      intro b; by_cases hbi:b=i<;>by_cases hbj:b=j
      · subst hbi; exact absurd hbj hij
      · subst hbi; simp [hbj]
      · subst hbj; simp [hbi]
      · simp [hbi,hbj]
     simp only [hsplit,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]; ring
    simp only [h1]
    have h2:∀ a:Fin N,
      ((if a=i then (1:ℝ) else 0)+(if a=j then 1 else 0)) *
       (((if a=i then μs else 0) - Ms a i)+((if a=j then μs else 0) - Ms a j)) =
      (if a=i then (μs - Ms i i)+((if i=j then μs else 0) - Ms i j) else 0) +
      (if a=j then ((if j=i then μs else 0) - Ms j i)+(μs - Ms j j) else 0):=by
     intro a; by_cases hai:a=i<;>by_cases haj:a=j
     · subst hai; exact absurd haj hij
     · subst hai; simp [haj]
     · subst haj; simp [hai]
     · simp [hai,haj]
    simp only [h2,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,
     hij,Ne.symm hij,hMdiag i,hMdiag j,hMsym j i]; ring
   have hexp_m:Vb (fun a b=>(if a=b then μs else 0) - Ms a b)
     (fun a=>(if a=i then 1 else 0) - (if a=j then 1 else 0)) =
     2*(μs - 1)+2*Ms i j:=by
    unfold Vb
    have h1:∀ a:Fin N,∑ b:Fin N,
      ((if a=i then (1:ℝ) else 0) - (if a=j then 1 else 0))*((if a=b then μs else 0) - Ms a b) *
      ((if b=i then 1 else 0) - (if b=j then 1 else 0)) =
      ((if a=i then 1 else 0) - (if a=j then 1 else 0)) *
       (((if a=i then μs else 0) - Ms a i) - ((if a=j then μs else 0) - Ms a j)):=by
     intro a
     have hsplit:∀ b:Fin N,
       ((if a=i then (1:ℝ) else 0) - (if a=j then 1 else 0))*((if a=b then μs else 0) - Ms a b) *
       ((if b=i then 1 else 0) - (if b=j then 1 else 0)) =
       (if b=i then ((if a=i then 1 else 0) - (if a=j then 1 else 0))*((if a=i then μs else 0) - Ms a i) else 0) -
       (if b=j then ((if a=i then 1 else 0) - (if a=j then 1 else 0))*((if a=j then μs else 0) - Ms a j) else 0):=by
      intro b; by_cases hbi:b=i<;>by_cases hbj:b=j
      · subst hbi; exact absurd hbj hij
      · subst hbi; simp [hbj]
      · subst hbj; simp [hbi]
      · simp [hbi,hbj]
     simp only [hsplit,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte]; ring
    simp only [h1]
    have h2:∀ a:Fin N,
      ((if a=i then (1:ℝ) else 0) - (if a=j then 1 else 0)) *
       (((if a=i then μs else 0) - Ms a i) - ((if a=j then μs else 0) - Ms a j)) =
      (if a=i then (μs - Ms i i) - ((if i=j then μs else 0) - Ms i j) else 0) -
      (if a=j then ((if j=i then μs else 0) - Ms j i) - (μs - Ms j j) else 0):=by
     intro a; by_cases hai:a=i<;>by_cases haj:a=j
     · subst hai; exact absurd haj hij
     · subst hai; simp [haj]
     · subst haj; simp [hai]
     · simp [hai,haj]
    simp only [h2,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte,
     hij,Ne.symm hij,hMdiag i,hMdiag j,hMsym j i]; ring
   rw [hexp_p] at hp; rw [hexp_m] at hm;rw [abs_le]; constructor<;>linarith
  have hzstar_bd:∀ e:Fin (tri N),|zstar e|<=(N:ℝ):=by
   intro e; simp only [zstar]; split_ifs
   · simp
   ·
    have hne:(Vo N e).1≠(Vo N e).2:=ne_of_lt (Y5 N e);have h1:=hMs_bd _ _ hne
    have htN:(t:ℝ)<=(N:ℝ):=by exact_mod_cast ht_hi
    linarith [hα.1]
  have hMs_edge:∀ e:Fin (tri N),(if x e then (1:ℝ) else 0)+zstar e=Ms (Vo N e).1 (Vo N e).2:=by
   intro e; simp only [zstar]; cases hxe:x e
   · simp
   ·
    simp only [↓reduceIte,add_zero];have hne:(Vo N e).1≠(Vo N e).2:=ne_of_lt (Y5 N e)
    have hedge:Vx x (Vo N e).1 (Vo N e).2=true:=by
     unfold Vx Jf;have hlen:(List.ofFn x).length=tri N:=List.length_ofFn;simp only [List.getD_eq_getElem?_getD,Xn N e];rw [List.getElem?_eq_getElem (e.2.trans_eq hlen.symm)]
     simpa using hxe
    exact (hMs.2.2.1 _ _ hne hedge).symm
  refine ⟨hzstar_bd,fun hfeas y hy=>?_⟩
  have hy_coord:∀ e:Fin (tri N),|y e - zstar e|<=Va P r0:=by
   intro e
   have h1:(y e - zstar e)^2<=(Va P r0)^2 :=
    (single_le_sum (fun f _=>sq_nonneg (y f - zstar f)) (mem_univ e)).trans hy
   have h2:=Real.sqrt_le_sqrt h1
   rwa [Real.sqrt_sq_eq_abs,Real.sqrt_sq hr0_pos.le] at h2
  have hy_box:∀ e:Fin (tri N),|y e|<=Va P (if x e then r0 else R0):=by
   intro e; cases hxe:x e
   ·
    simp only [hxe,Bool.false_eq_true,↓reduceIte];have h1:=hy_coord e; have h2:=hzstar_bd e
    have hr0_1:Va P r0<=1:=by
     have:δ/(4*(N:ℝ)^2)<=δ:=div_le_self hδ_pos.le (by nlinarith only [hN_ge3])
     linarith only [hr0_hi,hδ_tiny,this]
    have htri:|y e|<=|y e - zstar e|+|zstar e|:=by
     have:=abs_add_le (y e - zstar e) (zstar e); rwa [sub_add_cancel] at this
    linarith
   ·
    simp only [hxe,↓reduceIte];have h1:=hy_coord e; simp only [zstar,hxe,↓reduceIte,sub_zero] at h1; exact h1
  by_cases hbv:bv=true
  ·
   rw [hg_eq,if_pos hbv];exact ((hboxT hbv).2.2 y hy_box).le
  ·
   have hbv':bv=false:=Bool.eq_false_iff.mpr hbv
   have hcf:cf=true:=by rw [hfeas_eq,hbv'] at hfeas; simpa using hfeas
   rw [hg_eq,if_neg hbv];obtain ⟨hv_norm,hv_bd,hv_q⟩:=(hchol_call hbv').2 hcf;let yShift:Fin (tri N)->ℝ:=fun e=>(if x e then (1:ℝ) else 0)+y e
   have hyz_shift:∀ e:Fin (tri N),yShift e - Va P (zShift e)=y e - Va P (z e):=by
    intro e; simp only [yShift,(hzShift_real hbv' e).1]; ring
   set v:Fin N->ℝ:=fun m=>Va P (cv m)
   have hAy_ge:(δ/2)*(∑ i:Fin N,(v i)^2)<=Vb (Zn N (Va P lam0) yShift) v:=by
    have hMs_v:=hMs.2.2.2.2 v
    have hdiff_y:Vb (Zn N (Va P lam0) yShift) v -
      Vb (fun a b=>(if a=b then μs else 0) - Ms a b) v =
      (Va P lam0 - μs)*(∑ i:Fin N,(v i)^2) +
      ∑ i:Fin N,∑ j:Fin N,v i*(if h:i=j then 0 else
       Ms i j - yShift ⟨pairIdx i.1 j.1,by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
        · exact Vi hlt j.2
        · rw [Vs]; exact Vi hgt i.2⟩)*v j:=by
     unfold Vb
     have hdiag:(Va P lam0 - μs)*(∑ i:Fin N,(v i)^2) =
       ∑ i:Fin N,∑ j:Fin N,if i=j then (Va P lam0 - μs)*(v i)^2 else 0:=by
      rw [mul_sum]; refine sum_congr rfl (fun i _=>by simp)
     rw [hdiag,← sum_sub_distrib,← sum_add_distrib];refine sum_congr rfl (fun i _=>?_);rw [← sum_sub_distrib,← sum_add_distrib];refine sum_congr rfl (fun j _=>?_)
     by_cases h:i=j
     · subst h; simp [Zn,hMs.2.1 i]; ring
     · simp only [h,↓reduceIte,↓reduceDIte,Zn]; ring
    have hpert_y:|∑ i:Fin N,∑ j:Fin N,v i*(if h:i=j then 0 else
      Ms i j - yShift ⟨pairIdx i.1 j.1,by
       rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
       · exact Vi hlt j.2
       · rw [Vs]; exact Vi hgt i.2⟩)*v j| <=
      Va P r0*(∑ i:Fin N,|v i|)^2:=by
     calc
      _<=∑ i:Fin N,∑ j:Fin N,|v i*(if h:i=j then 0 else
         Ms i j - yShift ⟨pairIdx i.1 j.1,by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
          · exact Vi hlt j.2
          · rw [Vs]; exact Vi hgt i.2⟩)*v j| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _=>abs_sum_le_sum_abs _ _))
      _<=∑ i:Fin N,∑ j:Fin N,Va P r0*(|v i| * |v j|):=by
       refine sum_le_sum (fun i _=>sum_le_sum (fun j _=>?_));rw [abs_mul,abs_mul]
       by_cases h:i=j
       ·
        subst h; simp only [↓reduceDIte,abs_zero,mul_zero,zero_mul];exact mul_nonneg hr0_pos.le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
       ·
        simp only [h,↓reduceDIte]
        set e:Fin (tri N):=⟨pairIdx i.1 j.1,by
         rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
         · exact Vi hlt j.2
         · rw [Vs]; exact Vi hgt i.2⟩
        have hMs_e:Ms i j=(if x e then (1:ℝ) else 0)+zstar e:=by
         rcases lt_or_gt_of_ne h with hlt | hgt
         · rw [hMs_edge e]; simp only [e,X6 hlt]
         ·
          rw [hMs.1 i j,hMs_edge e];have heq:e=⟨pairIdx j.1 i.1,Vi hgt i.2⟩:=Fin.ext (Vs i.1 j.1);rw [heq,X6 hgt]
        have hsub_eq:Ms i j - yShift e=zstar e - y e:=by
         rw [hMs_e]; simp only [yShift]; ring
        rw [hsub_eq,abs_sub_comm]
        calc
         |v i| * |y e - zstar e| * |v j|
         _<=|v i| * Va P r0*|v j| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hy_coord e) (abs_nonneg _)) (abs_nonneg _)
         _=Va P r0*(|v i| * |v j|):=by ring
      _=Va P r0*(∑ i:Fin N,|v i|)^2:=by
       rw [sq,sum_mul,mul_sum]; refine sum_congr rfl (fun i _=>?_);simp only [mul_sum]
    have hcs:(∑ i:Fin N,|v i|)^2<=(N:ℝ)*∑ i:Fin N,(v i)^2:=by
     have h:=sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin N)) (fun _=>(1:ℝ)) (fun i=>|v i|)
     simpa [sq_abs] using h
    have hNr0:(N:ℝ)*Va P r0<=δ/12:=by
     have h1:=mul_le_mul_of_nonneg_left hr0_hi hN_pos.le
     have h2:(N:ℝ)*(δ/(4*(N:ℝ)^2))=δ/(4*(N:ℝ)):=by field_simp [hN_pos.ne']
     have h3:δ/(4*(N:ℝ))<=δ/12:=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hN_ge3,hδ_pos]
     linarith only [h1,h2,h3]
    have hgap:(11/16:ℝ)*δ<=Va P lam0 - μs:=by
     rw [abs_le] at hlam0; linarith
    rw [abs_le] at hpert_y;have hv_sq_nn:0<=∑ i:Fin N,(v i)^2:=sum_nonneg (fun i _=>sq_nonneg (v i));nlinarith only [hMs_v,hdiff_y,hpert_y.1,hcs,hNr0,hgap,hr0_pos,hv_sq_nn]
   have hdiff_exact:∑ e:Fin (tri N),(2*v (Vo N e).1*v (Vo N e).2)*(y e - Va P (z e)) =
     Vb (Zn N (Va P lam0) (fun e=>Va P (zShift e))) v -
     Vb (Zn N (Va P lam0) yShift) v:=by
    have h1:=Yy N (Va P lam0) (fun e=>Va P (zShift e)) v;have h2:=Yy N (Va P lam0) yShift v
    have hsub:∑ e:Fin (tri N),(2*v (Vo N e).1*v (Vo N e).2)*(y e - Va P (z e)) =
      (∑ e:Fin (tri N),(2*v (Vo N e).1*v (Vo N e).2)*yShift e) -
      (∑ e:Fin (tri N),(2*v (Vo N e).1*v (Vo N e).2)*Va P (zShift e)):=by
     rw [← sum_sub_distrib];refine sum_congr rfl (fun e _=>?_);rw [← hyz_shift e]; ring
    linarith
   have hgy_approx:|∑ e:Fin (tri N),Va P (gChol e)*(y e - Va P (z e)) -
     ∑ e:Fin (tri N),(2*v (Vo N e).1*v (Vo N e).2)*(y e - Va P (z e))|<=δ/8:=by
    rw [← sum_sub_distrib]
    have hyz_bd:∀ e:Fin (tri N),|y e - Va P (z e)|<=2*((N:ℝ)+2):=by
     intro e
     have hz1:|Va P (z e)|<=(N:ℝ)+2:=by
      have h1:=hboxF hbv' e; cases hx:x e
      · simp only [hx,Bool.false_eq_true,↓reduceIte] at h1; linarith
      ·
       simp only [hx,↓reduceIte] at h1
       have:δ/(4*(N:ℝ)^2)<=δ:=div_le_self hδ_pos.le (by nlinarith only [hN_ge3])
       linarith only [h1,hr0_hi,hδ_tiny,hN_ge3,this]
     have hy1:|y e|<=(N:ℝ)+2:=by
      have h1:=hy_box e; cases hx:x e
      · simp only [hx,Bool.false_eq_true,↓reduceIte] at h1; linarith only [h1,hR0_hi]
      ·
       simp only [hx,↓reduceIte] at h1
       have:δ/(4*(N:ℝ)^2)<=δ:=div_le_self hδ_pos.le (by nlinarith only [hN_ge3])
       linarith only [h1,hr0_hi,hδ_tiny,hN_ge3,this]
     linarith only [hy1,hz1,abs_sub (y e) (Va P (z e))]
    calc
     _<=∑ e:Fin (tri N),|(Va P (gChol e) - 2*v (Vo N e).1*v (Vo N e).2) *
        (y e - Va P (z e))| :=
       (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun e _=>by rw [sub_mul]))
     _<=∑ _e:Fin (tri N),(2*(1/2:ℝ)^P)*(2*((N:ℝ)+2)):=by
      refine sum_le_sum (fun e _=>?_);rw [abs_mul]; exact mul_le_mul (hgChol_err hbv' hcf e).1 (hyz_bd e) (abs_nonneg _) (by positivity)
     _=(tri N:ℝ)*(4*(1/2:ℝ)^P*((N:ℝ)+2)):=by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
     _<=(N:ℝ)^2*(4*(δ/(8192*(N:ℝ)^5))*((N:ℝ)+2)):=by
      refine mul_le_mul hm_le ?_ (by positivity) (by positivity);nlinarith only [hε_tiny,hN_ge3]
     _<=δ/8:=by
      have h1:(N:ℝ)^2*(4*(δ/(8192*(N:ℝ)^5))*((N:ℝ)+2)) =
        δ*((N:ℝ)+2)/(2048*(N:ℝ)^3):=by
       field_simp [hN_pos.ne']; ring
      rw [h1,div_le_div_iff₀ (by positivity) (by norm_num)]
      have hN2:(9:ℝ)<=(N:ℝ)^2:=by nlinarith only [hN_ge3]
      have hN3:(N:ℝ)+2<=(N:ℝ)^3:=by nlinarith only [hN_ge3,hN2]
      nlinarith only [hδ_pos,hN3]
   rw [abs_le] at hgy_approx
   have h2thr:2*Va P thresh<=δ/4:=by linarith only [hthr_hi]
   nlinarith only [hv_norm,hv_q,hAy_ge,hdiff_exact,hgy_approx.2,h2thr,hδ_pos]
lemma Xv {m:ℕ} {P:Fin m->Fin m->ℝ} {M:ℝ}
  (hSym:Xa P) (hPSD:∀ v,0<=Vb P v)
  (hUp:∀ v,Vb P v<=M*∑ i,(v i)^2) (i j:Fin m) :
  |P i j|<=M:=by
 have hdiag:∀ a:Fin m,0<=P a a∧P a a<=M:=by
  intro a;let e:Fin m->ℝ:=fun k=>if k=a then 1 else 0
  have hq:Vb P e=P a a:=by
   unfold Vb
   simp only [e,ite_mul,one_mul,zero_mul,mul_ite,mul_one,mul_zero,
    sum_ite_eq,sum_ite_eq',mem_univ,↓reduceIte]
  have hn:∑ k:Fin m,(e k)^2=1:=by
   have:∀ k:Fin m,(e k)^2=if k=a then 1 else 0:=fun k=>by simp only [e]; split_ifs<;>norm_num
   simp only [this,sum_ite_eq',mem_univ,↓reduceIte]
  have h1:=hPSD e; have h2:=hUp e;rw [hq] at h1 h2; rw [hn,mul_one] at h2;exact ⟨h1,h2⟩
 by_cases hij:i=j
 · subst hij; rw [abs_of_nonneg (hdiag i).1]; exact (hdiag i).2
 ·
  let ep:Fin m->ℝ:=fun k=>(if k=i then 1 else 0)+(if k=j then 1 else 0);let em:Fin m->ℝ:=fun k=>(if k=i then 1 else 0) - (if k=j then 1 else 0)
  have hnp:∑ k:Fin m,(ep k)^2=2:=by
   have:∀ k:Fin m,(ep k)^2=(if k=i then 1 else 0)+(if k=j then 1 else 0):=fun k=>by
    simp only [ep]; by_cases h1:k=i<;>by_cases h2:k=j
    · subst h1; exact absurd h2 hij
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · simp [h1,h2]
   simp only [this,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte]; norm_num
  have hnm:∑ k:Fin m,(em k)^2=2:=by
   have:∀ k:Fin m,(em k)^2=(if k=i then 1 else 0)+(if k=j then 1 else 0):=fun k=>by
    simp only [em]; by_cases h1:k=i<;>by_cases h2:k=j
    · subst h1; exact absurd h2 hij
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · simp [h1,h2]
   simp only [this,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte]; norm_num
  have hqp:Vb P ep=P i i+P j j+2*P i j:=by
   unfold Vb
   have h1:∀ a:Fin m,∑ b:Fin m,ep a*P a b*ep b=ep a*(P a i+P a j):=by
    intro a
    have hs:∀ b:Fin m,ep a*P a b*ep b =
      (if b=i then ep a*P a i else 0)+(if b=j then ep a*P a j else 0):=fun b=>by
     simp only [ep]; by_cases h1:b=i<;>by_cases h2:b=j
     · subst h1; exact absurd h2 hij
     · subst h1; simp [h2]
     · subst h2; simp [h1]
     · simp [h1,h2]
    simp only [hs,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]; ring
   simp only [h1]
   have h2:∀ a:Fin m,ep a*(P a i+P a j) =
     (if a=i then P i i+P i j else 0)+(if a=j then P j i+P j j else 0):=fun a=>by
    simp only [ep]; by_cases hai:a=i<;>by_cases haj:a=j
    · subst hai; exact absurd haj hij
    · subst hai; simp [haj]
    · subst haj; simp [hai]
    · simp [hai,haj]
   simp only [h2,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,hSym j i]; ring
  have hqm:Vb P em=P i i+P j j - 2*P i j:=by
   unfold Vb
   have h1:∀ a:Fin m,∑ b:Fin m,em a*P a b*em b=em a*(P a i - P a j):=by
    intro a
    have hs:∀ b:Fin m,em a*P a b*em b =
      (if b=i then em a*P a i else 0) - (if b=j then em a*P a j else 0):=fun b=>by
     simp only [em]; by_cases hbi:b=i<;>by_cases hbj:b=j
     · subst hbi; exact absurd hbj hij
     · subst hbi; simp [hbj]
     · subst hbj; simp [hbi]
     · simp [hbi,hbj]
    simp only [hs,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte]; ring
   simp only [h1]
   have h2:∀ a:Fin m,em a*(P a i - P a j) =
     (if a=i then P i i - P i j else 0) - (if a=j then P j i - P j j else 0):=fun a=>by
    simp only [em]; by_cases hai:a=i<;>by_cases haj:a=j
    · subst hai; exact absurd haj hij
    · subst hai; simp [haj]
    · subst haj; simp [hai]
    · simp [hai,haj]
   simp only [h2,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte,hSym j i]; ring
  have hp1:=hPSD ep; have hp2:=hUp ep; have hm1:=hPSD em; have hm2:=hUp em;rw [hqp] at hp1 hp2; rw [hqm] at hm1 hm2; rw [hnp] at hp2; rw [hnm] at hm2
  rw [abs_le]; constructor<;>linarith only [hp1,hp2,hm1,hm2,(hdiag i).1,(hdiag j).1,(hdiag i).2,(hdiag j).2]
lemma Q2 {m:ℕ} {c M:ℝ} {P:Fin m->Fin m->ℝ}
  (hP:Wr m c P) (hM:∀ v,Vb P v<=M*∑ i,(v i)^2)
  (hM1:1<=M) (g:Fin m->ℝ) (hg:0 < Vb P g) (i:Fin m) :
  |(∑ j,P i j*g j)/Real.sqrt (Vb P g)|<=M:=by
 let e:Fin m->ℝ:=fun k=>if k=i then 1 else 0
 have hcs:=Ws hP.1 (Vr hP) e g
 have hcross:∑ a:Fin m,∑ b:Fin m,e a*P a b*g b=∑ b:Fin m,P i b*g b:=by
  have:∀ a:Fin m,∑ b:Fin m,e a*P a b*g b=if a=i then ∑ b:Fin m,P i b*g b else 0:=fun a=>by
   by_cases ha:a=i
   · subst ha; simp [e]
   · simp [e,ha]
  simp only [this,sum_ite_eq',mem_univ,↓reduceIte]
 have hqe:Vb P e=P i i:=by
  unfold Vb
  simp only [e,ite_mul,one_mul,zero_mul,mul_ite,mul_one,mul_zero,
   sum_ite_eq,sum_ite_eq',mem_univ,↓reduceIte]
 have hPii:P i i<=M:=by
  have h1:=Xv hP.1 (Vr hP).2 hM i i;exact (le_abs_self _).trans h1
 rw [hcross,hqe] at hcs
 have hs_pos:0 < Real.sqrt (Vb P g):=Real.sqrt_pos.mpr hg
 have hsq:((∑ j,P i j*g j)/Real.sqrt (Vb P g))^2<=M^2:=by
  rw [div_pow,Real.sq_sqrt hg.le,div_le_iff₀ hg];have h1:P i i*Vb P g<=M*Vb P g:=mul_le_mul_of_nonneg_right hPii hg.le
  have h2:M<=M^2:=by nlinarith only [hM1]
  have h3:M*Vb P g<=M^2*Vb P g:=mul_le_mul_of_nonneg_right h2 hg.le;linarith only [hcs,h1,h3]
 have hsr:=Real.sqrt_le_sqrt hsq
 rwa [Real.sqrt_sq_eq_abs,Real.sqrt_sq (by linarith only [hM1]:0<=M)] at hsr
lemma Qs {m:ℕ} (hm:3<=m) {c:ℝ} {P:Fin m->Fin m->ℝ}
  (hP:Wr m c P) (g:Fin m->ℝ) (hg:0 < Vb P g) :
  let s:=Real.sqrt (Vb P g)
  let b:Fin m->ℝ:=fun i=>(∑ j,P i j*g j)/s
  let α0:ℝ:=(m:ℝ)^2/((m:ℝ)^2 - 1)
  let Pex0:Fin m->Fin m->ℝ:=fun i j=>α0*(P i j - (2/((m:ℝ)+1))*b i*b j)
  Xa Pex0 ∧
  (∀ v,(1/2:ℝ)*Vb P v<=Vb Pex0 v) ∧
  (∀ v,Vb Pex0 v<=α0*Vb P v) ∧
  Matrix.det (Matrix.of Pex0)=α0^m*(1 - 2/((m:ℝ)+1))*Matrix.det (Matrix.of P) ∧
  (∀ z y u:Fin m->ℝ,(∀ i,∑ j,P i j*u j=y i - z i)->Vb P u<=1 ->
   ∑ i,g i*(y i - z i)<=0 ->
   ∃ u':Fin m->ℝ,(∀ i,∑ j,Pex0 i j*u' j=y i - (z i - (1/((m:ℝ)+1))*b i)) ∧
    Vb Pex0 u'<=1):=by
 intro s b α0 Pex0
 have hm_r:(3:ℝ)<=(m:ℝ):=by exact_mod_cast hm
 have hm1_pos:(0:ℝ) < (m:ℝ) - 1:=by linarith only [hm_r]
 have hmp1_pos:(0:ℝ) < (m:ℝ)+1:=by linarith only [hm_r]
 have hm2m1_pos:(0:ℝ) < (m:ℝ)^2 - 1:=by nlinarith only [hm_r]
 have hα0_pos:0 < α0:=div_pos (by nlinarith only [hm_r]) hm2m1_pos
 have hs_pos:0 < s:=Real.sqrt_pos.mpr hg
 have hs_sq:s^2=Vb P g:=Real.sq_sqrt hg.le
 have hSym:Xa Pex0:=fun i j=>by simp only [Pex0,hP.1 i j]; ring
 have hQ_eq:∀ v:Fin m->ℝ,Vb Pex0 v=α0*(Vb P v - (2/((m:ℝ)+1))*(∑ i,b i*v i)^2):=by
  intro v;unfold Vb; simp only [Pex0]
  have h1:∀ i:Fin m,∑ j:Fin m,v i*(α0*(P i j - 2/((m:ℝ)+1)*b i*b j))*v j =
    α0*((∑ j:Fin m,v i*P i j*v j) - (2/((m:ℝ)+1))*(b i*v i)*(∑ j:Fin m,b j*v j)):=by
   intro i;rw [mul_sum,← sum_sub_distrib,mul_sum]
   refine sum_congr rfl (fun j _=>by ring)
  simp only [h1,← mul_sum,sum_sub_distrib,← sum_mul,sq];ring
 have hbv_cs:∀ v:Fin m->ℝ,(∑ i,b i*v i)^2<=Vb P v:=by
  intro v;have hcs:=Ws hP.1 (Vr hP) g v
  have hcross:∑ i,b i*v i=(∑ a,∑ d,g a*P a d*v d)/s:=by
   simp only [b,div_mul_eq_mul_div,← sum_div];congr 1;rw [sum_comm];refine sum_congr rfl (fun i _=>?_);rw [sum_mul]
   exact sum_congr rfl (fun j _=>by rw [hP.1 j i]; ring)
  rw [hcross,div_pow,hs_sq,div_le_iff₀ hg];linarith only [hcs]
 have hLow:∀ v:Fin m->ℝ,(1/2:ℝ)*Vb P v<=Vb Pex0 v:=by
  intro v;rw [hQ_eq v]
  have h1:Vb P v - 2/((m:ℝ)+1)*(∑ i,b i*v i)^2 ≥ (1 - 2/((m:ℝ)+1))*Vb P v:=by
   have h2:=mul_le_mul_of_nonneg_left (hbv_cs v) (by positivity:(0:ℝ)<=2/((m:ℝ)+1));linarith only [h2]
  have hcoeff:(1/2:ℝ)<=α0*(1 - 2/((m:ℝ)+1)):=by
   have heq:α0*(1 - 2/((m:ℝ)+1))=(m:ℝ)^2/((m:ℝ)+1)^2:=by
    dsimp only [α0]; field_simp [hm2m1_pos.ne',hmp1_pos.ne']; ring
   rw [heq,div_le_div_iff₀ (by norm_num) (by positivity)];nlinarith only [hm_r]
  have hqv:0<=Vb P v:=(Vr hP).2 v;have h2:=mul_le_mul_of_nonneg_left h1 hα0_pos.le;have h3:=mul_le_mul_of_nonneg_right hcoeff hqv;linarith only [h2,h3]
 have hUp:∀ v:Fin m->ℝ,Vb Pex0 v<=α0*Vb P v:=by
  intro v; rw [hQ_eq v]
  have h1:0<=2/((m:ℝ)+1)*(∑ i,b i*v i)^2:=by positivity
  nlinarith only [h1,hα0_pos]
 have hDet:Matrix.det (Matrix.of Pex0)=α0^m*(1 - 2/((m:ℝ)+1))*Matrix.det (Matrix.of P):=by
  have hsmul:Matrix.of Pex0=α0 • Matrix.of (fun i j=>P i j - (2/((m:ℝ)+1))*b i*b j):=by
   ext i j; simp [Pex0]
  rw [hsmul,Matrix.det_smul,Fintype.card_fin,Kw (by omega) hP g hg (2/((m:ℝ)+1))];ring
 refine ⟨hSym,hLow,hUp,hDet,?_⟩
 intro z y u hu_eq hu_q hgy_le
 set tval:ℝ:=(∑ i,g i*(y i - z i))/s
 have hbu:∑ j,b j*u j=tval:=by
  simp only [b,tval,div_mul_eq_mul_div,← sum_div];congr 1
  trans ∑ j,∑ k,P j k*g k*u j
  · refine sum_congr rfl (fun j _=>sum_mul _ _ _)
  ·
   rw [sum_comm];refine sum_congr rfl (fun k _=>?_);rw [← hu_eq k,mul_sum]
   exact sum_congr rfl (fun j _=>by rw [hP.1 j k]; ring)
 have hbg:∑ j,b j*g j=s:=by
  simp only [b,div_mul_eq_mul_div,← sum_div]
  have hnum:∑ j,(∑ k,P j k*g k)*g j=Vb P g:=by
   unfold Vb;refine sum_congr rfl (fun j _=>?_);rw [sum_mul]
   exact sum_congr rfl (fun k _=>by ring)
  rw [hnum,← hs_sq,sq,mul_div_cancel_right₀ _ hs_pos.ne']
 have ht_hi:tval<=0:=div_nonpos_of_nonpos_of_nonneg hgy_le hs_pos.le
 have ht_lo:-1<=tval:=by
  have hcs:=Ws hP.1 (Vr hP) g u
  have hcross:∑ i,∑ j,g i*P i j*u j=∑ i,g i*(y i - z i):=by
   refine sum_congr rfl (fun i _=>?_);rw [← hu_eq i,mul_sum]
   exact sum_congr rfl (fun j _=>by ring)
  rw [hcross] at hcs
  have htsq:tval^2<=1:=by
   dsimp only [tval]; rw [div_pow,hs_sq,div_le_one hg];nlinarith only [hcs,hu_q,hg]
  nlinarith only [htsq]
 let γ:ℝ:=(1+2*tval)/(((m:ℝ) - 1)*s)
 let u':Fin m->ℝ:=fun i=>(1/α0)*(u i+γ*g i)
 have hu'_eq:∀ i,∑ j,Pex0 i j*u' j=y i - (z i - (1/((m:ℝ)+1))*b i):=by
  intro i
  have h1:∀ j,Pex0 i j*u' j=(P i j - (2/((m:ℝ)+1))*b i*b j)*(u j+γ*g j):=fun j=>by
   simp only [Pex0,u']; field_simp [hα0_pos.ne']
  simp only [h1]
  have hsplit:∀ j,(P i j - (2/((m:ℝ)+1))*b i*b j)*(u j+γ*g j) =
    P i j*u j+γ*(P i j*g j) - (2/((m:ℝ)+1))*b i*(b j*u j) -
    ((2/((m:ℝ)+1))*b i*γ)*(b j*g j):=fun j=>by ring
  simp only [hsplit,sum_sub_distrib,sum_add_distrib,← mul_sum,hu_eq i,hbu,hbg]
  have hPg:∑ j,P i j*g j=s*b i:=by
   dsimp only [b]; field_simp [hs_pos.ne']
  rw [hPg];dsimp only [γ];field_simp [hm1_pos.ne',hmp1_pos.ne',hs_pos.ne'];ring
 refine ⟨u',hu'_eq,?_⟩
 have hq':Vb Pex0 u'=∑ i,u' i*(y i - (z i - (1/((m:ℝ)+1))*b i)):=by
  unfold Vb;refine sum_congr rfl (fun i _=>?_);rw [← hu'_eq i,mul_sum]
  exact sum_congr rfl (fun j _=>by ring)
 rw [hq']
 have hsum_exp:∑ i,u' i*(y i - (z i - (1/((m:ℝ)+1))*b i)) =
   (1/α0)*(Vb P u+(1/((m:ℝ)+1))*tval+γ*s*(tval+1/((m:ℝ)+1))):=by
  have hqP:∑ i,u i*(y i - z i)=Vb P u:=by
   unfold Vb;refine sum_congr rfl (fun i _=>?_);rw [← hu_eq i,mul_sum]
   exact sum_congr rfl (fun j _=>by ring)
  have hgy:∑ i,g i*(y i - z i)=s*tval:=by
   dsimp only [tval]; field_simp [hs_pos.ne']
  have h1:∀ i,u' i*(y i - (z i - (1/((m:ℝ)+1))*b i)) =
    (1/α0)*(u i*(y i - z i)+(1/((m:ℝ)+1))*(b i*u i) +
     γ*(g i*(y i - z i))+(γ*(1/((m:ℝ)+1)))*(b i*g i)):=fun i=>by
   simp only [u']; ring
  simp only [h1,← mul_sum,sum_add_distrib,hqP,hbu,hgy,hbg];ring
 rw [hsum_exp]
 have halg:(1/α0)*(1+(1/((m:ℝ)+1))*tval+γ*s*(tval+1/((m:ℝ)+1))) =
   1+2*((m:ℝ)+1)/(m:ℝ)^2*(tval*(1+tval)):=by
  dsimp only [α0,γ];field_simp [hm1_pos.ne',hmp1_pos.ne',hm2m1_pos.ne',hs_pos.ne',(show (m:ℝ)≠0 by linarith only [hm_r])];ring
 have h1:(1/α0)*(Vb P u+(1/((m:ℝ)+1))*tval+γ*s*(tval+1/((m:ℝ)+1))) <=
   (1/α0)*(1+(1/((m:ℝ)+1))*tval+γ*s*(tval+1/((m:ℝ)+1))):=by
  have hinv_pos:0 < 1/α0:=div_pos zero_lt_one hα0_pos;nlinarith only [hu_q,hinv_pos]
 rw [halg] at h1
 have hprod_le:tval*(1+tval)<=0:=by nlinarith only [ht_lo,ht_hi]
 have hcoeff_nn:0<=2*((m:ℝ)+1)/(m:ℝ)^2:=by positivity
 nlinarith only [h1,hprod_le,hcoeff_nn]
lemma Q3 {m:ℕ} (hm:3<=m) :
  (1+1/(8*(m:ℝ)^2))^m*(((m:ℝ)^2/((m:ℝ)^2 - 1))^m*(1 - 2/((m:ℝ)+1))) <=
   1 - 1/(4*(m:ℝ)):=by
 by_cases hm6:6<=m
 ·
  have hm_r:(6:ℝ)<=(m:ℝ):=by exact_mod_cast hm6
  have hm_pos:(0:ℝ) < (m:ℝ):=by linarith only [hm_r]
  have hm2m1:(0:ℝ) < (m:ℝ)^2 - 1:=by nlinarith only [hm_r]
  have hbase:(1+1/(8*(m:ℝ)^2))*((m:ℝ)^2/((m:ℝ)^2 - 1))<=1+3/(2*(m:ℝ)^2):=by
   have heq:(m:ℝ)^2/((m:ℝ)^2 - 1)=1+1/((m:ℝ)^2 - 1):=by
    field_simp [hm2m1.ne']; ring
   rw [heq]
   have h1:1/((m:ℝ)^2 - 1)<=9/(8*(m:ℝ)^2):=by
    rw [div_le_div_iff₀ hm2m1 (by positivity)]; nlinarith only [hm_r]
   have h2:(1+1/(8*(m:ℝ)^2))*(1+1/((m:ℝ)^2 - 1)) <=
     (1+1/(8*(m:ℝ)^2))*(1+9/(8*(m:ℝ)^2)) :=
    mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity)
   have h3:(1+1/(8*(m:ℝ)^2))*(1+9/(8*(m:ℝ)^2))<=1+3/(2*(m:ℝ)^2):=by
    have hsq:1/(8*(m:ℝ)^2)*(9/(8*(m:ℝ)^2))<=2/(8*(m:ℝ)^2):=by
     have h4:9/(8*(m:ℝ)^2)<=2:=by rw [div_le_iff₀ (by positivity)]; nlinarith only [hm_r]
     have h5:(0:ℝ)<=1/(8*(m:ℝ)^2):=by positivity
     have h6:1/(8*(m:ℝ)^2)*(9/(8*(m:ℝ)^2))<=1/(8*(m:ℝ)^2)*2 :=
      mul_le_mul_of_nonneg_left h4 h5
     have h7:1/(8*(m:ℝ)^2)*2=2/(8*(m:ℝ)^2):=by ring
     linarith only [h6,h7]
    have h6:(1+1/(8*(m:ℝ)^2))*(1+9/(8*(m:ℝ)^2)) =
      1+10/(8*(m:ℝ)^2)+1/(8*(m:ℝ)^2)*(9/(8*(m:ℝ)^2)):=by ring
    have h7:10/(8*(m:ℝ)^2)+2/(8*(m:ℝ)^2)=3/(2*(m:ℝ)^2):=by ring
    linarith only [hsq,h6,h7]
   exact h2.trans h3
  set x:ℝ:=3/(2*(m:ℝ)^2)
  have hx_nn:0<=x:=by positivity
  have hx_le1:x<=1:=by dsimp only [x]; rw [div_le_one (by positivity)]; nlinarith only [hm_r]
  have hmx:(m:ℝ)*x=3/(2*(m:ℝ)):=by dsimp only [x]; field_simp [hm_pos.ne']
  have h1mx_pos:0 < 1 - (m:ℝ)*x:=by
   rw [hmx]; have:3/(2*(m:ℝ)) < 1:=by rw [div_lt_one (by positivity)]; linarith only [hm_r]
   linarith only [this]
  have hbern:1 - (m:ℝ)*x<=(1 - x)^m:=by
   have h:=one_add_mul_le_pow (by linarith only [hx_le1]:(-2:ℝ)<=-x) m
   have h1:(1:ℝ)+-x=1 - x:=by ring
   have h2:(1:ℝ)+(m:ℝ)*-x=1 - (m:ℝ)*x:=by ring
   rw [h1,h2] at h; exact h
  have hprod1:(1+x)^m*(1 - x)^m<=1:=by
   rw [← mul_pow]
   have h1:(1+x)*(1 - x)=1 - x^2:=by ring
   rw [h1];exact pow_le_one₀ (by nlinarith only [hx_nn,hx_le1]) (by nlinarith only [hx_nn])
  have hpow_le:(1+x)^m<=1/(1 - (m:ℝ)*x):=by
   rw [le_div_iff₀ h1mx_pos];have h1:=mul_le_mul_of_nonneg_left hbern (pow_nonneg (by linarith only [hx_nn]:0<=1+x) m);exact h1.trans hprod1
  have hcomb:(1+1/(8*(m:ℝ)^2))^m*((m:ℝ)^2/((m:ℝ)^2 - 1))^m<=1/(1 - 3/(2*(m:ℝ))):=by
   rw [← mul_pow,← hmx];exact (pow_le_pow_left₀ (by positivity) hbase m).trans hpow_le
  have hstep1:(1+1/(8*(m:ℝ)^2))^m*(((m:ℝ)^2/((m:ℝ)^2 - 1))^m*(1 - 2/((m:ℝ)+1))) <=
    (1/(1 - 3/(2*(m:ℝ))))*(1 - 2/((m:ℝ)+1)):=by
   have hfac_nn:0<=1 - 2/((m:ℝ)+1):=by
    have:2/((m:ℝ)+1)<=1:=by rw [div_le_one (by positivity)]; linarith only [hm_r]
    linarith only [this]
   have h:=mul_le_mul_of_nonneg_right hcomb hfac_nn;linarith only [h]
  refine hstep1.trans ?_
  have hden_pos:0 < 1 - 3/(2*(m:ℝ)):=by rw [← hmx]; exact h1mx_pos
  rw [one_div,inv_mul_le_iff₀ hden_pos]
  have hmp1_pos:(0:ℝ) < (m:ℝ)+1:=by positivity
  have heq1:(1 - 2/((m:ℝ)+1))*(4*(m:ℝ)*((m:ℝ)+1)*(2*(m:ℝ))) =
    8*(m:ℝ)^3 - 8*(m:ℝ)^2:=by field_simp [hmp1_pos.ne',hm_pos.ne']; ring
  have heq2:(1 - 3/(2*(m:ℝ)))*(1 - 1/(4*(m:ℝ)))*(4*(m:ℝ)*((m:ℝ)+1)*(2*(m:ℝ))) =
    8*(m:ℝ)^3 - 6*(m:ℝ)^2 - 11*(m:ℝ)+3:=by field_simp [hmp1_pos.ne',hm_pos.ne']; ring
  have hpos_mul:(0:ℝ) < 4*(m:ℝ)*((m:ℝ)+1)*(2*(m:ℝ)):=by positivity
  rw [← mul_le_mul_iff_of_pos_right hpos_mul,heq1,heq2]
  nlinarith only [hm_r]
 ·
  have hcases:m=3∨m=4∨m=5:=by omega
  rcases hcases with rfl | rfl | rfl<;>norm_num
lemma Z2 {m:ℕ} (hm:3<=m) {c M:ℝ} (hc:0 < c) (hM1:1<=M) (hcM:c<=M)
  {P P':Fin m->Fin m->ℝ} {z z' g:Fin m->ℝ}
  (hP:Wr m c P) (hM:∀ v,Vb P v<=M*∑ i,(v i)^2) (hg:0 < Vb P g)
  (hSym':Xa P')
  (hP_err:∀ i j,|P' i j - (1+1/(16*(m:ℝ)^2)) *
   (((m:ℝ)^2/((m:ℝ)^2 - 1))*(P i j - (2/((m:ℝ)+1)) *
    ((∑ k,P i k*g k)/Real.sqrt (Vb P g))*((∑ k,P j k*g k)/Real.sqrt (Vb P g))))| <=
   c/(64*(m:ℝ)^3))
  (hz_err:∀ i,|z' i - (z i - (1/((m:ℝ)+1))*((∑ k,P i k*g k)/Real.sqrt (Vb P g)))| <=
   min 1 c/(256*(m:ℝ)^3)) :
  Wr m ((1/3:ℝ)*c) P' ∧
  (∀ v,Vb P' v<=2*M*∑ i,(v i)^2) ∧
  Matrix.det (Matrix.of P')<=(1 - 1/(4*(m:ℝ)))*Matrix.det (Matrix.of P) ∧
  (∀ y u:Fin m->ℝ,(∀ i,∑ j,P i j*u j=y i - z i)->Vb P u<=1 ->
   ∑ i,g i*(y i - z i)<=0 ->
   ∃ v:Fin m->ℝ,(∀ i,∑ j,P' i j*v j=y i - z' i)∧Vb P' v<=1):=by
 have hm_r:(3:ℝ)<=(m:ℝ):=by exact_mod_cast hm
 set s:=Real.sqrt (Vb P g)
 set b:Fin m->ℝ:=fun i=>(∑ k,P i k*g k)/s
 set α0:ℝ:=(m:ℝ)^2/((m:ℝ)^2 - 1)
 set Pex0:Fin m->Fin m->ℝ:=fun i j=>α0*(P i j - (2/((m:ℝ)+1))*b i*b j)
 set Pex:Fin m->Fin m->ℝ:=fun i j=>(1+1/(16*(m:ℝ)^2))*Pex0 i j
 set zex:Fin m->ℝ:=fun i=>z i - (1/((m:ℝ)+1))*b i
 obtain ⟨hSym0,hLow0,hUp0,hDet0,hEll0⟩:=Qs hm hP g hg
 have hQ_ex:∀ v,Vb Pex v=(1+1/(16*(m:ℝ)^2))*Vb Pex0 v:=by
  intro v; unfold Vb; simp only [Pex];rw [mul_sum]; refine sum_congr rfl (fun i _=>?_)
  rw [mul_sum]; exact sum_congr rfl (fun j _=>by ring)
 have hQ_pert:∀ v,|Vb P' v - Vb Pex v|<=c/(64*(m:ℝ)^2)*∑ i,(v i)^2:=by
  intro v
  have hdiff:Vb P' v - Vb Pex v=∑ i,∑ j,v i*(P' i j - Pex i j)*v j:=by
   unfold Vb; rw [← sum_sub_distrib];refine sum_congr rfl (fun i _=>?_)
   rw [← sum_sub_distrib]; exact sum_congr rfl (fun j _=>by ring)
  rw [hdiff]
  have hcs:(∑ i:Fin m,|v i|)^2<=(m:ℝ)*∑ i:Fin m,(v i)^2:=by
   have h:=sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin m)) (fun _=>(1:ℝ)) (fun i=>|v i|)
   simpa [sq_abs] using h
  calc
   _<=∑ i,∑ j,|v i*(P' i j - Pex i j)*v j| :=
     (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _=>abs_sum_le_sum_abs _ _))
   _<=∑ i,∑ j,(c/(64*(m:ℝ)^3))*(|v i| * |v j|):=by
    refine sum_le_sum (fun i _=>sum_le_sum (fun j _=>?_));rw [abs_mul,abs_mul]
    calc
     |v i| * |P' i j - Pex i j| * |v j|
     _<=|v i| * (c/(64*(m:ℝ)^3))*|v j| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP_err i j) (abs_nonneg _)) (abs_nonneg _)
     _=(c/(64*(m:ℝ)^3))*(|v i| * |v j|):=by ring
   _=(c/(64*(m:ℝ)^3))*(∑ i,|v i|)^2:=by
    rw [sq,sum_mul,mul_sum]; refine sum_congr rfl (fun i _=>?_);simp only [mul_sum]
   _<=(c/(64*(m:ℝ)^3))*((m:ℝ)*∑ i,(v i)^2) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
   _=c/(64*(m:ℝ)^2)*∑ i,(v i)^2:=by
    field_simp [(by linarith only [hm_r]:(m:ℝ)≠0)]
 have hQ0_lb:∀ v,(1/2:ℝ)*c*∑ i,(v i)^2<=Vb Pex0 v:=by
  intro v;have h1:=hP.2.2 v; have h2:=hLow0 v;linarith only [h1,h2]
 have hLoew_lo:∀ v,(1+1/(32*(m:ℝ)^2))*Vb Pex0 v<=Vb P' v:=by
  intro v;have h1:=(abs_le.mp (hQ_pert v)).1;have h2:=hQ_ex v
  have h3:c/(64*(m:ℝ)^2)*∑ i,(v i)^2<=(1/(32*(m:ℝ)^2))*Vb Pex0 v:=by
   have h4:=mul_le_mul_of_nonneg_left (hQ0_lb v) (by positivity:(0:ℝ)<=1/(32*(m:ℝ)^2))
   have heq:1/(32*(m:ℝ)^2)*((1/2:ℝ)*c*∑ i,(v i)^2)=c/(64*(m:ℝ)^2)*∑ i,(v i)^2:=by ring
   linarith only [h4,heq]
  have hsplit:(1+1/(16*(m:ℝ)^2))*Vb Pex0 v - 1/(32*(m:ℝ)^2)*Vb Pex0 v =
    (1+1/(32*(m:ℝ)^2))*Vb Pex0 v:=by ring
  linarith only [h1,h2,h3,hsplit]
 have hPD':Wr m ((1/3:ℝ)*c) P':=by
  refine ⟨hSym',by positivity,fun v=>?_⟩;have h1:=hLoew_lo v;have h2:=hQ0_lb v;have h3:(0:ℝ)<=∑ i,(v i)^2:=sum_nonneg (fun _ _=>sq_nonneg _)
  have h4:(1/3:ℝ)*c*∑ i,(v i)^2<=Vb Pex0 v:=by nlinarith only [h2,hc,h3]
  have hq0_nn:0<=Vb Pex0 v:=by nlinarith only [h2,hc,h3]
  have h5:(0:ℝ)<=1/(32*(m:ℝ)^2):=by positivity
  nlinarith only [h1,h4,h5,hq0_nn]
 have hUp':∀ v,Vb P' v<=2*M*∑ i,(v i)^2:=by
  intro v;have h1:=(abs_le.mp (hQ_pert v)).2;have h2:=hQ_ex v;have h3:=hUp0 v;have h4:=hM v
  have hα_le:(1+1/(16*(m:ℝ)^2))*α0<=3/2:=by
   have hm2m1:(0:ℝ) < (m:ℝ)^2 - 1:=by nlinarith only [hm_r]
   have hα0_le:α0<=9/8:=by
    dsimp only [α0]; rw [div_le_div_iff₀ hm2m1 (by norm_num)]; nlinarith only [hm_r]
   have h16_le:1+1/(16*(m:ℝ)^2)<=4/3:=by
    have:1/(16*(m:ℝ)^2)<=1/3:=by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hm_r]
    linarith only [this]
   have hα0_nn:0<=α0:=by dsimp only [α0]; exact div_nonneg (sq_nonneg _) hm2m1.le
   nlinarith only [hα0_le,h16_le,hα0_nn]
  have h5:(0:ℝ)<=∑ i,(v i)^2:=sum_nonneg (fun _ _=>sq_nonneg _)
  have h6:c/(64*(m:ℝ)^2)<=M/2:=by
   have:1/(64*(m:ℝ)^2)<=1/2:=by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hm_r]
   have heq:c/(64*(m:ℝ)^2)=c*(1/(64*(m:ℝ)^2)):=by ring
   rw [heq]; nlinarith only [this,hc,hcM]
  have h7:(1+1/(16*(m:ℝ)^2))*Vb Pex0 v<=(3/2)*M*∑ i,(v i)^2:=by
   have hqv:0<=Vb P v:=(Vr hP).2 v
   have h16_nn:0<=1+1/(16*(m:ℝ)^2):=by positivity
   have ha:(1+1/(16*(m:ℝ)^2))*Vb Pex0 v<=(1+1/(16*(m:ℝ)^2))*(α0*Vb P v) :=
    mul_le_mul_of_nonneg_left h3 h16_nn
   have hb:(1+1/(16*(m:ℝ)^2))*(α0*Vb P v)<=(3/2)*Vb P v:=by
    have heq:(1+1/(16*(m:ℝ)^2))*(α0*Vb P v)=((1+1/(16*(m:ℝ)^2))*α0)*Vb P v:=by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right hα_le hqv
   linarith only [ha,hb,h4]
  nlinarith only [h1,h2,h7,h6,h5]
 have hDet':Matrix.det (Matrix.of P')<=(1 - 1/(4*(m:ℝ)))*Matrix.det (Matrix.of P):=by
  let γ:ℝ:=1+1/(8*(m:ℝ)^2);let γP0:Fin m->Fin m->ℝ:=fun i j=>γ*Pex0 i j
  have hLoew_hi:∀ v,Vb P' v<=Vb γP0 v:=by
   intro v;have h1:=(abs_le.mp (hQ_pert v)).2;have h2:=hQ_ex v
   have h3:c/(64*(m:ℝ)^2)*∑ i,(v i)^2<=(1/(32*(m:ℝ)^2))*Vb Pex0 v:=by
    have h4:=mul_le_mul_of_nonneg_left (hQ0_lb v) (by positivity:(0:ℝ)<=1/(32*(m:ℝ)^2))
    have heq:1/(32*(m:ℝ)^2)*((1/2:ℝ)*c*∑ i,(v i)^2)=c/(64*(m:ℝ)^2)*∑ i,(v i)^2:=by ring
    linarith only [h4,heq]
   have hγ_q:Vb γP0 v=γ*Vb Pex0 v:=by
    unfold Vb; simp only [γP0]; rw [mul_sum];refine sum_congr rfl (fun i _=>?_); rw [mul_sum]
    exact sum_congr rfl (fun j _=>by ring)
   rw [hγ_q];have hq0_nn:0<=Vb Pex0 v:=(mul_nonneg (by norm_num:(0:ℝ)<=1/2) ((Vr hP).2 v)).trans (hLow0 v)
   have hcoeff:1+1/(16*(m:ℝ)^2)+1/(32*(m:ℝ)^2)<=γ:=by
    dsimp only [γ]
    have hpos:(0:ℝ)<=1/(32*(m:ℝ)^2):=by positivity
    have h16:1/(16*(m:ℝ)^2)+1/(32*(m:ℝ)^2)=3/(32*(m:ℝ)^2):=by ring
    have h8:1/(8*(m:ℝ)^2)=4/(32*(m:ℝ)^2):=by ring
    have h34:3/(32*(m:ℝ)^2)=3*(1/(32*(m:ℝ)^2)):=by ring
    have h44:4/(32*(m:ℝ)^2)=4*(1/(32*(m:ℝ)^2)):=by ring
    linarith only [hpos,h16,h8,h34,h44]
   nlinarith only [h1,h2,h3,hq0_nn,hcoeff]
  have hSymγ:Xa γP0:=fun i j=>by dsimp only [γP0]; congr 1; exact hSym0 i j
  have hdet_le:=Yx m ((1/3:ℝ)*c) P' γP0 hPD' hSymγ hLoew_hi
  have hdet_γ:Matrix.det (Matrix.of γP0)=γ^m*Matrix.det (Matrix.of Pex0):=by
   have hsmul:Matrix.of γP0=γ • Matrix.of Pex0:=by ext i j; simp [γP0]
   rw [hsmul,Matrix.det_smul,Fintype.card_fin]
  rw [hdet_γ,hDet0] at hdet_le;have hdetP_pos:0 < Matrix.det (Matrix.of P):=Jd hP;have hvol:=Q3 hm;have hmul:=mul_le_mul_of_nonneg_right hvol hdetP_pos.le
  have heq:γ^m*(α0^m*(1 - 2/((m:ℝ)+1))*Matrix.det (Matrix.of P)) =
    (1+1/(8*(m:ℝ)^2))^m*(((m:ℝ)^2/((m:ℝ)^2 - 1))^m*(1 - 2/((m:ℝ)+1))) *
     Matrix.det (Matrix.of P):=by ring
  linarith only [hdet_le,hmul,heq]
 refine ⟨hPD',hUp',hDet',?_⟩
 intro y u hu_eq hu_q hgy_le
 obtain ⟨u',hu'_eq,hu'_q⟩:=hEll0 z y u hu_eq hu_q hgy_le
 obtain ⟨v0,hv0_eq⟩:=Jc hPD' (fun i=>y i - zex i)
 obtain ⟨v1,hv1_eq⟩:=Jc hPD' (fun i=>zex i - z' i)
 let v:Fin m->ℝ:=fun i=>v0 i+v1 i
 have hv_eq:∀ i,∑ j,P' i j*v j=y i - z' i:=by
  intro i
  have h1:∑ j,P' i j*v j=(∑ j,P' i j*v0 j)+(∑ j,P' i j*v1 j):=by
   rw [← sum_add_distrib]; exact sum_congr rfl (fun j _=>by simp only [v]; ring)
  rw [h1,hv0_eq i,hv1_eq i]; ring
 refine ⟨v,hv_eq,?_⟩
 set ρ:ℝ:=1+1/(32*(m:ℝ)^2)
 have hρ_pos:0 < ρ:=by positivity
 let ρP0:Fin m->Fin m->ℝ:=fun i j=>ρ*Pex0 i j
 have hSymρ:Xa ρP0:=fun i j=>by dsimp only [ρP0]; congr 1; exact hSym0 i j
 have hPSDρ:Yj ρP0:=⟨hSymρ,fun w=>by
  have h1:Vb ρP0 w=ρ*Vb Pex0 w:=by
   unfold Vb; simp only [ρP0]; rw [mul_sum]
   refine sum_congr rfl (fun i _=>?_); rw [mul_sum]
   exact sum_congr rfl (fun j _=>by ring)
  rw [h1]; exact mul_nonneg hρ_pos.le ((mul_nonneg (by norm_num:(0:ℝ)<=1/2) ((Vr hP).2 w)).trans (hLow0 w))⟩
 have hLoew_ρ:∀ w,Vb ρP0 w<=Vb P' w:=by
  intro w
  have h1:Vb ρP0 w=ρ*Vb Pex0 w:=by
   unfold Vb; simp only [ρP0]; rw [mul_sum];refine sum_congr rfl (fun i _=>?_); rw [mul_sum]
   exact sum_congr rfl (fun j _=>by ring)
  rw [h1]; exact hLoew_lo w
 let u0:Fin m->ℝ:=fun i=>(1/ρ)*u' i
 have hu0_eq:∀ i,∑ j,ρP0 i j*u0 j=y i - zex i:=by
  intro i; rw [← hu'_eq i];refine sum_congr rfl (fun j _=>?_);dsimp only [ρP0,u0]
  have hmul:ρ*Pex0 i j*(1/ρ*u' j)=(ρ*(1/ρ))*(Pex0 i j*u' j):=by ring
  rw [hmul,mul_one_div_cancel hρ_pos.ne',one_mul]
 have hq0_le:Vb P' v0<=1/ρ:=by
  have hle:=Qe hSymρ hPSDρ hLoew_ρ u0 v0 (fun i=>y i - zex i) hu0_eq hv0_eq
  have hu0_q:Vb ρP0 u0=(1/ρ)*Vb Pex0 u':=by
   unfold Vb; simp only [ρP0,u0];rw [mul_sum]; refine sum_congr rfl (fun i _=>?_);rw [mul_sum]; refine sum_congr rfl (fun j _=>?_);field_simp [hρ_pos.ne']
  rw [hu0_q] at hle
  have h1:(1/ρ)*Vb Pex0 u'<=1/ρ:=by
   have hpos:0 < 1/ρ:=div_pos zero_lt_one hρ_pos;nlinarith only [hu'_q,hpos]
  exact hle.trans h1
 have hq1_le:Vb P' v1<=(1/(128*(m:ℝ)^2))^2:=by
  have hq1_eq:Vb P' v1=∑ i,v1 i*(zex i - z' i):=by
   unfold Vb; refine sum_congr rfl (fun i _=>?_)
   rw [← hv1_eq i,mul_sum]; exact sum_congr rfl (fun j _=>by ring)
  have hcs:=sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin m)) v1 (fun i=>zex i - z' i);rw [← hq1_eq] at hcs;have hlb:=hPD'.2.2 v1
  have hdz:∑ i,(zex i - z' i)^2<=(m:ℝ)*(min 1 c/(256*(m:ℝ)^3))^2:=by
   have h1:∑ i:Fin m,(zex i - z' i)^2<=∑ _i:Fin m,(min 1 c/(256*(m:ℝ)^3))^2:=by
    refine sum_le_sum (fun i _=>?_);rw [← sq_abs,abs_sub_comm];exact pow_le_pow_left₀ (abs_nonneg _) (hz_err i) 2
   simpa [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h1
  have hq1_nn:0<=Vb P' v1:=(Vr hPD').2 v1
  have hmin_sq:(min 1 c)^2<=c:=by
   have h1:min 1 c<=1:=min_le_left 1 c;have h2:min 1 c<=c:=min_le_right 1 c;have h3:0<=min 1 c:=le_min zero_le_one hc.le;nlinarith only [h1,h2,h3]
  have hbound:((1/3:ℝ)*c)*Vb P' v1<=((1/3:ℝ)*c)*(1/(128*(m:ℝ)^2))^2:=by
   by_cases hq0:Vb P' v1=0
   · rw [hq0,mul_zero]; positivity
   ·
    have hq_pos:0 < Vb P' v1:=lt_of_le_of_ne hq1_nn (Ne.symm hq0)
    have hstep:((1/3:ℝ)*c)*(Vb P' v1)^2 <=
      Vb P' v1*((m:ℝ)*(min 1 c/(256*(m:ℝ)^3))^2):=by
     have h1:((1/3:ℝ)*c)*(Vb P' v1)^2 <=
       (((1/3:ℝ)*c)*∑ i,(v1 i)^2)*∑ i,(zex i - z' i)^2:=by
      have:=mul_le_mul_of_nonneg_left hcs (by positivity:0<=(1/3:ℝ)*c)
      linarith only [this]
     have h2:(((1/3:ℝ)*c)*∑ i,(v1 i)^2)*∑ i,(zex i - z' i)^2 <=
       Vb P' v1*((m:ℝ)*(min 1 c/(256*(m:ℝ)^3))^2) :=
      mul_le_mul hlb hdz (sum_nonneg (fun _ _=>sq_nonneg _)) hq1_nn
     exact h1.trans h2
    have hdiv:((1/3:ℝ)*c)*Vb P' v1<=(m:ℝ)*(min 1 c/(256*(m:ℝ)^3))^2:=by
     nlinarith only [hstep,hq_pos]
    refine hdiv.trans ?_
    have heq1:(m:ℝ)*(min 1 c/(256*(m:ℝ)^3))^2=(min 1 c)^2/(65536*(m:ℝ)^5):=by
     field_simp [(by linarith only [hm_r]:(m:ℝ)≠0)]; ring
    have heq2:((1/3:ℝ)*c)*(1/(128*(m:ℝ)^2))^2=c/(49152*(m:ℝ)^4):=by
     field_simp [(by linarith only [hm_r]:(m:ℝ)≠0)]; ring
    rw [heq1,heq2,div_le_div_iff₀ (by positivity) (by positivity)]
    have h45:49152*(m:ℝ)^4<=65536*(m:ℝ)^5:=by
     have hm4:(0:ℝ) < (m:ℝ)^4:=by positivity
     nlinarith only [hm_r,hm4]
    have h1:(min 1 c)^2*(49152*(m:ℝ)^4)<=c*(49152*(m:ℝ)^4) :=
     mul_le_mul_of_nonneg_right hmin_sq (by positivity)
    have h2:c*(49152*(m:ℝ)^4)<=c*(65536*(m:ℝ)^5) :=
     mul_le_mul_of_nonneg_left h45 hc.le
    exact h1.trans h2
  nlinarith only [hbound,hc]
 have hq_exp:Vb P' v=Vb P' v0+2*(∑ i,∑ j,v0 i*P' i j*v1 j)+Vb P' v1:=by
  unfold Vb; simp only [v]
  have h1:∀ i,∑ j,(v0 i+v1 i)*P' i j*(v0 j+v1 j) =
    (∑ j,v0 i*P' i j*v0 j)+(∑ j,v0 i*P' i j*v1 j) +
    (∑ j,v1 i*P' i j*v0 j)+(∑ j,v1 i*P' i j*v1 j):=fun i=>by
   simp only [← sum_add_distrib]
   exact sum_congr rfl (fun j _=>by ring)
  simp only [h1,sum_add_distrib]
  have hsym_cross:∑ i,∑ j,v1 i*P' i j*v0 j=∑ i,∑ j,v0 i*P' i j*v1 j:=by
   rw [sum_comm]
   exact sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>by rw [hSym' j i]; ring))
  rw [hsym_cross]; ring
 rw [hq_exp]
 have hcs:=Ws hSym' (Vr hPD') v0 v1
 have hq0_le1:Vb P' v0<=1:=hq0_le.trans (by
  rw [div_le_one hρ_pos]; dsimp only [ρ]; have hpos:(0:ℝ)<=1/(32*(m:ℝ)^2):=by positivity
  linarith only [hpos])
 have hq0_nn:0<=Vb P' v0:=(Vr hPD').2 v0
 have hcross_le:∑ i,∑ j,v0 i*P' i j*v1 j<=1/(128*(m:ℝ)^2):=by
  have h1:(∑ i,∑ j,v0 i*P' i j*v1 j)^2<=(1/(128*(m:ℝ)^2))^2:=by
   have h2:Vb P' v0*Vb P' v1<=1*(1/(128*(m:ℝ)^2))^2 :=
    mul_le_mul hq0_le1 hq1_le ((Vr hPD').2 v1) zero_le_one
   linarith only [hcs,h2]
  have hpos:0<=1/(128*(m:ℝ)^2):=by positivity
  nlinarith only [h1,hpos]
 have hq0_gap:1/ρ<=1 - 1/(33*(m:ℝ)^2):=by
  have heq:1/ρ=32*(m:ℝ)^2/(32*(m:ℝ)^2+1):=by
   dsimp only [ρ]; field_simp [(by positivity:(0:ℝ) < 32*(m:ℝ)^2)]
  rw [heq,le_sub_iff_add_le,div_add_div _ _ (by positivity) (by positivity),div_le_one (by positivity)];nlinarith only [hm_r]
 have h128_sq:(1/(128*(m:ℝ)^2))^2<=1/(128*(m:ℝ)^2):=by
  have hge1:(1:ℝ)<=128*(m:ℝ)^2:=by nlinarith only [hm_r]
  have hle1:1/(128*(m:ℝ)^2)<=1:=div_le_one_of_le₀ hge1 (by positivity)
  have hnn:0<=1/(128*(m:ℝ)^2):=by positivity
  nlinarith only [hle1,hnn]
 have h3_lt:3/(128*(m:ℝ)^2)<=1/(33*(m:ℝ)^2):=by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hm_r]
 have h3_eq:2*(1/(128*(m:ℝ)^2))+1/(128*(m:ℝ)^2)=3/(128*(m:ℝ)^2):=by ring
 linarith only [hq0_le,hq0_gap,hcross_le,hq1_le,h128_sq,h3_lt,h3_eq]
lemma Qt {m K:ℕ} (hm:3<=m) {Rsq r0:ℝ} (hR:1<=Rsq) (hr:0 < r0)
  (hK:(Rsq/r0^2)^m < (2:ℝ)^K) :
  (1 - 1/(4*(m:ℝ)))^(4*m*K)*Rsq^m < r0^(2*m):=by
 have hm_r:(3:ℝ)<=(m:ℝ):=by exact_mod_cast hm
 have hstep:(1 - 1/(4*(m:ℝ)))^(4*m)<=1/2:=by
  have h1:1 - 1/(4*(m:ℝ))=(1+1/(4*(m:ℝ) - 1))⁻¹:=by
   have h4m:(0:ℝ) < 4*(m:ℝ):=by positivity
   have h4m1:(0:ℝ) < 4*(m:ℝ) - 1:=by linarith only [hm_r]
   field_simp [h4m.ne',h4m1.ne']; ring
  rw [h1,inv_pow,show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num];refine inv_anti₀ (by norm_num:(0:ℝ) < 2) ?_
  have h4m1:(0:ℝ) < 4*(m:ℝ) - 1:=by linarith only [hm_r]
  have hbern:=one_add_mul_le_pow (by linarith only [div_pos zero_lt_one h4m1]:(-2:ℝ)<=1/(4*(m:ℝ) - 1)) (4*m)
  have hge2:(2:ℝ)<=1+((4*m:ℕ):ℝ)*(1/(4*(m:ℝ) - 1)):=by
   push_cast
   have:1<=4*(m:ℝ)/(4*(m:ℝ) - 1):=by rw [one_le_div h4m1]; linarith only [hm_r]
   have heq:4*(m:ℝ)*(1/(4*(m:ℝ) - 1))=4*(m:ℝ)/(4*(m:ℝ) - 1):=by ring
   linarith only [this,heq]
  exact hge2.trans hbern
 have hpow:(1 - 1/(4*(m:ℝ)))^(4*m*K)<=(1/2:ℝ)^K:=by
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (by
   have:1/(4*(m:ℝ))<=1:=by rw [div_le_one (by positivity)]; linarith only [hm_r]
   linarith only [this]) _) hstep K
 have h1:(1 - 1/(4*(m:ℝ)))^(4*m*K)*Rsq^m<=(1/2:ℝ)^K*Rsq^m :=
  mul_le_mul_of_nonneg_right hpow (pow_nonneg (by linarith only [hR]) m)
 refine lt_of_le_of_lt h1 ?_
 rw [one_div,inv_pow]
 rw [div_pow,← pow_mul] at hK
 have hr2m:(0:ℝ) < r0^(2*m):=pow_pos hr _
 have h2K:(0:ℝ) < (2:ℝ)^K:=pow_pos (by norm_num) K
 have hK':Rsq^m < (2:ℝ)^K*r0^(2*m):=(div_lt_iff₀ hr2m).mp hK
 rw [inv_mul_lt_iff₀ h2K]
 exact hK'
abbrev Jk (m B:ℕ):ℕ:=m+(1+(m*(1+B)+m*(m*(1+B))))
def Ys {m B:ℕ} (x:Fin m->Bool) (found:Bool)
  (z:Fin m->Fin (1+B)->Bool) (Pmat:Fin m->Fin m->Fin (1+B)->Bool) :
  Fin (Jk m B)->Bool :=
 Fin.append x (Fin.append (fun _:Fin 1=>found) (Fin.append (Vq z) (Vt Pmat)))
def K2 {m B:ℕ} (st:Fin (Jk m B)->Bool):Fin m->Bool :=
 fun e=>st (Fin.castAdd (1+(m*(1+B)+m*(m*(1+B)))) e)
def Xh {m B:ℕ} (st:Fin (Jk m B)->Bool):Bool :=
 st (Fin.natAdd m (Fin.castAdd (m*(1+B)+m*(m*(1+B))) (0:Fin 1)))
def J8 {m B:ℕ} (st:Fin (Jk m B)->Bool):Fin m->Fin (1+B)->Bool :=
 Vl (fun j=>st (Fin.natAdd m (Fin.natAdd 1 (Fin.castAdd (m*(m*(1+B))) j))))
def y2 {m B:ℕ} (st:Fin (Jk m B)->Bool):Fin m->Fin m->Fin (1+B)->Bool :=
 Vm (fun j=>st (Fin.natAdd m (Fin.natAdd 1 (Fin.natAdd (m*(1+B)) j))))
lemma J0 {m B:ℕ} (x:Fin m->Bool) (f:Bool)
  (z:Fin m->Fin (1+B)->Bool) (Pmat:Fin m->Fin m->Fin (1+B)->Bool) :
  K2 (Ys x f z Pmat)=x:=by
 funext e; unfold K2 Ys; simp only [Fin.append_left]
lemma Yz {m B:ℕ} (x:Fin m->Bool) (f:Bool)
  (z:Fin m->Fin (1+B)->Bool) (Pmat:Fin m->Fin m->Fin (1+B)->Bool) :
  Xh (Ys x f z Pmat)=f:=by
 unfold Xh Ys; simp only [Fin.append_right,Fin.append_left]
lemma J1 {m B:ℕ} (x:Fin m->Bool) (f:Bool)
  (z:Fin m->Fin (1+B)->Bool) (Pmat:Fin m->Fin m->Fin (1+B)->Bool) :
  J8 (Ys x f z Pmat)=z:=by
 unfold J8 Ys; simp only [Fin.append_right,Fin.append_left,Vz]
lemma J2 {m B:ℕ} (x:Fin m->Bool) (f:Bool)
  (z:Fin m->Fin (1+B)->Bool) (Pmat:Fin m->Fin m->Fin (1+B)->Bool) :
  y2 (Ys x f z Pmat)=Pmat:=by
 unfold y2 Ys; simp only [Fin.append_right,Wv]
noncomputable def Y0 (N B P:ℕ) (hPB:P<=B)
  (lam0 r0 R0 thresh cStep cBeta cAlpha:Fin (1+B)->Bool)
  (st:Fin (Jk (tri N) B)->Bool):Fin (Jk (tri N) B)->Bool :=
 let x:=K2 st
 let found:=Xh st
 let z:=J8 st
 let Pmat:=y2 st
 let out:=Xd N B P hPB lam0 r0 R0 thresh (Fin.append x (Vq z))
 let feas:=out (Fin.castAdd (tri N*(1+B)) (0:Fin 1))
 let g:=Vl (fun j=>out (Fin.natAdd 1 j))
 let Pg:Fin (tri N)->Fin (1+B)->Bool:=fun i =>
  Yg B (fun j=>Ve B P hPB (Pmat i j) (g j))
 let gPg:=Yg B (fun i=>Ve B P hPB (g i) (Pg i))
 let s:=X3 B P hPB gPg
 let b:Fin (tri N)->Fin (1+B)->Bool:=fun i=>Wc B P hPB (Pg i) s
 let z':Fin (tri N)->Fin (1+B)->Bool:=fun i =>
  Wj (z i) (Ve B P hPB cStep (b i))
 let rawP:Fin (tri N)->Fin (tri N)->Fin (1+B)->Bool:=fun i j =>
  Ve B P hPB cAlpha (Wj (Pmat i j) (Ve B P hPB cBeta (Ve B P hPB (b i) (b j))))
 let P':Fin (tri N)->Fin (tri N)->Fin (1+B)->Bool:=fun i j =>
  if i.1<=j.1 then rawP i j else rawP j i
 let stop:=found || feas
 let zOut:=if stop then z else z'
 let POut:=if stop then Pmat else P'
 Ys x stop zOut POut
lemma Kk (N B P:ℕ) (hPB:P<=B)
  (lam0 r0 R0 thresh cStep cBeta cAlpha:Fin (1+B)->Bool) :
  Comp (Jk (tri N) B) (Jk (tri N) B) (10000*(N+1)^4*(B+1)^3+1000)
   (Y0 N B P hPB lam0 r0 R0 thresh cStep cBeta cAlpha):=by
 let m:=tri N
 let W:=Jk m B
 let w1:=W+(1+m*(1+B))
 have hstX:Comp W m 0 K2:=Comp.proj (fun e=>Fin.castAdd (1+(m*(1+B)+m*(m*(1+B)))) e) (Comp.id W)
 have hstZpack:Comp W (m*(1+B)) 0 (fun st j=>st (Fin.natAdd m (Fin.natAdd 1 (Fin.castAdd (m*(m*(1+B))) j)))) :=
  Comp.proj _ (Comp.id W)
 have hsepIn:Comp W (m+m*(1+B)) 0 (fun st=>Fin.append (K2 st) (Vq (J8 st))) :=
  Comp.ext (fun st j=>by
   dsimp only [J8]; rw [V8]) (Comp.pair hstX hstZpack)
 have hout:=Comp.comp hsepIn (Ko N B P hPB lam0 r0 R0 thresh)
 have hst1:=Comp.pair (Comp.id W) hout
 let w2:=w1+m*(1+B)
 have hp1_P:Comp w1 (m*(m*(1+B))) 0 (fun y j=>y (Fin.castAdd (1+m*(1+B))
   (Fin.natAdd m (Fin.natAdd 1 (Fin.natAdd (m*(1+B)) j))))):=Comp.proj _ (Comp.id w1)
 have hp1_g:Comp w1 (m*(1+B)) 0 (fun y j=>y (Fin.natAdd W (Fin.natAdd 1 j))):=Comp.proj _ (Comp.id w1)
 have hPg:Comp w1 (m*(1+B)) (m*(m*(Yc B+Xf B)+2))
   (fun y=>Vq (fun i:Fin m=>Yg B (fun j:Fin m =>
    Ve B P hPB (y2 (fun a=>y (Fin.castAdd (1+m*(1+B)) a)) i j)
     (Vl (fun a=>y (Fin.natAdd W (Fin.natAdd 1 a))) j)))) :=
  Comp.x9 (fun i=>Comp.v6 (fun j=>Comp.mono (by omega) (Comp.v3 hPB (Comp.v9 i j hp1_P) (Comp.x8 j hp1_g))))
 have hst2:=Comp.pair (Comp.id w1) hPg
 let w3:=w2+(1+B)
 have hp2_g:Comp w2 (m*(1+B)) 0 (fun y j=>y (Fin.castAdd (m*(1+B)) (Fin.natAdd W (Fin.natAdd 1 j)))) :=
  Comp.proj _ (Comp.id w2)
 have hp2_Pg:Comp w2 (m*(1+B)) 0 (fun y j=>y (Fin.natAdd w1 j)):=Comp.proj _ (Comp.id w2)
 have hgPg:Comp w2 (1+B) (m*(Yc B+Xf B)+2)
   (fun y=>Yg B (fun i:Fin m =>
    Ve B P hPB (Vl (fun a=>y (Fin.castAdd (m*(1+B)) (Fin.natAdd W (Fin.natAdd 1 a)))) i)
     (Vl (fun a=>y (Fin.natAdd w1 a)) i))) :=
  Comp.v6 (fun i=>Comp.mono (by omega) (Comp.v3 hPB (Comp.x8 i hp2_g) (Comp.x8 i hp2_Pg)))
 have hs:=Comp.v5 hPB hgPg
 have hst3:=Comp.pair (Comp.id w2) hs
 let w4:=(W+1)+m*(1+B)
 have hp3_st:Comp w3 W 0 (fun y j=>y (Fin.castAdd (1+B) (Fin.castAdd (m*(1+B)) (Fin.castAdd (1+m*(1+B)) j)))) :=
  Comp.proj _ (Comp.id w3)
 have hp3_feas:Comp w3 1 0 (fun y _=>y (Fin.castAdd (1+B) (Fin.castAdd (m*(1+B)) (Fin.natAdd W (Fin.castAdd (m*(1+B)) (0:Fin 1)))))) :=
  Comp.proj _ (Comp.id w3)
 have hp3_Pg:Comp w3 (m*(1+B)) 0 (fun y j=>y (Fin.castAdd (1+B) (Fin.natAdd w1 j))):=Comp.proj _ (Comp.id w3)
 have hp3_s:Comp w3 (1+B) 0 (fun y j=>y (Fin.natAdd w2 j)):=Comp.proj _ (Comp.id w3)
 have hb:Comp w3 (m*(1+B)) (m*Q0 B)
   (fun y=>Vq (fun i:Fin m=>Wc B P hPB
    (Vl (fun a=>y (Fin.castAdd (1+B) (Fin.natAdd w1 a))) i) (fun a=>y (Fin.natAdd w2 a)))) :=
  Comp.x9 (fun i=>Comp.mono (by omega) (Comp.v4 hPB (Comp.x8 i hp3_Pg) hp3_s))
 have hst4:=Comp.pair (Comp.pair hp3_st hp3_feas) hb
 have hp4_x:Comp w4 m 0 (fun y e=>y (Fin.castAdd (m*(1+B)) (Fin.castAdd 1 (Fin.castAdd (1+(m*(1+B)+m*(m*(1+B)))) e)))) :=
  Comp.proj _ (Comp.id w4)
 have hp4_found:Comp w4 1 0 (fun y _=>y (Fin.castAdd (m*(1+B)) (Fin.castAdd 1 (Fin.natAdd m (Fin.castAdd (m*(1+B)+m*(m*(1+B))) (0:Fin 1)))))) :=
  Comp.proj _ (Comp.id w4)
 have hp4_feas:Comp w4 1 0 (fun y _=>y (Fin.castAdd (m*(1+B)) (Fin.natAdd W (0:Fin 1)))) :=
  Comp.proj _ (Comp.id w4)
 have hp4_z:Comp w4 (m*(1+B)) 0 (fun y j=>y (Fin.castAdd (m*(1+B)) (Fin.castAdd 1 (Fin.natAdd m (Fin.natAdd 1 (Fin.castAdd (m*(m*(1+B))) j)))))) :=
  Comp.proj _ (Comp.id w4)
 have hp4_P:Comp w4 (m*(m*(1+B))) 0 (fun y j=>y (Fin.castAdd (m*(1+B)) (Fin.castAdd 1 (Fin.natAdd m (Fin.natAdd 1 (Fin.natAdd (m*(1+B)) j)))))) :=
  Comp.proj _ (Comp.id w4)
 have hp4_b:Comp w4 (m*(1+B)) 0 (fun y j=>y (Fin.natAdd (W+1) j)):=Comp.proj _ (Comp.id w4)
 have hstop:=(Comp.bit hp4_found hp4_feas).2.1
 have hz':Comp w4 (m*(1+B)) (m*(2+Yc B+Xf B))
   (fun y=>Vq (fun i:Fin m=>Wj
    (Vl (fun a=>y (Fin.castAdd (m*(1+B)) (Fin.castAdd 1 (Fin.natAdd m (Fin.natAdd 1 (Fin.castAdd (m*(m*(1+B))) a)))))) i)
    (Ve B P hPB cStep (Vl (fun a=>y (Fin.natAdd (W+1) a)) i)))) :=
  Comp.x9 (fun i=>Comp.mono (by omega) (Comp.w6 (Comp.x8 i hp4_z)
   (Comp.v3 hPB (Comp.const w4 (1+B) cStep) (Comp.x8 i hp4_b))))
 have hP':Comp w4 (m*(m*(1+B))) (m*(m*(4+3*Yc B+Xf B)))
   (fun y=>Vt (fun i j:Fin m =>
    let raw:=fun a d=>Ve B P hPB cAlpha
     (Wj (Vm (fun q=>y (Fin.castAdd (m*(1+B)) (Fin.castAdd 1 (Fin.natAdd m (Fin.natAdd 1 (Fin.natAdd (m*(1+B)) q)))))) a d)
      (Ve B P hPB cBeta (Ve B P hPB (Vl (fun q=>y (Fin.natAdd (W+1) q)) a) (Vl (fun q=>y (Fin.natAdd (W+1) q)) d))))
    if i.1<=j.1 then raw i j else raw j i)):=by
  refine Comp.u1 (fun i j=>?_)
  by_cases hij:i.1<=j.1
  ·
   simp only [hij,↓reduceIte];have hbb:=Comp.v3 hPB (Comp.x8 i hp4_b) (Comp.x8 j hp4_b);have hbbb:=Comp.v3 hPB (Comp.const w4 (1+B) cBeta) hbb;have hsub:=Comp.w6 (Comp.v9 i j hp4_P) hbbb
   exact Comp.mono (by omega) (Comp.v3 hPB (Comp.const w4 (1+B) cAlpha) hsub)
  ·
   simp only [hij,↓reduceIte];have hbb:=Comp.v3 hPB (Comp.x8 j hp4_b) (Comp.x8 i hp4_b);have hbbb:=Comp.v3 hPB (Comp.const w4 (1+B) cBeta) hbb;have hsub:=Comp.w6 (Comp.v9 j i hp4_P) hbbb
   exact Comp.mono (by omega) (Comp.v3 hPB (Comp.const w4 (1+B) cAlpha) hsub)
 have hzOut:=Comp.x6' hstop hp4_z hz'
 have hPOut:=Comp.x6' hstop hp4_P hP'
 have hst5:=Comp.pair hp4_x (Comp.pair hstop (Comp.pair hzOut hPOut))
 have hfull:=Comp.comp hst1 (Comp.comp hst2 (Comp.comp hst3 (Comp.comp hst4 hst5)))
 refine Comp.ext (fun st j=>?_) (Comp.mono ?_ hfull)
 ·
  have hpm_um:∀ v:Fin (tri N*(tri N*(1+B)))->Bool,Vt (Vm v)=v:=fun v=>by
   unfold Vt Vm
   have:(fun i=>Vq (Vl (Vl v i)))=Vl v:=funext (fun i=>V8 _)
   rw [this,V8]
  dsimp only [m,W,w1,w2,w3,w4,Y0,Ys,K2,Xh,J8,y2]
  simp only [Fin.append_left,Fin.append_right,Vz,V8]
  split_ifs
  · simp only [V8,hpm_um]; rfl
  · rfl
 ·
  have hm_le:m<=N*N:=by
   dsimp only [m,tri]
   calc
    N*(N - 1)/2<=N*(N - 1):=Nat.div_le_self _ _
    _<=N*N:=Nat.mul_le_mul_left N (Nat.sub_le N 1)
  zify at hm_le ⊢
  unfold Yc Xf Q0 Kn
  push_cast
  have hN:(0:ℤ)<=N:=Nat.cast_nonneg N
  have hB:(0:ℤ)<=B:=Nat.cast_nonneg B
  have hm:(0:ℤ)<=m:=Nat.cast_nonneg m
  have hN2:(N:ℤ)^2<=(N+1)^2:=by nlinarith only [hN]
  have h1N2:(1:ℤ)<=(N+1)^2:=by nlinarith only [hN]
  have h1N4:(1:ℤ)<=(N+1)^4:=one_le_pow₀ (by linarith only [hN])
  have h1B3:(1:ℤ)<=(B+1)^3:=one_le_pow₀ (by linarith only [hB])
  have hN4:(0:ℤ)<=(N+1)^4:=pow_nonneg (by linarith only [hN]) 4
  have hm2:(m:ℤ)^2<=(N+1)^4:=by
   have:(m:ℤ)^2<=(N:ℤ)^4:=by nlinarith only [hm_le,hm,hN]
   nlinarith only [this,hN2,sq_nonneg (N:ℤ)]
  have hm1:(m:ℤ)<=(N+1)^4:=by nlinarith only [hm_le,hN2,h1N2,sq_nonneg ((N:ℤ)+1)]
  have hB2:(B:ℤ)^2<=(B+1)^3:=by nlinarith only [hB,sq_nonneg (B:ℤ)]
  have hB1:(B:ℤ)<=(B+1)^3:=by nlinarith only [hB,sq_nonneg (B:ℤ)]
  have hB3:(B:ℤ)^3<=(B+1)^3:=by
   have h0:(B:ℤ)^2<=(B+1)^2:=by nlinarith only [hB]
   nlinarith only [h0,hB,sq_nonneg (B:ℤ)]
  have hN4B3:(1:ℤ)<=(N+1)^4*(B+1)^3:=one_le_mul_of_one_le_of_one_le h1N4 h1B3
  have hm2B2:(m:ℤ)^2*(B:ℤ)^2<=(N+1)^4*(B+1)^3:=mul_le_mul hm2 hB2 (sq_nonneg _) hN4
  have hm2B:(m:ℤ)^2*(B:ℤ)<=(N+1)^4*(B+1)^3:=mul_le_mul hm2 hB1 hB hN4
  have hm2_:(m:ℤ)^2<=(N+1)^4*(B+1)^3:=by nlinarith only [hm2,h1B3,hN4]
  have hmB3:(m:ℤ)*(B:ℤ)^3<=(N+1)^4*(B+1)^3:=mul_le_mul hm1 hB3 (pow_nonneg hB 3) hN4
  have hmB2:(m:ℤ)*(B:ℤ)^2<=(N+1)^4*(B+1)^3:=mul_le_mul hm1 hB2 (sq_nonneg _) hN4
  have hmB:(m:ℤ)*(B:ℤ)<=(N+1)^4*(B+1)^3:=mul_le_mul hm1 hB1 hB hN4
  have hm_:(m:ℤ)<=(N+1)^4*(B+1)^3:=by nlinarith only [hm1,h1B3,hN4]
  have hB3_:(B:ℤ)^3<=(N+1)^4*(B+1)^3:=by nlinarith only [hB3,h1N4,pow_nonneg hB 3]
  have hB2_:(B:ℤ)^2<=(N+1)^4*(B+1)^3:=by nlinarith only [hB2,h1N4,sq_nonneg (B:ℤ)]
  have hB1_:(B:ℤ)<=(N+1)^4*(B+1)^3:=by nlinarith only [hB1,h1N4,hB]
  have hmul:∀ a:ℤ,a*((N:ℤ)+1)^4*((B:ℤ)+1)^3=a*(((N:ℤ)+1)^4*((B:ℤ)+1)^3):=fun a=>mul_assoc _ _ _
  simp only [hmul]
  set Q:=((N:ℤ)+1)^4*((B:ℤ)+1)^3
  clear_value Q
  ring_nf
  linarith only [hN4B3,hm2B2,hm2B,hm2_,hmB3,hmB2,hmB,hm_,hB3_,hB2_,hB1_]
set_option maxHeartbeats 800000 in
lemma Q4 {m B P:ℕ} (hm:3<=m) (hPB:P < B)
  {c M Z g_min g_max s_min:ℝ}
  (hc:0 < c) (hM1:1<=M) (hcM:c<=M) (hZ1:1<=Z)
  (hgmin:0 < g_min) (hgmax:1<=g_max)
  (hsmin_pos:0 < s_min) (hsmin_le1:s_min<=1) (hsmin_sq:s_min^2<=c*g_min^2)
  (Pmat:Fin m->Fin m->Fin (1+B)->Bool)
  (z g:Fin m->Fin (1+B)->Bool)
  (cStep cBeta cAlpha:Fin (1+B)->Bool)
  (hP:Wr m c (fun i j=>Va P (Pmat i j)))
  (hM:∀ v,Vb (fun i j=>Va P (Pmat i j)) v<=M*∑ i,(v i)^2)
  (hZ:∀ i,|Va P (z i)|<=Z)
  (hg_lo:g_min^2<=∑ i,(Va P (g i))^2)
  (hg_hi:∀ i,|Va P (g i)|<=g_max)
  (hcStep:|Va P cStep - 1/((m:ℝ)+1)|<=(1/2:ℝ)^P)
  (hcBeta:|Va P cBeta - 2/((m:ℝ)+1)|<=(1/2:ℝ)^P)
  (hcAlpha:|Va P cAlpha - (1+1/(16*(m:ℝ)^2))*((m:ℝ)^2/((m:ℝ)^2 - 1))|<=(1/2:ℝ)^P)
  (hOver:8*(m:ℝ)^2*M^2*g_max^2/s_min+Z+16 < (2:ℝ)^(B - P))
  (hPrec:60000*(m:ℝ)^5*M^2*g_max*(1/2:ℝ)^P<=min 1 c*s_min^2) :
  let Pr:Fin m->Fin m->ℝ:=fun i j=>Va P (Pmat i j)
  let zr:Fin m->ℝ:=fun i=>Va P (z i)
  let gr:Fin m->ℝ:=fun i=>Va P (g i)
  let Pg:Fin m->Fin (1+B)->Bool:=fun i=>Yg B (fun j=>Ve B P hPB.le (Pmat i j) (g j))
  let gPg:=Yg B (fun i=>Ve B P hPB.le (g i) (Pg i))
  let sFx:=X3 B P hPB.le gPg
  let bFx:Fin m->Fin (1+B)->Bool:=fun i=>Wc B P hPB.le (Pg i) sFx
  let z':Fin m->Fin (1+B)->Bool:=fun i=>Wj (z i) (Ve B P hPB.le cStep (bFx i))
  let rawP:Fin m->Fin m->Fin (1+B)->Bool:=fun i j =>
   Ve B P hPB.le cAlpha (Wj (Pmat i j) (Ve B P hPB.le cBeta (Ve B P hPB.le (bFx i) (bFx j))))
  let P':Fin m->Fin m->Fin (1+B)->Bool:=fun i j=>if i.1<=j.1 then rawP i j else rawP j i
  let sEx:=Real.sqrt (Vb Pr gr)
  let bEx:Fin m->ℝ:=fun i=>(∑ k,Pr i k*gr k)/sEx
  0 < Vb Pr gr ∧
  Xa (fun i j=>Va P (P' i j)) ∧
  (∀ i,|Va P (z' i) - (zr i - (1/((m:ℝ)+1))*bEx i)|<=min 1 c/(256*(m:ℝ)^3)) ∧
  (∀ i,|Va P (z' i)|<=Z+M+1) ∧
  (∀ i j,|Va P (P' i j) - (1+1/(16*(m:ℝ)^2)) *
   (((m:ℝ)^2/((m:ℝ)^2 - 1))*(Pr i j - (2/((m:ℝ)+1))*bEx i*bEx j))| <=
   c/(64*(m:ℝ)^3)):=by
 intro Pr zr gr Pg gPg sFx bFx z' rawP P' sEx bEx
 have hm_r:(3:ℝ)<=(m:ℝ):=by exact_mod_cast hm
 set ε:ℝ:=(1/2:ℝ)^P
 have hε_pos:0 < ε:=pow_pos (by norm_num) P
 have hε_le1:ε<=1:=pow_le_one₀ (by norm_num) (by norm_num)
 have h2BP:(2:ℝ)^B/(2:ℝ)^P=(2:ℝ)^(B - P):=by
  rw [div_eq_iff (pow_pos (by norm_num) P).ne',← pow_add,Nat.sub_add_cancel hPB.le]
 have hPr_bd:∀ i j,|Pr i j|<=M:=Xv hP.1 (Vr hP).2 hM
 have hgPg_ex_lo:s_min^2<=Vb Pr gr:=by
  have h1:=hP.2.2 gr;have h2:c*g_min^2<=c*∑ i,(gr i)^2:=mul_le_mul_of_nonneg_left hg_lo hc.le;linarith only [hsmin_sq,h1,h2]
 have hgPg_ex_pos:0 < Vb Pr gr:=lt_of_lt_of_le (sq_pos_of_pos hsmin_pos) hgPg_ex_lo
 have hsEx_ge:s_min<=sEx:=by
  have h:=Real.sqrt_le_sqrt hgPg_ex_lo
  rwa [Real.sqrt_sq hsmin_pos.le] at h
 have hsEx_pos:0 < sEx:=lt_of_lt_of_le hsmin_pos hsEx_ge
 have hbEx_bd:∀ i,|bEx i|<=M:=Q2 hP hM hM1 gr hgPg_ex_pos
 have hmin1c_le1:min 1 c<=1:=min_le_left 1 c
 have hmin1c_lec:min 1 c<=c:=min_le_right 1 c
 have hmin1c_nn:0<=min 1 c:=le_min zero_le_one hc.le
 set Eb:ℝ:=10*(m:ℝ)^2*M*g_max*ε/s_min^2
 have hEb_nn:0<=Eb:=by positivity
 have hEb_tiny:22*M*Eb<=min 1 c/(256*(m:ℝ)^3):=by
  have heq:22*M*Eb=220*(m:ℝ)^2*M^2*g_max*ε/s_min^2:=by dsimp only [Eb]; ring
  rw [heq,div_le_div_iff₀ (sq_pos_of_pos hsmin_pos) (by positivity)]
  have h1:220*(m:ℝ)^2*M^2*g_max*ε*(256*(m:ℝ)^3) =
    56320*(m:ℝ)^5*M^2*g_max*ε:=by ring
  rw [h1]
  have hnn:0<=(m:ℝ)^5*M^2*g_max*ε:=by positivity
  nlinarith only [hPrec,hnn]
 have hm3_ge1:(1:ℝ)<=(m:ℝ)^3:=one_le_pow₀ (by linarith only [hm_r])
 have hm5_ge1:(1:ℝ)<=(m:ℝ)^5:=one_le_pow₀ (by linarith only [hm_r])
 have hM2_ge1:(1:ℝ)<=M^2:=one_le_pow₀ hM1
 have hmMg_ge1:(1:ℝ)<=(m:ℝ)*M*g_max :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith only [hm_r]) hM1) hgmax
 have hm2g2_ge1:(1:ℝ)<=(m:ℝ)^2*g_max^2 :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hm_r])) (one_le_pow₀ hgmax)
 have hEb_le_invM:9*M*Eb<=1:=by
  have h1:min 1 c/(256*(m:ℝ)^3)<=1:=by rw [div_le_one (by positivity)]; linarith only [hm3_ge1,hmin1c_le1]
  have hnn:0<=M*Eb:=mul_nonneg (by linarith only [hM1]) hEb_nn;linarith only [hEb_tiny,h1,hnn]
 have hEb_le1:Eb<=1:=by nlinarith only [hEb_le_invM,hM1,hEb_nn]
 have hmε_le1:(m:ℝ)*ε<=1:=by
  have hm5:(m:ℝ)<=(m:ℝ)^5:=by
   have h1:(1:ℝ)<=(m:ℝ)^4:=one_le_pow₀ (by linarith only [hm_r]);nlinarith only [hm_r,h1]
  have h1:(m:ℝ)*ε<=60000*(m:ℝ)^5*M^2*g_max*ε:=by
   have h3:(1:ℝ)<=M^2*g_max:=one_le_mul_of_one_le_of_one_le hM2_ge1 hgmax
   have h4:(m:ℝ)<=(m:ℝ)^5*(M^2*g_max):=by nlinarith only [hm5,h3,hm_r]
   nlinarith only [h4,hε_pos]
  have hs2:min 1 c*s_min^2<=1:=by nlinarith only [hmin1c_le1,hmin1c_nn,hsmin_pos,hsmin_le1]
  linarith only [h1,hPrec,hs2]
 have h1_smin:(1:ℝ)<=1/s_min:=by rw [one_le_div hsmin_pos]; exact hsmin_le1
 have hQ_nn:0<=(m:ℝ)^2*M^2*g_max^2:=by positivity
 have hQ_big:(m:ℝ)^2*M^2*g_max^2<=(m:ℝ)^2*M^2*g_max^2/s_min:=by
  have h:=mul_le_mul_of_nonneg_left h1_smin hQ_nn
  have heq:(m:ℝ)^2*M^2*g_max^2*(1/s_min)=(m:ℝ)^2*M^2*g_max^2/s_min:=by ring
  linarith only [h,heq]
 have h8Q_over:8*((m:ℝ)^2*M^2*g_max^2)+Z+16 < (2:ℝ)^(B - P):=by
  have h1:8*((m:ℝ)^2*M^2*g_max^2)<=8*((m:ℝ)^2*M^2*g_max^2/s_min) :=
   mul_le_mul_of_nonneg_left hQ_big (by norm_num)
  have heq:8*((m:ℝ)^2*M^2*g_max^2/s_min)=8*(m:ℝ)^2*M^2*g_max^2/s_min:=by ring
  linarith only [h1,hOver,heq]
 have hmMg_le:(m:ℝ)*M*g_max<=(m:ℝ)^2*M^2*g_max^2:=by
  have heq:((m:ℝ)*M*g_max)^2=(m:ℝ)^2*M^2*g_max^2:=by ring
  rw [← heq]; nlinarith only [hmMg_ge1]
 have hM2_le:M^2<=(m:ℝ)^2*M^2*g_max^2:=by
  have h1:=mul_le_mul_of_nonneg_right hm2g2_ge1 (sq_nonneg M)
  have heq:(m:ℝ)^2*g_max^2*M^2=(m:ℝ)^2*M^2*g_max^2:=by ring
  linarith only [h1,heq]
 have hε_fourth:ε<=1/4:=by
  have h3:(1:ℝ)<=(m:ℝ)^5*M^2*g_max :=
   one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm5_ge1 hM2_ge1) hgmax
  have h4:min 1 c*s_min^2<=1:=by nlinarith only [hmin1c_le1,hmin1c_nn,hsmin_pos,hsmin_le1]
  nlinarith only [hPrec,h3,h4,hε_pos]
 have hPg_err:∀ i,|Va P (Pg i) - ∑ j,Pr i j*gr j|<=(m:ℝ)*ε ∧
   |Va P (Pg i)|<=(m:ℝ)*M*g_max+1:=by
  intro i
  have hprod_err:∀ j,|Va P (Ve B P hPB.le (Pmat i j) (g j)) - Pr i j*gr j|<=ε ∧
    |Va P (Ve B P hPB.le (Pmat i j) (g j))|<=M*g_max+1:=by
   intro j
   have hfit:|Pr i j| * |gr j| < (2:ℝ)^(B - P):=by
    have h1:|Pr i j| * |gr j|<=M*g_max:=mul_le_mul (hPr_bd i j) (hg_hi j) (abs_nonneg _) (by linarith only [hM1])
    have h2:M*g_max<=(m:ℝ)*M*g_max:=by
     have:=mul_le_mul_of_nonneg_right (by linarith only [hm_r]:(1:ℝ)<=m) (mul_nonneg (by linarith only [hM1]) (by linarith only [hgmax]))
     linarith only [this]
    linarith only [h1,h2,hmMg_le,hQ_nn,h8Q_over,hZ1]
   have he:=V4 hPB.le (Pmat i j) (g j) hfit;refine ⟨he,?_⟩
   have h1:|Pr i j*gr j|<=M*g_max:=by rw [abs_mul]; exact mul_le_mul (hPr_bd i j) (hg_hi j) (abs_nonneg _) (by linarith only [hM1])
   rw [abs_le] at he h1 ⊢; constructor<;>linarith only [he.1,he.2,h1.1,h1.2,hε_le1]
  have hsum_fit:∑ j:Fin m,|Va P (Ve B P hPB.le (Pmat i j) (g j))| < (2:ℝ)^B/(2:ℝ)^P:=by
   rw [h2BP]
   have h1:∑ j:Fin m,|Va P (Ve B P hPB.le (Pmat i j) (g j))|<=∑ _j:Fin m,(M*g_max+1) :=
    sum_le_sum (fun j _=>(hprod_err j).2)
   simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
   have h2:(m:ℝ)<=(m:ℝ)*M*g_max:=by
    have:=mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hM1 hgmax) (by linarith only [hm_r]:(0:ℝ)<=m)
    linarith only [this]
   linarith only [h1,h2,hmMg_le,hQ_nn,h8Q_over,hZ1]
  have hex:=Yp (P:=P) (fun j=>Ve B P hPB.le (Pmat i j) (g j)) hsum_fit
  have herr:|Va P (Pg i) - ∑ j,Pr i j*gr j|<=(m:ℝ)*ε:=by
   change |Va P (Yg B (fun j=>Ve B P hPB.le (Pmat i j) (g j))) - _|<=_;rw [hex,← sum_sub_distrib]
   calc
    _<=∑ j:Fin m,|Va P (Ve B P hPB.le (Pmat i j) (g j)) - Pr i j*gr j| :=
      abs_sum_le_sum_abs _ _
    _<=∑ _j:Fin m,ε:=sum_le_sum (fun j _=>(hprod_err j).1)
    _=(m:ℝ)*ε:=by simp [sum_const,nsmul_eq_mul]
  have hPg_ex_bd:|∑ j,Pr i j*gr j|<=(m:ℝ)*M*g_max:=by
   calc
    _<=∑ j:Fin m,|Pr i j*gr j|:=abs_sum_le_sum_abs _ _
    _<=∑ _j:Fin m,M*g_max:=sum_le_sum (fun j _=>by
      rw [abs_mul]; exact mul_le_mul (hPr_bd i j) (hg_hi j) (abs_nonneg _) (by linarith only [hM1]))
    _=(m:ℝ)*M*g_max:=by simp [sum_const,nsmul_eq_mul]; ring
  refine ⟨herr,?_⟩;rw [abs_le] at herr hPg_ex_bd ⊢; constructor<;>linarith only [herr.1,herr.2,hPg_ex_bd.1,hPg_ex_bd.2,hmε_le1]
 have hgPg_err:|Va P gPg - Vb Pr gr|<=2*(m:ℝ)^2*g_max*ε:=by
  have hprod_err:∀ i,|Va P (Ve B P hPB.le (g i) (Pg i)) - gr i*Va P (Pg i)|<=ε ∧
    |Va P (Ve B P hPB.le (g i) (Pg i))|<=g_max*((m:ℝ)*M*g_max+1)+1:=by
   intro i
   have hfit:|gr i| * |Va P (Pg i)| < (2:ℝ)^(B - P):=by
    have h1:|gr i| * |Va P (Pg i)|<=g_max*((m:ℝ)*M*g_max+1) :=
     mul_le_mul (hg_hi i) (hPg_err i).2 (abs_nonneg _) (by linarith only [hgmax])
    have h2:g_max*((m:ℝ)*M*g_max+1)<=2*(m:ℝ)^2*M^2*g_max^2:=by
     have ha:(m:ℝ)*M*g_max^2<=(m:ℝ)^2*M^2*g_max^2:=by
      have h1':(1:ℝ)<=(m:ℝ)*M:=one_le_mul_of_one_le_of_one_le (by linarith only [hm_r]) hM1;have h2':=mul_le_mul_of_nonneg_right h1' (mul_nonneg (mul_nonneg (by linarith only [hm_r]) (by linarith only [hM1])) (sq_nonneg g_max))
      linarith only [h2']
     have hb:g_max<=(m:ℝ)^2*M^2*g_max^2:=by
      have h1':=mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le (by linarith only [hm_r]) hM1) (by linarith only [hgmax]:0<=g_max);linarith only [h1',hmMg_le]
     linarith only [ha,hb]
    linarith only [h1,h2,hQ_nn,h8Q_over,hZ1]
   have he:=V4 hPB.le (g i) (Pg i) hfit;refine ⟨he,?_⟩
   have h1:|gr i*Va P (Pg i)|<=g_max*((m:ℝ)*M*g_max+1):=by
    rw [abs_mul]; exact mul_le_mul (hg_hi i) (hPg_err i).2 (abs_nonneg _) (by linarith only [hgmax])
   rw [abs_le] at he h1 ⊢; constructor<;>linarith only [he.1,he.2,h1.1,h1.2,hε_le1]
  have hsum_fit:∑ i:Fin m,|Va P (Ve B P hPB.le (g i) (Pg i))| < (2:ℝ)^B/(2:ℝ)^P:=by
   rw [h2BP]
   have h1:∑ i:Fin m,|Va P (Ve B P hPB.le (g i) (Pg i))| <=
     ∑ _i:Fin m,(g_max*((m:ℝ)*M*g_max+1)+1):=sum_le_sum (fun i _=>(hprod_err i).2)
   simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
   have h2:(m:ℝ)*(g_max*((m:ℝ)*M*g_max+1)+1)<=3*(m:ℝ)^2*M^2*g_max^2:=by
    have ha:(m:ℝ)^2*M*g_max^2<=(m:ℝ)^2*M^2*g_max^2:=by
     have h1':=mul_le_mul_of_nonneg_left hM1 (mul_nonneg (mul_nonneg (sq_nonneg (m:ℝ)) (by linarith only [hM1])) (sq_nonneg g_max));linarith only [h1']
    have hb:(m:ℝ)*g_max<=(m:ℝ)^2*M^2*g_max^2:=by
     have h1':=mul_le_mul_of_nonneg_left hM1 (mul_nonneg (by linarith only [hm_r]) (by linarith only [hgmax]));linarith only [h1',hmMg_le]
    have hc':(m:ℝ)<=(m:ℝ)^2*M^2*g_max^2:=by
     have h1':=mul_le_mul_of_nonneg_left hgmax (by linarith only [hm_r]:(0:ℝ)<=m);linarith only [h1',hb]
    linarith only [ha,hb,hc']
   linarith only [h1,h2,hQ_nn,h8Q_over,hZ1]
  have hex:=Yp (P:=P) (fun i=>Ve B P hPB.le (g i) (Pg i)) hsum_fit
  have hq_eq:Vb Pr gr=∑ i,gr i*(∑ j,Pr i j*gr j):=by
   unfold Vb; refine sum_congr rfl (fun i _=>?_)
   rw [mul_sum]; exact sum_congr rfl (fun j _=>by ring)
  change |Va P (Yg B (fun i=>Ve B P hPB.le (g i) (Pg i))) - _|<=_;rw [hex,hq_eq,← sum_sub_distrib]
  calc
   _<=∑ i:Fin m,|Va P (Ve B P hPB.le (g i) (Pg i)) - gr i*(∑ j,Pr i j*gr j)| :=
     abs_sum_le_sum_abs _ _
   _<=∑ _i:Fin m,(ε+g_max*((m:ℝ)*ε)):=by
    refine sum_le_sum (fun i _=>?_);have ht:=abs_sub_le (Va P (Ve B P hPB.le (g i) (Pg i))) (gr i*Va P (Pg i)) (gr i*∑ j,Pr i j*gr j)
    have hd:|gr i*Va P (Pg i) - gr i*∑ j,Pr i j*gr j|<=g_max*((m:ℝ)*ε):=by
     rw [← mul_sub,abs_mul]; exact mul_le_mul (hg_hi i) (hPg_err i).1 (abs_nonneg _) (by linarith only [hgmax])
    linarith only [ht,(hprod_err i).1,hd]
   _=(m:ℝ)*(ε+g_max*((m:ℝ)*ε)):=by simp [sum_const,nsmul_eq_mul]; ring
   _<=2*(m:ℝ)^2*g_max*ε:=by
    have h1:(m:ℝ)*ε<=(m:ℝ)^2*g_max*ε:=by
     have:(m:ℝ)<=(m:ℝ)^2*g_max:=by nlinarith only [hm_r,hgmax]
     nlinarith only [this,hε_pos]
    linarith only [h1]
 have hm2gε_tiny:3*(m:ℝ)^2*g_max*ε<=s_min^2/2:=by
  have hm5:(m:ℝ)^2<=(m:ℝ)^5:=by nlinarith only [hm3_ge1,sq_nonneg (m:ℝ)]
  have h2:(m:ℝ)^2*g_max*ε<=(m:ℝ)^5*M^2*g_max*ε:=by
   have ha:(m:ℝ)^2<=(m:ℝ)^5*M^2:=by nlinarith only [hm5,hM2_ge1,sq_nonneg (m:ℝ)]
   have hb:=mul_le_mul_of_nonneg_right ha (mul_nonneg (by linarith only [hgmax]) hε_pos.le);linarith only [hb]
  have h3:min 1 c*s_min^2<=s_min^2:=mul_le_of_le_one_left (sq_nonneg _) hmin1c_le1
  have hnn:0<=(m:ℝ)^2*g_max*ε:=by positivity
  linarith only [h2,hPrec,h3,hnn]
 have hgPg_nn:0<=Va P gPg:=by
  have hnn:0<=(m:ℝ)^2*g_max*ε:=by positivity
  rw [abs_le] at hgPg_err;linarith only [hgPg_err.1,hgPg_ex_lo,hm2gε_tiny,hnn,sq_nonneg s_min]
 have hs_err:|Va P sFx - sEx|<=(1+2*(m:ℝ)^2*g_max/s_min)*ε:=by
  have hsq:=Q1 hPB.le gPg hgPg_nn
  have hdiff_sqrt:|Real.sqrt (Va P gPg) - sEx|<=|Va P gPg - Vb Pr gr|/sEx:=by
   have hsum_pos:0 < Real.sqrt (Va P gPg)+sEx:=by linarith only [Real.sqrt_nonneg (Va P gPg),hsEx_pos]
   have hmul:(Real.sqrt (Va P gPg) - sEx)*(Real.sqrt (Va P gPg)+sEx)=Va P gPg - Vb Pr gr:=by
    have h1:(Real.sqrt (Va P gPg))^2=Va P gPg:=Real.sq_sqrt hgPg_nn;have h2:sEx^2=Vb Pr gr:=Real.sq_sqrt hgPg_ex_pos.le;nlinarith only [h1,h2]
   have h1:|Real.sqrt (Va P gPg) - sEx|=|Va P gPg - Vb Pr gr|/(Real.sqrt (Va P gPg)+sEx):=by
    rw [← hmul,abs_mul,abs_of_pos hsum_pos,mul_div_cancel_right₀ _ hsum_pos.ne']
   rw [h1];exact div_le_div_of_nonneg_left (abs_nonneg _) hsEx_pos (by linarith only [Real.sqrt_nonneg (Va P gPg)])
  have h2:|Va P gPg - Vb Pr gr|/sEx<=2*(m:ℝ)^2*g_max*ε/s_min :=
   (div_le_div_of_nonneg_right hgPg_err hsEx_pos.le).trans (div_le_div_of_nonneg_left (by positivity) hsmin_pos hsEx_ge)
  have htri:=abs_sub_le (Va P sFx) (Real.sqrt (Va P gPg)) sEx
  have heq:2*(m:ℝ)^2*g_max*ε/s_min=(2*(m:ℝ)^2*g_max/s_min)*ε:=by ring
  linarith only [htri,hsq,hdiff_sqrt,h2,heq]
 have hs_lo:sEx/2<=Va P sFx:=by
  have h1:(1+2*(m:ℝ)^2*g_max/s_min)*ε<=s_min/2:=by
   have ha:ε<=(m:ℝ)^2*g_max/s_min*ε:=by
    have:(1:ℝ)<=(m:ℝ)^2*g_max/s_min:=by rw [one_le_div hsmin_pos]; nlinarith only [hm_r,hgmax,hsmin_le1]
    nlinarith only [this,hε_pos]
   have hc':3*(m:ℝ)^2*g_max/s_min*ε<=s_min/2:=by
    have heq1:3*(m:ℝ)^2*g_max/s_min*ε=(3*(m:ℝ)^2*g_max*ε)/s_min:=by ring
    rw [heq1,div_le_iff₀ hsmin_pos]
    have heq2:s_min/2*s_min=s_min^2/2:=by ring
    linarith only [hm2gε_tiny,heq2]
   have hsplit:(1+2*(m:ℝ)^2*g_max/s_min)*ε=ε+2*((m:ℝ)^2*g_max/s_min*ε):=by ring
   have hsplit3:3*(m:ℝ)^2*g_max/s_min*ε=3*((m:ℝ)^2*g_max/s_min*ε):=by ring
   linarith only [ha,hc',hsplit,hsplit3]
  rw [abs_le] at hs_err;linarith only [hs_err.1,hsEx_ge,h1]
 have hs_pos:0 < Va P sFx:=lt_of_lt_of_le (half_pos hsEx_pos) hs_lo
 have hb_err:∀ i,|Va P (bFx i) - bEx i|<=Eb∧|Va P (bFx i)|<=M+1:=by
  intro i
  have hfit:|Va P (Pg i)|/|Va P sFx| < (2:ℝ)^(B - P):=by
   rw [abs_of_pos hs_pos]
   have h1:|Va P (Pg i)|/Va P sFx<=((m:ℝ)*M*g_max+1)/(s_min/2) :=
    (div_le_div_of_nonneg_right (hPg_err i).2 hs_pos.le).trans
     (div_le_div_of_nonneg_left (by positivity) (half_pos hsmin_pos) (by linarith only [hs_lo,hsEx_ge]))
   have h2:((m:ℝ)*M*g_max+1)/(s_min/2)=2*((m:ℝ)*M*g_max+1)/s_min:=by ring
   have h3:2*((m:ℝ)*M*g_max+1)/s_min<=4*(m:ℝ)^2*M^2*g_max^2/s_min:=by
    refine div_le_div_of_nonneg_right ?_ hsmin_pos.le;linarith only [hmMg_le,hmMg_ge1]
   have h4:(4:ℝ)*(m:ℝ)^2*M^2*g_max^2/s_min<=8*(m:ℝ)^2*M^2*g_max^2/s_min:=by
    have hnn:0<=(m:ℝ)^2*M^2*g_max^2/s_min:=by positivity
    have heq4:4*(m:ℝ)^2*M^2*g_max^2/s_min=4*((m:ℝ)^2*M^2*g_max^2/s_min):=by ring
    have heq8:8*(m:ℝ)^2*M^2*g_max^2/s_min=8*((m:ℝ)^2*M^2*g_max^2/s_min):=by ring
    linarith only [hnn,heq4,heq8]
   linarith only [h1,h2,h3,h4,hOver,hZ1]
  have hdiv:=Zc hPB.le (Pg i) sFx hs_pos.ne' hfit
  have hsplit:Va P (Pg i)/Va P sFx - bEx i =
    (Va P (Pg i) - ∑ j,Pr i j*gr j)/Va P sFx +
    bEx i*(sEx - Va P sFx)/Va P sFx:=by
   dsimp only [bEx]; field_simp [hs_pos.ne',hsEx_pos.ne']; ring
  have hdiff_bd:|Va P (Pg i)/Va P sFx - bEx i| <=
    2*(m:ℝ)*ε/s_min+2*M*((1+2*(m:ℝ)^2*g_max/s_min)*ε)/s_min:=by
   rw [hsplit]
   have ht:=abs_add_le ((Va P (Pg i) - ∑ j,Pr i j*gr j)/Va P sFx)
    (bEx i*(sEx - Va P sFx)/Va P sFx)
   have ha:|(Va P (Pg i) - ∑ j,Pr i j*gr j)/Va P sFx|<=2*(m:ℝ)*ε/s_min:=by
    rw [abs_div,abs_of_pos hs_pos]
    calc
     _<=((m:ℝ)*ε)/(s_min/2) :=
       (div_le_div_of_nonneg_right (hPg_err i).1 hs_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (half_pos hsmin_pos) (by linarith only [hs_lo,hsEx_ge]))
     _=2*(m:ℝ)*ε/s_min:=by ring
   have hb':|bEx i*(sEx - Va P sFx)/Va P sFx| <=
     2*M*((1+2*(m:ℝ)^2*g_max/s_min)*ε)/s_min:=by
    rw [abs_div,abs_mul,abs_of_pos hs_pos,abs_sub_comm]
    have hnum:|bEx i| * |Va P sFx - sEx|<=M*((1+2*(m:ℝ)^2*g_max/s_min)*ε) :=
     mul_le_mul (hbEx_bd i) hs_err (abs_nonneg _) (by linarith only [hM1])
    calc
     _<=(M*((1+2*(m:ℝ)^2*g_max/s_min)*ε))/(s_min/2) :=
       (div_le_div_of_nonneg_right hnum hs_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (half_pos hsmin_pos) (by linarith only [hs_lo,hsEx_ge]))
     _=2*M*((1+2*(m:ℝ)^2*g_max/s_min)*ε)/s_min:=by ring
   linarith only [ht,ha,hb']
  have herr:|Va P (bFx i) - bEx i|<=Eb:=by
   have ht:=abs_sub_le (Va P (bFx i)) (Va P (Pg i)/Va P sFx) (bEx i)
   have hm2Mg_ge1:(1:ℝ)<=(m:ℝ)^2*M*g_max :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hm_r])) hM1) hgmax
   have hcomb:ε+(2*(m:ℝ)*ε/s_min+2*M*((1+2*(m:ℝ)^2*g_max/s_min)*ε)/s_min)<=Eb:=by
    dsimp only [Eb]
    have hs2_le1:s_min^2<=1:=by nlinarith only [hsmin_pos,hsmin_le1]
    have h1:ε<=(m:ℝ)^2*M*g_max*ε/s_min^2:=by
     rw [le_div_iff₀ (sq_pos_of_pos hsmin_pos)];nlinarith only [hs2_le1,hm2Mg_ge1,hε_pos]
    have h2:2*(m:ℝ)*ε/s_min<=2*(m:ℝ)^2*M*g_max*ε/s_min^2:=by
     rw [div_le_div_iff₀ hsmin_pos (sq_pos_of_pos hsmin_pos)]
     have ha:(m:ℝ)*s_min<=(m:ℝ)^2*M*g_max:=by
      have h1':(m:ℝ)*s_min<=(m:ℝ):=by nlinarith only [hsmin_le1,hm_r]
      have h2':=mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hM1 hgmax) (by linarith only [hm_r]:(0:ℝ)<=m)
      have h3':(m:ℝ)<=(m:ℝ)^2:=by nlinarith only [hm_r]
      nlinarith only [h1',h2',h3',hM1,hgmax]
     have hb:=mul_le_mul_of_nonneg_right ha (mul_nonneg (by positivity:(0:ℝ)<=2*ε) hsmin_pos.le);linarith only [hb]
    have h3:2*M*ε/s_min<=2*(m:ℝ)^2*M*g_max*ε/s_min^2:=by
     rw [div_le_div_iff₀ hsmin_pos (sq_pos_of_pos hsmin_pos)]
     have ha:M*s_min<=(m:ℝ)^2*M*g_max:=by
      have h1':M*s_min<=M:=by nlinarith only [hsmin_le1,hM1]
      have hm2g:(1:ℝ)<=(m:ℝ)^2*g_max :=
       one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hm_r]:(1:ℝ)<=m) (n:=2)) hgmax
      have h2':=mul_le_mul_of_nonneg_right hm2g (by linarith only [hM1]:0<=M);linarith only [h1',h2']
     have hb:=mul_le_mul_of_nonneg_right ha (mul_nonneg (by positivity:(0:ℝ)<=2*ε) hsmin_pos.le);linarith only [hb]
    have heq:2*M*((1+2*(m:ℝ)^2*g_max/s_min)*ε)/s_min =
      2*M*ε/s_min+4*((m:ℝ)^2*M*g_max*ε/s_min^2):=by
     field_simp [hsmin_pos.ne']; ring
    have hre2:2*(m:ℝ)^2*M*g_max*ε/s_min^2=2*((m:ℝ)^2*M*g_max*ε/s_min^2):=by ring
    have hre10:10*(m:ℝ)^2*M*g_max*ε/s_min^2=10*((m:ℝ)^2*M*g_max*ε/s_min^2):=by ring
    have hnn:0<=(m:ℝ)^2*M*g_max*ε/s_min^2:=by positivity
    linarith only [h1,h2,h3,heq,hre2,hre10,hnn]
   linarith only [ht,hdiv,hdiff_bd,hcomb]
  refine ⟨herr,?_⟩;have hbe:=hbEx_bd i;rw [abs_le] at herr hbe ⊢; constructor<;>linarith only [herr.1,herr.2,hbe.1,hbe.2,hEb_le1]
 have hMε_le_Eb:M*ε<=Eb:=by
  dsimp only [Eb]; rw [le_div_iff₀ (sq_pos_of_pos hsmin_pos)]
  have hs2_le1:s_min^2<=1:=by nlinarith only [hsmin_pos,hsmin_le1]
  have h1:M*s_min^2<=M:=by nlinarith only [hs2_le1,hM1]
  have h2:M<=10*(m:ℝ)^2*M*g_max:=by
   have ha:(1:ℝ)<=10*(m:ℝ)^2*g_max:=by
    have:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hm_r]:(1:ℝ)<=m) (n:=2)) hgmax
    linarith only [this]
   have hb:=mul_le_mul_of_nonneg_left ha (by linarith only [hM1]:0<=M);linarith only [hb]
  have h3:=mul_le_mul_of_nonneg_right (h1.trans h2) hε_pos.le;linarith only [h3]
 have hε_Eb:ε<=Eb:=by nlinarith only [hMε_le_Eb,hM1,hε_pos]
 have hε_MEb:ε<=M*Eb:=by nlinarith only [hε_Eb,hM1,hEb_nn]
 have hz'_err:∀ i,|Va P (z' i) - (zr i - (1/((m:ℝ)+1))*bEx i)|<=min 1 c/(256*(m:ℝ)^3) ∧
   |Va P (z' i)|<=Z+M+1:=by
  intro i
  have hcs_abs:|Va P cStep|<=1:=by
   have h1:1/((m:ℝ)+1)<=1/4:=by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hm_r]
   have h2:0<=1/((m:ℝ)+1):=by positivity
   rw [abs_le] at hcStep ⊢; constructor<;>linarith only [hcStep.1,hcStep.2,h1,h2,hε_fourth]
  have hmul_fit:|Va P cStep| * |Va P (bFx i)| < (2:ℝ)^(B - P):=by
   have h1:|Va P cStep| * |Va P (bFx i)|<=M+1:=by
    calc
     _<=1*(M+1):=mul_le_mul hcs_abs (hb_err i).2 (abs_nonneg _) zero_le_one
     _=M+1:=one_mul _
   have h2:M<=M^2:=by nlinarith only [hM1]
   linarith only [h1,h2,hM2_le,hQ_nn,h8Q_over,hZ1]
  have hmul_e:=V4 hPB.le cStep (bFx i) hmul_fit
  have hsub_fit:|zr i|+|Va P (Ve B P hPB.le cStep (bFx i))| < (2:ℝ)^(B - P):=by
   have h1:|Va P cStep*Va P (bFx i)|<=M+1:=by
    rw [abs_mul]; calc _<=1*(M+1):=mul_le_mul hcs_abs (hb_err i).2 (abs_nonneg _) zero_le_one
     _=M+1:=one_mul _
   have h2:|Va P (Ve B P hPB.le cStep (bFx i))|<=M+2:=by
    rw [abs_le] at hmul_e h1 ⊢; constructor<;>linarith only [hmul_e.1,hmul_e.2,h1.1,h1.2,hε_le1]
   have h3:M<=M^2:=by nlinarith only [hM1]
   linarith only [hZ i,h2,h3,hM2_le,hQ_nn,h8Q_over]
  have hsub_eq:=Wd hPB.le (z i) (Ve B P hPB.le cStep (bFx i)) hsub_fit
  have herr:|Va P (z' i) - (zr i - (1/((m:ℝ)+1))*bEx i)|<=4*Eb:=by
   change |Va P (Wj (z i) (Ve B P hPB.le cStep (bFx i))) - _|<=_;rw [hsub_eq]
   have halg:zr i - Va P (Ve B P hPB.le cStep (bFx i)) - (zr i - 1/((m:ℝ)+1)*bEx i) =
     -(Va P (Ve B P hPB.le cStep (bFx i)) - Va P cStep*Va P (bFx i)) -
     (Va P cStep - 1/((m:ℝ)+1))*Va P (bFx i) -
     (1/((m:ℝ)+1))*(Va P (bFx i) - bEx i):=by ring
   rw [halg]
   have ht1:=abs_sub (-(Va P (Ve B P hPB.le cStep (bFx i)) - Va P cStep*Va P (bFx i)) -
    (Va P cStep - 1/((m:ℝ)+1))*Va P (bFx i)) ((1/((m:ℝ)+1))*(Va P (bFx i) - bEx i))
   have ht2:=abs_sub (-(Va P (Ve B P hPB.le cStep (bFx i)) - Va P cStep*Va P (bFx i)))
    ((Va P cStep - 1/((m:ℝ)+1))*Va P (bFx i))
   rw [abs_neg] at ht2
   have h2:|(Va P cStep - 1/((m:ℝ)+1))*Va P (bFx i)|<=ε*(M+1):=by
    rw [abs_mul]; exact mul_le_mul hcStep (hb_err i).2 (abs_nonneg _) hε_pos.le
   have h3:|(1/((m:ℝ)+1))*(Va P (bFx i) - bEx i)|<=Eb:=by
    rw [abs_mul,abs_of_pos (by positivity:0 < 1/((m:ℝ)+1))]
    have hle1:1/((m:ℝ)+1)<=1:=by rw [div_le_one (by positivity)]; linarith only [hm_r]
    calc
     _<=1*Eb:=mul_le_mul hle1 (hb_err i).1 (abs_nonneg _) zero_le_one
     _=Eb:=one_mul _
   linarith only [ht1,ht2,hmul_e,h2,h3,hMε_le_Eb,hε_Eb]
  have herr_fin:|Va P (z' i) - (zr i - (1/((m:ℝ)+1))*bEx i)|<=min 1 c/(256*(m:ℝ)^3):=by
   have:4*Eb<=22*M*Eb:=by nlinarith only [hM1,hEb_nn]
   linarith only [herr,this,hEb_tiny]
  refine ⟨herr_fin,?_⟩;have htri:=abs_add_le (Va P (z' i) - (zr i - (1/((m:ℝ)+1))*bEx i)) (zr i - (1/((m:ℝ)+1))*bEx i);rw [sub_add_cancel] at htri
  have h2:|zr i - (1/((m:ℝ)+1))*bEx i|<=Z+M:=by
   have ht:=abs_sub (zr i) ((1/((m:ℝ)+1))*bEx i)
   have hb1:|(1/((m:ℝ)+1))*bEx i|<=M:=by
    rw [abs_mul,abs_of_pos (by positivity:0 < 1/((m:ℝ)+1))]
    have hle1:1/((m:ℝ)+1)<=1:=by rw [div_le_one (by positivity)]; linarith only [hm_r]
    calc
     _<=1*M:=mul_le_mul hle1 (hbEx_bd i) (abs_nonneg _) zero_le_one
     _=M:=one_mul _
   linarith only [ht,hZ i,hb1]
  have h3:min 1 c/(256*(m:ℝ)^3)<=1:=by rw [div_le_one (by positivity)]; linarith only [hm3_ge1,hmin1c_le1]
  linarith only [htri,herr_fin,h2,h3]
 have hSymP':Xa (fun i j=>Va P (P' i j)):=by
  intro i j; dsimp only [P']
  by_cases h1:i.1<=j.1
  ·
   by_cases h2:j.1<=i.1
   ·
    have heq:i=j:=Fin.ext (by omega);subst heq; simp only [le_refl,↓reduceIte]
   · simp only [h1,h2,↓reduceIte]
  ·
   have h2:j.1<=i.1:=by omega
   simp only [h1,h2,↓reduceIte]
 have hraw_err:∀ i j,|Va P (rawP i j) - (1+1/(16*(m:ℝ)^2)) *
   (((m:ℝ)^2/((m:ℝ)^2 - 1))*(Pr i j - (2/((m:ℝ)+1))*bEx i*bEx j))| <=
   c/(64*(m:ℝ)^3):=by
  intro i j
  set α:ℝ:=(1+1/(16*(m:ℝ)^2))*((m:ℝ)^2/((m:ℝ)^2 - 1))
  have hm2m1:(0:ℝ) < (m:ℝ)^2 - 1:=by nlinarith only [hm_r]
  have hα_pos:0 < α:=by dsimp only [α]; positivity
  have hα_le:α<=3/2:=by
   have h1:(m:ℝ)^2/((m:ℝ)^2 - 1)<=9/8:=by
    rw [div_le_div_iff₀ hm2m1 (by norm_num)]; nlinarith only [hm_r]
   have h2:1+1/(16*(m:ℝ)^2)<=4/3:=by
    have:1/(16*(m:ℝ)^2)<=1/3:=by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hm_r]
    linarith only [this]
   have h3:0<=(m:ℝ)^2/((m:ℝ)^2 - 1):=div_nonneg (sq_nonneg _) hm2m1.le;dsimp only [α]; nlinarith only [h1,h2,h3]
  have hcb_abs:|Va P cBeta|<=1:=by
   have h1:2/((m:ℝ)+1)<=1/2:=by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hm_r]
   have h2:0<=2/((m:ℝ)+1):=by positivity
   rw [abs_le] at hcBeta ⊢; constructor<;>linarith only [hcBeta.1,hcBeta.2,h1,h2,hε_fourth]
  have hca_abs:|Va P cAlpha|<=2:=by
   rw [abs_le] at hcAlpha ⊢; constructor<;>linarith only [hcAlpha.1,hcAlpha.2,hα_pos,hα_le,hε_fourth]
  set bb:=Ve B P hPB.le (bFx i) (bFx j)
  have hbb_fit:|Va P (bFx i)| * |Va P (bFx j)| < (2:ℝ)^(B - P):=by
   have h1:|Va P (bFx i)| * |Va P (bFx j)|<=(M+1)^2:=by
    rw [sq]; exact mul_le_mul (hb_err i).2 (hb_err j).2 (abs_nonneg _) (by linarith only [hM1])
   have h2:(M+1)^2<=4*M^2:=by nlinarith only [hM1]
   linarith only [h1,h2,hM2_le,hQ_nn,h8Q_over,hZ1]
  have hbb_e:=V4 hPB.le (bFx i) (bFx j) hbb_fit
  have hbb_err:|Va P bb - bEx i*bEx j|<=4*M*Eb:=by
   have halg:Va P bb - bEx i*bEx j =
     (Va P bb - Va P (bFx i)*Va P (bFx j)) +
     (Va P (bFx i) - bEx i)*Va P (bFx j) +
     bEx i*(Va P (bFx j) - bEx j):=by ring
   rw [halg]
   have ht1:=abs_add_le ((Va P bb - Va P (bFx i)*Va P (bFx j)) +
    (Va P (bFx i) - bEx i)*Va P (bFx j)) (bEx i*(Va P (bFx j) - bEx j))
   have ht2:=abs_add_le (Va P bb - Va P (bFx i)*Va P (bFx j))
    ((Va P (bFx i) - bEx i)*Va P (bFx j))
   have h2:|(Va P (bFx i) - bEx i)*Va P (bFx j)|<=Eb*(M+1):=by
    rw [abs_mul]; exact mul_le_mul (hb_err i).1 (hb_err j).2 (abs_nonneg _) hEb_nn
   have h3:|bEx i*(Va P (bFx j) - bEx j)|<=M*Eb:=by
    rw [abs_mul]; exact mul_le_mul (hbEx_bd i) (hb_err j).1 (abs_nonneg _) (by linarith only [hM1])
   nlinarith only [ht1,ht2,hbb_e,h2,h3,hε_MEb,hM1,hEb_nn]
  have hbb_bd:|Va P bb|<=4*M^2:=by
   have h1:|bEx i*bEx j|<=M^2:=by
    rw [abs_mul,sq]; exact mul_le_mul (hbEx_bd i) (hbEx_bd j) (abs_nonneg _) (by linarith only [hM1])
   rw [abs_le] at hbb_err h1 ⊢; constructor<;>nlinarith only [hbb_err.1,hbb_err.2,h1.1,h1.2,hEb_le_invM,hM1]
  set bbb:=Ve B P hPB.le cBeta bb
  have hbbb_fit:|Va P cBeta| * |Va P bb| < (2:ℝ)^(B - P):=by
   have h1:|Va P cBeta| * |Va P bb|<=4*M^2:=by
    calc
     _<=1*(4*M^2):=mul_le_mul hcb_abs hbb_bd (abs_nonneg _) zero_le_one
     _=4*M^2:=one_mul _
   linarith only [h1,hM2_le,hQ_nn,h8Q_over,hZ1]
  have hbbb_e:=V4 hPB.le cBeta bb hbbb_fit
  have hbbb_err:|Va P bbb - (2/((m:ℝ)+1))*(bEx i*bEx j)|<=9*M*Eb:=by
   have halg:Va P bbb - 2/((m:ℝ)+1)*(bEx i*bEx j) =
     (Va P bbb - Va P cBeta*Va P bb) +
     (Va P cBeta - 2/((m:ℝ)+1))*Va P bb +
     (2/((m:ℝ)+1))*(Va P bb - bEx i*bEx j):=by ring
   rw [halg]
   have ht1:=abs_add_le ((Va P bbb - Va P cBeta*Va P bb) +
    (Va P cBeta - 2/((m:ℝ)+1))*Va P bb) ((2/((m:ℝ)+1))*(Va P bb - bEx i*bEx j))
   have ht2:=abs_add_le (Va P bbb - Va P cBeta*Va P bb)
    ((Va P cBeta - 2/((m:ℝ)+1))*Va P bb)
   have h2:|(Va P cBeta - 2/((m:ℝ)+1))*Va P bb|<=ε*(4*M^2):=by
    rw [abs_mul]; exact mul_le_mul hcBeta hbb_bd (abs_nonneg _) hε_pos.le
   have h3:|(2/((m:ℝ)+1))*(Va P bb - bEx i*bEx j)|<=4*M*Eb:=by
    rw [abs_mul,abs_of_pos (by positivity:0 < 2/((m:ℝ)+1))]
    have hle1:2/((m:ℝ)+1)<=1:=by rw [div_le_one (by positivity)]; linarith only [hm_r]
    calc
     _<=1*(4*M*Eb):=mul_le_mul hle1 hbb_err (abs_nonneg _) zero_le_one
     _=4*M*Eb:=one_mul _
   have h4:ε*(4*M^2)<=4*M*Eb:=by nlinarith only [hMε_le_Eb,hM1]
   linarith only [ht1,ht2,hbbb_e,h2,h3,h4,hε_MEb]
  set diff:=Wj (Pmat i j) bbb
  have hdiff_fit:|Pr i j|+|Va P bbb| < (2:ℝ)^(B - P):=by
   have h1:|Va P bbb|<=4*M^2+1:=by
    have h2:|Va P cBeta*Va P bb|<=4*M^2:=by
     rw [abs_mul]; calc _<=1*(4*M^2):=mul_le_mul hcb_abs hbb_bd (abs_nonneg _) zero_le_one
      _=4*M^2:=one_mul _
    rw [abs_le] at hbbb_e h2 ⊢; constructor<;>linarith only [hbbb_e.1,hbbb_e.2,h2.1,h2.2,hε_le1]
   have h3:M<=M^2:=by nlinarith only [hM1]
   linarith only [hPr_bd i j,h1,h3,hM2_le,hQ_nn,h8Q_over,hZ1]
  have hdiff_eq:=Wd hPB.le (Pmat i j) bbb hdiff_fit
  have hdiff_err:|Va P diff - (Pr i j - (2/((m:ℝ)+1))*(bEx i*bEx j))|<=9*M*Eb:=by
   change |Va P (Wj (Pmat i j) bbb) - _|<=_;rw [hdiff_eq]
   have:Pr i j - Va P bbb - (Pr i j - 2/((m:ℝ)+1)*(bEx i*bEx j)) =
     -(Va P bbb - 2/((m:ℝ)+1)*(bEx i*bEx j)):=by ring
   rw [this,abs_neg]; exact hbbb_err
  have hdiff_bd:|Va P diff|<=3*M^2:=by
   have h1:|Pr i j - 2/((m:ℝ)+1)*(bEx i*bEx j)|<=M+M^2:=by
    have ht:=abs_sub (Pr i j) (2/((m:ℝ)+1)*(bEx i*bEx j))
    have h2:|2/((m:ℝ)+1)*(bEx i*bEx j)|<=M^2:=by
     rw [abs_mul,abs_of_pos (by positivity:0 < 2/((m:ℝ)+1)),abs_mul]
     have hle1:2/((m:ℝ)+1)<=1:=by rw [div_le_one (by positivity)]; linarith only [hm_r]
     have hbb2:|bEx i| * |bEx j|<=M^2:=by
      rw [sq]; exact mul_le_mul (hbEx_bd i) (hbEx_bd j) (abs_nonneg _) (by linarith only [hM1])
     calc
      _<=1*M^2:=mul_le_mul hle1 hbb2 (by positivity) zero_le_one
      _=M^2:=one_mul _
    linarith only [ht,hPr_bd i j,h2]
   rw [abs_le] at hdiff_err h1 ⊢; constructor<;>nlinarith only [hdiff_err.1,hdiff_err.2,h1.1,h1.2,hEb_le_invM,hM1]
  have hraw_fit:|Va P cAlpha| * |Va P diff| < (2:ℝ)^(B - P):=by
   have h1:|Va P cAlpha| * |Va P diff|<=6*M^2:=by
    calc
     _<=2*(3*M^2):=mul_le_mul hca_abs hdiff_bd (abs_nonneg _) (by norm_num)
     _=6*M^2:=by ring
   linarith only [h1,hM2_le,hQ_nn,h8Q_over,hZ1]
  have hraw_e:=V4 hPB.le cAlpha diff hraw_fit
  have hfin_err:|Va P (rawP i j) - α*(Pr i j - 2/((m:ℝ)+1)*(bEx i*bEx j))|<=22*M*Eb:=by
   have halg:Va P (rawP i j) - α*(Pr i j - 2/((m:ℝ)+1)*(bEx i*bEx j)) =
     (Va P (rawP i j) - Va P cAlpha*Va P diff) +
     (Va P cAlpha - α)*Va P diff +
     α*(Va P diff - (Pr i j - 2/((m:ℝ)+1)*(bEx i*bEx j))):=by ring
   rw [halg]
   have ht1:=abs_add_le ((Va P (rawP i j) - Va P cAlpha*Va P diff) +
    (Va P cAlpha - α)*Va P diff) (α*(Va P diff - (Pr i j - 2/((m:ℝ)+1)*(bEx i*bEx j))))
   have ht2:=abs_add_le (Va P (rawP i j) - Va P cAlpha*Va P diff)
    ((Va P cAlpha - α)*Va P diff)
   have h2:|(Va P cAlpha - α)*Va P diff|<=ε*(3*M^2):=by
    rw [abs_mul]; exact mul_le_mul hcAlpha hdiff_bd (abs_nonneg _) hε_pos.le
   have h3:|α*(Va P diff - (Pr i j - 2/((m:ℝ)+1)*(bEx i*bEx j)))|<=2*(9*M*Eb):=by
    rw [abs_mul,abs_of_pos hα_pos];exact mul_le_mul (by linarith only [hα_le]) hdiff_err (abs_nonneg _) (by norm_num)
   have h4:ε*(3*M^2)<=3*M*Eb:=by nlinarith only [hMε_le_Eb,hM1]
   linarith only [ht1,ht2,hraw_e,h2,h3,h4,hε_MEb]
  have h64:min 1 c/(256*(m:ℝ)^3)<=c/(64*(m:ℝ)^3):=by
   rw [div_le_div_iff₀ (by positivity) (by positivity)];nlinarith only [hmin1c_lec,hmin1c_nn,hc,pow_pos (by linarith only [hm_r]:(0:ℝ) < m) 3]
  have heq:(1+1/(16*(m:ℝ)^2))*(((m:ℝ)^2/((m:ℝ)^2 - 1))*(Pr i j - 2/((m:ℝ)+1)*bEx i*bEx j)) =
    α*(Pr i j - 2/((m:ℝ)+1)*(bEx i*bEx j)):=by dsimp only [α]; ring
  rw [heq]; linarith only [hfin_err,hEb_tiny,h64]
 refine ⟨hgPg_ex_pos,hSymP',fun i=>(hz'_err i).1,fun i=>(hz'_err i).2,fun i j=>?_⟩
 dsimp only [P']; split_ifs with hij
 · exact hraw_err i j
 ·
  have hsym_ex:(1+1/(16*(m:ℝ)^2))*(((m:ℝ)^2/((m:ℝ)^2 - 1))*(Pr i j - 2/((m:ℝ)+1)*bEx i*bEx j)) =
    (1+1/(16*(m:ℝ)^2))*(((m:ℝ)^2/((m:ℝ)^2 - 1))*(Pr j i - 2/((m:ℝ)+1)*bEx j*bEx i)):=by
   have hPij:Pr i j=Pr j i:=hP.1 i j;rw [hPij]; ring
  rw [hsym_ex]; exact hraw_err j i
set_option maxHeartbeats 1200000 in
lemma exists_poly_circuit :
  ∃ d:ℕ,∀ N t:ℕ,
   HasCircuitSize (tri N) (fun x=>decide (t<=muVal N x)) ((N+2)^d):=by
 refine ⟨55,fun N t=>?_⟩
 have hconst_true:∀ k,HasCircuitSize k (fun _=>true) 2:=fun k =>
  (Comp.mono (by omega) (Comp.const k 1 (fun _=>true))).toHasCircuitSize
 have hconst_false:∀ k,HasCircuitSize k (fun _=>false) 2:=fun k =>
  (Comp.mono (by omega) (Comp.const k 1 (fun _=>false))).toHasCircuitSize
 have hpow55:2<=(N+2)^55:=by
  have h1:2<=N+2:=by omega
  exact h1.trans (Nat.le_self_pow (by omega) (N+2))
 by_cases hN3:N < 3
 ·
  interval_cases N
  ·
   have hmu0:∀ x:Fin (tri 0)->Bool,muVal 0 x=0:=by
    intro x; unfold muVal Vf; simp only [↓reduceIte,zero_add];have hα:=alphaGood_bounds;exact Nat.floor_eq_zero.mpr (by linarith only [hα.2])
   by_cases ht0:t=0
   ·
    subst ht0;obtain ⟨C,hF,hS,hE⟩:=hconst_true (tri 0)
    exact ⟨C,hF,hS.trans hpow55,fun x=>by simp [hE x]⟩
   ·
    obtain ⟨C,hF,hS,hE⟩:=hconst_false (tri 0)
    exact ⟨C,hF,hS.trans hpow55,fun x=>by simp [hE x,hmu0 x]; omega⟩
  ·
   have hmu1:∀ x:Fin (tri 1)->Bool,muVal 1 x=1:=by
    intro x
    have hlo:1<=muVal 1 x:=by
     have h:=muVal_clique 1 x ({⟨0,by omega⟩}:Finset (Fin 1)) (fun i hi j hj hij=>by
      simp only [mem_singleton] at hi hj; exact absurd (hi.trans hj.symm) hij)
     simpa using h
    have hhi:muVal 1 x<=1:=muVal_color 1 x 1 (fun i=>i) (fun i j hij _=>hij);omega
   by_cases ht1:t<=1
   ·
    obtain ⟨C,hF,hS,hE⟩:=hconst_true (tri 1)
    exact ⟨C,hF,hS.trans hpow55,fun x=>by simp [hE x,hmu1 x,ht1]⟩
   ·
    obtain ⟨C,hF,hS,hE⟩:=hconst_false (tri 1)
    exact ⟨C,hF,hS.trans hpow55,fun x=>by simp [hE x,hmu1 x,ht1]⟩
  ·
   let f:(Fin (tri 2)->Bool)->Bool:=fun x=>decide (t<=muVal 2 x);let b0:=f (fun _=>false);let b1:=f (fun _=>true)
   have hfun_eq:∀ x:Fin (tri 2)->Bool,f x=if x ⟨0,by decide⟩ then b1 else b0:=by
    intro x
    cases hx:x ⟨0,by decide⟩
    ·
     have:x=fun _=>false:=funext (fun i=>by fin_cases i; exact hx)
     simp [this,b0]
    ·
     have:x=fun _=>true:=funext (fun i=>by fin_cases i; exact hx)
     simp [this,b1]
   have hC:Comp (tri 2) 1 2 (fun x _=>f x):=by
    have hproj:Comp (tri 2) 1 0 (fun x (_:Fin 1)=>x ⟨0,by decide⟩) :=
     Comp.proj (fun _:Fin 1=>(⟨0,by decide⟩:Fin (tri 2))) (Comp.id (tri 2))
    cases hb0:b0<;>cases hb1:b1
    ·
     exact Comp.ext (fun x i=>by fin_cases i; rw [hfun_eq x,hb0,hb1]; cases x ⟨0,by decide⟩<;>rfl)
      (Comp.const (tri 2) 1 (fun _=>false))
    ·
     exact Comp.ext (fun x i=>by fin_cases i; rw [hfun_eq x,hb0,hb1]; cases x ⟨0,by decide⟩<;>rfl)
      (Comp.mono (by omega) hproj)
    ·
     exact Comp.ext (fun x i=>by fin_cases i; rw [hfun_eq x,hb0,hb1]; cases x ⟨0,by decide⟩<;>rfl)
      (Comp.mono (by omega) (Comp.x3 hproj))
    ·
     exact Comp.ext (fun x i=>by fin_cases i; rw [hfun_eq x,hb0,hb1]; cases x ⟨0,by decide⟩<;>rfl)
      (Comp.const (tri 2) 1 (fun _=>true))
   obtain ⟨C,hF,hS,hE⟩:=hC.toHasCircuitSize;exact ⟨C,hF,hS.trans hpow55,hE⟩
 push Not at hN3
 by_cases ht_lo:t < 2
 ·
  have hmu_ge1:∀ x:Fin (tri N)->Bool,1<=muVal N x:=by
   intro x
   have h:=muVal_clique N x ({⟨0,by omega⟩}:Finset (Fin N)) (fun i hi j hj hij=>by
    simp only [mem_singleton] at hi hj; exact absurd (hi.trans hj.symm) hij)
   simpa using h
  obtain ⟨C,hF,hS,hE⟩:=hconst_true (tri N)
  exact ⟨C,hF,hS.trans hpow55,fun x=>by simp [hE x]; have:=hmu_ge1 x; omega⟩
 by_cases ht_hi:N < t
 ·
  have hmu_leN:∀ x:Fin (tri N)->Bool,muVal N x<=N:=fun x =>
   muVal_color N x N (fun i=>i) (fun i j hij _=>hij)
  obtain ⟨C,hF,hS,hE⟩:=hconst_false (tri N)
  exact ⟨C,hF,hS.trans hpow55,fun x=>by simp [hE x]; have:=hmu_leN x; omega⟩
 push Not at ht_lo ht_hi
 set m:ℕ:=tri N
 have hm3:3<=m:=by
  dsimp only [m,tri];have h1:6<=N*(N - 1):=Nat.mul_le_mul hN3 (show 2<=N - 1 by omega);omega
 have hm_le:m<=N*N:=by
  dsimp only [m,tri]
  calc
   N*(N - 1)/2<=N*(N - 1):=Nat.div_le_self _ _
   _<=N*N:=Nat.mul_le_mul_left N (Nat.sub_le N 1)
 have hm_r:(3:ℝ)<=(m:ℝ):=by exact_mod_cast hm3
 have hN_r:(3:ℝ)<=(N:ℝ):=by exact_mod_cast hN3
 set RsqN:ℕ:=(N+2)^4
 set Rsq:ℝ:=(RsqN:ℝ)
 have hRsq_eq:Rsq=((N:ℝ)+2)^4:=by dsimp only [Rsq,RsqN]; push_cast; rfl
 have hRsq_ge1:(1:ℝ)<=Rsq:=by rw [hRsq_eq]; exact one_le_pow₀ (by linarith only [hN_r])
 set K:ℕ:=3*m*(N+2)^3+1
 set T:ℕ:=4*m*K
 obtain ⟨P,hP_def⟩:∃ P:ℕ,P=12*T+50*N+200:=⟨_,rfl⟩
 obtain ⟨D,hD_def⟩:∃ D:ℕ,D=8*T+40*N+200:=⟨_,rfl⟩
 obtain ⟨B,hB_def⟩:∃ B:ℕ,B=P+D:=⟨_,rfl⟩
 have hPB:P < B:=by omega
 have hBP:B - P=D:=by omega
 set δ:ℝ:=(1/2:ℝ)^((N+2)^3+1)
 have hδ_pos:0 < δ:=pow_pos (by norm_num) _
 have h2pow_N2:((N:ℝ)+2)<=(2:ℝ)^(N+2):=by exact_mod_cast (Nat.lt_two_pow_self (n:=N+2)).le
 have h2pow_N:(N:ℝ)<=(2:ℝ)^N:=by exact_mod_cast (Nat.lt_two_pow_self (n:=N)).le
 have h2pow_m:(m:ℝ)<=(2:ℝ)^(2*N):=by
  have h1:(m:ℝ)<=(N:ℝ)^2:=by exact_mod_cast (by simpa [sq] using hm_le)
  have h2:(N:ℝ)^2<=((2:ℝ)^N)^2:=pow_le_pow_left₀ (by positivity) h2pow_N 2;rw [← pow_mul,mul_comm N 2] at h2; exact h1.trans h2
 have h2pow_3:(3:ℝ)<=(2:ℝ)^2:=by norm_num
 have h2pow_5:(5:ℝ)<=(2:ℝ)^3:=by norm_num
 have hT_ge:(N+2)^3<=T:=by
  have h1:1<=4*m:=by omega
  have h2:(N+2)^3<=K:=by
   have:1<=3*m:=by omega
   calc
    (N+2)^3=1*(N+2)^3:=(Nat.one_mul _).symm
    _<=3*m*(N+2)^3:=Nat.mul_le_mul_right _ this
    _<=K:=by omega
  calc
   (N+2)^3=1*(N+2)^3:=(Nat.one_mul _).symm
   _<=4*m*K:=Nat.mul_le_mul h1 h2
 have hε_sep:(1/2:ℝ)^P<=δ/(32*(N:ℝ)^2):=by
  have h1:(32:ℝ)*(N:ℝ)^2<=(2:ℝ)^(2*N+5):=by
   have ha:(N:ℝ)^2<=(2:ℝ)^(2*N):=by
    have:=pow_le_pow_left₀ (by positivity) h2pow_N 2; rwa [← pow_mul,mul_comm N 2] at this
   have hb:(32:ℝ)*(2:ℝ)^(2*N)=(2:ℝ)^(2*N+5):=by rw [pow_add]; norm_num; ring
   linarith only [mul_le_mul_of_nonneg_left ha (by norm_num:(0:ℝ)<=32),hb]
  have h2:δ/(2:ℝ)^(2*N+5)<=δ/(32*(N:ℝ)^2) :=
   div_le_div_of_nonneg_left hδ_pos.le (by positivity) h1
  have h3:(1/2:ℝ)^P<=δ/(2:ℝ)^(2*N+5):=by
   dsimp only [δ];rw [show (1/2:ℝ)^P=((2:ℝ)^P)⁻¹ by rw [one_div,inv_pow]]
   rw [show (1/2:ℝ)^((N+2)^3+1)/(2:ℝ)^(2*N+5)=((2:ℝ)^((N+2)^3+1+(2*N+5)))⁻¹ by
    rw [one_div,inv_pow,div_eq_mul_inv,← mul_inv,← pow_add]]
   exact inv_anti₀ (pow_pos (by norm_num:(0:ℝ) < 2) _) (pow_le_pow_right₀ (by norm_num:(1:ℝ)<=2) (by omega))
  exact h3.trans h2
 have h2BP_big:(2:ℝ)^(N+5) < (2:ℝ)^(B - P):=by
  rw [hBP]; exact pow_lt_pow_right₀ (by norm_num) (by omega)
 have h2BP_Rsq:Rsq+2 < (2:ℝ)^(B - P):=by
  rw [hRsq_eq,hBP]
  have h1:((N:ℝ)+2)^4<=(2:ℝ)^(4*(N+2)):=by
   have:=pow_le_pow_left₀ (by positivity) h2pow_N2 4; rwa [← pow_mul,mul_comm (N+2) 4] at this
  have h2:(2:ℝ)^(4*(N+2))+2 < (2:ℝ)^(4*(N+2)+2):=by
   rw [pow_add];have hge1:(1:ℝ)<=(2:ℝ)^(4*(N+2)):=one_le_pow₀ (by norm_num)
   have h22:(2:ℝ)^2=4:=by norm_num
   linarith only [hge1,h22]
  have h3:(2:ℝ)^(4*(N+2)+2)<=(2:ℝ)^D :=
   pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [h1,h2,h3]
 have hRsq_nat_lt:RsqN*2^P < 2^B:=by
  have h1:(Rsq:ℝ) < (2:ℝ)^(B - P):=by linarith only [h2BP_Rsq]
  have h2:(RsqN:ℝ)*(2:ℝ)^P < (2:ℝ)^B:=by
   have hmul:=mul_lt_mul_of_pos_right h1 (pow_pos (by norm_num:(0:ℝ) < 2) P);rw [← pow_add,Nat.sub_add_cancel hPB.le] at hmul; exact hmul
  exact_mod_cast h2
 set RsqFx:Fin (1+B)->Bool:=X9 B (RsqN*2^P:ℤ)
 have hRsqFx:Va P RsqFx=Rsq:=by
  unfold Va; dsimp only [RsqFx,Rsq];rw [Zl _ (by simpa [Int.natAbs_mul] using hRsq_nat_lt)];push_cast; field_simp [(pow_pos (by norm_num:(0:ℝ) < 2) P).ne']
 obtain ⟨lam0,hlam0_a⟩:=V6 hPB.le ((t:ℝ) - V5) (by
  have hα:=alphaGood_bounds; have htN:(t:ℝ)<=(N:ℝ):=by exact_mod_cast ht_hi
  have ht2:(2:ℝ)<=(t:ℝ):=by exact_mod_cast ht_lo
  have h1:|(t:ℝ) - V5|<=(N:ℝ):=by rw [abs_le]; constructor<;>linarith only [hα.1,hα.2,htN,ht2]
  have h2:(N:ℝ)+1 < (2:ℝ)^(N+5):=by
   have:(2:ℝ)^(N+5)=32*(2:ℝ)^N:=by rw [pow_add]; norm_num; ring
   have:(1:ℝ)<=(2:ℝ)^N:=one_le_pow₀ (by norm_num)
   linarith only [h2pow_N,‹(2:ℝ)^(N+5)=_›,‹(1:ℝ)<=_›]
  linarith only [h1,h2,h2BP_big])
 obtain ⟨r0,hr0_a⟩:=V6 hPB.le (3*δ/(16*(N:ℝ)^2)) (by
  have h1:|3*δ/(16*(N:ℝ)^2)|<=1:=by
   rw [abs_of_pos (by positivity),div_le_one (by positivity)]
   have hδ1:δ<=1:=pow_le_one₀ (by norm_num) (by norm_num)
   nlinarith only [hδ1,hN_r]
  have h2:(2:ℝ) < (2:ℝ)^(N+5):=by
   have:(2:ℝ)^1 < (2:ℝ)^(N+5):=pow_lt_pow_right₀ (by norm_num) (by omega)
   simpa using this
  linarith only [h1,h2,h2BP_big])
 obtain ⟨R0,hR0_a⟩:=V6 hPB.le ((N:ℝ)+3/2) (by
  rw [abs_of_pos (by positivity)]
  have h1:(N:ℝ)+5/2 < (2:ℝ)^(N+5):=by
   have:(2:ℝ)^(N+5)=32*(2:ℝ)^N:=by rw [pow_add]; norm_num; ring
   have:(1:ℝ)<=(2:ℝ)^N:=one_le_pow₀ (by norm_num)
   linarith only [h2pow_N,‹(2:ℝ)^(N+5)=_›,‹(1:ℝ)<=_›]
  linarith only [h1,h2BP_big])
 obtain ⟨thresh,hthr_a⟩:=V6 hPB.le (3*δ/32) (by
  rw [abs_of_pos (by positivity)]
  have hδ1:δ<=1:=pow_le_one₀ (by norm_num) (by norm_num)
  have h2:(2:ℝ) < (2:ℝ)^(N+5):=by
   have:(2:ℝ)^1 < (2:ℝ)^(N+5):=pow_lt_pow_right₀ (by norm_num) (by omega)
   simpa using this
  linarith only [hδ1,h2,h2BP_big])
 obtain ⟨cStep,hcStep⟩:=V6 hPB.le (1/((m:ℝ)+1)) (by
  rw [abs_of_pos (by positivity)]
  have h1:1/((m:ℝ)+1)<=1:=by rw [div_le_one (by positivity)]; linarith only [hm_r]
  have h2:(2:ℝ) < (2:ℝ)^(N+5):=by
   have:(2:ℝ)^1 < (2:ℝ)^(N+5):=pow_lt_pow_right₀ (by norm_num) (by omega)
   simpa using this
  linarith only [h1,h2,h2BP_big])
 obtain ⟨cBeta,hcBeta⟩:=V6 hPB.le (2/((m:ℝ)+1)) (by
  rw [abs_of_pos (by positivity)]
  have h1:2/((m:ℝ)+1)<=1:=by rw [div_le_one (by positivity)]; linarith only [hm_r]
  have h2:(2:ℝ) < (2:ℝ)^(N+5):=by
   have:(2:ℝ)^1 < (2:ℝ)^(N+5):=pow_lt_pow_right₀ (by norm_num) (by omega)
   simpa using this
  linarith only [h1,h2,h2BP_big])
 obtain ⟨cAlpha,hcAlpha⟩:=V6 hPB.le ((1+1/(16*(m:ℝ)^2))*((m:ℝ)^2/((m:ℝ)^2 - 1))) (by
  have hm2m1:(0:ℝ) < (m:ℝ)^2 - 1:=by nlinarith only [hm_r]
  rw [abs_of_pos (by positivity)]
  have h1:(m:ℝ)^2/((m:ℝ)^2 - 1)<=9/8:=by rw [div_le_div_iff₀ hm2m1 (by norm_num)]; nlinarith only [hm_r]
  have h2:1+1/(16*(m:ℝ)^2)<=4/3:=by
   have:1/(16*(m:ℝ)^2)<=1/3:=by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hm_r]
   linarith only [this]
  have h3:(1+1/(16*(m:ℝ)^2))*((m:ℝ)^2/((m:ℝ)^2 - 1))<=3/2:=by
   have:0<=(m:ℝ)^2/((m:ℝ)^2 - 1):=by positivity
   nlinarith only [h1,h2,this]
  have h4:(3:ℝ) < (2:ℝ)^(N+5):=by
   have:(2:ℝ)^2 < (2:ℝ)^(N+5):=pow_lt_pow_right₀ (by norm_num) (by omega)
   norm_num at this; linarith only [this]
  linarith only [h3,h4,h2BP_big])
 have hN2_ge9:(9:ℝ)<=(N:ℝ)^2:=by nlinarith only [hN_r]
 have hlam0_ok:|Va P lam0 - ((t:ℝ) - V5)|<=δ/16:=by
  have:δ/(32*(N:ℝ)^2)<=δ/16:=by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hδ_pos,hN2_ge9]
  exact hlam0_a.trans (hε_sep.trans this)
 have hr0_lo:δ/(8*(N:ℝ)^2)<=Va P r0:=by
  rw [abs_le] at hr0_a
  have heq:3*δ/(16*(N:ℝ)^2) - δ/(32*(N:ℝ)^2)=5*δ/(32*(N:ℝ)^2):=by ring
  have h1:δ/(8*(N:ℝ)^2)<=5*δ/(32*(N:ℝ)^2):=by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hδ_pos,hN2_ge9]
  linarith only [hr0_a.1,hε_sep,heq,h1]
 have hr0_hi:Va P r0<=δ/(4*(N:ℝ)^2):=by
  rw [abs_le] at hr0_a
  have heq:3*δ/(16*(N:ℝ)^2)+δ/(32*(N:ℝ)^2)=7*δ/(32*(N:ℝ)^2):=by ring
  have h1:7*δ/(32*(N:ℝ)^2)<=δ/(4*(N:ℝ)^2):=by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hδ_pos,hN2_ge9]
  linarith only [hr0_a.2,hε_sep,heq,h1]
 have hR0_lo:(N:ℝ)+1<=Va P R0:=by
  rw [abs_le] at hR0_a;have h1:(1/2:ℝ)^P<=(1/2:ℝ)^1:=pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega);norm_num at h1; linarith only [hR0_a.1,h1]
 have hR0_hi:Va P R0<=(N:ℝ)+2:=by
  rw [abs_le] at hR0_a;have h1:(1/2:ℝ)^P<=(1/2:ℝ)^1:=pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega);norm_num at h1; linarith only [hR0_a.2,h1]
 have hthr_lo:δ/16<=Va P thresh:=by
  rw [abs_le] at hthr_a
  have h1:δ/(32*(N:ℝ)^2)<=δ/32:=by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hδ_pos,hN2_ge9]
  linarith only [hthr_a.1,hε_sep,h1]
 have hthr_hi:Va P thresh<=δ/8:=by
  rw [abs_le] at hthr_a
  have h1:δ/(32*(N:ℝ)^2)<=δ/32:=by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hδ_pos,hN2_ge9]
  linarith only [hthr_a.2,hε_sep,h1]
 have hSepOver:(3:ℝ)^(2*N+2)*(2*(N:ℝ)+4)+16 < (2:ℝ)^(B - P):=by
  rw [hBP]
  have h1:(3:ℝ)^(2*N+2)<=(2:ℝ)^(4*N+4):=by
   calc
    (3:ℝ)^(2*N+2)<=((2:ℝ)^2)^(2*N+2):=pow_le_pow_left₀ (by norm_num) h2pow_3 _
    _=(2:ℝ)^(4*N+4):=by rw [← pow_mul]; congr 1; omega
  have h2:2*(N:ℝ)+4<=(2:ℝ)^(N+3):=by
   have:(2:ℝ)^(N+3)=2*(2:ℝ)^(N+2):=by rw [pow_succ]; ring
   linarith only [h2pow_N2,this]
  have h3:(3:ℝ)^(2*N+2)*(2*(N:ℝ)+4)<=(2:ℝ)^(5*N+7):=by
   have:=mul_le_mul h1 h2 (by positivity) (by positivity); rwa [← pow_add,show 4*N+4+(N+3)=5*N+7 by omega] at this
  have h4:(2:ℝ)^(5*N+7)+16 < (2:ℝ)^(5*N+12):=by
   have hpow:(2:ℝ)^(5*N+12)=(2:ℝ)^(5*N+7)*32:=by
    rw [show 5*N+12=(5*N+7)+5 by omega,pow_add]; norm_num
   have hge1:(1:ℝ)<=(2:ℝ)^(5*N+7):=one_le_pow₀ (by norm_num);linarith only [hpow,hge1]
  have h5:(2:ℝ)^(5*N+12)<=(2:ℝ)^D:=pow_le_pow_right₀ (by norm_num) (by omega);linarith only [h3,h4,h5]
 have hSepPrec:(5:ℝ)^N*(32*(N:ℝ)^3*(3:ℝ)^(2*N)*(2*(N:ℝ)+4)*(1/2:ℝ)^P) <=
   δ/(256*(N:ℝ)^2):=by
  have h1:(5:ℝ)^N<=(2:ℝ)^(3*N):=by
   calc
    (5:ℝ)^N<=((2:ℝ)^3)^N:=pow_le_pow_left₀ (by norm_num) h2pow_5 N
    _=(2:ℝ)^(3*N):=by rw [← pow_mul]
  have h2:(N:ℝ)^3<=(2:ℝ)^(3*N):=by
   calc
    (N:ℝ)^3<=((2:ℝ)^N)^3:=pow_le_pow_left₀ (by positivity) h2pow_N 3
    _=(2:ℝ)^(3*N):=by rw [← pow_mul,mul_comm N 3]
  have h3:(3:ℝ)^(2*N)<=(2:ℝ)^(4*N):=by
   calc
    (3:ℝ)^(2*N)<=((2:ℝ)^2)^(2*N):=pow_le_pow_left₀ (by norm_num) h2pow_3 _
    _=(2:ℝ)^(4*N):=by rw [← pow_mul]; congr 1; omega
  have h4:2*(N:ℝ)+4<=(2:ℝ)^(N+3):=by
   have:(2:ℝ)^(N+3)=2*(2:ℝ)^(N+2):=by rw [pow_succ]; ring
   linarith only [h2pow_N2,this]
  have h5:256*(N:ℝ)^2<=(2:ℝ)^(2*N+8):=by
   have ha:(N:ℝ)^2<=(2:ℝ)^(2*N):=by
    have:=pow_le_pow_left₀ (by positivity) h2pow_N 2; rwa [← pow_mul,mul_comm N 2] at this
   have hb:(256:ℝ)*(2:ℝ)^(2*N)=(2:ℝ)^(2*N+8):=by rw [pow_add]; norm_num; ring
   linarith only [mul_le_mul_of_nonneg_left ha (by norm_num:(0:ℝ)<=256),hb]
  rw [le_div_iff₀ (by positivity)]
  have hprod:(5:ℝ)^N*(32*(N:ℝ)^3*(3:ℝ)^(2*N)*(2*(N:ℝ)+4))*(256*(N:ℝ)^2) <=
    (2:ℝ)^(13*N+16):=by
   have ha:(5:ℝ)^N*(32*(N:ℝ)^3)<=(2:ℝ)^(3*N)*((2:ℝ)^5*(2:ℝ)^(3*N)) :=
    mul_le_mul h1 (by linarith only [mul_le_mul_of_nonneg_left h2 (by norm_num:(0:ℝ)<=32)]) (by positivity) (by positivity)
   have hb:(3:ℝ)^(2*N)*(2*(N:ℝ)+4)<=(2:ℝ)^(4*N)*(2:ℝ)^(N+3) :=
    mul_le_mul h3 h4 (by positivity) (by positivity)
   have hc':(5:ℝ)^N*(32*(N:ℝ)^3*(3:ℝ)^(2*N)*(2*(N:ℝ)+4)) <=
     ((2:ℝ)^(3*N)*((2:ℝ)^5*(2:ℝ)^(3*N)))*((2:ℝ)^(4*N)*(2:ℝ)^(N+3)):=by
    have hmul:=mul_le_mul ha hb (by positivity) (by positivity);linarith only [hmul]
   have hd:=mul_le_mul hc' h5 (by positivity) (by positivity)
   have heq:((2:ℝ)^(3*N)*((2:ℝ)^5*(2:ℝ)^(3*N)))*((2:ℝ)^(4*N)*(2:ℝ)^(N+3)) *
     (2:ℝ)^(2*N+8)=(2:ℝ)^(13*N+16):=by
    simp only [← pow_add]; congr 1; omega
   linarith only [hd,heq]
  have hmul:=mul_le_mul_of_nonneg_right hprod (pow_nonneg (by norm_num:(0:ℝ)<=1/2) P)
  have hrhs:(2:ℝ)^(13*N+16)*(1/2:ℝ)^P<=δ:=by
   dsimp only [δ];simp only [one_div,inv_pow];have hpos:(0:ℝ) < (2:ℝ)^P:=pow_pos (by norm_num) P;rw [mul_inv_le_iff₀ hpos,inv_mul_eq_div,le_div_iff₀ (pow_pos (by norm_num) _),← pow_add];exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hre:(5:ℝ)^N*(32*(N:ℝ)^3*(3:ℝ)^(2*N)*(2*(N:ℝ)+4)*(1/2:ℝ)^P)*(256*(N:ℝ)^2) =
    (5:ℝ)^N*(32*(N:ℝ)^3*(3:ℝ)^(2*N)*(2*(N:ℝ)+4))*(256*(N:ℝ)^2)*(1/2:ℝ)^P:=by ring
  linarith only [hmul,hrhs,hre]
 let initSt:(Fin m->Bool)->Fin (Jk m B)->Bool:=fun x =>
  Ys x false (fun _=>Vv B) (fun i j=>if i=j then RsqFx else Vv B)
 let stepFn:=Y0 N B P hPB.le lam0 r0 R0 thresh cStep cBeta cAlpha
 let runFn:(Fin m->Bool)->Fin (Jk m B)->Bool:=fun x=>V2 T (fun _=>stepFn) (initSt x)
 let outFn:(Fin m->Bool)->Fin 1->Bool:=fun x _=>!Xh (runFn x)
 have hSound:∀ x:Fin m->Bool,outFn x (0:Fin 1)=decide (t<=muVal N x):=by
  intro x
  set g_min:ℝ:=1/(20*(N:ℝ)*((N:ℝ)+1))
  set g_max:ℝ:=8*(3:ℝ)^(2*N)+4
  have hgmin_pos:0 < g_min:=by positivity
  have hgmin_le1:g_min<=1:=by dsimp only [g_min]; rw [div_le_one (by positivity)]; nlinarith only [hN_r]
  have hgmax_ge1:1<=g_max:=by
   dsimp only [g_max]
   have h3nn:(0:ℝ)<=(3:ℝ)^(2*N):=by positivity
   linarith only [h3nn]
  have hgmax_le:g_max<=(2:ℝ)^(4*N+4):=by
   have h1:(3:ℝ)^(2*N)<=(2:ℝ)^(4*N):=by
    calc
     (3:ℝ)^(2*N)<=((2:ℝ)^2)^(2*N):=pow_le_pow_left₀ (by norm_num) h2pow_3 _
     _=(2:ℝ)^(4*N):=by rw [← pow_mul]; congr 1; omega
   have h2:(1:ℝ)<=(2:ℝ)^(4*N):=one_le_pow₀ (by norm_num)
   have h3:(2:ℝ)^(4*N+4)=16*(2:ℝ)^(4*N):=by rw [pow_add]; norm_num; ring
   dsimp only [g_max]; linarith only [h1,h2,h3]
  have hgmin_inv:1/g_min<=(2:ℝ)^(2*N+6):=by
   have heq:1/g_min=20*(N:ℝ)*((N:ℝ)+1):=by dsimp only [g_min]; field_simp
   rw [heq]
   have h1:(N:ℝ)*((N:ℝ)+1)<=2*(2:ℝ)^(2*N):=by
    have ha:(N:ℝ)^2<=(2:ℝ)^(2*N):=by
     have:=pow_le_pow_left₀ (by positivity) h2pow_N 2; rwa [← pow_mul,mul_comm N 2] at this
    have hb:(N:ℝ)<=(N:ℝ)^2:=by nlinarith only [hN_r]
    linarith only [ha,hb]
   have h2:(2:ℝ)^(2*N+6)=64*(2:ℝ)^(2*N):=by rw [pow_add]; norm_num; ring
   have h3:(0:ℝ)<=(2:ℝ)^(2*N):=by positivity
   linarith only [h1,h2,h3]
  have hX_inv:∀ s:ℕ,K2 (V2 s (fun _=>stepFn) (initSt x))=x:=by
   intro s; induction s with
   | zero=>exact J0 x _ _ _
   | succ s ih =>
    change K2 (stepFn (V2 s (fun _=>stepFn) (initSt x)))=x;dsimp only [stepFn,Y0]; rw [J0,ih]
  by_cases hYes:t<=muVal N x
  ·
   have hF_false:∀ s:ℕ,Xh (V2 s (fun _=>stepFn) (initSt x))=false:=by
    intro s; induction s with
    | zero=>exact Yz x _ _ _
    | succ s ih =>
     change Xh (stepFn (V2 s (fun _=>stepFn) (initSt x)))=false;dsimp only [stepFn,Y0]; rw [Yz,ih,hX_inv s]
     have hsep:=(Za hN3 ht_lo ht_hi hPB lam0 r0 R0 thresh
      hlam0_ok hr0_lo hr0_hi hR0_lo hR0_hi hthr_lo hthr_hi hSepOver hSepPrec x
      (J8 (V2 s (fun _=>stepFn) (initSt x)))).1 hYes
     rw [Bool.false_or]; exact hsep
   simp only [outFn,runFn,hF_false T,hYes,decide_true]; rfl
  ·
   have hα:=alphaGood_bounds
   have hvP_nn:0<=Vf N x:=by
    have h1:=Y7 x ({⟨0,by omega⟩}:Finset (Fin N)) (fun i hi j hj hij=>by
     simp only [mem_singleton] at hi hj; exact absurd (hi.trans hj.symm) hij)
    simp only [card_singleton,Nat.cast_one] at h1; linarith only [h1]
   have hP_le:Vf N x<=(t:ℝ) - V5 - δ:=by
    have hfloor:Vf N x+V5 < (t:ℝ):=by
     unfold muVal at hYes;exact (Nat.floor_lt (by linarith only [hvP_nn,hα.1])).mp (Nat.lt_of_not_ge hYes)
    have hsep:=Q8 N x (t:ℤ);simp only [Int.cast_natCast] at hsep;rw [abs_of_neg (by linarith only [hfloor])] at hsep;linarith only [hsep]
   rw [W1 N x] at hP_le
   have hD_lt:W3 N x < (t:ℝ) - V5 - (3/4)*δ:=by linarith only [hP_le,hδ_pos]
   unfold W3 at hD_lt; rw [if_neg (by omega:N≠0)] at hD_lt
   have hne_dual:{ μ:ℝ | ∃ M,Wo x μ M }.Nonempty :=
    ⟨N,_,Yv x N (fun i=>i) (fun i j hij _=>hij)⟩
   obtain ⟨μs,⟨Ms,hMs⟩,hμs_lt⟩:=exists_lt_of_csInf_lt hne_dual hD_lt;let zstar:Fin m->ℝ:=fun e=>if x e then 0 else Ms (Vo N e).1 (Vo N e).2;have hr0_pos:0 < Va P r0:=lt_of_lt_of_le (by positivity) hr0_lo
   have hr0_le1:Va P r0<=1:=by
    have hδ1:δ<=1:=pow_le_one₀ (by norm_num) (by norm_num)
    have:δ/(4*(N:ℝ)^2)<=1:=by rw [div_le_one (by positivity)]; nlinarith only [hδ1,hN_r]
    linarith only [hr0_hi,this]
   have hInv:∀ s:ℕ,s<=T ->
     let st:=V2 s (fun _=>stepFn) (initSt x);let Pr:Fin m->Fin m->ℝ:=fun i j=>Va P (y2 st i j);let zr:Fin m->ℝ:=fun i=>Va P (J8 st i)
     Xh st=false ->
     Wr m ((1/3:ℝ)^s*Rsq) Pr ∧
     (∀ v,Vb Pr v<=(2:ℝ)^s*Rsq*∑ i,(v i)^2) ∧
     (∀ i,|zr i|<=(2:ℝ)^(s+1)*Rsq) ∧
     Matrix.det (Matrix.of Pr)<=(1 - 1/(4*(m:ℝ)))^s*Rsq^m ∧
     (∀ y:Fin m->ℝ,∑ e,(y e - zstar e)^2<=(Va P r0)^2 ->
      ∃ u:Fin m->ℝ,(∀ i,∑ j,Pr i j*u j=y i - zr i)∧Vb Pr u<=1):=by
    intro s
    induction s with
    | zero =>
     intro _;dsimp only [V2,initSt];rw [J2,J1];intro _
     have hP0_eq:∀ i j:Fin m,Va P (if i=j then RsqFx else Vv B)=if i=j then Rsq else 0:=by
      intro i j; split_ifs
      · exact hRsqFx
      · exact V1 B P
     have hz0_eq:∀ i:Fin m,Va P (Vv B)=0:=fun _=>V1 B P
     have hQ0:∀ v:Fin m->ℝ,Vb (fun i j=>Va P (if i=j then RsqFx else Vv B)) v=Rsq*∑ i,(v i)^2:=by
      intro v; unfold Vb; simp only [hP0_eq]
      have h1:∀ i:Fin m,∑ j:Fin m,v i*(if i=j then Rsq else 0)*v j=Rsq*(v i)^2:=by
       intro i; simp only [mul_ite,mul_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]; ring
      simp only [h1,← mul_sum]
     refine ⟨⟨fun i j=>by simp only [hP0_eq,eq_comm],by linarith only [hRsq_ge1],fun v=>by rw [hQ0 v]; simp⟩,
      fun v=>by rw [hQ0 v]; simp,
      fun i=>by rw [hz0_eq i,abs_zero]; positivity,
      ?_,?_⟩
     ·
      have hM0:Matrix.of (fun i j:Fin m=>Va P (if i=j then RsqFx else Vv B)) =
        Matrix.diagonal (fun _:Fin m=>Rsq):=by
       ext i j; simp [hP0_eq,Matrix.diagonal_apply]
      rw [hM0,Matrix.det_diagonal,prod_const,card_univ,Fintype.card_fin]; simp
     ·
      intro y hy
      have hzstar_bd:=((Za hN3 ht_lo ht_hi hPB lam0 r0 R0 thresh
       hlam0_ok hr0_lo hr0_hi hR0_lo hR0_hi hthr_lo hthr_hi hSepOver hSepPrec x (fun _=>Vv B)).2.2 μs Ms hMs hμs_lt).1
      refine ⟨fun i=>y i/Rsq,fun i=>?_,?_⟩
      ·
       simp only [hP0_eq,V1 B P,sub_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte];field_simp [(by linarith only [hRsq_ge1]:Rsq≠0)]
      ·
       rw [hQ0]
       have hy_coord:∀ e:Fin m,|y e|<=(N:ℝ)+2:=by
        intro e
        have h1:(y e - zstar e)^2<=(Va P r0)^2 :=
         (single_le_sum (fun f _=>sq_nonneg (y f - zstar f)) (mem_univ e)).trans hy
        have h2:=Real.sqrt_le_sqrt h1;rw [Real.sqrt_sq_eq_abs,Real.sqrt_sq hr0_pos.le] at h2;have htri:=abs_add_le (y e - zstar e) (zstar e); rw [sub_add_cancel] at htri;linarith only [htri,h2,hr0_le1,hzstar_bd e]
       have hsum_y:∑ e:Fin m,(y e)^2<=Rsq:=by
        have h1:∑ e:Fin m,(y e)^2<=∑ _e:Fin m,((N:ℝ)+2)^2:=by
         refine sum_le_sum (fun e _=>?_);rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy_coord e) 2
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
        have hmN2:(m:ℝ)<=((N:ℝ)+2)^2:=by
         have:(m:ℝ)<=(N:ℝ)^2:=by exact_mod_cast (by simpa [sq] using hm_le)
         nlinarith only [this,hN_r]
        have h2:(m:ℝ)*((N:ℝ)+2)^2<=((N:ℝ)+2)^2*((N:ℝ)+2)^2 :=
         mul_le_mul_of_nonneg_right hmN2 (sq_nonneg _)
        have heq:((N:ℝ)+2)^2*((N:ℝ)+2)^2=Rsq:=by rw [hRsq_eq]; ring
        linarith only [h1,h2,heq]
       have hdiv:Rsq*∑ i:Fin m,(y i/Rsq)^2=(∑ i:Fin m,(y i)^2)/Rsq:=by
        simp only [div_pow,← sum_div]; field_simp [(by linarith only [hRsq_ge1]:Rsq≠0)]
       rw [hdiv,div_le_one (by linarith only [hRsq_ge1])]; exact hsum_y
    | succ s ih =>
     intro hsT
     set prev:=V2 s (fun _=>stepFn) (initSt x)
     have hstep_eq:V2 (s+1) (fun _=>stepFn) (initSt x)=stepFn prev:=rfl;dsimp only;intro hnextF;rw [hstep_eq] at hnextF ⊢;have hprevX:K2 prev=x:=hX_inv s;dsimp only [stepFn,Y0] at hnextF ⊢;rw [Yz,hprevX] at hnextF
     have hprevF:Xh prev=false:=by cases h:Xh prev<;>simp [h] at hnextF ⊢
     have hfeasF:Xd N B P hPB.le lam0 r0 R0 thresh (Fin.append x (Vq (J8 prev)))
       (Fin.castAdd (m*(1+B)) (0:Fin 1))=false:=by
      rw [hprevF,Bool.false_or] at hnextF; exact hnextF
     have hstopF:(Xh prev || Xd N B P hPB.le lam0 r0 R0 thresh (Fin.append (K2 prev) (Vq (J8 prev)))
       (Fin.castAdd (m*(1+B)) (0:Fin 1)))=false:=by rw [hprevX,hprevF,hfeasF]; rfl
     obtain ⟨hPD_s,hUp_s,hZ_s,hDet_s,hBall_s⟩:=ih (by omega) hprevF
     have hsep:=Za hN3 ht_lo ht_hi hPB lam0 r0 R0 thresh
      hlam0_ok hr0_lo hr0_hi hR0_lo hR0_hi hthr_lo hthr_hi hSepOver hSepPrec x (J8 prev)
     obtain ⟨hg_lo,hg_hi⟩:=hsep.2.1 hfeasF;have hsep_no:=(hsep.2.2 μs Ms hMs hμs_lt).2 hfeasF
     set cs:ℝ:=(1/3:ℝ)^s*Rsq
     set Ms_r:ℝ:=(2:ℝ)^s*Rsq
     set Zs:ℝ:=(2:ℝ)^(s+1)*Rsq
     set smin:ℝ:=(1/3:ℝ)^s*g_min
     have hcs_pos:0 < cs:=by positivity
     have hMs_ge1:1<=Ms_r:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hRsq_ge1;have hcs_le_Ms:cs<=Ms_r:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) s) (by linarith only [hRsq_ge1])
     have hZs_ge1:1<=Zs:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hRsq_ge1
     have hsmin_pos:0 < smin:=by positivity
     have hsmin_le1:smin<=1:=mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num)) hgmin_pos.le hgmin_le1
     have hsmin_sq:smin^2<=cs*g_min^2:=by
      dsimp only [smin,cs]; rw [mul_pow]
      have h1:((1/3:ℝ)^s)^2<=(1/3:ℝ)^s:=by
       have ha:(1/3:ℝ)^s<=1:=pow_le_one₀ (by norm_num) (by norm_num)
       have hb:0<=(1/3:ℝ)^s:=by positivity
       nlinarith only [ha,hb]
      have h2:(1/3:ℝ)^s<=(1/3:ℝ)^s*Rsq:=le_mul_of_one_le_right (by positivity) hRsq_ge1;exact mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg _)
     have hRsq_pow:Rsq<=(2:ℝ)^(4*N+8):=by
      rw [hRsq_eq]
      have:=pow_le_pow_left₀ (by positivity) h2pow_N2 4
      rwa [← pow_mul,show (N+2)*4=4*N+8 by omega] at this
     have hMs_pow:Ms_r<=(2:ℝ)^(T+4*N+8):=by
      dsimp only [Ms_r];have h1:(2:ℝ)^s<=(2:ℝ)^T:=pow_le_pow_right₀ (by norm_num) (by omega);have h2:=mul_le_mul h1 hRsq_pow (by linarith only [hRsq_ge1]) (by positivity)
      rwa [← pow_add] at h2
     have hZs_pow:Zs<=(2:ℝ)^(T+4*N+9):=by
      dsimp only [Zs];have h1:(2:ℝ)^(s+1)<=(2:ℝ)^(T+1):=pow_le_pow_right₀ (by norm_num) (by omega);have h2:=mul_le_mul h1 hRsq_pow (by linarith only [hRsq_ge1]) (by positivity)
      rwa [← pow_add,show T+1+(4*N+8)=T+4*N+9 by omega] at h2
     have hinv3s:(1/(1/3:ℝ)^s)<=(2:ℝ)^(2*T):=by
      rw [one_div,one_div,inv_pow,inv_inv]
      calc
       (3:ℝ)^s<=((2:ℝ)^2)^s:=pow_le_pow_left₀ (by norm_num) h2pow_3 s
       _=(2:ℝ)^(2*s):=by rw [← pow_mul]
       _<=(2:ℝ)^(2*T):=pow_le_pow_right₀ (by norm_num) (by omega)
     have hinv_smin:1/smin<=(2:ℝ)^(2*T+2*N+6):=by
      have heq:1/smin=(1/(1/3:ℝ)^s)*(1/g_min):=by dsimp only [smin]; field_simp
      rw [heq];have h:=mul_le_mul hinv3s hgmin_inv (by positivity) (by positivity)
      rwa [← pow_add] at h
     have hStepOver:8*(m:ℝ)^2*Ms_r^2*g_max^2/smin+Zs+16 < (2:ℝ)^(B - P):=by
      rw [hBP]
      have ha:(m:ℝ)^2<=(2:ℝ)^(4*N):=by
       have:=pow_le_pow_left₀ (by positivity) h2pow_m 2; rwa [← pow_mul,show 2*N*2=4*N by omega] at this
      have hb:Ms_r^2<=(2:ℝ)^(2*T+8*N+16):=by
       have:=pow_le_pow_left₀ (by positivity) hMs_pow 2; rwa [← pow_mul,show (T+4*N+8)*2=2*T+8*N+16 by omega] at this
      have hc':g_max^2<=(2:ℝ)^(8*N+8):=by
       have:=pow_le_pow_left₀ (by positivity) hgmax_le 2; rwa [← pow_mul,show (4*N+4)*2=8*N+8 by omega] at this
      have hterm1:8*(m:ℝ)^2*Ms_r^2*g_max^2/smin<=(2:ℝ)^(4*T+22*N+33):=by
       have heq:8*(m:ℝ)^2*Ms_r^2*g_max^2/smin =
         (2:ℝ)^3*((m:ℝ)^2*Ms_r^2*g_max^2)*(1/smin):=by norm_num; ring
       rw [heq]
       have hp1:(m:ℝ)^2*Ms_r^2<=(2:ℝ)^(4*N)*(2:ℝ)^(2*T+8*N+16) :=
        mul_le_mul ha hb (by positivity) (by positivity)
       have hp2:(m:ℝ)^2*Ms_r^2*g_max^2 <=
         ((2:ℝ)^(4*N)*(2:ℝ)^(2*T+8*N+16))*(2:ℝ)^(8*N+8) :=
        mul_le_mul hp1 hc' (by positivity) (by positivity)
       have hp3:=mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by positivity:(0:ℝ)<=(2:ℝ)^3)) hinv_smin (by positivity) (by positivity)
       have hr:(2:ℝ)^3*((2:ℝ)^(4*N)*(2:ℝ)^(2*T+8*N+16)*(2:ℝ)^(8*N+8)) *
         (2:ℝ)^(2*T+2*N+6)=(2:ℝ)^(4*T+22*N+33):=by
        simp only [← pow_add]; congr 1; omega
       linarith only [hp3,hr]
      have hpow_le1:(2:ℝ)^(4*T+22*N+33)<=(2:ℝ)^(D - 10) :=
       pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow_le2:Zs<=(2:ℝ)^(D - 10) :=
       hZs_pow.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have hpow_le3:(16:ℝ)<=(2:ℝ)^(D - 10):=by
       have:(2:ℝ)^4<=(2:ℝ)^(D - 10):=pow_le_pow_right₀ (by norm_num) (by omega)
       norm_num at this; exact this
      have hbig:3*(2:ℝ)^(D - 10) < (2:ℝ)^D:=by
       have hpow:(2:ℝ)^D=(2:ℝ)^(D - 10)*1024:=by
        rw [show D=(D - 10)+10 by omega,pow_add]; norm_num
       have hpos:(0:ℝ) < (2:ℝ)^(D - 10):=by positivity
       linarith only [hpow,hpos]
      linarith only [hterm1,hpow_le1,hpow_le2,hpow_le3,hbig]
     have hStepPrec:60000*(m:ℝ)^5*Ms_r^2*g_max*(1/2:ℝ)^P<=min 1 cs*smin^2:=by
      have hmin_ge:(1/3:ℝ)^s<=min 1 cs :=
       le_min (pow_le_one₀ (by norm_num) (by norm_num)) (le_mul_of_one_le_right (by positivity) hRsq_ge1)
      have hinv_rhs:1/((1/3:ℝ)^s*smin^2)<=(2:ℝ)^(6*T+4*N+12):=by
       have heq:1/((1/3:ℝ)^s*smin^2)=(1/(1/3:ℝ)^s)*(1/smin)^2:=by field_simp
       rw [heq]
       have h1:(1/smin)^2<=(2:ℝ)^(4*T+4*N+12):=by
        have:=pow_le_pow_left₀ (by positivity) hinv_smin 2
        rwa [← pow_mul,show (2*T+2*N+6)*2=4*T+4*N+12 by omega] at this
       have h2:=mul_le_mul hinv3s h1 (by positivity) (by positivity)
       rwa [← pow_add,show 2*T+(4*T+4*N+12)=6*T+4*N+12 by omega] at h2
      have ha:(m:ℝ)^5<=(2:ℝ)^(10*N):=by
       have:=pow_le_pow_left₀ (by positivity) h2pow_m 5; rwa [← pow_mul,show 2*N*5=10*N by omega] at this
      have hb:Ms_r^2<=(2:ℝ)^(2*T+8*N+16):=by
       have:=pow_le_pow_left₀ (by positivity) hMs_pow 2; rwa [← pow_mul,show (T+4*N+8)*2=2*T+8*N+16 by omega] at this
      have hlhs:60000*(m:ℝ)^5*Ms_r^2*g_max<=(2:ℝ)^(2*T+22*N+36):=by
       have h6:(60000:ℝ)<=(2:ℝ)^16:=by norm_num
       have hp1:=mul_le_mul ha hb (by positivity) (by positivity);have hp2:=mul_le_mul hp1 hgmax_le (by positivity) (by positivity);have hp3:=mul_le_mul h6 hp2 (by positivity) (by positivity)
       have hr:(2:ℝ)^16*((2:ℝ)^(10*N)*(2:ℝ)^(2*T+8*N+16)*(2:ℝ)^(4*N+4)) =
         (2:ℝ)^(2*T+22*N+36):=by simp only [← pow_add]; congr 1; omega
       linarith only [hp3,hr]
      have hcomb:60000*(m:ℝ)^5*Ms_r^2*g_max*(1/2:ℝ)^P<=(1/3:ℝ)^s*smin^2:=by
       have hpos_r:(0:ℝ) < (1/3:ℝ)^s*smin^2:=by positivity
       rw [← div_le_one hpos_r]
       have heq:60000*(m:ℝ)^5*Ms_r^2*g_max*(1/2:ℝ)^P/((1/3:ℝ)^s*smin^2) =
         (60000*(m:ℝ)^5*Ms_r^2*g_max)*(1/((1/3:ℝ)^s*smin^2))*(1/2:ℝ)^P:=by ring
       rw [heq];have h1:=mul_le_mul hlhs hinv_rhs (by positivity) (by positivity);have h2:=mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num:(0:ℝ)<=1/2) P)
       have hr:(2:ℝ)^(2*T+22*N+36)*(2:ℝ)^(6*T+4*N+12)*(1/2:ℝ)^P<=1:=by
        rw [← pow_add,one_div,inv_pow,mul_inv_le_iff₀ (pow_pos (by norm_num) P),one_mul];exact pow_le_pow_right₀ (by norm_num) (by omega)
       exact h2.trans hr
      exact hcomb.trans (mul_le_mul_of_nonneg_right hmin_ge (sq_nonneg _))
     obtain ⟨hgPg_pos,hSymP',hz'_err,hz'_bd,hP'_err⟩ :=
      Q4 hm3 hPB hcs_pos hMs_ge1 hcs_le_Ms hZs_ge1 hgmin_pos hgmax_ge1
       hsmin_pos hsmin_le1 hsmin_sq (y2 prev) (J8 prev)
       (Vl (fun j=>Xd N B P hPB.le lam0 r0 R0 thresh (Fin.append x (Vq (J8 prev))) (Fin.natAdd 1 j)))
       cStep cBeta cAlpha hPD_s hUp_s hZ_s hg_lo hg_hi hcStep hcBeta hcAlpha hStepOver hStepPrec
     obtain ⟨hPD_n,hUp_n,hDet_n,hBall_n⟩ :=
      Z2 hm3 hcs_pos hMs_ge1 hcs_le_Ms hPD_s hUp_s hgPg_pos hSymP' hP'_err hz'_err
     rw [J2,J1,if_neg (by rw [hstopF]; decide),if_neg (by rw [hstopF]; decide)];simp only [hprevX];refine ⟨?_,?_,?_,?_,?_⟩
     ·
      have heq:(1/3:ℝ)^(s+1)*Rsq=(1/3:ℝ)*cs:=by dsimp only [cs]; rw [pow_succ']; ring
      rw [heq]; exact hPD_n
     · intro v; have h1:=hUp_n v; dsimp only [Ms_r] at h1; dsimp only [Zs]; rw [pow_succ']; linarith only [h1]
     ·
      intro i;have h1:=hz'_bd i; dsimp only [Zs,Ms_r] at h1
      have h2:(2:ℝ)^(s+1)*Rsq+(2:ℝ)^s*Rsq+1<=(2:ℝ)^(s+2)*Rsq:=by
       have hpow:(2:ℝ)^(s+2)*Rsq=2*((2:ℝ)^(s+1)*Rsq):=by rw [pow_succ]; ring
       have hpow2:(2:ℝ)^(s+1)*Rsq=2*((2:ℝ)^s*Rsq):=by rw [pow_succ]; ring
       have hge1:(1:ℝ)<=(2:ℝ)^s*Rsq:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hRsq_ge1;linarith only [hpow,hpow2,hge1]
      exact h1.trans h2
     ·
      have hfac_nn:0<=1 - 1/(4*(m:ℝ)):=by
       have:1/(4*(m:ℝ))<=1:=by rw [div_le_one (by positivity)]; linarith only [hm_r]
       linarith only [this]
      have h1:=hDet_n.trans (mul_le_mul_of_nonneg_left hDet_s hfac_nn);rw [pow_succ']; linarith only [h1]
     ·
      intro y hy;obtain ⟨u,hu_eq,hu_q⟩:=hBall_s y hy;exact hBall_n y u hu_eq hu_q (hsep_no y hy)
   have hF_true:Xh (runFn x)=true:=by
    by_contra hne
    have hF:Xh (runFn x)=false:=Bool.eq_false_iff.mpr hne;obtain ⟨hPD_T,_,_,hDet_T,hBall_T⟩:=hInv T le_rfl hF;have hdet_lb:=Zz hPD_T hr0_pos hBall_T
    have hK_lt:(Rsq/(Va P r0)^2)^m < (2:ℝ)^K:=by
     have hr0_pow:(1/2:ℝ)^((N+2)^3+2*N+4)<=Va P r0:=by
      have h1:8*(N:ℝ)^2<=(2:ℝ)^(2*N+3):=by
       have ha:(N:ℝ)^2<=(2:ℝ)^(2*N):=by
        have:=pow_le_pow_left₀ (by positivity) h2pow_N 2; rwa [← pow_mul,mul_comm N 2] at this
       have hb:(8:ℝ)*(2:ℝ)^(2*N)=(2:ℝ)^(2*N+3):=by rw [pow_add]; norm_num; ring
       linarith only [mul_le_mul_of_nonneg_left ha (by norm_num:(0:ℝ)<=8),hb]
      have h2:δ/(2:ℝ)^(2*N+3)<=δ/(8*(N:ℝ)^2) :=
       div_le_div_of_nonneg_left hδ_pos.le (by positivity) h1
      have h3:(1/2:ℝ)^((N+2)^3+2*N+4)=δ/(2:ℝ)^(2*N+3):=by
       dsimp only [δ];rw [show (1/2:ℝ)^((N+2)^3+2*N+4)=((2:ℝ)^((N+2)^3+2*N+4))⁻¹ by rw [one_div,inv_pow]]
       rw [show (1/2:ℝ)^((N+2)^3+1)/(2:ℝ)^(2*N+3)=((2:ℝ)^((N+2)^3+1+(2*N+3)))⁻¹ by
        rw [one_div,inv_pow,div_eq_mul_inv,← mul_inv,← pow_add]]
       congr 2; omega
      linarith only [h3,h2,hr0_lo]
     have hRsq_p:Rsq<=(2:ℝ)^(4*N+8):=by
      rw [hRsq_eq]
      have:=pow_le_pow_left₀ (by positivity) h2pow_N2 4
      rwa [← pow_mul,show (N+2)*4=4*N+8 by omega] at this
     have hinv_r0:1/(Va P r0)^2<=(2:ℝ)^(2*(N+2)^3+4*N+8):=by
      have h1:(1/2:ℝ)^(2*(N+2)^3+4*N+8)<=(Va P r0)^2:=by
       have:=pow_le_pow_left₀ (by positivity) hr0_pow 2
       rwa [← pow_mul,show ((N+2)^3+2*N+4)*2=2*(N+2)^3+4*N+8 by omega] at this
      rw [one_div,inv_le_comm₀ (sq_pos_of_pos hr0_pos) (pow_pos (by norm_num) _),← inv_pow,← one_div];exact h1
     have hfrac:Rsq/(Va P r0)^2<=(2:ℝ)^(3*(N+2)^3):=by
      rw [div_eq_mul_one_div];have h1:=mul_le_mul hRsq_p hinv_r0 (by positivity) (by positivity);rw [← pow_add] at h1
      have hexp:4*N+8+(2*(N+2)^3+4*N+8)<=3*(N+2)^3:=by
       have h5:5<=N+2:=by omega
       have h25:25<=(N+2)^2:=by nlinarith only [h5]
       have h125:8*(N+2)<=(N+2)^3:=by
        rw [pow_succ]; nlinarith only [h5,h25]
       omega
      exact h1.trans (pow_le_pow_right₀ (by norm_num) hexp)
     have hm_pow:=pow_le_pow_left₀ (by positivity) hfrac m;rw [← pow_mul,show 3*(N+2)^3*m=3*m*(N+2)^3 by ring] at hm_pow;exact lt_of_le_of_lt hm_pow (pow_lt_pow_right₀ (by norm_num) (by omega))
    have hvol:=Qt hm3 hRsq_ge1 hr0_pos hK_lt;dsimp only [T] at hDet_T;linarith only [hdet_lb,hDet_T,hvol]
   simp only [outFn,hF_true,hYes,decide_false]; rfl
 have hInitC:Comp m (Jk m B) 6 initSt:=by
  have hx:=Comp.id m;have hf:=Comp.const m 1 (fun _=>false);have hz:=Comp.const m (m*(1+B)) (Vq (fun _:Fin m=>Vv B));have hP:=Comp.const m (m*(m*(1+B))) (Vt (fun i j:Fin m=>if i=j then RsqFx else Vv B))
  exact Comp.mono (by omega) (Comp.pair hx (Comp.pair hf (Comp.pair hz hP)))
 have hIterC:=Comp.y8 T (fun _=>stepFn) (fun _=>Kk N B P hPB.le lam0 r0 R0 thresh cStep cBeta cAlpha)
 have hProjF:Comp (Jk m B) 1 0 (fun st _=>Xh st) :=
  Comp.proj (fun _=>Fin.natAdd m (Fin.castAdd (m*(1+B)+m*(m*(1+B))) (0:Fin 1))) (Comp.id (Jk m B))
 have hOutC:=Comp.comp (Comp.comp hInitC hIterC) (Comp.x3 hProjF)
 have hSize:6+T*(10000*(N+1)^4*(B+1)^3+1000)+1<=(N+2)^55:=by
  have hN2:5<=N+2:=by omega
  have hm_n:m<=(N+2)^2:=by nlinarith only [hm_le]
  have hK_n:K<=4*(N+2)^5:=by
   dsimp only [K]
   have h1:3*m*(N+2)^3<=3*(N+2)^2*(N+2)^3 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hm_n)
   have h2:3*(N+2)^2*(N+2)^3=3*(N+2)^5:=by ring
   have h3:1<=(N+2)^5:=Nat.one_le_pow _ _ (by omega);omega
  have hT_n:T<=16*(N+2)^7:=by
   dsimp only [T]
   calc
    4*m*K<=4*(N+2)^2*(4*(N+2)^5) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm_n) hK_n
    _=16*(N+2)^7:=by ring
  have hT_pow:T<=(N+2)^9:=by
   have h16:16<=(N+2)^2:=by nlinarith only [hN2]
   calc
    T<=16*(N+2)^7:=hT_n
    _<=(N+2)^2*(N+2)^7:=Nat.mul_le_mul_right _ h16
    _=(N+2)^9:=by ring
  have hB_n:B+1<=(N+2)^11:=by
   have h20:B+1=20*T+90*N+401:=by omega
   have h1:90*N+401<=(N+2)^7:=by
    have h5_2:25<=(N+2)^2:=by nlinarith only [hN2]
    have h5_4:625<=(N+2)^4:=by
     rw [show (4:ℕ)=2+2 by rfl,pow_add]; exact Nat.mul_le_mul h5_2 h5_2
    have h5_6:625<=(N+2)^6:=h5_4.trans (Nat.pow_le_pow_right (by omega) (by omega));rw [pow_succ]; nlinarith only [hN2,h5_6]
   have h2:20*T<=320*(N+2)^7:=by omega
   have h321:321<=(N+2)^4:=by
    have h5_2:25<=(N+2)^2:=by nlinarith only [hN2]
    rw [show (4:ℕ)=2+2 by rfl,pow_add]; nlinarith only [h5_2]
   calc
    B+1<=321*(N+2)^7:=by omega
    _<=(N+2)^4*(N+2)^7:=Nat.mul_le_mul_right _ h321
    _=(N+2)^11:=by ring
  have hstep_n:10000*(N+1)^4*(B+1)^3+1000<=(N+2)^44:=by
   have h10000:10001<=(N+2)^7:=by
    have:5^7<=(N+2)^7:=Nat.pow_le_pow_left hN2 7
    norm_num at this; omega
   have hN1:(N+1)^4<=(N+2)^4:=Nat.pow_le_pow_left (by omega) 4
   have hB3:(B+1)^3<=(N+2)^33:=by
    calc
     (B+1)^3<=((N+2)^11)^3:=Nat.pow_le_pow_left hB_n 3
     _=(N+2)^33:=by rw [← pow_mul]
   have h1:10000*(N+1)^4*(B+1)^3<=10000*(N+2)^4*(N+2)^33 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 10000 hN1) hB3
   have h2:1000<=(N+2)^4*(N+2)^33:=by
    have:5^37<=(N+2)^37:=Nat.pow_le_pow_left hN2 37
    rw [← pow_add]; norm_num at this ⊢; omega
   calc
    10000*(N+1)^4*(B+1)^3+1000
    _<=10001*((N+2)^4*(N+2)^33):=by linarith only [h1,h2]
    _<=(N+2)^7*((N+2)^4*(N+2)^33):=Nat.mul_le_mul_right _ h10000
    _=(N+2)^44:=by ring
  have hInit_n:7<=(N+2)^53:=by
   have:5^2<=(N+2)^2:=Nat.pow_le_pow_left hN2 2
   have h2:(N+2)^2<=(N+2)^53:=Nat.pow_le_pow_right (by omega) (by omega);norm_num at this; omega
  have hMain_n:T*(10000*(N+1)^4*(B+1)^3+1000)<=(N+2)^53:=by
   calc
    T*(10000*(N+1)^4*(B+1)^3+1000)
    _<=(N+2)^9*(N+2)^44:=Nat.mul_le_mul hT_pow hstep_n
    _=(N+2)^53:=by ring
  have h2_55:2*(N+2)^53<=(N+2)^55:=by
   have:2<=(N+2)^2:=by nlinarith only [hN2]
   calc
    2*(N+2)^53<=(N+2)^2*(N+2)^53:=Nat.mul_le_mul_right _ this
    _=(N+2)^55:=by ring
  omega
 have hFinC:Comp m 1 ((N+2)^55) (fun x _=>decide (t<=muVal N x)) :=
  Comp.ext (fun x i=>by fin_cases i; exact hSound x) (Comp.mono hSize hOutC)
 exact hFinC.toHasCircuitSize
namespace MonoLower
open Finset
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
private lemma J9 (l:ℕ):l.factorial<=l^l:=by
 induction l with
 | zero=>simp
 | succ r ih =>
  rw [Nat.factorial_succ,pow_succ']
  calc
   (r+1)*r.factorial
   _<=(r+1)*r^r:=Nat.mul_le_mul_left _ ih
   _<=(r+1)*(r+1)^r:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ r) r)
private lemma Xe {l:ℕ} (hl2:2<=l):2<=l*(l - 1):=by
 have h1:1<=l - 1:=by omega
 exact (by omega:2<=2*1).trans (Nat.mul_le_mul hl2 h1)
private lemma Qj {l:ℕ} (hl2:2<=l):l<=l*(l - 1):=by
 have h1:1<=l - 1:=by omega
 calc
  l=l*1:=(Nat.mul_one l).symm
  _<=l*(l - 1):=Nat.mul_le_mul_left l h1
private lemma Kl:∀ (a b:ℕ),(a+1)*Nat.choose a b=Nat.choose (a+1) (b+1)*(b+1):=by
 intro a
 induction a with
 | zero =>
  intro b
  cases b with
  | zero=>simp
  | succ b =>
   simp only [Nat.choose_zero_succ,Nat.mul_zero];rw [Nat.choose_eq_zero_of_lt (by omega),Nat.zero_mul]
 | succ r ih =>
  intro b
  cases b with
  | zero =>
   simp [Nat.choose_one_right]
  | succ b =>
   have h1:=ih b;have h2:=ih (b+1)
   have hc1:Nat.choose (r+1) (b+1)=Nat.choose r b+Nat.choose r (b+1) :=
    Nat.choose_succ_succ r b
   have hc2:Nat.choose (r+1+1) (b+1+1)=Nat.choose (r+1) (b+1)+Nat.choose (r+1) (b+1+1) :=
    Nat.choose_succ_succ (r+1) (b+1)
   calc
    (r+1+1)*Nat.choose (r+1) (b+1)
    _=(r+1)*(Nat.choose r b+Nat.choose r (b+1))+Nat.choose (r+1) (b+1):=by
     rw [hc1]; ring
    _=(r+1)*Nat.choose r b+(r+1)*Nat.choose r (b+1)+Nat.choose (r+1) (b+1):=by ring
    _=Nat.choose (r+1) (b+1)*(b+1)+Nat.choose (r+1) (b+1+1)*(b+1+1)+Nat.choose (r+1) (b+1):=by
     rw [h1,h2]
    _=(Nat.choose (r+1) (b+1)+Nat.choose (r+1) (b+1+1))*(b+1+1):=by ring
    _=Nat.choose (r+1+1) (b+1+1)*(b+1+1):=by rw [hc2]
private lemma Jl {a b:ℕ} (hba:b<=a) (hb:1<=b) :
  Nat.choose (a - 1) (b - 1)<=Nat.choose a b:=by
 obtain ⟨a',rfl⟩:∃ a',a=a'+1:=⟨a - 1,by omega⟩
 obtain ⟨b',rfl⟩:∃ b',b=b'+1:=⟨b - 1,by omega⟩
 simp only [Nat.add_sub_cancel,Nat.choose_succ_succ]
 exact Nat.le_add_right _ _
private lemma Kp {n k r s:ℕ} (hkn:k<=n) (hrs:r<=s) (hsk:s<=k) :
  Nat.choose (n - s) (k - s)<=Nat.choose (n - r) (k - r):=by
 induction hrs with
 | refl=>exact le_rfl
 | @step m hrm ih =>
  have h1:Nat.choose (n - (m+1)) (k - (m+1))<=Nat.choose (n - m) (k - m):=by
   have hm1:n - (m+1)=(n - m) - 1:=by omega
   have hm2:k - (m+1)=(k - m) - 1:=by omega
   rw [hm1,hm2];exact Jl (by omega) (by omega)
  exact h1.trans (ih (by omega))
private lemma Jm (n k r:ℕ) (hkn:k<=n) (hrk:r<=k) :
  Nat.choose (n - r) (k - r)*n^r<=Nat.choose n k*k^r:=by
 induction r with
 | zero=>simp
 | succ m ih =>
  have hm:m<=k:=by omega
  have hstep:Nat.choose (n - (m+1)) (k - (m+1))*n<=Nat.choose (n - m) (k - m)*k:=by
   have ha:n - m=(n - (m+1))+1:=by omega
   have hb:k - m=(k - (m+1))+1:=by omega
   have hsucc:(n - m)*Nat.choose (n - (m+1)) (k - (m+1)) =
     Nat.choose (n - m) (k - m)*(k - m):=by
    conv_lhs=>rw [ha]
    conv_rhs=>rw [ha,hb]
    exact Kl (n - (m+1)) (k - (m+1))
   have hlin:(k - m)*n<=k*(n - m):=by
    have h1:(k - m)*n+m*n=k*n:=by
     rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
    have h2:k*(n - m)+k*m=k*n:=by
     rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    have h3:k*m<=m*n:=by
     rw [Nat.mul_comm k m];exact Nat.mul_le_mul_left m hkn
    omega
   have hmul:(n - m)*(Nat.choose (n - (m+1)) (k - (m+1))*n) <=
     (n - m)*(Nat.choose (n - m) (k - m)*k):=by
    calc
     (n - m)*(Nat.choose (n - (m+1)) (k - (m+1))*n)
     _=((n - m)*Nat.choose (n - (m+1)) (k - (m+1)))*n:=by ring
     _=(Nat.choose (n - m) (k - m)*(k - m))*n:=by rw [hsucc]
     _=Nat.choose (n - m) (k - m)*((k - m)*n):=by ring
     _<=Nat.choose (n - m) (k - m)*(k*(n - m)):=Nat.mul_le_mul_left _ hlin
     _=(n - m)*(Nat.choose (n - m) (k - m)*k):=by ring
   exact Nat.le_of_mul_le_mul_left hmul (by omega)
  calc
   Nat.choose (n - (m+1)) (k - (m+1))*n^(m+1)
   _=(Nat.choose (n - (m+1)) (k - (m+1))*n)*n^m:=by rw [pow_succ']; ring
   _<=(Nat.choose (n - m) (k - m)*k)*n^m:=Nat.mul_le_mul_right _ hstep
   _=(Nat.choose (n - m) (k - m)*n^m)*k:=by ring
   _<=(Nat.choose n k*k^m)*k:=Nat.mul_le_mul_right _ (ih hm)
   _=Nat.choose n k*k^(m+1):=by rw [pow_succ]; ring
private def Y6 {α:Type*} [DecidableEq α] (F:Finset (Finset α)) (K:Finset α):Prop :=
 (∀ A ∈ F,K ⊆ A)∧∀ A ∈ F,∀ B ∈ F,A≠B->A ∩ B=K
private lemma Ka {α:Type*} [DecidableEq α] :
  ∀ (l p:ℕ) (M:Finset (Finset α)),
   2<=p ->
   (∀ A ∈ M,A.card<=l) ->
   l.factorial*(p - 1)^l < M.card ->
   ∃ F ⊆ M,∃ K:Finset α,F.card=p∧Y6 F K:=by
 intro l
 induction l with
 | zero =>
  intro p M _ hcard hlt
  have hsub:M ⊆ {∅}:=by
   intro A hA;rw [mem_singleton];exact card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcard A hA))
  have hle:M.card<=1:=(card_le_card hsub).trans (by simp)
  simp at hlt
  omega
 | succ r ih =>
  intro p M hp hcard hlt
  let disjFams:=M.powerset.filter (fun D=>∀ A ∈ D,∀ B ∈ D,A≠B->Disjoint A B)
  have hne:disjFams.Nonempty:=by
   refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset M),?_⟩⟩;intro A hA; exact (notMem_empty A hA).elim
  obtain ⟨D,hDmem,hDmax⟩:=exists_max_image disjFams card hne
  have hDsub:D ⊆ M:=mem_powerset.mp (mem_filter.mp hDmem).1
  have hDdisj:∀ A ∈ D,∀ B ∈ D,A≠B->Disjoint A B:=(mem_filter.mp hDmem).2
  by_cases hDp:p<=D.card
  ·
   obtain ⟨F,hFD,hFcard⟩:=exists_subset_card_eq hDp;refine ⟨F,hFD.trans hDsub,∅,hFcard,fun _ _=>empty_subset _,?_⟩;intro A hA B hB hneAB;exact disjoint_iff_inter_eq_empty.mp (hDdisj A (hFD hA) B (hFD hB) hneAB)
  ·
   have hDlt:D.card<=p - 1:=by omega
   let U:=D.biUnion id
   have hcov:∀ B ∈ M,B.Nonempty->∃ v ∈ U,v ∈ B:=by
    intro B hBM hBne
    by_contra hno
    push Not at hno
    have hBnotD:B ∉ D:=by
     intro hBD;obtain ⟨v,hvB⟩:=hBne;exact hno v (mem_biUnion.mpr ⟨B,hBD,hvB⟩) hvB
    have hdisjB:∀ A ∈ D,Disjoint A B:=by
     intro A hAD;rw [disjoint_left];intro v hvA hvB;exact hno v (mem_biUnion.mpr ⟨A,hAD,hvA⟩) hvB
    have hins:insert B D ∈ disjFams:=by
     refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hBM hDsub),?_⟩;intro X hX Y hY hXY;rcases mem_insert.mp hX with rfl | hXD<;>rcases mem_insert.mp hY with rfl | hYD
     · exact (hXY rfl).elim
     · exact (hdisjB Y hYD).symm
     · exact hdisjB X hXD
     · exact hDdisj X hXD Y hYD hXY
    have hge:=hDmax (insert B D) hins;rw [card_insert_of_notMem hBnotD] at hge;omega
   let Mv (v:α):=(M.filter (fun B=>v ∈ B)).image (fun B=>B.erase v)
   have hMv_card:∀ v:α,(Mv v).card=(M.filter (fun B=>v ∈ B)).card:=by
    intro v;refine card_image_of_injOn ?_;intro A hA B hB hEq;have hvA:v ∈ A:=(mem_filter.mp hA).2;have hvB:v ∈ B:=(mem_filter.mp hB).2
    have:=congrArg (insert v) hEq
    rwa [insert_erase hvA,insert_erase hvB] at this
   have hsum_ge:(M.erase ∅).card<=∑ v ∈ U,(Mv v).card:=by
    have hsubU:M.erase ∅ ⊆ U.biUnion (fun v=>M.filter (fun B=>v ∈ B)):=by
     intro B hB;have hBM:B ∈ M:=mem_of_mem_erase hB;have hBne:B.Nonempty:=nonempty_iff_ne_empty.mpr (ne_of_mem_erase hB);obtain ⟨v,hvU,hvB⟩:=hcov B hBM hBne;exact mem_biUnion.mpr ⟨v,hvU,mem_filter.mpr ⟨hBM,hvB⟩⟩
    calc
     (M.erase ∅).card
     _<=(U.biUnion (fun v=>M.filter (fun B=>v ∈ B))).card:=card_le_card hsubU
     _<=∑ v ∈ U,(M.filter (fun B=>v ∈ B)).card:=card_biUnion_le
     _=∑ v ∈ U,(Mv v).card:=sum_congr rfl (fun v _=>(hMv_card v).symm)
   have hexV:∃ v ∈ U,r.factorial*(p - 1)^r < (Mv v).card:=by
    by_contra hall
    push Not at hall
    have hsum_le:∑ v ∈ U,(Mv v).card<=U.card*(r.factorial*(p - 1)^r):=by
     calc
      ∑ v ∈ U,(Mv v).card
      _<=∑ _v ∈ U,(r.factorial*(p - 1)^r):=sum_le_sum hall
      _=U.card*(r.factorial*(p - 1)^r):=by simp
    have hfact:(r+1).factorial*(p - 1)^(r+1) =
      ((p - 1)*(r+1))*(r.factorial*(p - 1)^r):=by
     rw [Nat.factorial_succ,pow_succ']; ring
    by_cases hem:∅ ∈ M
    ·
     have hemD:∅ ∈ D:=by
      by_contra hnot
      have hins:insert ∅ D ∈ disjFams:=by
       refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hem hDsub),?_⟩;intro X hX Y hY hXY;rcases mem_insert.mp hX with rfl | hXD<;>rcases mem_insert.mp hY with rfl | hYD
       · exact (hXY rfl).elim
       · exact disjoint_empty_left Y
       · exact disjoint_empty_right X
       · exact hDdisj X hXD Y hYD hXY
      have hge:=hDmax (insert ∅ D) hins;rw [card_insert_of_notMem hnot] at hge;omega
     have hUeq:U=(D.erase ∅).biUnion id:=by
      ext x;simp only [U,mem_biUnion,id_eq,mem_erase];constructor
      ·
       rintro ⟨A,hAD,hxA⟩
       exact ⟨A,⟨fun h=>by subst h; exact notMem_empty x hxA,hAD⟩,hxA⟩
      ·
       rintro ⟨A,⟨_,hAD⟩,hxA⟩
       exact ⟨A,hAD,hxA⟩
     have hUcard:U.card<=(p - 2)*(r+1):=by
      rw [hUeq]
      calc
       ((D.erase ∅).biUnion id).card
       _<=∑ A ∈ D.erase ∅,A.card:=card_biUnion_le
       _<=∑ _A ∈ D.erase ∅,(r+1):=sum_le_sum (fun A hA=>hcard A (hDsub (mem_of_mem_erase hA)))
       _=(D.erase ∅).card*(r+1):=by simp
       _<=(p - 2)*(r+1):=by
        have hcD:(D.erase ∅).card=D.card - 1:=card_erase_of_mem hemD;exact Nat.mul_le_mul_right _ (by omega)
     have hMcard:M.card=(M.erase ∅).card+1:=(card_erase_add_one hem).symm
     have hpos:1<=(r+1)*(r.factorial*(p - 1)^r):=by
      have h1:1<=r.factorial:=Nat.factorial_pos r;have h2:1<=(p - 1)^r:=Nat.one_le_pow r (p - 1) (by omega)
      have h3:1<=r+1:=by omega
      have h12:1<=r.factorial*(p - 1)^r:=(by omega:1<=1*1).trans (Nat.mul_le_mul h1 h2);exact (by omega:1<=1*1).trans (Nat.mul_le_mul h3 h12)
     have hbound:M.card<=(r+1).factorial*(p - 1)^(r+1):=by
      rw [hMcard,hfact]
      have hstep1:(M.erase ∅).card<=(p - 2)*(r+1)*(r.factorial*(p - 1)^r) :=
       hsum_ge.trans (hsum_le.trans (Nat.mul_le_mul_right _ hUcard))
      have hpm:p - 1=(p - 2)+1:=by omega
      rw [hpm];nlinarith
     omega
    ·
     have hUcard:U.card<=(p - 1)*(r+1):=by
      calc
       U.card
       _<=∑ A ∈ D,A.card:=card_biUnion_le
       _<=∑ _A ∈ D,(r+1):=sum_le_sum (fun A hA=>hcard A (hDsub hA))
       _=D.card*(r+1):=by simp
       _<=(p - 1)*(r+1):=Nat.mul_le_mul_right _ hDlt
     have hMeq:M.erase ∅=M:=erase_eq_of_notMem hem;rw [hMeq] at hsum_ge
     have hbound:M.card<=(r+1).factorial*(p - 1)^(r+1):=by
      rw [hfact];exact hsum_ge.trans (hsum_le.trans (Nat.mul_le_mul_right _ hUcard))
     omega
   obtain ⟨v,_,hvgt⟩:=hexV
   have hMv_sz:∀ C ∈ Mv v,C.card<=r:=by
    intro C hC;obtain ⟨B,hBf,rfl⟩:=mem_image.mp hC;have hBM:B ∈ M:=(mem_filter.mp hBf).1;have hvB:v ∈ B:=(mem_filter.mp hBf).2;have hBc:=hcard B hBM;have her:=card_erase_of_mem hvB;omega
   obtain ⟨F',hF'sub,K',hF'card,hF'sf⟩:=ih p (Mv v) hp hMv_sz hvgt
   have hvNotF':∀ C ∈ F',v ∉ C:=by
    intro C hC;obtain ⟨B,_,rfl⟩:=mem_image.mp (hF'sub hC);exact notMem_erase v B
   let F:=F'.image (insert v)
   have hFsub:F ⊆ M:=by
    intro A hA;obtain ⟨C,hCF',rfl⟩:=mem_image.mp hA;obtain ⟨B,hBf,rfl⟩:=mem_image.mp (hF'sub hCF');rw [insert_erase (mem_filter.mp hBf).2];exact (mem_filter.mp hBf).1
   have hFcard:F.card=p:=by
    rw [← hF'card];refine card_image_of_injOn ?_;intro C1 hC1 C2 hC2 hEq
    have:=congrArg (fun S=>S.erase v) hEq
    simpa [erase_insert (hvNotF' C1 hC1),erase_insert (hvNotF' C2 hC2)] using this
   refine ⟨F,hFsub,insert v K',hFcard,?_,?_⟩
   ·
    intro A hA;obtain ⟨C,hCF',rfl⟩:=mem_image.mp hA;exact insert_subset_insert v (hF'sf.1 C hCF')
   ·
    intro A hA B hB hAB;obtain ⟨C1,hC1,rfl⟩:=mem_image.mp hA;obtain ⟨C2,hC2,rfl⟩:=mem_image.mp hB;have hneC:C1≠C2:=fun h=>hAB (by rw [h])
    have hinter_ins:insert v C1 ∩ insert v C2=insert v (C1 ∩ C2):=by
     ext x; simp only [mem_inter,mem_insert]; tauto
    rw [hinter_ins,hF'sf.2 C1 hC1 C2 hC2 hneC]
private def Vn {n c:ℕ} (f:Fin n->Fin c) (A:Finset (Fin n)):Prop :=
 ∀ u ∈ A,∀ v ∈ A,u≠v->f u≠f v
private instance {n c:ℕ} (f:Fin n->Fin c) (A:Finset (Fin n)):Decidable (Vn f A):=by
 unfold Vn; infer_instance
private def Wk {n c:ℕ} (P:Finset (Fin n)) (g:Fin n->Fin c) (h:P->Fin c) (x:Fin n):Fin c :=
 if hx:x ∈ P then h ⟨x,hx⟩ else g x
private lemma Zf {n c:ℕ} {P:Finset (Fin n)} {g:Fin n->Fin c} {h:P->Fin c}
  {x:Fin n} (hx:x ∈ P):Wk P g h x=h ⟨x,hx⟩:=by
 simp [Wk,hx]
private lemma Yd {n c:ℕ} {P:Finset (Fin n)} {g:Fin n->Fin c} {h:P->Fin c}
  {x:Fin n} (hx:x ∉ P):Wk P g h x=g x:=by
 simp [Wk,hx]
private lemma Zw {n c:ℕ} (P:Finset (Fin n)) (g:Fin n->Fin c)
  (w z:Fin n) (hw:w ∈ P) (hwz:w≠z) :
  c*(univ.filter (fun h:P->Fin c=>Wk P g h w=Wk P g h z)).card<=c^P.card:=by
 by_cases hc0:c=0
 · subst hc0; simp
 ·
  have hpos:0 < c:=Nat.pos_of_ne_zero hc0
  let Q:=P.erase w
  let phi:(P->Fin c)->(Q->Fin c):=fun h q=>h ⟨q.1,mem_of_mem_erase q.2⟩
  have hinj:Set.InjOn phi ↑(univ.filter (fun h:P->Fin c=>Wk P g h w=Wk P g h z)):=by
   intro h1 hh1 h2 hh2 hEq;have he1:Wk P g h1 w=Wk P g h1 z:=(mem_filter.mp hh1).2;have he2:Wk P g h2 w=Wk P g h2 z:=(mem_filter.mp hh2).2;funext ⟨x,hxP⟩
   by_cases hxw:x=w
   ·
    subst hxw;rw [← Zf (g:=g) (h:=h1) hw,← Zf (g:=g) (h:=h2) hw,he1,he2]
    by_cases hzP:z ∈ P
    ·
     have hzQ:z ∈ Q:=mem_erase.mpr ⟨hwz.symm,hzP⟩;rw [Zf hzP,Zf hzP];exact congrFun hEq ⟨z,hzQ⟩
    · rw [Yd hzP,Yd hzP]
   ·
    have hxQ:x ∈ Q:=mem_erase.mpr ⟨hxw,hxP⟩;exact congrFun hEq ⟨x,hxQ⟩
  have hle:(univ.filter (fun h:P->Fin c=>Wk P g h w=Wk P g h z)).card <=
    Fintype.card (Q->Fin c):=by
   calc
    (univ.filter (fun h:P->Fin c=>Wk P g h w=Wk P g h z)).card
    _=((univ.filter (fun h:P->Fin c=>Wk P g h w=Wk P g h z)).image phi).card :=
     (card_image_of_injOn hinj).symm
    _<=univ.card:=card_le_univ _
    _=Fintype.card (Q->Fin c):=rfl
  have hcardQ:Fintype.card (Q->Fin c)=c^(P.card - 1):=by
   rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_erase_of_mem hw]
  rw [hcardQ] at hle
  have hPpos:1<=P.card:=one_le_card.mpr ⟨w,hw⟩
  calc
   c*(univ.filter (fun h:P->Fin c=>Wk P g h w=Wk P g h z)).card
   _<=c*c^(P.card - 1):=Nat.mul_le_mul_left c hle
   _=c^(P.card - 1+1):=by rw [pow_succ']
   _=c^P.card:=by rw [Nat.sub_add_cancel hPpos]
private lemma K3 {n:ℕ} (A:Finset (Fin n)) :
  2*((A ×ˢ A).filter (fun p=>(p.1:ℕ) < (p.2:ℕ))).card=A.card*(A.card - 1):=by
 let S1:=(A ×ˢ A).filter (fun p=>(p.1:ℕ) < (p.2:ℕ))
 let S2:=(A ×ˢ A).filter (fun p=>(p.2:ℕ) < (p.1:ℕ))
 have hdisj:Disjoint S1 S2:=by
  rw [disjoint_left];intro p hp1 hp2;have h1:=(mem_filter.mp hp1).2;have h2:=(mem_filter.mp hp2).2;omega
 have hunion:S1 ∪ S2=A.offDiag:=by
  ext ⟨u,v⟩;simp only [S1,S2,mem_union,mem_filter,mem_product,mem_offDiag];constructor
  ·
   rintro (⟨⟨hu,hv⟩,hlt⟩ | ⟨⟨hu,hv⟩,hlt⟩)
   · exact ⟨hu,hv,fun h=>by subst h; omega⟩
   · exact ⟨hu,hv,fun h=>by subst h; omega⟩
  ·
   rintro ⟨hu,hv,hne⟩
   have hne':(u:ℕ)≠(v:ℕ):=fun h=>hne (Fin.ext h);rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
   · exact Or.inl ⟨⟨hu,hv⟩,hlt⟩
   · exact Or.inr ⟨⟨hu,hv⟩,hgt⟩
 have hswap:S2.card=S1.card:=by
  have hbij:S2=S1.image Prod.swap:=by
   ext ⟨u,v⟩;simp only [S1,S2,mem_filter,mem_product,mem_image,Prod.exists,Prod.swap_prod_mk,Prod.mk.injEq];constructor
   · rintro ⟨⟨hu,hv⟩,hlt⟩; exact ⟨v,u,⟨⟨hv,hu⟩,hlt⟩,rfl,rfl⟩
   · rintro ⟨a,b,⟨⟨ha,hb⟩,hlt⟩,rfl,rfl⟩; exact ⟨⟨hb,ha⟩,hlt⟩
  rw [hbij];exact card_image_of_injective _ Prod.swap_injective
 have htot:S1.card+S2.card=A.offDiag.card:=by
  rw [← card_union_of_disjoint hdisj,hunion]
 have hoff:A.offDiag.card=A.card*(A.card - 1):=by
  rw [offDiag_card,Nat.mul_sub_left_distrib,Nat.mul_one]
 change 2*S1.card=A.card*(A.card - 1)
 omega
private lemma K4 {n c l:ℕ} (hl2:2<=l) (hlc:l*(l - 1)<=c)
  (A K:Finset (Fin n)) (_hKA:K ⊆ A) (hAl:A.card<=l)
  (g:Fin n->Fin c) (hgK:Vn g K) :
  2*(univ.filter (fun h:↑(A \ K)->Fin c=>¬ Vn (Wk (A \ K) g h) A)).card <=
   c^(A \ K).card:=by
 let P:=A \ K
 let bad:=univ.filter (fun h:P->Fin c=>¬ Vn (Wk P g h) A)
 let pairs:=(A ×ˢ A).filter (fun p=>(p.1:ℕ) < (p.2:ℕ))
 have hsub:bad ⊆ pairs.biUnion (fun p=>univ.filter (fun h:P->Fin c=>Wk P g h p.1=Wk P g h p.2)):=by
  intro h hh;have hnr:=(mem_filter.mp hh).2;unfold Vn at hnr
  push Not at hnr
  obtain ⟨u,huA,v,hvA,huv,heq⟩:=hnr;have hne':(u:ℕ)≠(v:ℕ):=fun he=>huv (Fin.ext he);rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
  ·
   exact mem_biUnion.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨huA,hvA⟩,hlt⟩,
    mem_filter.mpr ⟨mem_univ h,heq⟩⟩
  ·
   exact mem_biUnion.mpr ⟨(v,u),mem_filter.mpr ⟨mem_product.mpr ⟨hvA,huA⟩,hgt⟩,
    mem_filter.mpr ⟨mem_univ h,heq.symm⟩⟩
 have hpair_le:∀ p ∈ pairs,
   c*(univ.filter (fun h:P->Fin c=>Wk P g h p.1=Wk P g h p.2)).card<=c^P.card:=by
  rintro ⟨u,v⟩ hp
  have huA:u ∈ A:=(mem_product.mp (mem_filter.mp hp).1).1;have hvA:v ∈ A:=(mem_product.mp (mem_filter.mp hp).1).2;have hlt:(u:ℕ) < (v:ℕ):=(mem_filter.mp hp).2
  have huv:u≠v:=fun h=>by subst h; omega
  by_cases huP:u ∈ P
  · exact Zw P g u v huP huv
  ·
   by_cases hvP:v ∈ P
   ·
    have hcomm:univ.filter (fun h:P->Fin c=>Wk P g h u=Wk P g h v) =
      univ.filter (fun h:P->Fin c=>Wk P g h v=Wk P g h u):=by
     ext h; simp [eq_comm]
    rw [hcomm];exact Zw P g v u hvP huv.symm
   ·
    have huK:u ∈ K:=by
     by_contra h; exact huP (mem_sdiff.mpr ⟨huA,h⟩)
    have hvK:v ∈ K:=by
     by_contra h; exact hvP (mem_sdiff.mpr ⟨hvA,h⟩)
    have hne:g u≠g v:=hgK u huK v hvK huv
    have hempty:univ.filter (fun h:P->Fin c=>Wk P g h u=Wk P g h v)=∅:=by
     rw [filter_eq_empty_iff];intro h _;rw [Yd huP,Yd hvP];exact hne
    rw [hempty,card_empty,Nat.mul_zero];exact Nat.zero_le _
 have hsum:c*bad.card<=pairs.card*c^P.card:=by
  calc
   c*bad.card
   _<=c*(pairs.biUnion (fun p=>univ.filter (fun h:P->Fin c=>Wk P g h p.1=Wk P g h p.2))).card :=
    Nat.mul_le_mul_left c (card_le_card hsub)
   _<=c*∑ p ∈ pairs,(univ.filter (fun h:P->Fin c=>Wk P g h p.1=Wk P g h p.2)).card :=
    Nat.mul_le_mul_left c card_biUnion_le
   _=∑ p ∈ pairs,c*(univ.filter (fun h:P->Fin c=>Wk P g h p.1=Wk P g h p.2)).card :=
    mul_sum _ _ _
   _<=∑ _p ∈ pairs,c^P.card:=sum_le_sum hpair_le
   _=pairs.card*c^P.card:=by simp
 have h2pairs:2*pairs.card<=c:=by
  rw [K3 A]
  have hmul:A.card*(A.card - 1)<=l*(l - 1) :=
   Nat.mul_le_mul hAl (Nat.sub_le_sub_right hAl 1)
  exact hmul.trans hlc
 have hcpos:0 < c:=by
  have:=Xe hl2
  omega
 have h2c:c*(2*bad.card)<=c*c^P.card:=by
  calc
   c*(2*bad.card)
   _=2*(c*bad.card):=by ring
   _<=2*(pairs.card*c^P.card):=Nat.mul_le_mul_left 2 hsum
   _=(2*pairs.card)*c^P.card:=by ring
   _<=c*c^P.card:=Nat.mul_le_mul_right _ h2pairs
 exact Nat.le_of_mul_le_mul_left h2c hcpos
private lemma Zg {n c l:ℕ} (hl2:2<=l) (hlc:l*(l - 1)<=c)
  (K:Finset (Fin n)) (F:Finset (Finset (Fin n))) :
  ∀ (S:Finset (Fin n)),
   K ⊆ S ->
   (∀ A ∈ F,A ⊆ S∧A.card<=l) ->
   Y6 F K ->
   2^F.card *
    (univ.filter (fun f:S->Fin c =>
     let ext:Fin n->Fin c:=fun x=>if hx:x ∈ S then f ⟨x,hx⟩ else ⟨0,by
      have:=Xe hl2
      omega⟩
     Vn ext K∧∀ A ∈ F,¬ Vn ext A)).card <=
    c^S.card:=by
 have hcpos:0 < c:=by
  have:=Xe hl2
  omega
 let dflt:Fin c:=⟨0,hcpos⟩
 induction F using Finset.induction with
 | empty =>
  intro S _ _ _;simp only [card_empty,pow_zero,one_mul]
  calc
   (univ.filter _).card
   _<=(univ:Finset (S->Fin c)).card:=card_le_univ _
   _=c^S.card:=by rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
 | @insert A F' hAF' ih =>
  intro S hKS hsub hsf;let P:=A \ K;let S':=S \ P;have hKA:K ⊆ A:=hsf.1 A (mem_insert_self A F');have hAS:A ⊆ S:=(hsub A (mem_insert_self A F')).1;have hAl:A.card<=l:=(hsub A (mem_insert_self A F')).2;have hPS:P ⊆ S:=sdiff_subset.trans hAS
  have hKS':K ⊆ S':=by
   intro x hxK;exact mem_sdiff.mpr ⟨hKS hxK,fun hxP=>(mem_sdiff.mp hxP).2 hxK⟩
  have hF'sub:∀ B ∈ F',B ⊆ S'∧B.card<=l:=by
   intro B hBF';have hBinfo:=hsub B (mem_insert_of_mem hBF');refine ⟨?_,hBinfo.2⟩;intro x hxB;refine mem_sdiff.mpr ⟨hBinfo.1 hxB,fun hxP=>?_⟩;have hxA:x ∈ A:=(mem_sdiff.mp hxP).1;have hxNotK:x ∉ K:=(mem_sdiff.mp hxP).2
   have hBA:B≠A:=fun h=>hAF' (h ▸ hBF');have hinter:=hsf.2 B (mem_insert_of_mem hBF') A (mem_insert_self A F') hBA;have hxBA:x ∈ B ∩ A:=mem_inter.mpr ⟨hxB,hxA⟩;rw [hinter] at hxBA;exact hxNotK hxBA
  have hsf':Y6 F' K:=by
   refine ⟨fun B hB=>hsf.1 B (mem_insert_of_mem hB),
    fun B1 hB1 B2 hB2 hne=>hsf.2 B1 (mem_insert_of_mem hB1) B2 (mem_insert_of_mem hB2) hne⟩
  let extS (f:S->Fin c):Fin n->Fin c:=fun x=>if hx:x ∈ S then f ⟨x,hx⟩ else dflt;let extS' (f':S'->Fin c):Fin n->Fin c:=fun x=>if hx:x ∈ S' then f' ⟨x,hx⟩ else dflt
  let GoodS':=univ.filter (fun f':S'->Fin c=>Vn (extS' f') K∧∀ B ∈ F',¬ Vn (extS' f') B);let BadS:=univ.filter (fun f:S->Fin c=>Vn (extS f) K∧∀ B ∈ insert A F',¬ Vn (extS f) B)
  let split:(S->Fin c)->(S'->Fin c) × (P->Fin c) :=
   fun f=>(fun x=>f ⟨x.1,sdiff_subset x.2⟩,fun y=>f ⟨y.1,hPS y.2⟩)
  have hsplit_inj:Function.Injective split:=by
   intro f1 f2 hEq;have h1:(split f1).1=(split f2).1:=congrArg Prod.fst hEq;have h2:(split f1).2=(split f2).2:=congrArg Prod.snd hEq;funext ⟨x,hxS⟩
   by_cases hxP:x ∈ P
   · exact congrFun h2 ⟨x,hxP⟩
   · exact congrFun h1 ⟨x,mem_sdiff.mpr ⟨hxS,hxP⟩⟩
  have hpatch_eq:∀ (f:S->Fin c) (x:Fin n),x ∈ S ->
    Wk P (extS' (split f).1) (split f).2 x=extS f x:=by
   intro f x hxS
   by_cases hxP:x ∈ P
   · simp [Wk,hxP,split,extS,hxS]
   ·
    have hxS':x ∈ S':=mem_sdiff.mpr ⟨hxS,hxP⟩;simp [Wk,hxP,split,extS,extS',hxS,hxS']
  have himg_sub:BadS.image split ⊆
    (GoodS'.sigma (fun f'=>univ.filter (fun h:P->Fin c=>¬ Vn (Wk P (extS' f') h) A))).map
     ⟨fun p=>(p.1,p.2),fun p1 p2 h=>by cases p1; cases p2; cases h; rfl⟩:=by
   intro pair hpair;obtain ⟨f,hfBad,rfl⟩:=mem_image.mp hpair;have hfK:Vn (extS f) K:=(mem_filter.mp hfBad).2.1;have hfAll:∀ B ∈ insert A F',¬ Vn (extS f) B:=(mem_filter.mp hfBad).2.2
   have hagreeS':∀ x ∈ S',extS' (split f).1 x=extS f x:=by
    intro x hxS';have hxS:x ∈ S:=sdiff_subset hxS';simp [extS',extS,split,hxS',hxS]
   have hf'K:Vn (extS' (split f).1) K:=by
    intro u hu v hv huv;rw [hagreeS' u (hKS' hu),hagreeS' v (hKS' hv)];exact hfK u hu v hv huv
   have hf'F':∀ B ∈ F',¬ Vn (extS' (split f).1) B:=by
    intro B hBF' hrb;apply hfAll B (mem_insert_of_mem hBF');intro u hu v hv huv;rw [← hagreeS' u ((hF'sub B hBF').1 hu),← hagreeS' v ((hF'sub B hBF').1 hv)];exact hrb u hu v hv huv
   have hbadA:¬ Vn (Wk P (extS' (split f).1) (split f).2) A:=by
    intro hrb;apply hfAll A (mem_insert_self A F');intro u hu v hv huv;rw [← hpatch_eq f u (hAS hu),← hpatch_eq f v (hAS hv)];exact hrb u hu v hv huv
   rw [mem_map]
   refine ⟨⟨(split f).1,(split f).2⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,hf'K,hf'F'⟩,
    mem_filter.mpr ⟨mem_univ _,hbadA⟩⟩,rfl⟩
  have h2bad:2*BadS.card<=GoodS'.card*c^P.card:=by
   calc
    2*BadS.card
    _=2*(BadS.image split).card:=by rw [card_image_of_injective _ hsplit_inj]
    _<=2*(GoodS'.sigma (fun f'=>univ.filter (fun h:P->Fin c=>¬ Vn (Wk P (extS' f') h) A))).card:=by
     have:=card_le_card himg_sub
     rw [card_map] at this;exact Nat.mul_le_mul_left 2 this
    _=2*∑ f' ∈ GoodS',(univ.filter (fun h:P->Fin c=>¬ Vn (Wk P (extS' f') h) A)).card:=by
     rw [card_sigma]
    _=∑ f' ∈ GoodS',2*(univ.filter (fun h:P->Fin c=>¬ Vn (Wk P (extS' f') h) A)).card :=
     mul_sum _ _ _
    _<=∑ _f' ∈ GoodS',c^P.card:=by
     refine sum_le_sum (fun f' hf'=>?_);exact K4 hl2 hlc A K hKA hAl (extS' f') (mem_filter.mp hf').2.1
    _=GoodS'.card*c^P.card:=by simp
  have hih:=ih S' hKS' hF'sub hsf';have hcardS:S'.card+P.card=S.card:=card_sdiff_add_card_eq_card hPS;rw [card_insert_of_notMem hAF',pow_succ]
  calc
   2^F'.card*2*BadS.card
   _=2^F'.card*(2*BadS.card):=by ring
   _<=2^F'.card*(GoodS'.card*c^P.card):=Nat.mul_le_mul_left _ h2bad
   _=(2^F'.card*GoodS'.card)*c^P.card:=by ring
   _<=c^S'.card*c^P.card:=Nat.mul_le_mul_right _ hih
   _=c^(S'.card+P.card):=(pow_add c S'.card P.card).symm
   _=c^S.card:=by rw [hcardS]
private lemma Yh {n c l:ℕ} (hl2:2<=l) (hlc:l*(l - 1)<=c)
  (K:Finset (Fin n)) (F:Finset (Finset (Fin n)))
  (hcard:∀ A ∈ F,A.card<=l) (hsf:Y6 F K) :
  2^F.card *
   (univ.filter (fun f:Fin n->Fin c=>Vn f K∧∀ A ∈ F,¬ Vn f A)).card <=
   c^n:=by
 have haux:=Zg hl2 hlc K F univ (subset_univ K)
  (fun A hA=>⟨subset_univ A,hcard A hA⟩) hsf
 let U:Finset (Fin n):=univ
 let e:(Fin n->Fin c)->(U->Fin c):=fun f x=>f x.1
 have he_inj:Function.Injective e:=by
  intro f1 f2 hEq;funext x;exact congrFun hEq ⟨x,mem_univ x⟩
 have hsub:(univ.filter (fun f:Fin n->Fin c=>Vn f K∧∀ A ∈ F,¬ Vn f A)).image e ⊆
   univ.filter (fun f:U->Fin c =>
    let ext:Fin n->Fin c:=fun x=>if hx:x ∈ U then f ⟨x,hx⟩ else ⟨0,by
     have:=Xe hl2
     omega⟩
    Vn ext K∧∀ A ∈ F,¬ Vn ext A):=by
  intro g hg;obtain ⟨f,hf,rfl⟩:=mem_image.mp hg;rw [mem_filter];refine ⟨mem_univ _,?_⟩
  simpa [e,U] using (mem_filter.mp hf).2
 have hle:(univ.filter (fun f:Fin n->Fin c=>Vn f K∧∀ A ∈ F,¬ Vn f A)).card <=
   (univ.filter (fun f:U->Fin c =>
    let ext:Fin n->Fin c:=fun x=>if hx:x ∈ U then f ⟨x,hx⟩ else ⟨0,by
     have:=Xe hl2
     omega⟩
    Vn ext K∧∀ A ∈ F,¬ Vn ext A)).card:=by
  rw [← card_image_of_injective _ he_inj];exact card_le_card hsub
 have hcardU:(univ:Finset (Fin n)).card=n:=Fintype.card_fin n
 rw [hcardU] at haux
 exact (Nat.mul_le_mul_left _ hle).trans haux
private lemma Qk {n c l:ℕ} (hl2:2<=l) (hlc:l*(l - 1)<=c)
  (A:Finset (Fin n)) (hAl:A.card<=l) :
  c^n<=2*(univ.filter (fun f:Fin n->Fin c=>Vn f A)).card:=by
 have hsf:Y6 ({A}:Finset (Finset (Fin n))) ∅:=by
  refine ⟨fun _ _=>empty_subset _,?_⟩;intro X hX Y hY hne;rw [mem_singleton.mp hX,mem_singleton.mp hY] at hne;exact (hne rfl).elim
 have hbad:=Yh hl2 hlc ∅ {A} (fun X hX=>by rw [mem_singleton.mp hX]; exact hAl) hsf
 simp only [card_singleton,pow_one,mem_singleton,forall_eq] at hbad
 have htriv:∀ f:Fin n->Fin c,Vn f ∅:=by
  intro f u hu; exact (notMem_empty u hu).elim
 have hfilt:(univ.filter (fun f:Fin n->Fin c=>Vn f ∅∧¬ Vn f A)) =
   univ.filter (fun f:Fin n->Fin c=>¬ Vn f A):=by
  ext f; simp [htriv f]
 rw [hfilt] at hbad
 have hdisj:Disjoint (univ.filter (fun f:Fin n->Fin c=>Vn f A))
   (univ.filter (fun f:Fin n->Fin c=>¬ Vn f A)):=by
  rw [disjoint_left];intro f hf1 hf2;exact (mem_filter.mp hf2).2 (mem_filter.mp hf1).2
 have hun:univ.filter (fun f:Fin n->Fin c=>Vn f A) ∪
   univ.filter (fun f:Fin n->Fin c=>¬ Vn f A)=univ:=by
  ext f; simp [em]
 have hpart:(univ.filter (fun f:Fin n->Fin c=>Vn f A)).card +
   (univ.filter (fun f:Fin n->Fin c=>¬ Vn f A)).card=c^n:=by
  rw [← card_union_of_disjoint hdisj,hun,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
 omega
private def Qh {n:ℕ} (M:Finset (Finset (Fin n))) (S:Finset (Fin n)):Prop :=
 ∃ A ∈ M,A ⊆ S
private def Vy {n c:ℕ} (M:Finset (Finset (Fin n))) (f:Fin n->Fin c):Prop :=
 ∃ A ∈ M,Vn f A
private instance {n c:ℕ} (M:Finset (Finset (Fin n))) (f:Fin n->Fin c):Decidable (Vy M f):=by
 unfold Vy; infer_instance
private lemma Qu {n c l p:ℕ} (hl2:2<=l) (hp:2<=p) (hlc:l*(l - 1)<=c) :
  ∀ (sz:ℕ) (M:Finset (Finset (Fin n))),
   M.card<=sz ->
   (∀ A ∈ M,A.card<=l) ->
   ∃ M':Finset (Finset (Fin n)),
    M'.card<=l.factorial*(p - 1)^l ∧
    (∀ A ∈ M',A.card<=l) ∧
    (∀ S:Finset (Fin n),Qh M S->Qh M' S) ∧
    2^p*(univ.filter (fun f:Fin n->Fin c=>Vy M' f∧¬ Vy M f)).card <=
     M.card*c^n:=by
 intro sz
 induction sz with
 | zero =>
  intro M hMsz hcard
  have hM0:M.card=0:=Nat.eq_zero_of_le_zero hMsz
  refine ⟨M,by omega,hcard,fun _ h=>h,?_⟩
  have hem:univ.filter (fun f:Fin n->Fin c=>Vy M f∧¬ Vy M f)=∅:=by
   ext f; simp
  rw [hem,card_empty,Nat.mul_zero]
  exact Nat.zero_le _
 | succ s ih =>
  intro M hMsz hcard
  by_cases hle:M.card<=l.factorial*(p - 1)^l
  ·
   refine ⟨M,hle,hcard,fun _ h=>h,?_⟩
   have hem:univ.filter (fun f:Fin n->Fin c=>Vy M f∧¬ Vy M f)=∅:=by
    ext f; simp
   rw [hem,card_empty,Nat.mul_zero];exact Nat.zero_le _
  ·
   have hgt:l.factorial*(p - 1)^l < M.card:=Nat.lt_of_not_ge hle;obtain ⟨F,hFM,K,hFcard,hFsf⟩:=Ka l p M hp hcard hgt;let M1:=insert K (M \ F)
   have hM1card:M1.card<=M.card - 1:=by
    have h1:M1.card<=(M \ F).card+1:=card_insert_le K (M \ F);have h2:(M \ F).card=M.card - F.card:=card_sdiff_of_subset hFM;have h3:p<=M.card:=hFcard ▸ card_le_card hFM;omega
   have hM1sz:M1.card<=s:=by omega
   have hM1el:∀ A ∈ M1,A.card<=l:=by
    intro A hA;rcases mem_insert.mp hA with rfl | hAsd
    ·
     have hFne:F.Nonempty:=card_pos.mp (by omega);obtain ⟨B,hBF⟩:=hFne;exact (card_le_card (hFsf.1 B hBF)).trans (hcard B (hFM hBF))
    · exact hcard A (mem_sdiff.mp hAsd).1
   obtain ⟨M',hM'card,hM'el,hM'pos,hM'neg⟩:=ih M1 hM1sz hM1el
   have hpos1:∀ S:Finset (Fin n),Qh M S->Qh M1 S:=by
    intro S ⟨A,hAM,hAS⟩
    by_cases hAF:A ∈ F
    · exact ⟨K,mem_insert_self K _,(hFsf.1 A hAF).trans hAS⟩
    · exact ⟨A,mem_insert_of_mem (mem_sdiff.mpr ⟨hAM,hAF⟩),hAS⟩
   have hneg1_sub:univ.filter (fun f:Fin n->Fin c=>Vy M1 f∧¬ Vy M f) ⊆
     univ.filter (fun f:Fin n->Fin c=>Vn f K∧∀ A ∈ F,¬ Vn f A):=by
    intro f hf;have ⟨⟨B,hBM1,hrbB⟩,hnotM⟩:=(mem_filter.mp hf).2;refine mem_filter.mpr ⟨mem_univ f,?_,?_⟩
    ·
     rcases mem_insert.mp hBM1 with rfl | hBsd
     · exact hrbB
     · exact (hnotM ⟨B,(mem_sdiff.mp hBsd).1,hrbB⟩).elim
    ·
     intro A hAF hrbA;exact hnotM ⟨A,hFM hAF,hrbA⟩
   have hneg1:2^p*(univ.filter (fun f:Fin n->Fin c=>Vy M1 f∧¬ Vy M f)).card<=c^n:=by
    have hb:=Yh hl2 hlc K F (fun A hA=>hcard A (hFM hA)) hFsf;rw [hFcard] at hb;exact (Nat.mul_le_mul_left _ (card_le_card hneg1_sub)).trans hb
   have hneg_tri:univ.filter (fun f:Fin n->Fin c=>Vy M' f∧¬ Vy M f) ⊆
     univ.filter (fun f:Fin n->Fin c=>Vy M' f∧¬ Vy M1 f) ∪
     univ.filter (fun f:Fin n->Fin c=>Vy M1 f∧¬ Vy M f):=by
    intro f hf;have ⟨hM'f,hnotMf⟩:=(mem_filter.mp hf).2
    by_cases hM1f:Vy M1 f
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ f,hM1f,hnotMf⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ f,hM'f,hM1f⟩)
   refine ⟨M',hM'card,hM'el,fun S hS=>hM'pos S (hpos1 S hS),?_⟩
   have hMpos:1<=M.card:=by
    have h3:p<=M.card:=hFcard ▸ card_le_card hFM;omega
   calc
    2^p*(univ.filter (fun f:Fin n->Fin c=>Vy M' f∧¬ Vy M f)).card
    _<=2^p*((univ.filter (fun f:Fin n->Fin c=>Vy M' f∧¬ Vy M1 f)).card +
      (univ.filter (fun f:Fin n->Fin c=>Vy M1 f∧¬ Vy M f)).card) :=
     Nat.mul_le_mul_left _ ((card_le_card hneg_tri).trans (card_union_le _ _))
    _=2^p*(univ.filter (fun f:Fin n->Fin c=>Vy M' f∧¬ Vy M1 f)).card +
      2^p*(univ.filter (fun f:Fin n->Fin c=>Vy M1 f∧¬ Vy M f)).card :=
     Nat.mul_add _ _ _
    _<=M1.card*c^n+c^n:=Nat.add_le_add hM'neg hneg1
    _=(M1.card+1)*c^n:=by ring
    _<=M.card*c^n:=Nat.mul_le_mul_right _ (by omega)
private def Xw (i j:ℕ):ℕ:=j*(j - 1)/2+i
private lemma X7 (j:ℕ):(j+1)*j/2=j*(j - 1)/2+j:=by
 cases j with
 | zero=>simp
 | succ r =>
  simp only [Nat.add_sub_cancel]
  have h:(r+1+1)*(r+1)=(r+1)*r+2*(r+1):=by ring
  rw [h,Nat.add_mul_div_left _ _ (by omega)]
private lemma Yi {a b:ℕ} (hab:a<=b):a*(a - 1)/2<=b*(b - 1)/2 :=
 Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))
private lemma Kq {n i j:ℕ} (hij:i < j) (hjn:j < n) :
  Xw i j < n*(n - 1)/2:=by
 unfold Xw
 have h1:j*(j - 1)/2+i < (j+1)*j/2:=by
  rw [X7]; omega
 have h2:(j+1)*j/2<=n*(n - 1)/2:=by
  have:=Yi (a:=j+1) (b:=n) (by omega)
  simpa using this
 omega
private lemma Kg {i1 j1 i2 j2:ℕ} (h1:i1 < j1) (h2:i2 < j2)
  (heq:Xw i1 j1=Xw i2 j2):i1=i2∧j1=j2:=by
 unfold Xw at heq
 by_cases hj:j1=j2
 · subst hj; exact ⟨by omega,rfl⟩
 ·
  rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
  ·
   have hle:(j1+1)*j1/2<=j2*(j2 - 1)/2:=by
    have:=Yi (a:=j1+1) (b:=j2) (by omega)
    simpa using this
   rw [X7] at hle;omega
  ·
   have hle:(j2+1)*j2/2<=j1*(j1 - 1)/2:=by
    have:=Yi (a:=j2+1) (b:=j1) (by omega)
    simpa using this
   rw [X7] at hle;omega
private lemma Zx:∀ (n w:ℕ),w < n*(n - 1)/2 ->
  ∃ i j:Fin n,(i:ℕ) < (j:ℕ)∧Xw i j=w:=by
 intro n
 induction n with
 | zero=>intro w hw; simp at hw
 | succ r ih =>
  intro w hw
  have hr:(r+1)*r/2=r*(r - 1)/2+r:=X7 r
  simp only [Nat.add_sub_cancel] at hw
  rw [hr] at hw
  by_cases hlt:w < r*(r - 1)/2
  ·
   obtain ⟨i,j,hij,heq⟩:=ih w hlt;exact ⟨⟨i.val,by omega⟩,⟨j.val,by omega⟩,hij,heq⟩
  ·
   refine ⟨⟨w - r*(r - 1)/2,by omega⟩,⟨r,by omega⟩,by dsimp; omega,?_⟩;unfold Xw
   dsimp
   omega
private noncomputable def z8 (n:ℕ) (w:Fin (n*(n - 1)/2)):Finset (Fin n) :=
 let h:=Zx n w.val w.isLt
 {Classical.choose h,Classical.choose (Classical.choose_spec h)}
private lemma Z3 (n:ℕ) (w:Fin (n*(n - 1)/2)) :
  ∃ i j:Fin n,(i:ℕ) < (j:ℕ)∧Xw i j=w.val∧z8 n w={i,j}:=by
 let h:=Zx n w.val w.isLt
 refine ⟨Classical.choose h,Classical.choose (Classical.choose_spec h),
  (Classical.choose_spec (Classical.choose_spec h)).1,
  (Classical.choose_spec (Classical.choose_spec h)).2,rfl⟩
private def Y3 {n:ℕ} (S:Finset (Fin n)):Fin (n*(n - 1)/2)->Bool :=
 fun w=>decide (∃ i j:Fin n,(i:ℕ) < (j:ℕ)∧Xw i j=w.val∧i ∈ S∧j ∈ S)
private def Z4 {n c:ℕ} (f:Fin n->Fin c):Fin (n*(n - 1)/2)->Bool :=
 fun w=>decide (∃ i j:Fin n,(i:ℕ) < (j:ℕ)∧Xw i j=w.val∧f i≠f j)
private lemma J3 {n:ℕ} (S:Finset (Fin n)) (i j:Fin n) (hij:(i:ℕ) < (j:ℕ)) :
  (List.ofFn (Y3 S)).getD (Xw i j) false=true↔i ∈ S∧j ∈ S:=by
 have hlt:Xw i j < n*(n - 1)/2:=Kq hij j.isLt
 rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn]
 simp only [hlt,↓reduceDIte,Option.getD_some,Y3,decide_eq_true_eq]
 constructor
 ·
  rintro ⟨i',j',hij',heq,hi',hj'⟩
  obtain ⟨h1,h2⟩:=Kg hij' hij heq
  have hi:i'=i:=Fin.ext h1
  have hj:j'=j:=Fin.ext h2
  subst hi; subst hj; exact ⟨hi',hj'⟩
 ·
  rintro ⟨hi,hj⟩
  exact ⟨i,j,hij,rfl,hi,hj⟩
private lemma Kh {n c:ℕ} (f:Fin n->Fin c) (i j:Fin n) (hij:(i:ℕ) < (j:ℕ)) :
  (List.ofFn (Z4 f)).getD (Xw i j) false=true↔f i≠f j:=by
 have hlt:Xw i j < n*(n - 1)/2:=Kq hij j.isLt
 rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn]
 simp only [hlt,↓reduceDIte,Option.getD_some,Z4,decide_eq_true_eq]
 constructor
 ·
  rintro ⟨i',j',hij',heq,hne⟩
  obtain ⟨h1,h2⟩:=Kg hij' hij heq
  have hi:i'=i:=Fin.ext h1
  have hj:j'=j:=Fin.ext h2
  subst hi; subst hj; exact hne
 ·
  intro hne
  exact ⟨i,j,hij,rfl,hne⟩
private def Wi (gs:List Gate) (x:List Bool):List Bool :=
 gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)]) x
private lemma Je (gs:List Gate):∀ x:List Bool,(Wi gs x).length=x.length+gs.length:=by
 induction gs with
 | nil=>intro x; simp [Wi]
 | cons g gs ih =>
  intro x;change (Wi gs (x ++ [g.op.eval (g.inputs.map fun i=>x.getD i false)])).length=x.length+(gs.length+1);rw [ih]
  simp; omega
private lemma Qa (gs1 gs2:List Gate) (x:List Bool) :
  Wi (gs1 ++ gs2) x=Wi gs2 (Wi gs1 x):=by
 simp [Wi,List.foldl_append]
private lemma Xb {α:Type*} (l:List α) (a d:α) (w:ℕ) :
  (l ++ [a]).getD w d=if w < l.length then l.getD w d else if w=l.length then a else d:=by
 by_cases hlt:w < l.length
 · simp only [hlt,↓reduceIte,List.getD_eq_getElem?_getD,List.getElem?_append_left hlt]
 ·
  simp only [hlt,↓reduceIte]
  by_cases heq:w=l.length
  ·
   subst heq;simp [List.getD_eq_getElem?_getD]
  ·
   simp only [heq,↓reduceIte,List.getD_eq_getElem?_getD];rw [List.getElem?_eq_none (by simp; omega)];rfl
private lemma Q5 {n k:ℕ} (T:Finset (Fin n)) (hTk:T.card<=k) :
  ((univ:Finset (Fin n)).powersetCard k |>.filter (fun S=>T ⊆ S)).card =
   Nat.choose (n - T.card) (k - T.card):=by
 let lhs:=(univ:Finset (Fin n)).powersetCard k |>.filter (fun S=>T ⊆ S)
 let rhs:=((univ:Finset (Fin n)) \ T).powersetCard (k - T.card)
 have hcard:lhs.card=rhs.card:=by
  refine card_bij (fun S _=>S \ T) ?_ ?_ ?_
  ·
   intro S hS;have hSp:=(mem_filter.mp hS).1;have hTS:=(mem_filter.mp hS).2;have hSc:S.card=k:=(mem_powersetCard.mp hSp).2;rw [mem_powersetCard];refine ⟨sdiff_subset_sdiff (subset_univ S) (by rfl),?_⟩;rw [card_sdiff_of_subset hTS,hSc]
  ·
   intro S1 hS1 S2 hS2 hEq;have h1:=(mem_filter.mp hS1).2;have h2:=(mem_filter.mp hS2).2
   have:=congrArg (· ∪ T) hEq
   rwa [sdiff_union_of_subset h1,sdiff_union_of_subset h2] at this
  ·
   intro R hR;have hRsub:R ⊆ univ \ T:=(mem_powersetCard.mp hR).1;have hRc:R.card=k - T.card:=(mem_powersetCard.mp hR).2
   have hdisj:Disjoint R T:=by
    rw [disjoint_left];intro x hxR hxT;exact (mem_sdiff.mp (hRsub hxR)).2 hxT
   refine ⟨R ∪ T,?_,union_sdiff_cancel_right hdisj⟩;rw [mem_filter,mem_powersetCard];refine ⟨⟨subset_univ _,?_⟩,subset_union_right⟩;rw [card_union_of_disjoint hdisj,hRc];omega
 rw [hcard,card_powersetCard,card_sdiff_of_subset (subset_univ T),card_univ,Fintype.card_fin]
private lemma z3 {n c k l p:ℕ}
  (hl2:2<=l) (hp:2<=p) (hlc:l*(l - 1)<=c) (_hck:c < k) (hkn:k<=n)
  (gs:List Gate) (hgs:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or}:Set GateOp)∧g.inputs.length<=2) :
  let m:=l.factorial*(p - 1)^l
  ∃ (approx:List (Finset (Finset (Fin n))))
   (errPos:Finset (Finset (Fin n)))
   (errNeg:Finset (Fin n->Fin c)),
   approx.length=n*(n - 1)/2+gs.length ∧
   (∀ M ∈ approx,M.card<=m∧∀ A ∈ M,A.card<=l) ∧
   errPos.card<=gs.length*(m^2*Nat.choose (n - (l+1)) (k - (l+1))) ∧
   2^p*errNeg.card<=gs.length*(m^2*c^n) ∧
   (∀ S:Finset (Fin n),S.card=k->S ∉ errPos->∀ w:ℕ,
    (Wi gs (List.ofFn (Y3 S))).getD w false=true->Qh (approx.getD w ∅) S) ∧
   (∀ f:Fin n->Fin c,f ∉ errNeg->∀ w:ℕ,
    Vy (approx.getD w ∅) f->(Wi gs (List.ofFn (Z4 f))).getD w false=true):=by
 intro m
 have hm2:2<=m:=by
  have h1:2<=l.factorial:=by
   obtain ⟨r,rfl⟩:∃ r,l=r+2:=⟨l - 2,by omega⟩;have hrp:1<=r.factorial:=Nat.factorial_pos r;simp only [Nat.factorial_succ];have hmid:1<=(r+1)*r.factorial:=(by omega:1<=1*1).trans (Nat.mul_le_mul (by omega) hrp)
   exact (by omega:2<=2*1).trans (Nat.mul_le_mul (by omega) hmid)
  have h2:1<=(p - 1)^l:=Nat.one_le_pow l (p - 1) (by omega);exact (by omega:2<=2*1).trans (Nat.mul_le_mul h1 h2)
 induction gs using List.reverseRecOn with
 | nil =>
  let initA:List (Finset (Finset (Fin n))):=List.ofFn (fun w:Fin (n*(n - 1)/2)=>{z8 n w});refine ⟨initA,∅,∅,by simp [initA],?_,by simp,by simp,?_,?_⟩
  ·
   intro M hM;rw [List.mem_ofFn] at hM;obtain ⟨w,rfl⟩:=hM;refine ⟨by simp; omega,?_⟩;intro A hA;rw [mem_singleton.mp hA];obtain ⟨i,j,_,_,hwp⟩:=Z3 n w;rw [hwp];exact (card_le_two).trans hl2
  ·
   intro S _ _ w hw;simp only [Wi,List.foldl_nil] at hw
   by_cases hlt:w < n*(n - 1)/2
   ·
    obtain ⟨i,j,hij,heq,hwp⟩:=Z3 n ⟨w,hlt⟩
    have hgetA:initA.getD w ∅={{i,j}}:=by
     simp only [initA,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hlt,↓reduceDIte,Option.getD_some,hwp]
    rw [hgetA];dsimp at heq; rw [← heq,J3 S i j hij] at hw;refine ⟨{i,j},mem_singleton_self _,?_⟩;intro z hz;rcases mem_insert.mp hz with rfl | hz2
    · exact hw.1
    · rw [mem_singleton.mp hz2]; exact hw.2
   ·
    rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn] at hw;simp [hlt] at hw
  ·
   intro f _ w hw;simp only [Wi,List.foldl_nil]
   by_cases hlt:w < n*(n - 1)/2
   ·
    obtain ⟨i,j,hij,heq,hwp⟩:=Z3 n ⟨w,hlt⟩
    have hgetA:initA.getD w ∅={{i,j}}:=by
     simp only [initA,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hlt,↓reduceDIte,Option.getD_some,hwp]
    rw [hgetA] at hw;obtain ⟨A,hA,hrb⟩:=hw;rw [mem_singleton.mp hA] at hrb
    have hneij:i≠j:=fun h=>by subst h; omega
    have hfi:f i≠f j:=hrb i (mem_insert_self i _) j (mem_insert_of_mem (mem_singleton_self j)) hneij;dsimp at heq; rw [← heq,Kh f i j hij];exact hfi
   ·
    have hgetA:initA.getD w ∅=∅:=by
     simp only [initA,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hlt,↓reduceDIte,Option.getD_none]
    rw [hgetA] at hw;obtain ⟨A,hA,_⟩:=hw;exact (notMem_empty A hA).elim
 | append_singleton gs g ih =>
  have hgs':∀ g' ∈ gs,g'.op ∈ ({GateOp.and,GateOp.or}:Set GateOp)∧g'.inputs.length<=2 :=
   fun g' hg'=>hgs g' (List.mem_append_left [g] hg')
  have hg:g.op ∈ ({GateOp.and,GateOp.or}:Set GateOp)∧g.inputs.length<=2 :=
   hgs g (List.mem_append_right gs (List.mem_singleton_self g))
  obtain ⟨approx,errPos,errNeg,hAlen,hAok,hPosc,hNegc,hPosInv,hNegInv⟩:=ih hgs'
  have hget_ok:∀ u:ℕ,(approx.getD u ∅).card<=m∧∀ A ∈ approx.getD u ∅,A.card<=l:=by
   intro u
   by_cases hu:u < approx.length
   ·
    have hmem:approx.getD u ∅ ∈ approx:=by
     rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hu];exact List.getElem_mem hu
    exact hAok _ hmem
   ·
    have hnil:approx.getD u ∅=∅:=by
     rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hu)]; rfl
    rw [hnil]; simp
  have hstep_exists:∃ (Mnew:Finset (Finset (Fin n)))
    (dPos:Finset (Finset (Fin n)))
    (dNeg:Finset (Fin n->Fin c)),
    (Mnew.card<=m∧∀ A ∈ Mnew,A.card<=l) ∧
    dPos.card<=m^2*Nat.choose (n - (l+1)) (k - (l+1)) ∧
    2^p*dNeg.card<=m^2*c^n ∧
    (∀ S:Finset (Fin n),S.card=k->S ∉ errPos->S ∉ dPos ->
     g.op.eval (g.inputs.map fun i=>(Wi gs (List.ofFn (Y3 S))).getD i false)=true ->
     Qh Mnew S) ∧
    (∀ f:Fin n->Fin c,f ∉ errNeg->f ∉ dNeg ->
     Vy Mnew f ->
     g.op.eval (g.inputs.map fun i=>(Wi gs (List.ofFn (Z4 f))).getD i false)=true):=by
   have hlen2:g.inputs.length<=2:=hg.2
   have hop:g.op=GateOp.and∨g.op=GateOp.or:=by
    simpa [Set.mem_insert_iff,Set.mem_singleton_iff] using hg.1
   match hin:g.inputs with
   | [] =>
    rcases hop with h1 | h2
    ·
     refine ⟨{∅},∅,∅,⟨by simp; omega,fun A hA=>by rw [mem_singleton.mp hA]; simp⟩,
      by simp,by simp,?_,?_⟩
     · intro S _ _ _ _; exact ⟨∅,mem_singleton_self ∅,empty_subset S⟩
     · intro f _ _ _; simp [h1,GateOp.eval]
    ·
     refine ⟨∅,∅,∅,⟨by simp,fun A hA=>(notMem_empty A hA).elim⟩,
      by simp,by simp,?_,?_⟩
     · intro S _ _ _ hval; simp [h2,GateOp.eval] at hval
     · intro f _ _ ⟨A,hA,_⟩; exact (notMem_empty A hA).elim
   | [u] =>
    refine ⟨approx.getD u ∅,∅,∅,hget_ok u,by simp,by simp,?_,?_⟩
    ·
     intro S hSk hS _ hval
     have hu:(Wi gs (List.ofFn (Y3 S))).getD u false=true:=by
      rcases hop with h1 | h1<;>simpa [h1,GateOp.eval] using hval
     exact hPosInv S hSk hS u hu
    ·
     intro f hf _ hne;have hu:=hNegInv f hf u hne;rcases hop with h1 | h1<;>simpa [h1,GateOp.eval] using hu
   | [u,v] =>
    let Mu:=approx.getD u ∅;let Mv:=approx.getD v ∅;have hMu:=hget_ok u;have hMv:=hget_ok v;rcases hop with h1 | h2
    ·
     let ProdU:=(Mu ×ˢ Mv).image (fun ab=>ab.1 ∪ ab.2);let Keep:=ProdU.filter (fun T=>T.card<=l);let Drop:=ProdU.filter (fun T=>l < T.card)
     have hProd_card:ProdU.card<=m^2:=by
      calc
       ProdU.card
       _<=(Mu ×ˢ Mv).card:=card_image_le
       _=Mu.card*Mv.card:=card_product Mu Mv
       _<=m*m:=Nat.mul_le_mul hMu.1 hMv.1
       _=m^2:=by ring
     have hKeep_card:Keep.card<=m^2:=(card_filter_le _ _).trans hProd_card;have hDrop_card:Drop.card<=m^2:=(card_filter_le _ _).trans hProd_card
     obtain ⟨Mnew,hMnew_c,hMnew_el,hMnew_pos,hMnew_neg⟩ :=
      Qu (c:=c) hl2 hp hlc Keep.card Keep le_rfl (fun T hT=>(mem_filter.mp hT).2)
     let dPos:=((univ:Finset (Fin n)).powersetCard k).filter (fun S=>∃ T ∈ Drop,T ⊆ S);let dNeg:=univ.filter (fun f:Fin n->Fin c=>Vy Mnew f∧¬ Vy Keep f)
     have hdPos_card:dPos.card<=m^2*Nat.choose (n - (l+1)) (k - (l+1)):=by
      have hsub:dPos ⊆ Drop.biUnion (fun T=>((univ:Finset (Fin n)).powersetCard k).filter (fun S=>T ⊆ S)):=by
       intro S hS;have ⟨hSp,T,hTD,hTS⟩:=mem_filter.mp hS;exact mem_biUnion.mpr ⟨T,hTD,mem_filter.mpr ⟨hSp,hTS⟩⟩
      have hTle:∀ T ∈ Drop,
        (((univ:Finset (Fin n)).powersetCard k).filter (fun S=>T ⊆ S)).card <=
         Nat.choose (n - (l+1)) (k - (l+1)):=by
       intro T hTD;have hTl:l+1<=T.card:=(mem_filter.mp hTD).2
       by_cases hTk:T.card<=k
       ·
        rw [Q5 T hTk];exact Kp hkn hTl hTk
       ·
        have hem:((univ:Finset (Fin n)).powersetCard k).filter (fun S=>T ⊆ S)=∅:=by
         rw [filter_eq_empty_iff];intro S hSp hTS;have hSc:S.card=k:=(mem_powersetCard.mp hSp).2
         have:=card_le_card hTS
         omega
        rw [hem,card_empty];exact Nat.zero_le _
      calc
       dPos.card
       _<=(Drop.biUnion (fun T=>((univ:Finset (Fin n)).powersetCard k).filter (fun S=>T ⊆ S))).card :=
        card_le_card hsub
       _<=∑ T ∈ Drop,(((univ:Finset (Fin n)).powersetCard k).filter (fun S=>T ⊆ S)).card :=
        card_biUnion_le
       _<=∑ _T ∈ Drop,Nat.choose (n - (l+1)) (k - (l+1)):=sum_le_sum hTle
       _=Drop.card*Nat.choose (n - (l+1)) (k - (l+1)):=by simp
       _<=m^2*Nat.choose (n - (l+1)) (k - (l+1)):=Nat.mul_le_mul_right _ hDrop_card
     refine ⟨Mnew,dPos,dNeg,⟨hMnew_c,hMnew_el⟩,hdPos_card,
      hMnew_neg.trans (Nat.mul_le_mul_right _ hKeep_card),?_,?_⟩
     ·
      intro S hSk hS hSd hval;simp only [h1,GateOp.eval,List.map_cons,List.map_nil,List.all_cons,List.all_nil,id_eq,Bool.and_true,Bool.and_eq_true] at hval;obtain ⟨A,hAMu,hAS⟩:=hPosInv S hSk hS u hval.1
      obtain ⟨B,hBMv,hBS⟩:=hPosInv S hSk hS v hval.2
      have hUmem:A ∪ B ∈ ProdU :=
       mem_image.mpr ⟨(A,B),mem_product.mpr ⟨hAMu,hBMv⟩,rfl⟩
      have hUsub:A ∪ B ⊆ S:=union_subset hAS hBS
      have hUle:(A ∪ B).card<=l:=by
       by_contra hgt
       have hlt:l < (A ∪ B).card:=Nat.lt_of_not_ge hgt;apply hSd
       exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ S,hSk⟩,
        A ∪ B,mem_filter.mpr ⟨hUmem,hlt⟩,hUsub⟩
      exact hMnew_pos S ⟨A ∪ B,mem_filter.mpr ⟨hUmem,hUle⟩,hUsub⟩
     ·
      intro f hf hfd hne
      have hKeepf:Vy Keep f:=by
       by_contra hnot
       exact hfd (mem_filter.mpr ⟨mem_univ f,hne,hnot⟩)
      obtain ⟨T,hTKeep,hrbT⟩:=hKeepf;obtain ⟨⟨A,B⟩,hAB,rfl⟩:=mem_image.mp (mem_filter.mp hTKeep).1;have hAMu:A ∈ Mu:=(mem_product.mp hAB).1;have hBMv:B ∈ Mv:=(mem_product.mp hAB).2
      have hrbA:Vn f A:=fun x hx y hy hxy =>
       hrbT x (mem_union_left B hx) y (mem_union_left B hy) hxy
      have hrbB:Vn f B:=fun x hx y hy hxy =>
       hrbT x (mem_union_right A hx) y (mem_union_right A hy) hxy
      have hu:=hNegInv f hf u ⟨A,hAMu,hrbA⟩;have hv:=hNegInv f hf v ⟨B,hBMv,hrbB⟩;simp only [h1,GateOp.eval,List.map_cons,List.map_nil,List.all_cons,List.all_nil,id_eq,Bool.and_true,hu,hv]
    ·
     let U:=Mu ∪ Mv
     have hUcard:U.card<=m^2:=by
      calc
       U.card
       _<=Mu.card+Mv.card:=card_union_le Mu Mv
       _<=m+m:=Nat.add_le_add hMu.1 hMv.1
       _=2*m:=by ring
       _<=m*m:=Nat.mul_le_mul_right m hm2
       _=m^2:=by ring
     have hUel:∀ A ∈ U,A.card<=l:=by
      intro A hA;rcases mem_union.mp hA with h1 | h2
      · exact hMu.2 A h1
      · exact hMv.2 A h2
     obtain ⟨Mnew,hMnew_c,hMnew_el,hMnew_pos,hMnew_neg⟩ :=
      Qu (c:=c) hl2 hp hlc U.card U le_rfl hUel
     let dNeg:=univ.filter (fun f:Fin n->Fin c=>Vy Mnew f∧¬ Vy U f)
     refine ⟨Mnew,∅,dNeg,⟨hMnew_c,hMnew_el⟩,by simp,
      hMnew_neg.trans (Nat.mul_le_mul_right _ hUcard),?_,?_⟩
     ·
      intro S hSk hS _ hval;simp only [h2,GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,Bool.or_false,Bool.or_eq_true] at hval;rcases hval with hu | hv
      ·
       obtain ⟨A,hAMu,hAS⟩:=hPosInv S hSk hS u hu;exact hMnew_pos S ⟨A,mem_union_left Mv hAMu,hAS⟩
      ·
       obtain ⟨B,hBMv,hBS⟩:=hPosInv S hSk hS v hv;exact hMnew_pos S ⟨B,mem_union_right Mu hBMv,hBS⟩
     ·
      intro f hf hfd hne
      have hUf:Vy U f:=by
       by_contra hnot
       exact hfd (mem_filter.mpr ⟨mem_univ f,hne,hnot⟩)
      obtain ⟨A,hAU,hrbA⟩:=hUf;rcases mem_union.mp hAU with hAMu | hAMv
      ·
       have hu:=hNegInv f hf u ⟨A,hAMu,hrbA⟩;simp only [h2,GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,Bool.or_false,hu,Bool.true_or]
      ·
       have hv:=hNegInv f hf v ⟨A,hAMv,hrbA⟩;simp only [h2,GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,Bool.or_false,hv,Bool.or_true]
   | _ :: _ :: _ :: _ =>
    simp [hin] at hlen2
  obtain ⟨Mnew,dPos,dNeg,hMnewOk,hdPos_c,hdNeg_c,hStepPos,hStepNeg⟩:=hstep_exists;refine ⟨approx ++ [Mnew],errPos ∪ dPos,errNeg ∪ dNeg,?_,?_,?_,?_,?_,?_⟩
  · simp [hAlen]; omega
  ·
   intro M hM;rcases List.mem_append.mp hM with h1 | h2
   · exact hAok M h1
   · rw [List.mem_singleton.mp h2]; exact hMnewOk
  ·
   calc
    (errPos ∪ dPos).card
    _<=errPos.card+dPos.card:=card_union_le _ _
    _<=gs.length*(m^2*Nat.choose (n - (l+1)) (k - (l+1))) +
      m^2*Nat.choose (n - (l+1)) (k - (l+1)):=Nat.add_le_add hPosc hdPos_c
    _=(gs.length+1)*(m^2*Nat.choose (n - (l+1)) (k - (l+1))):=by ring
    _=(gs ++ [g]).length*(m^2*Nat.choose (n - (l+1)) (k - (l+1))):=by simp
  ·
   calc
    2^p*(errNeg ∪ dNeg).card
    _<=2^p*(errNeg.card+dNeg.card):=Nat.mul_le_mul_left _ (card_union_le _ _)
    _=2^p*errNeg.card+2^p*dNeg.card:=Nat.mul_add _ _ _
    _<=gs.length*(m^2*c^n)+m^2*c^n:=Nat.add_le_add hNegc hdNeg_c
    _=(gs.length+1)*(m^2*c^n):=by ring
    _=(gs ++ [g]).length*(m^2*c^n):=by simp
  ·
   intro S hSk hS w hw;have hS1:S ∉ errPos:=fun h=>hS (mem_union_left dPos h);have hS2:S ∉ dPos:=fun h=>hS (mem_union_right errPos h);rw [Qa] at hw
   change (Wi gs (List.ofFn (Y3 S)) ++
    [g.op.eval (g.inputs.map fun i=>(Wi gs (List.ofFn (Y3 S))).getD i false)]).getD w false=true at hw
   have hWlen:(Wi gs (List.ofFn (Y3 S))).length=approx.length:=by
    rw [Je,List.length_ofFn,hAlen]
   rw [Xb,hWlen] at hw;rw [Xb]
   by_cases hlt:w < approx.length
   ·
    simp only [hlt,↓reduceIte] at hw ⊢;exact hPosInv S hSk hS1 w hw
   ·
    simp only [hlt,↓reduceIte] at hw ⊢
    by_cases heq:w=approx.length
    ·
     simp only [heq,↓reduceIte] at hw ⊢;exact hStepPos S hSk hS1 hS2 hw
    ·
     simp only [heq,↓reduceIte] at hw;exact (Bool.false_ne_true hw).elim
  ·
   intro f hf w hw;have hf1:f ∉ errNeg:=fun h=>hf (mem_union_left dNeg h);have hf2:f ∉ dNeg:=fun h=>hf (mem_union_right errNeg h);rw [Qa]
   change (Wi gs (List.ofFn (Z4 f)) ++
    [g.op.eval (g.inputs.map fun i=>(Wi gs (List.ofFn (Z4 f))).getD i false)]).getD w false=true
   have hWlen:(Wi gs (List.ofFn (Z4 f))).length=approx.length:=by
    rw [Je,List.length_ofFn,hAlen]
   rw [Xb,hWlen];rw [Xb] at hw
   by_cases hlt:w < approx.length
   ·
    simp only [hlt,↓reduceIte] at hw ⊢;exact hNegInv f hf1 w hw
   ·
    simp only [hlt,↓reduceIte] at hw ⊢
    by_cases heq:w=approx.length
    ·
     simp only [heq,↓reduceIte] at hw ⊢;exact hStepNeg f hf1 hf2 hw
    ·
     simp only [heq,↓reduceIte] at hw;obtain ⟨A,hA,_⟩:=hw;exact (notMem_empty A hA).elim
theorem solve:∀ (n c k l:ℕ) (C:PEqualNP.CircuitLowerBounds.Circuit),2<=l->l*(l - 1)<=c->c < k->PEqualNP.MetaComplexity.Monotone2 C->(∀ x:Fin (n*(n - 1)/2)->Bool,(∃ S:Finset (Fin n),S.card=k∧∀ i ∈ S,∀ j ∈ S,(i:ℕ) < (j:ℕ)->(List.ofFn x).getD ((j:ℕ)*((j:ℕ) - 1)/2+(i:ℕ)) false=true)->C.eval (List.ofFn x)=true)->(∀ x:Fin (n*(n - 1)/2)->Bool,(∃ f:Fin n->Fin c,∀ i j:Fin n,(i:ℕ) < (j:ℕ)->(List.ofFn x).getD ((j:ℕ)*((j:ℕ) - 1)/2+(i:ℕ)) false=true->f i≠f j)->C.eval (List.ofFn x)=false)->(n/(16*k*l^4*(Nat.log 2 n+1)^2))^l<=C.size:=by
 intro n c k l C hl2 hlc hck hmono hPos hNeg;let L:=Nat.log 2 n+1;let Q:=n/(16*k*l^4*L^2);change Q^l<=C.size
 by_cases hQ0:Q=0
 ·
  rw [hQ0,zero_pow (by omega)];exact Nat.zero_le _
 ·
  have hQ1:1<=Q:=Nat.pos_of_ne_zero hQ0
  have hQn:Q*(16*k*l^4*L^2)<=n:=by
   have:=Nat.div_mul_le_self n (16*k*l^4*L^2)
   exact this
  have hc2:2<=c:=by
   have:=Xe hl2
   omega
  have hk3:3<=k:=by omega
  have hL1:1<=L:=by omega
  have hl4:16<=l^4:=by
   calc
    16=2^4:=by norm_num
    _<=l^4:=Nat.pow_le_pow_left hl2 4
  have hkn_lt:k < n:=by
   have h1:16*k*l^4*L^2<=n:=by
    calc
     16*k*l^4*L^2=1*(16*k*l^4*L^2):=by ring
     _<=Q*(16*k*l^4*L^2):=Nat.mul_le_mul_right _ hQ1
     _<=n:=hQn
   have hL2:1<=L^2:=(by omega:1<=1*1).trans (by rw [sq]; exact Nat.mul_le_mul hL1 hL1)
   have h16k:16*k*16*1<=16*k*l^4*L^2 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left (16*k) hl4) hL2
   omega
  have hkn:k<=n:=Nat.le_of_lt hkn_lt
  have hl1k:l+1<=k:=by
   have:=Qj hl2
   omega
  let p:=1+3*l*L
  have hp2:2<=p:=by
   have:6<=3*l*L:=by nlinarith
   omega
  let m:=l.factorial*(p - 1)^l
  by_contra hlt_size
  have hsz:C.size<=Q^l:=by omega
  obtain ⟨approx,errPos,errNeg,hAlen,hAok,hPosc,hNegc,hPosInv,hNegInv⟩ :=
   z3 (c:=c) hl2 hp2 hlc hck hkn C.gates hmono
  have hpm:p - 1=3*l*L:=by omega
  have hm_le:m<=(3*l^2*L)^l:=by
   calc
    m=l.factorial*(3*l*L)^l:=by simp [m,hpm]
    _<=l^l*(3*l*L)^l:=Nat.mul_le_mul_right _ (J9 l)
    _=(l*(3*l*L))^l:=(Nat.mul_pow _ _ _).symm
    _=(3*l^2*L)^l:=by congr 1; ring
  have hm2_le:m^2<=(9*l^4*L^2)^l:=by
   calc
    m^2=m*m:=by ring
    _<=(3*l^2*L)^l*(3*l^2*L)^l:=Nat.mul_le_mul hm_le hm_le
    _=((3*l^2*L)*(3*l^2*L))^l:=(Nat.mul_pow _ _ _).symm
    _=(9*l^4*L^2)^l:=by congr 1; ring
  let Mout:=approx.getD C.output ∅
  have hMout_ok:Mout.card<=m∧∀ A ∈ Mout,A.card<=l:=by
   by_cases ho:C.output < approx.length
   ·
    have hmem:Mout ∈ approx:=by
     dsimp only [Mout];rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ho];exact List.getElem_mem ho
    exact hAok _ hmem
   ·
    have hnil:Mout=∅:=by
     dsimp only [Mout];rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt ho)]; rfl
    rw [hnil]; simp
  by_cases hMout_em:Mout=∅
  ·
   have hchoose_pos:0 < Nat.choose n k:=Nat.choose_pos hkn
   have hn_pos:0 < n:=by omega
   have hbase_le:Q*(9*k*l^4*L^2)<=n:=by
    have h916:9*k*l^4*L^2<=16*k*l^4*L^2:=by
     calc
      9*k*l^4*L^2=9*(k*l^4*L^2):=by ring
      _<=16*(k*l^4*L^2):=Nat.mul_le_mul_right _ (by omega)
      _=16*k*l^4*L^2:=by ring
    exact (Nat.mul_le_mul_left Q h916).trans hQn
   have hnum_lt:C.size*m^2*k^(l+1) < n^(l+1):=by
    calc
     C.size*m^2*k^(l+1)
     _<=Q^l*(9*l^4*L^2)^l*k^(l+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hsz hm2_le)
     _=(Q^l*(9*l^4*L^2)^l*k^l)*k:=by rw [pow_succ]; ring
     _=(Q*(9*l^4*L^2)*k)^l*k:=by rw [← Nat.mul_pow,← Nat.mul_pow]
     _=(Q*(9*k*l^4*L^2))^l*k:=by congr 2; ring
     _<=n^l*k:=Nat.mul_le_mul_right k (Nat.pow_le_pow_left hbase_le l)
     _ < n^l*n:=Nat.mul_lt_mul_of_pos_left hkn_lt (Nat.pow_pos hn_pos)
     _=n^(l+1):=(pow_succ n l).symm
   have herr_lt:errPos.card < Nat.choose n k:=by
    have hmul:errPos.card*n^(l+1) < Nat.choose n k*n^(l+1):=by
     calc
      errPos.card*n^(l+1)
      _<=(C.gates.length*(m^2*Nat.choose (n - (l+1)) (k - (l+1))))*n^(l+1) :=
       Nat.mul_le_mul_right _ hPosc
      _=(C.size*m^2)*(Nat.choose (n - (l+1)) (k - (l+1))*n^(l+1)):=by
       change (C.size*(m^2*Nat.choose (n - (l+1)) (k - (l+1))))*n^(l+1)=_; ring
      _<=(C.size*m^2)*(Nat.choose n k*k^(l+1)) :=
       Nat.mul_le_mul_left _ (Jm n k (l+1) hkn hl1k)
      _=Nat.choose n k*(C.size*m^2*k^(l+1)):=by ring
      _ < Nat.choose n k*n^(l+1):=Nat.mul_lt_mul_of_pos_left hnum_lt hchoose_pos
    exact Nat.lt_of_mul_lt_mul_right hmul
   have hcard_k:((univ:Finset (Fin n)).powersetCard k).card=Nat.choose n k:=by
    rw [card_powersetCard,card_univ,Fintype.card_fin]
   have hnot_sub:¬ ((univ:Finset (Fin n)).powersetCard k ⊆ errPos):=by
    intro hsub
    have:=card_le_card hsub
    omega
   obtain ⟨S,hSk_mem,hSnot⟩:=not_subset.mp hnot_sub;have hSk:S.card=k:=(mem_powersetCard.mp hSk_mem).2
   have hCtrue:C.eval (List.ofFn (Y3 S))=true:=by
    apply hPos (Y3 S);refine ⟨S,hSk,?_⟩;intro i hi j hj hij;exact (J3 S i j hij).mpr ⟨hi,hj⟩
   have hposOut:=hPosInv S hSk hSnot C.output hCtrue;change Qh Mout S at hposOut;rw [hMout_em] at hposOut;obtain ⟨A,hA,_⟩:=hposOut;exact notMem_empty A hA
  ·
   have hMout_ne:Mout.Nonempty:=nonempty_iff_ne_empty.mpr hMout_em;obtain ⟨A0,hA0⟩:=hMout_ne
   have hhalf:c^n<=2*(univ.filter (fun f:Fin n->Fin c=>Vy Mout f)).card:=by
    have h1:=Qk hl2 hlc A0 (hMout_ok.2 A0 hA0)
    have hsub:univ.filter (fun f:Fin n->Fin c=>Vn f A0) ⊆
      univ.filter (fun f:Fin n->Fin c=>Vy Mout f):=by
     intro f hf;exact mem_filter.mpr ⟨mem_univ f,A0,hA0,(mem_filter.mp hf).2⟩
    exact h1.trans (Nat.mul_le_mul_left 2 (card_le_card hsub))
   have hQbase:Q*(9*l^4*L^2)<=n:=by
    have h916:9*l^4*L^2<=16*k*l^4*L^2:=by
     have h9k:9<=16*k:=by omega
     calc
      9*l^4*L^2=9*(l^4*L^2):=by ring
      _<=(16*k)*(l^4*L^2):=Nat.mul_le_mul_right _ h9k
      _=16*k*l^4*L^2:=by ring
    exact (Nat.mul_le_mul_left Q h916).trans hQn
   have hn_lt_2L:n < 2^L:=Nat.lt_pow_succ_log_self (by omega:1 < 2) n
   have h2p_gt:2*(C.size*m^2) < 2^p:=by
    have h1:C.size*m^2<=n^l:=by
     calc
      C.size*m^2
      _<=Q^l*(9*l^4*L^2)^l:=Nat.mul_le_mul hsz hm2_le
      _=(Q*(9*l^4*L^2))^l:=(Nat.mul_pow _ _ _).symm
      _<=n^l:=Nat.pow_le_pow_left hQbase l
    have h2:n^l < (2^L)^l:=Nat.pow_lt_pow_left hn_lt_2L (by omega)
    have h3:(2^L)^l<=2^(3*l*L):=by
     rw [← pow_mul]
     have hle_exp:L*l<=3*l*L:=by
      calc
       L*l=1*(l*L):=by ring
       _<=3*(l*L):=Nat.mul_le_mul_right (l*L) (by omega)
       _=3*l*L:=by ring
     exact Nat.pow_le_pow_right (by omega) hle_exp
    have hlt1:C.size*m^2 < 2^(3*l*L):=lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
    have hp_eq:2^p=2*2^(3*l*L):=by
     dsimp only [p]; rw [pow_add,pow_one]
    rw [hp_eq];exact Nat.mul_lt_mul_of_pos_left hlt1 (by omega)
   have hc_pow_pos:0 < c^n:=Nat.pow_pos (by omega)
   have herr_lt:2*errNeg.card < c^n:=by
    have hmul:2^p*(2*errNeg.card) < 2^p*c^n:=by
     calc
      2^p*(2*errNeg.card)
      _=2*(2^p*errNeg.card):=by ring
      _<=2*(C.gates.length*(m^2*c^n)):=Nat.mul_le_mul_left 2 hNegc
      _=(2*(C.size*m^2))*c^n:=by
       change 2*(C.size*(m^2*c^n))=_; ring
      _ < 2^p*c^n:=Nat.mul_lt_mul_of_pos_right h2p_gt hc_pow_pos
    exact Nat.lt_of_mul_lt_mul_left hmul
   have hcard_lt:errNeg.card < (univ.filter (fun f:Fin n->Fin c=>Vy Mout f)).card:=by
    omega
   have hnot_sub:¬ (univ.filter (fun f:Fin n->Fin c=>Vy Mout f) ⊆ errNeg):=by
    intro hsub
    have:=card_le_card hsub
    omega
   obtain ⟨f,hfMem,hfNot⟩:=not_subset.mp hnot_sub;have hneOut:Vy Mout f:=(mem_filter.mp hfMem).2;have hCtrue:C.eval (List.ofFn (Z4 f))=true:=hNegInv f hfNot C.output hneOut
   have hCfalse:C.eval (List.ofFn (Z4 f))=false:=by
    apply hNeg (Z4 f);refine ⟨f,?_⟩;intro i j hij hedge;exact (Kh f i j hij).mp hedge
   rw [hCtrue] at hCfalse
   cases hCfalse
end MonoLower
def V0 (mSmall mBig i:ℕ):ℕ :=
 if i < mSmall then i else if i < mBig then mSmall else i - (mBig - mSmall)+1
def W8 (mSmall mBig:ℕ) (C:Circuit):Circuit :=
 ⟨⟨GateOp.or,[]⟩ :: C.gates.map (fun g=>⟨g.op,g.inputs.map (V0 mSmall mBig)⟩),
 V0 mSmall mBig C.output⟩
lemma Qv (mSmall mBig:ℕ) (C:Circuit) (hC:Monotone2 C) :
  Monotone2 (W8 mSmall mBig C):=by
 intro g hg
 simp only [W8,List.mem_cons,List.mem_map] at hg
 rcases hg with rfl | ⟨g0,hg0,rfl⟩
 · exact ⟨Or.inr rfl,by simp⟩
 ·
  obtain ⟨hop,hlen⟩:=hC g0 hg0
  exact ⟨hop,by simp [hlen]⟩
lemma Qw (mSmall mBig:ℕ) (C:Circuit) :
  (W8 mSmall mBig C).size=C.size+1:=by
 simp [Circuit.size,W8]
def Wl {mSmall mBig:ℕ} (x:Fin mSmall->Bool):Fin mBig->Bool :=
 fun idx=>if h:idx.1 < mSmall then x ⟨idx.1,h⟩ else false
lemma Qx {mSmall mBig:ℕ} (hm:mSmall<=mBig) (C:Circuit) (x:Fin mSmall->Bool) :
  (W8 mSmall mBig C).eval (List.ofFn x)=C.eval (List.ofFn (Wl (mBig:=mBig) x)):=by
 have hgetD_out:∀ (l:List Bool) (i:ℕ),l.length<=i->l.getD i false=false:=by
  intro l i hi;simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_none hi,Option.getD_none]
 have hgetD_app_lt:∀ (l:List Bool) (b:Bool) (i:ℕ),i < l.length->(l ++ [b]).getD i false=l.getD i false:=by
  intro l b i hi;simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hi]
 have hgetD_app_eq:∀ (l:List Bool) (b:Bool),(l ++ [b]).getD l.length false=b:=by
  intro l b;simp only [List.getD_eq_getElem?_getD];rw [List.getElem?_append_right (le_refl _),Nat.sub_self]; rfl
 have hstep:∀ (gs:List Gate) (k:ℕ) (wS wB:List Bool),
   wS.length=mSmall+1+k->wB.length=mBig+k ->
   (∀ i,i < mBig+k->wS.getD (V0 mSmall mBig i) false=wB.getD i false) ->
   let wS':=(gs.map (fun g=>(⟨g.op,g.inputs.map (V0 mSmall mBig)⟩:Gate))).foldl
    (fun w g=>w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)]) wS
   let wB':=gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)]) wB
   wS'.length=mSmall+1+(k+gs.length)∧wB'.length=mBig+(k+gs.length) ∧
   (∀ i,i < mBig+(k+gs.length)->wS'.getD (V0 mSmall mBig i) false=wB'.getD i false):=by
  intro gs
  induction gs with
  | nil=>intro k wS wB hS hB hEq; simpa using ⟨hS,hB,hEq⟩
  | cons g rest ih =>
   intro k wS wB hS hB hEq
   have harg:(g.inputs.map (V0 mSmall mBig)).map (fun i=>wS.getD i false) =
     g.inputs.map (fun i=>wB.getD i false):=by
    rw [List.map_map]; refine List.map_congr_left (fun i _=>?_);dsimp only [Function.comp]
    by_cases hi:i < mBig+k
    · exact hEq i hi
    ·
     have hgeS:wS.length<=V0 mSmall mBig i:=by
      unfold V0; rw [hS]; split_ifs<;>omega
     rw [hgetD_out wS _ hgeS,hgetD_out wB i (by omega)]
   set b:=g.op.eval (g.inputs.map fun i=>wB.getD i false)
   have hS1:(wS ++ [b]).length=mSmall+1+(k+1):=by simp [hS]; omega
   have hB1:(wB ++ [b]).length=mBig+(k+1):=by simp [hB]; omega
   have hEq1:∀ i,i < mBig+(k+1)->(wS ++ [b]).getD (V0 mSmall mBig i) false=(wB ++ [b]).getD i false:=by
    intro i hi
    by_cases hilt:i < mBig+k
    ·
     have hltS:V0 mSmall mBig i < wS.length:=by
      unfold V0; rw [hS]; split_ifs<;>omega
     rw [hgetD_app_lt wS b _ hltS,hgetD_app_lt wB b i (by omega)];exact hEq i hilt
    ·
     have hieq:i=mBig+k:=by omega
     subst hieq
     have hrem:V0 mSmall mBig (mBig+k)=wS.length:=by
      unfold V0; rw [hS]; split_ifs<;>omega
     rw [hrem,hgetD_app_eq wS b,← hB,hgetD_app_eq wB b]
   have hres:=ih (k+1) (wS ++ [b]) (wB ++ [b]) hS1 hB1 hEq1
   simpa only [List.map_cons,List.foldl_cons,harg,b,List.length_cons,Nat.add_assoc,Nat.add_comm 1 rest.length] using hres
 have hbaseS:(List.ofFn x ++ [false]).length=mSmall+1+0:=by simp
 have hbaseB:(List.ofFn (Wl (mBig:=mBig) x)).length=mBig+0:=by simp
 have hbaseEq:∀ i,i < mBig+0->(List.ofFn x ++ [false]).getD (V0 mSmall mBig i) false =
   (List.ofFn (Wl (mBig:=mBig) x)).getD i false:=by
  intro i hi
  have hi':i < mBig:=by omega
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using hi':i < (List.ofFn (Wl (mBig:=mBig) x)).length),
   Option.getD_some,List.getElem_ofFn]
  unfold V0 Wl
  by_cases hlt:i < mSmall
  ·
   simp only [hlt,↓reduceIte,↓reduceDIte];rw [List.getElem?_append_left (by simp [hlt]),List.getElem?_eq_getElem (by simp [hlt]),Option.getD_some,List.getElem_ofFn]
  ·
   simp only [hlt,hi',↓reduceIte,↓reduceDIte];rw [List.getElem?_append_right (by simp),List.length_ofFn,Nat.sub_self]; rfl
 obtain ⟨hLfS,hLfB,hEqF⟩:=hstep C.gates 0 (List.ofFn x ++ [false]) (List.ofFn (Wl (mBig:=mBig) x)) hbaseS hbaseB hbaseEq
 unfold Circuit.eval Circuit.wires W8
 rw [List.foldl_cons]
 have hfirst:List.ofFn x ++ [GateOp.or.eval (List.map (fun i=>(List.ofFn x).getD i false) [])] =
   List.ofFn x ++ [false]:=rfl
 rw [hfirst]
 by_cases hout:C.output < mBig+C.gates.length
 · exact hEqF C.output (by omega)
 ·
  have hgeS:(List.map (fun g=>Gate.mk g.op (List.map (V0 mSmall mBig) g.inputs)) C.gates |>.foldl
    (fun w g=>w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)]) (List.ofFn x ++ [false])).length <=
    V0 mSmall mBig C.output:=by
   rw [hLfS]; unfold V0; split_ifs<;>omega
  rw [hgetD_out _ _ hgeS,hgetD_out _ C.output (by rw [hLfB]; omega)]
lemma Jn {n:ℕ} (f:Fin n->Bool) :
  (List.ofFn f).count true=(univ.filter (fun i:Fin n=>f i=true)).card:=by
 induction n with
 | zero=>simp
 | succ k ih =>
  rw [List.ofFn_succ,List.count_cons,ih]
  have hcard:(univ.filter (fun i:Fin (k+1)=>f i=true)).card =
    (if f 0=true then 1 else 0)+(univ.filter (fun i:Fin k=>f i.succ=true)).card:=by
   rw [card_filter,card_filter,Fin.sum_univ_succ]
  rw [hcard]; cases f 0<;>simp [Nat.add_comm]
lemma J4 {mSmall mBig:ℕ} (hm:mSmall<=mBig) (x:Fin mSmall->Bool) :
  (List.ofFn (Wl (mBig:=mBig) x)).count true<=mSmall:=by
 rw [Jn]
 have hsub:univ.filter (fun i:Fin mBig=>Wl x i=true) ⊆
   univ.image (Fin.castLE hm):=by
  intro i hi
  have ht:Wl x i=true:=(mem_filter.mp hi).2
  have hlt:i.1 < mSmall:=by
   by_contra hge; simp [Wl,hge] at ht
  exact mem_image.mpr ⟨⟨i.1,hlt⟩,mem_univ _,Fin.ext rfl⟩
 calc
  (univ.filter (fun i:Fin mBig=>Wl x i=true)).card
  _<=(univ.image (Fin.castLE hm)).card:=card_le_card hsub
  _<=(univ:Finset (Fin mSmall)).card:=card_image_le
  _=mSmall:=Fintype.card_fin mSmall
lemma Kb (M:ℕ) (hM:100<=M):M^10 < 2^M:=by
 obtain ⟨k,rfl⟩:∃ k,M=100+k:=⟨M - 100,by omega⟩
 induction k with
 | zero=>norm_num
 | succ r ih =>
  have hprev:=ih (by omega)
  have hstep:(100+r+1)^10<=2*(100+r)^10:=by
   have h101:(100+r+1)*100<=(100+r)*101:=by omega
   have hp:=Nat.pow_le_pow_left h101 10;rw [Nat.mul_pow,Nat.mul_pow] at hp
   have hc:101^10<=2*100^10:=by norm_num
   have h2:(100+r)^10*101^10<=(100+r)^10*(2*100^10):=Nat.mul_le_mul_left _ hc
   have h3:(100+r+1)^10*100^10<=(2*(100+r)^10)*100^10:=by
    calc
     (100+r+1)^10*100^10<=(100+r)^10*(2*100^10):=hp.trans h2
     _=(2*(100+r)^10)*100^10:=by ring
   exact Nat.le_of_mul_le_mul_right h3 (by positivity)
  rw [show 100+(r+1)=(100+r)+1 by omega,pow_succ' 2 (100+r)];omega
lemma exists_mono_lower :
  ∃ c:ℕ,∀ d:ℕ,∃ N:ℕ,d<=N∧∃ t e:ℕ,
   ¬ ∃ C:PEqualNP.CircuitLowerBounds.Circuit,PEqualNP.MetaComplexity.Monotone2 C∧C.size<=(N+2)^d ∧
    ∀ x:Fin (tri N)->Bool,e<=(List.ofFn x).count true ->
     (List.ofFn x).count true<=e+(Nat.log 2 N)^c ->
     C.eval (List.ofFn x)=decide (t<=muVal N x):=by
 refine ⟨20,fun d=>?_⟩
 let M:ℕ:=max 100 (2^(d+4))
 have hM100:100<=M:=le_max_left _ _
 have hMd4:2^(d+4)<=M:=le_max_right _ _
 have hd_le_M:d<=M:=by
  have:d < 2^(d+4):=lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n:=d+4)).le
  omega
 let N:ℕ:=2^M
 have hd_le_N:d<=N:=hd_le_M.trans (Nat.lt_two_pow_self (n:=M)).le
 let n:ℕ:=M^10
 let col:ℕ:=M^2
 let k:ℕ:=M^2+1
 let l:ℕ:=M
 have hn_lt_N:n < N:=Kb M hM100
 have hn_le_N:n<=N:=hn_lt_N.le
 have htri_le:tri n<=tri N:=Yi hn_le_N
 have hlogN:Nat.log 2 N=M:=Nat.log_pow (by omega:1 < 2) M
 have htri_band:tri n<=(Nat.log 2 N)^20:=by
  rw [hlogN]
  calc
   tri n<=n*n:=by
     unfold tri;exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
   _=(M^10)*(M^10):=rfl
   _=M^20:=by ring
 refine ⟨N,hd_le_N,k,0,?_⟩
 rintro ⟨C,hMono,hSize,hEval⟩
 let C':Circuit:=W8 (tri n) (tri N) C
 have hMono':Monotone2 C':=Qv (tri n) (tri N) C hMono
 have hEval':∀ x:Fin (tri n)->Bool,C'.eval (List.ofFn x)=decide (k<=muVal N (Wl (mBig:=tri N) x)):=by
  intro x;rw [Qx htri_le C x];exact hEval (Wl x) (Nat.zero_le _) (by rw [Nat.zero_add]; exact (J4 htri_le x).trans htri_band)
 have hYes:∀ x:Fin (tri n)->Bool,
   (∃ S:Finset (Fin n),S.card=k∧∀ i ∈ S,∀ j ∈ S,(i:ℕ) < (j:ℕ) ->
    (List.ofFn x).getD ((j:ℕ)*((j:ℕ) - 1)/2+(i:ℕ)) false=true) ->
   C'.eval (List.ofFn x)=true:=by
  intro x ⟨S,hScard,hSclq⟩;rw [hEval' x,decide_eq_true_eq];let S':Finset (Fin N):=S.image (Fin.castLE hn_le_N)
  have hS'card:S'.card=k:=by
   rw [card_image_of_injective _ (Fin.castLE_injective hn_le_N),hScard]
  rw [← hS'card];refine muVal_clique N (Wl x) S' (fun i hi j hj hij=>?_);obtain ⟨i0,hi0,rfl⟩:=mem_image.mp hi;obtain ⟨j0,hj0,rfl⟩:=mem_image.mp hj;have hne:i0≠j0:=fun h=>hij (by rw [h])
  have hedge_pair:∀ a b:Fin n,a.1 < b.1 ->
    (List.ofFn x).getD (b.1*(b.1 - 1)/2+a.1) false=true ->
    Vx (Wl (mBig:=tri N) x) (Fin.castLE hn_le_N a) (Fin.castLE hn_le_N b)=true:=by
   intro a b hab htrue
   have hidx_eq:pairIdx a.1 b.1=b.1*(b.1 - 1)/2+a.1:=by
    rw [Xq,max_eq_right hab.le,min_eq_left hab.le]; rfl
   have hidx_lt:pairIdx a.1 b.1 < tri n:=Vi hab b.2;have hidx_ltN:pairIdx a.1 b.1 < tri N:=lt_of_lt_of_le hidx_lt htri_le;unfold Vx Jf;simp only [Fin.coe_castLE,List.getD_eq_getElem?_getD] at htrue ⊢
   rw [List.getElem?_eq_getElem (by simpa using hidx_ltN),Option.getD_some,List.getElem_ofFn];rw [← hidx_eq,List.getElem?_eq_getElem (by simpa using hidx_lt),Option.getD_some,List.getElem_ofFn] at htrue
   simp only [Wl,hidx_lt,↓reduceDIte,htrue]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hedge_pair i0 j0 hlt (hSclq i0 hi0 j0 hj0 hlt)
  · rw [Wq]; exact hedge_pair j0 i0 hgt (hSclq j0 hj0 i0 hi0 hgt)
 have hNo:∀ x:Fin (tri n)->Bool,
   (∃ f:Fin n->Fin col,∀ i j:Fin n,(i:ℕ) < (j:ℕ) ->
    (List.ofFn x).getD ((j:ℕ)*((j:ℕ) - 1)/2+(i:ℕ)) false=true->f i≠f j) ->
   C'.eval (List.ofFn x)=false:=by
  intro x ⟨f,hf⟩;rw [hEval' x,decide_eq_false_iff_not]
  have hcol_pos:0 < col:=by dsimp only [col]; nlinarith only [hM100]
  let f':Fin N->Fin col:=fun v=>if h:v.1 < n then f ⟨v.1,h⟩ else ⟨0,hcol_pos⟩
  have hproper:∀ i j:Fin N,i≠j->Vx (Wl (mBig:=tri N) x) i j=true->f' i≠f' j:=by
   intro i j hij hedge
   have hord:∀ a b:Fin N,a.1 < b.1->Vx (Wl (mBig:=tri N) x) a b=true->f' a≠f' b:=by
    intro a b hab he;have hidx_ltN:pairIdx a.1 b.1 < tri N:=Vi hab b.2;unfold Vx Jf at he
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using hidx_ltN),
     Option.getD_some,List.getElem_ofFn] at he
    have hidx_ltn:pairIdx a.1 b.1 < tri n:=by
     by_contra hge; simp [Wl,hge] at he
    have hb_lt:b.1 < n:=by
     by_contra hge
     have htri_ge:tri n<=tri b.1:=Yi (by omega)
     have hp_eq:pairIdx a.1 b.1=tri b.1+a.1:=by rw [Xq,max_eq_right hab.le,min_eq_left hab.le]
     omega
    have ha_lt:a.1 < n:=lt_trans hab hb_lt;simp only [f',ha_lt,hb_lt,↓reduceDIte]
    have hx_true:(List.ofFn x).getD (b.1*(b.1 - 1)/2+a.1) false=true:=by
     have hidx_eq:pairIdx a.1 b.1=b.1*(b.1 - 1)/2+a.1:=by
      rw [Xq,max_eq_right hab.le,min_eq_left hab.le]; rfl
     rw [List.getD_eq_getElem?_getD,← hidx_eq,
      List.getElem?_eq_getElem (by simpa using hidx_ltn),Option.getD_some,List.getElem_ofFn]
     simpa [Wl,hidx_ltn] using he
    exact hf ⟨a.1,ha_lt⟩ ⟨b.1,hb_lt⟩ hab hx_true
   rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
   · exact hord i j hlt hedge
   · exact Ne.symm (hord j i hgt (by rw [Wq]; exact hedge))
  have hle:muVal N (Wl x)<=col:=muVal_color N (Wl x) col f' hproper;omega
 have hLB:=MonoLower.solve n col k l C' (by omega) (by dsimp only [l,col]; rw [sq]; exact Nat.mul_le_mul_left M (Nat.sub_le M 1))
  (by dsimp only [col,k]; omega) hMono' hYes hNo
 rw [Qw] at hLB
 have hlogn:Nat.log 2 n+1<=M:=by
  have hlt:Nat.log 2 n < M:=Nat.log_lt_of_lt_pow (by dsimp only [n]; positivity) hn_lt_N;omega
 have hden_le:16*k*l^4*(Nat.log 2 n+1)^2<=32*M^8:=by
  have hk2:k<=2*M^2:=by dsimp only [k]; nlinarith only [hM100]
  have hlog2:(Nat.log 2 n+1)^2<=M^2:=Nat.pow_le_pow_left hlogn 2
  calc
   16*k*l^4*(Nat.log 2 n+1)^2
   _<=16*(2*M^2)*M^4*M^2 :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hk2)) hlog2
   _=32*M^8:=by ring
 have hbase_ge:2^(d+4)<=n/(16*k*l^4*(Nat.log 2 n+1)^2):=by
  have hden_pos:0 < 16*k*l^4*(Nat.log 2 n+1)^2:=by dsimp only [k,l]; positivity
  rw [Nat.le_div_iff_mul_le hden_pos]
  calc
   2^(d+4)*(16*k*l^4*(Nat.log 2 n+1)^2)
   _<=M*(32*M^8):=Nat.mul_le_mul hMd4 hden_le
   _<=M*(M*M^8):=Nat.mul_le_mul_left M (Nat.mul_le_mul_right _ (by omega))
   _=n:=by dsimp only [n]; ring
 have hLB2:2^((d+4)*M)<=C.size+1:=by
  calc
   2^((d+4)*M)=(2^(d+4))^M:=pow_mul 2 (d+4) M
   _<=(n/(16*k*l^4*(Nat.log 2 n+1)^2))^l:=Nat.pow_le_pow_left hbase_ge M
   _<=C.size+1:=hLB
 have hUB:C.size+1 < 2^((d+4)*M):=by
  have h2N:N+2<=2^(M+1):=by
   dsimp only [N]; rw [pow_succ']
   have:2<=2^M:=(by omega:2<=M).trans (Nat.lt_two_pow_self (n:=M)).le
   omega
  have h1:(N+2)^d<=2^((M+1)*d):=by
   calc
    (N+2)^d<=(2^(M+1))^d:=Nat.pow_le_pow_left h2N d
    _=2^((M+1)*d):=(pow_mul 2 (M+1) d).symm
  have h4:2^((M+1)*d)+1 < 2^((d+4)*M):=by
   have hpow:2^((M+1)*d)<=2^((d+3)*M) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith only [hd_le_M,hM100])
   have hbig:2^((d+3)*M)+1 < 2^((d+4)*M):=by
    have heq:(d+4)*M=(d+3)*M+M:=by ring
    rw [heq,pow_add]
    have h2M:4<=2^M:=by
     have:=Nat.pow_le_pow_right (by omega:0 < 2) (show 2<=M by omega)
     norm_num at this; exact this
    have hpos:1<=2^((d+3)*M):=Nat.one_le_pow _ _ (by omega);nlinarith only [h2M,hpos]
   omega
  omega
 omega
end PEqualNP.Outside.L_meta_171443_aux

theorem PEqualNP.Outside.L_meta_171443 : (
  ∃ μ : (N : ℕ) → (Fin (N * (N - 1) / 2) → Bool) → ℕ,
    let edge : List Bool → ℕ → ℕ → Bool := fun l i j => l.getD (PEqualNP.UniformTemplate.pairIdx i j) false;
    (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool),
      (∀ K : Finset (Fin N), (∀ i ∈ K, ∀ j ∈ K, i ≠ j → edge (List.ofFn x) i j = true) →
        K.card ≤ μ N x) ∧
      (∀ (q : ℕ) (col : Fin N → Fin q), (∀ i j : Fin N, i ≠ j → edge (List.ofFn x) i j = true →
        col i ≠ col j) → μ N x ≤ q)) ∧
    (∀ (N : ℕ) (x z : Fin (N * (N - 1) / 2) → Bool) (π : Equiv.Perm (Fin N)),
      (∀ i j : Fin N, i ≠ j → edge (List.ofFn z) (π i) (π j) = edge (List.ofFn x) i j) →
        μ N z = μ N x) ∧
    (∀ (N : ℕ) (x z : Fin (N * (N - 1) / 2) → Bool),
      (∀ b, x b = true → z b = true) → μ N x ≤ μ N z) ∧
    (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool) (z : Fin ((N + 1) * (N + 1 - 1) / 2) → Bool), 1 ≤ N →
      (∀ i j : ℕ, i < j → j < N → edge (List.ofFn z) i j = edge (List.ofFn x) i j) →
      (∀ i : ℕ, i < N → edge (List.ofFn z) i N = true) → μ (N + 1) z = μ N x + 1) ∧
    (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool) (z : Fin ((N + 1) * (N + 1 - 1) / 2) → Bool), 1 ≤ N →
      (∀ i j : ℕ, i < j → j < N → edge (List.ofFn z) i j = edge (List.ofFn x) i j) →
      (∀ i : ℕ, i < N → edge (List.ofFn z) i N = false) → μ (N + 1) z = μ N x) ∧
    (∀ (N₁ N₂ : ℕ) (x : Fin (N₁ * (N₁ - 1) / 2) → Bool) (y : Fin (N₂ * (N₂ - 1) / 2) → Bool)
        (z : Fin ((N₁ + N₂) * (N₁ + N₂ - 1) / 2) → Bool),
      (∀ i j : ℕ, i < j → j < N₁ + N₂ → edge (List.ofFn z) i j =
        (if j < N₁ then edge (List.ofFn x) i j
          else if i < N₁ then false else edge (List.ofFn y) (i - N₁) (j - N₁))) →
      μ (N₁ + N₂) z = max (μ N₁ x) (μ N₂ y)) ∧
    (∃ d : ℕ, ∀ N t : ℕ,
      PEqualNP.MetaComplexity.HasCircuitSize (N * (N - 1) / 2) (fun x => decide (t ≤ μ N x))
        ((N + 2) ^ d)) ∧
    (∃ c : ℕ, ∀ d : ℕ, ∃ N : ℕ, d ≤ N ∧ ∃ t e : ℕ,
      ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ (N + 2) ^ d ∧
        ∀ x : Fin (N * (N - 1) / 2) → Bool, e ≤ (List.ofFn x).count true →
          (List.ofFn x).count true ≤ e + (Nat.log 2 N) ^ c →
          C.eval (List.ofFn x) = decide (t ≤ μ N x))
  ) :=
  ⟨PEqualNP.Outside.L_meta_171443_aux.muVal,
    fun N x => ⟨PEqualNP.Outside.L_meta_171443_aux.muVal_clique N x, PEqualNP.Outside.L_meta_171443_aux.muVal_color N x⟩,
    PEqualNP.Outside.L_meta_171443_aux.muVal_perm,
    PEqualNP.Outside.L_meta_171443_aux.muVal_mono,
    fun N x z hN hsub huniv => PEqualNP.Outside.L_meta_171443_aux.muVal_univ N hN x z hsub huniv,
    fun N x z hN hsub hiso => PEqualNP.Outside.L_meta_171443_aux.muVal_iso N hN x z hsub hiso,
    PEqualNP.Outside.L_meta_171443_aux.muVal_union,
    PEqualNP.Outside.L_meta_171443_aux.exists_poly_circuit,
    PEqualNP.Outside.L_meta_171443_aux.exists_mono_lower⟩
