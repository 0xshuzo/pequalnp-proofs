import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171444_aux.CenterGram
noncomputable section
open Finset
variable {V U I : Type} [Fintype I]

def form (A : V→V→ℝ) (v : I→V) (w : I→ℝ) : ℝ :=
  ∑ i, ∑ j, w i*w j*A (v i) (v j)

def psd (A : V→V→ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (v : I→V) (w : I→ℝ),0≤form A v w

structure Model (E : V→V→Prop) (t : ℝ) where
  entry : V→V→ℝ
  nonneg : 0≤t
  symm : ∀i j,entry i j=entry j i
  diag : ∀i,entry i i≤t-1
  edge : ∀i j,E i j → entry i j = -1
  pos : psd entry

def feasible (E : V→V→Prop) (t : ℝ) := Nonempty (Model E t)
def rank (E : V→V→Prop) := sInf {t : ℝ | feasible E t}

def pull {E : V→V→Prop} {F : U→U→Prop} {t : ℝ} (m : Model F t) (g : V→U)
    (h : ∀i j,E i j → F (g i) (g j)) : Model E t where
  entry i j := m.entry (g i) (g j)
  nonneg := m.nonneg
  symm i j := m.symm _ _
  diag i := m.diag _
  edge i j e := m.edge _ _ (h i j e)
  pos I _ v w := m.pos I (g ∘ v) w

def grow {E : V→V→Prop} {s t : ℝ} (m : Model E s) (h : s≤t) : Model E t :=
  { m with nonneg := m.nonneg.trans h, diag := fun i=>(m.diag i).trans (by linarith) }

theorem form_const (c : ℝ) (v : I→V) (w : I→ℝ) :
    form (fun _ _=>c) v w=c*(∑i,w i)^2 := by
  simp only [form, pow_two, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem form_linear {A : V→V→ℝ} (a b : ℝ) (v : I→V) (w : I→ℝ) :
    form (fun i j=>a*A i j+b) v w=a*form A v w+b*(∑i,w i)^2 := by
  rw [←form_const b v w]
  simp only [form,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring


def pad (A : V→V→ℝ) : Option V→Option V→ℝ
| some i,some j=>A i j
| _,_=>0

theorem pad_pos {A : V→V→ℝ} (h : psd A) : psd (pad A) := by
  classical
  intro I _ v w
  by_cases hv : Nonempty V
  · let d:=Classical.choice hv
    let p i := (v i).getD d
    let a i := if (v i).isSome then w i else 0
    have z:=h I p a
    convert z using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    cases hi : v i <;> cases hj : v j <;> simp [pad,p,a,hi,hj]
  · have nv (i : I) : v i=none := by
      cases e : v i with
      | none => rfl
      | some a => exact (hv ⟨a⟩).elim
    simp [form,nv,pad]

theorem form_mix (A B : V→V→ℝ) (a b : ℝ) (v : I→V) (w : I→ℝ) :
    form (fun i j=>a*A i j+b*B i j) v w=a*form A v w+b*form B v w := by
  simp only [form,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem form_rankOne (b : V→ℝ) (v : I→V) (w : I→ℝ) :
    form (fun i j=>b i*b j) v w=(∑i,w i*b(v i))^2 := by
  simp only [form,pow_two,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def disj (E : V→V→Prop) (F : U→U→Prop) : V⊕U → V⊕U → Prop
| .inl i,.inl j=> E i j
| .inr i,.inr j=> F i j
| _,_=> False

def lp : V⊕U→Option V
| .inl i=>some i
| .inr _=>none
def rp : V⊕U→Option U
| .inr i=>some i
| .inl _=>none

def combine {E : V→V→Prop} {F : U→U→Prop} {t : ℝ} (m : Model E t) (n : Model F t) : Model (disj E F) t where
  entry x y:=pad m.entry (lp x) (lp y)+pad n.entry (rp x) (rp y)
  nonneg:=m.nonneg
  symm x y:=by cases x <;> cases y <;> simp [lp,rp,pad,m.symm,n.symm]
  diag x:=by cases x with
             | inl i=>simpa [lp,rp,pad] using m.diag i
             | inr i=>simpa [lp,rp,pad] using n.diag i
  edge x y e:=by cases x <;> cases y <;> simp_all [lp,rp,pad,disj,m.edge,n.edge]
  pos I _ v w:=by
    have h:=form_mix (fun i j=>pad m.entry (lp i) (lp j)) (fun i j=>pad n.entry (rp i) (rp j)) 1 1 v w
    simpa using (show 0≤form (fun i j=>1*pad m.entry (lp i) (lp j)+1*pad n.entry (rp i) (rp j)) v w from by
      rw [h]; simpa using add_nonneg (pad_pos m.pos I (lp ∘ v) w) (pad_pos n.pos I (rp ∘ v) w))

def con (E : V→V→Prop) : Option V→Option V→Prop
| some i,some j=>E i j
| none,none=>False
| _,_=>True

def sign (t : ℝ) : Option V→ℝ
| none=>-t
| some _=>1

def extend {E : V→V→Prop} {t : ℝ} (m : Model E t) (ht : 0<t) : Model (con E) (t+1) where
  entry x y := (1+1/t)*pad m.entry x y +(1/t)*(sign t x*sign t y)
  nonneg := by linarith
  symm x y:=by cases x <;> cases y <;> simp [pad,sign,m.symm,mul_comm]
  diag x:=by
    cases x with
    | none => simp [pad,sign]; field_simp; nlinarith
    | some a =>
      simp only [pad,sign,mul_one,add_sub_cancel_right]
      calc _ ≤ (1+1/t)*(t-1)+1/t := by gcongr;exact m.diag a
           _ = t := by field_simp;ring
  edge x y h:=by
    cases x <;> cases y <;> simp_all [con,pad,sign,m.edge] <;> field_simp <;> ring
  pos I _ v w:=by
    rw [form_mix,form_rankOne]
    exact add_nonneg (mul_nonneg (by positivity) (pad_pos m.pos I v w)) (mul_nonneg (by positivity) (sq_nonneg _))

def push (v : I→V) (z : V) : Option I→V
| none=>z
| some i=>v i

theorem con_test {E : V→V→Prop} {t : ℝ} (m : Model (con E) t) (v : I→V) (w : I→ℝ) (b : ℝ) :
    0≤form (fun i j=>m.entry (some i) (some j)) v w - 2*b*(∑i,w i)+b^2*m.entry none none := by
  have z:=m.pos (Option I) (push (some ∘ v) none) (push w b)
  have a (u : V) : m.entry (some u) none= -1 := m.edge _ _ trivial
  have c (u : V) : m.entry none (some u)= -1 := m.edge _ _ trivial
  simp only [form,Fintype.sum_option,push,Function.comp_apply,a,c,Finset.sum_add_distrib] at z ⊢
  simp only [mul_neg_one,Finset.sum_neg_distrib,← Finset.mul_sum,← Finset.sum_mul] at z
  linarith only [z]

theorem con_one {E : V→V→Prop} {t : ℝ} (m : Model (con E) t) (v : V) : 2≤t := by
  have h:=con_test m (fun _ : Unit=>v) (fun _=>1) 1
  simp [form] at h
  linarith [m.diag (some v), m.diag none]

def restrictCon {E : V→V→Prop} {t : ℝ} (m : Model (con E) t) (v₀ : V) : Model E (t-1) where
  entry i j:=((t-1)/t)*m.entry (some i) (some j) + (-1/t)
  nonneg:=by linarith [con_one m v₀]
  symm i j:=by rw [m.symm (some i) (some j)]
  diag i:=by
    have tt:=con_one m v₀
    calc _ ≤ ((t-1)/t)*(t-1)+(-1/t) := by gcongr;exact m.diag _
         _ = t-1-1 := by field_simp;ring
  edge i j h:=by
    rw [m.edge _ _ (show con E (some i) (some j) from h)]
    have tt:=con_one m v₀
    field_simp
    ring
  pos I _ v w:=by
    let S:=∑i,w i
    let Q:=form (fun i j=>m.entry (some i) (some j)) v w
    have tt:=con_one m v₀
    have r : 0<t-1 := by linarith
    have h:=con_test m v w (S/(t-1))
    change 0≤Q-2*(S/(t-1))*S+(S/(t-1))^2*m.entry none none at h
    have m₂:=mul_le_mul_of_nonneg_left (m.diag none) (sq_nonneg (S/(t-1)))
    have z : S^2 ≤ (t-1)*Q := by
      have z' : 0≤Q-2*(S/(t-1))*S+(S/(t-1))^2*(t-1) := by linarith
      have simpl : Q-2*(S/(t-1))*S+(S/(t-1))^2*(t-1)=((t-1)*Q-S^2)/(t-1) := by
        field_simp [ne_of_gt r];ring
      rw [simpl] at z'
      exact sub_nonneg.mp ((div_nonneg_iff_of_pos r).mp z')
    rw [form_linear]
    change 0≤(t-1)/t*Q+(-1/t)*S^2
    rw [show (t-1)/t*Q+(-1/t)*S^2=((t-1)*Q-S^2)/t from by ring]
    exact div_nonneg (sub_nonneg.mpr z) (by linarith)

end
end PEqualNP.Outside.L_meta_171444_aux.CenterGram
