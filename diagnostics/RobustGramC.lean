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


def bucket [DecidableEq V] (v : I→V) (w : I→ℝ) (a : V) :=
  ∑i, if v i=a then w i else 0

theorem bucket_sum [DecidableEq V] [Fintype V] (v : I→V) (w : I→ℝ) (g : V→ℝ) :
    ∑a,bucket v w a*g a=∑i,w i*g (v i) := by
  classical
  simp only [bucket,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul]

theorem regroup [DecidableEq V] [Fintype V] (A : V→V→ℝ) (v : I→V) (w : I→ℝ) :
    form A id (bucket v w)=form A v w := by
  simp only [form,id_eq,mul_assoc,←Finset.mul_sum]
  rw [bucket_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [bucket_sum]

theorem psd_iff [DecidableEq V] [Fintype V] (A : V→V→ℝ) :
    psd A ↔ ∀w : V→ℝ,0≤form A id w := by
  refine ⟨fun h w=>h V id w,?_⟩
  intro h I _ v w
  rw [←regroup]
  exact h _

def fixed [DecidableEq V] (A : V→V→ℝ) (b : ℝ) (i j : V) :=
  A i j+(if i=j then b-1-A i i else 0)

theorem fixed_form [DecidableEq V] [Fintype V] (A : V→V→ℝ) (b : ℝ) (w : V→ℝ) :
    form (fixed A b) id w = form A id w+∑i,w i^2*(b-1-A i i) := by
  classical
  simp only [form,id_eq,fixed,mul_add,Finset.sum_add_distrib,add_right_inj]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_ite,pow_two]

theorem interior [DecidableEq V] [Fintype V] {E : V→V→Prop}
    (loop : ∀i,¬E i i) {a b : ℝ} (m : Model E a) (le : a≤b) :
    ∃A : V→V→ℝ,(∀i j,A i j=A j i) ∧ (∀i,A i i=b-1) ∧
      (∀i j,E i j→A i j= -1) ∧ ∀w : V→ℝ, (b-a)*(∑i,w i^2)≤form A id w := by
  refine ⟨fixed m.entry b,?_,?_,?_,?_⟩
  · intro i j
    by_cases eq : i=j
    · subst j;rfl
    · simp [fixed,eq,Ne.symm eq,m.symm i j]
  · intro i;simp [fixed]
  · intro i j h
    have ne : i≠j := by intro eq; subst j; exact loop i h
    simp [fixed,ne,m.edge _ _ h]
  · intro w
    rw [fixed_form,Finset.mul_sum]
    have l : ∑i,(b-a)*w i^2≤∑i,w i^2*(b-1-m.entry i i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [m.diag i]) (sq_nonneg _)
    linarith [m.pos V id w]

theorem pair_bound [Fintype V] [DecidableEq V] {A : V→V→ℝ} (h : psd A)
    (symm : ∀ i j,A i j=A j i) (t : ℝ) (diag : ∀i,A i i≤t) (i j : V) :
      |A i j|≤t := by
  let loc : Bool→V := fun b=>if b then i else j
  have h1:=h Bool loc (fun _=>1)
  have h2:=h Bool loc (fun b=>if b then 1 else -1)
  simp [form,loc,Fintype.sum_bool,symm j i] at h1 h2
  exact abs_le.mpr ⟨by linarith [diag i,diag j],by linarith [diag i,diag j]⟩


theorem perturb [Fintype V] {D : V→V→ℝ} {r : ℝ} (hr : 0≤r) (h : ∀i j,|D i j|≤r) (w : V→ℝ) :
    -(r*(Fintype.card V:ℝ)*(∑i,w i^2))≤form D id w := by
  classical
  have sq:=Finset.sum_mul_sq_le_sq_mul_sq (s:=(Finset.univ : Finset V)) (f:=fun _=>(1:ℝ)) (g:=fun i=>|w i|)
  have cauchy : (∑i,|w i|)^2 ≤ (Fintype.card V:ℝ)*(∑i,w i^2) := by simpa [sq_abs] using sq
  calc _ ≤ -(r*(∑i,|w i|)^2) := by nlinarith only [mul_le_mul_of_nonneg_left cauchy hr]
       _ = ∑i,∑j,-(|w i| *|w j| *r) := by
          simp only [pow_two,Finset.mul_sum,Finset.sum_mul,← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
       _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          have z := mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (abs_nonneg (w i)) (abs_nonneg (w j)))
          have v:=neg_abs_le (w i*w j*D i j)
          rw [abs_mul,abs_mul] at v
          simpa only [id_eq] using (neg_le_neg z).trans v

theorem robust [Fintype V] [DecidableEq V] {E : V→V→Prop} (loop : ∀i,¬E i i)
    {a b r : ℝ} (m : Model E a) (gap : a<b) (hr : 0≤r)
    (small : r*(Fintype.card V:ℝ)<b-a) :
    ∃ A : V→V→ℝ,(∀i j,A i j=A j i) ∧ (∀i,A i i=b-1) ∧
      (∀i j,E i j→A i j= -1) ∧ (∀i j,|A i j|≤b-1) ∧
      ∀D : V→V→ℝ,(∀i j,|D i j|≤r) → ∀w : V→ℝ,(∃i,w i≠0) →
      0<form (fun i j=>A i j+D i j) id w := by
  classical
  obtain ⟨A,sym,dg,ed,margin⟩:=interior loop m gap.le
  have p : psd A := (psd_iff A).mpr (fun w=>(mul_nonneg (sub_nonneg.mpr gap.le)
    (Finset.sum_nonneg (fun i _=>sq_nonneg (w i)))).trans (margin w))
  refine ⟨A,sym,dg,ed,pair_bound p sym _ (fun i=>(dg i).le),?_⟩
  rintro D lim w ⟨i,hi⟩
  have pos : 0<(∑j,w j^2) := lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (f:=fun j=>w j^2) (fun j _=>sq_nonneg (w j)) (Finset.mem_univ i))
  have add : form (fun i j=>A i j+D i j) id w=form A id w+form D id w := by
    simp [form,mul_add,Finset.sum_add_distrib]
  rw [add]
  linarith only [margin w,perturb hr lim w,mul_lt_mul_of_pos_right small pos]

theorem low_of_matrix [Fintype V] [DecidableEq V] {E : V→V→Prop} {b : ℝ} (hb : 0≤b)
    (A : V→V→ℝ) (sym : ∀i j,A i j=A j i) (dg : ∀i,A i i=b-1)
    (ed : ∀i j,E i j→A i j= -1) (ok : ∀w : V→ℝ,0≤form A id w) : rank E≤b := by
  have m : feasible E b := ⟨⟨A,hb,sym,fun i=>(dg i).le,ed,(psd_iff A).mpr ok⟩⟩
  exact csInf_le ⟨0,fun _ h=>h.some.nonneg⟩ m

end
end PEqualNP.Outside.L_meta_171444_aux.CenterGram
