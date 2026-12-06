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

theorem square_sum (w : I→ℝ) : (∑i,w i)^2 ≤ (Fintype.card I:ℝ)*∑i,(w i)^2 := by
  have h:=Finset.sum_mul_sq_le_sq_mul_sq (s:=(Finset.univ : Finset I)) (f:=fun _=> (1:ℝ)) (g:=w)
  simpa using h

def unitColor {Z : Type} [Fintype Z] [DecidableEq Z] (f : V→Z) (i j : V) : ℝ :=
  (if f i=f j then (Fintype.card Z:ℝ) else 0) - 1

theorem unitColor_pos {Z : Type} [Fintype Z] [DecidableEq Z] (f : V→Z) : psd (unitColor f) := by
  classical
  intro I _ v w
  let u (z : Z) (i : I) := if f (v i)=z then w i else 0
  have sum (i : I) : ∑z,u z i=w i := by simp [u]
  have total : ∑z,∑i,u z i=∑i,w i := by rw [Finset.sum_comm]; simp [sum]
  have sq (i j : I) : ∑z,u z i*u z j = if f (v i)=f (v j) then w i*w j else 0 := by
    simp [u,ite_mul,Finset.sum_ite_eq',eq_comm]
  have expand : (∑z,(∑i,u z i)^2)=form (fun i j : V=>if f i=f j then 1 else 0) v w := by
    simp only [pow_two,Finset.mul_sum,Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]; enter [2,i]; rw [Finset.sum_comm]
    simp only [sq,form]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases eq : f (v i)=f (v j)
    · simp [eq,mul_comm]
    · simp [eq,Ne.symm eq]
  have h:=square_sum (fun z=>∑i,u z i)
  rw [total,expand] at h
  have same : unitColor f = (fun i j=> (Fintype.card Z:ℝ)*(if f i=f j then 1 else 0)+(-1)) := by
    funext i j; unfold unitColor; split <;> simp [sub_eq_add_neg]
  rw [same,form_linear]
  linarith

theorem coloring {E : V→V→Prop} {Z : Type} [Fintype Z] [DecidableEq Z] (f : V→Z)
    (sep : ∀i j,E i j → f i≠f j) : feasible E (Fintype.card Z:ℝ) :=
  ⟨{entry:=unitColor f, nonneg:=by positivity, symm:=fun i j=>by simp [unitColor,eq_comm],
    diag:=fun i=>by simp [unitColor], edge:=fun i j h=>by simp [unitColor,sep i j h], pos:=unitColor_pos f}⟩

theorem clique {E : V→V→Prop} {t : ℝ} (m : Model E t) (v : I→V)
    (complete : ∀i j,i≠j → E (v i) (v j)) : (Fintype.card I:ℝ)≤t := by
  classical
  have h:=m.pos I v (fun _=>1)
  have sum (i : I) : (∑j,m.entry (v i) (v j)) ≤ t-Fintype.card I := by
    calc _ ≤ ∑j : I, ((if i=j then t else 0)-1) := by
              apply Finset.sum_le_sum
              intro j _
              by_cases eq : i=j
              · subst j;simpa using m.diag (v i)
              · simp [eq,m.edge _ _ (complete i j eq)]
         _ = _ := by simp [Finset.sum_sub_distrib]
  have z:=Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset I)) =>sum i)
  simp only [form,one_mul] at h
  simp at z
  by_cases non : Fintype.card I=0
  · simpa [non] using m.nonneg
  · have p : (0:ℝ)<Fintype.card I := by exact_mod_cast Nat.pos_of_ne_zero non
    nlinarith

end
end PEqualNP.Outside.L_meta_171444_aux.CenterGram
