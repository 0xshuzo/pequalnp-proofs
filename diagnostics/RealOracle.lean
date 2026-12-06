import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171444_aux.RationalPivot
open Finset

abbrev Vec (n : Nat) := Fin n→ℚ
abbrev Mat (n : Nat) := Fin n→Fin n→ℚ

def Q (M : Mat n) (w : Vec n) : ℚ := ∑i,∑j,w i*w j*M i j
def tailM (M : Mat (n+1)) : Mat n := fun i j=>M i.succ j.succ
def cross (M : Mat (n+1)) (w : Vec n) : ℚ := ∑i,w i*M i.succ 0
def S (M : Mat (n+1)) : Mat n := fun i j=>M i.succ j.succ-M i.succ 0*M 0 j.succ/M 0 0

theorem symmetry {M : Mat (n+1)} (h : ∀i j,M i j=M j i) : ∀i j,S M i j=S M j i := by
  intro i j
  simp only [S]
  rw [h i.succ j.succ,h 0 j.succ,h 0 i.succ]
  ring

theorem expand {M : Mat (n+1)} (h : ∀i j,M i j=M j i) (w : Vec (n+1)) :
    Q M w=w 0^2*M 0 0+2*w 0*cross M (fun i=>w i.succ)+Q (tailM M) (fun i=>w i.succ) := by
  have a : (∑j : Fin n,w 0*w j.succ*M 0 j.succ)=w 0*cross M (fun i=>w i.succ) := by
    rw [cross,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [h 0 j.succ];ring
  have b : (∑i : Fin n,w i.succ*w 0*M i.succ 0)=w 0*cross M (fun j=>w j.succ) := by
    rw [cross,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [Q,Fin.sum_univ_succ,Finset.sum_add_distrib,tailM,a,b]
  ring

theorem schur_form {M : Mat (n+1)} (h : ∀i j,M i j=M j i) (w : Vec n) :
    Q (S M) w=Q (tailM M) w-(cross M w)^2/M 0 0 := by
  simp only [Q,S,tailM,mul_sub,Finset.sum_sub_distrib,sub_right_inj]
  simp only [cross,pow_two,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h 0 j.succ]
  ring

theorem square_form {M : Mat (n+1)} (h : ∀i j,M i j=M j i) (pos : 0<M 0 0) (w : Vec (n+1)) :
    Q M w=Q (S M) (fun i=>w i.succ)+M 0 0*(w 0+cross M (fun i=>w i.succ)/M 0 0)^2 := by
  rw [expand h,schur_form h]
  field_simp [ne_of_gt pos]
  ring

def certificate : (n : Nat) → Mat n → Option (Vec n)
| 0,_=>none
| n+1,M=>if M 0 0≤0 then some (Fin.cases 1 (fun _=>0)) else
  (certificate n (S M)).map (fun w=>Fin.cases (-cross M w/M 0 0) w)

def Valid (M : Mat n) : Option (Vec n) → Prop
| none=>∀w : Vec n,(∃i,w i≠0) → 0<Q M w
| some w=>(∃i,w i≠0) ∧ Q M w≤0

theorem correct (n : Nat) (M : Mat n) (h : ∀i j,M i j=M j i) : Valid M (certificate n M) := by
  induction n with
  | zero =>
    intro w ne
    obtain ⟨i,_⟩:=ne
    exact Fin.elim0 i
  | succ n ih =>
    rw [certificate]
    by_cases z : M 0 0≤0
    · rw [if_pos z]
      refine ⟨⟨0,by simp⟩,?_⟩
      rw [expand h]
      simpa [cross,Q] using z
    · rw [if_neg z]
      have pos : 0<M 0 0 := lt_of_not_ge z
      have ok:=ih (S M) (symmetry h)
      cases eq : certificate n (S M) with
      | none =>
        rw [eq] at ok
        intro w non
        rw [square_form h pos]
        by_cases wt : ∃i : Fin n,w i.succ≠0
        · exact add_pos_of_pos_of_nonneg (ok _ wt) (mul_nonneg pos.le (sq_nonneg _))
        · push_neg at wt
          have w0 : w 0≠0 := by
            intro zero
            obtain ⟨i,hi⟩:=non
            exact hi (Fin.cases zero (fun j=>wt j) i)
          simpa [wt,cross,Q] using mul_pos pos (sq_pos_of_ne_zero w0)
      | some w =>
        rw [eq] at ok
        have ok' : (∃i,w i≠0) ∧ Q (S M) w≤0 := ok
        obtain ⟨i,hi⟩:=ok'.1
        refine ⟨⟨i.succ,by simpa using hi⟩,?_⟩
        rw [square_form h pos]
        simpa [neg_div] using ok'.2

end PEqualNP.Outside.L_meta_171444_aux.RationalPivot

namespace PEqualNP.Outside.L_meta_171444_aux.RealSchur
noncomputable section
open Finset

abbrev Vec (n : Nat) := Fin n→ℝ
abbrev Mat (n : Nat) := Fin n→Fin n→ℝ

def Q (M : Mat n) (w : Vec n) : ℝ := ∑i,∑j,w i*w j*M i j
def tailM (M : Mat (n+1)) : Mat n := fun i j=>M i.succ j.succ
def cross (M : Mat (n+1)) (w : Vec n) : ℝ := ∑i,w i*M i.succ 0
def S (M : Mat (n+1)) : Mat n := fun i j=>M i.succ j.succ-M i.succ 0*M 0 j.succ/M 0 0

theorem symmetry {M : Mat (n+1)} (h : ∀i j,M i j=M j i) : ∀i j,S M i j=S M j i := by
  intro i j
  simp only [S]
  rw [h i.succ j.succ,h 0 j.succ,h 0 i.succ]
  ring

theorem expand {M : Mat (n+1)} (h : ∀i j,M i j=M j i) (w : Vec (n+1)) :
    Q M w=w 0^2*M 0 0+2*w 0*cross M (fun i=>w i.succ)+Q (tailM M) (fun i=>w i.succ) := by
  have a : (∑j : Fin n,w 0*w j.succ*M 0 j.succ)=w 0*cross M (fun i=>w i.succ) := by
    rw [cross,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [h 0 j.succ];ring
  have b : (∑i : Fin n,w i.succ*w 0*M i.succ 0)=w 0*cross M (fun j=>w j.succ) := by
    rw [cross,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [Q,Fin.sum_univ_succ,Finset.sum_add_distrib,tailM,a,b]
  ring

theorem schur_form {M : Mat (n+1)} (h : ∀i j,M i j=M j i) (w : Vec n) :
    Q (S M) w=Q (tailM M) w-(cross M w)^2/M 0 0 := by
  simp only [Q,S,tailM,mul_sub,Finset.sum_sub_distrib,sub_right_inj]
  simp only [cross,pow_two,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h 0 j.succ]
  ring

theorem square_form {M : Mat (n+1)} (h : ∀i j,M i j=M j i) (pos : 0<M 0 0) (w : Vec (n+1)) :
    Q M w=Q (S M) (fun i=>w i.succ)+M 0 0*(w 0+cross M (fun i=>w i.succ)/M 0 0)^2 := by
  rw [expand h,schur_form h]
  field_simp [ne_of_gt pos]
  ring

def certificate : (n : Nat) → Mat n → Option (Vec n)
| 0,_=>none
| n+1,M=>if M 0 0≤0 then some (Fin.cases 1 (fun _=>0)) else
  (certificate n (S M)).map (fun w=>Fin.cases (-cross M w/M 0 0) w)

def Valid (M : Mat n) : Option (Vec n) → Prop
| none=>∀w : Vec n,(∃i,w i≠0) → 0<Q M w
| some w=>(∃i,w i≠0) ∧ Q M w≤0

theorem correct (n : Nat) (M : Mat n) (h : ∀i j,M i j=M j i) : Valid M (certificate n M) := by
  induction n with
  | zero =>
    intro w ne
    obtain ⟨i,_⟩:=ne
    exact Fin.elim0 i
  | succ n ih =>
    rw [certificate]
    by_cases z : M 0 0≤0
    · rw [if_pos z]
      refine ⟨⟨0,by simp⟩,?_⟩
      rw [expand h]
      simpa [cross,Q] using z
    · rw [if_neg z]
      have pos : 0<M 0 0 := lt_of_not_ge z
      have ok:=ih (S M) (symmetry h)
      cases eq : certificate n (S M) with
      | none =>
        rw [eq] at ok
        intro w non
        rw [square_form h pos]
        by_cases wt : ∃i : Fin n,w i.succ≠0
        · exact add_pos_of_pos_of_nonneg (ok _ wt) (mul_nonneg pos.le (sq_nonneg _))
        · push_neg at wt
          have w0 : w 0≠0 := by
            intro zero
            obtain ⟨i,hi⟩:=non
            exact hi (Fin.cases zero (fun j=>wt j) i)
          simpa [wt,cross,Q] using mul_pos pos (sq_pos_of_ne_zero w0)
      | some w =>
        rw [eq] at ok
        have ok' : (∃i,w i≠0) ∧ Q (S M) w≤0 := ok
        obtain ⟨i,hi⟩:=ok'.1
        refine ⟨⟨i.succ,by simpa using hi⟩,?_⟩
        rw [square_form h pos]
        simpa [neg_div] using ok'.2

end
end PEqualNP.Outside.L_meta_171444_aux.RealSchur

namespace PEqualNP.Outside.L_meta_171444_aux.RationalPivot
noncomputable section
open Finset
abbrev coeff (M : Mat n) : RealSchur.Mat n := fun i j=>(M i j:ℝ)
abbrev vector (w : Vec n) : RealSchur.Vec n := fun i=>(w i:ℝ)

private theorem coeff_schur (M : Mat (n+1)) : RealSchur.S (coeff M)=coeff (S M) := by
  funext i j
  simp [RealSchur.S,coeff,S]

private theorem none_real (n : Nat) (M : Mat n) (stop : certificate n M=none) :
    RealSchur.certificate n (coeff M)=none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases bad : M 0 0≤0
    · simp [certificate,bad] at stop
    · have good : ¬coeff M 0 0≤0 := by exact_mod_cast bad
      have prev : certificate n (S M)=none := by simpa [certificate,bad] using stop
      rw [RealSchur.certificate,if_neg good,coeff_schur,ih (S M) prev]
      rfl

theorem real_oracle (n : ℕ) (M : Mat n) (h : ∀i j,M i j=M j i) :
    match certificate n M with
    | none => ∀w : RealSchur.Vec n,(∃i,w i≠0) → 0<RealSchur.Q (coeff M) w
    | some v => (∃ i,vector v i≠0) ∧ RealSchur.Q (coeff M) (vector v)≤0 := by
  have symm : ∀i j,coeff M i j=coeff M j i := fun i j=>congrArg (fun z:ℚ=>(z:ℝ)) (h i j)
  cases stopped : certificate n M with
  | none =>
    have realGood:=RealSchur.correct n (coeff M) symm
    rw [none_real n M stopped] at realGood
    exact realGood
  | some v =>
    have bad:=correct n M h
    rw [stopped] at bad
    have pair : (∃i,v i≠0) ∧ Q M v≤0 := bad
    obtain ⟨i,ne⟩:=pair.1
    refine ⟨⟨i,?_⟩,?_⟩
    · change (v i:ℝ)≠0
      exact_mod_cast ne
    · have le : (Q M v:ℝ)≤0 := by exact_mod_cast pair.2
      simpa [Q,RealSchur.Q,coeff,vector] using le

end
end PEqualNP.Outside.L_meta_171444_aux.RationalPivot
