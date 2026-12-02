import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_236.Quartic
open Polynomial Finset
open scoped BigOperators
noncomputable section
abbrev P := ℝ[X]
abbrev I := Fin 9

def zeros (e : I → ℝ) (s : Finset I) : P := ∏ i ∈ s, (X-C (e i))
theorem zerosBound (e : I → ℝ) (s : Finset I) : (zeros e s).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zeros]
  | @insert a s ha ih =>
    rw [zeros, prod_insert ha, card_insert_of_notMem ha]
    have h : ((X-C (e a)) * zeros e s).natDegree ≤ (X-C (e a)).natDegree + (zeros e s).natDegree := natDegree_mul_le
    have h1 : (X-C (e a)).natDegree = 1 := natDegree_X_sub_C _
    change ((X-C (e a)) * zeros e s).natDegree ≤ _
    omega

theorem zerosVal (e : I → ℝ) (s : Finset I) (x : ℝ) :
    (zeros e s).eval x = ∏ i ∈ s, (x-e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zeros]
  | @insert a s ha ih =>
    simp only [zeros,prod_insert ha,eval_mul,eval_sub,eval_X,eval_C] at ih ⊢
    rw [ih]

theorem zerosHit (e : I → ℝ) (s : Finset I) (i : I) (hi : i ∈ s) :
    (zeros e s).eval (e i) = 0 := by
  rw [zerosVal]
  exact prod_eq_zero hi (sub_self _)

theorem zerosMiss (e : I → ℝ) (inj : Function.Injective e) (s : Finset I) (i : I)
    (hi : i ∉ s) : (zeros e s).eval (e i) ≠ 0 := by
  rw [zerosVal]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun z => hi (inj z ▸ hj))

def front : Finset I := {0,1,2,3,4}
def back : Finset I := {5,6,7,8}
theorem cardFront : front.card=5 := by decide
theorem cardBack : back.card=4 := by decide
theorem halves : ∀i:I, i ∈ front ∨ i ∈ back := by decide

private theorem sumBound (s : Finset I) (p : I → P) (n : ℕ)
    (h : ∀i ∈ s, (p i).natDegree ≤ n) : (∑i ∈ s,p i).natDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (natDegree_add_le _ _).trans (max_le (h a (mem_insert_self _ _))
      (ih (fun i hi => h i (mem_insert_of_mem hi))))

def fit (e y : I → ℝ) : P :=
  ∑ i ∈ front,C (y i / (zeros e (front.erase i)).eval (e i)) * zeros e (front.erase i)

theorem fitBound (e y : I → ℝ) : (fit e y).natDegree ≤ 4 := by
  classical
  apply sumBound
  intro i hi
  have bound := zerosBound e (front.erase i)
  have size := card_erase_add_one hi
  have base := cardFront
  apply natDegree_mul_le.trans
  simp only [natDegree_C,zero_add]
  omega

theorem fitFront (e y : I → ℝ) (inj : Function.Injective e) (j : I) (hj : j ∈ front) :
    (fit e y).eval (e j) = y j := by
  classical
  simp only [fit,eval_finsetSum,eval_mul,eval_C]
  rw [sum_eq_single j]
  · have nz := zerosMiss e inj (front.erase j) j (notMem_erase j front)
    field_simp
  · intro i hi hne
    rw [zerosHit e (front.erase i) j (mem_erase.mpr ⟨Ne.symm hne,hj⟩),mul_zero]
  · exact fun h => (h hj).elim

/-- Nine distinct abscissae, an annihilator through degree seven, and four orthogonality
conditions force the blockwise data to interpolate by a quartic. -/
theorem interpolate (e w y : I → ℝ) (inj : Function.Injective e) (nonzero : ∀i,w i ≠ 0)
    (ann : ∀p : P,p.natDegree ≤ 7 → ∑i,w i * p.eval (e i) = 0)
    (orth : ∀p : P,p.natDegree ≤ 3 → ∑i,w i * y i * p.eval (e i) = 0) :
    ∃p : P,p.natDegree ≤ 4 ∧ ∀i,p.eval (e i) = y i := by
  classical
  let p := fit e y
  have deg : p.natDegree ≤ 4 := fitBound e y
  have frontEq (i : I) (hi : i ∈ front) : p.eval (e i)=y i := fitFront e y inj i hi
  refine ⟨p,deg,?_⟩
  intro j
  rcases halves j with frontJ | backJ
  · exact frontEq j frontJ
  let q := zeros e (back.erase j)
  have qdeg : q.natDegree ≤ 3 := by
    change (zeros e (back.erase j)).natDegree ≤ 3
    have h := zerosBound e (back.erase j)
    have c := card_erase_add_one backJ
    have b := cardBack
    omega
  have product := ann (p*q) (natDegree_mul_le.trans (by omega))
  have both := orth q qdeg
  have sumZero : (∑i,w i * (y i - p.eval (e i)) * q.eval (e i)) = 0 := by
    calc _ = (∑i,w i * y i * q.eval (e i)) - ∑i,w i * (p*q).eval (e i) := by
              rw [← sum_sub_distrib]
              apply sum_congr rfl
              intro i _
              rw [eval_mul]
              ring
         _ = 0 := by rw [product,both,sub_self]
  rw [sum_eq_single j] at sumZero
  · have nz : q.eval (e j) ≠ 0 := zerosMiss e inj _ j (notMem_erase j back)
    have v := (mul_eq_zero.mp sumZero).resolve_right nz
    exact (sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left (nonzero j))).symm
  · intro i _ ne
    rcases halves i with left | right
    · rw [frontEq i left,sub_self,mul_zero,zero_mul]
    · have hq : q.eval (e i)=0 := zerosHit e _ i (mem_erase.mpr ⟨ne,right⟩)
      rw [hq,mul_zero]
  · simp

theorem splitFour (p : P) (h : p.natDegree ≤ 4) :
    ∃ a : ℝ, ∃ b : P, p=C a*X^4+b ∧ b.natDegree ≤ 3 := by
  let a := p.coeff 4
  let b := p-C a*X^4
  refine ⟨a,b,by dsimp [b];ring,?_⟩
  have cap : b.natDegree ≤ 4 := by
    change (p-C a*X^4).natDegree ≤ 4
    apply (natDegree_sub_le _ _).trans
    apply max_le h
    apply natDegree_mul_le.trans
    simp
  by_contra! bad
  have deg : b.natDegree=4 := by omega
  have nz : b≠0 := fun h => by simp [h] at bad
  have zero : b.coeff 4=0 := by simp [a,b,coeff_sub,coeff_C_mul,coeff_X_pow]
  have no : b.coeff b.natDegree ≠ 0 := by exact leadingCoeff_ne_zero.mpr nz
  exact no (by rw [deg]; exact zero)

theorem monicFit (mu : Fin 3 → P →ₗ[ℝ] ℝ) (p : P) (deg : p.natDegree ≤ 4)
    (low : ∀ b : P,b.natDegree≤3 → ∀i,mu i b=mu 0 b)
    (hit : ∀i,mu i p=mu i (X^4)) (distinct : mu 0 (X^4) ≠ mu 1 (X^4)) :
    ∃b : P, b.natDegree≤3 ∧ p=X^4+b := by
  obtain ⟨a,b,fac,small⟩ := splitFour p deg
  have leg (i : Fin 3) : a * mu i (X^4) + mu 0 b = mu i (X^4) := by
    have e := hit i
    rw [fac,← smul_eq_C_mul,map_add,map_smul,low b small i] at e
    simpa using e
  have prod : (a-1)*(mu 0 (X^4)-mu 1 (X^4))=0 := by linear_combination leg 0 - leg 1
  have aa := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr distinct))
  exact ⟨b,small,by simpa [aa] using fac⟩

theorem squareMoment (e w y : I → ℝ) (p b : P) (small : b.natDegree≤3)
    (fac : p=X^4+b) (hit : ∀i,p.eval (e i)=y i)
    (ann : ∀q : P,q.natDegree≤7 → ∑i,w i*q.eval (e i)=0) :
    (∑i,w i*(y i)^2) = ∑i,w i*(e i)^8 := by
  let r := p^2-X^8
  have shape : r=(X^4*b+X^4*b)+(b*b) := by dsimp [r];rw [fac];ring
  have ba : ((X:P)^4*b).natDegree ≤ 7 := natDegree_mul_le.trans (by simpa using (by omega : 4+b.natDegree≤7))
  have bb : (b*b).natDegree ≤ 7 := natDegree_mul_le.trans (by omega)
  have bd : r.natDegree≤7 := by
    rw [shape]
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ba ba)) bb)
  have z := ann r bd
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  calc _ = ∑ i,w i*r.eval (e i) := by
            apply sum_congr rfl
            intro i _
            rw [← hit i]
            simp [r,mul_sub]
       _ = 0 := z

theorem variance (s m : Fin 3 → ℝ)
    (h0 : (∑i,s i)=0) (h1 : (∑i,s i*m i)=0) (nz : s 0≠0)
    (d1 : m 0≠m 1) (d2 : m 0≠m 2) : (∑i,s i*(m i)^2)≠0 := by
  intro h2
  simp only [Fin.sum_univ_three] at h0 h1 h2
  have z : s 0 * (m 0-m 1)*(m 0-m 2)=0 := by
    linear_combination h2 - (m 1+m 2)*h1 + (m 1*m 2)*h0
  exact (mul_ne_zero (mul_ne_zero nz (sub_ne_zero.mpr d1)) (sub_ne_zero.mpr d2)) z

theorem fourthContactObstruction (e w y : I → ℝ) (inj : Function.Injective e)
    (nonzero : ∀i,w i ≠ 0)
    (ann : ∀p : P,p.natDegree ≤ 7 → ∑i,w i * p.eval (e i) = 0)
    (orth : ∀p : P,p.natDegree ≤ 3 → ∑i,w i * y i * p.eval (e i) = 0)
    (mu : Fin 3 → P →ₗ[ℝ] ℝ) (low : ∀b : P,b.natDegree≤3 → ∀i,mu i b=mu 0 b)
    (block : ∀p : P,(∀i,p.eval (e i)=y i) → ∀j,mu j p=mu j (X^4))
    (distinct : mu 0 (X^4) ≠ mu 1 (X^4)) (nonzeroVariance : (∑i,w i*(y i)^2)≠0) :
    3*(∑i,w i*(e i)^8) + 210*(∑i,w i*(y i)^2) ≠ 0 := by
  obtain ⟨p,hp,fits⟩ := interpolate e w y inj nonzero ann orth
  obtain ⟨b,hb,fac⟩ := monicFit mu p hp low (block p fits) distinct
  have varianceEq := squareMoment e w y p b hb fac fits ann
  rw [←varianceEq]
  intro bad
  exact nonzeroVariance (by linarith)

end
end PEqualNP.Outside.L_gct_236.Quartic
