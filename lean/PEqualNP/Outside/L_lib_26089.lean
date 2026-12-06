import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26089_aux
open Finset

private def signed (y : ℕ → ℤ) (l : ℕ) :=
  (if l % 2 = 0 then 1 else -1) * y (l / 2)

private def truth (A : ℕ → Bool) (l : ℕ) :=
  A (l / 2) != (l % 2 == 1)

private theorem pos_iff (y : ℕ → ℤ) (l : ℕ) (h : y (l / 2) ≠ 0) :
    0 < signed y l ↔ truth (fun v => decide (0 < y v)) l = true := by
  have hpar : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases hpar with he | ho
  · simp [signed,truth,he]
  · simp [signed,truth,ho]
    omega

end PEqualNP.Outside.L_lib_26089_aux

theorem PEqualNP.Outside.L_lib_26089 :
    ∀ (Cl : List (List ℕ)) (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let row : ℕ → ℤ := fun c =>
    ∑ p ∈ Finset.range (len c), w c p * (if lit c p % 2 = 0 then (1 : ℤ) else -1) * y (lit c p / 2)
  (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → 0 < w c p) →
  (∀ c : ℕ, c < m → row c = 0) →
  ((∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) ↔
   (∃ A : ℕ → Bool, ∀ c : ℕ, c < m → ((∀ p : ℕ, p < len c → y (lit c p / 2) = 0) → nae A c))) := by
  open L_lib_26089_aux Finset in
  intro Cl w y m len lit nae row hw hzero
  constructor
  · rintro ⟨A,hA⟩
    exact ⟨A,fun c hc _ => hA c hc⟩
  · rintro ⟨A,hA⟩
    let B (v : ℕ) := if y v = 0 then A v else decide (0 < y v)
    refine ⟨B,fun c hc => ?_⟩
    by_cases hZ : ∀ p < len c, y (lit c p / 2) = 0
    · obtain ⟨p,hp,q,hq,h⟩ := hA c hc hZ
      exact ⟨p,hp,q,hq,by simpa [B,hZ p hp,hZ q hq] using h⟩
    push_neg at hZ
    obtain ⟨i,hi,hi'⟩ := hZ
    let z (p : ℕ) := w c p * signed y (lit c p)
    have hsum : ∑ p ∈ range (len c), z p = 0 := by simpa [row,z,signed,mul_assoc] using hzero c hc
    have hz (p : ℕ) (hp : p < len c) : z p = 0 ↔ y (lit c p / 2) = 0 := by
      have h := (hw c hc p hp).ne'
      by_cases hpar : lit c p % 2 = 0 <;> simp [z,signed,hpar,h,mul_eq_zero]
    have hzi : z i ≠ 0 := fun h => hi' ((hz i hi).mp h)
    have hp : ∃ p, p < len c ∧ 0 < z p := by
      by_contra! h
      have hlt := sum_lt_sum (s := range (len c)) (f := z) (g := fun _ => (0 : ℤ))
        (fun p hp => h p (mem_range.mp hp)) ⟨i,mem_range.mpr hi,lt_of_le_of_ne (h i hi) hzi⟩
      simpa [hsum] using hlt
    have hq : ∃ q, q < len c ∧ z q < 0 := by
      by_contra! h
      have hlt := sum_lt_sum (s := range (len c)) (f := fun _ => (0 : ℤ)) (g := z)
        (fun p hp => h p (mem_range.mp hp)) ⟨i,mem_range.mpr hi,lt_of_le_of_ne (h i hi) hzi.symm⟩
      simpa [hsum] using hlt
    obtain ⟨p,hp,hP⟩ := hp
    obtain ⟨q,hq,hQ⟩ := hq
    have hpy := fun hy => hP.ne' ((hz p hp).mpr hy)
    have hqy := fun hy => hQ.ne ((hz q hq).mpr hy)
    have hpval : 0 < signed y (lit c p) := pos_of_mul_pos_right hP (hw c hc p hp).le
    have hqval : signed y (lit c q) < 0 := neg_of_mul_neg_right hQ (hw c hc q hq).le
    have hT : truth (fun v => decide (0 < y v)) (lit c p) = true := (pos_iff _ _ hpy).mp hpval
    have hF : truth (fun v => decide (0 < y v)) (lit c q) ≠ true :=
      fun h => not_lt_of_gt hqval ((pos_iff _ _ hqy).mpr h)
    refine ⟨p,hp,q,hq,?_⟩
    simpa only [B,ite_eq_right hpy,ite_eq_right hqy,truth] using
      (fun h => hF (h.symm.trans hT) : truth (fun v => decide (0 < y v)) (lit c p) ≠
         truth (fun v => decide (0 < y v)) (lit c q))
