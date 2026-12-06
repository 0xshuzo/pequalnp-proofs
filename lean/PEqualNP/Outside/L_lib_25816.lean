import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25816_aux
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

private theorem sign_sum_weights (s : Finset ℕ) (z : ℕ → ℤ)
    (hunit : ∀ p ∈ s, z p = 0 ∨ z p = 1 ∨ z p = -1)
    (hb : (∃ p ∈ s, z p ≠ 0) → (∃ p ∈ s, z p = 1) ∧ (∃ p ∈ s, z p = -1)) :
    ∃ w : ℕ → ℤ, (∀ p ∈ s, 0 < w p) ∧ ∑ p ∈ s, w p * z p = 0 := by
  classical
  by_cases he : ∃ p ∈ s, z p ≠ 0
  · let P := s.filter fun p => z p = 1
    let N := s.filter fun p => z p = -1
    obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := hb he
    have hP : 0 < (P.card : ℤ) := by exact_mod_cast card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,ha'⟩⟩
    have hN : 0 < (N.card : ℤ) := by exact_mod_cast card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hb'⟩⟩
    let w (p : ℕ) := if z p = 1 then (N.card : ℤ) else if z p = -1 then (P.card : ℤ) else 1
    refine ⟨w,fun p _ => by dsimp [w]; split_ifs <;> omega,?_⟩
    have hsum (b : ℤ) : (∑ p ∈ s, if z p = b then (1 : ℤ) else 0) = ((s.filter (fun p => z p = b)).card : ℤ) := by
      exact_mod_cast (Finset.card_filter (fun p => z p = b) s).symm
    calc
      _ = ∑ p ∈ s, ((N.card : ℤ) * (if z p = 1 then 1 else 0) -
           (P.card : ℤ) * (if z p = -1 then 1 else 0)) := by
        apply sum_congr rfl
        intro p hp
        rcases hunit p hp with h | h | h <;> simp [w,h]
      _ = 0 := by
        rw [sum_sub_distrib,← mul_sum,← mul_sum,hsum,hsum]
        change (N.card : ℤ) * P.card - (P.card : ℤ) * N.card = 0
        ring
  · refine ⟨fun _ => 1,by simp,?_⟩
    apply sum_eq_zero
    intro p hp
    have hz : z p = 0 := by by_contra h; exact he ⟨p,hp,h⟩
    simp [hz]

end PEqualNP.Outside.L_lib_25816_aux

theorem PEqualNP.Outside.L_lib_25816 :
    ∀ (Cl : List (List ℕ)),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  ((∃ (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ),
      (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → 0 < w c p) ∧
      (∀ c : ℕ, c < m →
         (∑ p ∈ Finset.range (len c), w c p * (if lit c p % 2 = 0 then (1 : ℤ) else -1) * y (lit c p / 2)) = 0) ∧
      (∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ y (lit c p / 2) ≠ 0)) ↔
   (∃ (U : ℕ → Bool) (A : ℕ → Bool),
      (∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ U (lit c p / 2) = true) ∧
      (∀ c : ℕ, c < m → (∃ p : ℕ, p < len c ∧ U (lit c p / 2) = true) →
         ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧ U (lit c p / 2) = true ∧ U (lit c q / 2) = true ∧
           (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))))) := by
  open L_lib_25816_aux Finset in
  intro Cl m len lit
  constructor
  · rintro ⟨w,y,hw,hzero,⟨k,hk,j,hj,hn⟩⟩
    let U (v : ℕ) := decide (y v ≠ 0)
    let A (v : ℕ) := decide (0 < y v)
    refine ⟨U,A,⟨k,hk,j,hj,by simpa [U] using hn⟩,?_⟩
    rintro c hc ⟨i,hi,hi'⟩
    let z (p : ℕ) := w c p * signed y (lit c p)
    have hsum : ∑ p ∈ range (len c), z p = 0 := by simpa [z,signed,mul_assoc] using hzero c hc
    have hz (p : ℕ) (hp : p < len c) : z p = 0 ↔ y (lit c p / 2) = 0 := by
      have h := (hw c hc p hp).ne'
      by_cases hpar : lit c p % 2 = 0 <;> simp [z,signed,hpar,h,mul_eq_zero]
    have hzi : z i ≠ 0 := fun h => (by simpa [U] using hi' : y (lit c i / 2) ≠ 0) ((hz i hi).mp h)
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
    have hT : truth A (lit c p) = true := (pos_iff _ _ hpy).mp hpval
    have hF : truth A (lit c q) ≠ true := fun h => not_lt_of_gt hqval ((pos_iff _ _ hqy).mpr h)
    exact ⟨p,hp,q,hq,by simpa [U] using hpy,by simpa [U] using hqy,fun h => hF (h.symm.trans hT)⟩
  · rintro ⟨U,A,⟨k,hk,j,hj,hn⟩,hN⟩
    let y (v : ℕ) : ℤ := if U v then (if A v then 1 else -1) else 0
    have eval (l : ℕ) : signed y l = if U (l/2) then (if truth A l then 1 else -1) else 0 := by
      have hp : l % 2 = 0 ∨ l % 2 = 1 := by omega
      rcases hp with hp | hp <;> cases hU : U (l/2) <;> cases hA : A (l/2) <;>
        simp [signed,y,truth,hp,hU,hA]
    have build (c : ℕ) : ∃ w : ℕ → ℤ, c < m →
        (∀ p, p < len c → 0 < w p) ∧ (∑ p ∈ range (len c), w p * signed y (lit c p)) = 0 := by
      by_cases hc : c < m
      · obtain ⟨w,hw,hs⟩ := sign_sum_weights (range (len c)) (fun p => signed y (lit c p)) (by
          intro p hp
          rw [eval]
          split_ifs <;> simp) (by
          rintro ⟨p,hp,hz⟩
          have hU : U (lit c p / 2) = true := by
            by_contra h
            exact hz (by rw [eval]; simp [h])
          obtain ⟨p,hp,q,hq,hUp,hUq,hneq⟩ := hN c hc ⟨p,mem_range.mp hp,hU⟩
          cases hP : truth A (lit c p) <;> cases hQ : truth A (lit c q)
          · exact (hneq (hP.trans hQ.symm)).elim
          · exact ⟨⟨q,mem_range.mpr hq,by simp [eval,hUq,hQ]⟩,⟨p,mem_range.mpr hp,by simp [eval,hUp,hP]⟩⟩
          · exact ⟨⟨p,mem_range.mpr hp,by simp [eval,hUp,hP]⟩,⟨q,mem_range.mpr hq,by simp [eval,hUq,hQ]⟩⟩
          · exact (hneq (hP.trans hQ.symm)).elim)
        exact ⟨w,fun _ => ⟨fun p hp => hw p (mem_range.mpr hp),hs⟩⟩
      · exact ⟨fun _ => 1,fun h => (hc h).elim⟩
    choose w hw using build
    refine ⟨w,y,fun c hc => (hw c hc).1,fun c hc => ?_,⟨k,hk,j,hj,?_⟩⟩
    · simpa [signed,mul_assoc] using (hw c hc).2
    · cases h : A (lit k j / 2) <;> simp [y,hn,h]
