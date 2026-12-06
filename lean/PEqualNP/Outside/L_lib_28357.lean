import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28357_aux

def graph : List (List ℕ) :=
  [[5, 6], [2, 9], [3, 10], [11, 12], [14, 15], [1, 2, 6, 7], [1, 2, 7, 8], [1, 2, 8], [1, 2],
   [2, 3], [3, 4], [0, 4, 12, 13], [0, 4, 13], [0, 4], [0, 1, 15, 16], [0, 1, 16], [0, 1]]

def count5 (m : ℕ) : ℕ :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0)

def walkRingOk : ℕ → ℕ → ℕ → Bool
  | 0, _, mask => decide (3 ≤ count5 mask)
  | fuel + 1, u, mask =>
    if 3 ≤ count5 mask then true
    else (graph.getD u []).all fun v =>
      walkRingOk fuel v (if v < 5 then mask ||| (1 <<< v) else mask)

theorem walk7_true : walkRingOk 13 7 0 = true := by decide +kernel
theorem walk11_true : walkRingOk 13 11 0 = true := by decide +kernel

theorem testBit_one_shiftLeft (v b : ℕ) (h : (1 <<< v).testBit b = true) : b = v := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h
  exact (beq_iff_eq.mp h).symm

theorem walkRingOk_sound (p : ℕ → ℕ) (hstep : ∀ i, p (i + 1) ∈ graph.getD (p i) []) :
    ∀ fuel s mask, walkRingOk fuel (p s) mask = true →
      (∀ b, b < 5 → mask.testBit b = true → ∃ j, p j = b) →
      ∃ mask', 3 ≤ count5 mask' ∧ ∀ b, b < 5 → mask'.testBit b = true → ∃ j, p j = b
  | 0, _, mask, h, hmask => by
    simp only [walkRingOk, decide_eq_true_eq] at h
    exact ⟨mask, h, hmask⟩
  | fuel + 1, s, mask, h, hmask => by
    by_cases hc : 3 ≤ count5 mask
    · exact ⟨mask, hc, hmask⟩
    · simp only [walkRingOk, hc, ↓reduceIte, List.all_eq_true] at h
      have hv := h (p (s + 1)) (hstep s)
      apply walkRingOk_sound p hstep fuel (s + 1)
        (if p (s + 1) < 5 then mask ||| (1 <<< p (s + 1)) else mask) hv
      intro b hb5 hbit
      split_ifs at hbit with hlt
      · rw [Nat.testBit_or, Bool.or_eq_true] at hbit
        rcases hbit with hbit | hbit
        · exact hmask b hb5 hbit
        · exact ⟨s + 1, (testBit_one_shiftLeft _ _ hbit).symm⟩
      · exact hmask b hb5 hbit

theorem ind_sum (a b : Bool) (h : ¬ (a = true ∧ b = true)) :
    (if a then 1 else 0) + (if b then 1 else 0) ≤ 1 := by
  cases a <;> cases b <;> simp_all

theorem count5_overlap (m1 m2 : ℕ) (h1 : 3 ≤ count5 m1) (h2 : 3 ≤ count5 m2) :
    ∃ b, b < 5 ∧ m1.testBit b = true ∧ m2.testBit b = true := by
  by_contra hnone
  have hi : ∀ i, i < 5 → (if m1.testBit i then 1 else 0) + (if m2.testBit i then 1 else 0) ≤ 1 :=
    fun i hi5 => ind_sum _ _ (fun h => hnone ⟨i, hi5, h⟩)
  have i0 := hi 0 (by omega); have i1 := hi 1 (by omega); have i2 := hi 2 (by omega)
  have i3 := hi 3 (by omega); have i4 := hi 4 (by omega)
  simp only [count5] at h1 h2
  omega

theorem main_proof : ¬ (∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 11 ∧
      (∀ i : ℕ, (p (i + 1) ∈ graph.getD (p i) [] ∧ q (i + 1) ∈ graph.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  obtain ⟨m1, hm1c, hm1cov⟩ := walkRingOk_sound p (fun i => (hstep i).1) 13 0 0
    (by simpa [hp0] using walk7_true) (by simp)
  obtain ⟨m2, hm2c, hm2cov⟩ := walkRingOk_sound q (fun i => (hstep i).2) 13 0 0
    (by simpa [hq0] using walk11_true) (by simp)
  obtain ⟨b, hb5, hb1, hb2⟩ := count5_overlap m1 m2 hm1c hm2c
  obtain ⟨i, hi⟩ := hm1cov b hb5 hb1
  obtain ⟨j, hj⟩ := hm2cov b hb5 hb2
  exact hdisj i j (hi.trans hj.symm)

end PEqualNP.Outside.L_lib_28357_aux

theorem PEqualNP.Outside.L_lib_28357 : (
  let N : List (List ℕ) := [[5, 6], [2, 9], [3, 10], [11, 12], [14, 15], [1, 2, 6, 7], [1, 2, 7, 8], [1, 2, 8], [1, 2], [2, 3], [3, 4], [0, 4, 12, 13], [0, 4, 13], [0, 4], [0, 1, 15, 16], [0, 1, 16], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 11 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  exact PEqualNP.Outside.L_lib_28357_aux.main_proof
