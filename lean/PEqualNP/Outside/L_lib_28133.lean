import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28133_aux

def graph : List (List ℕ) :=
  [[1, 7, 12], [2, 7, 8], [4, 8], [1, 5, 6], [5, 9, 10], [6, 10], [0, 11], [8, 12],
   [9, 13, 14], [10, 14], [11, 15, 16], [0, 16], [13, 17, 18], [14, 18], [15, 19, 20],
   [16, 20], [0, 21], [3, 18], [3, 19], [3, 20], [3, 21], [0, 3]]

def M0 : List ℕ :=
  [119, 3095, 3843, 3969, 66583, 67331, 67457, 114947, 115073, 115223, 126977,
   3162371, 3162497, 3162647, 3174401, 3179543, 3180291, 3180417, 3936257, 3940611, 3940737]

def M3 : List ℕ :=
  [135306, 266378, 270602, 540938, 541214, 553098, 1065226, 1065502, 1077386,
   1082398, 1082408, 1083146, 2163742, 2163752, 2164490, 2164808, 2212106, 2212382, 2224266]

def walkOk (start avoid : ℕ) (M : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, u, mask =>
      (graph.getD u []).all fun v =>
        if v == avoid then true
        else if v == start then M.any (fun m => (m &&& mask) == m)
        else walkOk start avoid M fuel v (mask ||| (1 <<< v))

theorem walk0_true : walkOk 0 3 M0 23 0 (1 <<< 0) = true := by decide +kernel
theorem walk3_true : walkOk 3 0 M3 23 3 (1 <<< 3) = true := by decide +kernel
theorem masks_hit : (M0.all fun a => M3.all fun b => (a &&& b) != 0) = true := by decide

theorem testBit_one_shiftLeft (v b : ℕ) (h : (1 <<< v).testBit b = true) : b = v := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h
  exact (beq_iff_eq.mp h).symm

theorem exists_testBit (x : ℕ) (hx : x ≠ 0) : ∃ b, x.testBit b = true := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hodd : x % 2 = 1
    · exact ⟨0, by simp [Nat.testBit_zero, hodd]⟩
    · have hdiv : x / 2 ≠ 0 := by omega
      obtain ⟨b, hb⟩ := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by norm_num)) hdiv
      exact ⟨b + 1, by rwa [Nat.testBit_succ]⟩

theorem walkOk_sound (start avoid : ℕ) (M : List ℕ) (p : ℕ → ℕ)
    (hstep : ∀ i, p (i + 1) ∈ graph.getD (p i) [])
    (hne : ∀ i, p i ≠ avoid) :
    ∀ fuel s mask, walkOk start avoid M fuel (p s) mask = true →
      (∀ b, mask.testBit b = true → ∃ j ≤ s, p j = b) →
      ∃ m ∈ M, ∀ b, m.testBit b = true → ∃ j, p j = b
  | 0, _, _, h, _ => by simp [walkOk] at h
  | fuel + 1, s, mask, h, hmask => by
    simp only [walkOk, List.all_eq_true] at h
    have hv := h (p (s + 1)) (hstep s)
    by_cases hav : p (s + 1) = avoid
    · exact absurd hav (hne (s + 1))
    · simp only [beq_iff_eq, hav, ↓reduceIte] at hv
      by_cases hst : p (s + 1) = start
      · simp only [hst, ↓reduceIte, List.any_eq_true, beq_iff_eq] at hv
        rcases hv with ⟨m, hmM, hmmask⟩
        refine ⟨m, hmM, fun b hb => ?_⟩
        have hbmask : mask.testBit b = true := by
          have := congrArg (fun x => x.testBit b) hmmask
          simpa [Nat.testBit_and, hb] using this
        obtain ⟨j, _, hj⟩ := hmask b hbmask
        exact ⟨j, hj⟩
      · simp only [hst, ↓reduceIte] at hv
        apply walkOk_sound start avoid M p hstep hne fuel (s + 1) (mask ||| (1 <<< p (s + 1))) hv
        intro b hb
        rw [Nat.testBit_or, Bool.or_eq_true] at hb
        rcases hb with hb | hb
        · obtain ⟨j, hjle, hj⟩ := hmask b hb
          exact ⟨j, Nat.le_succ_of_le hjle, hj⟩
        · exact ⟨s + 1, Nat.le_refl _, (testBit_one_shiftLeft _ _ hb).symm⟩

theorem main_proof : ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ graph.getD (p i) [] ∧ q (i + 1) ∈ graph.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have hpne3 : ∀ i, p i ≠ 3 := fun i h => hdisj i 0 (by simpa [hq0] using h)
  have hqne0 : ∀ j, q j ≠ 0 := fun j h => hdisj 0 j (by simpa [hp0] using h.symm)
  have hpstep : ∀ i, p (i + 1) ∈ graph.getD (p i) [] := fun i => (hstep i).1
  have hqstep : ∀ i, q (i + 1) ∈ graph.getD (q i) [] := fun i => (hstep i).2
  obtain ⟨m0, hm0M, hm0cov⟩ := walkOk_sound 0 3 M0 p hpstep hpne3 23 0 (1 <<< 0)
    (by simpa [hp0] using walk0_true)
    (fun b hb => ⟨0, Nat.le_refl _, by rw [hp0]; exact (testBit_one_shiftLeft 0 b hb).symm⟩)
  obtain ⟨m3, hm3M, hm3cov⟩ := walkOk_sound 3 0 M3 q hqstep hqne0 23 0 (1 <<< 3)
    (by simpa [hq0] using walk3_true)
    (fun b hb => ⟨0, Nat.le_refl _, by rw [hq0]; exact (testBit_one_shiftLeft 3 b hb).symm⟩)
  have hhit := masks_hit
  simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hhit
  obtain ⟨b, hb⟩ := exists_testBit (m0 &&& m3) (hhit m0 hm0M m3 hm3M)
  rw [Nat.testBit_and, Bool.and_eq_true] at hb
  obtain ⟨i, hi⟩ := hm0cov b hb.1
  obtain ⟨j, hj⟩ := hm3cov b hb.2
  exact hdisj i j (hi.trans hj.symm)

end PEqualNP.Outside.L_lib_28133_aux

theorem PEqualNP.Outside.L_lib_28133 : (
  let N : List (List ℕ) := [[1, 7, 12], [2, 7, 8], [4, 8], [1, 5, 6], [5, 9, 10], [6, 10], [0, 11], [8, 12], [9, 13, 14], [10, 14], [11, 15, 16], [0, 16], [13, 17, 18], [14, 18], [15, 19, 20], [16, 20], [0, 21], [3, 18], [3, 19], [3, 20], [3, 21], [0, 3]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  exact PEqualNP.Outside.L_lib_28133_aux.main_proof
