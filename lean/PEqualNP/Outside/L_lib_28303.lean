import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28303

def N0 : List (List ℕ) := [[3, 4], [10, 11], [16, 17], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [1, 2, 9], [1, 2], [2, 11, 12], [0, 12, 13], [2, 13, 14], [0, 14, 15], [0, 2, 15], [0, 2], [0, 17, 18], [1, 18, 19], [0, 19, 20], [1, 20, 21], [0, 1, 21], [0, 1]]

def go : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | k + 1, a, b, mp, mq =>
      (mp &&& mq != 0) ||
        (N0.getD a []).all (fun a' => (N0.getD b []).all (fun b' => go k a' b' (mp ||| 2 ^ a') (mq ||| 2 ^ b')))

theorem go_sound : ∀ (k a b mp mq : ℕ) (p q : ℕ → ℕ) (t : ℕ), go k a b mp mq = true →
    p t = a → q t = b → (∀ i : ℕ, p (i + 1) ∈ N0.getD (p i) [] ∧ q (i + 1) ∈ N0.getD (q i) []) →
    (∀ x, mp.testBit x = true → ∃ i, p i = x) → (∀ x, mq.testBit x = true → ∃ j, q j = x) →
    ∃ i j, p i = q j := by
  intro k
  induction k with
  | zero => intro a b mp mq p q t h; simp [go] at h
  | succ k ih =>
    intro a b mp mq p q t h hpa hqb hs hmp hmq
    simp only [go, Bool.or_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at h
    rcases h with h | h
    · obtain ⟨x, hx⟩ : ∃ x, (mp &&& mq).testBit x = true := by
        by_contra hn
        push_neg at hn
        exact h (Nat.eq_of_testBit_eq (fun x => by simpa using hn x))
      rw [Nat.testBit_and, Bool.and_eq_true] at hx
      obtain ⟨i, hi⟩ := hmp x hx.1
      obtain ⟨j, hj⟩ := hmq x hx.2
      exact ⟨i, j, hi.trans hj.symm⟩
    · have ha : p (t + 1) ∈ N0.getD a [] := hpa ▸ (hs t).1
      have hb : q (t + 1) ∈ N0.getD b [] := hqb ▸ (hs t).2
      have hg := h (p (t + 1)) ha (q (t + 1)) hb
      refine ih _ _ _ _ p q (t + 1) hg rfl rfl hs ?_ ?_
      · intro x hx
        rw [Nat.testBit_or, Bool.or_eq_true] at hx
        rcases hx with hx | hx
        · exact hmp x hx
        · have : p (t + 1) = x := by simpa [Nat.testBit_two_pow] using hx
          exact ⟨t + 1, this⟩
      · intro x hx
        rw [Nat.testBit_or, Bool.or_eq_true] at hx
        rcases hx with hx | hx
        · exact hmq x hx
        · have : q (t + 1) = x := by simpa [Nat.testBit_two_pow] using hx
          exact ⟨t + 1, this⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_go : go 13 8 17 (2 ^ 8) (2 ^ 17) = true := by decide +kernel

end PEqualNP.Outside.L_lib_28303

theorem PEqualNP.Outside.L_lib_28303 : (let N : List (List ℕ) := [[3, 4], [10, 11], [16, 17], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [1, 2, 9], [1, 2], [2, 11, 12], [0, 12, 13], [2, 13, 14], [0, 14, 15], [0, 2, 15], [0, 2], [0, 17, 18], [1, 18, 19], [0, 19, 20], [1, 20, 21], [0, 1, 21], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 17 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hs, hd⟩
  obtain ⟨i, j, hij⟩ := PEqualNP.Outside.L_lib_28303.go_sound 13 8 17 (2 ^ 8) (2 ^ 17) p q 0
    PEqualNP.Outside.L_lib_28303.h_go hp0 hq0 hs
    (fun x hx => ⟨0, by rw [hp0]; rw [Nat.testBit_two_pow] at hx; simpa using hx⟩)
    (fun x hx => ⟨0, by rw [hq0]; rw [Nat.testBit_two_pow] at hx; simpa using hx⟩)
  exact hd i j hij
