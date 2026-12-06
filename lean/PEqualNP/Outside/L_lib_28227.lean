import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28227

theorem core28227 (P Q : ℕ → Prop) (h5 : P 5) (h16 : Q 16) (hdis : ∀ v, P v → Q v → False)
    (p0 : P 0 → P 1 ∨ P 3) (p1 : P 1 → P 2 ∨ P 9 ∨ P 13) (p2 : P 2 → P 0 ∨ P 15) (p3 : P 3 → P 1 ∨ P 4) (p4 : P 4 → P 2 ∨ P 5) (p5 : P 5 → P 1 ∨ P 6) (p6 : P 6 → P 2 ∨ P 7) (p7 : P 7 → P 1 ∨ P 8) (p8 : P 8 → P 1 ∨ P 2) (p9 : P 9 → P 2 ∨ P 10) (p10 : P 10 → P 0 ∨ P 3 ∨ P 11) (p11 : P 11 → P 2 ∨ P 12) (p12 : P 12 → P 0 ∨ P 13) (p13 : P 13 → P 2 ∨ P 14) (p14 : P 14 → P 0 ∨ P 2 ∨ P 4) (p15 : P 15 → P 0 ∨ P 16) (p16 : P 16 → P 1 ∨ P 17) (p17 : P 17 → P 0 ∨ P 18) (p18 : P 18 → P 0 ∨ P 1) (q0 : Q 0 → Q 1 ∨ Q 3) (q1 : Q 1 → Q 2 ∨ Q 9 ∨ Q 13) (q2 : Q 2 → Q 0 ∨ Q 15) (q3 : Q 3 → Q 1 ∨ Q 4) (q4 : Q 4 → Q 2 ∨ Q 5) (q5 : Q 5 → Q 1 ∨ Q 6) (q6 : Q 6 → Q 2 ∨ Q 7) (q7 : Q 7 → Q 1 ∨ Q 8) (q8 : Q 8 → Q 1 ∨ Q 2) (q9 : Q 9 → Q 2 ∨ Q 10) (q10 : Q 10 → Q 0 ∨ Q 3 ∨ Q 11) (q11 : Q 11 → Q 2 ∨ Q 12) (q12 : Q 12 → Q 0 ∨ Q 13) (q13 : Q 13 → Q 2 ∨ Q 14) (q14 : Q 14 → Q 0 ∨ Q 2 ∨ Q 4) (q15 : Q 15 → Q 0 ∨ Q 16) (q16 : Q 16 → Q 1 ∨ Q 17) (q17 : Q 17 → Q 0 ∨ Q 18) (q18 : Q 18 → Q 0 ∨ Q 1) : False := by
  have x1 : ¬ Q 5 := fun h => hdis 5 h5 h
  have x2 : ¬ P 16 := fun h => hdis 16 h h16
  by_cases x3 : P 0
  · have x4 : ¬ Q 0 := fun h => hdis 0 x3 h
    by_cases x5 : P 1
    · have x6 : ¬ Q 1 := fun h => hdis 1 x5 h
      have x7 : Q 17 := Or.elim (q16 h16) (fun h => absurd h x6) (fun h => (fun h => h) h)
      have x8 : ¬ P 17 := fun h => hdis 17 h x7
      have x9 : Q 18 := Or.elim (q17 x7) (fun h => absurd h x4) (fun h => (fun h => h) h)
      have x10 : ¬ P 18 := fun h => hdis 18 h x9
      exact Or.elim (q18 x9) (fun h => absurd h x4) (fun h => (fun h => absurd h x6) h)
    · have x11 : P 3 := Or.elim (p0 x3) (fun h => absurd h x5) (fun h => (fun h => h) h)
      have x12 : ¬ Q 3 := fun h => hdis 3 x11 h
      have x13 : P 4 := Or.elim (p3 x11) (fun h => absurd h x5) (fun h => (fun h => h) h)
      have x14 : ¬ Q 4 := fun h => hdis 4 x13 h
      have x15 : P 6 := Or.elim (p5 h5) (fun h => absurd h x5) (fun h => (fun h => h) h)
      have x16 : ¬ Q 6 := fun h => hdis 6 x15 h
      by_cases x17 : P 2
      · have x18 : ¬ Q 2 := fun h => hdis 2 x17 h
        have x19 : ¬ Q 14 := fun hv => Or.elim (q14 hv) (fun h => absurd h x4) (fun h => Or.elim h (fun h => absurd h x18) (fun h => (fun h => absurd h x14) h))
        have x20 : ¬ Q 13 := fun hv => Or.elim (q13 hv) (fun h => absurd h x18) (fun h => (fun h => absurd h x19) h)
        have x21 : ¬ Q 12 := fun hv => Or.elim (q12 hv) (fun h => absurd h x4) (fun h => (fun h => absurd h x20) h)
        have x22 : ¬ Q 11 := fun hv => Or.elim (q11 hv) (fun h => absurd h x18) (fun h => (fun h => absurd h x21) h)
        have x23 : ¬ Q 10 := fun hv => Or.elim (q10 hv) (fun h => absurd h x4) (fun h => Or.elim h (fun h => absurd h x12) (fun h => (fun h => absurd h x22) h))
        have x24 : ¬ Q 9 := fun hv => Or.elim (q9 hv) (fun h => absurd h x18) (fun h => (fun h => absurd h x23) h)
        have x25 : ¬ Q 1 := fun hv => Or.elim (q1 hv) (fun h => absurd h x18) (fun h => Or.elim h (fun h => absurd h x24) (fun h => (fun h => absurd h x20) h))
        have x26 : ¬ Q 8 := fun hv => Or.elim (q8 hv) (fun h => absurd h x25) (fun h => (fun h => absurd h x18) h)
        have x27 : Q 17 := Or.elim (q16 h16) (fun h => absurd h x25) (fun h => (fun h => h) h)
        have x28 : ¬ P 17 := fun h => hdis 17 h x27
        have x29 : Q 18 := Or.elim (q17 x27) (fun h => absurd h x4) (fun h => (fun h => h) h)
        have x30 : ¬ P 18 := fun h => hdis 18 h x29
        exact Or.elim (q18 x29) (fun h => absurd h x4) (fun h => (fun h => absurd h x25) h)
      · have x31 : P 7 := Or.elim (p6 x15) (fun h => absurd h x17) (fun h => (fun h => h) h)
        have x32 : ¬ Q 7 := fun h => hdis 7 x31 h
        have x33 : P 8 := Or.elim (p7 x31) (fun h => absurd h x5) (fun h => (fun h => h) h)
        have x34 : ¬ Q 8 := fun h => hdis 8 x33 h
        exact Or.elim (p8 x33) (fun h => absurd h x5) (fun h => (fun h => absurd h x17) h)
  · have x35 : ¬ P 15 := fun hv => Or.elim (p15 hv) (fun h => absurd h x3) (fun h => (fun h => absurd h x2) h)
    have x36 : ¬ P 2 := fun hv => Or.elim (p2 hv) (fun h => absurd h x3) (fun h => (fun h => absurd h x35) h)
    by_cases x37 : P 1
    · have x38 : ¬ Q 1 := fun h => hdis 1 x37 h
      have x39 : Q 17 := Or.elim (q16 h16) (fun h => absurd h x38) (fun h => (fun h => h) h)
      have x40 : ¬ P 17 := fun h => hdis 17 h x39
      by_cases x41 : Q 0
      · have x42 : Q 3 := Or.elim (q0 x41) (fun h => absurd h x38) (fun h => (fun h => h) h)
        have x43 : ¬ P 3 := fun h => hdis 3 h x42
        have x44 : Q 4 := Or.elim (q3 x42) (fun h => absurd h x38) (fun h => (fun h => h) h)
        have x45 : ¬ P 4 := fun h => hdis 4 h x44
        have x46 : Q 2 := Or.elim (q4 x44) (fun h => h) (fun h => (fun h => absurd h x1) h)
        have x47 : ¬ P 14 := fun hv => Or.elim (p14 hv) (fun h => absurd h x3) (fun h => Or.elim h (fun h => absurd h x36) (fun h => (fun h => absurd h x45) h))
        have x48 : ¬ P 13 := fun hv => Or.elim (p13 hv) (fun h => absurd h x36) (fun h => (fun h => absurd h x47) h)
        have x49 : P 9 := Or.elim (p1 x37) (fun h => absurd h x36) (fun h => Or.elim h (fun h => h) (fun h => (fun h => absurd h x48) h))
        have x50 : ¬ Q 9 := fun h => hdis 9 x49 h
        have x51 : P 10 := Or.elim (p9 x49) (fun h => absurd h x36) (fun h => (fun h => h) h)
        have x52 : ¬ Q 10 := fun h => hdis 10 x51 h
        have x53 : P 11 := Or.elim (p10 x51) (fun h => absurd h x3) (fun h => Or.elim h (fun h => absurd h x43) (fun h => (fun h => h) h))
        have x54 : ¬ Q 11 := fun h => hdis 11 x53 h
        have x55 : P 12 := Or.elim (p11 x53) (fun h => absurd h x36) (fun h => (fun h => h) h)
        have x56 : ¬ Q 12 := fun h => hdis 12 x55 h
        exact Or.elim (p12 x55) (fun h => absurd h x3) (fun h => (fun h => absurd h x48) h)
      · have x57 : Q 18 := Or.elim (q17 x39) (fun h => absurd h x41) (fun h => (fun h => h) h)
        have x58 : ¬ P 18 := fun h => hdis 18 h x57
        exact Or.elim (q18 x57) (fun h => absurd h x41) (fun h => (fun h => absurd h x38) h)
    · have x59 : P 6 := Or.elim (p5 h5) (fun h => absurd h x37) (fun h => (fun h => h) h)
      have x60 : ¬ Q 6 := fun h => hdis 6 x59 h
      have x61 : P 7 := Or.elim (p6 x59) (fun h => absurd h x36) (fun h => (fun h => h) h)
      have x62 : ¬ Q 7 := fun h => hdis 7 x61 h
      have x63 : P 8 := Or.elim (p7 x61) (fun h => absurd h x37) (fun h => (fun h => h) h)
      have x64 : ¬ Q 8 := fun h => hdis 8 x63 h
      exact Or.elim (p8 x63) (fun h => absurd h x37) (fun h => (fun h => absurd h x36) h)

end PEqualNP.Outside.L_lib_28227

theorem PEqualNP.Outside.L_lib_28227 : (
  let N : List (List ℕ) := [[1, 3], [2, 9, 13], [0, 15], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 3, 11], [2, 12], [0, 13], [2, 14], [0, 2, 4], [0, 16], [1, 17], [0, 18], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 16 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hs, hd⟩
  refine PEqualNP.Outside.L_lib_28227.core28227 (fun v => ∃ i, p i = v) (fun v => ∃ i, q i = v) ⟨0, hp0⟩ ⟨0, hq0⟩
    (fun v ⟨i, hi⟩ ⟨j, hj⟩ => hd i j (hi.trans hj.symm)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, hi⟩
    have h := (hs i).1
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).1
    rw [hi] at h
    simp [N] at h
    rcases h with h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (⟨_, h⟩))
  · rintro ⟨i, hi⟩
    have h := (hs i).1
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).1
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).1
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).1
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).1
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).1
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).1
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).1
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).1
    rw [hi] at h
    simp [N] at h
    rcases h with h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (⟨_, h⟩))
  · rintro ⟨i, hi⟩
    have h := (hs i).1
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).1
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).1
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).1
    rw [hi] at h
    simp [N] at h
    rcases h with h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (⟨_, h⟩))
  · rintro ⟨i, hi⟩
    have h := (hs i).1
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).1
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).1
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).1
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).2
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).2
    rw [hi] at h
    simp [N] at h
    rcases h with h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (⟨_, h⟩))
  · rintro ⟨i, hi⟩
    have h := (hs i).2
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).2
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).2
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).2
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).2
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).2
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).2
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).2
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).2
    rw [hi] at h
    simp [N] at h
    rcases h with h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (⟨_, h⟩))
  · rintro ⟨i, hi⟩
    have h := (hs i).2
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).2
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).2
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).2
    rw [hi] at h
    simp [N] at h
    rcases h with h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (⟨_, h⟩))
  · rintro ⟨i, hi⟩
    have h := (hs i).2
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).2
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).2
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · rintro ⟨i, hi⟩
    have h := (hs i).2
    rw [hi] at h
    simp [N] at h
    rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
