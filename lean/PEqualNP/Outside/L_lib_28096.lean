import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28096_aux

def qdead (N : List (List ℕ)) (P : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, y => (N.getD y []).all fun u => P.testBit u
  | f + 1, Q, y => (N.getD y []).all fun u => P.testBit u || (!Q.testBit u && qdead N P f (Q ||| 2 ^ u) u)

theorem qdead_sound (N : List (List ℕ)) (P : ℕ) : ∀ (f Q y : ℕ), qdead N P f Q y = true →
    ∀ q : ℕ → ℕ, q 0 = y → (∀ i, q (i + 1) ∈ N.getD (q i) []) → (∀ j, P.testBit (q j) = false) → False := by
  intro f
  induction f with
  | zero =>
    intro Q y h q h0 hs hP
    have h1 : q 1 ∈ N.getD y [] := by
      have := hs 0
      rw [h0] at this
      exact this
    rw [qdead] at h
    have h2 : P.testBit (q 1) = true := List.all_eq_true.mp h (q 1) h1
    rw [hP 1] at h2
    exact Bool.false_ne_true h2
  | succ f ih =>
    intro Q y h q h0 hs hP
    have h1 : q 1 ∈ N.getD y [] := by
      have := hs 0
      rw [h0] at this
      exact this
    rw [qdead] at h
    have h2 : (P.testBit (q 1) || (!Q.testBit (q 1) && qdead N P f (Q ||| 2 ^ q 1) (q 1))) = true :=
      List.all_eq_true.mp h (q 1) h1
    rw [hP 1, Bool.false_or, Bool.and_eq_true] at h2
    exact ih _ _ h2.2 (fun i => q (i + 1)) rfl (fun i => hs (i + 1)) (fun j => hP (j + 1))

def refute (N : List (List ℕ)) (b : ℕ) (e : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, P, _ => qdead N P N.length (2 ^ b) b
  | k + 1, P, x => (e && qdead N P N.length (2 ^ b) b) ||
      (N.getD x []).all fun u => u == b ||
        (bif P.testBit u then qdead N P N.length (2 ^ b) b else refute N b e k (P ||| 2 ^ u) u)

theorem refute_sound (N : List (List ℕ)) (b : ℕ) (e : Bool) : ∀ (k P x : ℕ), refute N b e k P x = true →
    ∀ p q : ℕ → ℕ, p 0 = x → (∀ i, p (i + 1) ∈ N.getD (p i) []) → q 0 = b →
      (∀ i, q (i + 1) ∈ N.getD (q i) []) → (∀ i j, p i ≠ q j) → (∀ j, P.testBit (q j) = false) → False := by
  intro k
  induction k with
  | zero =>
    intro P x h p q hp0 hps hq0 hqs hav hP
    rw [refute] at h
    exact qdead_sound N P _ _ _ h q hq0 hqs hP
  | succ k ih =>
    intro P x h p q hp0 hps hq0 hqs hav hP
    rw [refute, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Bool.and_eq_true] at h
      exact qdead_sound N P _ _ _ h.2 q hq0 hqs hP
    · have h1 : p 1 ∈ N.getD x [] := by
        have := hps 0
        rw [hp0] at this
        exact this
      have h2 : (p 1 == b || (bif P.testBit (p 1) then qdead N P N.length (2 ^ b) b
          else refute N b e k (P ||| 2 ^ p 1) (p 1))) = true := List.all_eq_true.mp h (p 1) h1
      rw [Bool.or_eq_true] at h2
      rcases h2 with h2 | h2
      · have h3 : p 1 = b := by simpa using h2
        exact hav 1 0 (h3.trans hq0.symm)
      · cases hc : P.testBit (p 1) with
        | true =>
          rw [hc, Bool.cond_true] at h2
          exact qdead_sound N P _ _ _ h2 q hq0 hqs hP
        | false =>
          rw [hc, Bool.cond_false] at h2
          refine ih _ _ h2 (fun i => p (i + 1)) q rfl (fun i => hps (i + 1)) hq0 hqs (fun i j => hav (i + 1) j) ?_
          intro j
          rw [Nat.testBit_or, hP j, Bool.false_or, Nat.testBit_two_pow]
          simpa using hav 1 j

theorem main (N : List (List ℕ)) (a b : ℕ) (e : Bool) (k : ℕ) (h : refute N b e k (2 ^ a) a = true) :
    ¬ (∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  rintro ⟨p, q, hp0, hq0, hs, hav⟩
  refine refute_sound N b e k _ a h p q hp0 (fun i => (hs i).1) hq0 (fun i => (hs i).2) hav ?_
  intro j
  rw [Nat.testBit_two_pow]
  have h1 := hav 0 j
  rw [hp0] at h1
  simpa using h1

end PEqualNP.Outside.L_lib_28096_aux

theorem PEqualNP.Outside.L_lib_28096 : (let N : List (List ℕ) := [[1, 7, 12, 17], [3, 7, 8], [3, 5], [4, 8, 9], [5, 9, 10], [6, 10, 11], [0, 11], [8, 12, 13], [9, 13, 14], [10, 14, 15], [11, 15, 16], [0, 16], [13, 17, 18], [14, 18, 19], [15, 19, 20], [16, 20, 21], [0, 21], [2, 18], [2, 19], [2, 20], [2, 21], [0, 2]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  dsimp only
  exact PEqualNP.Outside.L_lib_28096_aux.main _ 0 2 false 22 (by decide +kernel)
