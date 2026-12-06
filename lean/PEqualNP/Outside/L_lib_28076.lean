import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28076

def hits (N : List (List ℕ)) (seen : List ℕ) : ℕ → ℕ → Bool
  | 0, x => seen.contains x
  | n + 1, x => seen.contains x || (N.getD x []).all (hits N seen n)

theorem misses (N : List (List ℕ)) (seen : List ℕ) (q : ℕ → ℕ)
    (step : ∀ i, q (i + 1) ∈ N.getD (q i) [])
    (avoid : ∀ i, q i ∉ seen) (n i : ℕ) : hits N seen n (q i) = false := by
  induction n generalizing i with
  | zero => simpa [hits] using avoid i
  | succ n ih =>
    apply Bool.eq_false_iff.mpr
    intro h
    simp [hits, avoid i, List.all_eq_true] at h
    have bad := h _ (step i)
    simp [ih (i + 1)] at bad

def checkPaths (N : List (List ℕ)) : ℕ → ℕ → List ℕ → Bool
  | 0, x, seen => hits N (x :: seen) 8 1
  | n + 1, x, seen =>
    x == 1 || (if seen.contains x then hits N seen 8 1
      else (N.getD x []).all (fun y => checkPaths N n y (x :: seen)))

theorem unchecked (N : List (List ℕ)) (p q : ℕ → ℕ) (start : q 0 = 1)
    (step : ∀ i, p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])
    (apart : ∀ i j, p i ≠ q j) (n i : ℕ) (seen : List ℕ)
    (avoid : ∀ j, q j ∉ seen) : checkPaths N n (p i) seen = false := by
  have more (i : ℕ) (s : List ℕ) (hs : ∀ j, q j ∉ s) : ∀ j, q j ∉ p i :: s := by
    intro j
    simp [Ne.symm (apart i j), hs j]
  have hitFalse (s : List ℕ) (hs : ∀ j, q j ∉ s) : hits N s 8 1 = false := by
    rw [← start]
    exact misses N s q (fun j => (step j).2) hs 8 0
  induction n generalizing i seen with
  | zero => exact hitFalse _ (more i seen avoid)
  | succ n ih =>
    have ne : p i ≠ 1 := start ▸ apart i 0
    by_cases hx : p i ∈ seen
    · simp [checkPaths, ne, hx, hitFalse seen avoid]
    · apply Bool.eq_false_iff.mpr
      intro h
      simp [checkPaths, ne, hx, List.all_eq_true] at h
      have bad := h _ (step i).1
      rw [ih (i + 1) _ (more i seen avoid)] at bad
      contradiction

end PEqualNP.Outside.L_lib_28076

open PEqualNP.Outside.L_lib_28076

theorem PEqualNP.Outside.L_lib_28076 : (let N : List (List ℕ) := [[2, 6, 10], [2, 4], [3, 6], [4, 7, 8], [5, 8], [0, 9], [7, 10, 11], [8, 11], [9, 12, 13], [0, 13], [11, 14], [12, 15, 16], [13, 16], [0, 17], [1, 15], [1, 16], [1, 17], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N ⟨p, q, hp, hq, step, apart⟩
  have cert : checkPaths N 8 0 [] = true := by decide +kernel
  have bad := unchecked N p q hq step apart 8 0 [] (by simp)
  simp [hp, cert] at bad
