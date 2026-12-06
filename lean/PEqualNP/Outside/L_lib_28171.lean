import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28171

def avoids (N : List (List ℕ)) (seen : List ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x ∉ seen)
  | n + 1, x => decide (x ∉ seen) && (N.getD x []).any (avoids N seen n)

theorem avoids_walk {N : List (List ℕ)} {q : ℕ → ℕ} {seen : List ℕ}
    (step : ∀ j, q (j + 1) ∈ N.getD (q j) [])
    (free : ∀ j, q j ∉ seen) (n j : ℕ) : avoids N seen n (q j) = true := by
  induction n generalizing j with
  | zero => simp [avoids, free]
  | succ n ih =>
    apply Bool.and_eq_true_iff.mpr
    exact ⟨decide_eq_true (free j), List.any_eq_true.mpr ⟨_, step j, ih (j + 1)⟩⟩

def pairTest (N : List (List ℕ)) (b depth : ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, seen, x => avoids N (x :: seen) depth b
  | n + 1, seen, x =>
    if x ∈ seen then avoids N seen depth b
    else (N.getD x []).any (pairTest N b depth n (x :: seen))

theorem pair_walk {N : List (List ℕ)} {p q : ℕ → ℕ}
    (sp : ∀ i, p (i + 1) ∈ N.getD (p i) [])
    (sq : ∀ j, q (j + 1) ∈ N.getD (q j) [])
    (sep : ∀ i j, p i ≠ q j) (depth n i : ℕ) (seen : List ℕ)
    (free : ∀ j, q j ∉ seen) : pairTest N (q 0) depth n seen (p i) = true := by
  induction n generalizing i seen with
  | zero =>
    apply avoids_walk sq
    intro j
    simp [Ne.symm (sep i j), free j]
  | succ n ih =>
    simp only [pairTest]
    split
    · exact avoids_walk sq free depth 0
    · apply List.any_eq_true.mpr
      refine ⟨_, sp i, ih (i + 1) _ ?_⟩
      intro j
      simp [Ne.symm (sep i j), free j]

end PEqualNP.Outside.L_lib_28171

open PEqualNP.Outside.L_lib_28171

theorem PEqualNP.Outside.L_lib_28171 : (let N : List (List ℕ) := [[3, 8], [2, 9], [0, 5], [4, 7], [1, 9], [6, 10], [0, 7], [8, 12], [4, 9], [5, 14], [11, 15], [6, 12], [13, 17], [8, 14], [10, 19], [13, 16], [11, 17], [15, 18], [13, 19], [10, 15]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N ⟨p, q, hp, hq, step, sep⟩
  have h := pair_walk (N := N) (fun i => (step i).1) (fun j => (step j).2)
    sep 20 20 0 [] (by simp)
  rw [hp, hq] at h
  have noPair : pairTest N 1 20 20 [] 0 = false := by decide +kernel
  simp [noPair] at h
