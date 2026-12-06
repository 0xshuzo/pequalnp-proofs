import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28086

private def blocked (N : List (List ℕ)) (seen : List ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x ∈ seen)
  | k + 1, x => decide (x ∈ seen) || (N.getD x []).all (blocked N seen k)

private theorem blocked_false (N : List (List ℕ)) (seen : List ℕ) (q : ℕ → ℕ)
    (step : ∀ i, q (i+1) ∈ N.getD (q i) [])
    (avoid : ∀ i, q i ∉ seen) (k i : ℕ) : blocked N seen k (q i) = false := by
  induction k generalizing i with
  | zero => simp [blocked, avoid]
  | succ k ih =>
    apply Bool.eq_false_iff.mpr
    intro h
    have ha : (N.getD (q i) []).all (blocked N seen k) = true := by
      simpa [blocked, avoid] using h
    have := List.all_eq_true.mp ha _ (step i)
    simp [ih] at this

private def closed (N : List (List ℕ)) : ℕ → List ℕ → ℕ → Bool
  | 0, seen, x => decide (x = 1) || blocked N (x :: seen) 8 1
  | k + 1, seen, x =>
    decide (x = 1) || blocked N (x :: seen) 8 1 ||
      (N.getD x []).all (closed N k (x :: seen))

private theorem closed_false (N : List (List ℕ)) (p q : ℕ → ℕ)
    (start : q 0 = 1) (sp : ∀ i, p (i+1) ∈ N.getD (p i) [])
    (sq : ∀ i, q (i+1) ∈ N.getD (q i) []) (sep : ∀ i j, p i ≠ q j)
    (k i : ℕ) (seen : List ℕ) (avoid : ∀ j, q j ∉ seen) :
    closed N k seen (p i) = false := by
  induction k generalizing i seen
  all_goals
    have ne : p i ≠ 1 := start ▸ sep i 0
    have more : ∀ j, q j ∉ p i :: seen := fun j => by
      simp [Ne.symm (sep i j), avoid j]
    have hb := blocked_false N _ q sq more 8 0
    rw [start] at hb
  case zero => simp [closed, ne, hb]
  case succ k ih =>
    apply Bool.eq_false_iff.mpr
    intro h
    have ha : (N.getD (p i) []).all (closed N k (p i :: seen)) = true := by
      simpa [closed, ne, hb] using h
    have ht := List.all_eq_true.mp ha _ (sp i)
    have he := ih (i+1) (p i :: seen) more
    rw [he] at ht
    contradiction

end PEqualNP.Outside.L_lib_28086

theorem PEqualNP.Outside.L_lib_28086 : (let N : List (List ℕ) := [[2, 6, 14], [2, 4], [3, 6, 7], [4, 7, 8], [5, 8, 9], [0, 9], [7, 10, 11], [8, 11, 12], [9, 12, 13], [0, 13], [11, 14, 15], [12, 15, 16], [13, 16, 17], [0, 17], [1, 15], [1, 16], [1, 17], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N ⟨p, q, hp, hq, step, sep⟩
  have h := PEqualNP.Outside.L_lib_28086.closed_false N p q hq
    (fun i => (step i).1) (fun i => (step i).2) sep 8 0 [] (by simp)
  rw [hp] at h
  have cert : PEqualNP.Outside.L_lib_28086.closed N 8 [] 0 = true := by decide +kernel
  simp [cert] at h
