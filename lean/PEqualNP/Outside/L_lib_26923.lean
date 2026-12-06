import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26923

private def hasPath (N : List (List ℕ)) (allowed : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, v => allowed v
  | k + 1, v => allowed v && (N.getD v []).any (hasPath N allowed k)

private theorem hasPath_of_walk {N : List (List ℕ)} {allowed : ℕ → Bool} {w : ℕ → ℕ}
    (step : ∀ i, w (i + 1) ∈ N.getD (w i) []) (ok : ∀ i, allowed (w i) = true)
    (k : ℕ) : ∀ i, hasPath N allowed k (w i) = true := by
  induction k with
  | zero => exact ok
  | succ k ih =>
    intro i
    simp only [hasPath, ok, Bool.true_and, List.any_eq_true]
    exact ⟨w (i + 1), step i, ih (i + 1)⟩

end PEqualNP.Outside.L_lib_26923

open PEqualNP.Outside.L_lib_26923 in
theorem PEqualNP.Outside.L_lib_26923 : (let N : List (List ℕ) := [[1, 2, 4], [0, 2, 6, 7], [0, 1, 3], [0, 1, 5, 6], [1, 2], [0, 1, 6, 7], [0, 2], [2, 6]]
¬ (∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  have cert : ∀ a b c d e f g h : Bool,
      let colors := [a, b, c, d, e, f, g, h]
      ¬ (hasPath N (fun v => colors.getD v false) 8 3 = true ∧
         hasPath N (fun v => !(colors.getD v false)) 8 7 = true) := by
    dsimp only [N]
    decide +kernel
  rintro ⟨p, q, hp, hq, step, disjoint⟩
  have bound {v w : ℕ} (hw : w ∈ N.getD v []) : v < 8 := by
    by_contra hn
    have hv : N.length ≤ v := Nat.le_of_not_gt hn
    rw [List.getD_eq_default _ _ hv] at hw
    exact List.not_mem_nil hw
  classical
  let color (v : ℕ) := decide (∃ i, p i = v)
  let colors := (List.range 8).map color
  have lookup {v : ℕ} (hv : v < 8) : colors.getD v false = color v := by
    have hlen : v < colors.length := by simpa [colors] using hv
    rw [List.getD_eq_getElem _ _ hlen]
    simp [colors]
  have pc (i : ℕ) : colors.getD (p i) false = true := by
    have hit : ∃ j, p j = p i := ⟨i, rfl⟩
    rw [lookup (bound (step i).1)]
    simp [color, hit]
  have qc (i : ℕ) : (!(colors.getD (q i) false)) = true := by
    have miss : ¬ ∃ j, p j = q i := fun ⟨j, hj⟩ => disjoint j i hj
    rw [lookup (bound (step i).2)]
    simp [color, miss]
  have pp := hasPath_of_walk (allowed := fun v => colors.getD v false)
    (fun i => (step i).1) pc 8 0
  have qq := hasPath_of_walk (allowed := fun v => !(colors.getD v false))
    (fun i => (step i).2) qc 8 0
  rw [hp] at pp
  rw [hq] at qq
  exact cert (color 0) (color 1) (color 2) (color 3) (color 4) (color 5)
    (color 6) (color 7) ⟨pp, qq⟩
