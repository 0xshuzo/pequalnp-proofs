import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26552

def wk (f : List ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n + 1 => f.getD (wk f a n) 0

theorem lgd : ∀ (c : List ℕ) (v : ℕ), c.getD v 0 ≠ 0 → v < c.length
  | [], v, h => by simp at h
  | _ :: _, 0, _ => by simp
  | _ :: c, v + 1, h => by
    have := lgd c v (by simpa using h)
    simp; omega

theorem w2 (N : List (List ℕ)) (f c : List ℕ) (a b : ℕ)
    (h : ∀ v, v < c.length → c.getD v 0 ≠ 0 →
      c.getD (f.getD v 0) 0 = c.getD v 0 ∧ f.getD v 0 ∈ N.getD v [])
    (ha : c.getD a 0 = 1) (hb : c.getD b 0 = 2) :
    ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have H : ∀ x k, c.getD x 0 = k → k ≠ 0 → ∀ n, c.getD (wk f x n) 0 = k := by
    intro x k hx hk n
    induction n with
    | zero => exact hx
    | succ n ih =>
      have hn : c.getD (wk f x n) 0 ≠ 0 := by rw [ih]; exact hk
      have e := (h (wk f x n) (lgd c _ hn) hn).1
      show c.getD (f.getD (wk f x n) 0) 0 = k
      rw [e, ih]
  have S : ∀ x i, c.getD x 0 ≠ 0 → wk f x (i + 1) ∈ N.getD (wk f x i) [] := by
    intro x i hx
    have hn : c.getD (wk f x i) 0 ≠ 0 := by rw [H x _ rfl hx i]; exact hx
    exact (h (wk f x i) (lgd c _ hn) hn).2
  refine ⟨wk f a, wk f b, rfl, rfl, fun i => ⟨S a i (by omega), S b i (by omega)⟩, fun i j e => ?_⟩
  have h1 := H a 1 ha (by omega) i
  have h2 := H b 2 hb (by omega) j
  rw [e] at h1
  omega

end PEqualNP.Outside.L_lib_26552

theorem PEqualNP.Outside.L_lib_26552 :
    let N : List (List ℕ) := [[1, 3], [2, 4], [3, 5], [4, 6], [5, 7], [6, 8], [7, 9], [8, 10], [0, 9], [1, 10], [0, 2]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  PEqualNP.Outside.L_lib_26552.w2 _ [3, 2, 5, 6, 5, 8, 7, 10, 9, 1, 0] [1, 2, 2, 1, 2, 2, 1, 1, 2, 2, 1] 0 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
