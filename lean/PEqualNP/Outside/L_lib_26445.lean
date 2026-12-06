import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26445 : (let N : List (List ℕ) := [[2, 7, 8], [2, 3, 4, 5, 6], [3, 7], [4, 8], [5, 9], [6, 10], [0, 11], [1, 8], [1, 9], [1, 10], [1, 11], [0, 1]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  let f : ℕ → ℕ := fun x => if x = 0 then 8 else if x = 8 then 9 else if x = 9 then 10 else if x = 10 then 11 else 0
  let g : ℕ → ℕ := fun x => if x = 1 then 2 else if x = 2 then 7 else 1

  have hp : ∀ i : ℕ, f^[i] 0 ∈ [0, 8, 9, 10, 11] := by
    intro i
    induction i with
    | zero =>
      simp_all only [Function.iterate_zero, id_eq, List.mem_cons, OfNat.zero_ne_ofNat, List.not_mem_nil, or_self, or_false, f]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      clear * - ih
      aesop

  have hq : ∀ i : ℕ, g^[i] 1 ∈ [1, 2, 7] := by
    intro i
    induction i with
    | zero =>
      simp_all only [List.mem_cons, List.not_mem_nil, or_false, Function.iterate_zero, id_eq, OfNat.one_ne_ofNat, or_self, f,
      g]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      clear * - ih
      simp_all only [List.mem_cons, List.not_mem_nil, or_false, ite_eq_left_iff, g]
      (ring_nf at *)
      (grind only [Function.iterate_succ])

  have hfN : ∀ x ∈ [0, 8, 9, 10, 11], f x ∈ ([[2, 7, 8], [2, 3, 4, 5, 6], [3, 7], [4, 8], [5, 9], [6, 10], [0, 11], [1, 8], [1, 9], [1, 10], [1, 11], [0, 1]] : List (List ℕ)).getD x [] := by
    clear * -
    aesop

  have hgN : ∀ x ∈ [1, 2, 7], g x ∈ ([[2, 7, 8], [2, 3, 4, 5, 6], [3, 7], [4, 8], [5, 9], [6, 10], [0, 11], [1, 8], [1, 9], [1, 10], [1, 11], [0, 1]] : List (List ℕ)).getD x [] := by
    clear * -
    aesop

  have hd : ∀ x ∈ [0, 8, 9, 10, 11], ∀ y ∈ [1, 2, 7], x ≠ y := by
    clear * -
    intro x a y a_1
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, ne_eq]
    (omega)
  refine ⟨fun i => f^[i] 0, fun i => g^[i] 1, ?_, ?_, ?_, ?_⟩
  ·
    show f^[0] 0 = 0
    clear * -
    simp_all only [Function.iterate_zero, id_eq, f]
  ·
    show g^[0] 1 = 1
    clear * -
    simp_all only [Function.iterate_zero, id_eq, g]
  · intro i
    show f^[i+1] 0 ∈ _ ∧ g^[i+1] 1 ∈ _
    have h1 := hfN _ (hp i)
    have h2 := hgN _ (hq i)

    have e1 : f^[i+1] 0 = f (f^[i] 0) := by
      clear * -
      exact Function.iterate_succ_apply' f i 0
    have e2 : g^[i+1] 1 = g (g^[i] 1) := by
      clear * -
      exact Function.iterate_succ_apply' g i 1
    rw [e1, e2]
    exact ⟨h1, h2⟩
  · intro i j
    exact hd _ (hp i) _ (hq j)
