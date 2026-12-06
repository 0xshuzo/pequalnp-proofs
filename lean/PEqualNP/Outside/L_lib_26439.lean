import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26439 : (let N : List (List ℕ) := [[1, 4], [0, 4, 5, 6, 7], [1, 9], [0, 5], [2, 5], [0, 8], [3, 5], [5, 10], [1, 2], [1, 3], [4, 6]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  let a : ℕ → Fin 2 := Nat.rec 0 (fun _ k => k + 1)
  let b : ℕ → Fin 5 := Nat.rec 0 (fun _ k => k + 1)
  let v (k : Fin 5) : ℕ := [2, 9, 3, 5, 8].getD k.val 2
  have ha : ∀ k : Fin 2, (k + 1).val ∈ N.getD k.val [] := by decide +kernel
  have hb : ∀ k : Fin 5, v (k + 1) ∈ N.getD (v k) [] := by decide +kernel
  have hd : ∀ k : Fin 2, ∀ l : Fin 5, k.val ≠ v l := by decide +kernel
  exact ⟨fun i => (a i).val, fun i => v (b i), rfl, rfl,
    fun i => ⟨ha (a i), hb (b i)⟩, fun i j => hd (a i) (b j)⟩
