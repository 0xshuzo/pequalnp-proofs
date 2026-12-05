import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25024 : ∀ j : ℕ, (Finset.univ.filter fun b : Fin (2 * j + 2) → Bool =>
    ∀ u v : Fin (2 * j + 2), (u.val + 1) % (2 * j + 2) = v.val → b u ≠ b v).card = 2 := by
  intro j
  let S := Finset.univ.filter fun b : Fin (2 * j + 2) → Bool =>
    ∀ u v : Fin (2 * j + 2), (u.val + 1) % (2 * j + 2) = v.val → b u ≠ b v
  have hbij : S.card = (Finset.univ : Finset Bool).card := by
    refine Finset.card_bij (fun (b : Fin (2 * j + 2) → Bool) _ => b ⟨0, by omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro b1 hb1 b2 hb2 heq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
      have hform : ∀ (b : Fin (2 * j + 2) → Bool),
          (∀ u v : Fin (2 * j + 2), (u.val + 1) % (2 * j + 2) = v.val → b u ≠ b v) →
          ∀ k (hk : k < 2 * j + 2), b ⟨k, hk⟩ = if k % 2 = 0 then b ⟨0, by omega⟩ else !(b ⟨0, by omega⟩) := by
        intro b hb k
        induction k with
        | zero => intro hk; simp
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          have hne := hb ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by dsimp; exact Nat.mod_eq_of_lt hk)
          rw [hprev] at hne
          by_cases hpar : k % 2 = 0
          · have hpar' : (k + 1) % 2 ≠ 0 := by omega
            simp only [hpar, ↓reduceIte] at hne
            simp only [hpar', ↓reduceIte]
            cases h0 : b ⟨0, by omega⟩ <;> cases h1 : b ⟨k + 1, hk⟩ <;> simp_all
          · have hpar' : (k + 1) % 2 = 0 := by omega
            simp only [hpar, ↓reduceIte] at hne
            simp only [hpar', ↓reduceIte]
            cases h0 : b ⟨0, by omega⟩ <;> cases h1 : b ⟨k + 1, hk⟩ <;> simp_all
      funext x
      have h1 := hform b1 hb1 x.val x.isLt
      have h2 := hform b2 hb2 x.val x.isLt
      rw [heq] at h1
      simpa using h1.trans h2.symm
    · intro c _
      let b : Fin (2 * j + 2) → Bool := fun x => if x.val % 2 = 0 then c else !c
      refine ⟨b, ?_, by simp [b]⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      intro u v huv
      have hmod : v.val % 2 ≠ u.val % 2 := by
        by_cases hlast : u.val + 1 < 2 * j + 2
        · rw [Nat.mod_eq_of_lt hlast] at huv; omega
        · have hu : u.val = 2 * j + 1 := by omega
          rw [hu, Nat.mod_self] at huv
          omega
      simp only [b]
      by_cases hpu : u.val % 2 = 0
      · have hpv : v.val % 2 ≠ 0 := by omega
        simp only [hpu, hpv, ↓reduceIte]
        cases c <;> decide
      · have hpv : v.val % 2 = 0 := by omega
        simp only [hpu, hpv, ↓reduceIte]
        cases c <;> decide
  simpa [S] using hbij
