import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25027

-- With one colour k unused, three steps along a proper colouring return to the first colour.
theorem fin3 : ∀ (k a b d : Fin 3), a ≠ k → b ≠ k → d ≠ k → b ≠ a → d ≠ b → d = a := by decide

-- A walk that avoids k and changes colour at every step has the same colour at all even positions.
theorem two_step (k : Fin 3) (f : ℕ → Fin 3) (hk : ∀ i, f i ≠ k) (hs : ∀ i, f (i + 1) ≠ f i) :
    ∀ m, f (2 * m) = f 0 := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    have h2 : f (2 * m + 2) = f (2 * m) :=
      fin3 k (f (2 * m)) (f (2 * m + 1)) (f (2 * m + 2)) (hk _) (hk _) (hk _) (hs _) (hs _)
    have e : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [e, h2, ih]

end PEqualNP.Outside.L_lib_25027

theorem PEqualNP.Outside.L_lib_25027 : ∀ (j : ℕ) (c : Fin (2 * j + 1) → Fin 3),
  (∀ u v : Fin (2 * j + 1), (u.val + 1) % (2 * j + 1) = v.val → c u ≠ c v) →
  ∀ k : Fin 3, ∃ v, c v = k := by
  intro j c h k
  by_contra hk
  have hk' : ∀ v, c v ≠ k := fun v e => hk ⟨v, e⟩
  have hpos : 0 < 2 * j + 1 := by omega
  have hs : ∀ i : ℕ, c ⟨(i + 1) % (2 * j + 1), Nat.mod_lt _ hpos⟩ ≠
      c ⟨i % (2 * j + 1), Nat.mod_lt _ hpos⟩ := by
    intro i e
    exact h ⟨i % (2 * j + 1), Nat.mod_lt _ hpos⟩ ⟨(i + 1) % (2 * j + 1), Nat.mod_lt _ hpos⟩
      (Nat.mod_add_mod i (2 * j + 1) 1) e.symm
  have he : c ⟨2 * j % (2 * j + 1), Nat.mod_lt _ hpos⟩ = c ⟨0 % (2 * j + 1), Nat.mod_lt _ hpos⟩ :=
    PEqualNP.Outside.L_lib_25027.two_step k (fun i => c ⟨i % (2 * j + 1), Nat.mod_lt _ hpos⟩)
      (fun i => hk' _) hs j
  have h0 : c ⟨(2 * j + 1) % (2 * j + 1), Nat.mod_lt _ hpos⟩ =
      c ⟨0 % (2 * j + 1), Nat.mod_lt _ hpos⟩ := congrArg c (Fin.ext (by simp))
  exact hs (2 * j) (h0.trans he.symm)
