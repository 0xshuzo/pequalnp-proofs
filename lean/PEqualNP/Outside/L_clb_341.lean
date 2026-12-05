import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_341 :
  ∀ m : Fin 3, (1 : ℤ) - (m.val : ℤ) + ((m.val.choose 2 : ℕ) : ℤ) = if m.val = 0 then 1 else 0 := by
  decide +kernel
