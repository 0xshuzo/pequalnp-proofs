import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24732 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (h : Fin n),
  (∃ col : Fin n → Fin 3, ∀ u v, adj u v = true → col u ≠ col v) →
  ∃ s : Fin n → Bool,
    (∀ u v, adj h u = true → adj h v = true → adj u v = true → s u ≠ s v) ∧
    (∀ u v x y, adj h u = true → adj h v = true → adj x y = true →
       adj x u = true → adj y u = true → adj x v = true → adj y v = true → s u = s v) := by
  intro n adj h coloring
  obtain ⟨col, proper⟩ := coloring
  have apart : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      decide (b = a + 1) ≠ decide (c = a + 1) := by decide +kernel
  have together : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      a ≠ d → b ≠ d → c = d := by decide +kernel
  refine ⟨fun v => decide (col v = col h + 1), ?_, ?_⟩
  · intro u v hu hv huv
    exact apart (col h) (col u) (col v) (proper h u hu) (proper h v hv) (proper u v huv)
  · intro u v x y _ _ hxy hxu hyu hxv hyv
    have huv : col u = col v :=
      together (col x) (col y) (col u) (col v) (proper x y hxy) (proper x u hxu)
        (proper y u hyu) (proper x v hxv) (proper y v hyv)
    exact congrArg (fun c : Fin 3 => decide (c = col h + 1)) huv
