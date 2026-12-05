import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154848 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4035005359503441920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 3]⟩,
    ⟨.not, [8]⟩, ⟨.and, [9, 5]⟩], 10⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
