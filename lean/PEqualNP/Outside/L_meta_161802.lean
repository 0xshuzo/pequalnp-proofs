import PEqualNP.Defs

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_161802 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361394155446603775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [4, 2]⟩,
    ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩], 10⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
