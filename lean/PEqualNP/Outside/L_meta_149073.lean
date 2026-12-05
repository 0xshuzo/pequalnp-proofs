import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149073 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17577830820401446911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩, ?_, by decide, ?_⟩
  · intro gt hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
