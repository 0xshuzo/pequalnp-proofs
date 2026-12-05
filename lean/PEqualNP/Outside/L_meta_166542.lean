import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166542 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757382013275078656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩, ?_, by decide, ?_⟩
  · intro gt hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
