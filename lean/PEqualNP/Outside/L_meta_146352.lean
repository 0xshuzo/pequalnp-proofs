import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146352 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11719107999768412288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩, ?_, by decide, ?_⟩
  · intro gt hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
