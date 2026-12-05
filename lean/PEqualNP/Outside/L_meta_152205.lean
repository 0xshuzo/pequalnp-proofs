import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152205 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073625336575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [0, 9]⟩], 10⟩, ?_, by decide, ?_⟩
  · intro gt hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
