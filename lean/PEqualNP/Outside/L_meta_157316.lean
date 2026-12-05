import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157316 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (17216961135462117088 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.and, [11, 6]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
