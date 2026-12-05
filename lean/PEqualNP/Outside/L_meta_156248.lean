import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156248 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (14738254669352520840 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
