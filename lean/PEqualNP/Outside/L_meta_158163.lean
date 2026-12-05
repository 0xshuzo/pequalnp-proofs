import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158163 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (281472963510271 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [4]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
