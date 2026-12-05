import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170129 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (1248923528725921791 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
