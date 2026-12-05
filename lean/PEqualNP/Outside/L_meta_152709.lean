import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152709 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (14758242992134229775 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
