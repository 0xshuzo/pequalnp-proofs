import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166294 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (4611756390405423296 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.and, [11, 9]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
