import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168558 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (18229688164664794316 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
