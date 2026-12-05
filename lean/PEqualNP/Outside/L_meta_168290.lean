import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168290 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (17361607263133941952 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [7, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
