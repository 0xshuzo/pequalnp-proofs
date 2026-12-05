import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153154 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (23925733803229268 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
