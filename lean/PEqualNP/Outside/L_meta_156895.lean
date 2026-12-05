import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156895 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (18374966855136755712 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [9, 3]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
