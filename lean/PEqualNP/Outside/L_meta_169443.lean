import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169443 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (18422724875124246664 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.and, [12, 10]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
