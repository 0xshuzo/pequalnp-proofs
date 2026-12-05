import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156762 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (579988861913696460 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
