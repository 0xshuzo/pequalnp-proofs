import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166334 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (217073295072375555 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
