import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149095 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (84215040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
