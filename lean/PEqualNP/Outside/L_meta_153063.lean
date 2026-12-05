import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153063 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (364515658255258975 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
