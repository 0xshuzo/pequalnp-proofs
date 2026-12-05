import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166931 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (3978718335620612096 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 5]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
