import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167218 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (16927589405336584384 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
