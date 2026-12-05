import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167344

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 4]⟩,
    ⟨.not, [8]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_167344

theorem PEqualNP.Outside.L_meta_167344 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297698905661571071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨L_meta_167344.witness, ?_, by decide, by decide +kernel⟩
  simp [MetaComplexity.FanInTwo, L_meta_167344.witness]
