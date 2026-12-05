import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168793

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨.not, [2]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_168793

theorem PEqualNP.Outside.L_meta_168793 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3476550485303832639 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨L_meta_168793.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, L_meta_168793.witness]
