import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152992

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [11, 0]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_152992

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152992 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072564226987 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_152992.witness, PEqualNP.Outside.L_meta_152992.basis, by decide, by decide +kernel⟩
