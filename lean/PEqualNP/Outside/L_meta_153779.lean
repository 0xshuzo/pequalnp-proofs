import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153779

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153779

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153779 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420003541551722400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153779.witness, PEqualNP.Outside.L_meta_153779.basis, by decide, by decide +kernel⟩
