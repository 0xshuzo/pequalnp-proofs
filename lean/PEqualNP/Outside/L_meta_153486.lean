import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153486

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [5, 2]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153486

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153486 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196766167431927280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153486.witness, PEqualNP.Outside.L_meta_153486.basis, by decide, by decide +kernel⟩
