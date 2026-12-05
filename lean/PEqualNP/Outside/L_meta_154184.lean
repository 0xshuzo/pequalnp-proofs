import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154184

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [4, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_154184

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154184 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574445312302907392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_154184.witness, PEqualNP.Outside.L_meta_154184.basis, by decide, by decide +kernel⟩
