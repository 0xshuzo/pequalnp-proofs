import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154016

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_154016

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154016 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818335615811498 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_154016.witness, PEqualNP.Outside.L_meta_154016.basis, by decide, by decide +kernel⟩
