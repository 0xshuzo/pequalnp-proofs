import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153244

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [10, 0]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153244

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153244 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446654665375328938 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153244.witness, PEqualNP.Outside.L_meta_153244.basis, by decide, by decide +kernel⟩
