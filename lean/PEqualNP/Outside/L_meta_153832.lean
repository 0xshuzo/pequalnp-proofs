import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153832

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153832

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153832 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072850570444 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_153832.witness, PEqualNP.Outside.L_meta_153832.basis, by decide, by decide +kernel⟩
