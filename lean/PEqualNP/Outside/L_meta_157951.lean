import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157951

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [0]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_157951

theorem PEqualNP.Outside.L_meta_157951 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124988953141466416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_157951.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157951.witness]
