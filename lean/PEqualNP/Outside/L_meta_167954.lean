import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167954

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_167954

theorem PEqualNP.Outside.L_meta_167954 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073435869103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_167954.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167954.witness]
