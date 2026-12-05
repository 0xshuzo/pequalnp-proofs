import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165426_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_165426_aux

theorem PEqualNP.Outside.L_meta_165426 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413248040321744008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_165426_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165426_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
