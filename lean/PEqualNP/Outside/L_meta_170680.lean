import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170680_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_170680_aux

theorem PEqualNP.Outside.L_meta_170680 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17524617979490464755 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_170680_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170680_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
