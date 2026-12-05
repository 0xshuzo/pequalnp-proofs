import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152820_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_152820_aux

theorem PEqualNP.Outside.L_meta_152820 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996785873556690261 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_152820_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152820_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
