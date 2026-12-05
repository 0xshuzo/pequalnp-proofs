import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170262_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_170262_aux

theorem PEqualNP.Outside.L_meta_170262 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170081276889096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_170262_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170262_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
