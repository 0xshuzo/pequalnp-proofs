import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154162_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [9, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_154162_aux

theorem PEqualNP.Outside.L_meta_154162 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4899991162510639104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_154162_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154162_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
