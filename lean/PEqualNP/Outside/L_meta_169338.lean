import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169338_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169338_aux

theorem PEqualNP.Outside.L_meta_169338 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229858728385533439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169338_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169338_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
