import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165923_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [0, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_165923_aux

theorem PEqualNP.Outside.L_meta_165923 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382473034414 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_165923_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165923_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
