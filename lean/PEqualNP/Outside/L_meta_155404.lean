import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155404_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_155404_aux

theorem PEqualNP.Outside.L_meta_155404 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996729800756546815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_155404_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155404_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
