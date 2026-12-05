import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154140_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [5, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_154140_aux

theorem PEqualNP.Outside.L_meta_154140 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709551479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_154140_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154140_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
