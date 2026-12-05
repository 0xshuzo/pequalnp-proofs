import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150079_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_150079_aux

theorem PEqualNP.Outside.L_meta_150079 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966857988876288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_150079_aux.witness,
   by simp [PEqualNP.Outside.L_meta_150079_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
