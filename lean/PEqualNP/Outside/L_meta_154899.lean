import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154899_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154899_aux

theorem PEqualNP.Outside.L_meta_154899 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258967641295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154899_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154899_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
