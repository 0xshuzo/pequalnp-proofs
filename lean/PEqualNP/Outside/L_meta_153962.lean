import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153962_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [1, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_153962_aux

theorem PEqualNP.Outside.L_meta_153962 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258887161856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_153962_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153962_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
