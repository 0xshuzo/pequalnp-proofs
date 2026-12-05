import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170275_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_170275_aux

theorem PEqualNP.Outside.L_meta_170275 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659354324802973615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_170275_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170275_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
