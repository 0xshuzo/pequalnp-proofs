import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165148_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_165148_aux

theorem PEqualNP.Outside.L_meta_165148 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297828695278225930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_165148_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165148_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
