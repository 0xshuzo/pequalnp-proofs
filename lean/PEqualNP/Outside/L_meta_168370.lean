import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168370_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [8, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_168370_aux

theorem PEqualNP.Outside.L_meta_168370 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16861477008633233408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_168370_aux.witness,
   by simp [PEqualNP.Outside.L_meta_168370_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
