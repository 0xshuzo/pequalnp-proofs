import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149848_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [6, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_149848_aux

theorem PEqualNP.Outside.L_meta_149848 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207409746957631487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_149848_aux.witness,
   by simp [PEqualNP.Outside.L_meta_149848_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
