import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152816_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [3, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_152816_aux

theorem PEqualNP.Outside.L_meta_152816 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18376374255773679360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_152816_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152816_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
