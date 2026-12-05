import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170271_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_170271_aux

theorem PEqualNP.Outside.L_meta_170271 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (38281183809276040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_170271_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170271_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
