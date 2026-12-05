import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171072_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [6, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_171072_aux

theorem PEqualNP.Outside.L_meta_171072 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700009359098834080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_171072_aux.witness,
   by simp [PEqualNP.Outside.L_meta_171072_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
