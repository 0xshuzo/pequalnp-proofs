import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163941_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_163941_aux

theorem PEqualNP.Outside.L_meta_163941 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361377443728851148 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_163941_aux.witness,
   by simp [PEqualNP.Outside.L_meta_163941_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
