import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155274_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [0, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_155274_aux

theorem PEqualNP.Outside.L_meta_155274 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709289471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_155274_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155274_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
