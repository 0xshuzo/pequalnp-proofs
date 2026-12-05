import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150844_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [5, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_150844_aux

theorem PEqualNP.Outside.L_meta_150844 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709547568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_150844_aux.witness,
   by simp [PEqualNP.Outside.L_meta_150844_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
