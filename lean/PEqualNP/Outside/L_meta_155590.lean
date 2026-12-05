import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155590_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.not, [2]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155590_aux

theorem PEqualNP.Outside.L_meta_155590 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073675341823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155590_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155590_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
