import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155642_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [5, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155642_aux

theorem PEqualNP.Outside.L_meta_155642 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069448794112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155642_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155642_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
