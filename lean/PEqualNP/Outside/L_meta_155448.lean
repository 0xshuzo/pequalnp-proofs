import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155448_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_155448_aux

theorem PEqualNP.Outside.L_meta_155448 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17582044149027174399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_155448_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155448_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
