import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165631_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [8, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_165631_aux

theorem PEqualNP.Outside.L_meta_165631 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17938118788780195839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_165631_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165631_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
