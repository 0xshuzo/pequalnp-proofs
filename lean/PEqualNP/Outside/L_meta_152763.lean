import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152763_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [4, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152763_aux

theorem PEqualNP.Outside.L_meta_152763 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650250148948667 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152763_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152763_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
