import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166690_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_166690_aux

theorem PEqualNP.Outside.L_meta_166690 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641000102064128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_166690_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166690_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
