import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169661_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_169661_aux

theorem PEqualNP.Outside.L_meta_169661 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153149002302398624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_169661_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169661_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
