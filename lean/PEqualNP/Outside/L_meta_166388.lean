import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166388_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166388_aux

theorem PEqualNP.Outside.L_meta_166388 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818331490388490 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_166388_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166388_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
