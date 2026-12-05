import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170224_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [5]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [3, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_170224_aux

theorem PEqualNP.Outside.L_meta_170224 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080880405642514176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_170224_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170224_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
