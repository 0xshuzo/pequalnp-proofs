import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166391_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166391_aux

theorem PEqualNP.Outside.L_meta_166391 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3038287259030790176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_166391_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166391_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
