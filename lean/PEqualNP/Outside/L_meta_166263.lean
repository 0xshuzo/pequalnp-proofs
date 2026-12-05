import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166263_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [1]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166263_aux

theorem PEqualNP.Outside.L_meta_166263 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5859464591549988864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_166263_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166263_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
