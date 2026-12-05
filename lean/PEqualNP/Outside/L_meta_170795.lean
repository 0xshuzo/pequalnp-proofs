import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170795_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_170795_aux

theorem PEqualNP.Outside.L_meta_170795 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958925835235520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_170795_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170795_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
