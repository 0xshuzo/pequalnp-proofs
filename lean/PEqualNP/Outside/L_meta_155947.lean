import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155947_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_155947_aux

theorem PEqualNP.Outside.L_meta_155947 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258970000624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_155947_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155947_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
