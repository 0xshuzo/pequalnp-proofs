import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153565_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153565_aux

theorem PEqualNP.Outside.L_meta_153565 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073693757455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_153565_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153565_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
