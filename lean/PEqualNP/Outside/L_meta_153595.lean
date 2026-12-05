import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153595_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [4, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153595_aux

theorem PEqualNP.Outside.L_meta_153595 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444492277938126848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_153595_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153595_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
