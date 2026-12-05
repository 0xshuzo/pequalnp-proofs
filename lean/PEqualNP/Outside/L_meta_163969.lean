import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163969_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_163969_aux

theorem PEqualNP.Outside.L_meta_163969 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073691922162 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_163969_aux.witness,
   by simp [PEqualNP.Outside.L_meta_163969_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
