import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154938_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [5, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154938_aux

theorem PEqualNP.Outside.L_meta_154938 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709550840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154938_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154938_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
