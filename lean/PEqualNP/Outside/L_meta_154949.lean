import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154949_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [5, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154949_aux

theorem PEqualNP.Outside.L_meta_154949 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818404336402432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154949_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154949_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
