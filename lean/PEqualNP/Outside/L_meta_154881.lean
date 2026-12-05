import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154881_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154881_aux

theorem PEqualNP.Outside.L_meta_154881 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445883091680493567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154881_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154881_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
