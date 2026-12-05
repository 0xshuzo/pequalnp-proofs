import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156211_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156211_aux

theorem PEqualNP.Outside.L_meta_156211 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222189126487823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_156211_aux.witness,
   by simp [PEqualNP.Outside.L_meta_156211_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
