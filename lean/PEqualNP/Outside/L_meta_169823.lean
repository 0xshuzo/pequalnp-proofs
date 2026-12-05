import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169823_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_169823_aux

theorem PEqualNP.Outside.L_meta_169823 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (19791209299967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_169823_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169823_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
