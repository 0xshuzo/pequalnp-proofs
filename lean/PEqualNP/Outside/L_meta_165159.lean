import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165159_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_165159_aux

theorem PEqualNP.Outside.L_meta_165159 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (33589491825857911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_165159_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165159_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
