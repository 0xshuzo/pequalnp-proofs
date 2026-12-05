import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165180_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_165180_aux

theorem PEqualNP.Outside.L_meta_165180 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209345495200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_165180_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165180_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
