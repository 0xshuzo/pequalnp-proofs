import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170755_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_170755_aux

theorem PEqualNP.Outside.L_meta_170755 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12681872663858057215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_170755_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170755_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
