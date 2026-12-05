import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156004_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156004_aux

theorem PEqualNP.Outside.L_meta_156004 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6845471437881344000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_156004_aux.witness,
   by simp [PEqualNP.Outside.L_meta_156004_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
