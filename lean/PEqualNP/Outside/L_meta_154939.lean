import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154939_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154939_aux

theorem PEqualNP.Outside.L_meta_154939 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746783780317167615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154939_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154939_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
