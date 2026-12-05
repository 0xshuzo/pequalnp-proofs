import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154217_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_154217_aux

theorem PEqualNP.Outside.L_meta_154217 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (288234774265331712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_154217_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154217_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
