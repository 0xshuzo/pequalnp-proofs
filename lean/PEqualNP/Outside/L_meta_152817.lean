import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152817_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [1, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152817_aux

theorem PEqualNP.Outside.L_meta_152817 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723554386869452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152817_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152817_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
