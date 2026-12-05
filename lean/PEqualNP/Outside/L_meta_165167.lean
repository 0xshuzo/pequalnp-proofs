import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165167_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [1]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_165167_aux

theorem PEqualNP.Outside.L_meta_165167 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13310538819489532040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_165167_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165167_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
