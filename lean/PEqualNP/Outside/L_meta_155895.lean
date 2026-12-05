import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155895_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_155895_aux

theorem PEqualNP.Outside.L_meta_155895 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1412893916528640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_155895_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155895_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
