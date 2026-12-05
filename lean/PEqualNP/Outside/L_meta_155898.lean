import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155898_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_155898_aux

theorem PEqualNP.Outside.L_meta_155898 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674937296793305088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_155898_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155898_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
