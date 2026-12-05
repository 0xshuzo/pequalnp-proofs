import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155564_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [8, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155564_aux

theorem PEqualNP.Outside.L_meta_155564 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389322082371567360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155564_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155564_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
