import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152350_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [2, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_152350_aux

theorem PEqualNP.Outside.L_meta_152350 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641480866758656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_152350_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152350_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
