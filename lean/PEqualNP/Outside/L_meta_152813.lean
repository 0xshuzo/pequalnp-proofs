import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152813_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152813_aux

theorem PEqualNP.Outside.L_meta_152813 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72057593182289919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152813_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152813_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
