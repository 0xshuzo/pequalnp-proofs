import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171030_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_171030_aux

theorem PEqualNP.Outside.L_meta_171030 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743042900688655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_171030_aux.witness,
   by simp [PEqualNP.Outside.L_meta_171030_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
