import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167806_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [1, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_167806_aux

theorem PEqualNP.Outside.L_meta_167806 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207353456829844684 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_167806_aux.witness,
   by simp [PEqualNP.Outside.L_meta_167806_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
