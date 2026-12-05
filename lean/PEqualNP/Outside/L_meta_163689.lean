import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163689_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_163689_aux

theorem PEqualNP.Outside.L_meta_163689 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1225072922490590549 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_163689_aux.witness,
   by simp [PEqualNP.Outside.L_meta_163689_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
