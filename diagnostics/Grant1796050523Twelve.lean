import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19524_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0,2]⟩,⟨.or, [5,7]⟩,⟨.and, [10,11]⟩,⟨.or, [0,3]⟩,⟨.and, [13,9]⟩,⟨.and, [1,6]⟩,⟨.or, [5,6]⟩,⟨.or, [16,8]⟩,⟨.and, [4,17]⟩,⟨.or, [12,14]⟩,⟨.or, [15,18]⟩,⟨.or, [19,20]⟩], 21⟩

theorem result : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (12063829 : ℕ).testBit (5 * u.val + v.val)) C := by
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_19524_aux

theorem PEqualNP.Outside.L_meta_19524 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (12063829 : ℕ).testBit (5 * u.val + v.val)) C := PEqualNP.Outside.L_meta_19524_aux.result
