import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_19159.XorBorder
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def signed : Circuit := ⟨[⟨.and,[3,6]⟩,⟨.and,[4,7]⟩,⟨.and,[5,8]⟩,⟨.or,[0,12]⟩,⟨.or,[1,13]⟩,⟨.or,[10,14]⟩,⟨.or,[11,16]⟩,⟨.or,[15,17]⟩,⟨.and,[18,19]⟩,⟨.or,[18,19]⟩,⟨.not,[20]⟩,⟨.and,[21,22]⟩],23⟩
theorem signedSpec : FanInTwo signed ∧ ReadsBack 12 signed ∧ signed.size=12 ∧ Represents (fun i j : Fin 6 => Nat.testBit 56686480351 (6*i.val+j.val)) signed := by
  refine ⟨by simp [FanInTwo,signed],?_,by decide,by decide +kernel⟩
  intro j hj
  have h : j < 12 := hj
  interval_cases j <;> decide
def positive : Circuit := ⟨[⟨.or,[0,11]⟩,⟨.or,[1,10]⟩,⟨.or,[2,3]⟩,⟨.or,[14,4]⟩,⟨.or,[15,5]⟩,⟨.or,[16,6]⟩,⟨.or,[17,7]⟩,⟨.or,[18,8]⟩,⟨.or,[19,9]⟩,⟨.or,[12,13]⟩,⟨.and,[21,20]⟩,⟨.and,[12,13]⟩,⟨.or,[22,23]⟩,⟨.and,[3,6]⟩,⟨.or,[24,25]⟩,⟨.and,[4,7]⟩,⟨.or,[26,27]⟩,⟨.and,[5,8]⟩,⟨.or,[28,29]⟩],30⟩
theorem positiveSpec : Monotone2 positive ∧ ReadsBack 12 positive ∧ positive.size=19 ∧ Represents (fun i j : Fin 6 => Nat.testBit 56686480351 (6*i.val+j.val)) positive := by
  refine ⟨by simp [Monotone2,positive],?_,by decide,by decide +kernel⟩
  intro j hj
  have h : j < 19 := hj
  interval_cases j <;> decide
end PEqualNP.Outside.L_meta_19159.XorBorder
