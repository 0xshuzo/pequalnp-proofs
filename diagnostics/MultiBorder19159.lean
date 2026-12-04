import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_19159.SeparateMatching
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def signed : Circuit := ⟨[⟨.and,[7,3]⟩,⟨.and,[8,2]⟩,⟨.or,[12,13]⟩,⟨.or,[5,14]⟩,⟨.and,[15,11]⟩,⟨.and,[10,0]⟩,⟨.and,[9,1]⟩,⟨.or,[17,18]⟩,⟨.or,[11,19]⟩,⟨.or,[15,20]⟩,⟨.not,[21]⟩,⟨.or,[16,22]⟩],23⟩
theorem signedSpec : FanInTwo signed ∧ ReadsBack 12 signed ∧ signed.size=12 ∧ Represents (fun i j : Fin 6 => Nat.testBit 34887546319 (6*i.val+j.val)) signed := by
  refine ⟨by simp [FanInTwo,signed],?_,by decide,by decide +kernel⟩
  intro j hj
  have h : j < 12 := hj
  interval_cases j <;> decide
def positive : Circuit := ⟨[⟨.or,[0,10]⟩,⟨.or,[1,9]⟩,⟨.or,[2,8]⟩,⟨.or,[3,7]⟩,⟨.or,[4,6]⟩,⟨.or,[12,13]⟩,⟨.or,[14,15]⟩,⟨.or,[17,18]⟩,⟨.and,[12,13]⟩,⟨.and,[14,15]⟩,⟨.or,[20,21]⟩,⟨.and,[17,18]⟩,⟨.or,[22,23]⟩,⟨.and,[19,16]⟩,⟨.or,[24,25]⟩,⟨.and,[4,6]⟩,⟨.or,[26,27]⟩,⟨.and,[5,11]⟩,⟨.or,[28,29]⟩],30⟩
theorem positiveSpec : Monotone2 positive ∧ ReadsBack 12 positive ∧ positive.size=19 ∧ Represents (fun i j : Fin 6 => Nat.testBit 34887546319 (6*i.val+j.val)) positive := by
  refine ⟨by simp [Monotone2,positive],?_,by decide,by decide +kernel⟩
  intro j hj
  have h : j < 19 := hj
  interval_cases j <;> decide
end PEqualNP.Outside.L_meta_19159.SeparateMatching
