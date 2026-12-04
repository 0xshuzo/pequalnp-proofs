import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_19159.ThreeMatching
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def signed : Circuit := ⟨[⟨.and,[0,9]⟩,⟨.and,[1,8]⟩,⟨.and,[2,7]⟩,⟨.not,[4]⟩,⟨.and,[15,11]⟩,⟨.and,[4,10]⟩,⟨.or,[12,13]⟩,⟨.or,[14,16]⟩,⟨.or,[17,18]⟩,⟨.or,[19,20]⟩,⟨.not,[21]⟩,⟨.or,[5,22]⟩],23⟩
theorem signedSpec : FanInTwo signed ∧ ReadsBack 12 signed ∧ signed.size=12 ∧ Represents (fun i j : Fin 6 => Nat.testBit 68442511063 (6*i.val+j.val)) signed := by
  refine ⟨by simp [FanInTwo,signed],?_,by decide,by decide +kernel⟩
  intro j hj
  have h : j < 12 := hj
  interval_cases j <;> decide
def positive : Circuit := ⟨[⟨.or,[0,9]⟩,⟨.or,[1,8]⟩,⟨.or,[2,7]⟩,⟨.or,[12,13]⟩,⟨.and,[12,13]⟩,⟨.and,[15,14]⟩,⟨.or,[16,17]⟩,⟨.or,[15,14]⟩,⟨.or,[3,4]⟩,⟨.or,[20,10]⟩,⟨.and,[19,21]⟩,⟨.or,[18,22]⟩,⟨.and,[3,10]⟩,⟨.or,[23,24]⟩,⟨.and,[4,11]⟩,⟨.or,[25,26]⟩,⟨.or,[5,6]⟩,⟨.or,[27,28]⟩],29⟩
theorem positiveSpec : Monotone2 positive ∧ ReadsBack 12 positive ∧ positive.size=18 ∧ Represents (fun i j : Fin 6 => Nat.testBit 68442511063 (6*i.val+j.val)) positive := by
  refine ⟨by simp [Monotone2,positive],?_,by decide,by decide +kernel⟩
  intro j hj
  have h : j < 18 := hj
  interval_cases j <;> decide
end PEqualNP.Outside.L_meta_19159.ThreeMatching
