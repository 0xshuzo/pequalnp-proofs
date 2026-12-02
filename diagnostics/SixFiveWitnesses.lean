import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_25454.SixFive
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def w1037950432 : Circuit := ⟨[⟨.or, [10, 1]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [19, 11]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [23, 20]⟩, ⟨.or, [24, 22]⟩],25⟩
theorem target1037950432 : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 11 C ∧ C.size ≤ 15 ∧
    Represents (fun (i : Fin 6) (j : Fin 5) => Nat.testBit 1037950432 (5*i.val+j.val)) C := by
  refine ⟨w1037950432, ?_, ?_, by decide, by decide +kernel⟩
  · simp [Monotone2,w1037950432]
  · intro j hj
    have h : j < 15 := hj
    interval_cases j <;> decide

def w1037950439 : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [20, 16]⟩, ⟨.or, [20, 16]⟩, ⟨.and, [18, 22]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [25, 23]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [26, 27]⟩],28⟩
theorem target1037950439 : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 11 C ∧ C.size ≤ 18 ∧
    Represents (fun (i : Fin 6) (j : Fin 5) => Nat.testBit 1037950439 (5*i.val+j.val)) C := by
  refine ⟨w1037950439, ?_, ?_, by decide, by decide +kernel⟩
  · simp [Monotone2,w1037950439]
  · intro j hj
    have h : j < 18 := hj
    interval_cases j <;> decide

def w1071504864 : Circuit := ⟨[⟨.or, [1, 10]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [18, 6]⟩, ⟨.or, [18, 6]⟩, ⟨.and, [16, 20]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [22, 19]⟩, ⟨.or, [23, 21]⟩, ⟨.or, [24, 5]⟩],25⟩
theorem target1071504864 : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 11 C ∧ C.size ≤ 15 ∧
    Represents (fun (i : Fin 6) (j : Fin 5) => Nat.testBit 1071504864 (5*i.val+j.val)) C := by
  refine ⟨w1071504864, ?_, ?_, by decide, by decide +kernel⟩
  · simp [Monotone2,w1071504864]
  · intro j hj
    have h : j < 15 := hj
    interval_cases j <;> decide

def w1071504871 : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [9, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [18, 19]⟩, ⟨.and, [7, 16]⟩, ⟨.or, [20, 21]⟩, ⟨.and, [8, 17]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [24, 6]⟩, ⟨.or, [25, 5]⟩],26⟩
theorem target1071504871 : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 11 C ∧ C.size ≤ 16 ∧
    Represents (fun (i : Fin 6) (j : Fin 5) => Nat.testBit 1071504871 (5*i.val+j.val)) C := by
  refine ⟨w1071504871, ?_, ?_, by decide, by decide +kernel⟩
  · simp [Monotone2,w1071504871]
  · intro j hj
    have h : j < 16 := hj
    interval_cases j <;> decide

def w1071504878 : Circuit := ⟨[⟨.or, [0, 6]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [19, 15]⟩, ⟨.or, [19, 15]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [23, 20]⟩, ⟨.or, [24, 22]⟩, ⟨.or, [25, 5]⟩],26⟩
theorem target1071504878 : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 11 C ∧ C.size ≤ 16 ∧
    Represents (fun (i : Fin 6) (j : Fin 5) => Nat.testBit 1071504878 (5*i.val+j.val)) C := by
  refine ⟨w1071504878, ?_, ?_, by decide, by decide +kernel⟩
  · simp [Monotone2,w1071504878]
  · intro j hj
    have h : j < 16 := hj
    interval_cases j <;> decide

def w1072623343 : Circuit := ⟨[⟨.or, [0, 10]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [19, 15]⟩, ⟨.or, [19, 15]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [23, 20]⟩, ⟨.or, [24, 22]⟩, ⟨.or, [25, 5]⟩],26⟩
theorem target1072623343 : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 11 C ∧ C.size ≤ 16 ∧
    Represents (fun (i : Fin 6) (j : Fin 5) => Nat.testBit 1072623343 (5*i.val+j.val)) C := by
  refine ⟨w1072623343, ?_, ?_, by decide, by decide +kernel⟩
  · simp [Monotone2,w1072623343]
  · intro j hj
    have h : j < 16 := hj
    interval_cases j <;> decide
end PEqualNP.Outside.L_meta_25454.SixFive
