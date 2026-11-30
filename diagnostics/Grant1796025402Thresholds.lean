import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_25454.Five
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def w31317472 : Circuit := ⟨[⟨.or, [1, 9]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [17, 5]⟩, ⟨.or, [17, 5]⟩, ⟨.and, [15, 19]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [22, 20]⟩],23⟩
theorem target31317472 : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 10 C ∧ C.size ≤ 14 ∧
    Represents (fun i j : Fin 5 => Nat.testBit 31317472 (5*i.val+j.val)) C := by
  refine ⟨w31317472, ?_, ?_, by decide, by decide +kernel⟩
  · simp [Monotone2,w31317472]
  · intro j hj
    have h : j < 14 := hj
    interval_cases j <;> decide

def w32435687 : Circuit := ⟨[⟨.or, [0, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [18, 14]⟩, ⟨.or, [18, 14]⟩, ⟨.and, [16, 20]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [22, 19]⟩, ⟨.or, [23, 21]⟩],24⟩
theorem target32435687 : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 10 C ∧ C.size ≤ 15 ∧
    Represents (fun i j : Fin 5 => Nat.testBit 32435687 (5*i.val+j.val)) C := by
  refine ⟨w32435687, ?_, ?_, by decide, by decide +kernel⟩
  · simp [Monotone2,w32435687]
  · intro j hj
    have h : j < 15 := hj
    interval_cases j <;> decide

def w33484263 : Circuit := ⟨[⟨.or, [0, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [19, 18]⟩, ⟨.or, [20, 4]⟩, ⟨.or, [21, 5]⟩],22⟩
theorem target33484263 : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 10 C ∧ C.size ≤ 13 ∧
    Represents (fun i j : Fin 5 => Nat.testBit 33484263 (5*i.val+j.val)) C := by
  refine ⟨w33484263, ?_, ?_, by decide, by decide +kernel⟩
  · simp [Monotone2,w33484263]
  · intro j hj
    have h : j < 13 := hj
    interval_cases j <;> decide

def w33519463 : Circuit := ⟨[⟨.or, [0, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [20, 19]⟩, ⟨.or, [21, 4]⟩],22⟩
theorem target33519463 : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 10 C ∧ C.size ≤ 13 ∧
    Represents (fun i j : Fin 5 => Nat.testBit 33519463 (5*i.val+j.val)) C := by
  refine ⟨w33519463, ?_, ?_, by decide, by decide +kernel⟩
  · simp [Monotone2,w33519463]
  · intro j hj
    have h : j < 13 := hj
    interval_cases j <;> decide

def w32435951 : Circuit := ⟨[⟨.or, [0, 9]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [18, 14]⟩, ⟨.or, [18, 14]⟩, ⟨.and, [16, 20]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [22, 19]⟩, ⟨.or, [23, 21]⟩],24⟩
theorem target32435951 : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 10 C ∧ C.size ≤ 15 ∧
    Represents (fun i j : Fin 5 => Nat.testBit 32435951 (5*i.val+j.val)) C := by
  refine ⟨w32435951, ?_, ?_, by decide, by decide +kernel⟩
  · simp [Monotone2,w32435951]
  · intro j hj
    have h : j < 15 := hj
    interval_cases j <;> decide

def w33484527 : Circuit := ⟨[⟨.or, [0, 9]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [19, 18]⟩, ⟨.or, [20, 4]⟩, ⟨.or, [21, 5]⟩],22⟩
theorem target33484527 : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 10 C ∧ C.size ≤ 13 ∧
    Represents (fun i j : Fin 5 => Nat.testBit 33484527 (5*i.val+j.val)) C := by
  refine ⟨w33484527, ?_, ?_, by decide, by decide +kernel⟩
  · simp [Monotone2,w33484527]
  · intro j hj
    have h : j < 13 := hj
    interval_cases j <;> decide

def w33550063 : Circuit := ⟨[⟨.or, [0, 9]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [16, 3]⟩, ⟨.or, [17, 4]⟩, ⟨.or, [18, 5]⟩, ⟨.or, [19, 6]⟩],20⟩
theorem target33550063 : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 10 C ∧ C.size ≤ 11 ∧
    Represents (fun i j : Fin 5 => Nat.testBit 33550063 (5*i.val+j.val)) C := by
  refine ⟨w33550063, ?_, ?_, by decide, by decide +kernel⟩
  · simp [Monotone2,w33550063]
  · intro j hj
    have h : j < 11 := hj
    interval_cases j <;> decide
end PEqualNP.Outside.L_meta_25454.Five
