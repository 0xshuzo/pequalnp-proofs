import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_25454.SixSquare
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def w57776191389 : Circuit := ⟨[⟨.or, [0, 11]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [25, 26]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [27, 28]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [29, 30]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [31, 32]⟩],33⟩
theorem target57776191389 : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 22 ∧
    Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57776191389 (6*i.val+j.val)) C := by
  refine ⟨w57776191389, ?_, ?_, by decide, by decide +kernel⟩
  · simp [Monotone2,w57776191389]
  · intro j hj
    have h : j < 22 := hj
    interval_cases j <;> decide

def w59855206031 : Circuit := ⟨[⟨.or, [5, 9]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [17, 8]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [19, 10]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [14, 18]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [23, 25]⟩, ⟨.and, [12, 20]⟩, ⟨.or, [26, 27]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 29]⟩, ⟨.and, [30, 11]⟩, ⟨.or, [28, 31]⟩],32⟩
theorem target59855206031 : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 21 ∧
    Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59855206031 (6*i.val+j.val)) C := by
  refine ⟨w59855206031, ?_, ?_, by decide, by decide +kernel⟩
  · simp [Monotone2,w59855206031]
  · intro j hj
    have h : j < 21 := hj
    interval_cases j <;> decide

def w59855206094 : Circuit := ⟨[⟨.or, [5, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [15, 20]⟩, ⟨.and, [13, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [22, 23]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [24, 25]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [16, 27]⟩, ⟨.and, [15, 28]⟩, ⟨.or, [26, 29]⟩, ⟨.and, [12, 21]⟩, ⟨.or, [30, 31]⟩],32⟩
theorem target59855206094 : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 21 ∧
    Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59855206094 (6*i.val+j.val)) C := by
  refine ⟨w59855206094, ?_, ?_, by decide, by decide +kernel⟩
  · simp [Monotone2,w59855206094]
  · intro j hj
    have h : j < 21 := hj
    interval_cases j <;> decide

def w62122814303 : Circuit := ⟨[⟨.or, [1, 10]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [18, 23]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [25, 26]⟩, ⟨.and, [21, 14]⟩, ⟨.or, [27, 28]⟩, ⟨.and, [18, 16]⟩, ⟨.or, [29, 30]⟩, ⟨.and, [22, 24]⟩, ⟨.or, [31, 32]⟩],33⟩
theorem target62122814303 : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 22 ∧
    Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62122814303 (6*i.val+j.val)) C := by
  refine ⟨w62122814303, ?_, ?_, by decide, by decide +kernel⟩
  · simp [Monotone2,w62122814303]
  · intro j hj
    have h : j < 22 := hj
    interval_cases j <;> decide

def w62138480271 : Circuit := ⟨[⟨.or, [1, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [0, 19]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [21, 22]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [23, 24]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 28]⟩, ⟨.and, [29, 11]⟩, ⟨.or, [27, 30]⟩],31⟩
theorem target62138480271 : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 20 ∧
    Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62138480271 (6*i.val+j.val)) C := by
  refine ⟨w62138480271, ?_, ?_, by decide, by decide +kernel⟩
  · simp [Monotone2,w62138480271]
  · intro j hj
    have h : j < 20 := hj
    interval_cases j <;> decide

def w63247939535 : Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [0, 20]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [22, 23]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [24, 25]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [26, 27]⟩],28⟩
theorem target63247939535 : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 17 ∧
    Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63247939535 (6*i.val+j.val)) C := by
  refine ⟨w63247939535, ?_, ?_, by decide, by decide +kernel⟩
  · simp [Monotone2,w63247939535]
  · intro j hj
    have h : j < 17 := hj
    interval_cases j <;> decide
end PEqualNP.Outside.L_meta_25454.SixSquare
