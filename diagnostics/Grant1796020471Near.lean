import PEqualNP.Defs
namespace Near857
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def C : Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [15, 10]⟩, ⟨.or, [16, 11]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [18, 14]⟩, ⟨.or, [4, 17]⟩, ⟨.or, [3, 19]⟩], 20⟩
theorem near : Monotone2 C ∧ C.size=14 ∧ C.output<8+C.size ∧ 21<8+C.size ∧
  Represents (fun u v : Fin 4 => (4953 : Nat).testBit (4*u.val+v.val)) C ∧
  Represents (fun u v : Fin 4 => !((857 : Nat).testBit (4*u.val+v.val))) {C with output:=21} := by
  refine ⟨?_,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
  simp [C,Monotone2]
end Near857
