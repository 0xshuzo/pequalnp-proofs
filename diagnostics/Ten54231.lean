import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54231

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witness : Circuit := ⟨[⟨.or, [8, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [17, 18]⟩], 19⟩

theorem result : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (291827 : ℕ).testBit (6 * u.val + v.val)) 10 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.Monotone2], by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_54231

theorem PEqualNP.Outside.L_meta_54231 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (291827 : ℕ).testBit (6 * u.val + v.val)) 10 := PEqualNP.Outside.L_meta_54231.result
