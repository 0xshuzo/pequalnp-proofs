import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53738

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witness : Circuit := ⟨[⟨.or, [8, 9]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [16, 1]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [3, 19]⟩, ⟨.and, [20, 13]⟩, ⟨.or, [21, 18]⟩], 22⟩

theorem result : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (291574 : ℕ).testBit (6 * u.val + v.val)) 13 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.Monotone2], by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_53738

theorem PEqualNP.Outside.L_meta_53738 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (291574 : ℕ).testBit (6 * u.val + v.val)) 13 := PEqualNP.Outside.L_meta_53738.result
