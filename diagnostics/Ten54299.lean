import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54299

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witness : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [14, 1]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [17, 12]⟩, ⟨.or, [18, 16]⟩], 19⟩

theorem result : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (808959 : ℕ).testBit (6 * u.val + v.val)) 10 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.Monotone2], by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_54299

theorem PEqualNP.Outside.L_meta_54299 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (808959 : ℕ).testBit (6 * u.val + v.val)) 10 := PEqualNP.Outside.L_meta_54299.result
