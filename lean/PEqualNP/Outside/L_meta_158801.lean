import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158801_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158801_aux

theorem PEqualNP.Outside.L_meta_158801 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158513701836095232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158801_aux.C0, PEqualNP.Outside.L_meta_158801_aux.fan, by decide, by decide +kernel⟩
