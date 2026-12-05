import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150116_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150116_aux

theorem PEqualNP.Outside.L_meta_150116 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920160651895635967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_150116_aux.C0, PEqualNP.Outside.L_meta_150116_aux.fan, by decide, by decide +kernel⟩
