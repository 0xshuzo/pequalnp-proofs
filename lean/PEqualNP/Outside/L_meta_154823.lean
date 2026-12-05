import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154823_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154823_aux

theorem PEqualNP.Outside.L_meta_154823 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395259826634748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_154823_aux.C0, PEqualNP.Outside.L_meta_154823_aux.fan, by decide, by decide +kernel⟩
