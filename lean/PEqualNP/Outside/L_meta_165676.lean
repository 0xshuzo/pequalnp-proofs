import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165676_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165676_aux

theorem PEqualNP.Outside.L_meta_165676 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288259233253730986 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165676_aux.C0, PEqualNP.Outside.L_meta_165676_aux.fan, by decide, by decide +kernel⟩
