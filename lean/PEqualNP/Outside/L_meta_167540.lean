import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167540_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [3, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167540_aux

theorem PEqualNP.Outside.L_meta_167540 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746749613852270828 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_167540_aux.C0, PEqualNP.Outside.L_meta_167540_aux.fan, by decide, by decide +kernel⟩
