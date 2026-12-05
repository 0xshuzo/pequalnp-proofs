import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148540_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148540_aux

theorem PEqualNP.Outside.L_meta_148540 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288822045779339946 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148540_aux.C0, PEqualNP.Outside.L_meta_148540_aux.fan, by decide, by decide +kernel⟩
