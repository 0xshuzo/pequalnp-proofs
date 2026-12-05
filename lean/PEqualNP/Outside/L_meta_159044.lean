import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159044_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 3]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159044_aux

theorem PEqualNP.Outside.L_meta_159044 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15348501727481451776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_159044_aux.C0, PEqualNP.Outside.L_meta_159044_aux.fan, by decide, by decide +kernel⟩
