import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167420_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [5, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167420_aux

theorem PEqualNP.Outside.L_meta_167420 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16208719972489232384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_167420_aux.C0, PEqualNP.Outside.L_meta_167420_aux.fan, by decide, by decide +kernel⟩
