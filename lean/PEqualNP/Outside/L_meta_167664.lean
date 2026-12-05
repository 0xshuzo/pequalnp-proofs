import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167664_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 6]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167664_aux

theorem PEqualNP.Outside.L_meta_167664 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757414023666392320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_167664_aux.C0, PEqualNP.Outside.L_meta_167664_aux.fan, by decide, by decide +kernel⟩
