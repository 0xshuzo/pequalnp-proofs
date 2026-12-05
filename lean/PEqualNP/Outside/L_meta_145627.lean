import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145627_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [0, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145627_aux

theorem PEqualNP.Outside.L_meta_145627 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829383618341546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_145627_aux.C0, PEqualNP.Outside.L_meta_145627_aux.fan, by decide, by decide +kernel⟩
