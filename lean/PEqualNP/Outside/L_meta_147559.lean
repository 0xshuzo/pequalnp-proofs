import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147559_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 5]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147559_aux

theorem PEqualNP.Outside.L_meta_147559 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373840938049994752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_147559_aux.C0, PEqualNP.Outside.L_meta_147559_aux.fan, by decide, by decide +kernel⟩
