import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164951_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [10, 2]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164951_aux

theorem PEqualNP.Outside.L_meta_164951 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1098614422261141503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164951_aux.C0, PEqualNP.Outside.L_meta_164951_aux.fan, by decide, by decide +kernel⟩

