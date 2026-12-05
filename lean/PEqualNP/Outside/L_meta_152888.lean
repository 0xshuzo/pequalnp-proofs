import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152888_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [4]⟩, ⟨.or, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152888_aux

theorem PEqualNP.Outside.L_meta_152888 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157706575202353151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_152888_aux.C0, PEqualNP.Outside.L_meta_152888_aux.fan, by decide, by decide +kernel⟩
