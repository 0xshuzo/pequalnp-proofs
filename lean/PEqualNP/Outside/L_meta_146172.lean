import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146172_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146172_aux

theorem PEqualNP.Outside.L_meta_146172 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9295149251149365503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_146172_aux.C0, PEqualNP.Outside.L_meta_146172_aux.fan, by decide, by decide +kernel⟩
