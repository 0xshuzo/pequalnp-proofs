import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152602_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152602_aux

theorem PEqualNP.Outside.L_meta_152602 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442505391791535605 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_152602_aux.C0, PEqualNP.Outside.L_meta_152602_aux.fan, by decide, by decide +kernel⟩
