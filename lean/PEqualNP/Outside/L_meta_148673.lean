import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148673_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 1]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148673_aux

theorem PEqualNP.Outside.L_meta_148673 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14719039311219820612 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148673_aux.C0, PEqualNP.Outside.L_meta_148673_aux.fan, by decide, by decide +kernel⟩
