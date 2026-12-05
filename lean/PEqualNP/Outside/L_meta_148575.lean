import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148575_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148575_aux

theorem PEqualNP.Outside.L_meta_148575 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6192543980957266160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148575_aux.C0, PEqualNP.Outside.L_meta_148575_aux.fan, by decide, by decide +kernel⟩
