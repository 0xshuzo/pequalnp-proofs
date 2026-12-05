import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148542_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148542_aux

theorem PEqualNP.Outside.L_meta_148542 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689294728218739202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148542_aux.C0, PEqualNP.Outside.L_meta_148542_aux.fan, by decide, by decide +kernel⟩
