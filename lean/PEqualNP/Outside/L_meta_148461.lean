import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148461_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 6]⟩, ⟨.and, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148461_aux

theorem PEqualNP.Outside.L_meta_148461 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11673517153839000064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148461_aux.C0, PEqualNP.Outside.L_meta_148461_aux.fan, by decide, by decide +kernel⟩
