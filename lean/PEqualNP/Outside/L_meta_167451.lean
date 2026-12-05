import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167451_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [2]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167451_aux

theorem PEqualNP.Outside.L_meta_167451 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659353637877649167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_167451_aux.C0, PEqualNP.Outside.L_meta_167451_aux.fan, by decide, by decide +kernel⟩
