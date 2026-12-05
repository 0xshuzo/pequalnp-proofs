import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153985_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.not, [1]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153985_aux

theorem PEqualNP.Outside.L_meta_153985 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17567684308255965132 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_153985_aux.C0, PEqualNP.Outside.L_meta_153985_aux.fan, by decide, by decide +kernel⟩
