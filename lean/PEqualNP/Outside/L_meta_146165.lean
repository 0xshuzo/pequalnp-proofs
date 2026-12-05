import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146165_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146165_aux

theorem PEqualNP.Outside.L_meta_146165 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280744821085525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_146165_aux.C0, PEqualNP.Outside.L_meta_146165_aux.fan, by decide, by decide +kernel⟩
