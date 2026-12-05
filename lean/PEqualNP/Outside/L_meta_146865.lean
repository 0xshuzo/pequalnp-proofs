import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146865_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [12, 5]⟩, ⟨.not, [13]⟩], 14⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146865_aux

theorem PEqualNP.Outside.L_meta_146865 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4957412937087057919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  exact ⟨PEqualNP.Outside.L_meta_146865_aux.C0, PEqualNP.Outside.L_meta_146865_aux.fan, by decide, by decide +kernel⟩
