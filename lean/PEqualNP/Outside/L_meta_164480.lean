import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164480_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164480_aux

theorem PEqualNP.Outside.L_meta_164480 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (792369647348289535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_164480_aux.C0, PEqualNP.Outside.L_meta_164480_aux.fan, by decide, by decide +kernel⟩
