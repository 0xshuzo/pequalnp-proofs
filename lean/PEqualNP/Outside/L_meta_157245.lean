import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157245_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157245_aux

theorem PEqualNP.Outside.L_meta_157245 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389323177306357759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_157245_aux.C0, PEqualNP.Outside.L_meta_157245_aux.fan, by decide, by decide +kernel⟩
