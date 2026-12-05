import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148488_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [5]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148488_aux

theorem PEqualNP.Outside.L_meta_148488 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4279173135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148488_aux.C0, PEqualNP.Outside.L_meta_148488_aux.fan, by decide, by decide +kernel⟩
