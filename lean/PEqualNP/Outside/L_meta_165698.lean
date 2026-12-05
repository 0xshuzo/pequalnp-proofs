import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165698_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165698_aux

theorem PEqualNP.Outside.L_meta_165698 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700027291459711216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165698_aux.C0, PEqualNP.Outside.L_meta_165698_aux.fan, by decide, by decide +kernel⟩

