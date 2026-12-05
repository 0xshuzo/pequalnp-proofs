import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165696_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165696_aux

theorem PEqualNP.Outside.L_meta_165696 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294016083954511872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165696_aux.C0, PEqualNP.Outside.L_meta_165696_aux.fan, by decide, by decide +kernel⟩

