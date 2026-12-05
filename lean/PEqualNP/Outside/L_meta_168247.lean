import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168247_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168247_aux

theorem PEqualNP.Outside.L_meta_168247 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689349106799686451 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168247_aux.C0, PEqualNP.Outside.L_meta_168247_aux.fan, by decide, by decide +kernel⟩
