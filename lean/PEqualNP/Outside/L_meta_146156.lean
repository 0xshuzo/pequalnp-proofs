import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146156_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146156_aux

theorem PEqualNP.Outside.L_meta_146156 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770588454861755 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_146156_aux.C0, PEqualNP.Outside.L_meta_146156_aux.fan, by decide, by decide +kernel⟩
