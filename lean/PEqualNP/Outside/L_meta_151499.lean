import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151499_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151499_aux

theorem PEqualNP.Outside.L_meta_151499 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723342345328785399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_151499_aux.C0, PEqualNP.Outside.L_meta_151499_aux.fan, by decide, by decide +kernel⟩
