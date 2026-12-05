import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151535_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [11, 6]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151535_aux

theorem PEqualNP.Outside.L_meta_151535 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442505391958917360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_151535_aux.C0, PEqualNP.Outside.L_meta_151535_aux.fan, by decide, by decide +kernel⟩
