import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151967_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151967_aux

theorem PEqualNP.Outside.L_meta_151967 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152657619668664319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_151967_aux.C0, PEqualNP.Outside.L_meta_151967_aux.fan, by decide, by decide +kernel⟩
