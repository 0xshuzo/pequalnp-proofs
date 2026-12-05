import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151826_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151826_aux

theorem PEqualNP.Outside.L_meta_151826 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725016939659178 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_151826_aux.C0, PEqualNP.Outside.L_meta_151826_aux.fan, by decide, by decide +kernel⟩
