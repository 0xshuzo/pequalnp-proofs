import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151219_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151219_aux

theorem PEqualNP.Outside.L_meta_151219 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070488342528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_151219_aux.C0, PEqualNP.Outside.L_meta_151219_aux.fan, by decide, by decide +kernel⟩
