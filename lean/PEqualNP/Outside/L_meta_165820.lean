import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165820_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 7]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165820_aux

theorem PEqualNP.Outside.L_meta_165820 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (264982050631935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165820_aux.C0, PEqualNP.Outside.L_meta_165820_aux.fan, by decide, by decide +kernel⟩
