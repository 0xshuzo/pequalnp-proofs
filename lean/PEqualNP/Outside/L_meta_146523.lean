import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146523_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146523_aux

theorem PEqualNP.Outside.L_meta_146523 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529390968465793024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146523_aux.C0, PEqualNP.Outside.L_meta_146523_aux.fan, by decide, by decide +kernel⟩
