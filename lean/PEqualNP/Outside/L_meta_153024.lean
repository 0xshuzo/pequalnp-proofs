import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153024_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [3]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153024_aux

theorem PEqualNP.Outside.L_meta_153024 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9175180 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_153024_aux.C0, PEqualNP.Outside.L_meta_153024_aux.fan, by decide, by decide +kernel⟩
