import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153781_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [1]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [7, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153781_aux

theorem PEqualNP.Outside.L_meta_153781 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209536009203 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_153781_aux.C0, PEqualNP.Outside.L_meta_153781_aux.fan, by decide, by decide +kernel⟩
