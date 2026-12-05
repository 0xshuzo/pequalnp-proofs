import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146901_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146901_aux

theorem PEqualNP.Outside.L_meta_146901 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15407026259687948480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146901_aux.C0, PEqualNP.Outside.L_meta_146901_aux.fan, by decide, by decide +kernel⟩
