import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151029_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [6, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151029_aux

theorem PEqualNP.Outside.L_meta_151029 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (68962464527483135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_151029_aux.C0, PEqualNP.Outside.L_meta_151029_aux.fan, by decide, by decide +kernel⟩
