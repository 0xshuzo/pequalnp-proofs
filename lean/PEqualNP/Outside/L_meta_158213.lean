import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158213_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [4]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [0, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158213_aux

theorem PEqualNP.Outside.L_meta_158213 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249978490358638728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_158213_aux.C0, PEqualNP.Outside.L_meta_158213_aux.fan, by decide, by decide +kernel⟩
