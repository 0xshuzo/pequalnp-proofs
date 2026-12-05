import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168038_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [3, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168038_aux

theorem PEqualNP.Outside.L_meta_168038 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3221209087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_168038_aux.C0, PEqualNP.Outside.L_meta_168038_aux.fan, by decide, by decide +kernel⟩
