import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158661_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [1]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158661_aux

theorem PEqualNP.Outside.L_meta_158661 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4294967283 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_158661_aux.C0, PEqualNP.Outside.L_meta_158661_aux.fan, by decide, by decide +kernel⟩
