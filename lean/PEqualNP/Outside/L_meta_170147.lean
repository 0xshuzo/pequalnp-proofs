import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170147_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [1, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170147_aux

theorem PEqualNP.Outside.L_meta_170147 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445843492081814764 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_170147_aux.C0, PEqualNP.Outside.L_meta_170147_aux.fan, by decide, by decide +kernel⟩
