import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168254_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [4]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [10, 3]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168254_aux

theorem PEqualNP.Outside.L_meta_168254 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892597512044373 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168254_aux.C0, PEqualNP.Outside.L_meta_168254_aux.fan, by decide, by decide +kernel⟩
