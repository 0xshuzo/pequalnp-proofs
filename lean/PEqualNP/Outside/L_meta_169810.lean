import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169810_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [11, 2]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169810_aux

theorem PEqualNP.Outside.L_meta_169810 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361652510614420216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_169810_aux.C0, PEqualNP.Outside.L_meta_169810_aux.fan, by decide, by decide +kernel⟩
