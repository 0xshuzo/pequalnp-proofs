import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166030_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [4, 2]⟩, ⟨.not, [5]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 7]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166030_aux

theorem PEqualNP.Outside.L_meta_166030 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376567555850325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_166030_aux.C0, PEqualNP.Outside.L_meta_166030_aux.fan, by decide, by decide +kernel⟩
