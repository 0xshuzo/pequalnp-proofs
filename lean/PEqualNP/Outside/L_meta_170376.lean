import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170376_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [12, 6]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170376_aux

theorem PEqualNP.Outside.L_meta_170376 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216084714673440904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_170376_aux.C0, PEqualNP.Outside.L_meta_170376_aux.fan, by decide, by decide +kernel⟩
