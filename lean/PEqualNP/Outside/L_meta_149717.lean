import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149717_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [12, 8]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149717_aux

theorem PEqualNP.Outside.L_meta_149717 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743665682087840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_149717_aux.C0, PEqualNP.Outside.L_meta_149717_aux.fan, by decide, by decide +kernel⟩
