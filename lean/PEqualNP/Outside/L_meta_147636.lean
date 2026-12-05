import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147636_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [9, 7]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147636_aux

theorem PEqualNP.Outside.L_meta_147636 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124983454154096640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_147636_aux.C0, PEqualNP.Outside.L_meta_147636_aux.fan, by decide, by decide +kernel⟩
