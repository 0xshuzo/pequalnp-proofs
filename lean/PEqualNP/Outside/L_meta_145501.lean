import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145501_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 4]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145501_aux

theorem PEqualNP.Outside.L_meta_145501 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446739679957942272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_145501_aux.C0, PEqualNP.Outside.L_meta_145501_aux.fan, by decide, by decide +kernel⟩
