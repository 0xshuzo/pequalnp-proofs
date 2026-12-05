import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164506_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 2]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164506_aux

theorem PEqualNP.Outside.L_meta_164506 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872317106822537215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164506_aux.C0, PEqualNP.Outside.L_meta_164506_aux.fan, by decide, by decide +kernel⟩
