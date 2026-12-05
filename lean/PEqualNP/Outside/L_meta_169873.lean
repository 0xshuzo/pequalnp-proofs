import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169873_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [12, 4]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169873_aux

theorem PEqualNP.Outside.L_meta_169873 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709538500 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_169873_aux.C0, PEqualNP.Outside.L_meta_169873_aux.fan, by decide, by decide +kernel⟩
