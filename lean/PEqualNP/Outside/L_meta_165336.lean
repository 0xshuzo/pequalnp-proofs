import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165336_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [12, 10]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165336_aux

theorem PEqualNP.Outside.L_meta_165336 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395259823226880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165336_aux.C0, PEqualNP.Outside.L_meta_165336_aux.fan, by decide, by decide +kernel⟩
