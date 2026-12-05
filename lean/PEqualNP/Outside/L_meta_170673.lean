import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170673_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170673_aux

theorem PEqualNP.Outside.L_meta_170673 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229719140019470335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170673_aux.C0, PEqualNP.Outside.L_meta_170673_aux.fan, by decide, by decide +kernel⟩
