import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145556_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [12, 2]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145556_aux

theorem PEqualNP.Outside.L_meta_145556 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403900871474428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_145556_aux.C0, PEqualNP.Outside.L_meta_145556_aux.fan, by decide, by decide +kernel⟩
