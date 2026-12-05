import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168827_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168827_aux

theorem PEqualNP.Outside.L_meta_168827 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919131755818839276 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_168827_aux.C0, PEqualNP.Outside.L_meta_168827_aux.fan, by decide, by decide +kernel⟩
