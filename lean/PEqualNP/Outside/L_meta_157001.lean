import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157001_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 8]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157001_aux

theorem PEqualNP.Outside.L_meta_157001 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403832151867084 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_157001_aux.C0, PEqualNP.Outside.L_meta_157001_aux.fan, by decide, by decide +kernel⟩
