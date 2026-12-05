import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146899_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 7]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146899_aux

theorem PEqualNP.Outside.L_meta_146899 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442256967008259840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146899_aux.C0, PEqualNP.Outside.L_meta_146899_aux.fan, by decide, by decide +kernel⟩
