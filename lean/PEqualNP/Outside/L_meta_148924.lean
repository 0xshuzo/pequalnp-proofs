import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148924_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148924_aux

theorem PEqualNP.Outside.L_meta_148924 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872316420156293119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_148924_aux.C0, PEqualNP.Outside.L_meta_148924_aux.fan, by decide, by decide +kernel⟩
