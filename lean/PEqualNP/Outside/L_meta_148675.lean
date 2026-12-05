import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148675_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [8, 11]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148675_aux

theorem PEqualNP.Outside.L_meta_148675 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (51539610636 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_148675_aux.C0, PEqualNP.Outside.L_meta_148675_aux.fan, by decide, by decide +kernel⟩
