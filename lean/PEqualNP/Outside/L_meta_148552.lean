import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148552_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148552_aux

theorem PEqualNP.Outside.L_meta_148552 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321843081501473535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148552_aux.C0, PEqualNP.Outside.L_meta_148552_aux.fan, by decide, by decide +kernel⟩
