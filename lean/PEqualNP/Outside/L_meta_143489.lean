import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143489_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143489_aux

theorem PEqualNP.Outside.L_meta_143489 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152921500564524815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_143489_aux.C0, PEqualNP.Outside.L_meta_143489_aux.fan, by decide, by decide +kernel⟩
