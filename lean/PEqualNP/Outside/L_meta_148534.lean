import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148534_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 1]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148534_aux

theorem PEqualNP.Outside.L_meta_148534 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3708489989344932863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148534_aux.C0, PEqualNP.Outside.L_meta_148534_aux.fan, by decide, by decide +kernel⟩
