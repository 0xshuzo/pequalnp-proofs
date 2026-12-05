import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148530_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 4]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148530_aux

theorem PEqualNP.Outside.L_meta_148530 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18430981479291944960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148530_aux.C0, PEqualNP.Outside.L_meta_148530_aux.fan, by decide, by decide +kernel⟩
