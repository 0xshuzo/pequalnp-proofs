import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153760_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153760_aux

theorem PEqualNP.Outside.L_meta_153760 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818333603694592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153760_aux.C0, PEqualNP.Outside.L_meta_153760_aux.fan, by decide, by decide +kernel⟩
