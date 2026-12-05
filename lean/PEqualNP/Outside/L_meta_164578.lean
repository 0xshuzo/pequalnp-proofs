import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164578_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164578_aux

theorem PEqualNP.Outside.L_meta_164578 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432372086639951871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_164578_aux.C0, PEqualNP.Outside.L_meta_164578_aux.fan, by decide, by decide +kernel⟩
