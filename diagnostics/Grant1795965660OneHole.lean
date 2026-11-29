import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18818
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def witness : Circuit := ⟨[⟨GateOp.or, [12, 25]⟩, ⟨GateOp.or, [6, 19]⟩, ⟨GateOp.or, [8, 21]⟩, ⟨GateOp.or, [11, 24]⟩, ⟨GateOp.or, [5, 18]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.or, [32, 30]⟩, ⟨GateOp.or, [31, 27]⟩, ⟨GateOp.or, [3, 16]⟩, ⟨GateOp.or, [10, 23]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [7, 20]⟩, ⟨GateOp.or, [37, 26]⟩, ⟨GateOp.or, [9, 22]⟩, ⟨GateOp.or, [33, 40]⟩, ⟨GateOp.or, [35, 38]⟩, ⟨GateOp.or, [34, 36]⟩, ⟨GateOp.or, [42, 29]⟩, ⟨GateOp.or, [28, 40]⟩, ⟨GateOp.or, [4, 17]⟩, ⟨GateOp.or, [46, 30]⟩, ⟨GateOp.or, [39, 46]⟩, ⟨GateOp.or, [43, 44]⟩, ⟨GateOp.and, [43, 44]⟩, ⟨GateOp.or, [39, 32]⟩, ⟨GateOp.or, [48, 28]⟩, ⟨GateOp.or, [47, 27]⟩, ⟨GateOp.and, [52, 41]⟩, ⟨GateOp.or, [52, 41]⟩, ⟨GateOp.or, [53, 38]⟩, ⟨GateOp.or, [45, 36]⟩, ⟨GateOp.or, [57, 29]⟩, ⟨GateOp.or, [51, 31]⟩, ⟨GateOp.and, [55, 49]⟩, ⟨GateOp.or, [59, 35]⟩, ⟨GateOp.or, [54, 50]⟩, ⟨GateOp.or, [61, 56]⟩, ⟨GateOp.and, [63, 58]⟩, ⟨GateOp.and, [61, 56]⟩, ⟨GateOp.or, [65, 64]⟩, ⟨GateOp.or, [62, 60]⟩, ⟨GateOp.or, [66, 67]⟩, ⟨GateOp.or, [68, 26]⟩], 69⟩
theorem mono : Monotone2 witness := by
  intro g h
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem rep : Represents (fun u v : Fin 13 => decide (u ≠ v ∨ (u.val = 12 ∧ v.val = 12))) witness := by decide +kernel
end PEqualNP.Outside.L_meta_18818

theorem PEqualNP.Outside.OneHole18818 : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 13 => decide (u ≠ v ∨ (u.val = 12 ∧ v.val = 12))) 44 :=
  ⟨PEqualNP.Outside.L_meta_18818.witness,PEqualNP.Outside.L_meta_18818.mono,by decide,PEqualNP.Outside.L_meta_18818.rep⟩
