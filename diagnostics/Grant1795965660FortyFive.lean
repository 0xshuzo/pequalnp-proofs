import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18818
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def witness : Circuit := ⟨[⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.or, [3, 16]⟩, ⟨GateOp.or, [4, 17]⟩, ⟨GateOp.or, [5, 18]⟩, ⟨GateOp.or, [6, 19]⟩, ⟨GateOp.or, [7, 20]⟩, ⟨GateOp.or, [8, 21]⟩, ⟨GateOp.or, [9, 22]⟩, ⟨GateOp.or, [10, 23]⟩, ⟨GateOp.or, [11, 24]⟩, ⟨GateOp.or, [12, 25]⟩, ⟨GateOp.and, [26, 38]⟩, ⟨GateOp.or, [26, 38]⟩, ⟨GateOp.or, [40, 27]⟩, ⟨GateOp.or, [41, 28]⟩, ⟨GateOp.or, [42, 29]⟩, ⟨GateOp.or, [30, 31]⟩, ⟨GateOp.or, [44, 32]⟩, ⟨GateOp.or, [45, 33]⟩, ⟨GateOp.or, [34, 35]⟩, ⟨GateOp.or, [47, 36]⟩, ⟨GateOp.or, [48, 37]⟩, ⟨GateOp.or, [40, 30]⟩, ⟨GateOp.or, [50, 34]⟩, ⟨GateOp.or, [27, 31]⟩, ⟨GateOp.or, [52, 35]⟩, ⟨GateOp.or, [28, 32]⟩, ⟨GateOp.or, [54, 36]⟩, ⟨GateOp.or, [29, 33]⟩, ⟨GateOp.or, [56, 37]⟩, ⟨GateOp.and, [43, 46]⟩, ⟨GateOp.or, [43, 46]⟩, ⟨GateOp.and, [59, 49]⟩, ⟨GateOp.or, [58, 60]⟩, ⟨GateOp.and, [51, 53]⟩, ⟨GateOp.and, [55, 57]⟩, ⟨GateOp.or, [51, 53]⟩, ⟨GateOp.or, [55, 57]⟩, ⟨GateOp.and, [64, 65]⟩, ⟨GateOp.or, [62, 63]⟩, ⟨GateOp.or, [67, 66]⟩, ⟨GateOp.or, [61, 68]⟩, ⟨GateOp.or, [69, 39]⟩], 70⟩
theorem mono : Monotone2 witness := by
  intro g h
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem rep : Represents (fun u v : Fin 13 => decide (u ≠ v)) witness := by decide +kernel
end PEqualNP.Outside.L_meta_18818

theorem PEqualNP.Outside.FortyFive18818 : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 13 => decide (u ≠ v)) 45 :=
  ⟨PEqualNP.Outside.L_meta_18818.witness,PEqualNP.Outside.L_meta_18818.mono,by decide,PEqualNP.Outside.L_meta_18818.rep⟩
