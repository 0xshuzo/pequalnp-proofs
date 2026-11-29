import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_35186

lemma cutFalseOfNeg {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp_all

end PEqualNP.Outside.L_meta_35186
