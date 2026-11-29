import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18810

abbrev I := Fin 13
abbrev Shore := I → Bool
def wt (a : Shore) := (List.ofFn a).count true
def missed (a : Shore) (l : I) := !(a l || a (l+1) || a (l+3) || a (l+9))
def vacant (b : Shore) (p : I) := !(b p || b (p-1) || b (p-3) || b (p-9))
def readBits (m : Nat) (i : I) := m.testBit i.val
def slim (m : Nat) := decide (wt (readBits m) ≤ 3) || decide (wt (missed (readBits m)) ≤ 3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem panel : ∀ k < 64, ∀ j < 128, slim (128 * k + j) = true := by decide +kernel

theorem dichotomy (a : Shore) : wt a ≤ 3 ∨ wt (missed a) ≤ 3 := by
  let m := Nat.ofBits a
  have hm : m < 8192 := lt_of_lt_of_eq (Nat.ofBits_lt_two_pow a) (by norm_num)
  have h := panel (m/128) (by omega) (m%128) (by omega)
  rw [Nat.div_add_mod] at h
  have read : readBits m = a := funext fun i => Nat.testBit_ofBits_lt a i.val i.isLt
  simpa only [slim,read,Bool.or_eq_true,decide_eq_true_eq] using h

end PEqualNP.Outside.L_meta_18810
