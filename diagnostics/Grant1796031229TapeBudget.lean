import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_32582.TapeBudget

/-- P = prefix length + 2. The expanded graph has m+1 ≤ P², one lazy
step reads w+1 bits, and the remaining independent lift choices use k bits. -/
theorem budget (P m b w d k : Nat) (hp : 4≤P) (hgraph : m+1≤P^2)
    (hb : b≤P) (hw : w≤m+1) (hd : d≤2*(m+1)) (hk : k≤P) :
    (w+1)*(4*d*m*(m+1)^3*(2*(b+m+1)))+k ≤ P^18 := by
  have sq : P≤P^2 := by nlinarith
  have hm : m≤P^2 := by omega
  have slot : d≤2*P^2 := by omega
  have width : w+1≤2*P^2 := by omega
  have block : b+m+1≤2*P^2 := by omega
  have upper : (w+1)*(4*d*m*(m+1)^3*(2*(b+m+1))) ≤
      (2*P^2)*(4*(2*P^2)*P^2*(P^2)^3*(2*(2*P^2))) := by
    gcongr <;> assumption
  have eq : (2*P^2)*(4*(2*P^2)*P^2*(P^2)^3*(2*(2*P^2))) = 64*P^14 := by ring
  rw [eq] at upper
  have pu : P≤P^14 := by
    calc P = P^1 := by simp
         _ ≤ P^14 := Nat.pow_le_pow_right (by omega) (by omega)
  have large : 65≤P^4 := by
    have h := Nat.pow_le_pow_left hp 4
    norm_num at h
    omega
  calc
    _ ≤ 65*P^14 := by omega
    _ ≤ P^4*P^14 := Nat.mul_le_mul_right _ large
    _ = P^18 := by ring

end PEqualNP.Outside.L_meta_32582.TapeBudget
