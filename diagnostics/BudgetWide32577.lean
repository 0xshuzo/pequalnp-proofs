import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_32577.Budget

/-- Uniform number of fair bits for all deletion stages, independent walks and
median-tree leaves. H^{-1} is the target per-stage mixing accuracy. -/
theorem budget (P b a m slots width leaves : Nat) (hp : 4≤P)
    (hb : b≤P) (ha : a≤P) (hm : m+1≤P^3)
    (hs : slots≤2*(m+1)) (hw : width≤m+1) (hl : leaves≤4*a^2) :
    let H := 64*b*(m+1)
    let rolls := 64*(m+1)*H^2
    let time := 4*slots*(3*m)^2*(m+1)^7*(2*(H+m+1))
    leaves*m*rolls*time*(width+1) ≤ P^80 := by
  dsimp only
  have pm : m≤P^3 := by omega
  have pp : P^3≤P^4 := Nat.pow_le_pow_right (by omega) (by omega)
  have leaf : leaves≤4*P^2 := hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2))
  have slot : slots≤2*P^3 := by omega
  have width' : width+1≤2*P^3 := by omega
  have acc : 64*b*(m+1) ≤ 64*P^4 := by
    calc _ ≤ 64*P*P^3 := by gcongr
         _ = _ := by ring
  have plus : 64*b*(m+1)+m+1≤65*P^4 := by omega
  have upper :
      leaves*m*(64*(m+1)*(64*b*(m+1))^2)*
        (4*slots*(3*m)^2*(m+1)^7*(2*(64*b*(m+1)+m+1)))*(width+1) ≤
      (4*P^2)*P^3*(64*P^3*(64*P^4)^2)*
        (4*(2*P^3)*(3*P^3)^2*(P^3)^7*(2*(65*P^4)))*(2*P^3) := by
    gcongr <;> assumption
  have norm : (4*P^2)*P^3*(64*P^3*(64*P^4)^2)*
        (4*(2*P^3)*(3*P^3)^2*(P^3)^7*(2*(65*P^4)))*(2*P^3) =
       19629342720*P^53 := by ring
  have big : 19629342720≤P^27 := by
    have hh := Nat.pow_le_pow_left hp 27
    norm_num at hh
    omega
  calc
    _ ≤ _ := upper
    _ = _ := norm
    _ ≤ P^27*P^53 := Nat.mul_le_mul_right _ big
    _ = _ := by ring

end PEqualNP.Outside.L_meta_32577.Budget
