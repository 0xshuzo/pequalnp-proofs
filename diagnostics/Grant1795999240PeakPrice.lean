import PEqualNP.Defs

namespace PEqualNP.Outside.PeakPrice
open Finset
open scoped BigOperators
def peak (d : ℕ) := d*d+40*d+200
def denominator (d : ℕ) := (peak d)^2+16*d^4
def tariff (d : ℕ) := 100000-2913*d

private theorem table (d : Fin 246) :
    tariff d.val * denominator d.val ≤ 100000 * (peak d.val)^2 := by
  revert d
  decide +kernel

theorem localFee (d : ℕ) (h : d ≤ 245) (v : ℝ)
    (project : ((peak d : ℕ) : ℝ)^2 ≤ v*(denominator d : ℝ)) :
    100000 - 2913*(d : ℝ) ≤ 100000*v := by
  have n := table ⟨d,by omega⟩
  change tariff d * denominator d ≤ 100000*(peak d)^2 at n
  have nr : (tariff d : ℝ)*(denominator d : ℝ) ≤ 100000*((peak d : ℕ) : ℝ)^2 := by exact_mod_cast n
  have nu : 100000 ≤ tariff d + 2913*d := by unfold tariff; omega
  have ru : (100000:ℝ) ≤ (tariff d : ℝ)+2913*(d : ℝ) := by exact_mod_cast nu
  have posN : 0 < denominator d := by unfold denominator peak; positivity
  have pos : (0:ℝ) < denominator d := by exact_mod_cast posN
  have bound : (tariff d : ℝ) ≤ 100000*v := by
    apply le_of_mul_le_mul_right _ pos
    nlinarith only [nr,project]
  linarith

theorem seventeen (d : Fin 17 → ℕ) (v : Fin 17 → ℝ) (mass : ∑ i, d i ≤ 240)
    (project : ∀ i, ((peak (d i) : ℕ) : ℝ)^2 ≤ v i*(denominator (d i) : ℝ)) :
    10 < ∑ i, v i := by
  have le (i : Fin 17) : d i ≤ 245 := by
    have := Finset.single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have total := Finset.sum_le_sum (s:=univ) (fun (i : Fin 17) _ => localFee (d i) (le i) (v i) (project i))
  have m : (∑ i, (d i : ℝ)) ≤ 240 := by exact_mod_cast mass
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at total
  norm_num at total
  linarith

theorem offDiagonal (d h : ℝ) (lo : 0 ≤ h) (hi : h ≤ d) :
    (2*(d-2*h)^2-d^2)^2 ≤ d^4 := by
  have u : 0 ≤ h*(d-h) := mul_nonneg lo (by linarith)
  have p : 0 ≤ (d-2*h)^2 := sq_nonneg _
  have a : -d^2 ≤ 2*(d-2*h)^2-d^2 := by linarith
  have b : 2*(d-2*h)^2-d^2 ≤ d^2 := by nlinarith only [u]
  nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
end PEqualNP.Outside.PeakPrice
