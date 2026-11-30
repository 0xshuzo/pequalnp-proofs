import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_32582.Pointwise

/-- A reciprocal-polynomial one-step energy loss halves the energy in D steps.
The proof telescopes the losses and uses no real logarithms. -/
theorem block (E : ℕ → ℝ) (D : ℕ) (hD : 0<D)
    (nn : ∀ t, 0≤E t)
    (loss : ∀ t, E (t+1) + D * E (t+1) ≤ D * E t) (t : ℕ) :
    2 * E (t+D) ≤ E t := by
  have dr : (0:ℝ)<D := by exact_mod_cast hD
  have mono : Antitone E := antitone_nat_of_succ_le (fun j => by
    have h := loss j
    exact le_of_mul_le_mul_left (by linarith [nn (j+1)] : (D:ℝ)*E (j+1)≤D*E j) dr)
  have accum : ∀ j, j≤D → j * E (t+D) + D * E (t+j) ≤ D * E t := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h := ih (by omega)
      have hl := loss (t+j)
      have ht : E (t+D) ≤ E (t+j+1) := mono (by omega)
      simp only [Nat.cast_succ, add_mul, one_mul, Nat.add_succ]
      linarith
  have h := accum D le_rfl
  exact le_of_mul_le_mul_left (by linarith : (D:ℝ) * (2*E (t+D)) ≤ D * E t) dr

theorem blocks (E : ℕ → ℝ) (D : ℕ) (half : ∀ t, 2*E (t+D) ≤ E t) (j : ℕ) :
    (2:ℝ)^j * E (D*j) ≤ E 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Nat.mul_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (half (D*j)) (by positivity)).trans ih

/-- The exact two-sided natural-number inequalities used in the posting follow
from a squared mass discrepancy bounded by 1, including tapes outside a prefix. -/
theorem integerWindow (b Z tapes mass : ℕ) (hb : 1 ≤ b)
    (h : ((b:ℝ)*((Z:ℝ)*mass-tapes))^2 ≤ (tapes:ℝ)^2) :
    (b-1)*tapes ≤ b*Z*mass ∧ b*Z*mass ≤ (b+1)*tapes := by
  let d : ℝ := (b:ℝ)*((Z:ℝ)*mass-tapes)
  change d^2≤(tapes:ℝ)^2 at h
  have t0 : (0:ℝ)≤tapes := by positivity
  have low : -(tapes:ℝ) ≤ d := by
    by_contra! hlt
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < (tapes:ℝ)-d by linarith)]
  have high : d ≤ (tapes:ℝ) := by
    by_contra! hlt
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < d + (tapes:ℝ) by linarith)]
  dsimp [d] at low high
  constructor
  · have hc : (((b-1:ℕ):ℝ)) = (b:ℝ)-1 := by rw [Nat.cast_sub hb]; norm_num
    exact_mod_cast (show (((b-1:ℕ):ℝ)) * tapes ≤ (b:ℝ)*Z*mass by rw [hc]; linarith)
  · exact_mod_cast (show (b:ℝ)*Z*mass ≤ ((b:ℝ)+1)*tapes by linarith)

end PEqualNP.Outside.L_meta_32582.Pointwise
namespace PEqualNP.Outside.L_meta_32582.Pointwise

theorem small_energy (m b D : Nat) (E : Nat → ℝ) (nn : ∀ t, 0≤E t)
    (half : ∀ t, 2*E (t+D) ≤ E t) (start : E 0 ≤ (2:ℝ)^(2*m)) :
    (b:ℝ)^2 * E (D*(2*m+2*b)) ≤ 1 := by
  let t := D*(2*m+2*b)
  have h := (blocks E D half (2*m+2*b)).trans start
  rw [pow_add] at h
  have h1 : (2:ℝ)^(2*b) * E t ≤ 1 := by
    have hmul : (2:ℝ)^(2*m) * ((2:ℝ)^(2*b) * E t) ≤ (2:ℝ)^(2*m) * 1 := by
      simpa [t,mul_assoc] using h
    exact le_of_mul_le_mul_left hmul (by positivity)
  have base : (b:ℝ) ≤ 2^b := by
    exact_mod_cast (Nat.le_of_lt (show b<2^b from Nat.lt_two_pow_self))
  have sq : (b:ℝ)^2 ≤ (2:ℝ)^(2*b) := by
    rw [Nat.mul_comm 2 b,pow_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr base) (show 0 ≤ (b:ℝ)+2^b by positivity)]
  exact (mul_le_mul_of_nonneg_right sq (nn t)).trans h1

/-- A fixed polynomial walk length suffices uniformly for every fiber.
Here E is the sum of squares of the normalized relative discrepancies. -/
theorem profile_window (m b D Z tapes mass : Nat) (E : Nat → ℝ)
    (hb : 1≤b) (hD : 0<D) (nn : ∀t, 0≤E t)
    (loss : ∀ t, E (t+1) + D*E (t+1) ≤ D*E t)
    (start : E 0 ≤ (2:ℝ)^(2*m))
    (point : ((Z:ℝ)*mass-tapes)^2 ≤ (tapes:ℝ)^2 * E (D*(2*m+2*b))) :
    (b-1)*tapes ≤ b*Z*mass ∧ b*Z*mass ≤ (b+1)*tapes := by
  apply integerWindow _ _ _ _ hb
  have small := small_energy m b D E nn (block E D hD nn loss) start
  calc
    _ = (b:ℝ)^2 * ((Z:ℝ)*mass-tapes)^2 := mul_pow _ _ _
    _ ≤ (b:ℝ)^2 * ((tapes:ℝ)^2 * E (D*(2*m+2*b))) :=
      mul_le_mul_of_nonneg_left point (sq_nonneg _)
    _ = (tapes:ℝ)^2 * ((b:ℝ)^2 * E (D*(2*m+2*b))) := by ring
    _ ≤ (tapes:ℝ)^2 * 1 := mul_le_mul_of_nonneg_left small (sq_nonneg _)
    _ = _ := mul_one _

end PEqualNP.Outside.L_meta_32582.Pointwise
