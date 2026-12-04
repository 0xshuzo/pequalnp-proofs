import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_239_aux.ReflectedBinomial
noncomputable section
set_option maxHeartbeats 0

def moment (a b u v : ℝ) (j : ℕ) := a*u^j+b*v^j
def minor (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  y k*y (k+2)*y (k+4) - y k*(y (k+3))^2 - (y (k+1))^2*y (k+4)
    + 2*y (k+1)*y (k+2)*y (k+3) - (y (k+2))^3

theorem twoNodes (a b u v : ℝ) (k : ℕ) : minor (moment a b u v) k=0 := by
  simp only [minor,moment,pow_add]
  ring

def recovered (x : ℝ) : ℕ → ℝ
  | 0 => (1 : ℝ)
  | 1 => (1 : ℝ) + (1 : ℝ) * x^1
  | 2 => (1 : ℝ) + ((10 : ℝ)/3) * x^1 + ((-5 : ℝ)/3) * x^2
  | 3 => (1 : ℝ) + (7 : ℝ) * x^1 + ((-35 : ℝ)/3) * x^2 + ((161 : ℝ)/9) * x^3
  | 4 => (1 : ℝ) + (12 : ℝ) * x^1 + (-42 : ℝ) * x^2 + ((644 : ℝ)/3) * x^3 + ((-1069 : ℝ)/3) * x^4
  | 5 => (1 : ℝ) + ((55 : ℝ)/3) * x^1 + (-110 : ℝ) * x^2 + ((3542 : ℝ)/3) * x^3 + ((-58795 : ℝ)/9) * x^4 + ((106073 : ℝ)/9) * x^5
  | _ => 0

def expected (x : ℝ) : ℕ → ℝ
  | 0 => (6 : ℝ)
  | 1 => (60 : ℝ) + (60 : ℝ) * x^1
  | 2 => (546 : ℝ) + (1260 : ℝ) * x^1 + (210 : ℝ) * x^2
  | 3 => (4920 : ℝ) + (19656 : ℝ) * x^1 + (7560 : ℝ) * x^2 + (504 : ℝ) * x^3
  | 4 => (44286 : ℝ) + (270600 : ℝ) * x^1 + (180180 : ℝ) * x^2 + (27720 : ℝ) * x^3 + (990 : ℝ) * x^4
  | 5 => (398580 : ℝ) + (3454308 : ℝ) * x^1 + (3517800 : ℝ) * x^2 + (936936 : ℝ) * x^3 + (77220 : ℝ) * x^4 + (1716 : ℝ) * x^5
  | _ => 0

/-- Ordinary derivatives of the cube of an odd series at degrees 3,5,...,13. -/
def cubeRow (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 6 * y 0 * y 0 * y 0
  | 1 => 60 * y 0 * y 0 * y 1
  | 2 => 126 * y 0 * y 0 * y 2 + 420 * y 0 * y 1 * y 1
  | 3 => 216 * y 0 * y 0 * y 3 + 3024 * y 0 * y 1 * y 2 + 1680 * y 1 * y 1 * y 1
  | 4 => 330 * y 0 * y 0 * y 4 + 7920 * y 0 * y 1 * y 3 + 8316 * y 0 * y 2 * y 2 + 27720 * y 1 * y 1 * y 2
  | 5 => 468 * y 0 * y 0 * y 5 + 17160 * y 0 * y 1 * y 4 + 61776 * y 0 * y 2 * y 3 + 102960 * y 1 * y 1 * y 3 + 216216 * y 1 * y 2 * y 2
  | _ => 0

theorem obstruction (x a b u v : ℝ) (fit : ∀ k, k ≤ 5 → moment a b u v k = recovered x k) : x = 0 := by
  have agree (k : ℕ) (hk : k≤1) : minor (moment a b u v) k = minor (recovered x) k := by
    unfold minor
    rw [fit k (by omega), fit (k+1) (by omega), fit (k+2) (by omega),
      fit (k+3) (by omega), fit (k+4) (by omega)]
  have e0 := (agree 0 (by decide)).symm.trans (twoNodes a b u v 0)
  have e1 := (agree 1 (by decide)).symm.trans (twoNodes a b u v 1)
  have identity : x^3 = (((54988594986861 : ℝ)/10404127744000) + ((-529457978596707 : ℝ)/2601031936000) * x^1 + ((47492398679571 : ℝ)/26010319360) * x^2 + ((-27311332981309101 : ℝ)/5202063872000) * x^3 + ((35891524139906979 : ℝ)/10404127744000) * x^4 + ((3119129014777407 : ℝ)/1040412774400) * x^5) * minor (recovered x) 0 + (((-56085905334861 : ℝ)/10404127744000) + ((49888014553683 : ℝ)/2080825548800) * x^1 + ((-134599645034127 : ℝ)/5202063872000) * x^2) * minor (recovered x) 1 := by
    norm_num [minor,recovered] <;> ring
  rw [e0,e1] at identity
  simpa using identity

theorem cubicRows (x a b u v : ℝ) (unit : moment a b u v 0=1)
    (rows : ∀ k, k≤5 → cubeRow (moment a b u v) k=expected x k) : x=0 := by
  apply obstruction x a b u v
  have h0 : moment a b u v 0 = recovered x 0 := by simpa [recovered] using unit
  have h1 : moment a b u v 1 = recovered x 1 := by
    have base := rows 1 (by decide)
    simp only [cubeRow, expected, h0] at base
    norm_num [recovered] at base ⊢
    linear_combination (1 / {3*(2*i+3)*(2*i+2)} : ℝ) * base
  have h2 : moment a b u v 2 = recovered x 2 := by
    have base := rows 2 (by decide)
    simp only [cubeRow, expected, h0, h1] at base
    norm_num [recovered] at base ⊢
    linear_combination (1 / {3*(2*i+3)*(2*i+2)} : ℝ) * base
  have h3 : moment a b u v 3 = recovered x 3 := by
    have base := rows 3 (by decide)
    simp only [cubeRow, expected, h0, h1, h2] at base
    norm_num [recovered] at base ⊢
    linear_combination (1 / {3*(2*i+3)*(2*i+2)} : ℝ) * base
  have h4 : moment a b u v 4 = recovered x 4 := by
    have base := rows 4 (by decide)
    simp only [cubeRow, expected, h0, h1, h2, h3] at base
    norm_num [recovered] at base ⊢
    linear_combination (1 / {3*(2*i+3)*(2*i+2)} : ℝ) * base
  have h5 : moment a b u v 5 = recovered x 5 := by
    have base := rows 5 (by decide)
    simp only [cubeRow, expected, h0, h1, h2, h3, h4] at base
    norm_num [recovered] at base ⊢
    linear_combination (1 / {3*(2*i+3)*(2*i+2)} : ℝ) * base
  intro k hk
  interval_cases k <;> assumption
end
end PEqualNP.Outside.L_gct_239_aux.ReflectedBinomial
