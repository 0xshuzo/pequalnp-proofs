import PEqualNP.Gct.Helpers.Sigma4Space

open Finset
namespace PEqualNP.Outside.L_gct_230.Orthogonal
noncomputable section
abbrev E := Fin 4 × Fin 4 → ℂ
def base : E := fun p => if p.1 = p.2 then 2 else 1
def f (v : E) : ℂ := Matrix.permanent (Matrix.of fun (i j : Fin 4) => base (i,j) + v (i,j))

def lin (v : E) : ℂ :=
  16 * v (0, 0) +
  11 * v (0, 1) +
  11 * v (0, 2) +
  11 * v (0, 3) +
  11 * v (1, 0) +
  16 * v (1, 1) +
  11 * v (1, 2) +
  11 * v (1, 3) +
  11 * v (2, 0) +
  11 * v (2, 1) +
  16 * v (2, 2) +
  11 * v (2, 3) +
  11 * v (3, 0) +
  11 * v (3, 1) +
  11 * v (3, 2) +
  16 * v (3, 3)

def quad (v : E) : ℂ :=
  5 * v (0, 0) * v (1, 1) +
  3 * v (0, 0) * v (1, 2) +
  3 * v (0, 0) * v (1, 3) +
  3 * v (0, 0) * v (2, 1) +
  5 * v (0, 0) * v (2, 2) +
  3 * v (0, 0) * v (2, 3) +
  3 * v (0, 0) * v (3, 1) +
  3 * v (0, 0) * v (3, 2) +
  5 * v (0, 0) * v (3, 3) +
  5 * v (0, 1) * v (1, 0) +
  3 * v (0, 1) * v (1, 2) +
  3 * v (0, 1) * v (1, 3) +
  3 * v (0, 1) * v (2, 0) +
  3 * v (0, 1) * v (2, 2) +
  2 * v (0, 1) * v (2, 3) +
  3 * v (0, 1) * v (3, 0) +
  2 * v (0, 1) * v (3, 2) +
  3 * v (0, 1) * v (3, 3) +
  3 * v (0, 2) * v (1, 0) +
  3 * v (0, 2) * v (1, 1) +
  2 * v (0, 2) * v (1, 3) +
  5 * v (0, 2) * v (2, 0) +
  3 * v (0, 2) * v (2, 1) +
  3 * v (0, 2) * v (2, 3) +
  3 * v (0, 2) * v (3, 0) +
  2 * v (0, 2) * v (3, 1) +
  3 * v (0, 2) * v (3, 3) +
  3 * v (0, 3) * v (1, 0) +
  3 * v (0, 3) * v (1, 1) +
  2 * v (0, 3) * v (1, 2) +
  3 * v (0, 3) * v (2, 0) +
  2 * v (0, 3) * v (2, 1) +
  3 * v (0, 3) * v (2, 2) +
  5 * v (0, 3) * v (3, 0) +
  3 * v (0, 3) * v (3, 1) +
  3 * v (0, 3) * v (3, 2) +
  3 * v (1, 0) * v (2, 1) +
  3 * v (1, 0) * v (2, 2) +
  2 * v (1, 0) * v (2, 3) +
  3 * v (1, 0) * v (3, 1) +
  2 * v (1, 0) * v (3, 2) +
  3 * v (1, 0) * v (3, 3) +
  3 * v (1, 1) * v (2, 0) +
  5 * v (1, 1) * v (2, 2) +
  3 * v (1, 1) * v (2, 3) +
  3 * v (1, 1) * v (3, 0) +
  3 * v (1, 1) * v (3, 2) +
  5 * v (1, 1) * v (3, 3) +
  3 * v (1, 2) * v (2, 0) +
  5 * v (1, 2) * v (2, 1) +
  3 * v (1, 2) * v (2, 3) +
  2 * v (1, 2) * v (3, 0) +
  3 * v (1, 2) * v (3, 1) +
  3 * v (1, 2) * v (3, 3) +
  2 * v (1, 3) * v (2, 0) +
  3 * v (1, 3) * v (2, 1) +
  3 * v (1, 3) * v (2, 2) +
  3 * v (1, 3) * v (3, 0) +
  5 * v (1, 3) * v (3, 1) +
  3 * v (1, 3) * v (3, 2) +
  2 * v (2, 0) * v (3, 1) +
  3 * v (2, 0) * v (3, 2) +
  3 * v (2, 0) * v (3, 3) +
  2 * v (2, 1) * v (3, 0) +
  3 * v (2, 1) * v (3, 2) +
  3 * v (2, 1) * v (3, 3) +
  3 * v (2, 2) * v (3, 0) +
  3 * v (2, 2) * v (3, 1) +
  5 * v (2, 2) * v (3, 3) +
  3 * v (2, 3) * v (3, 0) +
  3 * v (2, 3) * v (3, 1) +
  5 * v (2, 3) * v (3, 2)

def cub (v : E) : ℂ :=
  2 * v (0, 0) * v (1, 1) * v (2, 2) +
  v (0, 0) * v (1, 1) * v (2, 3) +
  v (0, 0) * v (1, 1) * v (3, 2) +
  2 * v (0, 0) * v (1, 1) * v (3, 3) +
  2 * v (0, 0) * v (1, 2) * v (2, 1) +
  v (0, 0) * v (1, 2) * v (2, 3) +
  v (0, 0) * v (1, 2) * v (3, 1) +
  v (0, 0) * v (1, 2) * v (3, 3) +
  v (0, 0) * v (1, 3) * v (2, 1) +
  v (0, 0) * v (1, 3) * v (2, 2) +
  2 * v (0, 0) * v (1, 3) * v (3, 1) +
  v (0, 0) * v (1, 3) * v (3, 2) +
  v (0, 0) * v (2, 1) * v (3, 2) +
  v (0, 0) * v (2, 1) * v (3, 3) +
  v (0, 0) * v (2, 2) * v (3, 1) +
  2 * v (0, 0) * v (2, 2) * v (3, 3) +
  v (0, 0) * v (2, 3) * v (3, 1) +
  2 * v (0, 0) * v (2, 3) * v (3, 2) +
  2 * v (0, 1) * v (1, 0) * v (2, 2) +
  v (0, 1) * v (1, 0) * v (2, 3) +
  v (0, 1) * v (1, 0) * v (3, 2) +
  2 * v (0, 1) * v (1, 0) * v (3, 3) +
  2 * v (0, 1) * v (1, 2) * v (2, 0) +
  v (0, 1) * v (1, 2) * v (2, 3) +
  v (0, 1) * v (1, 2) * v (3, 0) +
  v (0, 1) * v (1, 2) * v (3, 3) +
  v (0, 1) * v (1, 3) * v (2, 0) +
  v (0, 1) * v (1, 3) * v (2, 2) +
  2 * v (0, 1) * v (1, 3) * v (3, 0) +
  v (0, 1) * v (1, 3) * v (3, 2) +
  v (0, 1) * v (2, 0) * v (3, 2) +
  v (0, 1) * v (2, 0) * v (3, 3) +
  v (0, 1) * v (2, 2) * v (3, 0) +
  v (0, 1) * v (2, 2) * v (3, 3) +
  v (0, 1) * v (2, 3) * v (3, 0) +
  v (0, 1) * v (2, 3) * v (3, 2) +
  2 * v (0, 2) * v (1, 0) * v (2, 1) +
  v (0, 2) * v (1, 0) * v (2, 3) +
  v (0, 2) * v (1, 0) * v (3, 1) +
  v (0, 2) * v (1, 0) * v (3, 3) +
  2 * v (0, 2) * v (1, 1) * v (2, 0) +
  v (0, 2) * v (1, 1) * v (2, 3) +
  v (0, 2) * v (1, 1) * v (3, 0) +
  v (0, 2) * v (1, 1) * v (3, 3) +
  v (0, 2) * v (1, 3) * v (2, 0) +
  v (0, 2) * v (1, 3) * v (2, 1) +
  v (0, 2) * v (1, 3) * v (3, 0) +
  v (0, 2) * v (1, 3) * v (3, 1) +
  v (0, 2) * v (2, 0) * v (3, 1) +
  2 * v (0, 2) * v (2, 0) * v (3, 3) +
  v (0, 2) * v (2, 1) * v (3, 0) +
  v (0, 2) * v (2, 1) * v (3, 3) +
  2 * v (0, 2) * v (2, 3) * v (3, 0) +
  v (0, 2) * v (2, 3) * v (3, 1) +
  v (0, 3) * v (1, 0) * v (2, 1) +
  v (0, 3) * v (1, 0) * v (2, 2) +
  2 * v (0, 3) * v (1, 0) * v (3, 1) +
  v (0, 3) * v (1, 0) * v (3, 2) +
  v (0, 3) * v (1, 1) * v (2, 0) +
  v (0, 3) * v (1, 1) * v (2, 2) +
  2 * v (0, 3) * v (1, 1) * v (3, 0) +
  v (0, 3) * v (1, 1) * v (3, 2) +
  v (0, 3) * v (1, 2) * v (2, 0) +
  v (0, 3) * v (1, 2) * v (2, 1) +
  v (0, 3) * v (1, 2) * v (3, 0) +
  v (0, 3) * v (1, 2) * v (3, 1) +
  v (0, 3) * v (2, 0) * v (3, 1) +
  2 * v (0, 3) * v (2, 0) * v (3, 2) +
  v (0, 3) * v (2, 1) * v (3, 0) +
  v (0, 3) * v (2, 1) * v (3, 2) +
  2 * v (0, 3) * v (2, 2) * v (3, 0) +
  v (0, 3) * v (2, 2) * v (3, 1) +
  v (1, 0) * v (2, 1) * v (3, 2) +
  v (1, 0) * v (2, 1) * v (3, 3) +
  v (1, 0) * v (2, 2) * v (3, 1) +
  v (1, 0) * v (2, 2) * v (3, 3) +
  v (1, 0) * v (2, 3) * v (3, 1) +
  v (1, 0) * v (2, 3) * v (3, 2) +
  v (1, 1) * v (2, 0) * v (3, 2) +
  v (1, 1) * v (2, 0) * v (3, 3) +
  v (1, 1) * v (2, 2) * v (3, 0) +
  2 * v (1, 1) * v (2, 2) * v (3, 3) +
  v (1, 1) * v (2, 3) * v (3, 0) +
  2 * v (1, 1) * v (2, 3) * v (3, 2) +
  v (1, 2) * v (2, 0) * v (3, 1) +
  v (1, 2) * v (2, 0) * v (3, 3) +
  v (1, 2) * v (2, 1) * v (3, 0) +
  2 * v (1, 2) * v (2, 1) * v (3, 3) +
  v (1, 2) * v (2, 3) * v (3, 0) +
  2 * v (1, 2) * v (2, 3) * v (3, 1) +
  v (1, 3) * v (2, 0) * v (3, 1) +
  v (1, 3) * v (2, 0) * v (3, 2) +
  v (1, 3) * v (2, 1) * v (3, 0) +
  2 * v (1, 3) * v (2, 1) * v (3, 2) +
  v (1, 3) * v (2, 2) * v (3, 0) +
  2 * v (1, 3) * v (2, 2) * v (3, 1)

def top4 (v : E) : ℂ :=
  v (0, 0) * v (1, 1) * v (2, 2) * v (3, 3) +
  v (0, 0) * v (1, 1) * v (2, 3) * v (3, 2) +
  v (0, 0) * v (1, 2) * v (2, 1) * v (3, 3) +
  v (0, 0) * v (1, 2) * v (2, 3) * v (3, 1) +
  v (0, 0) * v (1, 3) * v (2, 1) * v (3, 2) +
  v (0, 0) * v (1, 3) * v (2, 2) * v (3, 1) +
  v (0, 1) * v (1, 0) * v (2, 2) * v (3, 3) +
  v (0, 1) * v (1, 0) * v (2, 3) * v (3, 2) +
  v (0, 1) * v (1, 2) * v (2, 0) * v (3, 3) +
  v (0, 1) * v (1, 2) * v (2, 3) * v (3, 0) +
  v (0, 1) * v (1, 3) * v (2, 0) * v (3, 2) +
  v (0, 1) * v (1, 3) * v (2, 2) * v (3, 0) +
  v (0, 2) * v (1, 0) * v (2, 1) * v (3, 3) +
  v (0, 2) * v (1, 0) * v (2, 3) * v (3, 1) +
  v (0, 2) * v (1, 1) * v (2, 0) * v (3, 3) +
  v (0, 2) * v (1, 1) * v (2, 3) * v (3, 0) +
  v (0, 2) * v (1, 3) * v (2, 0) * v (3, 1) +
  v (0, 2) * v (1, 3) * v (2, 1) * v (3, 0) +
  v (0, 3) * v (1, 0) * v (2, 1) * v (3, 2) +
  v (0, 3) * v (1, 0) * v (2, 2) * v (3, 1) +
  v (0, 3) * v (1, 1) * v (2, 0) * v (3, 2) +
  v (0, 3) * v (1, 1) * v (2, 2) * v (3, 0) +
  v (0, 3) * v (1, 2) * v (2, 0) * v (3, 1) +
  v (0, 3) * v (1, 2) * v (2, 1) * v (3, 0)

theorem taylor (v : E) (c : ℂ) : f (c • v) =
    65 + c * lin v + c^2 * quad v + c^3 * cub v + c^4 * top4 v := by
  simp [f, PEqualNP.Gct.Helpers.Sigma4Space.permanent_four, base, lin, quad, cub, top4]
  <;> ring

theorem firstTwo (L : Submodule ℂ E) (h : ∀ v ∈ L, f v = 65) (v : E) (hv : v ∈ L) :
    lin v = 0 ∧ quad v = 0 := by
  have eqn (c : ℂ) := (taylor v c).symm.trans (h (c • v) (L.smul_mem c hv))
  have h1 := eqn 1
  have hm := eqn (-1)
  have h2 := eqn 2
  have hn := eqn (-2)
  constructor
  · linear_combination (8 * h1 - 8 * hm - h2 + hn) / 12
  · linear_combination (16 * h1 + 16 * hm - h2 - hn) / 24

def kern (p q : Fin 4 × Fin 4) : ℂ :=
  (![![![![0, 0, 0, 0], ![0, 5, 3, 3], ![0, 3, 5, 3], ![0, 3, 3, 5]] q.1 q.2, ![![0, 0, 0, 0], ![5, 0, 3, 3], ![3, 0, 3, 2], ![3, 0, 2, 3]] q.1 q.2, ![![0, 0, 0, 0], ![3, 3, 0, 2], ![5, 3, 0, 3], ![3, 2, 0, 3]] q.1 q.2, ![![0, 0, 0, 0], ![3, 3, 2, 0], ![3, 2, 3, 0], ![5, 3, 3, 0]] q.1 q.2], ![![![0, 5, 3, 3], ![0, 0, 0, 0], ![0, 3, 3, 2], ![0, 3, 2, 3]] q.1 q.2, ![![5, 0, 3, 3], ![0, 0, 0, 0], ![3, 0, 5, 3], ![3, 0, 3, 5]] q.1 q.2, ![![3, 3, 0, 2], ![0, 0, 0, 0], ![3, 5, 0, 3], ![2, 3, 0, 3]] q.1 q.2, ![![3, 3, 2, 0], ![0, 0, 0, 0], ![2, 3, 3, 0], ![3, 5, 3, 0]] q.1 q.2], ![![![0, 3, 5, 3], ![0, 3, 3, 2], ![0, 0, 0, 0], ![0, 2, 3, 3]] q.1 q.2, ![![3, 0, 3, 2], ![3, 0, 5, 3], ![0, 0, 0, 0], ![2, 0, 3, 3]] q.1 q.2, ![![5, 3, 0, 3], ![3, 5, 0, 3], ![0, 0, 0, 0], ![3, 3, 0, 5]] q.1 q.2, ![![3, 2, 3, 0], ![2, 3, 3, 0], ![0, 0, 0, 0], ![3, 3, 5, 0]] q.1 q.2], ![![![0, 3, 3, 5], ![0, 3, 2, 3], ![0, 2, 3, 3], ![0, 0, 0, 0]] q.1 q.2, ![![3, 0, 2, 3], ![3, 0, 3, 5], ![2, 0, 3, 3], ![0, 0, 0, 0]] q.1 q.2, ![![3, 2, 0, 3], ![2, 3, 0, 3], ![3, 3, 0, 5], ![0, 0, 0, 0]] q.1 q.2, ![![5, 3, 3, 0], ![3, 5, 3, 0], ![3, 3, 5, 0], ![0, 0, 0, 0]] q.1 q.2]] p.1 p.2)

def polar : E →ₗ[ℂ] Module.Dual ℂ E :=
  LinearMap.mk₂ ℂ (fun t u => ∑ p, (∑ q, kern p q * t q) * u p)
    (fun x y z => by simp [mul_add, sum_add_distrib, add_mul])
    (fun c x y => by simp [mul_left_comm _ c, ← mul_sum, mul_assoc])
    (fun x y z => by simp [mul_add, sum_add_distrib])
    (fun c x y => by simp [mul_left_comm _ c, ← mul_sum])

theorem pol (v w : E) : polar v w = quad (v+w) - quad v - quad w := by
  change (∑ p, (∑ q, kern p q * v q) * w p) = _
  simp [quad, Fintype.sum_prod_type, Fin.sum_univ_four, kern]
  <;> ring

theorem euler (v : E) : polar v base = 3 * lin v := by
  change (∑ p, (∑ q, kern p q * v q) * base p) = _
  simp [base, lin, Fintype.sum_prod_type, Fin.sum_univ_four, kern]
  <;> ring

theorem polar_apply (v w : E) : polar v w = ∑ a, (∑ q, kern a q * v q) * w a := rfl

set_option maxHeartbeats 5000000 in
theorem nd : Function.Injective polar := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h (p : Fin 4 × Fin 4) : (∑ q, kern p q * v q) = 0 := by
    have hp : polar v (Pi.single p 1) = 0 := by rw [hv]; rfl
    rw [polar_apply] at hp
    simpa [Pi.single_apply] using hp

  have a0 := h (0, 0)
  have a1 := h (0, 1)
  have a2 := h (0, 2)
  have a3 := h (0, 3)
  have a4 := h (1, 0)
  have a5 := h (1, 1)
  have a6 := h (1, 2)
  have a7 := h (1, 3)
  have a8 := h (2, 0)
  have a9 := h (2, 1)
  have a10 := h (2, 2)
  have a11 := h (2, 3)
  have a12 := h (3, 0)
  have a13 := h (3, 1)
  have a14 := h (3, 2)
  have a15 := h (3, 3)
  simp [Fintype.sum_prod_type, Fin.sum_univ_four, kern] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · change v (0, 0) = 0
    linear_combination ((20) * a0 + (-124) * a1 + (-124) * a2 + (-124) * a3 + (-124) * a4 + (89) * a5 + (83) * a6 + (83) * a7 + (-124) * a8 + (83) * a9 + (89) * a10 + (83) * a11 + (-124) * a12 + (83) * a13 + (83) * a14 + (89) * a15) / 2829
  · change v (0, 1) = 0
    linear_combination ((-1364) * a0 + (9938) * a1 + (-4920) * a2 + (-4920) * a3 + (-4207) * a4 + (-1364) * a5 + (3567) * a6 + (3567) * a7 + (3567) * a8 + (-4920) * a9 + (913) * a10 + (968) * a11 + (3567) * a12 + (-4920) * a13 + (968) * a14 + (913) * a15) / 31119
  · change v (0, 2) = 0
    linear_combination ((-1364) * a0 + (-4920) * a1 + (9938) * a2 + (-4920) * a3 + (3567) * a4 + (913) * a5 + (-4920) * a6 + (968) * a7 + (-4207) * a8 + (3567) * a9 + (-1364) * a10 + (3567) * a11 + (3567) * a12 + (968) * a13 + (-4920) * a14 + (913) * a15) / 31119
  · change v (0, 3) = 0
    linear_combination ((-1364) * a0 + (-4920) * a1 + (-4920) * a2 + (9938) * a3 + (3567) * a4 + (913) * a5 + (968) * a6 + (-4920) * a7 + (3567) * a8 + (968) * a9 + (913) * a10 + (-4920) * a11 + (-4207) * a12 + (3567) * a13 + (3567) * a14 + (-1364) * a15) / 31119
  · change v (1, 0) = 0
    linear_combination ((-1364) * a0 + (-4207) * a1 + (3567) * a2 + (3567) * a3 + (9938) * a4 + (-1364) * a5 + (-4920) * a6 + (-4920) * a7 + (-4920) * a8 + (3567) * a9 + (913) * a10 + (968) * a11 + (-4920) * a12 + (3567) * a13 + (968) * a14 + (913) * a15) / 31119
  · change v (1, 1) = 0
    linear_combination ((89) * a0 + (-124) * a1 + (83) * a2 + (83) * a3 + (-124) * a4 + (20) * a5 + (-124) * a6 + (-124) * a7 + (83) * a8 + (-124) * a9 + (89) * a10 + (83) * a11 + (83) * a12 + (-124) * a13 + (83) * a14 + (89) * a15) / 2829
  · change v (1, 2) = 0
    linear_combination ((913) * a0 + (3567) * a1 + (-4920) * a2 + (968) * a3 + (-4920) * a4 + (-1364) * a5 + (9938) * a6 + (-4920) * a7 + (3567) * a8 + (-4207) * a9 + (-1364) * a10 + (3567) * a11 + (968) * a12 + (3567) * a13 + (-4920) * a14 + (913) * a15) / 31119
  · change v (1, 3) = 0
    linear_combination ((913) * a0 + (3567) * a1 + (968) * a2 + (-4920) * a3 + (-4920) * a4 + (-1364) * a5 + (-4920) * a6 + (9938) * a7 + (968) * a8 + (3567) * a9 + (913) * a10 + (-4920) * a11 + (3567) * a12 + (-4207) * a13 + (3567) * a14 + (-1364) * a15) / 31119
  · change v (2, 0) = 0
    linear_combination ((-1364) * a0 + (3567) * a1 + (-4207) * a2 + (3567) * a3 + (-4920) * a4 + (913) * a5 + (3567) * a6 + (968) * a7 + (9938) * a8 + (-4920) * a9 + (-1364) * a10 + (-4920) * a11 + (-4920) * a12 + (968) * a13 + (3567) * a14 + (913) * a15) / 31119
  · change v (2, 1) = 0
    linear_combination ((913) * a0 + (-4920) * a1 + (3567) * a2 + (968) * a3 + (3567) * a4 + (-1364) * a5 + (-4207) * a6 + (3567) * a7 + (-4920) * a8 + (9938) * a9 + (-1364) * a10 + (-4920) * a11 + (968) * a12 + (-4920) * a13 + (3567) * a14 + (913) * a15) / 31119
  · change v (2, 2) = 0
    linear_combination ((89) * a0 + (83) * a1 + (-124) * a2 + (83) * a3 + (83) * a4 + (89) * a5 + (-124) * a6 + (83) * a7 + (-124) * a8 + (-124) * a9 + (20) * a10 + (-124) * a11 + (83) * a12 + (83) * a13 + (-124) * a14 + (89) * a15) / 2829
  · change v (2, 3) = 0
    linear_combination ((913) * a0 + (968) * a1 + (3567) * a2 + (-4920) * a3 + (968) * a4 + (913) * a5 + (3567) * a6 + (-4920) * a7 + (-4920) * a8 + (-4920) * a9 + (-1364) * a10 + (9938) * a11 + (3567) * a12 + (3567) * a13 + (-4207) * a14 + (-1364) * a15) / 31119
  · change v (3, 0) = 0
    linear_combination ((-1364) * a0 + (3567) * a1 + (3567) * a2 + (-4207) * a3 + (-4920) * a4 + (913) * a5 + (968) * a6 + (3567) * a7 + (-4920) * a8 + (968) * a9 + (913) * a10 + (3567) * a11 + (9938) * a12 + (-4920) * a13 + (-4920) * a14 + (-1364) * a15) / 31119
  · change v (3, 1) = 0
    linear_combination ((913) * a0 + (-4920) * a1 + (968) * a2 + (3567) * a3 + (3567) * a4 + (-1364) * a5 + (3567) * a6 + (-4207) * a7 + (968) * a8 + (-4920) * a9 + (913) * a10 + (3567) * a11 + (-4920) * a12 + (9938) * a13 + (-4920) * a14 + (-1364) * a15) / 31119
  · change v (3, 2) = 0
    linear_combination ((913) * a0 + (968) * a1 + (-4920) * a2 + (3567) * a3 + (968) * a4 + (913) * a5 + (-4920) * a6 + (3567) * a7 + (3567) * a8 + (3567) * a9 + (-1364) * a10 + (-4207) * a11 + (-4920) * a12 + (-4920) * a13 + (9938) * a14 + (-1364) * a15) / 31119
  · change v (3, 3) = 0
    linear_combination ((89) * a0 + (83) * a1 + (83) * a2 + (-124) * a3 + (83) * a4 + (89) * a5 + (83) * a6 + (-124) * a7 + (83) * a8 + (83) * a9 + (89) * a10 + (-124) * a11 + (-124) * a12 + (-124) * a13 + (-124) * a14 + (20) * a15) / 2829


theorem symmH (x y : E) : polar x y=polar y x := by rw [pol,pol,add_comm x y]; ring

theorem blockBound (n : ℕ) (L : Submodule ℂ E) (level : ∀ t∈L, f t=65)
    (normals : (Fin n → ℂ) →ₗ[ℂ] E)
    (hL : ∀u∈L, ∀w, polar u (normals w)=0)
    (hB : ∀w, polar base (normals w)=0)
    (indep : ∀ w, (∀ a, polar (normals w) (normals a)=0) → w=0) : 2*Module.finrank ℂ L+n+1≤16 := by
  let embed : ((L × ℂ) × (Fin n → ℂ)) →ₗ[ℂ] E :=
    { toFun := fun u => (u.1.1 : E) + u.1.2 • base + normals u.2
      map_add' := by
        rintro ⟨⟨l,c⟩,w⟩ ⟨⟨m,d⟩,u⟩
        change ((l:E)+(m:E))+(c+d) • base+normals (w+u)=_
        rw [add_smul,map_add]; abel
      map_smul' := by
        intro k
        rintro ⟨⟨l,c⟩,w⟩
        change k • (l:E)+(k*c) • base+normals (k • w)=k • ((l:E)+c • base+normals w)
        simp [smul_add,smul_smul] }
  have bb : polar base base = 780 := by rw [euler]; norm_num [lin,base]
  have zbase (l : L) : polar (l:E) base = 0 := by rw [euler,(firstTwo L level l l.2).1,mul_zero]
  have inj : Function.Injective embed := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨⟨l,c⟩,w⟩ eq
    change (l:E)+c • base+normals w=0 at eq
    have wz : w=0 := by
      apply indep
      intro a
      have z := congrArg (fun v : E => polar v (normals a)) eq
      simpa [map_add,map_smul,hL l l.2,hB] using z
    subst w
    have zz := congrArg (fun v : E => polar v base) eq
    have cc : c*(780:ℂ)=0 := by simpa [map_add,map_smul,zbase,bb] using zz
    have cz : c=0 := (mul_eq_zero.mp cc).resolve_right (by norm_num)
    subst c
    have el : (l:E)=0 := by simpa using eq
    have ell : l=0 := Subtype.ext el
    subst l
    rfl
  let U := LinearMap.range embed
  have ud : Module.finrank ℂ U=Module.finrank ℂ L+1+n := by
    rw [LinearMap.finrank_range_of_inj inj]
    simp [Module.finrank_prod,Module.finrank_fin_fun]
  have orth (t : L) : polar t∈U.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).2
    rintro _ ⟨⟨⟨s,c⟩,w⟩,rfl⟩
    change polar (t:E) ((s:E)+c • base+normals w)=0
    have pair : polar (t:E) (s:E)=0 := by
      rw [pol,(firstTwo L level _ (L.add_mem t.2 s.2)).2,
        (firstTwo L level _ t.2).2,(firstTwo L level _ s.2).2]; ring
    simp [map_add,map_smul,pair,zbase,hL t t.2]
  have inject : Function.Injective ((polar.domRestrict L).codRestrict U.dualAnnihilator orth) :=
    fun a b e => Subtype.ext (nd (congrArg Subtype.val e))
  have hi := LinearMap.finrank_le_finrank_of_injective inject
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have dimE : Module.finrank ℂ E=16 := by rw [Module.finrank_fintype_fun_eq_card];rfl
  omega

theorem sixNormals (L : Submodule ℂ E) (level : ∀ t∈L, f t=65) (six : Module.finrank ℂ L=6)
    (normals : (Fin 4 → ℂ) →ₗ[ℂ] E)
    (hL : ∀u∈L, ∀w, polar u (normals w)=0)
    (hB : ∀w, polar base (normals w)=0)
    (indep : ∀ w, (∀ a, polar (normals w) (normals a)=0) → w=0) : False := by
  have b := blockBound 4 L level normals hL hB indep
  omega

end
end PEqualNP.Outside.L_gct_230.Orthogonal

namespace PEqualNP.Outside.L_gct_230.Tile

def coeff : Fin 16 → Fin 16 → ℤ :=
  ![![15708, -375386, -375386, -375386, -375386, 213048, 216634, 216634, -375386, 216634, 213048, 216634, -375386, 216634, 216634, 213048], ![-375386, 2573507, -1289573, -1289573, -1104193, -375386, 917047, 917047, 917047, -1289573, 216634, 241307, 917047, -1289573, 241307, 216634], ![-375386, -1289573, 2573507, -1289573, 917047, 216634, -1289573, 241307, -1104193, 917047, -375386, 917047, 917047, 241307, -1289573, 216634], ![-375386, -1289573, -1289573, 2573507, 917047, 216634, 241307, -1289573, 917047, 241307, 216634, -1289573, -1104193, 917047, 917047, -375386], ![-375386, -1104193, 917047, 917047, 2573507, -375386, -1289573, -1289573, -1289573, 917047, 216634, 241307, -1289573, 917047, 241307, 216634], ![213048, -375386, 216634, 216634, -375386, 15708, -375386, -375386, 216634, -375386, 213048, 216634, 216634, -375386, 216634, 213048], ![216634, 917047, -1289573, 241307, -1289573, -375386, 2573507, -1289573, 917047, -1104193, -375386, 917047, 241307, 917047, -1289573, 216634], ![216634, 917047, 241307, -1289573, -1289573, -375386, -1289573, 2573507, 241307, 917047, 216634, -1289573, 917047, -1104193, 917047, -375386], ![-375386, 917047, -1104193, 917047, -1289573, 216634, 917047, 241307, 2573507, -1289573, -375386, -1289573, -1289573, 241307, 917047, 216634], ![216634, -1289573, 917047, 241307, 917047, -375386, -1104193, 917047, -1289573, 2573507, -375386, -1289573, 241307, -1289573, 917047, 216634], ![213048, 216634, -375386, 216634, 216634, 213048, -375386, 216634, -375386, -375386, 15708, -375386, 216634, 216634, -375386, 213048], ![216634, 241307, 917047, -1289573, 241307, 216634, 917047, -1289573, -1289573, -1289573, -375386, 2573507, 917047, 917047, -1104193, -375386], ![-375386, 917047, 917047, -1104193, -1289573, 216634, 241307, 917047, -1289573, 241307, 216634, 917047, 2573507, -1289573, -1289573, -375386], ![216634, -1289573, 241307, 917047, 917047, -375386, 917047, -1104193, 241307, -1289573, 216634, 917047, -1289573, 2573507, -1289573, -375386], ![216634, 241307, -1289573, 917047, 241307, 216634, -1289573, 917047, 917047, 917047, -375386, -1104193, -1289573, -1289573, 2573507, -375386], ![213048, 216634, 216634, -375386, 216634, 213048, 216634, -375386, 216634, 216634, 213048, -375386, -375386, -375386, -375386, 15708]]

def fourDet {R : Type*} [CommRing R] (m : Fin 4 → Fin 4 → R) : R :=
  m 0 0*m 1 1*m 2 2*m 3 3 - m 0 0*m 1 1*m 2 3*m 3 2 - m 0 0*m 1 2*m 2 1*m 3 3 + m 0 0*m 1 2*m 2 3*m 3 1 + m 0 0*m 1 3*m 2 1*m 3 2 - m 0 0*m 1 3*m 2 2*m 3 1 - m 0 1*m 1 0*m 2 2*m 3 3 + m 0 1*m 1 0*m 2 3*m 3 2 + m 0 1*m 1 2*m 2 0*m 3 3 - m 0 1*m 1 2*m 2 3*m 3 0 - m 0 1*m 1 3*m 2 0*m 3 2 + m 0 1*m 1 3*m 2 2*m 3 0 + m 0 2*m 1 0*m 2 1*m 3 3 - m 0 2*m 1 0*m 2 3*m 3 1 - m 0 2*m 1 1*m 2 0*m 3 3 + m 0 2*m 1 1*m 2 3*m 3 0 + m 0 2*m 1 3*m 2 0*m 3 1 - m 0 2*m 1 3*m 2 1*m 3 0 - m 0 3*m 1 0*m 2 1*m 3 2 + m 0 3*m 1 0*m 2 2*m 3 1 + m 0 3*m 1 1*m 2 0*m 3 2 - m 0 3*m 1 1*m 2 2*m 3 0 - m 0 3*m 1 2*m 2 0*m 3 1 + m 0 3*m 1 2*m 2 1*m 3 0

def minor (a b c d : Fin 16) : Fin 4 → Fin 4 → ℤ :=
  fun i j => coeff (![a,b,c,d] i) (![a,b,c,d] j)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem finiteMinors : ∀ a b : Fin 16, a<b → ∀ c : Fin 16, b<c →
    ∀ d : Fin 16, c<d → fourDet (minor a b c d) ≠ 0 := by decide +kernel

theorem nonsingular (m : Fin 4 → Fin 4 → ℂ) (w : Fin 4 → ℂ)
    (det : fourDet m ≠ 0) (z : ∀ i, ∑ j : Fin 4, m i j * w j = 0) : w=0 := by
  have e0 := z 0
  have e1 := z 1
  have e2 := z 2
  have e3 := z 3
  simp only [Fin.sum_univ_four] at e0 e1 e2 e3
  funext j
  fin_cases j
  · change w 0=0
    apply (mul_eq_zero.mp (show fourDet m * w 0 = 0 from ?_)).resolve_left det
    unfold fourDet
    linear_combination (m 1 1*m 2 2*m 3 3 - m 1 1*m 2 3*m 3 2 - m 1 2*m 2 1*m 3 3 + m 1 2*m 2 3*m 3 1 + m 1 3*m 2 1*m 3 2 - m 1 3*m 2 2*m 3 1) * e0 - (m 0 1*m 2 2*m 3 3 - m 0 1*m 2 3*m 3 2 - m 0 2*m 2 1*m 3 3 + m 0 2*m 2 3*m 3 1 + m 0 3*m 2 1*m 3 2 - m 0 3*m 2 2*m 3 1) * e1 + (m 0 1*m 1 2*m 3 3 - m 0 1*m 1 3*m 3 2 - m 0 2*m 1 1*m 3 3 + m 0 2*m 1 3*m 3 1 + m 0 3*m 1 1*m 3 2 - m 0 3*m 1 2*m 3 1) * e2 - (m 0 1*m 1 2*m 2 3 - m 0 1*m 1 3*m 2 2 - m 0 2*m 1 1*m 2 3 + m 0 2*m 1 3*m 2 1 + m 0 3*m 1 1*m 2 2 - m 0 3*m 1 2*m 2 1) * e3
  · change w 1=0
    apply (mul_eq_zero.mp (show fourDet m * w 1 = 0 from ?_)).resolve_left det
    unfold fourDet
    linear_combination  - (m 1 0*m 2 2*m 3 3 - m 1 0*m 2 3*m 3 2 - m 1 2*m 2 0*m 3 3 + m 1 2*m 2 3*m 3 0 + m 1 3*m 2 0*m 3 2 - m 1 3*m 2 2*m 3 0) * e0 + (m 0 0*m 2 2*m 3 3 - m 0 0*m 2 3*m 3 2 - m 0 2*m 2 0*m 3 3 + m 0 2*m 2 3*m 3 0 + m 0 3*m 2 0*m 3 2 - m 0 3*m 2 2*m 3 0) * e1 - (m 0 0*m 1 2*m 3 3 - m 0 0*m 1 3*m 3 2 - m 0 2*m 1 0*m 3 3 + m 0 2*m 1 3*m 3 0 + m 0 3*m 1 0*m 3 2 - m 0 3*m 1 2*m 3 0) * e2 + (m 0 0*m 1 2*m 2 3 - m 0 0*m 1 3*m 2 2 - m 0 2*m 1 0*m 2 3 + m 0 2*m 1 3*m 2 0 + m 0 3*m 1 0*m 2 2 - m 0 3*m 1 2*m 2 0) * e3
  · change w 2=0
    apply (mul_eq_zero.mp (show fourDet m * w 2 = 0 from ?_)).resolve_left det
    unfold fourDet
    linear_combination (m 1 0*m 2 1*m 3 3 - m 1 0*m 2 3*m 3 1 - m 1 1*m 2 0*m 3 3 + m 1 1*m 2 3*m 3 0 + m 1 3*m 2 0*m 3 1 - m 1 3*m 2 1*m 3 0) * e0 - (m 0 0*m 2 1*m 3 3 - m 0 0*m 2 3*m 3 1 - m 0 1*m 2 0*m 3 3 + m 0 1*m 2 3*m 3 0 + m 0 3*m 2 0*m 3 1 - m 0 3*m 2 1*m 3 0) * e1 + (m 0 0*m 1 1*m 3 3 - m 0 0*m 1 3*m 3 1 - m 0 1*m 1 0*m 3 3 + m 0 1*m 1 3*m 3 0 + m 0 3*m 1 0*m 3 1 - m 0 3*m 1 1*m 3 0) * e2 - (m 0 0*m 1 1*m 2 3 - m 0 0*m 1 3*m 2 1 - m 0 1*m 1 0*m 2 3 + m 0 1*m 1 3*m 2 0 + m 0 3*m 1 0*m 2 1 - m 0 3*m 1 1*m 2 0) * e3
  · change w 3=0
    apply (mul_eq_zero.mp (show fourDet m * w 3 = 0 from ?_)).resolve_left det
    unfold fourDet
    linear_combination  - (m 1 0*m 2 1*m 3 2 - m 1 0*m 2 2*m 3 1 - m 1 1*m 2 0*m 3 2 + m 1 1*m 2 2*m 3 0 + m 1 2*m 2 0*m 3 1 - m 1 2*m 2 1*m 3 0) * e0 + (m 0 0*m 2 1*m 3 2 - m 0 0*m 2 2*m 3 1 - m 0 1*m 2 0*m 3 2 + m 0 1*m 2 2*m 3 0 + m 0 2*m 2 0*m 3 1 - m 0 2*m 2 1*m 3 0) * e1 - (m 0 0*m 1 1*m 3 2 - m 0 0*m 1 2*m 3 1 - m 0 1*m 1 0*m 3 2 + m 0 1*m 1 2*m 3 0 + m 0 2*m 1 0*m 3 1 - m 0 2*m 1 1*m 3 0) * e2 + (m 0 0*m 1 1*m 2 2 - m 0 0*m 1 2*m 2 1 - m 0 1*m 1 0*m 2 2 + m 0 1*m 1 2*m 2 0 + m 0 2*m 1 0*m 2 1 - m 0 2*m 1 1*m 2 0) * e3

theorem complexMinor (a b c d : Fin 16) (ab : a<b) (bc : b<c) (cd : c<d) :
    fourDet (fun i j => (minor a b c d i j : ℂ)) ≠ 0 := by
  have h := finiteMinors a b ab c bc d cd
  have hh : ((fourDet (minor a b c d) : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h
  simpa only [fourDet,Int.cast_add,Int.cast_sub,Int.cast_mul] using hh

end PEqualNP.Outside.L_gct_230.Tile

namespace PEqualNP.Outside.L_gct_230.Orthogonal
noncomputable section
open PEqualNP.Outside.L_gct_230.Tile
open Finset

def slot (s : Fin 16) : Fin 4 × Fin 4 := (⟨s.val/4,by omega⟩,⟨s.val%4,by omega⟩)
def index (p : Fin 4 × Fin 4) : Fin 16 := ⟨4*p.1.val+p.2.val,by omega⟩

theorem index_slot (s : Fin 16) : index (slot s)=s := by apply Fin.ext; dsimp [slot,index]; omega

def normal (s : Fin 16) : E := fun p => (coeff (index p) s : ℂ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem against (v : E) (s : Fin 16) : polar v (normal s)=8090940*v (slot s)-31119*base (slot s)*lin v := by
  rw [polar_apply]
  fin_cases s <;>
    norm_num [normal,coeff,kern,Fin.sum_univ_four,Fintype.sum_prod_type,index,slot,base,lin] <;> ring

def normalFamily (s : Fin 4 → Fin 16) : (Fin 4 → ℂ) →ₗ[ℂ] E where
  toFun w := ∑ j : Fin 4, w j • normal (s j)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum,smul_smul]

theorem basisNormal (s : Fin 4 → Fin 16) (i : Fin 4) :
    normalFamily s (Pi.single i 1)=normal (s i) := by
  fin_cases i <;> simp [normalFamily,Fin.sum_univ_four,Pi.single_apply]

theorem firstFamily (v : E) (s : Fin 4 → Fin 16) (w : Fin 4 → ℂ) :
    polar v (normalFamily s w)=∑ j : Fin 4, w j * polar v (normal (s j)) := by
  simp [normalFamily,map_sum,map_smul]

theorem baseNormal (s : Fin 16) : polar base (normal s)=0 := by
  rw [against]
  have z : lin base = 260 := by norm_num [lin,base]
  rw [z];ring

theorem cannotFreeze (L : Submodule ℂ E) (level : ∀ t∈L, f t=65) (six : Module.finrank ℂ L=6)
    (a b c d : Fin 16) (ab : a<b) (bc : b<c) (cd : c<d)
    (fixed : ∀t∈L, ∀j : Fin 4, t (slot (![a,b,c,d] j))=0) : False := by
  let s : Fin 4 → Fin 16 := ![a,b,c,d]
  have hb (w : Fin 4 → ℂ) : polar base (normalFamily s w) = 0 := by
    simp [firstFamily,baseNormal]
  refine sixNormals L level six (normalFamily s) ?_ hb ?_
  · intro t ht w
    have frozen : ∀j, t (slot (s j))=0 := fixed t ht
    simp [firstFamily,against,(firstTwo L level t ht).1,frozen]
  · intro w z
    apply nonsingular (fun i j => (minor a b c d i j : ℂ)) w (complexMinor a b c d ab bc cd)
    have zlin : lin (normalFamily s w)=0 := by
      have e := euler (normalFamily s w)
      rw [symmH, hb] at e
      linear_combination -e/3
    intro i
    have h := z (Pi.single i 1)
    rw [basisNormal,against,zlin,mul_zero,sub_zero] at h
    have k : normalFamily s w (slot (s i))=0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
    simpa [normalFamily,Finset.sum_apply,normal,index_slot,minor,s,mul_comm] using k

end
end PEqualNP.Outside.L_gct_230.Orthogonal
