import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_32582.TapeStep
open scoped BigOperators

variable {S A T : Type*}

def grouped (p : A → Equiv.Perm S) (s : T → S) (y : S) :
    {q : A×T // p q.1 (s q.2) = y} ≃
      Σ a : A, {t : T // s t = (p a).symm y} where
  toFun q := ⟨q.val.1,q.val.2, (p q.val.1).eq_symm_apply.mpr q.property⟩
  invFun q := ⟨(q.1,q.2.val), (p q.1).eq_symm_apply.mp q.2.property⟩
  left_inv := by rintro ⟨⟨a,t⟩,h⟩; rfl
  right_inv := by rintro ⟨a,t,h⟩; rfl

theorem recurrence [Fintype A] [Finite T] (p : A → Equiv.Perm S) (s : T → S) (y : S) :
    Nat.card {q : A×T // p q.1 (s q.2)=y} =
      ∑ a : A, Nat.card {t : T // s t=(p a).symm y} := by
  classical
  rw [Nat.card_congr (grouped p s y),Nat.card_sigma]

def lazyAction (p : A → Equiv.Perm S) (a : Bool × A) : Equiv.Perm S :=
  if a.1 then p a.2 else Equiv.refl S

theorem lazy_recurrence [Fintype A] [Finite T] (p : A → Equiv.Perm S)
    (s : T → S) (y : S) (rev : ∀ a, (p a).symm y = p a y) :
    Nat.card {q : (Bool×A)×T // lazyAction p q.1 (s q.2)=y} =
      ∑ a : A, (Nat.card {t : T // s t=y} + Nat.card {t : T // s t=p a y}) := by
  classical
  rw [recurrence, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [lazyAction, if_neg (by decide : ¬(false = true)), ↓reduceIte, Equiv.refl_symm, Equiv.refl_apply, rev]
  rw [Finset.sum_add_distrib]
  omega

/-- Exact normalized relative discrepancies obey the arithmetic averaging
operation. The idle and active alternatives each consume equally many tapes. -/
theorem normalized [Fintype A] [Nonempty A] (N n : ℝ) (hn : n≠0)
    (m : S → ℝ) (p : A → S → S) (y : S) (m' : ℝ)
    (h : m' = ∑ a : A, (m y + m (p a y))) :
    N*m' / (2*(Fintype.card A:ℝ)*n) - 1 =
      (∑ a : A, ((N*m y/n-1)+(N*m (p a y)/n-1))) / (2*(Fintype.card A:ℝ)) := by
  classical
  have hp : (Fintype.card A:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [h]
  have lin (a:A) : (N*m y/n-1)+(N*m (p a y)/n-1) =
      (N/n)*(m y+m (p a y))-2 := by ring
  simp_rw [lin]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp
  <;> ring

end PEqualNP.Outside.L_meta_32582.TapeStep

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


namespace PEqualNP.Outside.L_meta_32577.Variance
open scoped BigOperators

theorem total_pair_variance {S : Type*} [Fintype S] (f : S → ℝ)
    (centered : ∑ s, f s = 0) :
    ∑ s : S, ∑ t : S, (f s-f t)^2 = 2*(Fintype.card S : ℝ)*∑ s, (f s)^2 := by
  classical
  have ep (s t : S) : (f s-f t)^2 = f s^2 + f t^2 - (2*f s)*f t := by ring
  have row (s : S) : (∑ t : S, (f s-f t)^2) =
      (Fintype.card S : ℝ) * (f s)^2 + ∑ t : S, (f t)^2 := by
    calc
      _ = ∑ t : S, (f s^2 + f t^2 - (2*f s)*f t) :=
        Finset.sum_congr rfl (fun t _ => ep s t)
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, centered]
        simp [nsmul_eq_mul]
  simp_rw [row]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [nsmul_eq_mul] <;> ring

theorem sum_permuted_square {S : Type*} [Fintype S] (p : Equiv.Perm S) (f : S → ℝ) :
    ∑ s : S, f (p s)^2 = ∑ s : S, f s^2 :=
  Equiv.sum_comp p (fun s => f s^2)

noncomputable def meanStep {S A : Type*} [Fintype A] (p : A → Equiv.Perm S) (f : S → ℝ) (s : S) : ℝ :=
  (∑ a : A, (f s + f (p a s))) / (2*(Fintype.card A : ℝ))

theorem local_jensen {S A : Type*} [Fintype A] [Nonempty A]
    (p : A → Equiv.Perm S) (f : S → ℝ) (s : S) :
    4*(Fintype.card A : ℝ)*(meanStep p f s)^2 ≤ ∑ a : A, (f s+f (p a s))^2 := by
  have hp : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A)
    (fun _ => (1:ℝ)) (fun a => f s+f (p a s))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hs
  unfold meanStep
  rw [div_pow]
  field_simp [ne_of_gt hp]
  nlinarith [mul_nonneg (le_of_lt hp) (sub_nonneg.mpr hs)]

set_option maxHeartbeats 1500000 in
theorem energy_step {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (p : A → Equiv.Perm S) (f : S → ℝ) :
    (4*(Fintype.card A : ℝ)) * (∑ s : S, (meanStep p f s)^2) +
    (∑ s : S, ∑ a : A, (f s-f (p a s))^2) ≤
    (4*(Fintype.card A : ℝ)) * ∑ s : S, (f s)^2 := by
  classical
  have loc (s : S) :
      4*(Fintype.card A : ℝ)*(meanStep p f s)^2 + (∑ a : A, (f s-f (p a s))^2) ≤
        ∑ a : A, (2*f s^2+2*f (p a s)^2) := by
    calc
      _ ≤ (∑ a : A, (f s+f (p a s))^2) + ∑ a : A, (f s-f (p a s))^2 :=
        add_le_add (local_jensen p f s) (le_refl (∑ a : A, (f s-f (p a s))^2))
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        ring
  have summ := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => loc s)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at summ
  refine summ.trans_eq ?_
  rw [Finset.sum_comm]
  have fixed (a : A) : (∑ s : S, (2*f s^2+2*f (p a s)^2)) = 4 * ∑ s : S, f s^2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_permuted_square]
    ring
  simp_rw [fixed]
  simp [nsmul_eq_mul]
  <;> ring

end PEqualNP.Outside.L_meta_32577.Variance

namespace PEqualNP.Outside.Sampler32582
open scoped BigOperators
open PEqualNP.Outside.L_meta_32582 PEqualNP.Outside.L_meta_32577

universe u
def Tape (A : Type u) : Nat → Type u
  | 0 => PUnit
  | t+1 => (Bool × A) × Tape A t

instance [Finite A] (t : Nat) : Finite (Tape A t) := by
  induction t with
  | zero => unfold Tape; infer_instance
  | succ t ih => letI := ih; exact (inferInstance : Finite ((Bool × A) × Tape A t))

instance [Nonempty A] (t : Nat) : Nonempty (Tape A t) := by
  induction t with
  | zero => exact ⟨PUnit.unit⟩
  | succ t ih => letI := ih; exact (inferInstance : Nonempty ((Bool × A) × Tape A t))

def draw {S A : Type*} (p : A → Equiv.Perm S) (initial : S) :
    (t : Nat) → Tape A t → S
  | 0, _ => initial
  | t+1, q => TapeStep.lazyAction p q.1 (draw p initial t q.2)

noncomputable def mass {S A : Type*} (p : A → Equiv.Perm S) (start : S)
    (t : Nat) (y : S) := Nat.card {q : Tape A t // draw p start t q = y}

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

theorem normalize (p : A → Equiv.Perm S) (start : S) (t : Nat) :
    ∑ y, mass p start t y = Nat.card (Tape A t) := by
  classical
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv (draw p start t))
  rwa [Nat.card_sigma] at h

noncomputable def density (p : A → Equiv.Perm S) (start : S) (t : Nat) (y : S) : ℝ :=
  (Fintype.card S : ℝ) * mass p start t y / Nat.card (Tape A t) - 1

theorem center (p : A → Equiv.Perm S) (start : S) (t : Nat) :
    ∑ y, density p start t y = 0 := by
  classical
  have ht : (Nat.card (Tape A t) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hs : (∑ y, (mass p start t y : ℝ)) = Nat.card (Tape A t) := by
    exact_mod_cast normalize p start t
  have form (y : S) : density p start t y =
      ((Fintype.card S : ℝ)/Nat.card (Tape A t))*mass p start t y-1 := by unfold density; ring
  simp_rw [form]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,hs]
  simp [ht]

set_option maxHeartbeats 1400000 in
theorem next (p : A → Equiv.Perm S) (start : S)
    (rev : ∀ a y, (p a).symm y=p a y) (t : Nat) (y : S) :
    density p start (t+1) y = Variance.meanStep p (density p start t) y := by
  classical
  have hs : mass p start (t+1) y = ∑ a, (mass p start t y+mass p start t (p a y)) :=
    TapeStep.lazy_recurrence p (draw p start t) y (fun a => rev a y)
  have ht : Nat.card (Tape A (t+1)) = 2*Fintype.card A*Nat.card (Tape A t) := by
    change Nat.card ((Bool × A) × Tape A t) = _
    rw [Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool,
      Nat.card_eq_fintype_card (α:=A)]
  have hn : (Nat.card (Tape A t) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold density Variance.meanStep
  rw [ht]
  push_cast
  have hr : (mass p start (t+1) y : ℝ)=∑a,((mass p start t y:ℝ)+mass p start t (p a y)) := by
    exact_mod_cast hs
  exact TapeStep.normalized (Fintype.card S) (Nat.card (Tape A t)) hn
    (fun s => (mass p start t s:ℝ)) (fun a s => p a s) y (mass p start (t+1) y) hr

noncomputable def energy (p : A → Equiv.Perm S) (start : S) (t : Nat) : ℝ :=
  ∑ y, (density p start t y)^2

theorem energyNN (p : A → Equiv.Perm S) (start : S) (t : Nat) : 0 ≤ energy p start t :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem energyStart (p : A → Equiv.Perm S) (start : S) (m : Nat)
    (hs : Fintype.card S ≤ 2^m) : energy p start 0 ≤ (2:ℝ)^(2*(2*m)) := by
  classical
  letI : Nonempty S := ⟨start⟩
  have hc : 1 ≤ Fintype.card S := Fintype.card_pos
  have ht : Nat.card (Tape A 0)=1 := by change Nat.card PUnit=1; simp
  have each (y : S) : (density p start 0 y)^2 ≤ (Fintype.card S : ℝ)^2 := by
    have hm : mass p start 0 y ≤ 1 := by
      rw [←ht]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hr : (mass p start 0 y : ℝ)≤1 := by exact_mod_cast hm
    have hz : (0:ℝ)≤mass p start 0 y := by positivity
    have hc' : (1:ℝ)≤Fintype.card S := by exact_mod_cast hc
    have h1 : 0 ≤ (Fintype.card S:ℝ)*mass p start 0 y := by positivity
    have h2 := mul_le_mul_of_nonneg_left hr (show (0:ℝ)≤Fintype.card S by positivity)
    simp [density,ht]
    nlinarith [mul_nonneg (show 0≤(Fintype.card S:ℝ) - ((Fintype.card S:ℝ)*mass p start 0 y-1) by linarith)
      (show 0≤(Fintype.card S:ℝ) + ((Fintype.card S:ℝ)*mass p start 0 y-1) by linarith)]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => each y)
  have hp : (Fintype.card S : ℝ)≤(2:ℝ)^m := by exact_mod_cast hs
  calc
    energy p start 0 ≤ ∑ _ : S, (Fintype.card S : ℝ)^2 := sum
    _ = (Fintype.card S : ℝ)^3 := by simp [nsmul_eq_mul]; ring
    _ ≤ ((2:ℝ)^m)^3 := by gcongr
    _ ≤ (2:ℝ)^(2*(2*m)) := by
      rw [←pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem energyPoint (p : A → Equiv.Perm S) (start : S) (t : Nat) (y : S) :
    ((Fintype.card S:ℝ)*mass p start t y-Nat.card (Tape A t))^2 ≤
      (Nat.card (Tape A t):ℝ)^2*energy p start t := by
  classical
  have one := Finset.single_le_sum (s:=Finset.univ) (f:=fun s => (density p start t s)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  have ht : (Nat.card (Tape A t) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have he : (Fintype.card S:ℝ)*mass p start t y-Nat.card (Tape A t) =
      (Nat.card (Tape A t):ℝ)*density p start t y := by unfold density; field_simp
  rw [he,mul_pow]
  exact mul_le_mul_of_nonneg_left one (sq_nonneg _)

theorem walkWindow (p : A → Equiv.Perm S) (start : S)
    (rev : ∀ a y, (p a).symm y=p a y) (m b G : Nat)
    (size : Fintype.card S ≤ 2^m) (hb : 1≤b) (hg : 0<G)
    (gap : ∀ f : S→ℝ, (∑ s, f s=0) →
      (∑s,(f s)^2) ≤ G*∑s,∑a,(f s-f (p a s))^2) (y : S) :
    let D := 4*Fintype.card A*G
    let t := D*(2*(2*m)+2*b)
    (b-1)*Nat.card (Tape A t) ≤ b*Fintype.card S*mass p start t y ∧
    b*Fintype.card S*mass p start t y ≤ (b+1)*Nat.card (Tape A t) := by
  classical
  let D := 4*Fintype.card A*G
  have hd : 0<D := by dsimp [D]; positivity
  apply Pointwise.profile_window (2*m) b D _ _ _ (energy p start)
    hb hd (energyNN p start) _ (energyStart p start m size) (energyPoint p start _ y)
  intro t
  have nv := Variance.energy_step p (density p start t)
  simp_rw [←next p start rev t] at nv
  have charge := gap _ (center p start t)
  have nn : 0 ≤ ∑s,∑a,(density p start t s-density p start t (p a s))^2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  change 4*(Fintype.card A:ℝ)*energy p start (t+1) + _ ≤ 4*(Fintype.card A:ℝ)*energy p start t at nv
  change energy p start t ≤ _ at charge
  have slots : (0:ℝ)<Fintype.card A := by exact_mod_cast Fintype.card_pos
  have mono : energy p start (t+1) ≤ energy p start t :=
    le_of_mul_le_mul_left (by linarith : (4*(Fintype.card A:ℝ))*energy p start (t+1)≤
      (4*(Fintype.card A:ℝ))*energy p start t) (by positivity)
  have use := mul_le_mul_of_nonneg_left nv (show (0:ℝ)≤G by positivity)
  dsimp [D]
  push_cast
  nlinarith

end PEqualNP.Outside.Sampler32582
