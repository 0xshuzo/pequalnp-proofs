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
namespace PEqualNP.Outside.Sweep32577
open Finset
variable {E : Type*} [DecidableEq E]

def frontier (N : E → Finset E) (U T : Finset E) : Finset E :=
  (U \ T) ∩ T.biUnion N

theorem mem_front {N : E → Finset E} {U T : Finset E} {x : E} :
    x∈frontier N U T ↔ x∈U ∧ x∉T ∧ ∃ y∈T,x∈N y := by
  simp [frontier,and_assoc]

theorem front_insert (N : E → Finset E) (U T : Finset E) (x : E) :
    frontier N U (insert x T) ⊆ (frontier N U T).erase x ∪ ((N x∩U) \ T) := by
  intro j hj
  obtain ⟨ju,jout,y,yt,jy⟩ := mem_front.mp hj
  have ne : j≠x := fun eq => jout (eq ▸ Finset.mem_insert_self _ _)
  have jt : j∉T := fun t => jout (Finset.mem_insert_of_mem t)
  rcases Finset.mem_insert.mp yt with eq|old
  · subst y
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨jy,ju⟩,jt⟩))
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨ne,mem_front.mpr ⟨ju,jt,y,old,jy⟩⟩))

noncomputable def pick (N : E→Finset E) (U T : Finset E) : Option E :=
  if h : (frontier N U T).Nonempty then some h.choose else
  if h : (U \ T).Nonempty then some h.choose else none

noncomputable def sweepSet (N : E→Finset E) (U : Finset E) : Nat → Finset E
  | 0 => ∅
  | k+1 => match pick N U (sweepSet N U k) with
    | none => sweepSet N U k
    | some x => insert x (sweepSet N U k)

theorem picked {N : E→Finset E} {U T : Finset E} {x : E} (h : pick N U T=some x) :
    x∈U \ T ∧ (x∈frontier N U T ∨ frontier N U T=∅) := by
  classical
  by_cases a : (frontier N U T).Nonempty
  · have eq : a.choose=x := Option.some.inj (by simpa [pick,a] using h)
    subst x
    have m := a.choose_spec
    exact ⟨(Finset.mem_inter.mp m).1,Or.inl m⟩
  · by_cases b : (U \ T).Nonempty
    · have eq : b.choose=x := Option.some.inj (by simpa [pick,a,b] using h)
      subst x
      exact ⟨b.choose_spec,Or.inr (Finset.not_nonempty_iff_eq_empty.mp a)⟩
    · simp [pick,a,b] at h

theorem stopped {N : E→Finset E} {U T : Finset E} (h : pick N U T=none) : U⊆T := by
  intro j ju
  by_contra jt
  have b : (U \ T).Nonempty := ⟨j,Finset.mem_sdiff.mpr ⟨ju,jt⟩⟩
  by_cases a : (frontier N U T).Nonempty <;> simp [pick,a,b] at h

theorem prefix_count (N : E→Finset E) (U : Finset E) (k : Nat) :
    sweepSet N U k ⊆ U ∧ (sweepSet N U k).card=min k U.card := by
  induction k with
  | zero => simp [sweepSet]
  | succ k ih =>
    cases h : pick N U (sweepSet N U k) with
    | none =>
      have eq := Finset.Subset.antisymm ih.1 (stopped h)
      rw [sweepSet,h,eq]
      change U⊆U ∧ U.card=min (k+1) U.card
      have len := ih.2
      rw [eq] at len
      exact ⟨Finset.Subset.rfl,by omega⟩
    | some x =>
      obtain ⟨xu,xt⟩ := Finset.mem_sdiff.mp (picked h).1
      have more := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨ih.1,fun eq => xt (by rw [eq]; exact xu)⟩)
      rw [sweepSet,h]
      change insert x (sweepSet N U k)⊆U ∧ (insert x (sweepSet N U k)).card=min (k+1) U.card
      rw [Finset.card_insert_of_notMem xt]
      exact ⟨Finset.insert_subset_iff.mpr ⟨xu,ih.1⟩,by have := ih.2; omega⟩

theorem finish (N : E→Finset E) (U : Finset E) : sweepSet N U U.card=U := by
  have p := prefix_count N U U.card
  exact Finset.eq_of_subset_of_card_le p.1 (by rw [p.2, Nat.min_self])

theorem prefix_front (N : E→Finset E) (U : Finset E)
    (sym : ∀ i j,i∈N j → j∈N i) (degree : ∀ j∈U,(N j∩U).card≤2) (k : Nat) :
    (frontier N U (sweepSet N U k)).card≤2 := by
  classical
  induction k with
  | zero => simp [sweepSet,frontier]
  | succ k ih =>
    let T := sweepSet N U k
    change (frontier N U T).card≤2 at ih
    cases h : pick N U T with
    | none =>
      change (frontier N U (match pick N U T with | none => T | some y => insert y T)).card≤2
      rw [h]
      exact ih
    | some x =>
      change (frontier N U (match pick N U T with | none => T | some y => insert y T)).card≤2
      rw [h]
      change (frontier N U (insert x T)).card≤2
      have f := picked h
      have xu := (Finset.mem_sdiff.mp f.1).1
      have cap := (Finset.card_le_card (front_insert N U T x)).trans (Finset.card_union_le _ _)
      rcases f.2 with active|empty
      · obtain ⟨_,_,y,yt,hxy⟩ := mem_front.mp active
        have yu := (prefix_count N U k).1 yt
        have yn : y∈N x∩U := Finset.mem_inter.mpr ⟨sym x y hxy,yu⟩
        have sub : (N x∩U)\T ⊆ (N x∩U).erase y := by
          intro v hv
          obtain ⟨vm,vt⟩ := Finset.mem_sdiff.mp hv
          exact Finset.mem_erase.mpr ⟨fun eq => vt (eq ▸ yt),vm⟩
        have sz := Finset.card_le_card sub
        rw [Finset.card_erase_of_mem yn] at sz
        rw [Finset.card_erase_of_mem active] at cap
        have deg := degree x xu
        omega
      · rw [empty] at cap
        have sz := Finset.card_le_card (Finset.sdiff_subset : (N x∩U)\T⊆N x∩U)
        have deg := degree x xu
        simpa using (show (frontier N U (insert x T)).card≤2 by simp at cap; omega)

def legal (N : E→Finset E) (A : Finset E) : Prop := ∀ i∈A,∀j∈A,j∉N i
def xorSet (I F : Finset E) : Finset E := (I\F)∪(F\I)
theorem mem_xor {I F : Finset E} {e : E} :
    e∈xorSet I F ↔ (e∈I ∧ e∉F) ∨ (e∈F ∧ e∉I) := by simp [xorSet]
def base (N : E→Finset E) (I F T : Finset E) : Finset E :=
  (F∩T) ∪ (I \ (T∪frontier N (xorSet I F) T))
def frame (N : E→Finset E) (U T : Finset E) (x : E) : Finset E :=
  insert x (frontier N U (insert x T))

theorem old_inside {N : E→Finset E} {U T : Finset E} {x : E} :
    frontier N U T ⊆ frame N U T x := by
  intro j hj
  by_cases eq : j=x
  · exact Finset.mem_insert.mpr (Or.inl eq)
  · obtain ⟨ju,jt,y,yt,jy⟩ := mem_front.mp hj
    exact Finset.mem_insert.mpr (Or.inr (mem_front.mpr ⟨ju,by simpa [eq] using jt,
      y,Finset.mem_insert_of_mem yt,jy⟩))

theorem legal_sub {N : E→Finset E} {A B : Finset E} (h : legal N A) (s : B⊆A) : legal N B :=
  fun i hi j hj => h i (s hi) j (s hj)

theorem legal_base (N : E→Finset E) (I F T : Finset E)
    (sym : ∀ i j,i∈N j → j∈N i) (hi : legal N I) (hf : legal N F) : legal N (base N I F T) := by
  have cross (i j : E) (ift : i∈F∩T) (jr : j∈I\(T∪frontier N (xorSet I F) T)) :
      j∉N i := by
    intro ji
    obtain ⟨jf,jout⟩ := Finset.mem_sdiff.mp jr
    obtain ⟨ifin,it⟩ := Finset.mem_inter.mp ift
    have jnf : j∉F := fun m => hf i ifin j m ji
    have jt : j∉T := fun t => jout (Finset.mem_union.mpr (Or.inl t))
    exact jout (Finset.mem_union.mpr (Or.inr (mem_front.mpr
      ⟨mem_xor.mpr (Or.inl ⟨jf,jnf⟩),jt,i,it,ji⟩)))
  intro i ib j jb
  rcases Finset.mem_union.mp ib with a|a <;> rcases Finset.mem_union.mp jb with b|b
  · exact hf i (Finset.mem_inter.mp a).1 j (Finset.mem_inter.mp b).1
  · exact cross i j a b
  · exact fun ji => cross j i b a (sym j i ji)
  · exact hi i (Finset.mem_sdiff.mp a).1 j (Finset.mem_sdiff.mp b).1

theorem base_empty (N : E→Finset E) (I F : Finset E) : base N I F ∅=I := by
  simp [base,frontier]

theorem base_done (N : E→Finset E) (I F : Finset E) : base N I F (xorSet I F)=F := by
  ext e
  simp [base,frontier,xorSet]
  tauto

def middle (I F T B M : Finset E) : Prop :=
  (∀j∈T,j∈M ↔ j∈F) ∧ (∀j,j∉T → j∉B → (j∈M ↔ j∈I))

theorem segment (N : E→Finset E) (I F T : Finset E) (x : E) :
    let U := xorSet I F
    let B := frame N U T x
    let A := base N I F T
    let Z := base N I F (insert x T)
    middle I F T B A ∧ middle I F T B Z ∧ xorSet A Z ⊆ B := by
  dsimp only
  let U := xorSet I F
  let B := frame N U T x
  have old (j : E) (jb : j∉B) : j∉frontier N U T := fun jf => jb (old_inside jf)
  have nx (j : E) (jb : j∉B) : j≠x ∧ j∉frontier N U (insert x T) :=
    ⟨fun eq => jb (Finset.mem_insert.mpr (Or.inl eq)),
      fun m => jb (Finset.mem_insert.mpr (Or.inr m))⟩
  have first : middle I F T B (base N I F T) := by
    constructor
    · intro j jt
      simp [base,jt]
    · intro j jt jb
      simpa [base,jt,U] using (show (j∈I ∧ j∉frontier N U T) ↔ j∈I by simp [old j jb])
  have last : middle I F T B (base N I F (insert x T)) := by
    constructor
    · intro j jt
      simp [base,jt]
    · intro j jt jb
      obtain ⟨ne,out⟩ := nx j jb
      simp [base,ne,jt,out,U] at *
  refine ⟨first,last,?_⟩
  intro j hj
  by_contra jb
  have eq : j∈base N I F T ↔ j∈base N I F (insert x T) := by
    by_cases jt : j∈T
    · exact (first.1 j jt).trans (last.1 j jt).symm
    · exact (first.2 j jt jb).trans (last.2 j jt jb).symm
  rcases mem_xor.mp hj with h|h <;> tauto

def single (A Z : Finset E) : Prop := ∃e,(e∉A ∧ Z=insert e A) ∨ (e∉Z ∧ A=insert e Z)

inductive Walk (P : Finset E→Prop) :
    Finset E → Finset E → List (Finset E × Finset E) → Prop
  | nil {A} (h : P A) : Walk P A A []
  | cons {A X Z L} (h : P A) (s : single A X) (t : Walk P X Z L) :
      Walk P A Z ((A,X)::L)

theorem join {P : Finset E→Prop} {A X Z : Finset E} {L R}
    (l : Walk P A X L) (r : Walk P X Z R) : Walk P A Z (L++R) := by
  induction l with
  | nil h => exact r
  | cons h s t ih => exact .cons h s (ih r)

theorem endpoints {P : Finset E→Prop} {A Z : Finset E} {L} (h : Walk P A Z L) :
    P A ∧ P Z := by
  induction h with
  | nil h => exact ⟨h,h⟩
  | cons h s t ih => exact ⟨h,ih.2⟩

theorem states {P : Finset E→Prop} {A Z : Finset E} {L} (h : Walk P A Z L) :
    ∀ q∈L,P q.1 ∧ single q.1 q.2 ∧ P q.2 := by
  induction h with
  | nil _ => simp
  | cons h s t ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl|u
    · exact ⟨h,s,(endpoints t).1⟩
    · exact ih q u

theorem arm (P : Finset E→Prop) (K J : Finset E)
    (all : ∀ M, K⊆M → M⊆J → P M) (kj : K⊆J) :
    ∀ R : Finset E, R⊆J → (∀e∈R,e∉K) →
      ∃ L L', Walk P K (K∪R) L ∧ Walk P (K∪R) K L' ∧ L.length=R.card ∧ L'.length=R.card := by
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro _ _
    simp only [Finset.union_empty,Finset.card_empty]
    exact ⟨[],[],.nil (all _ Finset.Subset.rfl kj),.nil (all _ Finset.Subset.rfl kj),rfl,rfl⟩
  | @insert e R er ih =>
    intro rj rk
    have rr : R⊆insert e R := Finset.subset_insert _ _
    obtain ⟨L,Q,walk,back,len,qlen⟩ := ih (rr.trans rj) (fun i hi => rk i (rr hi))
    have ek := rk e (Finset.mem_insert_self _ _)
    have fresh : e∉K∪R := by simp [ek,er]
    have eq : K ∪ insert e R = insert e (K∪R) := by ext i; simp <;> tauto
    have cur := (endpoints walk).2
    have nxt := all (K∪insert e R) Finset.subset_union_left (Finset.union_subset kj rj)
    have add : single (K∪R) (K∪insert e R) := ⟨e, Or.inl ⟨fresh,eq⟩⟩
    have rem : single (K∪insert e R) (K∪R) := ⟨e, Or.inr ⟨fresh,eq⟩⟩
    exact ⟨L++[(K∪R,K∪insert e R)],(K∪insert e R,K∪R)::Q,
      join walk (.cons cur add (.nil nxt)),.cons nxt rem back,
      by simp [len,er],by simp [qlen,er]⟩

theorem local_walk {N : E→Finset E} {I F T B A Z : Finset E}
    (a : legal N A) (z : legal N Z)
    (ma : middle I F T B A) (mz : middle I F T B Z) :
    ∃ L, Walk (fun M => legal N M ∧ middle I F T B M) A Z L ∧
      L.length=(xorSet A Z).card := by
  let K := A∩Z
  let P := fun M => legal N M ∧ middle I F T B M
  have mid (M : Finset E) (km : K⊆M) (mu : M⊆A∪Z) : middle I F T B M := by
    have agree (j : E) (p : Prop) (h : j∈A ↔ p) (h' : j∈Z ↔ p) : j∈M ↔ p := by
      constructor
      · intro jm
        exact (Finset.mem_union.mp (mu jm)).elim h.mp h'.mp
      · intro hp
        exact km (Finset.mem_inter.mpr ⟨h.mpr hp,h'.mpr hp⟩)
    exact ⟨fun j jt => agree j _ (ma.1 j jt) (mz.1 j jt),
      fun j jt jb => agree j _ (ma.2 j jt jb) (mz.2 j jt jb)⟩
  have low (J : Finset E) (jleg : legal N J) (ju : J⊆A∪Z) :
      ∀ M,K⊆M → M⊆J → P M := by
    intro M km mj
    exact ⟨fun i hi j hj => jleg i (mj hi) j (mj hj),mid M km (mj.trans ju)⟩
  have ka : K⊆A := Finset.inter_subset_left
  have kz : K⊆Z := Finset.inter_subset_right
  obtain ⟨_,L,_,l,_,ll⟩ := arm P K A (low A a Finset.subset_union_left) ka
    (A\Z) Finset.sdiff_subset (fun e he k => (Finset.mem_sdiff.mp he).2 (kz k))
  obtain ⟨R,_,r,_,rr,_⟩ := arm P K Z (low Z z Finset.subset_union_right) kz
    (Z\A) Finset.sdiff_subset (fun e he k => (Finset.mem_sdiff.mp he).2 (ka k))
  have lhs : K∪(A\Z)=A := by ext e; simp [K] <;> tauto
  have rhs : K∪(Z\A)=Z := by ext e; simp [K] <;> tauto
  rw [lhs] at l
  rw [rhs] at r
  refine ⟨L++R,join l r,?_⟩
  have dis : Disjoint (A\Z) (Z\A) := by
    apply Finset.disjoint_left.mpr
    intro i p q
    exact (Finset.mem_sdiff.mp p).2 (Finset.mem_sdiff.mp q).1
  simp [ll,rr,xorSet,Finset.card_union_of_disjoint dis]
theorem weaken {P Q : Finset E→Prop} {A Z : Finset E} {L}
    (pq : ∀M,P M → Q M) (h : Walk P A Z L) : Walk Q A Z L := by
  induction h with
  | nil p => exact .nil (pq _ p)
  | cons p s t ih => exact .cons (pq _ p) s ih

noncomputable def boundary (N : E→Finset E) (U : Finset E) (n : Nat) : Finset E :=
  let T := sweepSet N U n
  match pick N U T with
  | some x => frame N U T x
  | none => ∅

theorem global_trace (N : E→Finset E) (I F : Finset E)
    (sym : ∀ i j,i∈N j → j∈N i) (hi : legal N I) (hf : legal N F)
    (deg : ∀ j∈xorSet I F,(N j∩xorSet I F).card≤2) :
    let U := xorSet I F
    ∃ L, Walk (legal N) I F L ∧ L.length≤3*U.card ∧
      ∀q∈L,∃k<U.card,
        let T := sweepSet N U k
        let B := boundary N U k
        frontier N U T⊆B ∧ B.card≤3 ∧ middle I F T B q.1 := by
  let U := xorSet I F
  let good (q : Finset E × Finset E) (k : Nat) :=
    let T := sweepSet N U k
    let B := boundary N U k
    frontier N U T⊆B ∧ B.card≤3 ∧ middle I F T B q.1
  have build (n : Nat) : ∃ L, Walk (legal N) I (base N I F (sweepSet N U n)) L ∧
      L.length≤3*n ∧ ∀q∈L,∃k<n,good q k := by
    induction n with
    | zero =>
      rw [sweepSet,base_empty]
      exact ⟨[],.nil hi,by simp,by simp⟩
    | succ n ih =>
      let T := sweepSet N U n
      obtain ⟨L,hL,len,occ⟩ := ih
      cases h : pick N U T with
      | none =>
        have step : sweepSet N U (n+1)=T := by change (match pick N U T with | none => T | some x => insert x T)=T; rw [h]
        rw [step]
        exact ⟨L,hL,by omega,fun q hq => by
          obtain ⟨k,kn,m⟩ := occ q hq
          exact ⟨k,by omega,m⟩⟩
      | some x =>
        have step : sweepSet N U (n+1)=insert x T := by
          change (match pick N U T with | none => T | some x => insert x T)=insert x T
          rw [h]
        let B := frame N U T x
        have bEq : boundary N U n=B := by change (match pick N U T with | some x => frame N U T x | none => ∅)=B; rw [h]
        have seg := segment N I F T x
        obtain ⟨R,walk,count⟩ := local_walk (legal_base N I F T sym hi hf)
          (legal_base N I F (insert x T) sym hi hf) seg.1 seg.2.1
        have lim := prefix_front N U sym deg (n+1)
        rw [step] at lim
        have small : B.card≤3 := by
          have ins := Finset.card_insert_le x (frontier N U (insert x T))
          change (insert x (frontier N U (insert x T))).card≤3
          omega
        have rc : R.length≤3 := calc
          R.length = _ := count
          _ ≤ B.card := Finset.card_le_card seg.2.2
          _ ≤ 3 := small
        rw [step]
        refine ⟨L++R,join hL (weaken (fun _ m => m.1) walk),by simp only [List.length_append]; omega,?_⟩
        intro q hq
        rcases List.mem_append.mp hq with u|u
        · obtain ⟨k,kn,m⟩ := occ q u
          exact ⟨k,by omega,m⟩
        · refine ⟨n,by omega,?_⟩
          change frontier N U T ⊆ boundary N U n ∧ (boundary N U n).card≤3 ∧ middle I F T (boundary N U n) q.1
          rw [bEq]
          exact ⟨old_inside,small,(states walk q u).1.2⟩
  obtain ⟨L,p,s,t⟩ := build U.card
  rw [finish] at p
  change Walk (legal N) I (base N I F (xorSet I F)) L at p
  rw [base_done] at p
  exact ⟨L,p,s,t⟩


section Physical
variable {V : Type*} [Fintype E] [DecidableEq V]
def atPort (d : E→V×V) (u : V) (x : E) : Prop := (d x).1=u ∨ (d x).2=u
instance (d : E→V×V) (u : V) : DecidablePred (atPort d u) := fun x => by
  unfold atPort
  infer_instance
def adjacent (d : E→V×V) (x : E) : Finset E :=
  Finset.univ.filter fun y => y≠x ∧ (atPort d (d x).1 y ∨ atPort d (d x).2 y)
theorem at_adj {d : E→V×V} {x y : E} :
    y∈adjacent d x ↔ y≠x ∧ (atPort d (d x).1 y ∨ atPort d (d x).2 y) := by
  simp [adjacent]
theorem adj_sym (d : E→V×V) (i j : E) (h : i∈adjacent d j) : j∈adjacent d i := by
  obtain ⟨ne,s⟩ := at_adj.mp h
  apply at_adj.mpr
  refine ⟨ne.symm,?_⟩
  unfold atPort at *
  rcases s with (a|a)|(a|a) <;> simp [a]
theorem port_one (d : E→V×V) (A : Finset E) (h : legal (adjacent d) A) (v : V) :
    (A.filter (atPort d v)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨ia,ip⟩ := Finset.mem_filter.mp hi
  obtain ⟨ja,jp⟩ := Finset.mem_filter.mp hj
  by_contra ne
  apply h i ia j ja
  apply at_adj.mpr
  refine ⟨Ne.symm ne,?_⟩
  rcases ip with a|a <;> rw [a] <;> tauto
theorem degree (d : E→V×V) (I F : Finset E) (hi : legal (adjacent d) I)
    (hf : legal (adjacent d) F) : ∀j∈xorSet I F,(adjacent d j∩xorSet I F).card≤2 := by
  intro j hj
  have one (A C : Finset E) (ha : legal (adjacent d) A) (hc : legal (adjacent d) C)
      (ja : j∈A) (inc : xorSet I F⊆A∪C) : (adjacent d j∩xorSet I F).card≤2 := by
    let a := C.filter (atPort d (d j).1)
    let b := C.filter (atPort d (d j).2)
    have sub : adjacent d j∩xorSet I F ⊆ a∪b := by
      intro i h
      obtain ⟨ij,ix⟩ := Finset.mem_inter.mp h
      have ic : i∈C := (Finset.mem_union.mp (inc ix)).resolve_left (fun ia => ha j ja i ia ij)
      rcases (at_adj.mp ij).2 with p|p
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ic,p⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ic,p⟩)
    have q := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have c0 : a.card≤1 := port_one d C hc _
    have c1 : b.card≤1 := port_one d C hc _
    omega
  rcases mem_xor.mp hj with h|h
  · apply one I F hi hf h.1
    intro i p
    rcases mem_xor.mp p with q|q
    · exact Finset.mem_union_left _ q.1
    · exact Finset.mem_union_right _ q.1
  · apply one F I hf hi h.1
    intro i p
    rcases mem_xor.mp p with q|q
    · exact Finset.mem_union_right _ q.1
    · exact Finset.mem_union_left _ q.1

end Physical
theorem flip (I F M : Finset E) {j : E} (same : j∈M ↔ j∈I) :
    j∈xorSet (xorSet I F) M ↔ j∈F := by
  simp only [mem_xor]
  tauto

theorem flip' (I F M : Finset E) {j : E} (same : j∈M ↔ j∈F) :
    j∈xorSet (xorSet I F) M ↔ j∈I := by
  simp only [mem_xor]
  tauto

theorem cleaned {N : E→Finset E} {I F T B M : Finset E}
    (sym : ∀ i j,i∈N j → j∈N i) (hi : legal N I) (hf : legal N F)
    (fr : frontier N (xorSet I F) T ⊆ B) (mid : middle I F T B M) :
    legal N ((xorSet (xorSet I F) M)\B) := by
  let H := xorSet (xorSet I F) M
  have typ (j : E) (hj : j∈H\B) :
      (j∈T → j∈I) ∧ (j∉T → j∈F) := by
    obtain ⟨hm,jb⟩ := Finset.mem_sdiff.mp hj
    exact ⟨fun jt => (flip' I F M (mid.1 j jt)).mp hm,
      fun jt => (flip I F M (mid.2 j jt jb)).mp hm⟩
  have cross (i j : E) (ih : i∈H\B) (jh : j∈H\B) (it : i∈T) (jt : j∉T) :
      j∉N i := by
    intro edge
    have ji := (typ i ih).1 it
    have jf := (typ j jh).2 jt
    have notI : j∉I := fun his => hi i ji j his edge
    exact (Finset.mem_sdiff.mp jh).2 (fr (mem_front.mpr
      ⟨mem_xor.mpr (Or.inr ⟨jf,notI⟩),jt,i,it,edge⟩))
  intro i ih j jh
  by_cases it : i∈T <;> by_cases jt : j∈T
  · exact hi i ((typ i ih).1 it) j ((typ j jh).1 jt)
  · exact cross i j ih jh it jt
  · exact fun edge => cross j i jh ih jt it (sym j i edge)
  · exact hf i ((typ i ih).2 it) j ((typ j jh).2 jt)

theorem restore {U V M B C : Finset E}
    (outside : (xorSet U M)\B=(xorSet V M)\C)
    (inside : (xorSet U M)∩B=(xorSet V M)∩C) : U=V := by
  ext j
  have out := Finset.ext_iff.mp outside j
  have inc := Finset.ext_iff.mp inside j
  simp only [Finset.mem_sdiff,Finset.mem_inter,mem_xor] at out inc
  tauto

theorem recover {I F L G T B M : Finset E} (same : xorSet I F=xorSet L G)
    (first : middle I F T B M) (second : middle L G T B M)
    (tags : I∩B=L∩B) : I=L ∧ F=G := by
  have src : I=L := by
    ext j
    by_cases jb : j∈B
    · simpa [jb] using Finset.ext_iff.mp tags j
    · by_cases jt : j∈T
      · have d := Finset.ext_iff.mp same j
        have dst := (first.1 j jt).symm.trans (second.1 j jt)
        simp only [mem_xor] at d
        tauto
      · exact (first.2 j jt jb).symm.trans (second.2 j jt jb)
  subst L
  refine ⟨rfl,?_⟩
  ext j
  have d := Finset.ext_iff.mp same j
  simp only [mem_xor] at d
  tauto

theorem small_tag (S : Finset E) (k : Nat) (bound : S.card≤k) :
    ∃ tags : Fin k → Option E,∀e,e∈S ↔ ∃j,tags j=some e := by
  classical
  let f := Fintype.equivFin (↥S)
  let tag (j : Fin k) : Option E :=
    if h : j.val<Fintype.card (↥S) then some ((f.symm ⟨j.val,h⟩).val) else none
  refine ⟨tag,?_⟩
  intro e
  constructor
  · intro he
    let x : ↥S := ⟨e,he⟩
    let t := f x
    have hk : t.val<k := lt_of_lt_of_le t.isLt (by simpa using bound)
    refine ⟨⟨t.val,hk⟩,?_⟩
    have ht : t.val<Fintype.card (↥S) := t.isLt
    dsimp only [tag]
    rw [dif_pos ht]
    change some (f.symm (f x)).val=some x.val
    rw [Equiv.symm_apply_apply]
  · rintro ⟨j,jm⟩
    dsimp only [tag] at jm
    split at jm
    next h =>
      have eq := Option.some.inj jm
      exact eq ▸ (f.symm ⟨j.val,h⟩).property
    next => contradiction

theorem load [Fintype E] {K : Type*} [Fintype K] (N : E→Finset E)
    (sym : ∀ i j,i∈N j → j∈N i) (M : Finset E)
    (T B : Finset E→K→Finset E) (D : Finset (Finset E × Finset E))
    (cover : ∀p∈D, legal N p.1 ∧ legal N p.2 ∧ ∃ k : K,
      let U := xorSet p.1 p.2
      frontier N U (T U k) ⊆ B U k ∧ (B U k).card≤3 ∧ middle p.1 p.2 (T U k) (B U k) M) :
    D.card≤(Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)).card *
      Fintype.card K * (Fintype.card E+1)^6 := by
  classical
  let valid := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
  let src (p : ↥D) := p.val.1
  let dst (p : ↥D) := p.val.2
  let U (p : ↥D) := xorSet (src p) (dst p)
  let a (p : ↥D) := (cover p.val p.property).2.2.choose
  let box (p : ↥D) := B (U p) (a p)
  let pre (p : ↥D) := T (U p) (a p)
  have spec (p : ↥D) :
      frontier N (U p) (pre p) ⊆ box p ∧ (box p).card≤3 ∧ middle (src p) (dst p) (pre p) (box p) M :=
    (cover p.val p.property).2.2.choose_spec
  let H (p : ↥D) := xorSet (U p) M
  let clean (p : ↥D) : ↥valid :=
    ⟨H p\box p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,cleaned sym
      (cover p.val p.property).1 (cover p.val p.property).2.1 (spec p).1 (spec p).2.2⟩⟩
  let tags (S : Finset E) (h : S.card≤3) := (small_tag S 3 h).choose
  have tags_inj {S R : Finset E} {h : S.card≤3} {g : R.card≤3} (eq : tags S h=tags R g) : S=R := by
    ext e
    rw [(small_tag S 3 h).choose_spec e,(small_tag R 3 g).choose_spec e]
    change (∃i,tags S h i=some e) ↔ ∃i,tags R g i=some e
    rw [eq]
  let w (p : ↥D) := H p∩box p
  let v (p : ↥D) := src p∩box p
  have wsmall (p : ↥D) : (w p).card≤3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (spec p).2.1
  have vsmall (p : ↥D) : (v p).card≤3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (spec p).2.1
  let enc (p : ↥D) : ↥valid × K × (Fin 3→Option E) × (Fin 3→Option E) :=
    (clean p,a p,tags (w p) (wsmall p),tags (v p) (vsmall p))
  have inj : Function.Injective enc := by
    intro p q eq
    have hc : clean p=clean q := congrArg Prod.fst eq
    have hk : a p=a q := congrArg (fun z => z.2.1) eq
    have hw : w p=w q := tags_inj (h := wsmall p) (g := wsmall q) (congrArg (fun z => z.2.2.1) eq)
    have hv : v p=v q := tags_inj (h := vsmall p) (g := vsmall q) (congrArg (fun z => z.2.2.2) eq)
    have hu : U p=U q := restore (congrArg Subtype.val hc) hw
    have boxes : box p=box q := by simp only [box,hu,hk]
    have pres : pre p=pre q := by simp only [pre,hu,hk]
    have mq := (spec q).2.2
    rw [←boxes,←pres] at mq
    change src p∩box p=src q∩box q at hv
    rw [←boxes] at hv
    have ends := recover hu (spec p).2.2 mq hv
    exact Subtype.ext (Prod.ext ends.1 ends.2)
  have sz := Fintype.card_le_of_injective enc inj
  change D.card≤valid.card * Fintype.card K * (Fintype.card E+1)^6
  simpa [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using sz


theorem matching_routes [Fintype E] {V : Type*} [DecidableEq V] (d : E→V×V) :
    let N := adjacent d
    let m := Fintype.card E
    let valids := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
    ∃ paths : (Finset E × Finset E) → List (Finset E × Finset E),
      (∀I∈valids,∀F∈valids,Walk (legal N) I F (paths (I,F)) ∧ (paths (I,F)).length≤3*m) ∧
      ∀q : Finset E × Finset E,
        ((valids.product valids).filter (fun p => q∈paths p)).card ≤ valids.card*(m+1)^7 := by
  classical
  let N := adjacent d
  let m := Fintype.card E
  let vals := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
  have sm := adj_sym d
  have gv (I F : Finset E) (i : legal N I) (f : legal N F) :=
    global_trace N I F sm i f (degree d I F i f)
  let paths (p : Finset E × Finset E) := if h : legal N p.1 ∧ legal N p.2 then
    (gv p.1 p.2 h.1 h.2).choose else []
  have route (I F : Finset E) (i : legal N I) (f : legal N F) :
      Walk (legal N) I F (paths (I,F)) ∧ (paths (I,F)).length≤3*(xorSet I F).card ∧
      ∀q∈paths (I,F),∃k<(xorSet I F).card,
        frontier N (xorSet I F) (sweepSet N (xorSet I F) k) ⊆ boundary N (xorSet I F) k ∧
        (boundary N (xorSet I F) k).card≤3 ∧
        middle I F (sweepSet N (xorSet I F) k) (boundary N (xorSet I F) k) q.1 := by
    simpa [paths,i,f] using (gv I F i f).choose_spec
  refine ⟨paths,?_,?_⟩
  · intro I hi F hf
    have r := route I F (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hf).2
    exact ⟨r.1,r.2.1.trans (Nat.mul_le_mul_left _ (Finset.card_le_univ _))⟩
  · intro q
    let D := (vals.product vals).filter (fun p => q∈paths p)
    have h := load (K := Fin (m+1)) N sm q.1 (fun U k => sweepSet N U k.val)
      (fun U k => boundary N U k.val) D (by
        intro p hp
        obtain ⟨hv,occ⟩ := Finset.mem_filter.mp hp
        obtain ⟨il,fl⟩ := Finset.mem_product.mp hv
        have i : legal N p.1 := (Finset.mem_filter.mp il).2
        have f : legal N p.2 := (Finset.mem_filter.mp fl).2
        obtain ⟨k,kl,r⟩ := (route p.1 p.2 i f).2.2 q occ
        have le : (xorSet p.1 p.2).card≤m := Finset.card_le_univ _
        exact ⟨i,f,⟨k,by omega⟩,r⟩)
    change D.card≤vals.card*(m+1)^7
    simpa [vals,m,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h


namespace Energy

open scoped BigOperators

theorem list_sq {B : Type*} [DecidableEq B] (L : List B) (d : B→ℝ) :
    (L.map d).sum^2 ≤ (L.length:ℝ)^2 * ∑b∈L.toFinset,(d b)^2 := by
  classical
  have one (i : Fin L.length) :
      (d (L.get i))^2 ≤ ∑b∈L.toFinset,(d b)^2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg (d b)) (List.mem_toFinset.mpr (List.get_mem L i))
  have a := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L.length))
    (fun _ => (1:ℝ)) (fun i => d (L.get i))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at a
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  have e : (L.map d).sum=∑i:Fin L.length,d (L.get i) := by
    conv_lhs => rw [←List.ofFn_get L,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [e]
  calc
    _ ≤ _ := a
    _ ≤ (L.length:ℝ) * ((L.length:ℝ) * ∑b∈L.toFinset,(d b)^2) :=
      mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)
    _ = _ := by ring

theorem sum_load {A B : Type*} [DecidableEq A] [DecidableEq B]
    (pairs : Finset A) (edges : Finset B) (paths : A→List B) (length load : Nat)
    (len : ∀p∈pairs,(paths p).length≤length)
    (use : ∀p∈pairs,∀b∈paths p,b∈edges)
    (traffic : ∀b∈edges,(pairs.filter (fun p => b∈paths p)).card≤load) (d : B→ℝ) :
    (∑p∈pairs,((paths p).map d).sum^2) ≤ (length:ℝ)^2 * load * (∑b∈edges,(d b)^2) := by
  classical
  have lift (p : A) (hp : p∈pairs) :
      (∑b∈(paths p).toFinset,(d b)^2)=∑b∈edges,if b∈paths p then (d b)^2 else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext b
    simp only [List.mem_toFinset,Finset.mem_filter]
    exact ⟨fun h => ⟨use p hp b h,h⟩,And.right⟩
  have gather (b : B) : (∑p∈pairs,if b∈paths p then (d b)^2 else 0) =
      ((pairs.filter (fun p => b∈paths p)).card:ℝ)*(d b)^2 := by
    rw [←Finset.sum_filter]
    simp
  calc
    _ ≤ ∑p∈pairs,(length:ℝ)^2*(∑b∈(paths p).toFinset,(d b)^2) := by
      apply Finset.sum_le_sum
      intro p hp
      apply (list_sq (paths p) d).trans
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      gcongr
      exact_mod_cast len p hp
    _ = (length:ℝ)^2*(∑b∈edges, ((pairs.filter (fun p => b∈paths p)).card:ℝ)*(d b)^2) := by
      rw [←Finset.mul_sum]
      congr 1
      calc
        _ = ∑p∈pairs,∑b∈edges,if b∈paths p then (d b)^2 else 0 :=
          Finset.sum_congr rfl lift
        _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun b _ => gather b)
    _ ≤ (length:ℝ)^2*(∑b∈edges,(load:ℝ)*(d b)^2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro b hb
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast traffic b hb) (sq_nonneg _)
    _ = _ := by rw [←Finset.mul_sum,mul_assoc]

end Energy
theorem telescope {P : Finset E→Prop} {A Z : Finset E} {L}
    (h : Walk P A Z L) (f : Finset E→ℝ) :
    (L.map (fun q => f q.1-f q.2)).sum=f A-f Z := by
  induction h with
  | nil _ => simp
  | cons _ _ _ ih => simp [ih]

noncomputable def moveSet [Fintype E] (N : E→Finset E) : Finset (Finset E×Finset E) := by
  classical
  exact Finset.univ.filter fun q => legal N q.1 ∧ single q.1 q.2 ∧ legal N q.2

theorem poincare [Fintype E] {V : Type*} [DecidableEq V] (d : E→V×V) (f : Finset E→ℝ) :
    let N := adjacent d
    let m := Fintype.card E
    let valids := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
    (∑q∈valids.product valids,(f q.1-f q.2)^2) ≤ (3*(m:ℝ))^2 *
      (valids.card*(m+1)^7:Nat) * ∑q∈moveSet N,(f q.1-f q.2)^2 := by
  classical
  let N := adjacent d
  let m := Fintype.card E
  let vals := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
  obtain ⟨paths,good,hits⟩ := matching_routes d
  let P := vals.product vals
  have ends (q : Finset E × Finset E) (hq : q∈P) :
      Walk (legal N) q.1 q.2 (paths q) ∧ (paths q).length≤3*m :=
    good q.1 (Finset.mem_product.mp hq).1 q.2 (Finset.mem_product.mp hq).2
  have energy := Energy.sum_load P (moveSet N) paths (3*m) (vals.card*(m+1)^7)
    (fun p hp => (ends p hp).2) (fun p hp q hq =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,states (ends p hp).1 q hq⟩)
    (fun q _ => hits q) (fun q => f q.1-f q.2)
  have e : (∑q∈P,(f q.1-f q.2)^2)=(∑q∈P,((paths q).map (fun q => f q.1-f q.2)).sum^2) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [telescope (ends _ hq).1]
  exact_mod_cast e.le.trans energy

noncomputable def toggleLabel (N : E→Finset E) (S : Finset E) (x : E) : Finset E := by
  classical
  exact if x∈S then S.erase x else if legal N (insert x S) then insert x S else S

theorem toggle_legal {N : E→Finset E} {S : Finset E} (s : legal N S) (x : E) :
    legal N (toggleLabel N S x) := by
  classical
  by_cases u : x∈S
  · simpa [toggleLabel,u] using legal_sub s (Finset.erase_subset x S)
  · by_cases v : legal N (insert x S) <;> simp [toggleLabel,u,v,s]

theorem toggle_twice {N : E→Finset E} {S : Finset E} (s : legal N S) (x : E) :
    toggleLabel N (toggleLabel N S x) x=S := by
  classical
  by_cases u : x∈S
  · simp [toggleLabel,u,Finset.insert_erase u,s]
  · by_cases v : legal N (insert x S) <;> simp [toggleLabel,u,v]

theorem single_toggle {N : E→Finset E} {A Z : Finset E} (z : legal N Z)
    (s : single A Z) : ∃e,toggleLabel N A e=Z := by
  classical
  obtain ⟨e,forward|back⟩ := s
  · obtain ⟨out,rfl⟩ := forward
    exact ⟨e,by simp [toggleLabel,out,z]⟩
  · obtain ⟨out,rfl⟩ := back
    exact ⟨e,by simp [toggleLabel,out]⟩

theorem move_energy [Fintype E] [Nonempty E] (N : E→Finset E) (f : Finset E→ℝ) :
    let vals := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
    (∑q∈moveSet N,(f q.1-f q.2)^2) ≤
      ∑q∈vals.product (Finset.univ : Finset E),(f q.1-f (toggleLabel N q.1 q.2))^2 := by
  classical
  let slot (q : Finset E × Finset E) := if h : ∃e,toggleLabel N q.1 e=q.2 then h.choose else Classical.choice inferInstance
  have flips (q : Finset E × Finset E) (h : q∈moveSet N) : toggleLabel N q.1 (slot q)=q.2 := by
    obtain ⟨_,s,z⟩ := (Finset.mem_filter.mp h).2
    have ok := single_toggle z s
    simpa [slot,ok] using ok.choose_spec
  let enc (q : Finset E×Finset E) := (q.1,slot q)
  apply Finset.sum_le_sum_of_injOn enc
  · intro j hj k hk eq
    have sa : j.1=k.1 := congrArg (fun z : Finset E × E => z.1) eq
    have sl : slot j=slot k := congrArg (fun z : Finset E × E => z.2) eq
    apply Prod.ext sa
    rw [←flips j hj,←flips k hk,sa,sl]
  · rintro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2.1⟩,Finset.mem_univ _⟩
  · intro p hp
    change (f p.1-f p.2)^2≤(f p.1-f (toggleLabel N p.1 (slot p)))^2
    rw [flips p hp]
  · intro p _ _
    exact sq_nonneg _
theorem pair_square {S : Type*} [DecidableEq S] (T : Finset S) (f : S→ℝ)
    (centered : ∑x∈T,f x=0) :
    (∑q∈T.product T,(f q.1-f q.2)^2)=2*(T.card:ℝ)*∑x∈T,(f x)^2 := by
  classical
  have ep (s t : S) : (f s-f t)^2=f s^2+f t^2-(2*f s)*f t := by ring
  have row (s : S) : (∑t∈T,(f s-f t)^2)=(T.card:ℝ)*(f s)^2+∑t∈T,(f t)^2 := by
    calc
      _ = ∑t∈T,(f s^2+f t^2-(2*f s)*f t) := Finset.sum_congr rfl (fun t _ => ep s t)
      _ = _ := by
        rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,centered]
        simp [nsmul_eq_mul]
  change (∑q∈T ×ˢ T,(f q.1-f q.2)^2) = _
  rw [Finset.sum_product' T T (fun x y => (f x-f y)^2)]
  simp_rw [row]
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  simp [nsmul_eq_mul] <;> ring

theorem matching_gap [Fintype E] [Nonempty E] {V : Type*} [DecidableEq V]
    (d : E→V×V) (f : Finset E→ℝ) :
    let N := adjacent d
    let m := Fintype.card E
    let vals := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
    (∑S∈vals,f S=0) → 2*(∑S∈vals,(f S)^2) ≤ (3*(m:ℝ))^2*(m+1:ℝ)^7*
      ∑q∈vals.product (Finset.univ : Finset E),(f q.1-f (toggleLabel N q.1 q.2))^2 := by
  classical
  let N := adjacent d
  let m := Fintype.card E
  let vals := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
  dsimp only
  intro ctr
  have one : (∅ : Finset E)∈vals := by simp [vals]
  have vn : 0<(vals.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_,one⟩
  let S := (∑j∈vals,(f j)^2)
  let A := (∑q∈vals.product (Finset.univ : Finset E),(f q.1-f (toggleLabel N q.1 q.2))^2)
  have p := poincare d f
  change (∑q∈vals.product vals,(f q.1-f q.2)^2) ≤ (3*(m:ℝ))^2 *
    ((vals.card*(m+1)^7:Nat):ℝ) * ∑q∈moveSet N,(f q.1-f q.2)^2 at p
  rw [pair_square vals f ctr] at p
  have t := move_energy N f
  change (∑q∈moveSet N,(f q.1-f q.2)^2)≤A at t
  change 2*S≤(3*(m:ℝ))^2*(m+1:ℝ)^7*A
  apply le_of_mul_le_mul_left _ vn
  calc
    (vals.card:ℝ)*(2*S)=2*(vals.card:ℝ)*S := by ring
    _ ≤ _ := p
    _ ≤ (3*(m:ℝ))^2*((vals.card*(m+1)^7:Nat):ℝ)*A :=
      mul_le_mul_of_nonneg_left t (by positivity)
    _ = _ := by push_cast; ring

end PEqualNP.Outside.Sweep32577
namespace PEqualNP.Outside.Matching32582
open PEqualNP.Outside.Sweep32577
variable {E V A : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

def boards (d : E→V×V) : Finset (Finset E) :=
  Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉adjacent d i)
abbrev State (d : E→V×V) := ↥(boards d)
theorem board_legal {d : E→V×V} {s : Finset E} :
    s∈boards d ↔ legal (adjacent d) s := by simp [boards,legal]

def zero (d : E→V×V) : State d := ⟨∅,board_legal.mpr (by simp [legal])⟩
instance (d : E→V×V) : Nonempty (State d) := ⟨zero d⟩

noncomputable def flip (d : E→V×V) (e : E) (s : State d) : State d :=
  ⟨toggleLabel (adjacent d) s.1 e,board_legal.mpr (toggle_legal (board_legal.mp s.2) e)⟩
noncomputable def act (d : E→V×V) (e : E) : Equiv.Perm (State d) where
  toFun := flip d e
  invFun := flip d e
  left_inv s := Subtype.ext (toggle_twice (board_legal.mp s.2) e)
  right_inv s := Subtype.ext (toggle_twice (board_legal.mp s.2) e)

theorem stateCount (d : E→V×V) : Fintype.card (State d) ≤ 2^Fintype.card E := by
  classical
  simpa only [Fintype.card_coe,Fintype.card_finset] using
    (Finset.card_le_univ (boards d))

theorem sumState {α : Type*} (T : Finset α) (g : α→ℝ) :
    (∑ x∈T,g x) = ∑x:T,g x.val := by
  classical
  change _ = ∑x∈T.attach,g x.val
  exact (Finset.sum_attach T g).symm

noncomputable def extend (d : E→V×V) (f : State d→ℝ) (s : Finset E) : ℝ := by
  classical
  exact if h : s∈boards d then f ⟨s,h⟩ else 0
theorem extend_eq (d : E→V×V) (f : State d→ℝ) (s : State d) :
    extend d f s.val=f s := by classical simp [extend,s.property]

def charge (m : Nat) := (3*m)^2*(m+1)^7

theorem restrictedGap [Nonempty E] (d : E→V×V) (f : State d→ℝ)
    (center : ∑s,f s=0) :
    (∑s,(f s)^2) ≤ (charge (Fintype.card E):ℝ)*∑s,∑e,(f s-f (act d e s))^2 := by
  classical
  let T := boards d
  let ff := extend d f
  have ex (s : State d) : ff s.val=f s := extend_eq d f s
  have ey (s : State d) (e : E) :
      ff (toggleLabel (adjacent d) s.val e)=f (act d e s) := ex (act d e s)
  have c : ∑s∈T,ff s=0 := by rw [sumState]; simpa only [ex] using center
  have raw := matching_gap d ff c
  change 2*(∑s∈T,(ff s)^2) ≤ (3*(Fintype.card E:ℝ))^2*
    ((Fintype.card E:ℝ)+1)^7*∑q∈T ×ˢ (Finset.univ : Finset E),
    (ff q.1-ff (toggleLabel (adjacent d) q.1 q.2))^2 at raw
  rw [Finset.sum_product' T Finset.univ (fun x e =>
    (ff x-ff (toggleLabel (adjacent d) x e))^2),
    sumState T (fun s => (ff s)^2), sumState T (fun x => ∑e:E,
      (ff x-ff (toggleLabel (adjacent d) x e))^2)] at raw
  simp only [ex,ey] at raw
  unfold charge
  push_cast
  have z : 0≤∑s,(f s)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

noncomputable def slot (d : E→V×V) (tag : E ↪ A) (a : A) : Equiv.Perm (State d) := by
  classical
  exact if h : ∃e,tag e=a then act d h.choose else Equiv.refl _
theorem slot_eq (d : E→V×V) (tag : E ↪ A) (e : E) :
    slot d tag (tag e)=act d e := by
  classical
  have h : ∃x,tag x=tag e := ⟨e,rfl⟩
  simp only [slot,dif_pos h,tag.injective h.choose_spec]

theorem slot_rev (d : E→V×V) (tag : E ↪ A) (a : A) (s : State d) :
    (slot d tag a).symm s=slot d tag a s := by
  classical
  unfold slot
  split <;> rfl

theorem slotGap [Nonempty E] [Fintype A] (d : E→V×V) (tag : E ↪ A)
    (f : State d→ℝ) (center : ∑s,f s=0) :
    (∑s,(f s)^2) ≤ (charge (Fintype.card E):ℝ)*∑s,∑a,(f s-f (slot d tag a s))^2 := by
  classical
  apply (restrictedGap d f center).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro s _
  let price := fun a => (f s-f (slot d tag a s))^2
  calc
    _ = ∑a∈(Finset.univ : Finset E).map tag,price a := by
      rw [Finset.sum_map]; simp only [price,slot_eq]
    _ ≤ ∑a,price a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)
end PEqualNP.Outside.Matching32582

namespace PEqualNP.Outside.L_meta_32577.Words

abbrev Bits (l : Nat) := Fin l → Bool

def split (l r : Nat) : Bits (l+r) ≃ Bits l × Bits r :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin l) (Fin r) Bool)

def castBits {l r : Nat} (h : l=r) : Bits l ≃ Bits r :=
  Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)

def blockCount : Nat → Nat
  | 0 => 1
  | k+1 => blockCount k + (blockCount k + blockCount k)

theorem blockCount_eq (k : Nat) : blockCount k = 3^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [blockCount,ih,pow_succ]; omega

def Branches (l : Nat) : Nat → Type
  | 0 => Bits l
  | k+1 => Branches l k × Branches l k × Branches l k

def unpack (l : Nat) : (k : Nat) → Bits (blockCount k*l) ≃ Branches l k
  | 0 => castBits (by simp [blockCount])
  | k+1 => by
    let s := blockCount k*l
    let e := unpack l k
    have h : blockCount (k+1)*l = s+(s+s) := by simp [blockCount,s,Nat.add_mul]
    exact (castBits h).trans ((split s (s+s)).trans
      (Equiv.prodCongr e ((split s s).trans (Equiv.prodCongr e e))))

def padded (k l p : Nat) : Bits (blockCount k*l+p) ≃ Branches l k × Bits p :=
  (split (blockCount k*l) p).trans (Equiv.prodCongr (unpack l k) (Equiv.refl _))

def goodEquiv {A B C : Type} (e : A ≃ B × C) (G : B → Prop) :
    {a : A // G (e a).1} ≃ {b : B // G b} × C where
  toFun a := (⟨(e a.val).1,a.property⟩,(e a.val).2)
  invFun q := ⟨e.symm (q.1.val,q.2),by simp [q.1.property]⟩
  left_inv := by rintro ⟨a,ha⟩; apply Subtype.ext; simp
  right_inv := by rintro ⟨⟨b,hb⟩,c⟩; simp

theorem finite_good {B : Type} [Finite B] (l p : Nat) (e : Bits (l+p) ≃ B × Bits p)
    (G : B → Prop) :
    Nat.card {s : Bits (l+p) // G (e s).1} = Nat.card {b : B // G b} * 2^p := by
  rw [Nat.card_congr (goodEquiv e G),Nat.card_prod]
  simp [Nat.card_eq_fintype_card]

theorem padded_bound {B : Type} [Finite B] (l p a : Nat) (e : Bits (l+p) ≃ B × Bits p)
    (G : B → Prop) (h : (2^a-1)*2^l ≤ 2^a*Nat.card {b : B // G b}) :
    (2^a-1)*2^(l+p) ≤ 2^a*Nat.card {s : Bits (l+p) // G (e s).1} := by
  rw [finite_good l p e G,pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

end PEqualNP.Outside.L_meta_32577.Words
namespace PEqualNP.Outside.L_meta_32582.LiftMass

variable {S U T F W : Type*}
def emit (draw : T → S) (lift : S × U ≃ F) (code : F → W) (t : T×U) : W :=
  code (lift (draw t.1,t.2))

/-- A source tape reaching the first component extends in exactly one way
through the independent fair lift to reach the prescribed final witness. -/
def fiber (draw : T → S) (lift : S × U ≃ F) (code : F → W) (inj : Function.Injective code) (f : F) :
    {t : T×U // emit draw lift code t = code f} ≃
      {t : T // draw t = (lift.symm f).1} where
  toFun t := ⟨t.val.1, by
    have h : (draw t.val.1,t.val.2) = lift.symm f := (lift.eq_symm_apply).2 (inj t.property)
    exact congrArg Prod.fst h⟩
  invFun a := ⟨(a.val,(lift.symm f).2),by
    change code (lift (draw a.val,(lift.symm f).2)) = code f
    rw [a.property]
    exact congrArg code (lift.apply_symm_apply f)⟩
  left_inv a := by
    have h : (draw a.val.1,a.val.2) = lift.symm f := (lift.eq_symm_apply).2 (inj a.property)
    apply Subtype.ext
    exact Prod.ext rfl (congrArg Prod.snd h).symm
  right_inv a := by apply Subtype.ext; rfl

theorem window (draw : T → S) (lift : S × U ≃ F) (code : F → W) (inj : Function.Injective code)
    (b : Nat) (base : ∀ s : S,
      (b-1)*Nat.card T ≤ b*Nat.card S*Nat.card {t : T // draw t=s} ∧
      b*Nat.card S*Nat.card {t : T // draw t=s} ≤ (b+1)*Nat.card T) (f : F) :
    (b-1)*Nat.card (T×U) ≤ b*Nat.card F*Nat.card {t : T×U // emit draw lift code t=code f} ∧
    b*Nat.card F*Nat.card {t : T×U // emit draw lift code t=code f} ≤ (b+1)*Nat.card (T×U) := by
  have size : Nat.card F = Nat.card S * Nat.card U := by
    rw [← Nat.card_prod]
    exact Nat.card_congr lift.symm
  have count := Nat.card_congr (fiber draw lift code inj f)
  rw [count,size,Nat.card_prod]
  obtain ⟨lo,hi⟩ := base (lift.symm f).1
  constructor
  · simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right (Nat.card U) lo
  · simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right (Nat.card U) hi

end PEqualNP.Outside.L_meta_32582.LiftMass
namespace PEqualNP.Outside.Flat32582
open PEqualNP.Outside.Sampler32582 PEqualNP.Outside.L_meta_32577.Words
open PEqualNP.Outside.L_meta_32582

def headBit : Bits 1 ≃ Bool where
  toFun f := f 0
  invFun b := fun _ => b
  left_inv f := by funext i; exact congrArg f (Subsingleton.elim _ _)
  right_inv _ := rfl

def block (w : Nat) : Bits (w+1) ≃ Bool × Bits w :=
  (castBits (Nat.add_comm w 1)).trans ((split 1 w).trans
    (Equiv.prodCongr headBit (Equiv.refl _)))

def unpackWalk (w : Nat) : (t : Nat) → Bits (t*(w+1)) ≃ Tape (Bits w) t
  | 0 => {
      toFun := fun _ => PUnit.unit
      invFun := fun _ i => Fin.elim0 (Fin.cast (by simp) i)
      left_inv := fun f => by funext i; exact Fin.elim0 (Fin.cast (by simp) i)
      right_inv := fun _ => rfl }
  | t+1 => (castBits (Nat.succ_mul t (w+1))).trans
      ((split (t*(w+1)) (w+1)).trans ((Equiv.prodCongr (unpackWalk w t) (block w)).trans
        (Equiv.prodComm _ _)))

def unpackLift (w t k p : Nat) :
    Bits (t*(w+1)+k+p) ≃ (Tape (Bits w) t × Bits k) × Bits p :=
  (split (t*(w+1)+k) p).trans (Equiv.prodCongr ((split (t*(w+1)) k).trans
    (Equiv.prodCongr (unpackWalk w t) (Equiv.refl _))) (Equiv.refl _))

theorem whole {S F W : Type} [Finite S] [Finite F] (w t k p b : Nat)
    (draw : Tape (Bits w) t → S) (lift : S × Bits k ≃ F)
    (code : F → W) (inj : Function.Injective code)
    (base : ∀ s, (b-1)*Nat.card (Tape (Bits w) t) ≤
       b*Nat.card S*Nat.card {q // draw q=s} ∧
       b*Nat.card S*Nat.card {q // draw q=s} ≤ (b+1)*Nat.card (Tape (Bits w) t)) (f : F) :
    let ell := t*(w+1)+k+p
    let emit := fun q => LiftMass.emit draw lift code ((unpackLift w t k p) q).1
    (b-1)*2^ell ≤ b*Nat.card F*Nat.card {q : Bits ell // emit q=code f} ∧
      b*Nat.card F*Nat.card {q : Bits ell // emit q=code f} ≤ (b+1)*2^ell := by
  dsimp only
  let s := t*(w+1)+k
  let R := Tape (Bits w) t × Bits k
  let G := fun q : R => LiftMass.emit draw lift code q=code f
  have count := finite_good s p (unpackLift w t k p) G
  have cardR : Nat.card R=2^s := by
    have e : Bits s ≃ R := (split (t*(w+1)) k).trans
      (Equiv.prodCongr (unpackWalk w t) (Equiv.refl _))
    rw [Nat.card_congr e.symm]
    simp [Nat.card_eq_fintype_card]
  obtain ⟨lo,hi⟩ := LiftMass.window draw lift code inj b base f
  change (b-1)*Nat.card R ≤ b*Nat.card F*Nat.card {q : R // G q} at lo
  change b*Nat.card F*Nat.card {q : R // G q} ≤ (b+1)*Nat.card R at hi
  rw [cardR] at lo hi
  change (b-1)*2^(s+p)≤b*Nat.card F*Nat.card {q : Bits (s+p) // G ((unpackLift w t k p) q).1} ∧ _
  rw [count,pow_add]
  constructor
  · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (2^p) lo
  · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (2^p) hi

theorem degree (P m b w d k : Nat) (hp : 4≤P) (hm : m+1≤P^2)
    (hb : b≤P) (hw : w≤m+1) (hd : d≤2*(m+1)) (hk : k≤P) :
    (4*d*((3*m)^2*(m+1)^7)*(2*(2*m)+2*b))*(w+1)+k ≤ P^29 := by
  have sq : P≤P^2 := by nlinarith
  have m2 : m≤P^2 := by omega
  have d2 : d≤2*P^2 := by omega
  have w2 : w+1≤2*P^2 := by omega
  have b2 : 2*(2*m)+2*b≤6*P^2 := by omega
  have up : (4*d*((3*m)^2*(m+1)^7)*(2*(2*m)+2*b))*(w+1) ≤
      (4*(2*P^2)*((3*P^2)^2*(P^2)^7)*(6*P^2))*(2*P^2) := by gcongr
  have eq : (4*(2*P^2)*((3*P^2)^2*(P^2)^7)*(6*P^2))*(2*P^2)=864*P^24 := by ring
  rw [eq] at up
  have pk : P≤P^24 := by
    calc P=P^1 := by simp
         _ ≤ P^24 := Nat.pow_le_pow_right (by omega) (by omega)
  have mult : 865≤P^5 := by
    have h := Nat.pow_le_pow_left hp 5
    norm_num at h
    omega
  calc
    _ ≤ 865*P^24 := by omega
    _ ≤ P^5*P^24 := Nat.mul_le_mul_right _ mult
    _ = P^29 := by ring
end PEqualNP.Outside.Flat32582
namespace PEqualNP.Outside.Fair32582
open PEqualNP.Outside.Sampler32582 PEqualNP.Outside.Matching32582
open PEqualNP.Outside.Flat32582 PEqualNP.Outside.L_meta_32582
open PEqualNP.Outside.L_meta_32577.Words

def time (m w b : Nat) := (4*2^w*charge m)*(2*(2*m)+2*b)
variable {E V F W : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
theorem matchWindow [Nonempty E] {w : Nat} (d : E→V×V) (tag : E ↪ Bits w)
    (b : Nat) (hb : 1≤b) (s : State d) :
    let t := time (Fintype.card E) w b
    (b-1)*Nat.card (Tape (Bits w) t) ≤
      b*Nat.card (State d)*mass (slot d tag) (zero d) t s ∧
      b*Nat.card (State d)*mass (slot d tag) (zero d) t s ≤ (b+1)*Nat.card (Tape (Bits w) t) := by
  classical
  have hg : 0<charge (Fintype.card E) := by
    have hm := Fintype.card_pos (α:=E)
    unfold charge
    positivity
  have h := walkWindow (slot d tag) (zero d) (slot_rev d tag) (Fintype.card E) b
    (charge (Fintype.card E)) (stateCount d) hb hg (slotGap d tag) s
  simpa only [time,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using h

theorem liftedWindow [Nonempty E] [Finite F] {w : Nat} (d : E→V×V) (tag : E ↪ Bits w)
    (b k p : Nat) (hb : 1≤b) (lift : State d × Bits k ≃ F)
    (code : F→W) (inj : Function.Injective code) (f : F) :
    let t := time (Fintype.card E) w b
    let ell := t*(w+1)+k+p
    let word := fun q => LiftMass.emit (draw (slot d tag) (zero d) t) lift code ((unpackLift w t k p) q).1
    (b-1)*2^ell≤b*Nat.card F*Nat.card {q : Bits ell // word q=code f} ∧
    b*Nat.card F*Nat.card {q : Bits ell // word q=code f}≤(b+1)*2^ell := by
  let t := time (Fintype.card E) w b
  exact whole w t k p b (draw (slot d tag) (zero d) t) lift code inj (matchWindow d tag b hb) f

theorem onlyEmpty (d : E→V×V) (empty : Fintype.card E=0) (s : State d) : s=zero d := by
  haveI := Fintype.card_eq_zero_iff.mp empty
  apply Subtype.ext
  ext e
  exact isEmptyElim e

end PEqualNP.Outside.Fair32582
namespace PEqualNP.Outside.Fair32582
open PEqualNP.Outside.Sampler32582 PEqualNP.Outside.Matching32582
open PEqualNP.Outside.Flat32582 PEqualNP.Outside.L_meta_32582
open PEqualNP.Outside.L_meta_32577.Words
variable {E V F W : Type} [Fintype E] [DecidableEq E] [DecidableEq V]

theorem arbitraryMatchWindow {w : Nat} (d : E→V×V) (tag : E ↪ Bits w)
    (b : Nat) (hb : 1≤b) (s : State d) :
    let t := time (Fintype.card E) w b
    (b-1)*Nat.card (Tape (Bits w) t) ≤
      b*Nat.card (State d)*mass (slot d tag) (zero d) t s ∧
      b*Nat.card (State d)*mass (slot d tag) (zero d) t s ≤ (b+1)*Nat.card (Tape (Bits w) t) := by
  classical
  by_cases nonempty : Nonempty E
  · letI := nonempty
    exact matchWindow d tag b hb s
  · haveI : IsEmpty E := not_nonempty_iff.mp nonempty
    have m0 : Fintype.card E=0 := Fintype.card_eq_zero
    have tm : time (Fintype.card E) w b=0 := by simp [time,charge,m0]
    letI : Unique (State d) := ⟨⟨zero d⟩,onlyEmpty d m0⟩
    have hstate : Nat.card (State d)=1 := by simp [Nat.card_eq_fintype_card]
    have ht : Nat.card (Tape (Bits w) 0)=1 := by change Nat.card PUnit.{1}=1; simp
    have hf : mass (slot d tag) (zero d) 0 s=1 := by
      rw [onlyEmpty d m0 s]
      change Nat.card {q : PUnit.{1} // zero d=zero d}=1
      simp
    dsimp only
    rw [tm,hf,ht,hstate]
    simp

theorem fixedTape [Finite F] (P w b k : Nat) (d : E→V×V) (tag : E ↪ Bits w)
    (hp : 4≤P) (hm : Fintype.card E+1≤P^2) (hb : 1≤b) (hbP : b≤P)
    (hw : w≤Fintype.card E+1) (hd : 2^w≤2*(Fintype.card E+1)) (hk : k≤P)
    (lift : State d × Bits k ≃ F) (code : F→W) (inj : Function.Injective code) :
    ∃ word : Bits (P^29)→W, (∀ q,∃ f : F,word q=code f) ∧ ∀ f : F,
      (b-1)*2^(P^29)≤b*Nat.card F*Nat.card {q // word q=code f} ∧
      b*Nat.card F*Nat.card {q // word q=code f}≤(b+1)*2^(P^29) := by
  let m := Fintype.card E
  let t := time m w b
  let n := t*(w+1)+k
  let pad := P^29-n
  have fit : n≤P^29 := degree P m b w (2^w) k hp hm hbP hw hd hk
  have eq : P^29=n+pad := by dsimp [pad]; omega
  let go := draw (slot d tag) (zero d) t
  suffices ∀ len, len=n+pad →
      ∃ word : Bits len→W, (∀q,∃f:F,word q=code f) ∧ ∀f:F,
        (b-1)*2^len≤b*Nat.card F*Nat.card {q // word q=code f} ∧
        b*Nat.card F*Nat.card {q // word q=code f}≤(b+1)*2^len from this _ eq
  rintro _ rfl
  refine ⟨fun q => LiftMass.emit go lift code ((unpackLift w t k pad) q).1,?_,?_⟩
  · intro q
    exact ⟨_,rfl⟩
  · intro f
    exact whole w t k pad b go lift code inj (arbitraryMatchWindow d tag b hb) f
end PEqualNP.Outside.Fair32582
namespace PEqualNP.Outside.Events32577
open scoped BigOperators

def fibers {A S : Type} (draw : A → S) (ok : S → Prop) :
    (Σ s : {s // ok s}, {a // draw a=s.1}) ≃ {a // ok (draw a)} where
  toFun x := ⟨x.2.1,x.2.2.symm ▸ x.1.2⟩
  invFun x := ⟨⟨draw x.1,x.2⟩,⟨x.1,rfl⟩⟩
  right_inv _ := rfl
  left_inv := by rintro ⟨⟨s,hs⟩,⟨a,h⟩⟩; cases h; rfl

theorem window {A S : Type} [Finite A] [Finite S] (draw : A → S) (ok : S → Prop) (H : Nat)
    (point : ∀ s, (H-1)*Nat.card A ≤ H*Nat.card S*Nat.card {a // draw a=s} ∧
      H*Nat.card S*Nat.card {a // draw a=s} ≤ (H+1)*Nat.card A) :
    (H-1)*Nat.card A*Nat.card {s // ok s} ≤ H*Nat.card S*Nat.card {a // ok (draw a)} ∧
    H*Nat.card S*Nat.card {a // ok (draw a)} ≤ (H+1)*Nat.card A*Nat.card {s // ok s} := by
  classical
  letI := Fintype.ofFinite {s // ok s}
  have count := Nat.card_congr (fibers draw ok)
  rw [Nat.card_sigma] at count
  have lo := Finset.sum_le_sum (s := (Finset.univ : Finset {s // ok s})) (fun s _ => (point s.1).1)
  have hi := Finset.sum_le_sum (s := (Finset.univ : Finset {s // ok s})) (fun s _ => (point s.1).2)
  have sm : (∑ y : {s // ok s}, H*Nat.card S*Nat.card {a // draw a=y.1}) =
      H*Nat.card S*Nat.card {a // ok (draw a)} := by
    rw [←count,Finset.mul_sum]
  rw [sm] at lo hi
  simpa only [Nat.card_eq_fintype_card (α:={s // ok s}),Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Nat.mul_comm (Fintype.card {s // ok s})] using And.intro lo hi

theorem bias (H T N A E : ℝ) (h : 0<H) (t : 0<T) (n : 0<N) (en : E≤N)
    (lo : (H-1)*T*E ≤ H*N*A) (hi : H*N*A ≤ (H+1)*T*E) :
    |A/T-E/N| ≤ 1/H := by
  have pos : 0<H*T*N := by positivity
  rw [abs_le]
  constructor
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    field_simp [ne_of_gt h,ne_of_gt t,ne_of_gt n]
    nlinarith [mul_le_mul_of_nonneg_left en t.le]
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    field_simp [ne_of_gt h,ne_of_gt t,ne_of_gt n]
    nlinarith [mul_le_mul_of_nonneg_left en t.le]

open PEqualNP.Outside.Sampler32582 PEqualNP.Outside.Matching32582
open PEqualNP.Outside.L_meta_32577.Words PEqualNP.Outside.Fair32582

theorem avoid {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {w : Nat} (d : E→V×V) (tag : E ↪ Bits w) (H : Nat) (hh : 1≤H) (e : E) :
    let T := time (Fintype.card E) w H
    let roll := draw (slot d tag) (zero d) T
    let event := fun s : State d => e ∉ s.1
    (H-1)*Nat.card (Tape (Bits w) T)*Nat.card {s // event s} ≤
      H*Nat.card (State d)*Nat.card {a // event (roll a)} ∧
    H*Nat.card (State d)*Nat.card {a // event (roll a)} ≤
      (H+1)*Nat.card (Tape (Bits w) T)*Nat.card {s // event s} := by
  dsimp only
  apply window
  exact arbitraryMatchWindow d tag H hh

end PEqualNP.Outside.Events32577
