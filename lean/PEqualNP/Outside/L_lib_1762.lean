import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1762_aux

open Finset

private def Ideal {V : Type} (r : V → V → Prop) (A : Finset V) : Prop :=
  ∀ i j, r i j → j ∈ A → i ∈ A

private noncomputable def ideals {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop) :
    Finset (Finset V) := by
  classical
  exact univ.filter (Ideal r)

private noncomputable def below {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    (X : Finset V) : Finset (Finset V) := (ideals r).filter (· ⊆ X)

private theorem mem_below {V : Type} [Fintype V] [DecidableEq V] {r : V → V → Prop}
    {X A : Finset V} : A ∈ below r X ↔ Ideal r A ∧ A ⊆ X := by
  simp [below,ideals]

private noncomputable def tops {V : Type} (r : V → V → Prop) (A : Finset V) : Finset V := by
  classical
  exact A.filter (fun i => ∀ j ∈ A, ¬ r i j)

private noncomputable def bottoms {V : Type} [DecidableEq V] (r : V → V → Prop)
    (X B : Finset V) : Finset V := by
  classical
  exact (X\B).filter (fun i => ∀ j ∈ X\B, ¬ r j i)

private theorem tops_mem {V : Type} {r : V → V → Prop} {A : Finset V} {x : V} :
    x ∈ tops r A ↔ x ∈ A ∧ ∀ y ∈ A, ¬ r x y := by simp [tops]

private theorem bottoms_mem {V : Type} [DecidableEq V] {r : V → V → Prop}
    {X B : Finset V} {x : V} :
    x ∈ bottoms r X B ↔ x ∈ X\B ∧ ∀ y ∈ X\B, ¬ r y x := by simp [bottoms]

private theorem down_middle {V : Type} [DecidableEq V] {r : V → V → Prop} {A T : Finset V}
    (hA : Ideal r A) (hT : T ⊆ tops r A) : Ideal r (A\T) := by
  intro i j hij hj
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
  exact mem_sdiff.mpr ⟨hA _ _ hij hj, fun hi => (tops_mem.mp (hT hi)).2 _ hj hij⟩

private theorem to_bottom {V : Type} [DecidableEq V] {r : V → V → Prop}
    {X A T : Finset V} (hx : A ⊆ X) (hA : Ideal r A) (hT : T ⊆ tops r A) :
    T ⊆ bottoms r X (A\T) := by
  intro x hxT
  have ha := (tops_mem.mp (hT hxT)).1
  apply bottoms_mem.mpr
  refine ⟨mem_sdiff.mpr ⟨hx ha,fun h => (mem_sdiff.mp h).2 hxT⟩,?_⟩
  intro y hy hr
  have hyA := hA _ _ hr ha
  by_cases hyt : y ∈ T
  · exact (tops_mem.mp (hT hyt)).2 _ ha hr
  · exact (mem_sdiff.mp hy).2 (mem_sdiff.mpr ⟨hyA,hyt⟩)

private theorem extend_bottom {V : Type} [DecidableEq V] {r : V → V → Prop} {X B T : Finset V}
    (hX : Ideal r X) (hB : Ideal r B) (hT : T ⊆ bottoms r X B) :
    Ideal r (B ∪ T) ∧ T ⊆ tops r (B ∪ T) := by
  constructor
  · intro i j hij hj
    rcases mem_union.mp hj with hj | hj
    · exact mem_union_left _ (hB _ _ hij hj)
    · have H := bottoms_mem.mp (hT hj)
      by_cases hb : i ∈ B
      · exact mem_union_left _ hb
      · exact (H.2 i (mem_sdiff.mpr ⟨hX _ _ hij (mem_sdiff.mp H.1).1,hb⟩) hij).elim
  · intro i hi
    have H := bottoms_mem.mp (hT hi)
    refine tops_mem.mpr ⟨mem_union_right _ hi,fun j hj h => ?_⟩
    rcases mem_union.mp hj with hj | hj
    · exact (mem_sdiff.mp H.1).2 (hB _ _ h hj)
    · exact (bottoms_mem.mp (hT hj)).2 i H.1 h

private theorem bottoms_live {V : Type} [DecidableEq V] {r : V → V → Prop}
    (hr : ∀ i, ¬ r i i) (ht : ∀ i j k, r i j → r j k → r i k)
    {X B : Finset V} (hB : B ⊆ X) (hne : B ≠ X) : (bottoms r X B).Nonempty := by
  classical
  let S := X\B
  have hs : S.Nonempty := by
    by_contra h
    have he : X\B = ∅ := not_nonempty_iff_eq_empty.mp h
    exact hne (hB.antisymm (sdiff_eq_empty_iff_subset.mp he))
  let down (i : V) := S.filter (fun j => r j i)
  obtain ⟨i,hi,hmin⟩ := exists_min_image S (fun j => (down j).card) hs
  refine ⟨i,bottoms_mem.mpr ⟨hi,?_⟩⟩
  intro j hj hji
  have hin : insert j (down j) ⊆ down i := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨hj,hji⟩
    · obtain ⟨hx,hxj⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,ht _ _ _ hxj hji⟩
  have hle := card_le_card hin
  have hne : j ∉ down j := fun h => hr j (mem_filter.mp h).2
  rw [card_insert_of_notMem hne] at hle
  have hm := hmin j hj
  omega

private def parity {V : Type} (g : ℚ) (T : Finset V) : ℚ :=
  if T.card % 2 = 0 then g else g⁻¹

private theorem parity_cancel {V : Type} [DecidableEq V] {g : ℚ} (hg : g ≠ 0)
    {U : Finset V} (hU : U.Nonempty) : (∏ T ∈ U.powerset, parity g T) = 1 := by
  classical
  obtain ⟨a,ha⟩ := hU
  rw [← insert_erase ha,prod_powerset_insert (notMem_erase _ _)]
  rw [← prod_mul_distrib]
  refine prod_eq_one (fun T hT => ?_)
  have hne : a ∉ T := fun h => (notMem_erase a U) (mem_powerset.mp hT h)
  unfold parity
  rw [card_insert_of_notMem hne]
  by_cases h : T.card % 2 = 0
  · simp [h,show (T.card+1)%2 ≠ 0 by omega,hg]
  · simp [h,show (T.card+1)%2 = 0 by omega,hg]

private theorem mobius {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    (hr : ∀ i, ¬ r i i) (ht : ∀ i j k, r i j → r j k → r i k)
    (g : Finset V → ℚ) (hg : ∀ A, g A ≠ 0) {X : Finset V} (hX : Ideal r X) :
    (∏ A ∈ below r X, ∏ T ∈ (tops r A).powerset, parity (g (A\T)) T) = g X := by
  classical
  have hEq :
      (∏ p ∈ (below r X).sigma (fun A => (tops r A).powerset), parity (g (p.1\p.2)) p.2) =
        ∏ p ∈ (below r X).sigma (fun B => (bottoms r X B).powerset), parity (g p.1) p.2 := by
    apply prod_bij (fun p _ => ⟨p.1\p.2,p.2⟩)
    · rintro ⟨A,T⟩ h
      obtain ⟨ha,ht⟩ := mem_sigma.mp h
      obtain ⟨hId,hA⟩ := mem_below.mp ha
      have ht' := mem_powerset.mp ht
      exact mem_sigma.mpr ⟨mem_below.mpr ⟨down_middle hId ht',fun i hi => hA (mem_sdiff.mp hi).1⟩,
        mem_powerset.mpr (to_bottom hA hId ht')⟩
    · rintro ⟨A,T⟩ h ⟨B,U⟩ h' eq
      have sameT : T = U := congrArg (fun p : (Σ _ : Finset V, Finset V) => p.2) eq
      subst U
      have same : A\T = B\T := congrArg Sigma.fst eq
      have hTA : T ⊆ A := fun i hi => (tops_mem.mp (mem_powerset.mp (mem_sigma.mp h).2 hi)).1
      have hTB : T ⊆ B := fun i hi => (tops_mem.mp (mem_powerset.mp (mem_sigma.mp h').2 hi)).1
      have eqAB : A=B := by
        rw [← sdiff_union_of_subset hTA, ← sdiff_union_of_subset hTB,same]
      subst B
      rfl
    · rintro ⟨B,T⟩ h
      obtain ⟨hB,hT⟩ := mem_sigma.mp h
      obtain ⟨hBi,hBS⟩ := mem_below.mp hB
      have ht := mem_powerset.mp hT
      have hu := extend_bottom hX hBi ht
      have hTX : T ⊆ X := fun i hi => (mem_sdiff.mp (bottoms_mem.mp (ht hi)).1).1
      have hne : Disjoint B T := disjoint_left.mpr (fun i hi hi' =>
        (mem_sdiff.mp (bottoms_mem.mp (ht hi')).1).2 hi)
      have hEq : (B ∪ T)\T = B := by
        ext i
        by_cases hi : i ∈ T
        · have hni : i ∉ B := fun hh => disjoint_left.mp hne hh hi
          simp [hi,hni]
        · simp [hi]
      exact ⟨⟨B∪T,T⟩,mem_sigma.mpr ⟨mem_below.mpr ⟨hu.1,union_subset hBS hTX⟩,mem_powerset.mpr hu.2⟩,
        by dsimp; rw [hEq]⟩
    · intros; rfl
  rw [prod_sigma,prod_sigma] at hEq
  rw [hEq]
  have hx : X ∈ below r X := mem_below.mpr ⟨hX,Subset.rfl⟩
  rw [← mul_prod_erase _ _ hx]
  have h₁ : (∏ B ∈ (below r X).erase X,
      ∏ T ∈ (bottoms r X B).powerset, parity (g B) T) = 1 := by
    apply prod_eq_one
    intro B hb
    obtain ⟨hne,hB⟩ := mem_erase.mp hb
    exact parity_cancel (hg B) (bottoms_live hr ht (mem_below.mp hB).2 hne)
  rw [h₁,mul_one]
  have he : bottoms r X X = ∅ := by simp [bottoms]
  simp [he,parity]

private abbrev Mask (p : ℕ) := Finset (Fin p)
private abbrev Input (p M : ℕ) := Mask p → Fin (M+1)

private def base (p M : ℕ) : ℕ := 2^(p+1)*(M+1)
private noncomputable def height {p : ℕ} (r : Fin p → Fin p → Prop) (M : ℕ) (X : Mask p) : ℕ :=
  base p M * 2^((below r X).card)

private theorem base_pos (p M : ℕ) : 0 < base p M := by unfold base; positivity
private theorem height_ge {p M : ℕ} (r : Fin p → Fin p → Prop) (X : Mask p) :
    base p M ≤ height r M X := by
  unfold height
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (base p M)
    (Nat.succ_le_of_lt (show 0 < 2^(below r X).card by positivity))

private theorem height_pos {p M : ℕ} (r : Fin p → Fin p → Prop) (X : Mask p) :
    0 < height r M X := (base_pos _ _).trans_le (height_ge r X)

private noncomputable def factor {p : ℕ} (M : ℕ) (A : Mask p) : ℕ :=
  2 * (if A = ∅ then base p M else 1)

private theorem factor_ge {p M : ℕ} (A : Mask p) : 2 ≤ factor M A := by
  unfold factor
  split
  · have h := base_pos p M; omega
  · decide

private noncomputable def unitRatio {p M : ℕ} (r : Fin p → Fin p → Prop) (f : Input p M)
    (A : Mask p) : ℚ := ((height r M A : ℚ) + (f A).val) / (height r M A : ℚ)

private theorem unitRatio_pos {p M : ℕ} (r : Fin p → Fin p → Prop) (f : Input p M)
    (A : Mask p) : 0 < unitRatio r f A := by
  have h : (0 : ℚ) < height r M A := by exact_mod_cast height_pos r A
  unfold unitRatio
  positivity

private theorem unitRatio_bounds {p M : ℕ} (r : Fin p → Fin p → Prop) (f : Input p M)
    (A : Mask p) :
    1 ≤ unitRatio r f A ∧ unitRatio r f A ≤ 1 + (M : ℚ)/(base p M : ℚ) := by
  have hp := height_pos (M := M) r A
  have hpos : (0 : ℚ) < height r M A := by exact_mod_cast hp
  have hb : (0 : ℚ) < base p M := by exact_mod_cast base_pos p M
  have hle : (base p M : ℚ) ≤ height r M A := by exact_mod_cast height_ge (M := M) r A
  have hf : ((f A).val : ℚ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ (f A).isLt
  unfold unitRatio
  rw [add_div,div_self hpos.ne']
  constructor
  · have h : 0 ≤ ((f A).val : ℚ) / height r M A := by positivity
    linarith
  · exact add_le_add_right ((div_le_div_of_nonneg_right hf hpos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hb hle)) _

private noncomputable def numerator {p M : ℕ} (r : Fin p → Fin p → Prop) (f : Input p M)
    (A : Mask p) : ℕ :=
  factor M A * ∏ T ∈ (tops r A).powerset,
    if T.card % 2 = 0 then height r M (A\T) + (f (A\T)).val else height r M (A\T)

private noncomputable def denominator {p M : ℕ} (r : Fin p → Fin p → Prop) (f : Input p M)
    (A : Mask p) : ℕ :=
  ∏ T ∈ (tops r A).powerset,
    if T.card % 2 = 0 then height r M (A\T) else height r M (A\T) + (f (A\T)).val

private theorem den_pos {p M : ℕ} (r : Fin p → Fin p → Prop) (f : Input p M)
    (A : Mask p) : 0 < denominator r f A := by
  unfold denominator
  apply prod_pos
  intro T _
  have H := height_pos (M := M) r (A\T)
  split <;> omega

private theorem num_div_den {p M : ℕ} (r : Fin p → Fin p → Prop) (f : Input p M)
    (A : Mask p) :
    (numerator r f A : ℚ) / denominator r f A =
      (factor M A : ℚ) * ∏ T ∈ (tops r A).powerset, parity (unitRatio r f (A\T)) T := by
  unfold numerator denominator
  push_cast
  rw [mul_div_assoc, ← prod_div_distrib]
  congr 1
  apply prod_congr rfl
  intro T _
  by_cases h : T.card % 2 = 0 <;> simp [h,parity,unitRatio,inv_div]

private theorem power_lower (x : ℚ) (hx : 0 ≤ x) (hx' : 0 ≤ 1-x) (d : ℕ) :
    1-(d : ℚ)*x ≤ (1-x)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    calc
      1-((d+1 : ℕ) : ℚ)*x ≤ (1-(d : ℚ)*x)*(1-x) := by
        push_cast
        nlinarith only [mul_nonneg (mul_nonneg (by positivity : 0 ≤ (d : ℚ)) hx) hx]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih hx'

private theorem ratio_ge {p M : ℕ} (r : Fin p → Fin p → Prop) (f : Input p M)
    (A : Mask p) : 1 ≤ (numerator r f A : ℚ) / denominator r f A := by
  let X := (M : ℚ) / (base p M : ℚ)
  let U := (tops r A).powerset
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hb : (0 : ℚ) < base p M := by exact_mod_cast base_pos p M
  have baseBound : 2*(2^p)*M ≤ base p M := by
    unfold base
    rw [pow_succ,Nat.mul_comm (2^p) 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have hint : (U.card : ℚ) * X ≤ 1/2 := by
    have hu : U.card ≤ 2^p := by
      dsimp only [U]
      rw [card_powerset]
      have h := card_le_univ (s := tops r A)
      rw [Fintype.card_fin] at h
      exact Nat.pow_le_pow_right (by decide) h
    have he := (Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 hu)).trans baseBound
    have he' : (2 : ℚ)*(U.card : ℚ)*(M : ℚ) ≤ (base p M : ℚ) := by exact_mod_cast he
    dsimp only [X]
    rw [mul_div_assoc']
    apply (div_le_iff₀ hb).mpr
    linarith only [he']
  have realBound : X ≤ 1/2 := by
    have hp : (1 : ℚ) ≤ U.card := by
      have h : 1 ≤ U.card := card_pos.mpr ⟨∅,by simp [U]⟩
      exact_mod_cast h
    exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hX : X ≤ (U.card : ℚ)*X).trans hint
  have hx₀ : 0 ≤ 1-X := by linarith
  have each (T : Mask p) : 1-X ≤ parity (unitRatio r f (A\T)) T := by
    have h := unitRatio_bounds r f (A\T)
    have hp := unitRatio_pos r f (A\T)
    unfold parity
    split
    · linarith only [h.1,hX]
    · rw [inv_eq_one_div]
      apply (le_div_iff₀ hp).mpr
      calc
        (1-X)*unitRatio r f (A\T) ≤ (1-X)*(1+X) := mul_le_mul_of_nonneg_left h.2 hx₀
        _ ≤ 1 := by nlinarith only [sq_nonneg X]
  have hp : (1-X)^U.card ≤ ∏ T ∈ U, parity (unitRatio r f (A\T)) T := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => hx₀) (fun T _ => each T)
  have hh : (1/2 : ℚ) ≤ ∏ T ∈ U, parity (unitRatio r f (A\T)) T := by
    exact (show (1/2 : ℚ) ≤ 1-(U.card : ℚ)*X by linarith only [hint]).trans ((power_lower X hX hx₀ _).trans hp)
  rw [num_div_den]
  have hf : (2 : ℚ) ≤ factor M A := by exact_mod_cast factor_ge (M := M) A
  exact (by norm_num : (1 : ℚ) = 2*(1/2)) ▸ mul_le_mul hf hh (by norm_num) (by positivity)

private noncomputable def dials {p : ℕ} (r : Fin p → Fin p → Prop) (M : ℕ) (A : Mask p) : ℕ :=
  ∏ f : Input p M, denominator r f A

private noncomputable def cutoff {p M : ℕ} (r : Fin p → Fin p → Prop) (A : Mask p)
    (f : Input p M) : ℕ := by
  classical
  exact numerator r f A * ∏ g ∈ (univ : Finset (Input p M)).erase f, denominator r g A

private theorem dials_pos {p : ℕ} (r : Fin p → Fin p → Prop) (M : ℕ) (A : Mask p) :
    0 < dials r M A := prod_pos (fun f _ => den_pos r f A)

private theorem cutoff_fraction {p M : ℕ} (r : Fin p → Fin p → Prop) (A : Mask p) (f : Input p M) :
    (cutoff r A f : ℚ) / dials r M A = (numerator r f A : ℚ) / denominator r f A := by
  classical
  unfold dials cutoff
  rw [← mul_prod_erase univ (fun g : Input p M => denominator r g A) (mem_univ f)]
  push_cast
  have he : 0 < ∏ g ∈ (univ : Finset (Input p M)).erase f, (denominator r g A : ℚ) := by
    exact prod_pos (fun g _ => by exact_mod_cast den_pos r g A)
  exact mul_div_mul_right _ _ he.ne'

private theorem cutoff_ge {p M : ℕ} (r : Fin p → Fin p → Prop) (A : Mask p) (f : Input p M) :
    dials r M A ≤ cutoff r A f := by
  have he := ratio_ge r f A
  rw [← cutoff_fraction] at he
  have hD : (0 : ℚ) < dials r M A := by exact_mod_cast dials_pos r M A
  have hh := (le_div_iff₀ hD).mp he
  rw [one_mul] at hh
  exact_mod_cast hh

private theorem product_factor {p M : ℕ} (r : Fin p → Fin p → Prop) (X : Mask p) :
    (∏ A ∈ below r X, (factor M A : ℚ)) = (height r M X : ℚ) := by
  classical
  have hm : ∅ ∈ below r X := mem_below.mpr ⟨by simp [Ideal],empty_subset _⟩
  unfold factor height
  push_cast
  rw [prod_mul_distrib,prod_const,mul_comm]
  congr 1
  rw [prod_eq_single (∅ : Mask p)]
  · simp
  · intro A _ hn
    simp [hn]
  · exact (fun hf => (hf hm).elim)

private theorem program {p M : ℕ} (r : Fin p → Fin p → Prop)
    (hr : ∀ i, ¬ r i i) (ht : ∀ i j k, r i j → r j k → r i k) (X : Mask p) (hX : Ideal r X)
    (f : Input p M) :
    (∏ A ∈ ideals r, if A ⊆ X then cutoff r A f else dials r M A) =
      (∏ A ∈ ideals r, dials r M A) * (height r M X + (f X).val) := by
  classical
  let g (A : Mask p) : ℚ := (numerator r f A : ℚ) / denominator r f A
  have he (A : Mask p) : (dials r M A : ℚ) * g A = (cutoff r A f : ℚ) := by
    have h : (0 : ℚ) < dials r M A := by exact_mod_cast dials_pos r M A
    rw [mul_comm]
    exact (eq_div_iff h.ne').mp (cutoff_fraction r A f).symm
  have hh : (∏ A ∈ below r X, g A) = (height r M X : ℚ) + (f X).val := by
    simp_rw [g,num_div_den]
    rw [prod_mul_distrib,product_factor,mobius r hr ht (unitRatio r f)
      (fun A => (unitRatio_pos r f A).ne') hX]
    unfold unitRatio
    have hpos : (0 : ℚ) < height r M X := by exact_mod_cast height_pos r X
    field_simp
  have eq (A : Mask p) : ((if A ⊆ X then cutoff r A f else dials r M A) : ℚ) =
        (dials r M A : ℚ) * (if A ⊆ X then g A else 1) := by
    by_cases h : A⊆X <;> simp [h,he]
  have hcast : ((∏ A ∈ ideals r, if A ⊆ X then cutoff r A f else dials r M A) : ℚ) =
      ((∏ A ∈ ideals r, dials r M A) * (height r M X + (f X).val) : ℕ) := by
    push_cast
    simp_rw [eq]
    rw [prod_mul_distrib,← prod_filter]
    exact congrArg (fun x => (∏ A ∈ ideals r, (dials r M A : ℚ))*x) hh
  exact_mod_cast hcast

private theorem cutoff_pos {p M : ℕ} (r : Fin p → Fin p → Prop) (A : Mask p) (f : Input p M) :
    0 < cutoff r A f := (dials_pos r M A).trans_le (cutoff_ge r A f)

private noncomputable def width {p : ℕ} (r : Fin p → Fin p → Prop) (M : ℕ) (A : Mask p) : ℕ :=
  (∑ f : Input p M, cutoff r A f) + dials r M A

private theorem cutoff_le_width {p M : ℕ} (r : Fin p → Fin p → Prop) (A : Mask p) (f : Input p M) :
    cutoff r A f ≤ width r M A := by
  unfold width
  exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ f)).trans (Nat.le_add_right _ _)

private theorem le_width {p : ℕ} (r : Fin p → Fin p → Prop) (M : ℕ) (A : Mask p) :
    dials r M A ≤ width r M A := by unfold width; omega

private def Covers {L R : Type} (E : L → R → Prop) (x : R → Bool) (y : L → Bool) : Prop :=
  ∀ l r, E l r → x r = true ∨ y l = true

private def Closed {L : Type} (E : L → L → Prop) (x : L → Bool) : Prop :=
  ∀ i j, E i j → x j = false → x i = false

private noncomputable def Pay {L R : Type} [Fintype L] [Fintype R]
    (u : L → ℕ) (v : R → ℕ) (x : L → Bool) (y : R → Bool) : ℕ :=
  (∑ i, if x i then u i else 0) + ∑ i, if y i then v i else 0

private theorem paired_cost {L : Type} [Fintype L] (a : L → ℕ) (ha : ∀ i, 0 < a i)
    (E : L → L → Prop) (hE : ∀ i, E i i) (R : L → ℕ)
    (x y : L → Bool) (h : Covers E x y) :
    (∑ i, a i) ≤ Pay a (fun i => a i + R i) x y ∧
    (Pay a (fun i => a i + R i) x y = (∑ i, a i) ↔
      (∀ i, y i = !x i) ∧ (∀ i, R i ≠ 0 → x i = true)) := by
  classical
  unfold Pay
  rw [← sum_add_distrib]
  have hle (i : L) : a i ≤ (if x i then a i else 0) + (if y i then a i + R i else 0) := by
    rcases h i i (hE i) with hx | hy
    · simp [hx]
    · simp [hy]; omega
  refine ⟨sum_le_sum (fun i _ => hle i),?_⟩
  have hpt (i : L) :
      (if x i then a i else 0) + (if y i then a i + R i else 0) = a i ↔
      y i = !x i ∧ (R i ≠ 0 → x i = true) := by
    have hh := h i i (hE i)
    cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at hh ⊢
    have := ha i
    omega
  constructor
  · intro he
    have hall (i : L) := (hpt i).mp (((Finset.sum_eq_sum_iff_of_le
      (fun i _ => hle i)).mp he.symm i (mem_univ i)).symm)
    exact ⟨fun i => (hall i).1,fun i => (hall i).2⟩
  · rintro ⟨hy,hx⟩
    exact sum_congr rfl (fun i _ => (hpt i).mpr ⟨hy i,hx i⟩)

private theorem close_iff {L : Type} (E : L → L → Prop) (x : L → Bool) :
    Covers E x (fun i => !x i) ↔ Closed E x := by
  constructor
  · intro h i j he hj
    have HH := h i j he
    cases hi : x i <;> simp [hj,hi] at HH ⊢
  · intro h i j he
    by_cases hx : x j = true
    · exact Or.inl hx
    · have hf : x j = false := by cases he : x j <;> simp_all
      right
      simp [h i j he hf]

private abbrev J {p : ℕ} (r : Fin p → Fin p → Prop) := ↥(ideals r)
private abbrev Dial {p : ℕ} (r : Fin p → Fin p → Prop) (M : ℕ) :=
  Σ A : J r, Fin (width r M A.val)
private abbrev Slot {p : ℕ} (r : Fin p → Fin p → Prop) (M : ℕ) := Fin p ⊕ Dial r M

private def impl {p M : ℕ} (r : Fin p → Fin p → Prop) : Slot r M → Slot r M → Prop
  | .inl u, .inl v => u=v ∨ r u v
  | .inl u, .inr ⟨A,j⟩ => u ∈ A.val ∧ dials r M A.val ≤ j.val+1
  | .inr _, .inl _ => False
  | .inr ⟨A,i⟩, .inr ⟨B,j⟩ => A=B ∧ i.val ≤ j.val

private theorem impl_refl {p M : ℕ} (r : Fin p → Fin p → Prop) (i : Slot r M) :
    impl r i i := by cases i <;> simp [impl]

private def leftword {p M : ℕ} {r : Fin p → Fin p → Prop} (x : Slot r M → Bool) : Mask p :=
  Finset.univ.filter (fun i => x (.inl i) = false)

private theorem mem_leftword {p M : ℕ} {r : Fin p → Fin p → Prop} {x : Slot r M → Bool} {i : Fin p} :
    i ∈ leftword x ↔ x (.inl i) = false := by simp [leftword]

private theorem closed_ideal {p M : ℕ} {r : Fin p → Fin p → Prop} {x : Slot r M → Bool}
    (h : Closed (impl r) x) : Ideal r (leftword x) := by
  intro i j hij hj
  exact mem_leftword.mpr (h (.inl i) (.inl j) (Or.inr hij) (mem_leftword.mp hj))

private def DialClosed {d : ℕ} (f : Fin d → Bool) : Prop :=
  ∀ i j, i.val ≤ j.val → f j = false → f i = false

private def first {d : ℕ} (k : ℕ) (i : Fin d) : Bool := decide (k ≤ i.val)

private theorem prefix_word {d : ℕ} {f : Fin d → Bool} (h : DialClosed f) :
    ∃ k ≤ d, f = first k := by
  classical
  by_cases H : ∃ i, f i = true
  · let Q (j : ℕ) := ∃ i : Fin d, i.val = j ∧ f i = true
    have qex : ∃ j, Q j := by obtain ⟨i,hi⟩ := H; exact ⟨i.val,i,rfl,hi⟩
    let k := Nat.find qex
    obtain ⟨l,hl,ht⟩ := Nat.find_spec qex
    have hl' : l.val = k := hl
    refine ⟨k,by have := l.isLt; omega,?_⟩
    funext j
    by_cases hh : k ≤ j.val
    · have hv : f j = true := by
        cases hj : f j
        · have HH := (h l j (by omega) hj).symm.trans ht
          cases HH
        · rfl
      simp [first,hh,hv]
    · have hv : f j = false := by
        cases hj : f j
        · rfl
        · exact (Nat.find_min qex (show j.val < k by omega) ⟨j,rfl,hj⟩).elim
      simp [first,hh,hv]
  · refine ⟨d,le_rfl,?_⟩
    funext j
    cases h' : f j
    · simp [first,j.isLt.not_ge]
    · exact (H ⟨j,h'⟩).elim

private theorem first_false {d k : ℕ} {i : Fin d} : first k i = false ↔ i.val < k := by
  simp [first]

private theorem first_eq {d j k : ℕ} (hj : j ≤ d) (hk : k ≤ d)
    (h : (first j : Fin d → Bool) = first k) : j = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hh | hh
  · let i : Fin d := ⟨j,hh.trans_le hk⟩
    have h' := congrFun h i
    simp [first,i,Nat.not_le_of_gt hh] at h'
  · let i : Fin d := ⟨k,hh.trans_le hj⟩
    have h' := congrFun h i
    simp [first,i,Nat.not_le_of_gt hh] at h'

private def raised {p M : ℕ} (r : Fin p → Fin p → Prop) (f : Input p M) (i : Slot r M) :=
  match i with
  | .inl _ => False
  | .inr ⟨A,j⟩ => j.val+1 = cutoff r A.val f

private noncomputable def limit {p M : ℕ} (r : Fin p → Fin p → Prop) (f : Input p M)
    (X : Mask p) (A : J r) :=
  if A.val ⊆ X then cutoff r A.val f else dials r M A.val

private theorem limit_pos {p M : ℕ} (r : Fin p → Fin p → Prop) (f : Input p M)
    (X : Mask p) (A : J r) : 0 < limit r f X A := by
  unfold limit; split
  · exact cutoff_pos r _ f
  · exact dials_pos r M _

private theorem limit_width {p M : ℕ} (r : Fin p → Fin p → Prop) (f : Input p M)
    (X : Mask p) (A : J r) : limit r f X A ≤ width r M A.val := by
  unfold limit; split
  · exact cutoff_le_width r _ f
  · exact le_width r M _

private def setWord {p M : ℕ} {r : Fin p → Fin p → Prop} (X : Mask p)
    (k : (A : J r) → Fin (width r M A.val) → Bool) : Slot r M → Bool
  | .inl u => decide (u ∉ X)
  | .inr ⟨A,j⟩ => k A j

private def viable {p M : ℕ} {r : Fin p → Fin p → Prop} (f : Input p M)
    (X : Mask p) (x : Slot r M → Bool) : Prop :=
  Closed (impl r) x ∧ (∀ i, raised r f i → x i = true) ∧ leftword x = X

private theorem viable_iff {p M : ℕ} {r : Fin p → Fin p → Prop} (f : Input p M)
    {X : Mask p} (hX : Ideal r X) (x : Slot r M → Bool) :
    viable f X x ↔ ∃ k : ∀ A : J r, Fin (limit r f X A), x = setWord X (fun A => first (k A).val) := by
  classical
  constructor
  · rintro ⟨hc,hR,hX'⟩
    have hprefix (A : J r) : ∃ k ≤ width r M A.val, (fun j => x (.inr ⟨A,j⟩)) = first k :=
      prefix_word (fun i j h hj => hc (.inr ⟨A,i⟩) (.inr ⟨A,j⟩) ⟨rfl,h⟩ hj)
    choose k hkw hk using hprefix
    have hcut (A : J r) : k A < cutoff r A.val f := by
      let j : Fin (width r M A.val) := ⟨cutoff r A.val f - 1,by
        have := cutoff_le_width r A.val f
        have := cutoff_pos r A.val f
        omega⟩
      have hr : raised r f (.inr ⟨A,j⟩) := by
        change cutoff r A.val f - 1 + 1 = cutoff r A.val f
        have := cutoff_pos r A.val f
        omega
      have hv := hR _ hr
      have he := congrFun (hk A) j
      change x (.inr ⟨A,j⟩) = first (k A) j at he
      rw [he] at hv
      have hh : k A ≤ j.val := of_decide_eq_true hv
      change k A ≤ cutoff r A.val f - 1 at hh
      have := cutoff_pos r A.val f
      omega
    have hlim (A : J r) : k A < limit r f X A := by
      unfold limit
      split
      · exact hcut A
      · rename_i hn
        by_contra h'
        let j : Fin (width r M A.val) := ⟨dials r M A.val-1,by
          have := hcut A
          have := cutoff_le_width r A.val f
          have := dials_pos r M A.val
          omega⟩
        have he := congrFun (hk A) j
        change x (.inr ⟨A,j⟩) = first (k A) j at he
        have hD := dials_pos r M A.val
        have hf : x (.inr ⟨A,j⟩) = false := he.trans (first_false.mpr (by dsimp only [j]; omega))
        apply hn
        intro u hu
        rw [← hX']
        have H : dials r M A.val ≤ j.val+1 := by dsimp only [j]; omega
        exact mem_leftword.mpr (hc (.inl u) (.inr ⟨A,j⟩) ⟨hu,H⟩ hf)
    refine ⟨fun A => ⟨k A,hlim A⟩,?_⟩
    funext i
    rcases i with u | ⟨A,j⟩
    · change x (.inl u) = decide (u ∉ X)
      rw [← hX']
      cases he : x (.inl u) <;> simp [mem_leftword,he]
    · exact congrFun (hk A) j
  · rintro ⟨k,rfl⟩
    have port (u : Fin p) :
        setWord (M := M) X (fun A => first (k A).val) (.inl u) = false ↔ u ∈ X := by
      simp [setWord]
    have kcut (A : J r) : (k A).val < cutoff r A.val f := by
      have hh := (k A).isLt
      unfold limit at hh
      split at hh
      · exact hh
      · exact hh.trans_le (cutoff_ge r A.val f)
    refine ⟨?_,?_,?_⟩
    · rintro (u | ⟨A,i⟩) (v | ⟨B,j⟩) h he
      · exact (port u).mpr (h.elim (fun h => h.symm ▸ (port v).mp he)
          (fun h => hX _ _ h ((port v).mp he)))
      · have h' : j.val < (k B).val := first_false.mp he
        have hb : B.val ⊆ X := by
          by_contra hn
          have hq := (k B).isLt
          have ht' : limit r f X B = dials r M B.val := by simp [limit,hn]
          exact (not_lt_of_ge h.2) ((Nat.succ_le_of_lt h').trans_lt (hq.trans_le ht'.le))
        exact (port u).mpr (hb h.1)
      · exact h.elim
      · obtain ⟨hAB,hle⟩ := h
        subst B
        exact first_false.mpr (hle.trans_lt (first_false.mp he))
    · rintro (u | ⟨A,j⟩) H
      · exact H.elim
      · change j.val+1 = cutoff r A.val f at H
        change decide ((k A).val ≤ j.val) = true
        have h := kcut A
        exact decide_eq_true (by omega)
    · ext u
      exact mem_leftword.trans (port u)

private theorem viable_count {p M : ℕ} {r : Fin p → Fin p → Prop} (f : Input p M)
    {X : Mask p} (hX : Ideal r X) :
    Nat.card {x : Slot r M → Bool // viable f X x} = ∏ A ∈ ideals r,
      if A ⊆ X then cutoff r A f else dials r M A := by
  classical
  let enc (k : ∀ A : J r, Fin (limit r f X A)) : {x // viable f X x} :=
    ⟨setWord X (fun A => first (k A).val),(viable_iff f hX _).mpr ⟨k,rfl⟩⟩
  have henc : Function.Bijective enc := by
    constructor
    · intro k l he
      funext A
      apply Fin.ext
      have H : (first (k A).val : Fin (width r M A.val) → Bool) = first (l A).val := by
        funext j
        exact congrArg (fun w : {x // viable f X x} => w.val (.inr ⟨A,j⟩)) he
      exact first_eq ((k A).isLt.le.trans (limit_width r f X A))
        ((l A).isLt.le.trans (limit_width r f X A)) H
    · intro x
      obtain ⟨k,hk⟩ := (viable_iff f hX x.val).mp x.property
      exact ⟨k,Subtype.ext hk.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective enc henc),Nat.card_eq_fintype_card,Fintype.card_pi]
  simp only [Fintype.card_fin]
  change (∏ A : J r, limit r f X A) = _
  exact prod_coe_sort (ideals r) (fun A : Mask p => if A ⊆ X then cutoff r A f else dials r M A)

private def Contains {L : Type} [DecidableEq L] (C : Finset L) (i : L) : Bool := decide (i ∈ C)

private theorem contains_eq {L : Type} [DecidableEq L] (C : Finset L) (i : L) :
    Contains C i = true ↔ i ∈ C := by simp [Contains]

private def lcode {d : ℕ} (i : Fin d) : Fin (2*d) := i.castLE (by omega)
private def rcode {d : ℕ} (i : Fin d) : Fin (2*d) := ⟨d+i.val,by have := i.isLt; omega⟩

private theorem llt {d : ℕ} (i : Fin d) : (lcode i).val < d := i.isLt
private theorem rge {d : ℕ} (i : Fin d) : d ≤ (rcode i).val := by change d ≤ d+i.val; omega
private theorem l_inj {d : ℕ} : Function.Injective (@lcode d) :=
  fun _ _ h => Fin.ext (congrArg (@Fin.val (2*d)) h)
private theorem r_inj {d : ℕ} : Function.Injective (@rcode d) := by
  intro x y h
  apply Fin.ext
  have H : d+x.val=d+y.val := congrArg Fin.val h
  omega

private noncomputable def pairEquiv (d : ℕ) : Fin d ⊕ Fin d ≃ Fin (2*d) := by
  apply Equiv.ofBijective (Sum.elim lcode rcode)
  constructor
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (l_inj h)
    · have he := congrArg Fin.val h
      exact False.elim ((Nat.not_lt_of_ge ((show (lcode x).val = (rcode y).val from he).symm ▸ rge y)) (llt x))
    · have he := congrArg Fin.val h
      exact False.elim ((Nat.not_lt_of_ge ((show (rcode x).val = (lcode y).val from he) ▸ rge x)) (llt y))
    · exact congrArg Sum.inr (r_inj h)
  · intro x
    by_cases h : x.val < d
    · exact ⟨.inl ⟨x.val,h⟩,Fin.ext rfl⟩
    · have hx := x.isLt
      refine ⟨.inr ⟨x.val-d,by omega⟩,Fin.ext ?_⟩
      change d+(x.val-d)=x.val
      omega

private theorem paired_pay {L : Type} [Fintype L] {d : ℕ} (e : L ≃ Fin d)
    (u v : L → ℕ) (w : Fin (2*d) → ℕ)
    (hL : ∀ j, w (lcode (e j)) = u j) (hR : ∀ j, w (rcode (e j)) = v j)
    (C : Finset (Fin (2*d))) :
    (∑ i ∈ C, w i) = Pay u v (fun j => Contains C (lcode (e j))) (fun j => Contains C (rcode (e j))) := by
  classical
  have hsum : (∑ i ∈ C, w i) = ∑ i : Fin (2*d), if i ∈ C then w i else 0 := by
    rw [← sum_filter]
    congr 1
    ext i
    simp
  rw [hsum]
  rw [← (pairEquiv d).sum_comp (fun i => if i ∈ C then w i else 0),Fintype.sum_sum_type]
  have hl : (∑ j : Fin d, if pairEquiv d (.inl j) ∈ C then w (pairEquiv d (.inl j)) else 0) =
      ∑ i : L, if Contains C (lcode (e i)) then u i else 0 := by
    rw [← e.sum_comp]
    apply sum_congr rfl
    intro i _
    change (if lcode (e i) ∈ C then w (lcode (e i)) else 0) = _
    simp [Contains,hL]
  have hr : (∑ j : Fin d, if pairEquiv d (.inr j) ∈ C then w (pairEquiv d (.inr j)) else 0) =
      ∑ i : L, if Contains C (rcode (e i)) then v i else 0 := by
    rw [← e.sum_comp]
    apply sum_congr rfl
    intro i _
    change (if rcode (e i) ∈ C then w (rcode (e i)) else 0) = _
    simp [Contains,hR]
  rw [hl,hr]
  rfl

private theorem card_filter_any {U : Type} [Fintype U] (p : U → Prop) [DecidablePred p] :
    (univ.filter p).card = Nat.card {x // p x} := by
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype (univ.filter p) (fun x => by simp)).symm

private theorem count_equiv {L T : Type} [Fintype L] [Fintype T] [DecidableEq T]
    (l r : L → T) (inj : Function.Injective (Sum.elim l r))
    (sur : Function.Surjective (Sum.elim l r))
    (Q : (L → Bool) → Prop)
    (P : Finset T → Prop)
    (H : ∀ C, P C ↔ (∀ i, Contains C (r i) = !Contains C (l i)) ∧ Q (fun i => Contains C (l i))) :
    Nat.card {C // P C} = Nat.card {x // Q x} := by
  classical
  let f (C : {C // P C}) : {x // Q x} :=
    ⟨fun i => Contains C.val (l i), ((H _).mp C.property).2⟩
  have iF : Function.Injective f := by
    intro C D h
    apply Subtype.ext
    ext i
    obtain ⟨i,rfl⟩ := sur i
    have he := congrArg (fun x : {x // Q x} => x.val) h
    cases i with
    | inl j =>
      have h' := congrFun he j
      change Contains C.val (l j) = Contains D.val (l j) at h'
      exact (contains_eq _ _).symm.trans ((Iff.of_eq (congrArg (· = true) h')).trans (contains_eq _ _))
    | inr j =>
      change r j ∈ C.val ↔ r j ∈ D.val
      rw [← contains_eq, ← contains_eq, ((H _).mp C.property).1 j,
        ((H _).mp D.property).1 j]
      exact Iff.of_eq (congrArg (fun b : Bool => (!b) = true) (congrFun he j))
  have sF : Function.Surjective f := by
    intro x
    let e : L ⊕ L ≃ T := Equiv.ofBijective (Sum.elim l r) ⟨inj,sur⟩
    let vv := Sum.elim x.val (fun j => !x.val j)
    let C := (univ : Finset T).filter (fun i => vv (e.symm i) = true)
    have he (i : L ⊕ L) : Contains C (e i) = vv i := by
      cases hv : vv i <;> simp [Contains,C,hv,e.symm_apply_apply]
    have hL (j : L) : Contains C (l j) = x.val j := he (.inl j)
    have hR (j : L) : Contains C (r j) = !x.val j := he (.inr j)
    refine ⟨⟨C,(H _).mpr ⟨fun j => (hR j).trans (congrArg Bool.not (hL j).symm),?_⟩⟩,?_⟩
    · rw [funext hL]
      exact x.property
    · exact Subtype.ext (funext hL)
  exact Nat.card_congr (Equiv.ofBijective f ⟨iF,sF⟩)

private def Price {n : ℕ} (w : Fin n → ℕ) (R C : Finset (Fin n)) : ℕ :=
  ∑ i ∈ C, (w i + (if i ∈ R then 1 else 0))

private def Hit {n : ℕ} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

private def Profile {p n : ℕ} (s : Fin p → Fin n) (C : Finset (Fin n)) : Mask p :=
  univ.filter (fun i => s i ∉ C)

set_option maxHeartbeats 800000 in
private theorem build (p : ℕ) (a : Fin p → ℕ) (ha : ∀ i, 0 < a i)
    (r : Fin p → Fin p → Prop) (hr : ∀ i, ¬ r i i) (ht : ∀ i j k, r i j → r j k → r i k) (M : ℕ) :
  ∃ (scale n K : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (S D : Finset (Fin n)),
    0 < scale ∧ Function.Injective s ∧
    (∀ i, w (s i) = a i ∧ s i ∈ S) ∧ (∀ t ∈ D, w t = 1 ∧ t ∉ S) ∧
    (∀ t, 0 < w t) ∧ (∀ e ∈ G, e.1 < e.2 ∧ (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    ∀ f : Mask p → Nat, (∀ X ∈ ideals r, f X ≤ M) →
      ∃ R : Finset (Fin n), R ⊆ D ∧ R.card ≤ (ideals r).card ∧
      (∀ C, Hit G C → K ≤ Price w R C) ∧
      ∀ X : Mask p, Nat.card {C : Finset (Fin n) // Hit G C ∧ Price w R C = K ∧ Profile s C = X} =
        if X ∈ ideals r then scale * (height r M X + f X) else 0 := by
  classical
  let L := Slot r M
  let d := Fintype.card L
  let e : L ≃ Fin d := Fintype.equivFin L
  let ℓ (j : L) := lcode (e j)
  let ρ (j : L) := rcode (e j)
  let sh := (Equiv.sumCongr e e).trans (pairEquiv d)
  have shl (j : L) : sh (.inl j) = ℓ j := rfl
  have shr (j : L) : sh (.inr j) = ρ j := rfl
  let u : L → ℕ := Sum.elim a (fun _ => 1)
  let w (i : Fin (2*d)) := u ((sh.symm i).elim id id)
  have wol (j : L) : w (ℓ j) = u j := by rw [← shl]; change u ((sh.symm (sh (.inl j))).elim id id) = _; simp
  have wor (j : L) : w (ρ j) = u j := by rw [← shr]; change u ((sh.symm (sh (.inr j))).elim id id) = _; simp
  have hu (j : L) : 0 < u j := by
    cases j
    · exact ha _
    · change 0 < (1 : ℕ); omega
  let S : Finset (Fin (2*d)) := univ.filter (fun i => i.val < d)
  let D : Finset (Fin (2*d)) := univ.image (fun j : Dial r M => ρ (.inr j))
  let G : Finset (Fin (2*d) × Fin (2*d)) := ((univ : Finset (L × L)).filter
    (fun ij => impl r ij.1 ij.2)).image (fun ij => (ℓ ij.2,ρ ij.1))
  let s (i : Fin p) := ℓ (.inl i)
  let K := ∑ j : L, u j
  let scale := ∏ A ∈ ideals r, dials r M A
  refine ⟨scale,2*d,K,G,s,w,S,D,prod_pos (fun A _ => dials_pos r M A),?_,?_,?_,?_,?_,?_⟩
  · intro i j h
    exact Sum.inl.inj (e.injective (l_inj h))
  · intro i
    exact ⟨wol _,mem_filter.mpr ⟨mem_univ _,llt _⟩⟩
  · intro t ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact ⟨wor _,fun h => (Nat.not_lt_of_ge (rge _)) (mem_filter.mp h).2⟩
  · exact fun i => hu _
  · intro b hb
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hb
    exact ⟨(llt _).trans_le (rge _),fun _ h => (Nat.not_lt_of_ge (rge _)) (mem_filter.mp h).2,
      fun _ => mem_filter.mpr ⟨mem_univ _,llt _⟩⟩
  · intro f hf
    let g (A : Mask p) : Fin (M+1) := if h : A ∈ ideals r then ⟨f A,by have := hf A h; omega⟩ else 0
    let dial (A : J r) : Dial r M := ⟨A,⟨cutoff r A.val g-1,by
      have := cutoff_pos r A.val g
      have := cutoff_le_width r A.val g
      omega⟩⟩
    let R : Finset (Fin (2*d)) := univ.image (fun A : J r => ρ (.inr (dial A)))
    have RR (i : L) : ρ i ∈ R ↔ raised r g i := by
      constructor
      · intro hi
        obtain ⟨A,_,hA⟩ := mem_image.mp hi
        have he : Sum.inr (dial A) = i := e.injective (r_inj hA)
        rw [← he]
        change cutoff r A.val g - 1 + 1 = cutoff r A.val g
        have := cutoff_pos r A.val g
        exact Nat.sub_add_cancel this
      · cases i with
        | inl i => exact False.elim
        | inr ij =>
          obtain ⟨A,j⟩ := ij
          intro h
          refine mem_image.mpr ⟨A,mem_univ _,?_⟩
          change j.val+1 = cutoff r A.val g at h
          have he : (dial A).2 = j := by
            apply Fin.ext
            change cutoff r A.val g - 1 = j.val
            omega
          have he' : dial A = ⟨A,j⟩ := Sigma.ext rfl (heq_of_eq he)
          rw [he']
    have hlR (i : L) : ℓ i ∉ R := by
      intro hi
      obtain ⟨A,_,hA⟩ := mem_image.mp hi
      exact (Nat.not_lt_of_ge (show d ≤ (ℓ i).val from (congrArg Fin.val hA) ▸ rge _)) (llt _)
    refine ⟨R,fun i hi => ?_,?_,?_⟩
    · obtain ⟨A,_,rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨dial A,mem_univ _,rfl⟩
    · exact card_image_le.trans (by simp [J])
    · let cost := Price w R
      let hit := Hit G
      let x (C : Finset (Fin (2*d))) (i : L) := Contains C (ℓ i)
      let y (C : Finset (Fin (2*d))) (i : L) := Contains C (ρ i)
      let t (i : L) : ℕ := if ρ i ∈ R then 1 else 0
      have eqcost (C) : cost C = Pay u (fun i => u i+t i) (x C) (y C) := by
        refine paired_pay e u (fun i => u i+t i) (fun j => w j + if j ∈ R then 1 else 0) ?_ ?_ C
        · intro i
          rw [ite_eq_right (hlR i),Nat.add_zero]
          exact wol i
        · intro i
          change w (ρ i) + (if ρ i ∈ R then 1 else 0) = u i + t i
          rw [wor]
      have hit_eq (C) : hit C ↔ Covers (impl r) (x C) (y C) := by
        constructor
        · intro h i j he
          exact (h _ (mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩)).imp
            (contains_eq _ _).mpr (contains_eq _ _).mpr
        · intro h b hb
          obtain ⟨⟨i,j⟩,hj,rfl⟩ := mem_image.mp hb
          exact (h i j (mem_filter.mp hj).2).imp (contains_eq _ _).mp (contains_eq _ _).mp
      have tr (i : L) : t i ≠ 0 ↔ raised r g i := by
        rw [← RR]
        by_cases h : ρ i ∈ R <;> simp [t,h]
      have fp (C : Finset (Fin (2*d))) : Profile s C = leftword (x C) := by
        apply Finset.ext
        intro i
        simp [Profile,s,mem_leftword,x,Contains]
      have form (C : Finset (Fin (2*d))) (X : Mask p) :
          hit C ∧ cost C = K ∧ Profile s C = X ↔
          (∀ i, y C i = !x C i) ∧ viable g X (x C) := by
        constructor
        · rintro ⟨h,hc,hX⟩
          have he := (paired_cost u hu (impl r) (impl_refl r) t (x C) (y C) ((hit_eq C).mp h)).2.mp
            ((eqcost C).symm.trans hc)
          have H : Covers (impl r) (x C) (fun i => !x C i) := (funext he.1) ▸ ((hit_eq C).mp h)
          exact ⟨he.1,(close_iff _ _).mp H,fun i hi => he.2 i ((tr i).mpr hi),(fp C).symm.trans hX⟩
        · rintro ⟨hy,hc,hR,hX⟩
          have H : Covers (impl r) (x C) (y C) := (funext hy).symm ▸ (close_iff _ _).mpr hc
          refine ⟨(hit_eq C).mpr H,(eqcost C).trans ((paired_cost u hu (impl r)
            (impl_refl r) t (x C) (y C) H).2.mpr ⟨hy,fun i hi => hR i ((tr i).mp hi)⟩),(fp C).trans hX⟩
      constructor
      · intro C hC
        change K ≤ cost C
        rw [eqcost C]
        exact (paired_cost u hu (impl r) (impl_refl r) t (x C) (y C) ((hit_eq C).mp hC)).1
      · intro X
        have Jiff : X ∈ ideals r ↔ Ideal r X := by simp [ideals]
        have hX' : Nat.card {C : Finset (Fin (2*d)) // hit C ∧ cost C=K ∧ Profile s C=X} =
            Nat.card {v : L → Bool // viable g X v} := by
          have H : Sum.elim ℓ ρ = sh := by funext i; cases i <;> rfl
          exact @count_equiv L (Fin (2*d)) _ _ _ ℓ ρ (H.symm ▸ sh.injective) (H.symm ▸ sh.surjective)
            (viable (r := r) g X) _ (fun C => form C X)
        by_cases h : X ∈ ideals r
        · have he : (g X).val=f X := by simp [g,h]
          change Nat.card {C : Finset (Fin (2*d)) // hit C ∧ cost C=K ∧ Profile s C=X} = _
          rw [hX',ite_eq_left h,viable_count g (Jiff.mp h),program r hr ht X (Jiff.mp h) g,he]
        · change Nat.card {C : Finset (Fin (2*d)) // hit C ∧ cost C=K ∧ Profile s C=X} = _
          rw [hX',ite_eq_right h]
          exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨v,hv⟩ => h (Jiff.mpr (hv.2.2 ▸ closed_ideal hv.1))⟩)

end PEqualNP.Outside.L_lib_1762_aux

theorem PEqualNP.Outside.L_lib_1762 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p : Nat) (a : Fin p → Nat), (∀ i, 0 < a i) →
let V := Fin p
  let Mask := Finset V
  ∀ r : V → V → Prop, (∀ i, ¬ r i i) →
(∀ i j k, r i j → r j k → r i k) →
let ideal := fun (X : Mask) => ∀ i j : V, r i j → j ∈ X → i ∈ X
  let J := Finset.univ.filter ideal
  ∀ M : Nat,
let B := 2^(p+1)*(M+1)
  let H := fun (X : Mask) => B*2^((J.filter (fun A => A ⊆ X)).card)
  ∃ (scale n K : Nat) (G : Finset (Fin n × Fin n)) (s : V → Fin n)
  (w : Fin n → Nat) (S D : Finset (Fin n)),
  0 < scale ∧ Function.Injective s ∧
  (∀ i, w (s i) = a i ∧ s i ∈ S) ∧ (∀ t ∈ D, w t = 1 ∧ t ∉ S) ∧
  (∀ t, 0 < w t) ∧ (∀ e ∈ G, e.1 < e.2 ∧ (e.1 ∈ S ↔ e.2 ∉ S)) ∧
  ∀ f : Mask → Nat, (∀ X ∈ J, f X ≤ M) →
    ∃ R : Finset (Fin n), R ⊆ D ∧ R.card ≤ J.card ∧
    let cost := fun (C : Finset (Fin n)) => C.sum (fun i => w i + if i ∈ R then 1 else 0)
    let hit := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    (∀ C, hit C → K ≤ cost C) ∧
    ∀ X : Mask, (Finset.univ.filter (fun C : Finset (Fin n) =>
      hit C ∧ cost C = K ∧ Finset.univ.filter (fun i => s i ∉ C) = X)).card =
      if X ∈ J then scale * (H X + f X) else 0 := by
  intro p a ha V Mask r hr ht ideal J M B H
  have hJ : J = L_lib_1762_aux.ideals r := by
    ext X
    simp [J,L_lib_1762_aux.ideals,L_lib_1762_aux.Ideal,ideal]
  have hH (X : Mask) : H X = L_lib_1762_aux.height r M X := by
    have h :
        (@Finset.filter _ (fun A : Mask => A ⊆ X) (fun _ => Classical.propDecidable _) J) =
          L_lib_1762_aux.below r X := by
      rw [hJ]
      unfold L_lib_1762_aux.below
      exact congrArg (fun d => @Finset.filter _ (fun A : Mask => A ⊆ X) d (L_lib_1762_aux.ideals r))
        (Subsingleton.elim _ _)
    dsimp only [H]
    rw [h]
    rfl
  obtain ⟨scale,n,K,G,s,w,S,D,hpos,hs,hsw,hD,hw,hG,hf⟩ :=
    L_lib_1762_aux.build p a ha r hr ht M
  refine ⟨scale,n,K,G,s,w,S,D,hpos,hs,hsw,hD,hw,hG,?_⟩
  intro f hf'
  have hh : ∀ X ∈ L_lib_1762_aux.ideals r, f X ≤ M := by
    rw [← hJ]; exact hf'
  obtain ⟨R,hR,hRc,hK,hC⟩ := hf f hh
  refine ⟨R,hR,by rwa [hJ],?_⟩
  intro cost hit
  have eqCost (C : Finset (Fin n)) : cost C = L_lib_1762_aux.Price w R C := by
    dsimp only [cost,L_lib_1762_aux.Price]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ R <;> simp [h]
  constructor
  · intro C hc
    rw [eqCost]
    exact hK C hc
  · intro X
    rw [L_lib_1762_aux.card_filter_any]
    have hc := hC X
    apply Eq.trans ?_ (hc.trans ?_)
    · apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
      intro C
      have eqProfile : (@Finset.filter _ (fun i : Fin p => s i ∉ C)
          (fun _ => Classical.propDecidable _) Finset.univ) = L_lib_1762_aux.Profile s C := by
        ext i
        simp [L_lib_1762_aux.Profile]
      rw [eqCost,eqProfile]
      rfl
    · by_cases h : X ∈ J
      · have hh : X ∈ L_lib_1762_aux.ideals r := hJ ▸ h
        rw [ite_eq_left h,ite_eq_left hh,hH]
      · have hh : X ∉ L_lib_1762_aux.ideals r := hJ ▸ h
        rw [ite_eq_right h,ite_eq_right hh]
