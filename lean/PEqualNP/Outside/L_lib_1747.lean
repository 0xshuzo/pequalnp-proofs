import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1747_aux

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


private def flipSet {α : Type} [DecidableEq α] (Z X : Finset α) := (Z\X) ∪ (X\Z)

private theorem flip_mem {α : Type} [DecidableEq α] {Z X : Finset α} {i : α} :
    i∈flipSet Z X ↔ (i∈Z ∧ i∉X) ∨ (i∈X ∧ i∉Z) := by simp [flipSet]

private theorem flip_involution {α : Type} [DecidableEq α] (Z X : Finset α) :
    flipSet Z (flipSet Z X)=X := by
  ext i
  simp only [flip_mem]
  tauto

private theorem flip_empty {α : Type} [DecidableEq α] (Z : Finset α) :
    flipSet Z ∅ = Z := by simp [flipSet]

private theorem flip_univ {α : Type} [Fintype α] [DecidableEq α] (Z : Finset α) :
    flipSet Z Finset.univ = Zᶜ := by ext i; simp only [flip_mem,mem_univ,true_and,not_true_eq_false,and_false,false_or,mem_compl]

private theorem flip_refl {α : Type} [DecidableEq α] (Z : Finset α) : flipSet Z Z = ∅ := by simp [flipSet]

private theorem flip_compl {α : Type} [Fintype α] [DecidableEq α] (Z : Finset α) :
    flipSet Z Zᶜ = Finset.univ := by rw [←flip_univ,flip_involution]

private def MinCover {n : ℕ} (G : Finset (Fin n × Fin n)) (w : Fin n → ℕ)
    (C : Finset (Fin n)) :=
  Hit G C ∧ ∀ T, Hit G T → C.sum w ≤ T.sum w

private noncomputable def fiberCount {p n : ℕ} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → ℕ) (X : Mask p) :=
  Nat.card {C : Finset (Fin n) // MinCover G w C ∧ Profile s C=X}

private def sideWord {p n : ℕ} (s : Fin p → Fin n) (S : Finset (Fin n)) : Mask p :=
  univ.filter (fun i => s i ∉ S)

private theorem side_mem {p n : ℕ} {s : Fin p → Fin n} {S : Finset (Fin n)} {i : Fin p} :
    i ∈ sideWord s S ↔ s i ∉ S := by simp [sideWord]

private def portWord {p n : ℕ} (s : Fin p → Fin n) (S : Finset (Fin n)) : Mask p :=
  univ.filter (fun i => s i ∈ S)

private theorem port_mem {p n : ℕ} {s : Fin p → Fin n} {S : Finset (Fin n)} {i : Fin p} :
    i ∈ portWord s S ↔ s i ∈ S := by simp [portWord]

private theorem port_mono {p n : ℕ} (s : Fin p → Fin n) :
    Monotone (portWord s) := fun _ _ h _ h' => port_mem.mpr (h (port_mem.mp h'))

private theorem port_union {p n : ℕ} (s : Fin p → Fin n) (U V : Finset (Fin n)) :
    portWord s (U∪V)=portWord s U∪portWord s V := by
  ext i
  simp only [port_mem,mem_union]

private theorem port_inter {p n : ℕ} (s : Fin p → Fin n) (U V : Finset (Fin n)) :
    portWord s (U∩V)=portWord s U∩portWord s V := by
  ext i
  simp only [port_mem,mem_inter]

private theorem profile_for_flip {p n : ℕ} (s : Fin p → Fin n) (S U : Finset (Fin n)) :
    Profile s (flipSet S U)=flipSet (sideWord s S) (portWord s U) := by
  ext i
  simp only [Profile,mem_filter,mem_univ,true_and,flip_mem,side_mem,port_mem]
  tauto

private def HostM {p : ℕ} (a : Fin p → ℕ) (F : Finset (Mask p)) (m : Mask p → ℕ) (bound : Option ℕ) :=
  ∃ (n : ℕ) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → ℕ) (S : Finset (Fin n)),
    bound.elim True (fun t => n ≤ t) ∧ Function.Injective s ∧ (∀ i, w (s i) = a i) ∧
    sideWord s S ∈ F ∧ (∀ e ∈ G, e.1 < e.2 ∧ (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    ∀ X, fiberCount G s w X = m X

private noncomputable def validSet {p : ℕ} (r : Fin p → Fin p → Prop) (F : Finset (Mask p)) :=
  by classical exact F.filter (fun X => Ideal r X ∧ Ideal r Xᶜ)

private theorem valid_mem {p : ℕ} {r : Fin p → Fin p → Prop} {F : Finset (Mask p)} {X : Mask p} :
    X ∈ validSet r F ↔ X ∈ F ∧ Ideal r X ∧ Ideal r Xᶜ := by simp [validSet]

private noncomputable def cornersSet {p : ℕ} (r : Fin p → Fin p → Prop) (F : Finset (Mask p)) :=
  (validSet r F) ∪ (validSet r F).image (fun X => Xᶜ)

private def Test {p : ℕ} (r : Fin p → Fin p → Prop) (F Q : Finset (Mask p)) :=
  (validSet r F).Nonempty → cornersSet r F ⊆ Q ∧ ∀ A B : Mask p, A.Nonempty → B.Nonempty →
    (∀ i∈A,∀ j∈B,r i j) → ∃ X∈Q, A ⊆ X ∧ Disjoint B X

private def Support {p : ℕ} (r : Fin p → Fin p → Prop) (m : Mask p → ℕ) :=
  ∀ X, 0 < m X ↔ Ideal r X

private def Certificate {p : ℕ} (a : Fin p → ℕ) (r : Fin p → Fin p → Prop)
    (F Q : Finset (Mask p)) :=
  ∀ m : Mask p → ℕ, HostM a F m none → Support r m → (∀ X∈Q, m X=1) →
    ∀ X, Ideal r X → m X=1

private theorem cost_pair {n : ℕ} (S U V : Finset (Fin n)) (w : Fin n → ℕ) :
    (flipSet S (U∩V)).sum w + (flipSet S (U∪V)).sum w =
      (flipSet S U).sum w + (flipSet S V).sum w := by
  have expand (C : Finset (Fin n)) : C.sum w = ∑ i : Fin n, if i∈C then w i else 0 := by
    rw [←sum_filter]
    have e : univ.filter (fun i => i∈C) = C := by ext i; simp
    rw [e]
  simp only [expand,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [flip_mem,mem_inter,mem_union]
  by_cases hs : i∈S <;> by_cases hu : i∈U <;> by_cases hv : i∈V <;>
    simp [hs,hu,hv,add_comm]

private theorem min_lattice {n : ℕ} (G : Finset (Fin n × Fin n)) (w : Fin n → ℕ)
    (S U V : Finset (Fin n)) (cross : ∀ e∈G, e.1∈S ↔ e.2∉S)
    (hU : MinCover G w (flipSet S U)) (hV : MinCover G w (flipSet S V)) :
    MinCover G w (flipSet S (U∩V)) ∧ MinCover G w (flipSet S (U∪V)) := by
  classical
  have inter : Hit G (flipSet S (U∩V)) := by
    intro e he
    have u := hU.1 e he
    have v := hV.1 e he
    have h := cross e he
    simp only [flip_mem,mem_inter] at u v ⊢
    tauto
  have union : Hit G (flipSet S (U∪V)) := by
    intro e he
    have u := hU.1 e he
    have v := hV.1 e he
    have h := cross e he
    simp only [flip_mem,mem_union] at u v ⊢
    tauto
  have e := cost_pair S U V w
  have hu := hU.2 _ inter
  have hv := hU.2 _ union
  have hEq := (hU.2 _ hV.1).antisymm (hV.2 _ hU.1)
  exact ⟨⟨inter,fun T hT => (show (flipSet S (U∩V)).sum w ≤ (flipSet S U).sum w by omega).trans (hU.2 T hT)⟩,
    ⟨union,fun T hT => (show (flipSet S (U∪V)).sum w ≤ (flipSet S U).sum w by omega).trans (hU.2 T hT)⟩⟩

private theorem extrema {α : Type} [DecidableEq α] {P : Finset α → Prop}
    (inter : ∀ X Y, P X → P Y → P (X∩Y)) (union : ∀ X Y, P X → P Y → P (X∪Y))
    (F : Finset (Finset α)) (hF : F.Nonempty) (valid : ∀ X∈F, P X) :
    ∃ X Y, P X ∧ P Y ∧ ∀ Z∈F, X⊆Z ∧ Z⊆Y := by
  classical
  induction F using Finset.induction_on with
  | empty => exact False.elim (by simpa using hF)
  | insert a F ha ih =>
    by_cases h : F.Nonempty
    · obtain ⟨X,Y,hX,hY,hB⟩ := ih h (fun Z hZ => valid Z (mem_insert_of_mem hZ))
      have haP := valid a (mem_insert_self ..)
      refine ⟨a∩X,a∪Y,inter _ _ haP hX,union _ _ haP hY,fun Z hZ => ?_⟩
      rcases mem_insert.mp hZ with rfl|hZ
      · exact ⟨inter_subset_left,subset_union_left⟩
      · exact ⟨inter_subset_right.trans (hB Z hZ).1,(hB Z hZ).2.trans subset_union_right⟩
    · have h0 := not_nonempty_iff_eq_empty.mp h
      subst F
      exact ⟨a,a,valid a (mem_insert_self ..),valid a (mem_insert_self ..),
        fun Z hZ => by have h := mem_singleton.mp hZ; subst Z; exact ⟨Subset.rfl,Subset.rfl⟩⟩

private theorem relation_of_ideal_imp {p : ℕ} {r : Fin p → Fin p → Prop}
    (ht : ∀ i j k, r i j → r j k → r i k) {i j : Fin p} (hne : i≠j)
    (h : ∀ X : Mask p, Ideal r X → j∈X → i∈X) : r i j := by
  classical
  let X := univ.filter (fun k => k=j ∨ r k j)
  have hX : Ideal r X := by
    intro a b hab hb
    apply mem_filter.mpr
    refine ⟨mem_univ _,Or.inr ?_⟩
    rcases (mem_filter.mp hb).2 with rfl|h
    · exact hab
    · exact ht _ _ _ hab h
  have hi := h X hX (mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩)
  exact (mem_filter.mp hi).2.resolve_left hne

private theorem certify_sufficient {p : ℕ} {a : Fin p → ℕ} {r : Fin p → Fin p → Prop}
    {F Q : Finset (Mask p)} (ht : ∀ i j k, r i j → r j k → r i k)
    (hQ : ∀ X ∈ Q, Ideal r X)
    (good : Test r F Q) : Certificate a r F Q := by
  classical
  intro counts hHost hSup hSample X hX
  obtain ⟨n,G,s,w,S,_,_,_,hS,hG,hCount⟩ := hHost
  let Z := sideWord s S
  let state (U : Finset (Fin n)) := MinCover G w (flipSet S U)
  have cl (U V : Finset (Fin n)) (hU : state U) (hV : state V) :
      state (U∩V) ∧ state (U∪V) := min_lattice G w S U V (fun e he => (hG e he).2) hU hV
  have project (U : Finset (Fin n)) (A : Mask p) :
      Profile s (flipSet S U)=A ↔ portWord s U=flipSet Z A := by
    rw [profile_for_flip]
    exact ⟨fun h => by rw [←h,flip_involution],fun h => by rw [h,flip_involution]⟩
  have realize (A : Mask p) (hA : Ideal r A) : ∃ U, state U ∧ portWord s U=flipSet Z A := by
    have h := (hSup A).mpr hA
    rw [←hCount] at h
    obtain ⟨⟨C,hC,hP⟩⟩ := (Nat.card_pos_iff.mp h).1
    refine ⟨flipSet S C,?_,(project _ A).mp ?_⟩
    · change MinCover G w (flipSet S (flipSet S C))
      rwa [flip_involution]
    · rwa [flip_involution]
  have projected (U : Finset (Fin n)) (hU : state U) {A : Mask p}
      (hA : portWord s U=flipSet Z A) : Ideal r A := by
    apply (hSup A).mp
    rw [←hCount]
    exact Nat.card_pos_iff.mpr ⟨⟨⟨flipSet S U,hU,(project _ _).mpr hA⟩⟩,inferInstance⟩
  have two (U V : Finset (Fin n)) (hU : state U) (hV : state V) (hn : U≠V) {A : Mask p}
      (h₀ : portWord s U=flipSet Z A) (h₁ : portWord s V=flipSet Z A) : 1 < counts A := by
    rw [←hCount]
    unfold fiberCount
    rw [Nat.card_eq_fintype_card]
    apply Fintype.one_lt_card_iff_nontrivial.mpr
    refine ⟨⟨⟨flipSet S U,hU,(project _ _).mpr h₀⟩,⟨flipSet S V,hV,(project _ _).mpr h₁⟩,?_⟩⟩
    intro e
    have hh : flipSet S U=flipSet S V := congrArg Subtype.val e
    exact hn ((flip_involution S U).symm.trans ((congrArg (flipSet S) hh).trans (flip_involution S V)))
  obtain ⟨E,hE,hE'⟩ := realize ∅ (by simp [Ideal])
  obtain ⟨U,hU,hU'⟩ := realize univ (by simp [Ideal])
  have eZ : portWord s (E∩U)=∅ := by rw [port_inter,hE',hU',flip_empty,flip_univ]; simp
  have uZ : portWord s (E∪U)=univ := by rw [port_union,hE',hU',flip_empty,flip_univ]; simp
  have idealZ : Ideal r Z := projected _ (cl E U hE hU).1 (eZ.trans (flip_refl Z).symm)
  have idealC : Ideal r Zᶜ := projected _ (cl E U hE hU).2 (uZ.trans (flip_compl Z).symm)
  have hZ : Z ∈ validSet r F := valid_mem.mpr ⟨hS,idealZ,idealC⟩
  obtain ⟨corners,cut⟩ := good ⟨Z,hZ⟩
  have nZ : counts Z=1 := hSample _ (corners (mem_union_left _ hZ))
  have nC : counts Zᶜ=1 := hSample _ (corners (mem_union_right _ (mem_image.mpr ⟨Z,hZ,rfl⟩)))
  by_contra hn
  have h : 1 < counts X := by have := (hSup X).mpr hX; omega
  rw [←hCount] at h
  unfold fiberCount at h
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨⟨C,hC,hCX⟩,⟨D,hD,hDX⟩,ne⟩ := (Fintype.one_lt_card_iff_nontrivial.mp h).exists_pair_ne
  let W := flipSet S C
  let W' := flipSet S D
  have hw : state W := by change MinCover G w (flipSet S (flipSet S C)); rwa [flip_involution]
  have hw' : state W' := by change MinCover G w (flipSet S (flipSet S D)); rwa [flip_involution]
  have cw : portWord s W=flipSet Z X := (project W X).mp (by simpa [W,flip_involution] using hCX)
  have cw' : portWord s W'=flipSet Z X := (project W' X).mp (by simpa [W',flip_involution] using hDX)
  have ne' : W≠W' := fun e => ne (Subtype.ext (by simpa [W,W',flip_involution] using congrArg (flipSet S) e))
  have diff : ∃ y, (y∈W ∧ y∉W') ∨ (y∈W' ∧ y∉W) := by
    by_contra! hn
    apply ne'
    ext y
    specialize hn y
    tauto
  obtain ⟨y,hy⟩ := diff
  let on := univ.filter (fun V => state V ∧ y∈V)
  let off := univ.filter (fun V => state V ∧ y∉V)
  have onN : on.Nonempty := hy.elim (fun h => ⟨W,mem_filter.mpr ⟨mem_univ _,hw,h.1⟩⟩)
    (fun h => ⟨W',mem_filter.mpr ⟨mem_univ _,hw',h.1⟩⟩)
  have offN : off.Nonempty := hy.elim (fun h => ⟨W',mem_filter.mpr ⟨mem_univ _,hw',h.2⟩⟩)
    (fun h => ⟨W,mem_filter.mpr ⟨mem_univ _,hw,h.2⟩⟩)
  obtain ⟨Pstate,_,⟨hP,yp⟩,_,pMin⟩ := extrema
    (P:=fun U => state U ∧ y∈U)
    (fun A B hA hB => ⟨(cl _ _ hA.1 hB.1).1,mem_inter.mpr ⟨hA.2,hB.2⟩⟩)
    (fun A B hA hB => ⟨(cl _ _ hA.1 hB.1).2,mem_union_left _ hA.2⟩)
    on onN (fun _ h => (mem_filter.mp h).2)
  obtain ⟨_,Nstate,_,⟨hN,yn⟩,nMax⟩ := extrema
    (P:=fun U => state U ∧ y∉U)
    (fun A B hA hB => ⟨(cl _ _ hA.1 hB.1).1,fun h => hA.2 (mem_inter.mp h).1⟩)
    (fun A B hA hB => ⟨(cl _ _ hA.1 hB.1).2,fun h => (mem_union.mp h).elim hA.2 hB.2⟩)
    off offN (fun _ h => (mem_filter.mp h).2)
  let P := portWord s Pstate
  let N := (portWord s Nstate)ᶜ
  have dup (A : Mask p) (hA : Ideal r A) (hP' : P⊆flipSet Z A) (hN' : Disjoint N (flipSet Z A)) :
      1 < counts A := by
    obtain ⟨V,hV,hV'⟩ := realize A hA
    have hLeft : portWord s (V∪Pstate)=flipSet Z A := by
      rw [port_union,hV',union_comm]
      exact union_eq_right.mpr hP'
    have hRight : portWord s (V∩Nstate)=flipSet Z A := by
      rw [port_inter,hV']
      apply inter_eq_left.mpr
      intro i hi
      by_contra h
      exact disjoint_left.mp hN' (mem_compl.mpr h) hi
    exact two _ _ (cl _ _ hV hP).2 (cl _ _ hV hN).1
      (fun e => yn (mem_inter.mp (e ▸ mem_union_right V yp)).2) hLeft hRight
  have memP {V : Finset (Fin n)} (h : state V) (hy : y∈V) :
      P ⊆ portWord s V := port_mono s (pMin V (mem_filter.mpr ⟨mem_univ _,h,hy⟩)).1
  have memN {V : Finset (Fin n)} (h : state V) (hy : y∉V) :
      portWord s V ⊆ portWord s Nstate := port_mono s (nMax V (mem_filter.mpr ⟨mem_univ _,h,hy⟩)).2
  have link (i : Fin p) (hi : i∈P) (j : Fin p) (hj : j∈N) (A : Mask p) (hA : Ideal r A) :
      j∈flipSet Z A → i∈flipSet Z A := by
    intro hjA
    obtain ⟨V,hV,he⟩ := realize A hA
    have hjV : j∈portWord s V := he.symm ▸ hjA
    have hyV : y∈V := by
      by_contra hn
      exact mem_compl.mp hj (memN hV hn hjV)
    exact he ▸ memP hV hyV hi
  have sides (i : Fin p) (hi : i∈P) (j : Fin p) (hj : j∈N) : i∈Z ↔ j∈Z := by
    have h₁ := link i hi j hj ∅ (by simp [Ideal])
    have h₂ := link i hi j hj univ (by simp [Ideal])
    rw [flip_empty] at h₁
    rw [flip_univ,mem_compl,mem_compl] at h₂
    tauto
  have separate (i : Fin p) (hi : i∈P) (j : Fin p) (hj : j∈N) : i≠j := by
    intro e
    subst j
    rcases hy with hy|hy
    · exact mem_compl.mp hj (memN hw' hy.2 (cw'.symm ▸ cw ▸ memP hw hy.1 hi))
    · exact mem_compl.mp hj (memN hw hy.2 (cw.symm ▸ cw' ▸ memP hw' hy.1 hi))
  by_cases hPE : P=∅
  · have ds : Disjoint N (flipSet Z Z) := by rw [flip_refl]; simp
    have sp : P ⊆ flipSet Z Z := hPE.symm ▸ empty_subset _
    exact (Nat.not_lt_of_ge nZ.le) (dup Z idealZ sp ds)
  by_cases hNE : N=∅
  · have sp : P ⊆ flipSet Z Zᶜ := by rw [flip_compl]; exact subset_univ _
    have ds : Disjoint N (flipSet Z Zᶜ) := by rw [hNE]; simp
    exact (Nat.not_lt_of_ge nC.le) (dup Zᶜ idealC sp ds)
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hPE
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hNE
  by_cases hZ' : i∈Z
  · have allP : P ⊆ Z := fun a ha => (sides a ha j hj).mpr ((sides i hi j hj).mp hZ')
    have allN : N ⊆ Z := fun a ha => (sides i hi a ha).mp hZ'
    have rel : ∀ b∈N, ∀ a∈P, r b a := by
      intro b hb a ha
      apply relation_of_ideal_imp ht (separate a ha b hb).symm
      intro A hA haA
      have h := link a ha b hb A hA
      by_contra hn
      have ha' := h (flip_mem.mpr (Or.inl ⟨allN hb,hn⟩))
      rcases flip_mem.mp ha' with h|h
      · exact h.2 haA
      · exact h.2 (allP ha)
    obtain ⟨A,hAQ,hNA,hPA⟩ := cut N P ⟨j,hj⟩ ⟨i,hi⟩ rel
    have hA : Ideal r A := hQ A hAQ
    exact (Nat.not_lt_of_ge (hSample A hAQ).le) (dup A hA
      (fun a ha => flip_mem.mpr (Or.inl ⟨allP ha,fun e => disjoint_left.mp hPA ha e⟩))
      (disjoint_left.mpr fun a ha h => (flip_mem.mp h).elim (fun h => h.2 (hNA ha)) (fun h => h.2 (allN ha))))
  · have allP : Disjoint P Z := disjoint_left.mpr (fun a ha hz =>
      hZ' ((sides i hi j hj).mpr ((sides a ha j hj).mp hz)))
    have allN : Disjoint N Z := disjoint_left.mpr (fun a ha hz => hZ' ((sides i hi a ha).mpr hz))
    have rel : ∀ a∈P, ∀ b∈N, r a b := by
      intro a ha b hb
      apply relation_of_ideal_imp ht (separate a ha b hb)
      intro A hA hbA
      have hh := link a ha b hb A hA
        (flip_mem.mpr (Or.inr ⟨hbA,fun h => disjoint_left.mp allN hb h⟩))
      exact (flip_mem.mp hh).elim (fun h => (disjoint_left.mp allP ha h.1).elim) And.left
    obtain ⟨A,hAQ,hPA,hNA⟩ := cut P N ⟨i,hi⟩ ⟨j,hj⟩ rel
    have hA : Ideal r A := hQ A hAQ
    exact (Nat.not_lt_of_ge (hSample A hAQ).le) (dup A hA
      (fun a ha => flip_mem.mpr (Or.inr ⟨hPA ha,fun h => disjoint_left.mp allP ha h⟩))
      (disjoint_left.mpr fun a ha h => (flip_mem.mp h).elim (fun h => disjoint_left.mp allN ha h.1)
        (fun h => disjoint_left.mp hNA ha h.1)))

private theorem same_side {p : ℕ} {Z : Mask p} {r : Fin p → Fin p → Prop}
    (hZ : Ideal r Z) (hC : Ideal r Zᶜ) {i j : Fin p} (h : r i j) : i∈Z ↔ j∈Z := by
  constructor
  · intro hi
    by_contra hj
    exact mem_compl.mp (hC i j h (mem_compl.mpr hj)) hi
  · exact hZ i j h

private def reverseRel {p : ℕ} (Z : Mask p) (r : Fin p → Fin p → Prop) (i j : Fin p) : Prop :=
  if i∈Z then r j i else r i j

private theorem flip_ideal {p : ℕ} {r : Fin p → Fin p → Prop} {Z X : Mask p}
    (hZ : Ideal r Z) (hC : Ideal r Zᶜ) :
    Ideal r X ↔ Ideal (reverseRel Z r) (flipSet Z X) := by
  have plus (i : Fin p) (h : i∈Z) : i∈flipSet Z X ↔ i∉X := by simp [flip_mem,h]
  have minus (i : Fin p) (h : i∉Z) : i∈flipSet Z X ↔ i∈X := by simp [flip_mem,h]
  constructor
  · intro h i j hj hJ
    by_cases hi : i∈Z
    · have H : r j i := by simpa [reverseRel,hi] using hj
      have hjZ := (same_side hZ hC H).mpr hi
      exact (plus i hi).mpr (fun hI => (plus j hjZ).mp hJ (h j i H hI))
    · have H : r i j := by simpa [reverseRel,hi] using hj
      have hjZ := fun e => hi ((same_side hZ hC H).mpr e)
      exact (minus i hi).mpr (h i j H ((minus j hjZ).mp hJ))
  · intro h i j hij hj
    have common := same_side hZ hC hij
    by_cases hi : i∈Z
    · have hjZ := common.mp hi
      by_contra hn
      have he : reverseRel Z r j i := by simp [reverseRel,hjZ,hij]
      exact (plus j hjZ).mp (h _ _ he ((plus i hi).mpr hn)) hj
    · have hjZ := fun h => hi (common.mpr h)
      have he : reverseRel Z r i j := by simp [reverseRel,hi,hij]
      exact (minus i hi).mp (h _ _ he ((minus j hjZ).mpr hj))

private abbrev Slot₁ (p : ℕ) := Fin p ⊕ Unit

private def splice {p : ℕ} (r : Fin p → Fin p → Prop) (Z P N : Mask p) : Slot₁ p → Slot₁ p → Prop
  | .inl i, .inl j => i=j ∨ reverseRel Z r i j
  | .inl i, .inr _ => i∈P
  | .inr _, .inl j => j∈N
  | .inr _, .inr _ => True

private def wordOf₁ {p : ℕ} (x : Slot₁ p → Bool) : Mask p := univ.filter (fun i => x (.inl i)=false)

private theorem word₁_mem {p : ℕ} {x : Slot₁ p → Bool} {i : Fin p} :
    i∈wordOf₁ x ↔ x (.inl i)=false := by simp [wordOf₁]

private theorem splice_closed {p : ℕ} {r : Fin p → Fin p → Prop} {Z P N : Mask p}
    (x : Slot₁ p → Bool) :
    Closed (splice r Z P N) x ↔ Ideal (reverseRel Z r) (wordOf₁ x) ∧
      (x (.inr ())=false → P⊆wordOf₁ x) ∧ (x (.inr ())=true → Disjoint N (wordOf₁ x)) := by
  constructor
  · intro h
    refine ⟨fun i j H hj => word₁_mem.mpr (h (.inl i) (.inl j) (Or.inr H) (word₁_mem.mp hj)),
      fun hx i hi => word₁_mem.mpr (h (.inl i) (.inr ()) hi hx),fun hx => ?_⟩
    exact disjoint_left.mpr (fun i hi hm => Bool.noConfusion (hx.symm.trans
      (h (.inr ()) (.inl i) hi (word₁_mem.mp hm))))
  · rintro ⟨hi,hp,hn⟩ i j hij hj
    rcases i with i|⟨⟩ <;> rcases j with j|⟨⟩
    · rcases hij with rfl|hr
      · exact hj
      · exact word₁_mem.mp (hi _ _ hr (word₁_mem.mpr hj))
    · exact word₁_mem.mp (hp hj hij)
    · cases h : x (.inr ()) with
      | false => rfl
      | true => exact (disjoint_left.mp (hn h) hij (word₁_mem.mpr hj)).elim
    · exact hj

private noncomputable def multN {p : ℕ} (r : Fin p → Fin p → Prop) (Z P N X : Mask p) : ℕ := by
  classical
  exact if Ideal r X then if P⊆flipSet Z X ∧ Disjoint N (flipSet Z X) then 2 else 1 else 0

private theorem splice_count {p : ℕ} {r : Fin p → Fin p → Prop} {Z P N : Mask p}
    (hZ : Ideal r Z) (hC : Ideal r Zᶜ)
    (link : ∀ i∈P, ∀ j∈N, reverseRel Z r i j) (X : Mask p) :
    Nat.card {x : Slot₁ p → Bool // Closed (splice r Z P N) x ∧ flipSet Z (wordOf₁ x)=X} = multN r Z P N X := by
  classical
  let Y := flipSet Z X
  let B := (univ : Finset Bool).filter (fun b => Ideal r X ∧
    (b=false → P⊆Y) ∧ (b=true → Disjoint N Y))
  have hB (b : Bool) : b∈B ↔ Ideal r X ∧ (b=false → P⊆Y) ∧ (b=true → Disjoint N Y) := by
    simp [B]
  let F := {x : Slot₁ p → Bool // Closed (splice r Z P N) x ∧ flipSet Z (wordOf₁ x)=X}
  have word (x : F) : wordOf₁ x.val = Y := by
    exact (flip_involution Z _).symm.trans (congrArg (flipSet Z) x.property.2)
  let put (b : Bool) : Slot₁ p → Bool :=
    Sum.elim (fun i => decide (i∉Y)) (fun _ => b)
  have put_word (b : Bool) : wordOf₁ (put b)=Y := by
    ext i
    simp [word₁_mem,put]
  let e : F ≃ ↥B :=
    ⟨fun x => ⟨x.val (.inr ()),(hB _).mpr (by
      obtain ⟨h₀,h₁,h₂⟩ := (splice_closed x.val).mp x.property.1
      rw [word x] at h₀ h₁ h₂
      exact ⟨(flip_ideal hZ hC).mpr h₀,h₁,h₂⟩)⟩,
    fun b => ⟨put b.val,by
      obtain ⟨h₀,h₁,h₂⟩ := (hB _).mp b.property
      refine ⟨(splice_closed _).mpr ?_,by rw [put_word,show Y=flipSet Z X from rfl,flip_involution]⟩
      rw [put_word]
      exact ⟨(flip_ideal hZ hC).mp h₀,h₁,h₂⟩⟩,
    fun x => Subtype.ext (by
      funext a
      rcases a with a|⟨⟩
      · change decide (a∉Y)=x.val (.inl a)
        have H : a∈Y ↔ x.val (.inl a)=false := (word x) ▸ word₁_mem
        cases h : x.val (.inl a) <;> simp [h] at H ⊢ <;> tauto
      · rfl),
    fun b => Subtype.ext rfl⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  have ex (hX : Ideal r X) : P⊆Y ∨ Disjoint N Y := by
    by_cases hP : P⊆Y
    · exact Or.inl hP
    · obtain ⟨i,hi,hn⟩ := not_subset.mp hP
      exact Or.inr (disjoint_left.mpr fun j hj hy => hn ((flip_ideal hZ hC).mp hX i j (link i hi j hj) hy))
  have all : (univ : Finset Bool) = {false,true} := by decide +kernel
  unfold multN
  change B.card = if Ideal r X then if P⊆Y ∧ Disjoint N Y then 2 else 1 else 0
  by_cases hX : Ideal r X
  · rcases ex hX with h|h
    · by_cases hN : Disjoint N Y
      · simp [B,all,hX,h,hN]
      · have eB : B={false} := by ext i; cases i <;> simp [hB,hX,h,hN]
        simp [eB,hX,h,hN]
    · by_cases hP : P⊆Y
      · simp [B,all,hX,h,hP]
      · have eB : B={true} := by ext i; cases i <;> simp [hB,hX,h,hP]
        simp [eB,hX,h,hP]
  · simp [B,hX]

private theorem small_host {p : ℕ} {a : Fin p → ℕ} {F : Finset (Mask p)}
    {r : Fin p → Fin p → Prop} {Z P N : Mask p} (ha : ∀ i, 0<a i)
    (hZ : Z∈validSet r F) (link : ∀ i∈P,∀ j∈N, reverseRel Z r i j) :
    ∃ m : Mask p → ℕ, HostM a F m (some (2*(p+1))) ∧ ∀ X, m X = multN r Z P N X := by
  classical
  obtain ⟨hZF,hZI,hCI⟩ := valid_mem.mp hZ
  let L := Slot₁ p
  let d := p+1
  let e : L ≃ Fin d := Fintype.equivFinOfCardEq (by simp [L,d,Slot₁])
  let ℓ (i : L) := lcode (e i)
  let ρ (i : L) := rcode (e i)
  let sh := (Equiv.sumCongr e e).trans (pairEquiv d)
  have shl (j : L) : sh (.inl j) = ℓ j := rfl
  have shr (j : L) : sh (.inr j) = ρ j := rfl
  let g := splice r Z P N
  have refl (i : L) : g i i := by rcases i with i|⟨⟩ <;> simp [g,splice]
  let a' : L → ℕ := Sum.elim a (fun _ => 1)
  let w (i : Fin (2*d)) := a' ((sh.symm i).elim id id)
  have wl (i : L) : w (ℓ i) = a' i := by rw [←shl]; simp [w]
  have wr (i : L) : w (ρ i) = a' i := by rw [←shr]; simp [w]
  have hp (i : L) : 0 < a' i := by
    rcases i with i|i
    · exact ha i
    · change 0 < (1:ℕ)
      decide
  let S : Finset (Fin (2*d)) := univ.filter (fun u => u.val < d)
  have incl (i : L) : ℓ i ∈ S := mem_filter.mpr ⟨mem_univ _,llt _⟩
  have excl (i : L) : ρ i ∉ S := fun h => (Nat.not_lt_of_ge (rge _)) (mem_filter.mp h).2
  let E := ((univ : Finset (L×L)).filter (fun ij => g ij.1 ij.2)).image (fun ij => (ℓ ij.2,ρ ij.1))
  let s (i : Fin p) := if i∈Z then ρ (.inl i) else ℓ (.inl i)
  let m (X : Mask p) := fiberCount E s w X
  refine ⟨m,⟨2*d,E,s,w,S,le_rfl,?_,?_,?_,?_,fun _ => rfl⟩,fun X => ?_⟩
  · intro i j eq
    by_cases hi : i∈Z <;> by_cases hj : j∈Z
    · rw [show s i=ρ (.inl i) by simp [s,hi],show s j=ρ (.inl j) by simp [s,hj]] at eq
      exact Sum.inl.inj (e.injective (r_inj eq))
    · have eq : ρ (.inl i)=ℓ (.inl j) := by simpa [s,hi,hj] using eq
      exact (excl (.inl i) (eq.symm ▸ incl (.inl j))).elim
    · have eq : ℓ (.inl i)=ρ (.inl j) := by simpa [s,hi,hj] using eq
      exact (excl (.inl j) (eq ▸ incl (.inl i))).elim
    · rw [show s i=ℓ (.inl i) by simp [s,hi],show s j=ℓ (.inl j) by simp [s,hj]] at eq
      exact Sum.inl.inj (e.injective (l_inj eq))
  · intro i
    by_cases hi : i∈Z <;> simp [s,hi,wl,wr,a']
  · have h : sideWord s S=Z := by
      ext i
      by_cases hi : i∈Z <;> simp [side_mem,s,hi,incl,excl]
    rwa [h]
  · intro f hf
    obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp hf
    exact ⟨(llt _).trans_le (rge _),fun _ => excl u,fun _ => incl v⟩
  · let x (C : Finset (Fin (2*d))) (i : L) := Contains C (ℓ i)
    let y (C : Finset (Fin (2*d))) (i : L) := Contains C (ρ i)
    let K := ∑ i : L, a' i
    have cost (C : Finset (Fin (2*d))) : C.sum w = Pay a' a' (x C) (y C) :=
      paired_pay e a' a' w wl wr C
    have hit (C : Finset (Fin (2*d))) : Hit E C ↔ Covers g (x C) (y C) := by
      constructor
      · intro h i j he
        exact (h _ (mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩)).imp
          (contains_eq _ _).mpr (contains_eq _ _).mpr
      · intro h b hb
        obtain ⟨⟨i,j⟩,hj,rfl⟩ := mem_image.mp hb
        exact (h i j (mem_filter.mp hj).2).imp (contains_eq _ _).mp (contains_eq _ _).mp
    have price (C : Finset (Fin (2*d))) (h : Hit E C) :
        K ≤ C.sum w ∧ (C.sum w=K ↔ ∀ i, y C i = !(x C i)) := by
      rw [cost]
      simpa using paired_cost a' hp g refl (fun _ => 0) (x C) (y C) ((hit C).mp h)
    have hHit : Hit E S := by
      intro b hb
      obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hb
      exact Or.inl (incl j)
    have hCost : S.sum w=K := (price S hHit).2.mpr (by
      intro i
      simp [y,x,Contains,incl,excl])
    have prof (C : Finset (Fin (2*d))) (h : ∀ i, y C i= !(x C i)) :
        Profile s C=flipSet Z (wordOf₁ (x C)) := by
      ext i
      by_cases hi : i∈Z
      · have he : ρ (.inl i)∈C ↔ y C (.inl i)=true := (contains_eq _ _).symm
        have h' : ρ (.inl i)∉C ↔ ¬x C (.inl i)=false := by
          rw [not_congr he,h (.inl i)]
          cases x C (.inl i) <;> decide
        have si : s i = ρ (.inl i) := by simp [s,hi]
        simpa only [Profile,mem_filter,mem_univ,true_and,si,flip_mem,hi,not_true_eq_false,and_false,
          or_false,word₁_mem] using h'
      · simp [Profile,s,hi,flip_mem,word₁_mem,x,Contains]
    have form (C : Finset (Fin (2*d))) :
        (MinCover E w C ∧ Profile s C=X) ↔
          (∀ i, y C i= !(x C i)) ∧ (Closed g (x C) ∧ flipSet Z (wordOf₁ (x C))=X) := by
      constructor
      · rintro ⟨h,hX⟩
        have he : C.sum w=K := ((h.2 S hHit).trans hCost.le).antisymm (price C h.1).1
        have hy := (price C h.1).2.mp he
        have hC : Covers g (x C) (fun i => !(x C i)) := (funext hy) ▸ (hit C).mp h.1
        exact ⟨hy,(close_iff _ _).mp hC,(prof C hy).symm.trans hX⟩
      · rintro ⟨hy,hcl,hX⟩
        have hC : Covers g (x C) (y C) := (funext hy).symm ▸ (close_iff _ _).mpr hcl
        have h := (hit C).mpr hC
        exact ⟨⟨h,fun T hT => ((price C h).2.mpr hy).trans_le (price T hT).1⟩,(prof C hy).trans hX⟩
    have helper : (Sum.elim ℓ ρ) = sh := by funext u; cases u <;> rfl
    exact ((count_equiv ℓ ρ (helper.symm ▸ sh.injective) (helper.symm ▸ sh.surjective)
      (fun f => Closed g f ∧ flipSet Z (wordOf₁ f)=X) _ form)).trans (splice_count hZI hCI link X)

private def slice {p : ℕ} (Z P N X : Mask p) := P ⊆ flipSet Z X ∧ Disjoint N (flipSet Z X)

private theorem expose_slice {p : ℕ} {a : Fin p → ℕ} {F Q : Finset (Mask p)}
    {r : Fin p → Fin p → Prop} {Z P N : Mask p} (ha : ∀ i, 0<a i)
    (hZ : Z∈validSet r F) (hQ : ∀ X∈Q, Ideal r X)
    (link : ∀ i∈P,∀ j∈N, reverseRel Z r i j)
    (avoids : ∀ X∈Q, ¬slice Z P N X) (witness : ∃ X, Ideal r X ∧ slice Z P N X) :
    ∃ m, HostM a F m (some (2*(p+1))) ∧ Support r m ∧ (∀ X∈Q, m X=1) ∧
      (∀ X, m X ≤ 2) ∧ ∃ X, m X=2 := by
  classical
  obtain ⟨m,hm,hCount⟩ := small_host ha hZ link
  refine ⟨m,hm,fun X => ?_,fun X hX => ?_,fun X => ?_,?_⟩
  · rw [hCount,multN]
    by_cases hi : Ideal r X
    · rw [if_pos hi]
      refine ⟨fun _ => hi,fun _ => ?_⟩
      split <;> omega
    · simp [hi]
  · have h : ¬(P⊆flipSet Z X ∧ Disjoint N (flipSet Z X)) := avoids X hX
    rw [hCount,multN,if_pos (hQ X hX),if_neg h]
  · rw [hCount,multN]
    split <;> (try split) <;> omega
  · obtain ⟨X,hX,hs⟩ := witness
    have h : P⊆flipSet Z X ∧ Disjoint N (flipSet Z X) := hs
    exact ⟨X,by rw [hCount,multN,if_pos hX,if_pos h]⟩

private theorem has_cut_ideal {p : ℕ} {r : Fin p → Fin p → Prop} {A B : Mask p}
    (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k)
    (h : ∀ a∈A,∀ b∈B,r a b) : ∃ X, Ideal r X ∧ A⊆X ∧ Disjoint B X := by
  classical
  let X := univ.filter (fun i => ∃ a∈A, i=a ∨ r i a)
  refine ⟨X,?_,fun a ha => mem_filter.mpr ⟨mem_univ _,a,ha,Or.inl rfl⟩,?_⟩
  · intro i j hij hj
    obtain ⟨a,ha,e⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,a,ha,Or.inr (e.elim (fun e => e ▸ hij) (ht _ _ _ hij))⟩
  · apply disjoint_left.mpr
    intro b hb hX
    obtain ⟨a,ha,he⟩ := (mem_filter.mp hX).2
    have e := h a ha b hb
    exact he.elim (fun hb => hr a (hb ▸ e)) (fun hba => hr a (ht a b a e hba))

private theorem fail_certificate {p : ℕ} {a : Fin p → ℕ} {F Q : Finset (Mask p)}
    {r : Fin p → Fin p → Prop} (ha : ∀ i, 0<a i) (hr : ∀ i, ¬r i i)
    (ht : ∀ i j k, r i j → r j k → r i k)
    (hQ : ∀ X∈Q, Ideal r X) (hn : ¬Test r F Q) :
    ∃ m, HostM a F m (some (2*(p+1))) ∧ Support r m ∧ (∀ X∈Q, m X=1) ∧
      (∀ X, m X ≤ 2) ∧ ∃ X, m X=2 := by
  classical
  have hv : (validSet r F).Nonempty := by
    by_contra h
    exact hn (fun h' => (h h').elim)
  by_cases hc : cornersSet r F ⊆ Q
  · have hn' : ¬(∀ A B : Mask p, A.Nonempty → B.Nonempty → (∀ i∈A,∀ j∈B,r i j) →
        ∃ X∈Q, A ⊆ X ∧ Disjoint B X) :=
      fun h => hn (fun _ => ⟨hc,h⟩)
    push_neg at hn'
    obtain ⟨A,B,hA,hB,hrAB,bad⟩ := hn'
    obtain ⟨a₀,ha₀⟩ := hA
    obtain ⟨b₀,hb₀⟩ := hB
    obtain ⟨Z,hZ⟩ := hv
    obtain ⟨_,hZI,hCI⟩ := valid_mem.mp hZ
    obtain ⟨X,hX,hAX,hBX⟩ := has_cut_ideal hr ht hrAB
    by_cases hz : a₀∈Z
    · have bZ : B⊆Z := fun b hb => (same_side hZI hCI (hrAB a₀ ha₀ b hb)).mp hz
      have aZ : A⊆Z := fun a ha => (same_side hZI hCI (hrAB a ha b₀ hb₀)).mpr (bZ hb₀)
      have link : ∀ b∈B,∀ a∈A, reverseRel Z r b a :=
        fun b hb a ha => by simp [reverseRel,bZ hb,hrAB a ha b hb]
      have equiv (Y : Mask p) : slice Z B A Y ↔ A⊆Y ∧ Disjoint B Y := by
        have I {j : Fin p} (h : j∈Z) : j∈flipSet Z Y ↔ j∉Y := by simp [flip_mem,h]
        constructor
        · rintro ⟨hB',hA'⟩
          exact ⟨fun a ha => by by_contra h; exact disjoint_left.mp hA' ha ((I (aZ ha)).mpr h),
            disjoint_left.mpr (fun b hb => (I (bZ hb)).mp (hB' hb))⟩
        · rintro ⟨hA',hB'⟩
          exact ⟨fun b hb => (I (bZ hb)).mpr (disjoint_left.mp hB' hb),
            disjoint_left.mpr (fun a ha h => (I (aZ ha)).mp h (hA' ha))⟩
      exact expose_slice ha hZ hQ link (fun Y hY hh => bad Y hY ((equiv _).mp hh).1 ((equiv _).mp hh).2)
        ⟨X,hX,(equiv _).mpr ⟨hAX,hBX⟩⟩
    · have bZ (b : Fin p) (hb : b∈B) : b∉Z :=
        fun h => hz ((same_side hZI hCI (hrAB a₀ ha₀ b hb)).mpr h)
      have aZ (a : Fin p) (ha : a∈A) : a∉Z :=
        fun h => bZ b₀ hb₀ ((same_side hZI hCI (hrAB a ha b₀ hb₀)).mp h)
      have link : ∀ a∈A,∀ b∈B, reverseRel Z r a b :=
        fun a ha b hb => by simp [reverseRel,aZ a ha,hrAB a ha b hb]
      have equiv (Y : Mask p) : slice Z A B Y ↔ A⊆Y ∧ Disjoint B Y := by
        have I {j : Fin p} (h : j∉Z) : j∈flipSet Z Y ↔ j∈Y := by simp [flip_mem,h]
        constructor
        · rintro ⟨hA',hB'⟩
          exact ⟨fun a ha => (I (aZ a ha)).mp (hA' ha),
            disjoint_left.mpr (fun b hb hy => disjoint_left.mp hB' hb ((I (bZ b hb)).mpr hy))⟩
        · rintro ⟨hA',hB'⟩
          exact ⟨fun a ha => (I (aZ a ha)).mpr (hA' ha),
            disjoint_left.mpr (fun b hb hy => disjoint_left.mp hB' hb ((I (bZ b hb)).mp hy))⟩
      exact expose_slice ha hZ hQ link (fun Y hY hh => bad Y hY ((equiv _).mp hh).1 ((equiv _).mp hh).2)
        ⟨X,hX,(equiv _).mpr ⟨hAX,hBX⟩⟩
  · obtain ⟨Y,hY,hYQ⟩ := not_subset.mp hc
    rcases mem_union.mp hY with h|h
    · apply expose_slice (P:=∅) (N:=univ) ha h hQ (by simp)
      · intro X hX hB
        have hE : flipSet Y X=∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          rintro ⟨i,hi⟩
          exact disjoint_left.mp hB.2 (mem_univ i) hi
        have e : X=Y := (flip_involution Y X).symm.trans (by rw [hE,flip_empty])
        exact hYQ (e ▸ hX)
      · exact ⟨Y,(valid_mem.mp h).2.1,by simp [slice,flip_refl]⟩
    · obtain ⟨Z,hZ,rfl⟩ := mem_image.mp h
      apply expose_slice (P:=univ) (N:=∅) ha hZ hQ (by simp)
      · intro X hX hB
        have hE : flipSet Z X=univ := eq_univ_of_forall (fun i => hB.1 (mem_univ i))
        have e : X=Zᶜ := (flip_involution Z X).symm.trans (by rw [hE,flip_univ])
        exact hYQ (e ▸ hX)
      · exact ⟨Zᶜ,(valid_mem.mp hZ).2.2,by simp [slice,flip_compl]⟩

private theorem certify_iff {p : ℕ} {a : Fin p → ℕ} {F Q : Finset (Mask p)}
    {r : Fin p → Fin p → Prop} (ha : ∀ i, 0<a i)
    (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k) (hQ : ∀ X∈Q, Ideal r X) :
    Certificate a r F Q ↔ Test r F Q := by
  classical
  refine ⟨fun h => ?_,certify_sufficient ht hQ⟩
  by_contra bad
  obtain ⟨m,hm,hs,hq,_,X,hX⟩ := fail_certificate ha hr ht hQ bad
  obtain ⟨n,G,s,w,S,_,hrest⟩ := hm
  have h0 : HostM a F m none := ⟨n,G,s,w,S,trivial,hrest⟩
  have he := h m h0 hs hq X ((hs X).mp (by omega))
  omega

private def IsChain₁ {p : ℕ} (r : Fin p → Fin p → Prop) (A : Mask p) :=
  ∀ i∈A, ∀ j∈A, i≠j → r i j ∨ r j i

private noncomputable def measureChain {p : ℕ} (r : Fin p → Fin p → Prop) (A : Mask p) : ℕ := by
  classical
  exact if IsChain₁ r A then A.card else 0

private noncomputable def depthOf {p : ℕ} (r : Fin p → Fin p → Prop) :=
  (univ : Finset (Mask p)).sup (measureChain r)

private def Ends {p : ℕ} (r : Fin p → Fin p → Prop) (i : Fin p) (A : Mask p) :=
  IsChain₁ r A ∧ i∈A ∧ ∀ j∈A, j=i ∨ r j i

private noncomputable def endMeasure {p : ℕ} (r : Fin p → Fin p → Prop) (i : Fin p) (A : Mask p) : ℕ := by
  classical
  exact if Ends r i A then A.card else 0

private noncomputable def level {p : ℕ} (r : Fin p → Fin p → Prop) (i : Fin p) :=
  (univ : Finset (Mask p)).sup (endMeasure r i)

private theorem level_ge {p : ℕ} (r : Fin p → Fin p → Prop) (i : Fin p) : 1 ≤ level r i := by
  have hs : Ends r i {i} := by simp [Ends,IsChain₁]
  have le := le_sup (f:=endMeasure r i) (mem_univ ({i} : Mask p))
  rw [endMeasure,if_pos hs,card_singleton] at le
  exact le

private theorem level_le {p : ℕ} (r : Fin p → Fin p → Prop) (i : Fin p) : level r i ≤ depthOf r := by
  apply Finset.sup_le
  intro A _
  by_cases h : Ends r i A
  · have h' := le_sup (f:=measureChain r) (mem_univ A)
    rw [measureChain,if_pos h.1] at h'
    simpa [endMeasure,depthOf,h] using h'
  · simp [endMeasure,h]

private theorem deepest_chain {p : ℕ} (r : Fin p → Fin p → Prop) :
    ∃ A : Mask p, IsChain₁ r A ∧ A.card=depthOf r := by
  classical
  obtain ⟨A,_,hA⟩ := exists_max_image univ (measureChain r) ⟨∅,mem_univ _⟩
  have h : depthOf r = measureChain r A := (Finset.sup_le hA).antisymm (le_sup (mem_univ _))
  by_cases hi : IsChain₁ r A
  · exact ⟨A,hi,by simp [h,measureChain,hi]⟩
  · exact ⟨∅,by simp [IsChain₁],by simp [h,measureChain,hi]⟩

private theorem level_strict {p : ℕ} {r : Fin p → Fin p → Prop} (hr : ∀ i, ¬r i i)
    (ht : ∀ i j k, r i j → r j k → r i k) {i j : Fin p} (hij : r i j) :
    level r i < level r j := by
  classical
  obtain ⟨A,_,hA⟩ := exists_max_image univ (endMeasure r i) ⟨∅,mem_univ _⟩
  have e : level r i = endMeasure r i A := (Finset.sup_le hA).antisymm (le_sup (mem_univ _))
  have h : Ends r i A := by
    by_contra hn
    have h0 : level r i = 0 := by simp [e,endMeasure,hn]
    have := level_ge r i
    omega
  have e₀ : A.card = level r i := by rw [e,endMeasure,if_pos h]
  have hN : j∉A := fun hj => (h.2.2 j hj).elim (fun he => hr i (he ▸ hij)) (fun h => hr i (ht _ _ _ hij h))
  have step (k : Fin p) (hk : k∈A) : r k j :=
    (h.2.2 k hk).elim (fun e => e.symm ▸ hij) (fun rel => ht _ _ _ rel hij)
  have hz : Ends r j (insert j A) := by
    refine ⟨?_,mem_insert_self ..,fun k hk => (mem_insert.mp hk).imp_right (step k)⟩
    intro k hk v hv hne
    rcases mem_insert.mp hk with ek|hk
    · rcases mem_insert.mp hv with ev|hv
      · exact (hne (ek.trans ev.symm)).elim
      · rw [ek]
        exact Or.inr (step v hv)
    · rcases mem_insert.mp hv with ev|hv
      · rw [ev]
        exact Or.inl (step k hk)
      · exact h.1 k hk v hv hne
  have hzr := le_sup (f:=endMeasure r j) (mem_univ (insert j A))
  rw [endMeasure,if_pos hz,card_insert_of_notMem hN,e₀] at hzr
  exact hzr

private noncomputable def label {p : ℕ} (r : Fin p → Fin p → Prop) (i : Fin p) := level r i-1

private theorem label_lt {p : ℕ} (r : Fin p → Fin p → Prop) (i : Fin p) : label r i < depthOf r := by
  have h₀ := level_ge r i
  have h₁ := level_le r i
  unfold label
  omega

private theorem label_strict {p : ℕ} {r : Fin p → Fin p → Prop} (hr : ∀ i, ¬r i i)
    (ht : ∀ i j k, r i j → r j k → r i k) {i j : Fin p} (hij : r i j) :
    label r i < label r j := by
  have h₀ := level_ge r i
  have hh := level_strict hr ht hij
  unfold label
  omega

private theorem corner_ideals {p : ℕ} {r : Fin p → Fin p → Prop} {F : Finset (Mask p)} {X : Mask p}
    (h : X∈cornersSet r F) : Ideal r X ∧ Ideal r Xᶜ := by
  rcases mem_union.mp h with h|h
  · exact (valid_mem.mp h).2
  · obtain ⟨Y,hY,rfl⟩ := mem_image.mp h
    exact ⟨(valid_mem.mp hY).2.2,by simpa only [compl_compl] using (valid_mem.mp hY).2.1⟩

private theorem test_lower {p : ℕ} {r : Fin p → Fin p → Prop} {F Q : Finset (Mask p)}
    (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k)
    (hQ : ∀ X∈Q, Ideal r X) (hv : (validSet r F).Nonempty) (h : Test r F Q) :
    (cornersSet r F).card+(depthOf r-1) ≤ Q.card := by
  classical
  obtain ⟨hh,hcut⟩ := h hv
  obtain ⟨A,hA,hAc⟩ := deepest_chain r
  have order {i j : Fin p} (hi : i∈A) (hj : j∈A) (hL : label r i < label r j) : r i j := by
    have he : i≠j := fun e => (Nat.lt_irrefl _) (e ▸ hL)
    exact (hA _ hi _ hj he).resolve_right (fun hr' => (not_lt_of_ge hL.le) (label_strict hr ht hr'))
  have inj : Set.InjOn (label r) A := by
    intro i hi j hj he
    by_contra hn
    rcases hA i hi j hj hn with h|h
    · exact (Nat.ne_of_lt (label_strict hr ht h)) he
    · exact (Nat.ne_of_lt (label_strict hr ht h)) he.symm
  have hIm : A.image (label r) = range (depthOf r) := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact mem_range.mpr (label_lt r i)
    · rw [card_range,card_image_of_injOn inj,hAc]
  have node (k : ℕ) (hk : k < depthOf r) : ∃ i∈A, label r i=k :=
    mem_image.mp (hIm.symm ▸ mem_range.mpr hk)
  let I := Fin (depthOf r-1)
  let lo (i : I) := (node i.val (by have h := i.isLt; omega)).choose
  let hi (i : I) := (node (i.val+1) (by have h := i.isLt; omega)).choose
  have hlo (i : I) : lo i∈A ∧ label r (lo i)=i.val := (node i.val (by have h := i.isLt; omega)).choose_spec
  have hhi (i : I) : hi i∈A ∧ label r (hi i)=i.val+1 := (node (i.val+1) (by have h := i.isLt; omega)).choose_spec
  have edge (i : I) : r (lo i) (hi i) :=
    order (hlo i).1 (hhi i).1 (by rw [(hlo i).2,(hhi i).2]; omega)
  have select (i : I) : ∃ X∈Q, lo i ∈ X ∧ hi i ∉ X := by
    have h := hcut {lo i} {hi i} (by simp) (by simp) (by simpa using edge i)
    simpa using h
  let pick (i : I) := (select i).choose
  have picked (i : I) : pick i∈Q ∧ lo i ∈ pick i ∧ hi i ∉ pick i :=
    (select i).choose_spec
  have strict (i j : I) (hij : i<j) : pick i≠pick j := by
    have hℓ : label r (hi i) ≤ label r (lo j) := by
      rw [(hhi i).2,(hlo j).2]
      exact Nat.succ_le_of_lt hij
    have hB : hi i∈pick j := by
      by_cases e : label r (hi i)=label r (lo j)
      · have e' : hi i=lo j := inj (hhi i).1 (hlo j).1 e
        exact e'.symm ▸ (picked j).2.1
      · have hR := order (hhi i).1 (hlo j).1 (lt_of_le_of_ne hℓ e)
        exact hQ _ (picked j).1 _ _ hR (picked j).2.1
    exact fun he => (picked i).2.2 (he.symm ▸ hB)
  have inj' : Function.Injective pick := by
    intro i j h
    by_contra hn
    exact (lt_or_gt_of_ne hn).elim (fun h' => strict i j h' h) (fun h' => strict j i h' h.symm)
  let D := (univ : Finset I).image pick
  have subsetD : D⊆Q := fun X hx => by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (picked i).1
  have dj : Disjoint (cornersSet r F) D := by
    apply disjoint_left.mpr
    intro X hX hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have he := (corner_ideals hX).2 _ _ (edge i) (mem_compl.mpr (picked i).2.2)
    exact (mem_compl.mp he) (picked i).2.1
  have hc := card_le_card (union_subset hh subsetD)
  rw [card_union_of_disjoint dj] at hc
  simpa [D,card_image_of_injective _ inj',I] using hc

private theorem test_upper {p : ℕ} {r : Fin p → Fin p → Prop} (F : Finset (Mask p))
    (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k) :
    ∃ Q : Finset (Mask p), Q.card ≤ (if (validSet r F).Nonempty then (cornersSet r F).card+(depthOf r-1) else 0) ∧
      (∀ X∈Q, Ideal r X) ∧ Test r F Q := by
  classical
  by_cases hV : (validSet r F).Nonempty
  · let I := Fin (depthOf r-1)
    let prefixOf (j : I) : Mask p := univ.filter (fun i => label r i ≤ j.val)
    let D := (univ : Finset I).image prefixOf
    let Q := (cornersSet r F)∪D
    have cardD : D.card ≤ depthOf r-1 := by simpa [D,I] using
      (Finset.card_image_le (s:=(univ : Finset I)) (f:=prefixOf))
    refine ⟨Q,by simpa [hV] using (card_union_le (cornersSet r F) D).trans (Nat.add_le_add_left cardD _),
      fun X hX => ?_,fun _ => ⟨subset_union_left,?_⟩⟩
    · rcases mem_union.mp hX with hx|hx
      · exact (corner_ideals hx).1
      · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
        intro i k hik hk
        exact mem_filter.mpr ⟨mem_univ _,(label_strict hr ht hik).le.trans (mem_filter.mp hk).2⟩
    · intro A B hA hB rel
      obtain ⟨i,hi,hmax⟩ := exists_max_image A (label r) hA
      obtain ⟨b,hb⟩ := hB
      have h := label_strict hr ht (rel i hi b hb)
      have h' := label_lt r b
      let j : I := ⟨label r i,by omega⟩
      exact ⟨prefixOf j,mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩),
        fun a ha => mem_filter.mpr ⟨mem_univ _,hmax a ha⟩,
        disjoint_left.mpr (fun a ha hp => (not_le_of_gt (label_strict hr ht (rel i hi a ha))) (mem_filter.mp hp).2)⟩
  · exact ⟨∅,by simp [hV],by simp,fun h => (hV h).elim⟩

private theorem sample_budget {p : ℕ} {a : Fin p → ℕ} {r : Fin p → Fin p → Prop}
    (F : Finset (Mask p)) (ha : ∀ i, 0<a i) (hr : ∀ i, ¬r i i)
    (ht : ∀ i j k, r i j → r j k → r i k) (k : ℕ) :
    (∃ Q : Finset (Mask p), Q.card ≤ k ∧ (∀ X∈Q, Ideal r X) ∧ Certificate a r F Q) ↔
      (if (validSet r F).Nonempty then (cornersSet r F).card+(depthOf r-1) else 0) ≤ k := by
  classical
  constructor
  · rintro ⟨Q,hQ,hi,hcert⟩
    by_cases hv : (validSet r F).Nonempty
    · rw [if_pos hv]
      exact (test_lower hr ht hi hv ((certify_iff ha hr ht hi).mp hcert)).trans hQ
    · simp [hv]
  · intro hk
    obtain ⟨Q,hQ,hi,good⟩ := test_upper F hr ht
    exact ⟨Q,hQ.trans hk,hi,(certify_iff ha hr ht hi).mpr good⟩

private theorem complement_public {p : ℕ} (X : Mask p) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable; univ \ X) = Xᶜ := by
  ext i
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_compl]

end PEqualNP.Outside.L_lib_1747_aux

theorem PEqualNP.Outside.L_lib_1747 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p : Nat) (a : Fin p → Nat), (∀ i, 0 < a i) →
let V := Fin p
  let Mask := Finset V
  ∀ r : V → V → Prop, (∀ i, ¬ r i i) →
(∀ i j k, r i j → r j k → r i k) →
let ideal := fun (X : Mask) => ∀ i j : V, r i j → j ∈ X → i ∈ X
  let height := Finset.univ.sup (fun A : Mask =>
  if ∀ i ∈ A, ∀ j ∈ A, i ≠ j → r i j ∨ r j i then A.card else 0)
  ∀ F : Finset Mask,
let comp := fun (X : Mask) => Finset.univ \ X
  let valid := F.filter (fun Z => ideal Z ∧ ideal (comp Z))
  let corners := valid ∪ valid.image comp
  let host := fun (m : Mask → Nat) (bound : Option Nat) =>
  ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : V → Fin n)
    (w : Fin n → Nat) (S : Finset (Fin n)),
    bound.elim True (fun t => n ≤ t) ∧ Function.Injective s ∧
    (∀ i, w (s i) = a i) ∧ (Finset.univ.filter (fun i => s i ∉ S)) ∈ F ∧
    (∀ e ∈ G, e.1 < e.2 ∧ (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    ∀ X : Mask,
      let hit := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      (Finset.univ.filter (fun C : Finset (Fin n) =>
        hit C ∧ Finset.univ.filter (fun i => s i ∉ C) = X ∧
        ∀ T, hit T → C.sum w ≤ T.sum w)).card = m X
  let supports := fun (m : Mask → Nat) => ∀ X, 0 < m X ↔ ideal X
  let cert := fun (Q : Finset Mask) =>
  ∀ m : Mask → Nat, host m none → supports m → (∀ X ∈ Q, m X = 1) →
    ∀ X, ideal X → m X = 1
  let good := fun (Q : Finset Mask) => valid.Nonempty →
  corners ⊆ Q ∧ ∀ A B : Mask, A.Nonempty → B.Nonempty →
    (∀ i ∈ A, ∀ j ∈ B, r i j) → ∃ X ∈ Q, A ⊆ X ∧ Disjoint B X
  (∀ Q : Finset Mask, (∀ X ∈ Q, ideal X) → (cert Q ↔ good Q)) ∧
(∀ k : Nat, (∃ Q : Finset Mask, Q.card ≤ k ∧ (∀ X ∈ Q, ideal X) ∧ cert Q) ↔
  (if valid.Nonempty then corners.card + (height - 1) else 0) ≤ k) ∧
(∀ Q : Finset Mask, (∀ X ∈ Q, ideal X) → ¬ good Q →
  ∃ m : Mask → Nat, host m (some (2*(p+1))) ∧ supports m ∧
    (∀ X ∈ Q, m X = 1) ∧ (∀ X, m X ≤ 2) ∧ ∃ X, m X = 2) := by
  intro p a ha V Mask r hr ht ideal height F comp valid corners host supports cert good
  have hC (X : Mask) : comp X = Xᶜ := PEqualNP.Outside.L_lib_1747_aux.complement_public X
  have hValid : valid = PEqualNP.Outside.L_lib_1747_aux.validSet r F := by
    ext X
    simp only [valid,Finset.mem_filter,hC,ideal]
    exact (PEqualNP.Outside.L_lib_1747_aux.valid_mem (r:=r) (F:=F) (X:=X)).symm
  have hCorners : corners = PEqualNP.Outside.L_lib_1747_aux.cornersSet r F := by
    ext X
    simp only [corners,PEqualNP.Outside.L_lib_1747_aux.cornersSet,Finset.mem_union,Finset.mem_image,hValid,hC] <;> rfl
  have hDepth : height = PEqualNP.Outside.L_lib_1747_aux.depthOf r := by
    dsimp only [height,PEqualNP.Outside.L_lib_1747_aux.depthOf]
    apply congrArg (fun f : Mask → Nat => (Finset.univ : Finset Mask).sup f)
    funext A
    unfold PEqualNP.Outside.L_lib_1747_aux.measureChain PEqualNP.Outside.L_lib_1747_aux.IsChain₁
    exact congrArg (fun d => @ite Nat _ d A.card 0) (Subsingleton.elim _ _)
  have hSide {n : Nat} (s : V → Fin n) (S : Finset (Fin n)) :
      (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
       Finset.univ.filter (fun i : V => s i ∉ S)) =
      PEqualNP.Outside.L_lib_1747_aux.sideWord s S := by
    ext i
    simp only [PEqualNP.Outside.L_lib_1747_aux.sideWord,Finset.mem_filter] <;> rfl
  have hHost (m : Mask → Nat) (b : Option Nat) :
      host m b ↔ PEqualNP.Outside.L_lib_1747_aux.HostM a F m b := by
    constructor
    · rintro ⟨n,G,s,w,S,hb,hi,hw,hS,hG,hC⟩
      refine ⟨n,G,s,w,S,hb,hi,hw,by simpa only [hSide] using hS,hG,fun X => ?_⟩
      have h := hC X
      dsimp only at h
      rw [PEqualNP.Outside.L_lib_1747_aux.card_filter_any] at h
      apply Eq.trans ?_ h
      unfold PEqualNP.Outside.L_lib_1747_aux.fiberCount
      apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
      intro C
      simp only [PEqualNP.Outside.L_lib_1747_aux.MinCover,PEqualNP.Outside.L_lib_1747_aux.Hit,
        PEqualNP.Outside.L_lib_1747_aux.Profile,hSide,PEqualNP.Outside.L_lib_1747_aux.sideWord]
      tauto
    · rintro ⟨n,G,s,w,S,hb,hi,hw,hS,hG,hC⟩
      refine ⟨n,G,s,w,S,hb,hi,hw,by simpa only [hSide] using hS,hG,fun X => ?_⟩
      dsimp only
      rw [PEqualNP.Outside.L_lib_1747_aux.card_filter_any]
      apply Eq.trans ?_ (hC X)
      unfold PEqualNP.Outside.L_lib_1747_aux.fiberCount
      apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
      intro C
      simp only [PEqualNP.Outside.L_lib_1747_aux.MinCover,PEqualNP.Outside.L_lib_1747_aux.Hit,
        PEqualNP.Outside.L_lib_1747_aux.Profile,hSide,PEqualNP.Outside.L_lib_1747_aux.sideWord]
      tauto
  have hSupport (m : Mask → Nat) : supports m ↔ PEqualNP.Outside.L_lib_1747_aux.Support r m := Iff.rfl
  have hCert (Q : Finset Mask) : cert Q ↔ PEqualNP.Outside.L_lib_1747_aux.Certificate a r F Q := by
    simp only [cert,PEqualNP.Outside.L_lib_1747_aux.Certificate,hHost,hSupport] <;> rfl
  have hGood (Q : Finset Mask) : good Q ↔ PEqualNP.Outside.L_lib_1747_aux.Test r F Q := by
    simp only [good,PEqualNP.Outside.L_lib_1747_aux.Test,hValid,hCorners] <;> rfl
  simp only [hCert,hGood,hHost,hSupport,hDepth,hValid,hCorners]
  exact ⟨fun Q hQ => PEqualNP.Outside.L_lib_1747_aux.certify_iff ha hr ht hQ,
    PEqualNP.Outside.L_lib_1747_aux.sample_budget F ha hr ht,
    fun Q hQ => PEqualNP.Outside.L_lib_1747_aux.fail_certificate ha hr ht hQ⟩
