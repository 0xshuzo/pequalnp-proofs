import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1763_aux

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


private abbrev Probe (p : ℕ) := Mask p × Mask p

private theorem ideal_mem {p : ℕ} {r : Fin p → Fin p → Prop} {X : Mask p} :
    X ∈ ideals r ↔ Ideal r X := by simp [ideals]

private theorem tops_sub {p : ℕ} {r : Fin p → Fin p → Prop} {X : Mask p} :
    tops r X ⊆ X := fun _ h => (tops_mem.mp h).1

private theorem public_union {p : ℕ} (X Y : Mask p) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable; X∪Y) = X∪Y := by
  ext i
  simp only [Finset.mem_union]

private theorem public_sdiff {p : ℕ} (X Y : Mask p) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable; X\Y) = X\Y := by
  ext i
  simp only [Finset.mem_sdiff]

private def HostOK {p : ℕ} (a : Fin p → ℕ) (r : Fin p → Fin p → Prop) (m : Mask p → ℕ) :=
  (∀ X, 0 < m X ↔ X ∈ ideals r) ∧
  ∃ (n : ℕ) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → ℕ) (S : Finset (Fin n)),
    Function.Injective s ∧ (∀ i, w (s i) = a i ∧ s i ∈ S) ∧
    (∀ e ∈ G, e.1 < e.2 ∧ (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    ∀ X : Mask p,
      Nat.card {C : Finset (Fin n) // Hit G C ∧ Profile s C = X ∧
        ∀ T, Hit G T → C.sum w ≤ T.sum w} = m X

private noncomputable def model {p : ℕ} (r : Fin p → Fin p → Prop) (M s : ℕ) (f : Mask p → ℕ) (X : Mask p) : ℕ :=
  if X∈ideals r then s*(height r M X+f X) else 0

private theorem models_exist (p : ℕ) (a : Fin p → ℕ) (ha : ∀ i, 0 < a i)
    (r : Fin p → Fin p → Prop) (hr : ∀ i, ¬ r i i) (ht : ∀ i j k, r i j → r j k → r i k) (M : ℕ) :
    ∃ s : ℕ, 0 < s ∧ ∀ f : Mask p → ℕ, (∀ X ∈ ideals r, f X ≤ M) → HostOK a r (model r M s f) := by
  obtain ⟨scale,n,K,G,s,w,S,D,hpos,hs,hport,hD,hw,hG,prog⟩ := build p a ha r hr ht M
  refine ⟨scale,hpos,fun f hf => ?_⟩
  obtain ⟨R,hR,_,hK,hC⟩ := prog f hf
  have hW (X : Mask p) : 0 < model r M scale f X ↔ X ∈ ideals r := by
    by_cases hi : X ∈ ideals r
    · rw [model,if_pos hi]
      constructor
      · exact fun _ => hi
      · intro _
        apply Nat.mul_pos hpos
        have h := height_pos (M:=M) r X
        omega
    · simp [model,hi]
  have hE : (∅ : Mask p) ∈ ideals r := by simp [ideals,Ideal]
  have hMin : ∃ C : Finset (Fin n), Hit G C ∧ Price w R C = K := by
    have hn : 0 < Nat.card {C : Finset (Fin n) // Hit G C ∧ Price w R C = K ∧ Profile s C = ∅} :=
      (hC ∅).symm ▸ (hW ∅).mpr hE
    by_contra hh
    have ez : Nat.card {C : Finset (Fin n) // Hit G C ∧ Price w R C = K ∧ Profile s C = ∅} = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun C => hh ⟨C.val,C.property.1,C.property.2.1⟩⟩)
    omega
  obtain ⟨C,hHit,hCost⟩ := hMin
  let v (i : Fin n) := w i + (if i ∈ R then 1 else 0)
  refine ⟨hW,n,G,s,v,S,hs,fun i => ⟨?_,(hport i).2⟩,hG,fun X => ?_⟩
  · have hn : s i ∉ R := fun h => (hD _ (hR h)).2 (hport i).2
    simp [v,hn,(hport i).1]
  · have eq (T : Finset (Fin n)) : T.sum v = Price w R T := rfl
    have em (T : Finset (Fin n)) :
        (Hit G T ∧ Profile s T = X ∧ ∀ U, Hit G U → T.sum v ≤ U.sum v) ↔
          Hit G T ∧ Price w R T = K ∧ Profile s T = X := by
      simp only [eq]
      constructor
      · rintro ⟨h,hX,hM⟩
        exact ⟨h,le_antisymm ((hM C hHit).trans hCost.le) (hK _ h),hX⟩
      · rintro ⟨h,he,hX⟩
        exact ⟨h,hX,fun U hU => he.trans_le (hK U hU)⟩
    exact (Nat.card_congr (Equiv.subtypeEquivRight em)).trans (hC X)

private noncomputable def smallIdeals {p : ℕ} (r : Fin p → Fin p → Prop) (t : ℕ) :=
  (ideals r).filter (fun X => (tops r X).card ≤ t)

private theorem small_mem {p t : ℕ} {r : Fin p → Fin p → Prop} {A : Mask p} :
    A ∈ smallIdeals r t ↔ A ∈ ideals r ∧ (tops r A).card ≤ t := by simp [smallIdeals]

private noncomputable def allProbes (p t : ℕ) : Finset (Probe p) :=
  univ.filter (fun q => Disjoint q.1 q.2 ∧ (q.1∪q.2).card ≤ t)

private theorem probes_mem {p t : ℕ} {q : Probe p} :
    q ∈ allProbes p t ↔ Disjoint q.1 q.2 ∧ (q.1∪q.2).card ≤ t := by simp [allProbes]

private noncomputable def basicProbe {p : ℕ} (r : Fin p → Fin p → Prop) (A : Mask p) : Probe p :=
  (tops r A,∅)

private noncomputable def basicSet {p : ℕ} (r : Fin p → Fin p → Prop) (t : ℕ) : Finset (Probe p) :=
  (smallIdeals r t).image (basicProbe r)

private def admitted {p : ℕ} (q : Probe p) (X : Mask p) : Prop := q.1 ⊆ X ∧ Disjoint q.2 X

private noncomputable def intAns {p : ℕ} (r : Fin p → Fin p → Prop) (w : Mask p → ℤ) (q : Probe p) : ℤ := by
  classical
  exact ((ideals r).filter (admitted q)).sum w

private noncomputable def natAns {p : ℕ} (r : Fin p → Fin p → Prop) (m : Mask p → ℕ) (q : Probe p) : ℕ := by
  classical
  exact ((ideals r).filter (admitted q)).sum m

private noncomputable def weighted {p : ℕ} (r : Fin p → Fin p → Prop) (v w : Mask p → ℤ) : ℤ :=
  (ideals r).sum (fun X => v X * w X)

private noncomputable def coef {p : ℕ} (r : Fin p → Fin p → Prop) (v : Mask p → ℤ) (A : Mask p) : ℤ :=
  (tops r A).powerset.sum (fun T => (-1 : ℤ)^T.card * v (A\T))

private noncomputable def topWeight {p : ℕ} (r : Fin p → Fin p → Prop) (w : Mask p → ℤ) (A : Mask p) : ℤ :=
  ((ideals r).filter (fun X => A ⊆ X)).sum w

private noncomputable def spike {p : ℕ} (r : Fin p → Fin p → Prop) (A X : Mask p) : ℤ :=
  if X ⊆ A ∧ A\X ⊆ tops r A then (-1 : ℤ)^(A\X).card else 0

private theorem under_top {p : ℕ} {r : Fin p → Fin p → Prop}
    (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k)
    {A : Mask p} {x : Fin p} (hx : x ∈ A) :
    ∃ y ∈ tops r A, x=y ∨ r x y := by
  classical
  let U := A.filter (fun y => x=y ∨ r x y)
  have hU : U.Nonempty := ⟨x,mem_filter.mpr ⟨hx,Or.inl rfl⟩⟩
  obtain ⟨y,hy⟩ := bottoms_live (r:=fun a b => r b a) hr
    (fun a b c h1 h2 => ht c b a h2 h1) (X:=U) (B:=∅) (empty_subset _) hU.ne_empty.symm
  obtain ⟨hy,hmax⟩ := bottoms_mem.mp hy
  have hyU : y∈U := (mem_sdiff.mp hy).1
  obtain ⟨hyA,hyC⟩ := mem_filter.mp hyU
  refine ⟨y,tops_mem.mpr ⟨hyA,fun z hz e => ?_⟩,hyC⟩
  have hzU : z∈U := mem_filter.mpr ⟨hz,Or.inr (hyC.elim (fun h => h.symm ▸ e) (fun h => ht _ _ _ h e))⟩
  exact hmax z (mem_sdiff.mpr ⟨hzU,notMem_empty _⟩) e

private theorem tops_cover {p : ℕ} {r : Fin p → Fin p → Prop}
    (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k)
    {A X : Mask p} (hX : Ideal r X) :
    tops r A ⊆ X ↔ A ⊆ X := by
  constructor
  · intro h x hx
    obtain ⟨y,hy,he⟩ := under_top hr ht hx
    exact he.elim (fun h' => h'.symm ▸ h hy) (fun rel => hX x y rel (h hy))
  · exact fun h _ hx => h (tops_mem.mp hx).1

private theorem tops_inj {p : ℕ} {r : Fin p → Fin p → Prop}
    (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k)
    {A X : Mask p} (hA : A ∈ ideals r) (hX : X ∈ ideals r) (he : tops r A=tops r X) :
    A=X := by
  have ha : Ideal r A := ideal_mem.mp hA
  have hx : Ideal r X := ideal_mem.mp hX
  apply Subset.antisymm ((tops_cover hr ht hx).mp (he.symm ▸ (tops_sub (r:=r) (X:=X))))
  exact (tops_cover hr ht ha).mp (he ▸ (tops_sub (r:=r) (X:=A)))

private theorem basic_in_bank {p t : ℕ} (r : Fin p → Fin p → Prop) :
    basicSet r t ⊆ allProbes p t := by
  intro q hq
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hq
  exact probes_mem.mpr ⟨disjoint_empty_right _,by simpa [basicProbe] using (small_mem.mp hA).2⟩

private theorem basic_card {p t : ℕ} {r : Fin p → Fin p → Prop}
    (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k) :
    (basicSet r t).card = (smallIdeals r t).card := by
  unfold basicSet
  apply card_image_of_injOn
  intro A hA B hB e
  exact tops_inj hr ht (small_mem.mp hA).1 (small_mem.mp hB).1 (congrArg Prod.fst e)

private theorem basic_value {p : ℕ} {r : Fin p → Fin p → Prop}
    (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k)
    (A : Mask p) (w : Mask p → ℤ) :
    intAns r w (basicProbe r A) = topWeight r w A := by
  classical
  unfold intAns topWeight
  have he :
      (ideals r).filter (admitted (basicProbe r A)) = (ideals r).filter (fun X => A ⊆ X) := by
    ext X
    have m : X ∈ (ideals r).filter (admitted (basicProbe r A)) ↔
        X∈ideals r ∧ admitted (basicProbe r A) X :=
      @Finset.mem_filter _ _ (fun x => Classical.propDecidable (admitted (basicProbe r A) x)) _ _
    rw [m,Finset.mem_filter]
    simp only [admitted,basicProbe,disjoint_empty_left,and_true]
    exact and_congr_right fun hX => tops_cover hr ht (ideal_mem.mp hX)
  rw [he]

private theorem sdiff_invol {p : ℕ} {X A : Mask p} (h : X⊆A) : A\(A\X)=X := by
  ext i
  simp only [mem_sdiff]
  constructor
  · rintro ⟨hi,h'⟩
    by_contra he
    exact h' ⟨hi,he⟩
  · intro hi
    exact ⟨h hi,fun h' => h'.2 hi⟩

private theorem spike_eval {p : ℕ} {r : Fin p → Fin p → Prop} {A : Mask p}
    (hA : A ∈ ideals r) (v : Mask p → ℤ) :
    weighted r v (spike r A) = coef r v A := by
  classical
  let K := (tops r A).powerset
  have hA' : Ideal r A := ideal_mem.mp hA
  have includeT {T : Mask p} (hT : T ∈ K) : T ⊆ A :=
    (mem_powerset.mp hT).trans tops_sub
  have iK : Set.InjOn (fun T : Mask p => A\T) K := by
    intro T hT U hU he
    have e := congrArg (fun X => A\X) he
    simpa only [sdiff_invol (includeT hT),sdiff_invol (includeT hU)] using e
  have he :
      ((ideals r).filter (fun X => X⊆A ∧ A\X ⊆ tops r A)) = K.image (fun T => A\T) := by
    ext X
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨_,hS,hT⟩
      exact ⟨A\X,mem_powerset.mpr hT,sdiff_invol hS⟩
    · rintro ⟨T,hT,rfl⟩
      exact ⟨ideal_mem.mpr (down_middle hA' (mem_powerset.mp hT)),
        sdiff_subset,by rw [sdiff_invol (includeT hT)]; exact mem_powerset.mp hT⟩
  unfold weighted coef spike
  simp only [mul_ite,mul_zero]
  rw [←sum_filter,he,sum_image iK]
  apply sum_congr rfl
  intro T hT
  rw [sdiff_invol (includeT hT),mul_comm]

private theorem canceled_powers {p : ℕ} (T : Mask p) :
    ∑ U ∈ T.powerset, (-1 : ℤ)^U.card = if T = ∅ then 1 else 0 := by
  classical
  by_cases h : T=∅
  · simp [h]
  · rw [if_neg h]
    exact Finset.sum_powerset_neg_one_pow_card_of_nonempty (Finset.nonempty_iff_ne_empty.mpr h)

private theorem spike_zeta {p : ℕ} {r : Fin p → Fin p → Prop}
    (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k)
    {A B : Mask p} (hA : A ∈ ideals r) (hB : B ∈ ideals r) :
    topWeight r (spike r A) B = if A=B then 1 else 0 := by
  classical
  let v (X : Mask p) : ℤ := if B⊆X then 1 else 0
  have hW : topWeight r (spike r A) B = weighted r v (spike r A) := by
    unfold topWeight weighted v
    simp only [ite_mul,one_mul,zero_mul,sum_filter]
  rw [hW,spike_eval hA]
  unfold coef v
  simp only [mul_ite,mul_one,mul_zero]
  rw [←sum_filter]
  by_cases hBA : B ⊆ A
  · have e : (tops r A).powerset.filter (fun T => B⊆A\T) = (tops r A\B).powerset := by
      ext T
      simp only [mem_filter,mem_powerset]
      constructor
      · rintro ⟨hT,hB'⟩ i hi
        exact mem_sdiff.mpr ⟨hT hi,fun hm => (mem_sdiff.mp (hB' hm)).2 hi⟩
      · intro hT
        exact ⟨hT.trans sdiff_subset,fun i hi => mem_sdiff.mpr ⟨hBA hi,fun h => (mem_sdiff.mp (hT h)).2 hi⟩⟩
    rw [e,canceled_powers]
    by_cases h : A=B
    · rw [if_pos h,if_pos (sdiff_eq_empty_iff_subset.mpr (h ▸ (tops_sub (r:=r) (X:=A))))]
    · have hn : tops r A\B ≠ ∅ := fun he => h
        (((tops_cover hr ht (ideal_mem.mp hB)).mp (sdiff_eq_empty_iff_subset.mp he)).antisymm hBA)
      simp [hn,h]
  · have h : ∀ T : Mask p, ¬B⊆A\T := fun T he => hBA (he.trans sdiff_subset)
    have hn : A≠B := fun he => hBA (he ▸ Subset.rfl)
    simp [h,hn]

private theorem zeta_injective {p : ℕ} {r : Fin p → Fin p → Prop} (w : Mask p → ℤ)
    (h : ∀ A ∈ ideals r, topWeight r w A = 0) : ∀ A ∈ ideals r, w A = 0 := by
  classical
  intro A hA
  by_contra hn
  let bad := (ideals r).filter (fun X => w X ≠ 0)
  have hbad : bad.Nonempty := ⟨A,mem_filter.mpr ⟨hA,hn⟩⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image bad Finset.card hbad
  have hBI := (mem_filter.mp hB).1
  have hBN := (mem_filter.mp hB).2
  have hz : topWeight r w B = w B := by
    unfold topWeight
    apply sum_eq_single B
    · intro X hX hXB
      by_contra hX'
      obtain ⟨hXI,hBX⟩ := mem_filter.mp hX
      have hlt : B.card < X.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBX,Ne.symm hXB⟩)
      exact (not_lt_of_ge (hmax X (mem_filter.mpr ⟨hXI,hX'⟩))) hlt
    · intro hf
      exact (hf (mem_filter.mpr ⟨hBI,Subset.rfl⟩)).elim
  exact hBN (hz.symm.trans (h _ hBI))

private theorem zeta_mix {p : ℕ} {α : Type} {r : Fin p → Fin p → Prop}
    (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k)
    (D : Finset α) (A : α → Mask p) (hA : ∀ i∈D, A i ∈ ideals r)
    (u : α → ℤ) (B : Mask p) (hB : B ∈ ideals r) :
    topWeight r (fun X => ∑ i∈D, u i*spike r (A i) X) B =
      ∑ i∈D, u i*(if A i=B then 1 else 0) := by
  classical
  calc
    _ = ∑ i∈D, u i*topWeight r (spike r (A i)) B := by
      simp only [topWeight,mul_sum]
      exact sum_comm
    _ = _ := sum_congr rfl fun i hi => congrArg (u i * ·) (spike_zeta hr ht (hA i hi) hB)

private theorem expand_weights {p : ℕ} {r : Fin p → Fin p → Prop}
    (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k)
    (w : Mask p → ℤ) : ∀ X∈ideals r,
    w X = ∑ A∈ideals r, topWeight r w A * spike r A X := by
  classical
  let V (X : Mask p) := ∑ A∈ideals r, topWeight r w A * spike r A X
  have e (B : Mask p) (hB : B ∈ ideals r) : topWeight r V B = topWeight r w B := by
    have h := zeta_mix hr ht (ideals r) id (fun i hi => hi) (topWeight r w) B hB
    simpa [V,mul_ite,hB] using h
  have zero (B : Mask p) (hB : B ∈ ideals r) : topWeight r (fun X => w X-V X) B = 0 := by
    have h := e B hB
    unfold topWeight at h ⊢
    rw [sum_sub_distrib,h,sub_self]
  exact fun X hX => sub_eq_zero.mp (zeta_injective _ zero X hX)

private theorem weighted_expansion {p : ℕ} {r : Fin p → Fin p → Prop}
    (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k)
    (v w : Mask p → ℤ) :
    weighted r v w = ∑ A∈ideals r, topWeight r w A*coef r v A := by
  classical
  calc
    _ = ∑ X∈ideals r, v X * (∑ A∈ideals r, topWeight r w A * spike r A X) := by
      unfold weighted
      exact sum_congr rfl fun X hX => congrArg (v X * ·) (expand_weights hr ht w X hX)
    _ = ∑ A∈ideals r, topWeight r w A * weighted r v (spike r A) := by
      simp only [mul_sum,weighted]
      rw [sum_comm]
      exact sum_congr rfl fun A _ => sum_congr rfl fun X _ => by ring
    _ = _ := sum_congr rfl fun A hA => congrArg (topWeight r w A * ·) (spike_eval hA v)

private noncomputable def signal {p : ℕ} (q : Probe p) (X : Mask p) : ℤ := by
  classical
  exact if admitted q X then 1 else 0

private theorem intAns_signal {p : ℕ} (r : Fin p → Fin p → Prop) (w : Mask p → ℤ) (q : Probe p) :
    intAns r w q = weighted r (signal q) w := by
  simp only [intAns,weighted,signal,ite_mul,one_mul,zero_mul,sum_filter]

private theorem unpinned_coef {p t : ℕ} {r : Fin p → Fin p → Prop} {A : Mask p} {q : Probe p}
    (hQ : q ∈ allProbes p t) (hA : t < (tops r A).card) : coef r (signal q) A = 0 := by
  classical
  have hn : ¬ tops r A ⊆ q.1∪q.2 := fun h =>
    (not_le_of_gt hA) ((card_le_card h).trans (probes_mem.mp hQ).2)
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hn
  have inP : j ∉ q.1 := fun h => hj' (mem_union_left _ h)
  have inN : j ∉ q.2 := fun h => hj' (mem_union_right _ h)
  have keep (T : Mask p) : admitted q (A\insert j T) ↔ admitted q (A\T) := by
    have atPin {i : Fin p} (hi : i ≠ j) : i ∈ A\insert j T ↔ i∈A\T := by simp [hi]
    unfold admitted
    apply and_congr
    · exact ⟨fun h _ hi => (atPin (fun e => inP (e ▸ hi))).mp (h hi),
        fun h _ hi => (atPin (fun e => inP (e ▸ hi))).mpr (h hi)⟩
    · rw [Finset.disjoint_left,Finset.disjoint_left]
      exact ⟨fun h i hi h' => h hi ((atPin (fun e => inN (e ▸ hi))).mpr h'),
        fun h i hi h' => h hi ((atPin (fun e => inN (e ▸ hi))).mp h')⟩
  unfold coef
  rw [←insert_erase hj,sum_powerset_insert (notMem_erase j _),←sum_add_distrib]
  apply sum_eq_zero
  intro U hU
  have hJ : j ∉ U := fun h => notMem_erase j _ (mem_powerset.mp hU h)
  rw [card_insert_of_notMem hJ,pow_succ]
  unfold signal
  by_cases h : admitted q (A\U)
  · simp only [if_pos h,if_pos ((keep U).mpr h),mul_one]
    ring
  · simp only [if_neg h,if_neg (fun h' => h ((keep U).mp h')),mul_zero,add_zero]

private theorem answers_from_basic {p t : ℕ} {r : Fin p → Fin p → Prop}
    (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k)
    (w : Mask p → ℤ) (h : ∀ q∈basicSet r t, intAns r w q = 0) :
    ∀ q∈allProbes p t, intAns r w q = 0 := by
  intro q hq
  rw [intAns_signal,weighted_expansion hr ht]
  apply sum_eq_zero
  intro A hA
  by_cases hs : (tops r A).card ≤ t
  · have he : topWeight r w A = 0 := (basic_value hr ht A w).symm.trans
      (h _ (mem_image.mpr ⟨A,small_mem.mpr ⟨hA,hs⟩,rfl⟩))
    rw [he,zero_mul]
  · rw [unpinned_coef hq (lt_of_not_ge hs),mul_zero]

private theorem score_from_bank {p t : ℕ} {r : Fin p → Fin p → Prop}
    (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k)
    (v w : Mask p → ℤ) (hv : ∀ A∈ideals r, t < (tops r A).card → coef r v A = 0)
    (hw : ∀ q∈allProbes p t, intAns r w q = 0) :
    weighted r v w = 0 := by
  rw [weighted_expansion hr ht]
  apply sum_eq_zero
  intro A hA
  by_cases hs : (tops r A).card ≤ t
  · have he : topWeight r w A = 0 := (basic_value hr ht A w).symm.trans
      (hw _ (basic_in_bank r (mem_image.mpr ⟨A,small_mem.mpr ⟨hA,hs⟩,rfl⟩)))
    rw [he,zero_mul]
  · rw [hv A hA (lt_of_not_ge hs),mul_zero]

private theorem spike_kills_bank {p t : ℕ} {r : Fin p → Fin p → Prop} {A : Mask p}
    (hA : A∈ideals r) (h : t < (tops r A).card) :
    ∀ q∈allProbes p t, intAns r (spike r A) q = 0 := by
  intro q hq
  rw [intAns_signal,spike_eval hA,unpinned_coef hq h]

private theorem int_diff_nat {p : ℕ} (r : Fin p → Fin p → Prop)
    (m l : Mask p → ℕ) (w : Mask p → ℤ) (s : ℤ)
    (hw : ∀ X∈ideals r, (l X : ℤ)-(m X : ℤ) = s*w X) (q : Probe p) :
    (natAns r l q : ℤ)-(natAns r m q : ℤ) = s*intAns r w q := by
  classical
  simp only [natAns,intAns,Nat.cast_sum,←sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun X hX => hw X (mem_filter.mp hX).1

private theorem int_diff_score {p : ℕ} (r : Fin p → Fin p → Prop)
    (m l : Mask p → ℕ) (v w : Mask p → ℤ) (s : ℤ)
    (hw : ∀ X∈ideals r, (l X : ℤ)-(m X : ℤ) = s*w X) :
    weighted r v (fun X => l X) - weighted r v (fun X => m X) = s*weighted r v w := by
  simp only [weighted,←sum_sub_distrib,mul_sum,←mul_sub]
  exact sum_congr rfl fun X hX => by rw [hw X hX]; ring

private theorem changed_answer {p : ℕ} {r : Fin p → Fin p → Prop} {m l : Mask p → ℕ}
    {w : Mask p → ℤ} {s : ℕ} (hs : 0 < s)
    (hw : ∀ X∈ideals r, (l X : ℤ)-(m X : ℤ) = (s:ℤ)*w X) (q : Probe p) :
    natAns r m q = natAns r l q ↔ intAns r w q = 0 := by
  have e := int_diff_nat r m l w (s:ℤ) hw q
  have hn : (s:ℤ) ≠ 0 := by exact_mod_cast hs.ne'
  constructor
  · intro he
    rw [he,sub_self] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hn
  · intro he
    rw [he,mul_zero] at e
    exact_mod_cast (sub_eq_zero.mp e).symm

private theorem bounded_change {p M s : ℕ} {r : Fin p → Fin p → Prop}
    (w : Mask p → ℤ) (hw : ∀ X∈ideals r, (w X).natAbs ≤ M) :
    ∃ f : Mask p → ℕ, (∀ X∈ideals r, f X ≤ 2*M) ∧
      ∀ X∈ideals r, (model r (2*M) s f X : ℤ)-(model r (2*M) s (fun _ => M) X : ℤ) = (s:ℤ)*w X := by
  let f (X : Mask p) := ((M:ℤ)+w X).toNat
  have ex (X : Mask p) (hX : X∈ideals r) : (f X : ℤ) = (M:ℤ)+w X := by
    have hh := hw X hX
    have hl : -(w X) ≤ ((-w X).natAbs : ℤ) := Int.le_natAbs
    rw [Int.natAbs_neg] at hl
    exact Int.toNat_of_nonneg (by omega)
  refine ⟨f,fun X hX => ?_,fun X hX => ?_⟩
  · have he := ex X hX
    have hu : w X ≤ ((w X).natAbs : ℤ) := Int.le_natAbs
    have hw := hw X hX
    omega
  · rw [model,model,if_pos hX,if_pos hX]
    push_cast
    rw [ex X hX]
    ring

private theorem realize_change {p : ℕ} {r : Fin p → Fin p → Prop}
    (a : Fin p → ℕ) (ha : ∀ i, 0 < a i)
    (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k) (w : Mask p → ℤ) :
    ∃ (m l : Mask p → ℕ) (s : ℕ), HostOK a r m ∧ HostOK a r l ∧ 0<s ∧
      ∀ X∈ideals r, (l X : ℤ)-(m X : ℤ) = (s:ℤ)*w X := by
  classical
  let M := (ideals r).sup (fun X => (w X).natAbs)
  obtain ⟨s,hs,h⟩ := models_exist p a ha r hr ht (2*M)
  obtain ⟨f,hF,hC⟩ := bounded_change (M:=M) (s:=s) w
    (fun X hX => le_sup (f:=fun Y => (w Y).natAbs) hX)
  exact ⟨model r (2*M) s (fun _ => M),model r (2*M) s f,s,
    h _ (fun _ _ => by omega),h _ hF,hs,hC⟩

private theorem answer_kernel {p t : ℕ} {r : Fin p → Fin p → Prop}
    (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k)
    (Q : Finset (Probe p)) (hQ : Q.card < (smallIdeals r t).card) :
    ∃ w : Mask p → ℤ, (∀ q∈Q, intAns r w q = 0) ∧ ∃ q ∈ allProbes p t, intAns r w q ≠ 0 := by
  classical
  let I := ↥(smallIdeals r t)
  let expand (u : I → ℤ) (X : Mask p) := ∑ A : I, u A*spike r A.val X
  have small_in (i : I) : i.val ∈ ideals r := (small_mem.mp i.property).1
  let F : (I → ℤ) →ₗ[ℤ] (↥Q → ℤ) :=
    { toFun := fun u q => intAns r (expand u) q.val
      map_add' := fun u v => by
        funext q
        change intAns r (expand (u+v)) q.val = intAns r (expand u) q.val + intAns r (expand v) q.val
        simp only [intAns,expand,Pi.add_apply,add_mul,sum_add_distrib]
      map_smul' := fun c u => by
        funext q
        change intAns r (expand (c • u)) q.val = c * intAns r (expand u) q.val
        simp only [intAns,expand,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc,RingHom.id_apply] }
  have notinj : ¬Function.Injective F := by
    intro h
    have bound := LinearMap.finrank_le_finrank_of_injective h
    have sz : (smallIdeals r t).card ≤ Q.card := by
      simpa only [Module.finrank_pi,Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
        smul_eq_mul,mul_one,I] using bound
    omega
  obtain ⟨a,b,e,ne⟩ := Function.not_injective_iff.mp notinj
  let u := a-b
  have hu : F u = 0 := by rw [show u=a-b from rfl,map_sub,e,sub_self]
  have hn : u ≠ 0 := sub_ne_zero.mpr ne
  refine ⟨expand u,fun q hq => congrFun hu ⟨q,hq⟩,?_⟩
  obtain ⟨A,hA⟩ : ∃ A : I, u A ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  have zeta : topWeight r (expand u) A.val = u A := by
    have h := zeta_mix hr ht (univ : Finset I) Subtype.val (fun A _ => small_in A) u A.val (small_in A)
    simpa [expand,Subtype.val_injective.eq_iff,mul_ite] using h
  refine ⟨basicProbe r A.val,basic_in_bank r (mem_image.mpr ⟨A.val,A.property,rfl⟩),?_⟩
  rw [basic_value hr ht,zeta]
  exact hA

private def agreesOn {p : ℕ} (r : Fin p → Fin p → Prop) (Q : Finset (Probe p)) (m l : Mask p → ℕ) :=
  ∀ q∈Q, natAns r m q = natAns r l q

private theorem uniform_adversary {p t : ℕ} {r : Fin p → Fin p → Prop}
    (a : Fin p → ℕ) (ha : ∀ i, 0 < a i)
    (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k) :
    ∃ m, HostOK a r m ∧ ∀ Q ⊆ allProbes p t, Q.card < (smallIdeals r t).card →
    ∃ l, HostOK a r l ∧ agreesOn r Q m l ∧ ¬ agreesOn r (allProbes p t) m l := by
  classical
  let deficient := (univ : Finset (Finset (Probe p))).filter
    (fun Q => Q ⊆ allProbes p t ∧ Q.card < (smallIdeals r t).card)
  have choices (Q : ↥deficient) := answer_kernel hr ht Q.val (mem_filter.mp Q.property).2.2
  let W (Q : ↥deficient) := (choices Q).choose
  let M := (univ : Finset ↥deficient).sup (fun Q => (ideals r).sup (fun X => (W Q X).natAbs))
  obtain ⟨s,hS,hHost⟩ := models_exist p a ha r hr ht (2*M)
  let m := model r (2*M) s (fun _ => M)
  refine ⟨m,hHost _ (fun _ _ => by omega),fun Q hQ hSz => ?_⟩
  let q : ↥deficient := ⟨Q,mem_filter.mpr ⟨mem_univ _,hQ,hSz⟩⟩
  obtain ⟨f,hf,he⟩ := bounded_change (M:=M) (s:=s) (W q)
    (fun X hX => (le_sup (f:=fun Y => (W q Y).natAbs) hX).trans
      (le_sup (f:=fun q => (ideals r).sup (fun Y => (W q Y).natAbs)) (mem_univ q)))
  have spec := (choices q).choose_spec
  refine ⟨model r (2*M) s f,hHost _ hf,fun i hi => (changed_answer hS he i).mpr (spec.1 i hi),?_⟩
  intro h
  obtain ⟨j,hj,hn⟩ := spec.2
  exact hn ((changed_answer hS he j).mp (h j hj))

private theorem core {p t : ℕ} {r : Fin p → Fin p → Prop}
    (a : Fin p → ℕ) (ha : ∀ i, 0 < a i)
    (hr : ∀ i, ¬r i i) (ht : ∀ i j k, r i j → r j k → r i k) :
    (∀ v : Mask p → ℤ,
      (∀ m l, HostOK a r m → HostOK a r l → agreesOn r (allProbes p t) m l →
        weighted r v (fun X => m X) = weighted r v (fun X => l X)) ↔
        ∀ A ∈ ideals r, t < (tops r A).card → coef r v A = 0) ∧
    (basicSet r t ⊆ allProbes p t ∧ (basicSet r t).card = (smallIdeals r t).card ∧
      ∀ m l, HostOK a r m → HostOK a r l →
        agreesOn r (basicSet r t) m l → agreesOn r (allProbes p t) m l) ∧
    (∃ m, HostOK a r m ∧ ∀ Q ⊆ allProbes p t, Q.card < (smallIdeals r t).card →
        ∃ l, HostOK a r l ∧ agreesOn r Q m l ∧ ¬ agreesOn r (allProbes p t) m l) ∧
    ((∀ m l, HostOK a r m → HostOK a r l → agreesOn r (allProbes p t) m l → m=l) ↔
      ∀ A ∈ ideals r, (tops r A).card ≤ t) := by
  classical
  have diff (m l : Mask p → ℕ) (X : Mask p) (_ : X∈ideals r) :
      (l X : ℤ)-(m X : ℤ) = (↑(1:ℕ):ℤ)*((l X : ℤ)-(m X : ℤ)) := by simp
  refine ⟨fun v => ⟨?_,?_⟩,⟨basic_in_bank r,basic_card hr ht,?_⟩,
    uniform_adversary a ha hr ht,⟨?_,?_⟩⟩
  · intro hypothesis A hA ht'
    obtain ⟨m,l,s,hm,hl,hs,hw⟩ := realize_change a ha hr ht (spike r A)
    have ag : agreesOn r (allProbes p t) m l :=
      fun q hq => (changed_answer hs hw q).mpr (spike_kills_bank hA ht' q hq)
    have eq := int_diff_score r m l v (spike r A) (s:ℤ) hw
    rw [hypothesis m l hm hl ag,sub_self,spike_eval hA] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (by exact_mod_cast hs.ne')
  · intro hc m l _ _ ag
    let W (X : Mask p) : ℤ := (l X : ℤ)-(m X : ℤ)
    have hW : ∀ q∈allProbes p t, intAns r W q = 0 :=
      fun q hq => (changed_answer (by decide : 0 < (1:ℕ)) (diff m l) q).mp (ag q hq)
    have h := int_diff_score r m l v W (1:ℤ) (fun X _ => by simp [W])
    rw [score_from_bank hr ht v W hc hW,mul_zero] at h
    exact (sub_eq_zero.mp h).symm
  · intro m l _ _ hag
    have hq (q : Probe p) := changed_answer (by decide : 0 < (1:ℕ)) (diff m l) q
    exact fun q hm => (hq q).mpr
      (answers_from_basic hr ht _ (fun j hj => (hq j).mp (hag j hj)) q hm)
  · intro recover A hA
    by_contra! hA'
    obtain ⟨m,l,s,hm,hl,hs,hw⟩ := realize_change a ha hr ht (spike r A)
    have ag : agreesOn r (allProbes p t) m l :=
      fun q hq => (changed_answer hs hw q).mpr (spike_kills_bank hA hA' q hq)
    have h := hw A hA
    rw [recover m l hm hl ag,sub_self] at h
    have he : spike r A A=1 := by simp [spike]
    rw [he,mul_one] at h
    exact hs.ne' (by exact_mod_cast h.symm)
  · intro all m l hm hl ag
    let W (X : Mask p) : ℤ := (l X : ℤ)-(m X : ℤ)
    have zero (A : Mask p) (hA : A ∈ ideals r) : topWeight r W A=0 := by
      rw [←basic_value hr ht A]
      exact (changed_answer (by decide : 0 < (1:ℕ)) (diff m l) (basicProbe r A)).mp
        (ag _ (basic_in_bank r (mem_image.mpr ⟨A,small_mem.mpr ⟨hA,all A hA⟩,rfl⟩)))
    funext X
    by_cases hX : X∈ideals r
    · exact_mod_cast (sub_eq_zero.mp (zeta_injective W zero X hX)).symm
    · have hM : m X=0 := Nat.eq_zero_of_not_pos (fun h => hX ((hm.1 X).mp h))
      have hL : l X=0 := Nat.eq_zero_of_not_pos (fun h => hX ((hl.1 X).mp h))
      rw [hM,hL]

end PEqualNP.Outside.L_lib_1763_aux

theorem PEqualNP.Outside.L_lib_1763 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p : Nat) (a : Fin p → Nat), (∀ i, 0 < a i) →
let V := Fin p
  let Mask := Finset V
  ∀ r : V → V → Prop, (∀ i, ¬ r i i) →
(∀ i j k, r i j → r j k → r i k) →
let ideal := fun (X : Mask) => ∀ i j : V, r i j → j ∈ X → i ∈ X
  let J := Finset.univ.filter ideal
  ∀ t : Nat,
let maxs := fun (A : Mask) => A.filter (fun i => ∀ j ∈ A, ¬ r i j)
  let small := J.filter (fun A => (maxs A).card ≤ t)
  let Probe := Mask × Mask
  let bank := Finset.univ.filter (fun q : Probe => Disjoint q.1 q.2 ∧ (q.1 ∪ q.2).card ≤ t)
  let basic := small.image (fun A => (maxs A, (∅ : Mask)))
  let host := fun (m : Mask → Nat) =>
  (∀ X, 0 < m X ↔ X ∈ J) ∧
  ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : V → Fin n)
    (w : Fin n → Nat) (S : Finset (Fin n)),
    Function.Injective s ∧ (∀ i, w (s i) = a i ∧ s i ∈ S) ∧
    (∀ e ∈ G, e.1 < e.2 ∧ (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    ∀ X : Mask,
      let hit := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      (Finset.univ.filter (fun C : Finset (Fin n) =>
        hit C ∧ Finset.univ.filter (fun i => s i ∉ C) = X ∧
        ∀ T, hit T → C.sum w ≤ T.sum w)).card = m X
  let ans := fun (m : Mask → Nat) (q : Probe) =>
  (J.filter (fun X => q.1 ⊆ X ∧ Disjoint q.2 X)).sum m
  let agrees := fun (Q : Finset Probe) (m l : Mask → Nat) => ∀ q ∈ Q, ans m q = ans l q
  let score := fun (v : Mask → Int) (m : Mask → Nat) => J.sum (fun X => v X * (m X : Int))
  let coeff := fun (v : Mask → Int) (A : Mask) =>
  (maxs A).powerset.sum (fun T => (-1 : Int)^T.card * v (A \ T))
  (∀ v : Mask → Int,
  (∀ m l, host m → host l → agrees bank m l → score v m = score v l) ↔
    ∀ A ∈ J, t < (maxs A).card → coeff v A = 0) ∧
(basic ⊆ bank ∧ basic.card = small.card ∧
  ∀ m l, host m → host l → agrees basic m l → agrees bank m l) ∧
(∃ m, host m ∧ ∀ Q ⊆ bank, Q.card < small.card →
  ∃ l, host l ∧ agrees Q m l ∧ ¬ agrees bank m l) ∧
((∀ m l, host m → host l → agrees bank m l → m = l) ↔
  ∀ A ∈ J, (maxs A).card ≤ t) := by
  intro p a ha V Mask r hr ht ideal J t maxs small Probe bank basic host ans agrees score coeff
  have hJ : J = PEqualNP.Outside.L_lib_1763_aux.ideals r := by
    ext X
    simp only [J,ideal,PEqualNP.Outside.L_lib_1763_aux.ideals,
      PEqualNP.Outside.L_lib_1763_aux.Ideal,Finset.mem_filter,Finset.mem_univ,true_and]
  have hMax (X : Mask) : maxs X = PEqualNP.Outside.L_lib_1763_aux.tops r X := by
    ext i
    simp only [maxs,PEqualNP.Outside.L_lib_1763_aux.tops,Finset.mem_filter]
  have hSmall : small = PEqualNP.Outside.L_lib_1763_aux.smallIdeals r t := by
    ext X
    simp only [small,Finset.mem_filter,hMax,hJ]
    exact (PEqualNP.Outside.L_lib_1763_aux.small_mem (t:=t) (r:=r) (A:=X)).symm
  have hBank : bank = PEqualNP.Outside.L_lib_1763_aux.allProbes p t := by
    ext q
    simp only [bank,Finset.mem_filter,Finset.mem_univ,true_and]
    have h := PEqualNP.Outside.L_lib_1763_aux.probes_mem (t:=t) (q:=q)
    have eq := congrArg Finset.card (PEqualNP.Outside.L_lib_1763_aux.public_union (p:=p) q.1 q.2)
    exact ⟨fun ⟨hd,hb⟩ => h.mpr ⟨hd,eq ▸ hb⟩,
      fun hb => ⟨(h.mp hb).1,eq.symm ▸ (h.mp hb).2⟩⟩
  have hBasic : basic = PEqualNP.Outside.L_lib_1763_aux.basicSet r t := by
    ext q
    simp only [basic,Finset.mem_image,hSmall,hMax,PEqualNP.Outside.L_lib_1763_aux.basicSet,
      PEqualNP.Outside.L_lib_1763_aux.basicProbe] <;> rfl
  have hAns (m : Mask → Nat) (q : Probe) : ans m q = PEqualNP.Outside.L_lib_1763_aux.natAns r m q := by
    classical
    dsimp only [ans,PEqualNP.Outside.L_lib_1763_aux.natAns]
    have hF :
        (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
         J.filter (fun X => q.1 ⊆ X ∧ Disjoint q.2 X)) =
        (PEqualNP.Outside.L_lib_1763_aux.ideals r).filter (PEqualNP.Outside.L_lib_1763_aux.admitted q) := by
      ext X
      simp only [Finset.mem_filter,hJ,PEqualNP.Outside.L_lib_1763_aux.admitted]
    rw [hF]
  have hAgrees (Q : Finset Probe) (m l : Mask → Nat) :
      agrees Q m l ↔ PEqualNP.Outside.L_lib_1763_aux.agreesOn r Q m l := by
    simp only [agrees,PEqualNP.Outside.L_lib_1763_aux.agreesOn,hAns] <;> rfl
  have hScore (v : Mask → Int) (m : Mask → Nat) :
      score v m = PEqualNP.Outside.L_lib_1763_aux.weighted r v (fun X => m X) := by
    simp only [score,PEqualNP.Outside.L_lib_1763_aux.weighted,hJ] <;> rfl
  have hCoeff (v : Mask → Int) (A : Mask) :
      coeff v A = PEqualNP.Outside.L_lib_1763_aux.coef r v A := by
    simp only [coeff,PEqualNP.Outside.L_lib_1763_aux.coef,hMax]
    apply Finset.sum_congr rfl
    intro T _
    exact congrArg (fun X : Mask => (-1 : Int)^T.card * v X)
      (PEqualNP.Outside.L_lib_1763_aux.public_sdiff (p:=p) A T)
  have hHost (m : Mask → Nat) : host m ↔ PEqualNP.Outside.L_lib_1763_aux.HostOK a r m := by
    dsimp only [host,PEqualNP.Outside.L_lib_1763_aux.HostOK]
    rw [hJ]
    have proj {n : Nat} (s : V → Fin n) (C : Finset (Fin n)) :
        (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
         Finset.univ.filter (fun i : V => s i ∉ C)) =
        PEqualNP.Outside.L_lib_1763_aux.Profile s C := by
      ext i
      simp only [PEqualNP.Outside.L_lib_1763_aux.Profile,Finset.mem_filter]
    constructor
    · rintro ⟨hs,n,G,s,w,S,hI,hW,hG,hC⟩
      refine ⟨hs,n,G,s,w,S,hI,hW,hG,fun X => ?_⟩
      have H := hC X
      rw [PEqualNP.Outside.L_lib_1763_aux.card_filter_any] at H
      simpa only [proj,PEqualNP.Outside.L_lib_1763_aux.Hit] using H
    · rintro ⟨hs,n,G,s,w,S,hI,hW,hG,hC⟩
      refine ⟨hs,n,G,s,w,S,hI,hW,hG,fun X => ?_⟩
      rw [PEqualNP.Outside.L_lib_1763_aux.card_filter_any]
      simpa only [proj,PEqualNP.Outside.L_lib_1763_aux.Hit] using hC X
  simp only [hJ,hMax,hSmall,hBasic,hBank,hHost,hAgrees,hScore,hCoeff]
  exact PEqualNP.Outside.L_lib_1763_aux.core a ha hr ht
