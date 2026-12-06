import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1834

lemma pow_succ_bound (q : ℕ) : ∀ k : ℕ, 2 ≤ k → Nat.choose k 2 + k - 1 ≤ q →
    (q + 1) ^ k ≤ q ^ k + k * q ^ (k - 1) + (Nat.choose k 2 + k - 1) * q ^ (k - 2) := by
  intro k hk hq
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, pow_one, Nat.reduceSub]
    nlinarith
  | succ k hk ih =>
    have hch : Nat.choose (k + 1) 2 = Nat.choose k 2 + k := by
      have h : Nat.choose (k + 1) 2 = Nat.choose k 1 + Nat.choose k 2 := Nat.choose_succ_succ k 1
      rw [Nat.choose_one_right] at h
      omega
    have hq' : Nat.choose k 2 + k - 1 ≤ q := by omega
    have hih := ih hq'
    have hstep : (q + 1) ^ (k + 1) = (q + 1) ^ k * (q + 1) := pow_succ (q + 1) k
    have h1 : k - 1 + 1 = k := by omega
    have h2 : k - 2 + 1 = k - 1 := by omega
    have h3 : k + 1 - 1 = k := by omega
    have h4 : k + 1 - 2 = k - 1 := by omega
    rw [h3, h4, hstep]
    have hmul : (q + 1) ^ k * (q + 1) ≤
        (q ^ k + k * q ^ (k - 1) + (Nat.choose k 2 + k - 1) * q ^ (k - 2)) * (q + 1) :=
      Nat.mul_le_mul_right (q + 1) hih
    have hpow1 : q ^ (k - 1) * q = q ^ k := by rw [← pow_succ, h1]
    have hpow2 : q ^ (k - 2) * q = q ^ (k - 1) := by rw [← pow_succ, h2]
    have hlast : (Nat.choose k 2 + k - 1) * q ^ (k - 2) ≤ q ^ (k - 1) := by
      calc (Nat.choose k 2 + k - 1) * q ^ (k - 2)
          ≤ q * q ^ (k - 2) := Nat.mul_le_mul_right _ hq'
        _ = q ^ (k - 2) * q := mul_comm _ _
        _ = q ^ (k - 1) := hpow2
    have hB : Nat.choose (k + 1) 2 + (k + 1) - 1 = (Nat.choose k 2 + k - 1) + k + 1 := by omega
    rw [hB]
    have hexp : (q ^ k + k * q ^ (k - 1) + (Nat.choose k 2 + k - 1) * q ^ (k - 2)) * (q + 1) =
        q ^ (k + 1) + (k + 1) * q ^ k + (k + (Nat.choose k 2 + k - 1)) * q ^ (k - 1) +
        (Nat.choose k 2 + k - 1) * q ^ (k - 2) := by
      have hp : q ^ k * q = q ^ (k + 1) := (pow_succ q k).symm
      calc (q ^ k + k * q ^ (k - 1) + (Nat.choose k 2 + k - 1) * q ^ (k - 2)) * (q + 1)
          = q ^ k * q + q ^ k + k * (q ^ (k - 1) * q) + k * q ^ (k - 1) +
            (Nat.choose k 2 + k - 1) * (q ^ (k - 2) * q) + (Nat.choose k 2 + k - 1) * q ^ (k - 2) := by ring
        _ = q ^ (k + 1) + q ^ k + k * q ^ k + k * q ^ (k - 1) +
            (Nat.choose k 2 + k - 1) * q ^ (k - 1) + (Nat.choose k 2 + k - 1) * q ^ (k - 2) := by
            rw [hp, hpow1, hpow2]
        _ = q ^ (k + 1) + (k + 1) * q ^ k + (k + (Nat.choose k 2 + k - 1)) * q ^ (k - 1) +
            (Nat.choose k 2 + k - 1) * q ^ (k - 2) := by ring
    calc (q + 1) ^ k * (q + 1)
        ≤ q ^ (k + 1) + (k + 1) * q ^ k + (k + (Nat.choose k 2 + k - 1)) * q ^ (k - 1) +
          (Nat.choose k 2 + k - 1) * q ^ (k - 2) := by rw [← hexp]; exact hmul
      _ ≤ q ^ (k + 1) + (k + 1) * q ^ k + (k + (Nat.choose k 2 + k - 1)) * q ^ (k - 1) +
          q ^ (k - 1) := Nat.add_le_add_left hlast _
      _ = q ^ (k + 1) + (k + 1) * q ^ k + ((Nat.choose k 2 + k - 1) + k + 1) * q ^ (k - 1) := by ring

lemma error_lt_pow (q m : ℕ) (hq2 : 2 ≤ q) (hm : 1 ≤ m) (hq : Nat.choose m 2 + m ≤ q) :
    (q + 1) ^ m < q ^ m + (m + 1) * q ^ (m - 1) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · have hbound := pow_succ_bound q m hm2 (by omega)
    have hlt : Nat.choose m 2 + m - 1 < q := by omega
    have hpos : 0 < q ^ (m - 2) := pow_pos (by omega) _
    have hmul : (Nat.choose m 2 + m - 1) * q ^ (m - 2) < q * q ^ (m - 2) :=
      Nat.mul_lt_mul_of_pos_right hlt hpos
    have hpow : q * q ^ (m - 2) = q ^ (m - 1) := by
      rw [mul_comm, ← pow_succ]
      congr 1; omega
    rw [hpow] at hmul
    calc (q + 1) ^ m
        ≤ q ^ m + m * q ^ (m - 1) + (Nat.choose m 2 + m - 1) * q ^ (m - 2) := hbound
      _ < q ^ m + m * q ^ (m - 1) + q ^ (m - 1) := Nat.add_lt_add_left hmul _
      _ = q ^ m + (m + 1) * q ^ (m - 1) := by ring

lemma choose_mono_add {a b : ℕ} (h : a ≤ b) : Nat.choose a 2 + a ≤ Nat.choose b 2 + b :=
  Nat.add_le_add (Nat.choose_le_choose 2 h) h

def flip {p : ℕ} (u : Fin p) (X : Finset (Fin p)) : Finset (Fin p) :=
  if u ∈ X then X.erase u else insert u X

lemma flip_involutive {p : ℕ} (u : Fin p) (X : Finset (Fin p)) : flip u (flip u X) = X := by
  unfold flip
  by_cases hu : u ∈ X
  · simp [hu]
  · simp [hu]

lemma mem_flip_self {p : ℕ} (u : Fin p) (X : Finset (Fin p)) : u ∈ flip u X ↔ u ∉ X := by
  unfold flip
  by_cases hu : u ∈ X <;> simp [hu]

lemma mem_flip_ne {p : ℕ} {u v : Fin p} (hne : v ≠ u) (X : Finset (Fin p)) :
    v ∈ flip u X ↔ v ∈ X := by
  unfold flip
  by_cases hu : u ∈ X <;> simp [hu, hne]

lemma flip_mem_probe {p : ℕ} {u : Fin p} {A B X : Finset (Fin p)}
    (huA : u ∉ A) (huB : u ∉ B) (hAX : A ⊆ X) (hBX : Disjoint B X) :
    A ⊆ flip u X ∧ Disjoint B (flip u X) := by
  constructor
  · intro v hv
    have hne : v ≠ u := fun h => huA (h ▸ hv)
    exact (mem_flip_ne hne X).mpr (hAX hv)
  · rw [Finset.disjoint_left] at hBX ⊢
    intro v hvB hvF
    have hne : v ≠ u := fun h => huB (h ▸ hvB)
    exact hBX hvB ((mem_flip_ne hne X).mp hvF)

def edgeSpin {p : ℕ} (e : Fin p × Fin p) (X : Finset (Fin p)) : ℤ :=
  if (e.1 ∈ X ↔ e.2 ∈ X) then 1 else -1

lemma edgeSpin_flip_eq {p : ℕ} {u : Fin p} {e : Fin p × Fin p} (h12 : e.1 ≠ e.2)
    (X : Finset (Fin p)) :
    edgeSpin e (flip u X) = (if u = e.1 ∨ u = e.2 then -1 else 1) * edgeSpin e X := by
  unfold edgeSpin
  by_cases h1 : u = e.1
  · subst h1
    have hne : e.2 ≠ e.1 := h12.symm
    simp only [true_or, ↓reduceIte, mem_flip_self, mem_flip_ne hne]
    by_cases hA : e.1 ∈ X <;> by_cases hB : e.2 ∈ X <;> simp [hA, hB]
  · by_cases h2 : u = e.2
    · subst h2
      simp only [or_true, ↓reduceIte, mem_flip_self, mem_flip_ne h12]
      by_cases hA : e.1 ∈ X <;> by_cases hB : e.2 ∈ X <;> simp [hA, hB]
    · have hne1 : e.1 ≠ u := fun h => h1 h.symm
      have hne2 : e.2 ≠ u := fun h => h2 h.symm
      simp [h1, h2, mem_flip_ne hne1, mem_flip_ne hne2]

lemma card_filter_subset {p : ℕ} (A : Finset (Fin p)) :
    (Finset.univ.filter (fun X : Finset (Fin p) => A ⊆ X)).card = 2 ^ (p - A.card) := by
  have hbij : (Finset.univ.filter (fun X : Finset (Fin p) => A ⊆ X)).card =
      (Finset.powerset Aᶜ).card := by
    refine Finset.card_bij (fun X _ => X \ A) ?_ ?_ ?_
    · intro X hX
      simp only [Finset.mem_powerset, Finset.subset_compl_iff_disjoint_right]
      exact Finset.sdiff_disjoint
    · intro X₁ hX₁ X₂ hX₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX₁ hX₂
      rw [← Finset.union_sdiff_of_subset hX₁, ← Finset.union_sdiff_of_subset hX₂, heq]
    · intro Y hY
      simp only [Finset.mem_powerset, Finset.subset_compl_iff_disjoint_right] at hY
      refine ⟨A ∪ Y, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.subset_union_left
      · exact Finset.union_sdiff_cancel_left hY.symm
  rw [hbij, Finset.card_powerset, Finset.card_compl, Fintype.card_fin]

def vdeg {p : ℕ} (S : Finset (Fin p × Fin p)) (u : Fin p) : ℕ :=
  (S.filter (fun e => u = e.1 ∨ u = e.2)).card

lemma prod_edgeSpin_flip {p : ℕ} (S : Finset (Fin p × Fin p))
    (hS : ∀ e ∈ S, e.1 ≠ e.2) (u : Fin p) (X : Finset (Fin p)) :
    S.prod (fun e => edgeSpin e (flip u X)) = (-1 : ℤ) ^ (vdeg S u) * S.prod (fun e => edgeSpin e X) := by
  have hcongr : S.prod (fun e => edgeSpin e (flip u X)) =
      S.prod (fun e => (if u = e.1 ∨ u = e.2 then (-1 : ℤ) else 1) * edgeSpin e X) :=
    Finset.prod_congr rfl fun e he => edgeSpin_flip_eq (hS e he) X
  rw [hcongr, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

lemma sum_prod_edgeSpin_zero_of_odd {p : ℕ} (A : Finset (Fin p)) (S : Finset (Fin p × Fin p))
    (hS : ∀ e ∈ S, e.1 ≠ e.2) (u : Fin p) (hu : u ∉ A) (hodd : Odd (vdeg S u)) :
    (Finset.univ.filter (fun X : Finset (Fin p) => A ⊆ X)).sum
      (fun X => S.prod (fun e => edgeSpin e X)) = 0 := by
  let Dom := Finset.univ.filter (fun X : Finset (Fin p) => A ⊆ X)
  have hneg : Dom.sum (fun X => S.prod (fun e => edgeSpin e X)) =
      -(Dom.sum (fun X => S.prod (fun e => edgeSpin e X))) := by
    have hbij : Dom.sum (fun X => S.prod (fun e => edgeSpin e X)) =
        Dom.sum (fun X => S.prod (fun e => edgeSpin e (flip u X))) := by
      refine (Finset.sum_bij (fun X _ => flip u X) ?_ ?_ ?_ ?_).symm
      · intro X hX
        simp only [Dom, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
        exact (flip_mem_probe hu (Finset.notMem_empty u) hX (Finset.disjoint_empty_left X)).1
      · intro X₁ _ X₂ _ heq
        have h := congrArg (flip u) heq
        simpa [flip_involutive] using h
      · intro Y hY
        refine ⟨flip u Y, ?_, flip_involutive u Y⟩
        simp only [Dom, Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
        exact (flip_mem_probe hu (Finset.notMem_empty u) hY (Finset.disjoint_empty_left Y)).1
      · intro X _; rfl
    have hpow : (-1 : ℤ) ^ (vdeg S u) = -1 := Odd.neg_one_pow hodd
    calc Dom.sum (fun X => S.prod (fun e => edgeSpin e X))
        = Dom.sum (fun X => S.prod (fun e => edgeSpin e (flip u X))) := hbij
      _ = Dom.sum (fun X => -(S.prod (fun e => edgeSpin e X))) := by
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [prod_edgeSpin_flip S hS u, hpow, neg_one_mul]
      _ = -(Dom.sum (fun X => S.prod (fun e => edgeSpin e X))) := Finset.sum_neg_distrib _
  dsimp only [Dom] at hneg
  omega

lemma prod_edgeSpin_eq_one_of_even {p : ℕ} (A : Finset (Fin p)) (S : Finset (Fin p × Fin p))
    (hS : ∀ e ∈ S, e.1 ≠ e.2) (heven : ∀ u ∉ A, Even (vdeg S u)) :
    ∀ X : Finset (Fin p), A ⊆ X → S.prod (fun e => edgeSpin e X) = 1 := by
  intro X hAX
  have hstep : ∀ T : Finset (Fin p), Disjoint T A →
      S.prod (fun e => edgeSpin e (A ∪ T)) = S.prod (fun e => edgeSpin e A) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert u T huT ih =>
      intro hdisj
      have huA : u ∉ A := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self u T)
      have hdisjT : Disjoint T A := Finset.disjoint_of_subset_left (Finset.subset_insert u T) hdisj
      have huAT : u ∉ A ∪ T := by simp [huA, huT]
      have hfl : A ∪ insert u T = flip u (A ∪ T) := by
        unfold flip
        simp [huAT, Finset.union_insert]
      rw [hfl, prod_edgeSpin_flip S hS u, (heven u huA).neg_one_pow, one_mul, ih hdisjT]
  have hX : X = A ∪ (X \ A) := (Finset.union_sdiff_of_subset hAX).symm
  rw [hX, hstep (X \ A) Finset.sdiff_disjoint]

  have hprodA : S.prod (fun e => edgeSpin e A) =
      (Finset.univ.filter (fun u : Fin p => u ∉ A)).prod (fun u => (-1 : ℤ) ^ (vdeg S u)) := by

    have he1 : ∀ e ∈ S, edgeSpin e A =
        (Finset.univ.filter (fun u : Fin p => u ∉ A)).prod
          (fun u => if u = e.1 ∨ u = e.2 then (-1 : ℤ) else 1) := by
      intro e he
      have hne := hS e he
      unfold edgeSpin
      by_cases h1 : e.1 ∈ A <;> by_cases h2 : e.2 ∈ A
      · simp only [h1, h2, iff_self, ↓reduceIte]
        symm
        apply Finset.prod_eq_one
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have hu1 : u ≠ e.1 := fun h => hu (h ▸ h1)
        have hu2 : u ≠ e.2 := fun h => hu (h ▸ h2)
        simp [hu1, hu2]
      · simp only [h1, h2, iff_false, not_true_eq_false, ↓reduceIte]
        rw [Finset.prod_eq_single e.2]
        · simp
        · intro u hu hne2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hu1 : u ≠ e.1 := fun h => hu (h ▸ h1)
          simp [hu1, hne2]
        · intro hnot; simp [h2] at hnot
      · simp only [h1, h2, iff_true, ↓reduceIte]
        rw [Finset.prod_eq_single e.1]
        · simp
        · intro u hu hne1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hu2 : u ≠ e.2 := fun h => hu (h ▸ h2)
          simp [hne1, hu2]
        · intro hnot; simp [h1] at hnot
      · simp only [h1, h2, iff_self, ↓reduceIte]
        have hmem1 : e.1 ∈ Finset.univ.filter (fun u : Fin p => u ∉ A) := by simp [h1]
        have hmem2 : e.2 ∈ (Finset.univ.filter (fun u : Fin p => u ∉ A)).erase e.1 := by
          simp [h2, hne.symm]
        rw [← Finset.mul_prod_erase _ _ hmem1, ← Finset.mul_prod_erase _ _ hmem2]
        have hrest : ((Finset.univ.filter (fun u : Fin p => u ∉ A)).erase e.1 |>.erase e.2).prod
            (fun u => if u = e.1 ∨ u = e.2 then (-1 : ℤ) else 1) = 1 := by
          apply Finset.prod_eq_one
          intro u hu
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          simp [hu.1, hu.2.1]
        rw [hrest]
        simp
    rw [Finset.prod_congr rfl he1, Finset.prod_comm]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl
  rw [hprodA]
  apply Finset.prod_eq_one
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  exact (heven u hu).neg_one_pow

lemma ans_pos_bounds {p : ℕ} (M F : Finset (Fin p × Fin p)) (A : Finset (Fin p))
    (q : ℕ) (hq2 : 2 ≤ q) (hM : ∀ e ∈ M, e.1 < e.2)
    (hMq : Nat.choose M.card 2 + M.card ≤ q) (hFM : F ⊆ M) (hMpos : 1 ≤ M.card) :
    let k := (F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card
    let d := p - A.card
    let mass : Finset (Fin p) → ℕ := fun X =>
      q ^ (M.card - F.card) * F.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then q + 1 else q - 1)
    let ansVal := (Finset.univ.filter (fun X : Finset (Fin p) => A ⊆ X)).sum mass
    2 ^ d * q ^ (M.card - 1) * (q + k) ≤ ansVal ∧
    ansVal < 2 ^ d * q ^ (M.card - 1) * (q + k + 1) := by
  intro k d mass ansVal
  have hFne : ∀ e ∈ F, e.1 ≠ e.2 := fun e he => ne_of_lt (hM e (hFM he))
  have hFcard : F.card ≤ M.card := Finset.card_le_card hFM

  have hmass_int : ∀ X : Finset (Fin p), (mass X : ℤ) =
      (q : ℤ) ^ (M.card - F.card) * F.prod (fun e => (q : ℤ) + edgeSpin e X) := by
    intro X
    simp only [mass, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
    congr 1
    refine Finset.prod_congr rfl fun e _ => ?_
    unfold edgeSpin
    split_ifs <;> omega
  let Dom := Finset.univ.filter (fun X : Finset (Fin p) => A ⊆ X)
  have hDom_card : Dom.card = 2 ^ d := card_filter_subset A

  have hexpand : ∀ X : Finset (Fin p),
      F.prod (fun e => (q : ℤ) + edgeSpin e X) =
      F.powerset.sum (fun S => (q : ℤ) ^ (F.card - S.card) * S.prod (fun e => edgeSpin e X)) := by
    intro X
    have hcomm : F.prod (fun e => (q : ℤ) + edgeSpin e X) = F.prod (fun e => edgeSpin e X + (q : ℤ)) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS), mul_comm]
  have hans_int : (ansVal : ℤ) =
      F.powerset.sum (fun S =>
        (q : ℤ) ^ (M.card - S.card) * Dom.sum (fun X => S.prod (fun e => edgeSpin e X))) := by
    have h1 : (ansVal : ℤ) = Dom.sum (fun X => (mass X : ℤ)) := Nat.cast_sum Dom mass
    rw [h1]
    simp_rw [hmass_int, hexpand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSF : S ⊆ F := Finset.mem_powerset.mp hS
    have hScard : S.card ≤ F.card := Finset.card_le_card hSF
    have hpow : (q : ℤ) ^ (M.card - F.card) * (q : ℤ) ^ (F.card - S.card) = (q : ℤ) ^ (M.card - S.card) := by
      rw [← pow_add]
      congr 1; omega
    simp_rw [← mul_assoc, hpow]

  let term : Finset (Fin p × Fin p) → ℤ := fun S =>
    (q : ℤ) ^ (M.card - S.card) * Dom.sum (fun X => S.prod (fun e => edgeSpin e X))
  have hterm_nonneg : ∀ S ∈ F.powerset, 0 ≤ term S := by
    intro S hS
    have hSne : ∀ e ∈ S, e.1 ≠ e.2 := fun e he => hFne e (Finset.mem_powerset.mp hS he)
    by_cases hev : ∀ u ∉ A, Even (vdeg S u)
    · have hsum : Dom.sum (fun X => S.prod (fun e => edgeSpin e X)) = (2 ^ d : ℤ) := by
        have hc : Dom.sum (fun X => S.prod (fun e => edgeSpin e X)) = Dom.sum (fun _ => (1 : ℤ)) :=
          Finset.sum_congr rfl fun X hX =>
            prod_edgeSpin_eq_one_of_even A S hSne hev X (Finset.mem_filter.mp hX).2
        rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one, hDom_card]
        norm_cast
      dsimp only [term]
      rw [hsum]
      positivity
    · push_neg at hev
      rcases hev with ⟨u, huA, hodd⟩
      dsimp only [term]
      rw [sum_prod_edgeSpin_zero_of_odd A S hSne u huA hodd, mul_zero]
  have hterm_le : ∀ S ∈ F.powerset, term S ≤ (2 ^ d : ℤ) * (q : ℤ) ^ (M.card - S.card) := by
    intro S hS
    have hSne : ∀ e ∈ S, e.1 ≠ e.2 := fun e he => hFne e (Finset.mem_powerset.mp hS he)
    by_cases hev : ∀ u ∉ A, Even (vdeg S u)
    · have hsum : Dom.sum (fun X => S.prod (fun e => edgeSpin e X)) = (2 ^ d : ℤ) := by
        have hc : Dom.sum (fun X => S.prod (fun e => edgeSpin e X)) = Dom.sum (fun _ => (1 : ℤ)) :=
          Finset.sum_congr rfl fun X hX =>
            prod_edgeSpin_eq_one_of_even A S hSne hev X (Finset.mem_filter.mp hX).2
        rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one, hDom_card]
        norm_cast
      dsimp only [term]
      rw [hsum, mul_comm]
    · push_neg at hev
      rcases hev with ⟨u, huA, hodd⟩
      dsimp only [term]
      rw [sum_prod_edgeSpin_zero_of_odd A S hSne u huA hodd, mul_zero]
      positivity

  have hterm_empty : term ∅ = (2 ^ d : ℤ) * (q : ℤ) ^ M.card := by
    dsimp only [term]
    simp only [Finset.card_empty, Nat.sub_zero, Finset.prod_empty, Finset.sum_const,
      nsmul_eq_mul, mul_one, hDom_card]
    push_cast; ring

  have hterm_single : ∀ e ∈ F, term {e} =
      if e.1 ∈ A ∧ e.2 ∈ A then (2 ^ d : ℤ) * (q : ℤ) ^ (M.card - 1) else 0 := by
    intro e he
    have hne : e.1 ≠ e.2 := hFne e he
    have hSne : ∀ e' ∈ ({e} : Finset _), e'.1 ≠ e'.2 := by simp [hne]
    by_cases hA : e.1 ∈ A ∧ e.2 ∈ A
    · rw [if_pos hA]
      have hev : ∀ u ∉ A, Even (vdeg {e} u) := by
        intro u hu
        have hu1 : u ≠ e.1 := fun h => hu (h ▸ hA.1)
        have hu2 : u ≠ e.2 := fun h => hu (h ▸ hA.2)
        have hv0 : vdeg {e} u = 0 := by
          unfold vdeg
          simp [hu1, hu2]
        rw [hv0]; exact Even.zero
      have hsum : Dom.sum (fun X => ({e} : Finset _).prod (fun e' => edgeSpin e' X)) = (2 ^ d : ℤ) := by
        have hc := Finset.sum_congr (s₁ := Dom) rfl fun X hX =>
          prod_edgeSpin_eq_one_of_even A {e} hSne hev X (Finset.mem_filter.mp hX).2
        rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one, hDom_card]
        norm_cast
      dsimp only [term]
      rw [hsum, Finset.card_singleton, mul_comm]
    · rw [if_neg hA]
      have hex : ∃ u ∉ A, Odd (vdeg {e} u) := by
        by_cases h1 : e.1 ∈ A
        · have h2 : e.2 ∉ A := fun h => hA ⟨h1, h⟩
          refine ⟨e.2, h2, ?_⟩
          have hv1 : vdeg {e} e.2 = 1 := by unfold vdeg; simp [Finset.filter_singleton]
          rw [hv1]; exact odd_one
        · refine ⟨e.1, h1, ?_⟩
          have hv1 : vdeg {e} e.1 = 1 := by unfold vdeg; simp [Finset.filter_singleton]
          rw [hv1]; exact odd_one
      rcases hex with ⟨u, huA, hodd⟩
      dsimp only [term]
      rw [sum_prod_edgeSpin_zero_of_odd A {e} hSne u huA hodd, mul_zero]

  let P0 := F.powerset.filter (fun S => S.card = 0)
  let P1 := F.powerset.filter (fun S => S.card = 1)
  let P2 := F.powerset.filter (fun S => 2 ≤ S.card)
  have hsplit : F.powerset.sum term = P0.sum term + P1.sum term + P2.sum term := by
    have hdisj01 : Disjoint P0 P1 := by
      rw [Finset.disjoint_filter]; intro S _ h0 h1; omega
    have hdisj012 : Disjoint (P0 ∪ P1) P2 := by
      rw [Finset.disjoint_left]
      intro S hS01 hS2
      simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter] at hS01 hS2
      omega
    have hunion : F.powerset = (P0 ∪ P1) ∪ P2 := by
      ext S
      simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hS
        by_cases h0 : S.card = 0
        · exact Or.inl (Or.inl ⟨hS, h0⟩)
        · by_cases h1 : S.card = 1
          · exact Or.inl (Or.inr ⟨hS, h1⟩)
          · exact Or.inr ⟨hS, by omega⟩
      · rintro ((⟨hS, _⟩ | ⟨hS, _⟩) | ⟨hS, _⟩) <;> exact hS
    rw [hunion, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
  have hP0 : P0.sum term = (2 ^ d : ℤ) * (q : ℤ) ^ M.card := by
    have hP0_eq : P0 = {∅} := by
      ext S
      simp only [P0, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
        Finset.card_eq_zero]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.empty_subset F, h⟩⟩
    rw [hP0_eq, Finset.sum_singleton]
    exact hterm_empty
  have hP1 : P1.sum term = (k : ℤ) * ((2 ^ d : ℤ) * (q : ℤ) ^ (M.card - 1)) := by
    have hP1_eq : P1 = F.image (fun e => ({e} : Finset _)) := by
      ext S
      simp only [P1, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
        Finset.card_eq_one]
      constructor
      · rintro ⟨hSF, e, rfl⟩
        exact ⟨e, hSF (Finset.mem_singleton_self e), rfl⟩
      · rintro ⟨e, heF, rfl⟩
        exact ⟨Finset.singleton_subset_iff.mpr heF, e, rfl⟩
    rw [hP1_eq, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
    rw [Finset.sum_congr rfl fun e he => hterm_single e he]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have hP2_nonneg : 0 ≤ P2.sum term :=
    Finset.sum_nonneg fun S hS => hterm_nonneg S (Finset.mem_filter.mp hS).1
  have hP2_lt : P2.sum term < (2 ^ d : ℤ) * (q : ℤ) ^ (M.card - 1) := by
    have hle : P2.sum term ≤ P2.sum (fun S => (2 ^ d : ℤ) * (q : ℤ) ^ (M.card - S.card)) :=
      Finset.sum_le_sum fun S hS => hterm_le S (Finset.mem_filter.mp hS).1

    have hall : F.powerset.sum (fun S => (q : ℤ) ^ (M.card - S.card)) =
        (q : ℤ) ^ (M.card - F.card) * (q + 1 : ℤ) ^ F.card := by
      have h1 : (q + 1 : ℤ) ^ F.card = F.powerset.sum (fun S => (q : ℤ) ^ (F.card - S.card)) := by
        have h := Finset.prod_add (s := F) (f := fun _ => (1 : ℤ)) (g := fun _ => (q : ℤ))
        simp only [Finset.prod_const, one_pow, one_mul, add_comm (1 : ℤ) (q : ℤ)] at h
        rw [h]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS)]
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hScard : S.card ≤ F.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
      rw [← pow_add]; congr 1; omega
    have hsplit_q : F.powerset.sum (fun S => (q : ℤ) ^ (M.card - S.card)) =
        P0.sum (fun S => (q : ℤ) ^ (M.card - S.card)) +
        P1.sum (fun S => (q : ℤ) ^ (M.card - S.card)) +
        P2.sum (fun S => (q : ℤ) ^ (M.card - S.card)) := by
      have hdisj01 : Disjoint P0 P1 := by
        rw [Finset.disjoint_filter]; intro S _ h0 h1; omega
      have hdisj012 : Disjoint (P0 ∪ P1) P2 := by
        rw [Finset.disjoint_left]
        intro S hS01 hS2
        simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter] at hS01 hS2
        omega
      have hunion : F.powerset = (P0 ∪ P1) ∪ P2 := by
        ext S
        simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hS
          by_cases h0 : S.card = 0
          · exact Or.inl (Or.inl ⟨hS, h0⟩)
          · by_cases h1 : S.card = 1
            · exact Or.inl (Or.inr ⟨hS, h1⟩)
            · exact Or.inr ⟨hS, by omega⟩
        · rintro ((⟨hS, _⟩ | ⟨hS, _⟩) | ⟨hS, _⟩) <;> exact hS
      rw [hunion, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
    have hP0_q : P0.sum (fun S => (q : ℤ) ^ (M.card - S.card)) = (q : ℤ) ^ M.card := by
      have hP0_eq : P0 = {∅} := by
        ext S; simp only [P0, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
          Finset.card_eq_zero]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.empty_subset F, h⟩⟩
      rw [hP0_eq, Finset.sum_singleton]; simp
    have hP1_q : P1.sum (fun S => (q : ℤ) ^ (M.card - S.card)) =
        (F.card : ℤ) * (q : ℤ) ^ (M.card - 1) := by
      have hP1_eq : P1 = F.image (fun e => ({e} : Finset _)) := by
        ext S; simp only [P1, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
          Finset.card_eq_one]
        constructor
        · rintro ⟨hSF, e, rfl⟩; exact ⟨e, hSF (Finset.mem_singleton_self e), rfl⟩
        · rintro ⟨e, heF, rfl⟩; exact ⟨Finset.singleton_subset_iff.mpr heF, e, rfl⟩
      rw [hP1_eq, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
      simp [Finset.sum_const]
    have hP2_q_lt : P2.sum (fun S => (q : ℤ) ^ (M.card - S.card)) < (q : ℤ) ^ (M.card - 1) := by
      by_cases hF0 : F.card = 0
      · have hP2e : P2 = ∅ := by
          ext S
          simp only [P2, Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty,
            iff_false, not_and, not_le]
          intro hS
          have := Finset.card_le_card hS
          omega
        rw [hP2e, Finset.sum_empty]
        positivity
      · have hFpos : 1 ≤ F.card := by omega
        have hFq : Nat.choose F.card 2 + F.card ≤ q :=
          le_trans (choose_mono_add hFcard) hMq
        have hlt_nat := error_lt_pow q F.card hq2 hFpos hFq
        have hlt_int : ((q + 1 : ℤ) ^ F.card) <
            (q : ℤ) ^ F.card + ((F.card : ℤ) + 1) * (q : ℤ) ^ (F.card - 1) := by
          exact_mod_cast hlt_nat
        have hmul_pos : (0 : ℤ) < (q : ℤ) ^ (M.card - F.card) := by positivity
        have hmul_lt := mul_lt_mul_of_pos_left hlt_int hmul_pos
        have hp1 : (q : ℤ) ^ (M.card - F.card) * (q : ℤ) ^ F.card = (q : ℤ) ^ M.card := by
          rw [← pow_add]; congr 1; omega
        have hp2 : (q : ℤ) ^ (M.card - F.card) * (q : ℤ) ^ (F.card - 1) = (q : ℤ) ^ (M.card - 1) := by
          rw [← pow_add]; congr 1; omega
        have hdist : (q : ℤ) ^ (M.card - F.card) *
            ((q : ℤ) ^ F.card + ((F.card : ℤ) + 1) * (q : ℤ) ^ (F.card - 1)) =
            (q : ℤ) ^ M.card + (F.card : ℤ) * (q : ℤ) ^ (M.card - 1) + (q : ℤ) ^ (M.card - 1) := by
          calc _ = (q : ℤ) ^ (M.card - F.card) * (q : ℤ) ^ F.card +
              ((F.card : ℤ) + 1) * ((q : ℤ) ^ (M.card - F.card) * (q : ℤ) ^ (F.card - 1)) := by ring
            _ = (q : ℤ) ^ M.card + ((F.card : ℤ) + 1) * (q : ℤ) ^ (M.card - 1) := by rw [hp1, hp2]
            _ = _ := by ring
        rw [hdist] at hmul_lt
        linarith
    rw [← Finset.mul_sum] at hle
    have h2pos : (0 : ℤ) < (2 ^ d : ℤ) := by positivity
    calc P2.sum term
        ≤ (2 ^ d : ℤ) * P2.sum (fun S => (q : ℤ) ^ (M.card - S.card)) := hle
      _ < (2 ^ d : ℤ) * (q : ℤ) ^ (M.card - 1) := mul_lt_mul_of_pos_left hP2_q_lt h2pos
  have hpowM : (q : ℤ) ^ M.card = (q : ℤ) ^ (M.card - 1) * (q : ℤ) := by
    rw [← pow_succ]; congr 1; omega
  have hlow_int : (2 ^ d : ℤ) * (q : ℤ) ^ (M.card - 1) * ((q : ℤ) + (k : ℤ)) ≤ (ansVal : ℤ) := by
    rw [hans_int, hsplit, hP0, hP1, hpowM]
    linarith
  have hhigh_int : (ansVal : ℤ) < (2 ^ d : ℤ) * (q : ℤ) ^ (M.card - 1) * ((q : ℤ) + (k : ℤ) + 1) := by
    rw [hans_int, hsplit, hP0, hP1, hpowM]
    linarith
  exact ⟨by exact_mod_cast hlow_int, by exact_mod_cast hhigh_int⟩

lemma ans_singleton_ne_iff {p : ℕ} (M : Finset (Fin p × Fin p)) (q : ℕ) (hq2 : 2 ≤ q)
    (e : Fin p × Fin p) (heM : e ∈ M) (he : e.1 < e.2)
    (a : Finset (Fin p) × Finset (Fin p)) (hdisj : Disjoint a.1 a.2) :
    let mass : Finset (Fin p × Fin p) → Finset (Fin p) → ℕ := fun F X =>
      q ^ (M.card - F.card) * F.prod (fun e' => if (e'.1 ∈ X ↔ e'.2 ∈ X) then q + 1 else q - 1)
    let ans : Finset (Fin p × Fin p) → (Finset (Fin p) × Finset (Fin p)) → ℕ := fun F pr =>
      (Finset.univ.filter (fun X => pr.1 ⊆ X ∧ Disjoint pr.2 X)).sum (mass F)
    (ans {e} a ≠ ans ∅ a) ↔ (e.1 ∈ a.1 ∪ a.2 ∧ e.2 ∈ a.1 ∪ a.2) := by
  intro mass ans
  have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨e, heM⟩
  have hne : e.1 ≠ e.2 := ne_of_lt he
  let Dom := Finset.univ.filter (fun X : Finset (Fin p) => a.1 ⊆ X ∧ Disjoint a.2 X)
  have hA_in : a.1 ∈ Dom := by
    simp [Dom, hdisj.symm]
  have hDom_pos : 0 < Dom.card := Finset.card_pos.mpr ⟨a.1, hA_in⟩
  have hqpow_pos : 0 < q ^ (M.card - 1) := pow_pos (by omega) _
  have hpowM : q ^ M.card = q ^ (M.card - 1) * q := by
    rw [← pow_succ]; congr 1; omega
  have hans0 : ans ∅ a = Dom.card * (q ^ (M.card - 1) * q) := by
    simp only [ans, mass, Finset.card_empty, Nat.sub_zero, Finset.prod_empty, mul_one,
      Finset.sum_const, smul_eq_mul, hpowM]
    rfl
  have hans1 : ans {e} a =
      q ^ (M.card - 1) * Dom.sum (fun X => if (e.1 ∈ X ↔ e.2 ∈ X) then q + 1 else q - 1) := by
    simp only [ans, mass, Finset.card_singleton, Finset.prod_singleton, ← Finset.mul_sum]
    rfl
  constructor
  · intro hneq
    by_contra hnot
    apply hneq
    have hex : ∃ u, (u = e.1 ∨ u = e.2) ∧ u ∉ a.1 ∧ u ∉ a.2 := by
      by_cases h1 : e.1 ∈ a.1 ∪ a.2
      · have h2 : e.2 ∉ a.1 ∪ a.2 := fun h => hnot ⟨h1, h⟩
        simp only [Finset.mem_union, not_or] at h2
        exact ⟨e.2, Or.inr rfl, h2.1, h2.2⟩
      · simp only [Finset.mem_union, not_or] at h1
        exact ⟨e.1, Or.inl rfl, h1.1, h1.2⟩
    rcases hex with ⟨u, hu_end, hu1, hu2⟩
    have hflip_pair : ∀ X ∈ Dom,
        (if (e.1 ∈ X ↔ e.2 ∈ X) then q + 1 else q - 1) +
        (if (e.1 ∈ flip u X ↔ e.2 ∈ flip u X) then q + 1 else q - 1) = 2 * q := by
      intro X _
      rcases hu_end with rfl | rfl
      · simp only [mem_flip_self, mem_flip_ne hne.symm]
        by_cases h1 : e.1 ∈ X <;> by_cases h2 : e.2 ∈ X <;> simp [h1, h2] <;> omega
      · simp only [mem_flip_self, mem_flip_ne hne]
        by_cases h1 : e.1 ∈ X <;> by_cases h2 : e.2 ∈ X <;> simp [h1, h2] <;> omega
    have hsum_flip : Dom.sum (fun X => if (e.1 ∈ flip u X ↔ e.2 ∈ flip u X) then q + 1 else q - 1) =
        Dom.sum (fun X => if (e.1 ∈ X ↔ e.2 ∈ X) then q + 1 else q - 1) := by
      refine Finset.sum_bij (fun X _ => flip u X) ?_ ?_ ?_ ?_
      · intro X hX
        simp only [Dom, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
        exact flip_mem_probe hu1 hu2 hX.1 hX.2
      · intro X₁ _ X₂ _ heq
        have h := congrArg (flip u) heq
        simpa [flip_involutive] using h
      · intro Y hY
        refine ⟨flip u Y, ?_, flip_involutive u Y⟩
        simp only [Dom, Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
        exact flip_mem_probe hu1 hu2 hY.1 hY.2
      · intro X _; rfl
    have h2sum : 2 * Dom.sum (fun X => if (e.1 ∈ X ↔ e.2 ∈ X) then q + 1 else q - 1) =
        Dom.card * (2 * q) := by
      have h := Finset.sum_congr (s₁ := Dom) rfl hflip_pair
      rw [Finset.sum_add_distrib, hsum_flip, Finset.sum_const, smul_eq_mul] at h
      omega
    rw [hans1, hans0]
    have hsum_eq : Dom.sum (fun X => if (e.1 ∈ X ↔ e.2 ∈ X) then q + 1 else q - 1) = Dom.card * q := by
      linarith
    rw [hsum_eq]; ring
  · rintro ⟨h1, h2⟩
    simp only [Finset.mem_union] at h1 h2
    rw [hans1, hans0]
    have hconst : (∀ X ∈ Dom, (e.1 ∈ X ↔ e.2 ∈ X)) ∨ (∀ X ∈ Dom, ¬ (e.1 ∈ X ↔ e.2 ∈ X)) := by
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · left; intro X hX
        have hAX := (Finset.mem_filter.mp hX).2.1
        simp [hAX h1a, hAX h2a]
      · right; intro X hX
        have ⟨hAX, hBX⟩ := (Finset.mem_filter.mp hX).2
        have h2not : e.2 ∉ X := Finset.disjoint_left.mp hBX h2b
        simp [hAX h1a, h2not]
      · right; intro X hX
        have ⟨hAX, hBX⟩ := (Finset.mem_filter.mp hX).2
        have h1not : e.1 ∉ X := Finset.disjoint_left.mp hBX h1b
        simp [h1not, hAX h2a]
      · left; intro X hX
        have hBX := (Finset.mem_filter.mp hX).2.2
        have h1not : e.1 ∉ X := Finset.disjoint_left.mp hBX h1b
        have h2not : e.2 ∉ X := Finset.disjoint_left.mp hBX h2b
        simp [h1not, h2not]
    rcases hconst with hall | hnone
    · have hsum : Dom.sum (fun X => if (e.1 ∈ X ↔ e.2 ∈ X) then q + 1 else q - 1) =
          Dom.card * (q + 1) := by
        rw [Finset.sum_congr rfl fun X hX => if_pos (hall X hX), Finset.sum_const, smul_eq_mul]
      rw [hsum]
      have : Dom.card * (q ^ (M.card - 1) * q) < q ^ (M.card - 1) * (Dom.card * (q + 1)) := by
        have h1 : Dom.card * q < Dom.card * (q + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hDom_pos
        calc Dom.card * (q ^ (M.card - 1) * q)
            = q ^ (M.card - 1) * (Dom.card * q) := by ring
          _ < q ^ (M.card - 1) * (Dom.card * (q + 1)) := Nat.mul_lt_mul_of_pos_left h1 hqpow_pos
      omega
    · have hsum : Dom.sum (fun X => if (e.1 ∈ X ↔ e.2 ∈ X) then q + 1 else q - 1) =
          Dom.card * (q - 1) := by
        rw [Finset.sum_congr rfl fun X hX => if_neg (hnone X hX), Finset.sum_const, smul_eq_mul]
      rw [hsum]
      have : q ^ (M.card - 1) * (Dom.card * (q - 1)) < Dom.card * (q ^ (M.card - 1) * q) := by
        have h1 : Dom.card * (q - 1) < Dom.card * q := Nat.mul_lt_mul_of_pos_left (by omega) hDom_pos
        calc q ^ (M.card - 1) * (Dom.card * (q - 1))
            < q ^ (M.card - 1) * (Dom.card * q) := Nat.mul_lt_mul_of_pos_left h1 hqpow_pos
          _ = Dom.card * (q ^ (M.card - 1) * q) := by ring
      omega

def edgeCount {p : ℕ} (F : Finset (Fin p × Fin p)) (A : Finset (Fin p)) : ℕ :=
  (F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card

def decodeCount {p : ℕ} (M : Finset (Fin p × Fin p)) (q : ℕ) (A : Finset (Fin p)) (val : ℕ) : ℕ :=
  if M.card = 0 then 0 else val / (2 ^ (p - A.card) * q ^ (M.card - 1)) - q

lemma decodeCount_eq {p : ℕ} (M F : Finset (Fin p × Fin p)) (A : Finset (Fin p))
    (q : ℕ) (hq2 : 2 ≤ q) (hM : ∀ e ∈ M, e.1 < e.2)
    (hMq : Nat.choose M.card 2 + M.card ≤ q) (hFM : F ⊆ M) :
    let mass : Finset (Fin p) → ℕ := fun X =>
      q ^ (M.card - F.card) * F.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then q + 1 else q - 1)
    let ansVal := (Finset.univ.filter (fun X : Finset (Fin p) => A ⊆ X)).sum mass
    decodeCount M q A ansVal = edgeCount F A := by
  intro mass ansVal
  unfold decodeCount
  by_cases hM0 : M.card = 0
  · simp only [hM0, ↓reduceIte]
    have hMe : M = ∅ := Finset.card_eq_zero.mp hM0
    have hFe : F = ∅ := Finset.subset_empty.mp (hMe ▸ hFM)
    simp [edgeCount, hFe]
  · simp only [hM0, ↓reduceIte]
    have hMpos : 1 ≤ M.card := by omega
    have ⟨hlo, hhi⟩ := ans_pos_bounds M F A q hq2 hM hMq hFM hMpos
    let D := 2 ^ (p - A.card) * q ^ (M.card - 1)
    have hDpos : 0 < D := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
    have hdiv : ansVal / D = q + edgeCount F A := by
      have h1 : D * (q + edgeCount F A) ≤ ansVal := hlo
      have h2 : ansVal < D * (q + edgeCount F A + 1) := hhi
      have hge : q + edgeCount F A ≤ ansVal / D :=
        (Nat.le_div_iff_mul_le hDpos).mpr (by rw [mul_comm]; exact h1)
      have hlt : ansVal / D < q + edgeCount F A + 1 :=
        (Nat.div_lt_iff_lt_mul hDpos).mpr (by rw [mul_comm]; exact h2)
      omega
    rw [hdiv]
    omega

def blockVerts {p t : ℕ} (C : Fin t → Finset (Fin p)) (blk : Fin t) : List (Fin p) :=
  (C blk).sort (· ≤ ·)

lemma blockVerts_length {p t : ℕ} (C : Fin t → Finset (Fin p)) (blk : Fin t) :
    (blockVerts C blk).length = (C blk).card :=
  Finset.length_sort (· ≤ ·)

lemma mem_blockVerts {p t : ℕ} (C : Fin t → Finset (Fin p)) (blk : Fin t) (v : Fin p) :
    v ∈ blockVerts C blk ↔ v ∈ C blk :=
  Finset.mem_sort (· ≤ ·)

lemma blockVerts_strict {p t : ℕ} (C : Fin t → Finset (Fin p)) (blk : Fin t)
    {i j : ℕ} (hi : i < (blockVerts C blk).length) (hj : j < (blockVerts C blk).length)
    (hij : i < j) :
    (blockVerts C blk).get ⟨i, hi⟩ < (blockVerts C blk).get ⟨j, hj⟩ := by
  have hnd : (blockVerts C blk).Nodup := Finset.sort_nodup (C blk) (· ≤ ·)
  have hst : (blockVerts C blk).Pairwise (· ≤ ·) := Finset.pairwise_sort (C blk) (· ≤ ·)
  have hle : (blockVerts C blk).get ⟨i, hi⟩ ≤ (blockVerts C blk).get ⟨j, hj⟩ :=
    List.pairwise_iff_get.mp hst ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hne : (blockVerts C blk).get ⟨i, hi⟩ ≠ (blockVerts C blk).get ⟨j, hj⟩ := by
    intro heq
    have := (List.nodup_iff_injective_get.mp hnd) heq
    simp only [Fin.mk.injEq] at this
    omega
  exact lt_of_le_of_ne hle hne

def prefSet {p : ℕ} (verts : List (Fin p)) (k : ℕ) : Finset (Fin p) :=
  (verts.take k).toFinset

def sliceSet {p : ℕ} (verts : List (Fin p)) (R lo hi : ℕ) : Finset (Fin p) :=
  if hR : R < verts.length then
    insert (verts.get ⟨R, hR⟩) ((verts.drop lo).take (hi + 1 - lo)).toFinset
  else ∅

lemma prefSet_subset_block {p t : ℕ} (C : Fin t → Finset (Fin p)) (blk : Fin t) (k : ℕ) :
    prefSet (blockVerts C blk) k ⊆ C blk := by
  intro v hv
  simp only [prefSet, List.mem_toFinset] at hv
  exact (mem_blockVerts C blk v).mp (List.mem_of_mem_take hv)

lemma sliceSet_subset_block {p t : ℕ} (C : Fin t → Finset (Fin p)) (blk : Fin t) (R lo hi : ℕ) :
    sliceSet (blockVerts C blk) R lo hi ⊆ C blk := by
  intro v hv
  unfold sliceSet at hv
  split_ifs at hv with hR
  · simp only [Finset.mem_insert, List.mem_toFinset] at hv
    rcases hv with rfl | hv
    · exact (mem_blockVerts C blk _).mp (List.get_mem _ _)
    · exact (mem_blockVerts C blk v).mp (List.mem_of_mem_drop (List.mem_of_mem_take hv))
  · cases hv

lemma mem_prefSet_iff {p : ℕ} (verts : List (Fin p)) (k : ℕ) (v : Fin p) :
    v ∈ prefSet verts k ↔ ∃ i : Fin verts.length, i.val < k ∧ verts.get i = v := by
  simp only [prefSet, List.mem_toFinset, List.mem_iff_get]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    simp only [List.length_take, lt_min_iff] at hi
    refine ⟨⟨i, hi.2⟩, hi.1, ?_⟩
    simp
  · rintro ⟨⟨i, hi⟩, hik, rfl⟩
    refine ⟨⟨i, by simp [hi, hik]⟩, ?_⟩
    simp

lemma mem_sliceSet_iff {p : ℕ} (verts : List (Fin p)) (R lo hi : ℕ) (hR : R < verts.length)
    (hlo : lo ≤ hi) (v : Fin p) :
    v ∈ sliceSet verts R lo hi ↔
      v = verts.get ⟨R, hR⟩ ∨ ∃ i : Fin verts.length, lo ≤ i.val ∧ i.val ≤ hi ∧ verts.get i = v := by
  simp only [sliceSet, hR, ↓reduceDIte, Finset.mem_insert, List.mem_toFinset, List.mem_iff_get]
  constructor
  · rintro (rfl | ⟨⟨j, hj⟩, rfl⟩)
    · exact Or.inl rfl
    · right
      simp only [List.length_take, List.length_drop, lt_min_iff] at hj
      refine ⟨⟨lo + j, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
      simp
  · rintro (rfl | ⟨⟨i, hi'⟩, hloi, hihi, rfl⟩)
    · exact Or.inl rfl
    · right
      dsimp only at hloi hihi
      refine ⟨⟨i - lo, by simp; omega⟩, ?_⟩
      simp [Nat.add_sub_cancel' hloi]

inductive St (p t : ℕ)
  | scan (idx : ℕ) (counts : List ℕ)
  | findR (found : Finset (Fin p × Fin p)) (counts : List ℕ) (blk : Fin t)
          (lo hi stepsLeft : ℕ)
  | findL (found : Finset (Fin p × Fin p)) (counts : List ℕ) (blk : Fin t)
          (R lo hi stepsLeft : ℕ)
  | done (found : Finset (Fin p × Fin p))

def St.foundSet {p t : ℕ} : St p t → Finset (Fin p × Fin p)
  | St.scan _ _ => ∅
  | St.findR found _ _ _ _ _ => found
  | St.findL found _ _ _ _ _ _ => found
  | St.done found => found

def pickNext {p t : ℕ} (C : Fin t → Finset (Fin p)) (L : ℕ)
    (found : Finset (Fin p × Fin p)) (counts : List ℕ) : St p t :=
  match (List.finRange t).find? (fun i =>
      decide (edgeCount found (C i) < counts.getD i.val 0 ∧ 2 ≤ (C i).card)) with
  | some blk => St.findR found counts blk 1 ((C blk).card - 1) L
  | none => St.done found

def queryOf {p t : ℕ} (C : Fin t → Finset (Fin p)) : St p t → Finset (Fin p) × Finset (Fin p)
  | St.scan idx _ => if h : idx < t then (C ⟨idx, h⟩, ∅) else (∅, ∅)
  | St.findR _ _ blk lo hi _ => (prefSet (blockVerts C blk) ((lo + hi) / 2 + 1), ∅)
  | St.findL _ _ blk R lo hi _ => (sliceSet (blockVerts C blk) R lo ((lo + hi) / 2), ∅)
  | St.done _ => (∅, ∅)

lemma queryOf_valid {p t b : ℕ} (C : Fin t → Finset (Fin p)) (hCb : ∀ i, (C i).card ≤ b)
    (st : St p t) :
    (queryOf C st).2 = ∅ ∧ (queryOf C st).1.card ≤ b ∧
    ((queryOf C st).1 = ∅ ∨ ∃ i, (queryOf C st).1 ⊆ C i) := by
  cases st with
  | scan idx counts =>
    dsimp only [queryOf]
    split_ifs with h
    · exact ⟨rfl, hCb ⟨idx, h⟩, Or.inr ⟨⟨idx, h⟩, Finset.Subset.rfl⟩⟩
    · exact ⟨rfl, Nat.zero_le b, Or.inl rfl⟩
  | findR found counts blk lo hi stepsLeft =>
    dsimp only [queryOf]
    have hsub := prefSet_subset_block C blk ((lo + hi) / 2 + 1)
    exact ⟨rfl, le_trans (Finset.card_le_card hsub) (hCb blk), Or.inr ⟨blk, hsub⟩⟩
  | findL found counts blk R lo hi stepsLeft =>
    dsimp only [queryOf]
    have hsub := sliceSet_subset_block C blk R lo ((lo + hi) / 2)
    exact ⟨rfl, le_trans (Finset.card_le_card hsub) (hCb blk), Or.inr ⟨blk, hsub⟩⟩
  | done found =>
    exact ⟨rfl, Nat.zero_le b, Or.inl rfl⟩

def advance {p t : ℕ} (M : Finset (Fin p × Fin p)) (q : ℕ)
    (C : Fin t → Finset (Fin p)) (L : ℕ) (st : St p t) (ansVal : ℕ) : St p t :=
  match st with
  | St.scan idx counts =>
    if h : idx < t then
      let cnt := decodeCount M q (C ⟨idx, h⟩) ansVal
      let counts' := counts ++ [cnt]
      if idx + 1 < t then St.scan (idx + 1) counts'
      else pickNext C L ∅ counts'
    else St.done ∅
  | St.findR found counts blk lo hi stepsLeft =>
    let mid := (lo + hi) / 2
    let A := prefSet (blockVerts C blk) (mid + 1)
    let c := decodeCount M q A ansVal
    let fA := edgeCount found A
    let lo' := if fA < c then lo else mid + 1
    let hi' := if fA < c then mid else hi
    match stepsLeft with
    | 0 => St.done found
    | 1 => St.findL found counts blk lo' 0 (lo' - 1) L
    | k + 2 => St.findR found counts blk lo' hi' (k + 1)
  | St.findL found counts blk R lo hi stepsLeft =>
    let mid := (lo + hi) / 2
    let A := sliceSet (blockVerts C blk) R lo mid
    let c := decodeCount M q A ansVal
    let fA := edgeCount found A
    let lo' := if fA < c then lo else mid + 1
    let hi' := if fA < c then mid else hi
    match stepsLeft with
    | 0 => St.done found
    | 1 =>
      let verts := blockVerts C blk
      if hR : R < verts.length then
        if hL : lo' < verts.length then
          let found' := insert (verts.get ⟨lo', hL⟩, verts.get ⟨R, hR⟩) found
          pickNext C L found' counts
        else St.done found
      else St.done found
    | k + 2 => St.findL found counts blk R lo' hi' (k + 1)
  | St.done found => St.done found

def initState (p t : ℕ) : St p t :=
  if t = 0 then St.done ∅ else St.scan 0 []

def stateOf {p t : ℕ} (M : Finset (Fin p × Fin p)) (q : ℕ)
    (C : Fin t → Finset (Fin p)) (L : ℕ) (z : List ℕ) : St p t :=
  z.foldl (advance M q C L) (initState p t)

def runTrace {p : ℕ} (ans : Finset (Fin p × Fin p) → (Finset (Fin p) × Finset (Fin p)) → ℕ)
    (ask : List ℕ → Finset (Fin p) × Finset (Fin p)) (F : Finset (Fin p × Fin p)) : ℕ → List ℕ
  | 0 => []
  | k + 1 => let z := runTrace ans ask F k; z ++ [ans F (ask z)]

lemma runTrace_length {p : ℕ} (ans : Finset (Fin p × Fin p) → (Finset (Fin p) × Finset (Fin p)) → ℕ)
    (ask : List ℕ → Finset (Fin p) × Finset (Fin p)) (F : Finset (Fin p × Fin p)) (k : ℕ) :
    (runTrace ans ask F k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [runTrace, ih]

lemma runTrace_trace {p : ℕ} (ans : Finset (Fin p × Fin p) → (Finset (Fin p) × Finset (Fin p)) → ℕ)
    (ask : List ℕ → Finset (Fin p) × Finset (Fin p)) (F : Finset (Fin p × Fin p)) (k : ℕ) :
    ∀ i : Fin (runTrace ans ask F k).length,
      (runTrace ans ask F k).get i = ans F (ask ((runTrace ans ask F k).take i.val)) := by
  induction k with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    intro i
    have hi : i.val < k + 1 := by
      have h1 := i.isLt
      have h2 := runTrace_length ans ask F (k + 1)
      omega
    let z := runTrace ans ask F k
    have hzlen : z.length = k := runTrace_length ans ask F k
    change (z ++ [ans F (ask z)]).get ⟨i.val, by simp [hzlen]; omega⟩ =
      ans F (ask ((z ++ [ans F (ask z)]).take i.val))
    by_cases hilt : i.val < k
    · have h1 : (z ++ [ans F (ask z)]).get ⟨i.val, by simp [hzlen]; omega⟩ = z.get ⟨i.val, by omega⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left (by omega : i.val < z.length)]
      have h2 : (z ++ [ans F (ask z)]).take i.val = z.take i.val := by
        rw [List.take_append_of_le_length (by omega)]
      rw [h1, h2]
      exact ih ⟨i.val, hzlen.symm ▸ hilt⟩
    · have hieq : i.val = k := by omega
      have h1 : (z ++ [ans F (ask z)]).get ⟨i.val, by simp [hzlen]; omega⟩ = ans F (ask z) := by
        simp [List.get_eq_getElem, hzlen, hieq]
      have h2 : (z ++ [ans F (ask z)]).take i.val = z := by
        rw [hieq, ← hzlen, List.take_left]
      rw [h1, h2]

lemma trace_unique {p : ℕ} (ans : Finset (Fin p × Fin p) → (Finset (Fin p) × Finset (Fin p)) → ℕ)
    (ask : List ℕ → Finset (Fin p) × Finset (Fin p)) (F : Finset (Fin p × Fin p)) :
    ∀ (k : ℕ) (z : List ℕ), z.length = k →
      (∀ i : Fin z.length, z.get i = ans F (ask (z.take i.val))) →
      z = runTrace ans ask F k := by
  intro k
  induction k with
  | zero =>
    intro z hlen _
    exact List.eq_nil_of_length_eq_zero hlen
  | succ k ih =>
    intro z hlen htr
    have hne : z ≠ [] := by intro h; simp [h] at hlen
    have hsplit : z = z.take k ++ [z.get ⟨k, by omega⟩] := by
      have hdrop : z.drop k = [z.get ⟨k, by omega⟩] := by
        have hdl : (z.drop k).length = 1 := by simp [hlen]
        rcases List.length_eq_one_iff.mp hdl with ⟨a, ha⟩
        have hget : a = z.get ⟨k, by omega⟩ := by
          have := congrArg (fun l => l.getD 0 0) ha
          simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, add_zero,
            List.getElem?_eq_getElem (by omega : k < z.length), Option.getD_some,
            List.getElem?_cons_zero] at this
          exact this.symm
        rw [ha, hget]
      rw [← hdrop, List.take_append_drop]
    have hpref : z.take k = runTrace ans ask F k := by
      apply ih (z.take k) (by simp [hlen])
      intro i
      have hi : i.val < k := by have := i.isLt; simp [hlen] at this; exact this
      have hget : (z.take k).get i = z.get ⟨i.val, by omega⟩ := by
        simp [List.get_eq_getElem]
      have htake : (z.take k).take i.val = z.take i.val := by
        rw [List.take_take, min_eq_left (by omega)]
      rw [hget, htake]
      exact htr ⟨i.val, by omega⟩
    have hlast : z.get ⟨k, by omega⟩ = ans F (ask (z.take k)) := htr ⟨k, by omega⟩
    rw [hsplit, hlast, hpref]
    rfl

def runState {p t : ℕ} (M : Finset (Fin p × Fin p)) (q : ℕ)
    (C : Fin t → Finset (Fin p)) (L : ℕ)
    (ans : Finset (Fin p × Fin p) → (Finset (Fin p) × Finset (Fin p)) → ℕ)
    (F : Finset (Fin p × Fin p)) : ℕ → St p t → St p t
  | 0, st => st
  | k + 1, st => runState M q C L ans F k (advance M q C L st (ans F (queryOf C st)))

lemma runState_add {p t : ℕ} (M : Finset (Fin p × Fin p)) (q : ℕ)
    (C : Fin t → Finset (Fin p)) (L : ℕ)
    (ans : Finset (Fin p × Fin p) → (Finset (Fin p) × Finset (Fin p)) → ℕ)
    (F : Finset (Fin p × Fin p)) (a b : ℕ) (st : St p t) :
    runState M q C L ans F (a + b) st = runState M q C L ans F b (runState M q C L ans F a st) := by
  induction a generalizing st with
  | zero => simp [runState]
  | succ a ih =>
    rw [Nat.succ_add, runState, ih]
    rfl

lemma runState_done {p t : ℕ} (M : Finset (Fin p × Fin p)) (q : ℕ)
    (C : Fin t → Finset (Fin p)) (L : ℕ)
    (ans : Finset (Fin p × Fin p) → (Finset (Fin p) × Finset (Fin p)) → ℕ)
    (F found : Finset (Fin p × Fin p)) (k : ℕ) :
    runState M q C L ans F k (St.done found) = St.done found := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [runState, advance] using ih

lemma stateOf_runTrace {p t : ℕ} (M : Finset (Fin p × Fin p)) (q : ℕ)
    (C : Fin t → Finset (Fin p)) (L : ℕ)
    (ans : Finset (Fin p × Fin p) → (Finset (Fin p) × Finset (Fin p)) → ℕ)
    (F : Finset (Fin p × Fin p)) (k : ℕ) :
    stateOf M q C L (runTrace ans (fun z => queryOf C (stateOf M q C L z)) F k) =
    runState M q C L ans F k (initState p t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let ask := fun z => queryOf C (stateOf M q C L z)
    let z := runTrace ans ask F k
    have hfold : stateOf M q C L (z ++ [ans F (ask z)]) =
        advance M q C L (stateOf M q C L z) (ans F (ask z)) := by
      unfold stateOf
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change stateOf M q C L (z ++ [ans F (ask z)]) = runState M q C L ans F (k + 1) (initState p t)
    rw [hfold]
    dsimp only [ask]
    rw [ih]
    have hstep : runState M q C L ans F (k + 1) (initState p t) =
        advance M q C L (runState M q C L ans F k (initState p t))
          (ans F (queryOf C (runState M q C L ans F k (initState p t)))) := by
      rw [runState_add (a := k) (b := 1)]
      rfl
    rw [hstep]

lemma edgeCount_lt_iff {p : ℕ} {found F : Finset (Fin p × Fin p)} (hsub : found ⊆ F)
    (A : Finset (Fin p)) :
    edgeCount found A < edgeCount F A ↔ ∃ e ∈ F, e ∉ found ∧ e.1 ∈ A ∧ e.2 ∈ A := by
  unfold edgeCount
  have hfs : found.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A) ⊆ F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A) :=
    Finset.filter_subset_filter _ hsub
  constructor
  · intro hlt
    have hne : found.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A) ≠ F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A) := by
      intro heq
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    have hss : found.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A) ⊂ F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hfs, hne⟩
    rcases Finset.exists_of_ssubset hss with ⟨e, heF, henf⟩
    simp only [Finset.mem_filter] at heF henf
    exact ⟨e, heF.1, fun hf => henf ⟨hf, heF.2⟩, heF.2.1, heF.2.2⟩
  · rintro ⟨e, heF, henf, h1, h2⟩
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset hfs]
    refine ⟨e, by simp [heF, h1, h2], by simp [henf]⟩

lemma runState_scan {p t : ℕ} (M F : Finset (Fin p × Fin p)) (q : ℕ)
    (C : Fin t → Finset (Fin p)) (L : ℕ)
    (ans : Finset (Fin p × Fin p) → (Finset (Fin p) × Finset (Fin p)) → ℕ)
    (hdec : ∀ A, decodeCount M q A (ans F (A, ∅)) = edgeCount F A) :
    ∃ counts : List ℕ,
      (∀ i : Fin t, counts.getD i.val 0 = edgeCount F (C i)) ∧
      runState M q C L ans F t (initState p t) = pickNext C L ∅ counts := by
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨[], fun i => Fin.elim0 i, ?_⟩
    simp [initState, runState, pickNext]
  · have haux : ∀ (k : ℕ) (hk : k ≤ t) (counts : List ℕ),
        counts.length = t - k →
        (∀ i : Fin t, i.val < t - k → counts.getD i.val 0 = edgeCount F (C i)) →
        ∃ counts' : List ℕ,
          (∀ i : Fin t, counts'.getD i.val 0 = edgeCount F (C i)) ∧
          (if h : k = 0 then pickNext C L ∅ counts
           else runState M q C L ans F k (St.scan (t - k) counts)) = pickNext C L ∅ counts' := by
      intro k
      induction k with
      | zero =>
        intro _ counts hlen hinv
        refine ⟨counts, fun i => hinv i (by omega), by simp⟩
      | succ k ih =>
        intro hk counts hlen hinv
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
        have hidx : t - (k + 1) < t := by omega
        have hstep : advance M q C L (St.scan (t - (k + 1)) counts)
            (ans F (queryOf C (St.scan (t - (k + 1)) counts))) =
            if t - (k + 1) + 1 < t then
              St.scan (t - (k + 1) + 1) (counts ++ [edgeCount F (C ⟨t - (k + 1), hidx⟩)])
            else
              pickNext C L ∅ (counts ++ [edgeCount F (C ⟨t - (k + 1), hidx⟩)]) := by
          simp only [advance, queryOf, hidx, ↓reduceDIte, hdec]
        rw [runState, hstep]
        let counts1 := counts ++ [edgeCount F (C ⟨t - (k + 1), hidx⟩)]
        have hlen1 : counts1.length = t - k := by simp [counts1, hlen]; omega
        have hinv1 : ∀ i : Fin t, i.val < t - k → counts1.getD i.val 0 = edgeCount F (C i) := by
          intro i hi
          by_cases hilt : i.val < t - (k + 1)
          · have : counts1.getD i.val 0 = counts.getD i.val 0 := by
              simp [counts1, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i.val < counts.length)]
            rw [this]
            exact hinv i hilt
          · have hieq : i.val = t - (k + 1) := by omega
            have hfin : i = ⟨t - (k + 1), hidx⟩ := Fin.ext hieq
            subst hfin
            simp [counts1, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : counts.length ≤ t - (k + 1)), hlen]
        by_cases hk0 : k = 0
        · subst hk0
          have hnot : ¬ (t - 1 + 1 < t) := by omega
          simp only [hnot, ↓reduceIte, runState]
          exact ⟨counts1, fun i => hinv1 i (by omega), rfl⟩
        · have hlt : t - (k + 1) + 1 < t := by omega
          have heq : t - (k + 1) + 1 = t - k := by omega
          rw [if_pos hlt, heq]
          rcases ih (by omega) counts1 hlen1 hinv1 with ⟨counts', hinv', hrun'⟩
          simp only [hk0, ↓reduceDIte] at hrun'
          exact ⟨counts', hinv', hrun'⟩
    rcases haux t le_rfl [] (by simp) (fun i hi => by omega) with ⟨counts', hinv', hrun'⟩
    simp only [ht0, ↓reduceDIte, Nat.sub_self] at hrun'
    refine ⟨counts', hinv', ?_⟩
    simp only [initState, ht0, ↓reduceIte]
    exact hrun'

lemma runState_findR {p t : ℕ} (M F : Finset (Fin p × Fin p)) (q : ℕ)
    (C : Fin t → Finset (Fin p)) (L : ℕ)
    (ans : Finset (Fin p × Fin p) → (Finset (Fin p) × Finset (Fin p)) → ℕ)
    (hdec : ∀ A, decodeCount M q A (ans F (A, ∅)) = edgeCount F A)
    (found : Finset (Fin p × Fin p)) (hsub : found ⊆ F)
    (counts : List ℕ) (blk : Fin t) :
    ∀ (steps lo hi : ℕ), 1 ≤ steps → 1 ≤ lo → lo ≤ hi → hi < (blockVerts C blk).length →
      hi - lo < 2 ^ steps →
      (¬ ∃ e ∈ F, e ∉ found ∧ e.1 ∈ prefSet (blockVerts C blk) lo ∧ e.2 ∈ prefSet (blockVerts C blk) lo) →
      (∃ e ∈ F, e ∉ found ∧ e.1 ∈ prefSet (blockVerts C blk) (hi + 1) ∧ e.2 ∈ prefSet (blockVerts C blk) (hi + 1)) →
      ∃ R : ℕ, 1 ≤ R ∧ R < (blockVerts C blk).length ∧
        (¬ ∃ e ∈ F, e ∉ found ∧ e.1 ∈ prefSet (blockVerts C blk) R ∧ e.2 ∈ prefSet (blockVerts C blk) R) ∧
        (∃ e ∈ F, e ∉ found ∧ e.1 ∈ prefSet (blockVerts C blk) (R + 1) ∧ e.2 ∈ prefSet (blockVerts C blk) (R + 1)) ∧
        runState M q C L ans F steps (St.findR found counts blk lo hi steps) =
          St.findL found counts blk R 0 (R - 1) L := by
  intro steps
  induction steps with
  | zero => intro _ _ h; omega
  | succ steps ih =>
    intro lo hi _ hlo1 hle hhi hpow hnone hex
    let mid := (lo + hi) / 2
    let A := prefSet (blockVerts C blk) (mid + 1)
    cases steps with
    | zero =>
      have hstep : advance M q C L (St.findR found counts blk lo hi 1)
          (ans F (queryOf C (St.findR found counts blk lo hi 1))) =
          let lo' := if edgeCount found A < edgeCount F A then lo else mid + 1
          St.findL found counts blk lo' 0 (lo' - 1) L := by
        simp only [advance, queryOf, hdec, mid, A]
      rw [runState, hstep, runState]
      by_cases hlt : edgeCount found A < edgeCount F A
      · have hex_mid : ∃ e ∈ F, e ∉ found ∧ e.1 ∈ A ∧ e.2 ∈ A :=
          (edgeCount_lt_iff hsub A).mp hlt
        have hmid_eq : mid = lo := by simp at hpow; omega
        refine ⟨lo, hlo1, by omega, hnone, ?_, ?_⟩
        · simpa [A, hmid_eq] using hex_mid
        · simp [hlt]
      · have hnone_mid : ¬ ∃ e ∈ F, e ∉ found ∧ e.1 ∈ A ∧ e.2 ∈ A :=
          fun h => hlt ((edgeCount_lt_iff hsub A).mpr h)
        have hmid_lt_hi : mid < hi := by
          by_contra hge
          have hme : mid = hi := by omega
          exact hnone_mid (by simpa [A, hme] using hex)
        have hhi_eq : mid + 1 = hi := by simp at hpow; omega
        refine ⟨hi, by omega, hhi, ?_, hex, ?_⟩
        · simpa [A, hhi_eq] using hnone_mid
        · simp [hlt, hhi_eq]
    | succ k =>
      have hstep : advance M q C L (St.findR found counts blk lo hi (k + 2))
          (ans F (queryOf C (St.findR found counts blk lo hi (k + 2)))) =
          let lo' := if edgeCount found A < edgeCount F A then lo else mid + 1
          let hi' := if edgeCount found A < edgeCount F A then mid else hi
          St.findR found counts blk lo' hi' (k + 1) := by
        simp only [advance, queryOf, hdec, mid, A]
      rw [runState, hstep]
      by_cases hlt : edgeCount found A < edgeCount F A
      · have hex_mid : ∃ e ∈ F, e ∉ found ∧ e.1 ∈ A ∧ e.2 ∈ A :=
          (edgeCount_lt_iff hsub A).mp hlt
        simp only [hlt, ↓reduceIte]
        exact ih lo mid (by omega) hlo1 (by omega) (by omega) (by rw [pow_succ] at hpow; omega) hnone hex_mid
      · have hnone_mid : ¬ ∃ e ∈ F, e ∉ found ∧ e.1 ∈ A ∧ e.2 ∈ A :=
          fun h => hlt ((edgeCount_lt_iff hsub A).mpr h)
        have hmid_lt_hi : mid < hi := by
          by_contra hge
          have hme : mid = hi := by omega
          exact hnone_mid (by simpa [A, hme] using hex)
        simp only [hlt, ↓reduceIte]
        exact ih (mid + 1) hi (by omega) (by omega) (by omega) hhi (by rw [pow_succ] at hpow; omega) hnone_mid hex

lemma runState_findL {p t : ℕ} (M F : Finset (Fin p × Fin p)) (q : ℕ)
    (C : Fin t → Finset (Fin p)) (L : ℕ)
    (ans : Finset (Fin p × Fin p) → (Finset (Fin p) × Finset (Fin p)) → ℕ)
    (hdec : ∀ A, decodeCount M q A (ans F (A, ∅)) = edgeCount F A)
    (hFlt : ∀ e ∈ F, e.1 < e.2)
    (found : Finset (Fin p × Fin p)) (hsub : found ⊆ F)
    (counts : List ℕ) (blk : Fin t) (R : ℕ) (hR : R < (blockVerts C blk).length)
    (hnoneR : ¬ ∃ e ∈ F, e ∉ found ∧ e.1 ∈ prefSet (blockVerts C blk) R ∧ e.2 ∈ prefSet (blockVerts C blk) R) :
    ∀ (steps lo hi : ℕ), 1 ≤ steps → lo ≤ hi → hi < R → hi - lo < 2 ^ steps →
      (∃ j : Fin (blockVerts C blk).length, lo ≤ j.val ∧ j.val ≤ hi ∧
        ((blockVerts C blk).get j, (blockVerts C blk).get ⟨R, hR⟩) ∈ F ∧
        ((blockVerts C blk).get j, (blockVerts C blk).get ⟨R, hR⟩) ∉ found) →
      ∃ e ∈ F, e ∉ found ∧
        runState M q C L ans F steps (St.findL found counts blk R lo hi steps) =
          pickNext C L (insert e found) counts := by
  intro steps
  induction steps with
  | zero => intro _ _ h; omega
  | succ steps ih =>
    intro lo hi _ hle hhi hpow hex
    let verts := blockVerts C blk
    let mid := (lo + hi) / 2
    let A := sliceSet verts R lo mid
    have hlt_branch : edgeCount found A < edgeCount F A →
        ∃ j : Fin verts.length, lo ≤ j.val ∧ j.val ≤ mid ∧
          (verts.get j, verts.get ⟨R, hR⟩) ∈ F ∧ (verts.get j, verts.get ⟨R, hR⟩) ∉ found := by
      intro hlt
      rcases (edgeCount_lt_iff hsub A).mp hlt with ⟨e, heF, henf, he1A, he2A⟩
      have h1m := (mem_sliceSet_iff verts R lo mid hR (by omega) e.1).mp he1A
      have h2m := (mem_sliceSet_iff verts R lo mid hR (by omega) e.2).mp he2A
      rcases h1m with h1R | ⟨j1, hj1lo, hj1hi, hj1eq⟩
      · rcases h2m with h2R | ⟨j2, hj2lo, hj2hi, hj2eq⟩
        · have := hFlt e heF; rw [h1R, h2R] at this; exact absurd this (lt_irrefl _)
        · have hlt2 := blockVerts_strict C blk j2.isLt hR (by omega)
          have := hFlt e heF; rw [h1R, ← hj2eq] at this; exact absurd (lt_trans this hlt2) (lt_irrefl _)
      · rcases h2m with h2R | ⟨j2, hj2lo, hj2hi, hj2eq⟩
        · refine ⟨j1, hj1lo, hj1hi, ?_, ?_⟩
          · have heq : e = (verts.get j1, verts.get ⟨R, hR⟩) := Prod.ext hj1eq.symm h2R
            exact heq ▸ heF
          · have heq : e = (verts.get j1, verts.get ⟨R, hR⟩) := Prod.ext hj1eq.symm h2R
            exact heq ▸ henf
        · exfalso
          apply hnoneR
          refine ⟨e, heF, henf, ?_, ?_⟩
          · exact (mem_prefSet_iff verts R e.1).mpr ⟨j1, by omega, hj1eq⟩
          · exact (mem_prefSet_iff verts R e.2).mpr ⟨j2, by omega, hj2eq⟩
    have hge_branch : ¬ (edgeCount found A < edgeCount F A) →
        ∃ j : Fin verts.length, mid + 1 ≤ j.val ∧ j.val ≤ hi ∧
          (verts.get j, verts.get ⟨R, hR⟩) ∈ F ∧ (verts.get j, verts.get ⟨R, hR⟩) ∉ found := by
      intro hlt
      have hnone_mid : ¬ ∃ e ∈ F, e ∉ found ∧ e.1 ∈ A ∧ e.2 ∈ A :=
        fun h => hlt ((edgeCount_lt_iff hsub A).mpr h)
      rcases hex with ⟨j, hjlo, hjhi, hjF, hjnf⟩
      have hjgt : mid < j.val := by
        by_contra hle_m
        apply hnone_mid
        refine ⟨(verts.get j, verts.get ⟨R, hR⟩), hjF, hjnf, ?_, ?_⟩
        · exact (mem_sliceSet_iff verts R lo mid hR (by omega) _).mpr (Or.inr ⟨j, hjlo, by omega, rfl⟩)
        · exact (mem_sliceSet_iff verts R lo mid hR (by omega) _).mpr (Or.inl rfl)
      exact ⟨j, by omega, hjhi, hjF, hjnf⟩
    cases steps with
    | zero =>
      have hstep : advance M q C L (St.findL found counts blk R lo hi 1)
          (ans F (queryOf C (St.findL found counts blk R lo hi 1))) =
          let lo' := if edgeCount found A < edgeCount F A then lo else mid + 1
          if hR' : R < verts.length then
            if hL : lo' < verts.length then
              pickNext C L (insert (verts.get ⟨lo', hL⟩, verts.get ⟨R, hR'⟩) found) counts
            else St.done found
          else St.done found := by
        simp only [advance, queryOf, hdec, mid, A, verts]
      rw [runState, hstep, runState]
      by_cases hlt : edgeCount found A < edgeCount F A
      · rcases hlt_branch hlt with ⟨j, hjlo, hjhi, hjF, hjnf⟩
        have hmid_eq : mid = lo := by simp at hpow; omega
        have hjeq : j.val = lo := by omega
        have hL : lo < verts.length := by omega
        have hjfin : j = ⟨lo, hL⟩ := Fin.ext hjeq
        subst hjfin
        refine ⟨(verts.get ⟨lo, hL⟩, verts.get ⟨R, hR⟩), hjF, hjnf, ?_⟩
        simp [hlt, hR, hL, verts]
      · rcases hge_branch hlt with ⟨j, hjlo, hjhi, hjF, hjnf⟩
        have hhi_eq : mid + 1 = hi := by simp at hpow; omega
        have hjeq : j.val = hi := by omega
        have hL : hi < verts.length := by omega
        have hjfin : j = ⟨hi, hL⟩ := Fin.ext hjeq
        subst hjfin
        refine ⟨(verts.get ⟨hi, hL⟩, verts.get ⟨R, hR⟩), hjF, hjnf, ?_⟩
        simp [hlt, hR, hL, hhi_eq, verts]
    | succ k =>
      have hstep : advance M q C L (St.findL found counts blk R lo hi (k + 2))
          (ans F (queryOf C (St.findL found counts blk R lo hi (k + 2)))) =
          let lo' := if edgeCount found A < edgeCount F A then lo else mid + 1
          let hi' := if edgeCount found A < edgeCount F A then mid else hi
          St.findL found counts blk R lo' hi' (k + 1) := by
        simp only [advance, queryOf, hdec, mid, A, verts]
      rw [runState, hstep]
      by_cases hlt : edgeCount found A < edgeCount F A
      · simp only [hlt, ↓reduceIte]
        exact ih lo mid (by omega) (by omega) (by omega) (by rw [pow_succ] at hpow; omega) (hlt_branch hlt)
      · simp only [hlt, ↓reduceIte]
        rcases hge_branch hlt with ⟨j, hjlo, hjhi, hjF, hjnf⟩
        exact ih (mid + 1) hi (by omega) (by omega) hhi (by rw [pow_succ] at hpow; omega) ⟨j, hjlo, hjhi, hjF, hjnf⟩

lemma runState_round {p t b : ℕ} (M F : Finset (Fin p × Fin p)) (q : ℕ)
    (C : Fin t → Finset (Fin p)) (hb2 : 2 ≤ b) (hCb : ∀ i, (C i).card ≤ b)
    (hcover : ∀ e ∈ F, ∃ i, e.1 ∈ C i ∧ e.2 ∈ C i)
    (hFlt : ∀ e ∈ F, e.1 < e.2)
    (ans : Finset (Fin p × Fin p) → (Finset (Fin p) × Finset (Fin p)) → ℕ)
    (hdec : ∀ A, decodeCount M q A (ans F (A, ∅)) = edgeCount F A)
    (counts : List ℕ) (hcounts : ∀ i : Fin t, counts.getD i.val 0 = edgeCount F (C i))
    (found : Finset (Fin p × Fin p)) (hsub : found ⊆ F) :
    let L := 1 + Nat.log2 (b - 1)
    (found = F ∧ runState M q C L ans F (2 * L) (pickNext C L found counts) = St.done F) ∨
    (∃ e ∈ F, e ∉ found ∧
      runState M q C L ans F (2 * L) (pickNext C L found counts) = pickNext C L (insert e found) counts) := by
  intro L
  have hLpos : 1 ≤ L := by omega
  have hpowL : b - 1 < 2 ^ L := by
    have hne : b - 1 ≠ 0 := by omega
    exact (Nat.log2_lt hne).mp (by omega)
  by_cases hdone : found = F
  · left
    refine ⟨hdone, ?_⟩
    subst hdone
    have hpick : pickNext C L found counts = St.done found := by
      unfold pickNext
      have hfind : (List.finRange t).find?
          (fun i => decide (edgeCount found (C i) < counts.getD i.val 0 ∧ 2 ≤ (C i).card)) = none := by
        rw [List.find?_eq_none]
        intro i _
        simp only [hcounts i, lt_irrefl, false_and, decide_false, Bool.false_eq_true, not_false_eq_true]
      rw [hfind]
    rw [hpick, runState_done]
  · right
    have hss : found ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hdone⟩
    rcases Finset.exists_of_ssubset hss with ⟨e0, he0F, he0nf⟩
    rcases hcover e0 he0F with ⟨i0, hi01, hi02⟩
    have hi0_ok : edgeCount found (C i0) < counts.getD i0.val 0 ∧ 2 ≤ (C i0).card := by
      refine ⟨?_, ?_⟩
      · rw [hcounts i0]
        exact (edgeCount_lt_iff hsub (C i0)).mpr ⟨e0, he0F, he0nf, hi01, hi02⟩
      · have hne : e0.1 ≠ e0.2 := ne_of_lt (hFlt e0 he0F)
        have hpair : ({e0.1, e0.2} : Finset (Fin p)) ⊆ C i0 := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hpair
        rw [Finset.card_pair hne] at hc
        exact hc
    have hsome : ∃ blk, (List.finRange t).find?
        (fun i => decide (edgeCount found (C i) < counts.getD i.val 0 ∧ 2 ≤ (C i).card)) = some blk := by
      cases h : (List.finRange t).find?
          (fun i => decide (edgeCount found (C i) < counts.getD i.val 0 ∧ 2 ≤ (C i).card)) with
      | some blk => exact ⟨blk, rfl⟩
      | none =>
        exfalso
        have hnone := List.find?_eq_none.mp h i0 (List.mem_finRange i0)
        exact hnone (decide_eq_true hi0_ok)
    rcases hsome with ⟨blk, hblk⟩
    have hblk_ok : edgeCount found (C blk) < counts.getD blk.val 0 ∧ 2 ≤ (C blk).card := by
      have h := List.find?_some hblk
      simp only [decide_eq_true_eq] at h
      exact h
    have hpick : pickNext C L found counts = St.findR found counts blk 1 ((C blk).card - 1) L := by
      unfold pickNext; rw [hblk]
    rw [hpick, two_mul, runState_add]
    have hvlen : (blockVerts C blk).length = (C blk).card := blockVerts_length C blk
    have hnone1 : ¬ ∃ e ∈ F, e ∉ found ∧ e.1 ∈ prefSet (blockVerts C blk) 1 ∧ e.2 ∈ prefSet (blockVerts C blk) 1 := by
      rintro ⟨e, heF, _, h1, h2⟩
      rcases (mem_prefSet_iff _ 1 _).mp h1 with ⟨j1, hj1, hj1eq⟩
      rcases (mem_prefSet_iff _ 1 _).mp h2 with ⟨j2, hj2, hj2eq⟩
      have hj : j1 = j2 := Fin.ext (by omega)
      have heq : e.1 = e.2 := by rw [← hj1eq, ← hj2eq, hj]
      exact ne_of_lt (hFlt e heF) heq
    have hex_full : ∃ e ∈ F, e ∉ found ∧
        e.1 ∈ prefSet (blockVerts C blk) ((C blk).card - 1 + 1) ∧
        e.2 ∈ prefSet (blockVerts C blk) ((C blk).card - 1 + 1) := by
      have hlt : edgeCount found (C blk) < edgeCount F (C blk) := by
        rw [← hcounts blk]; exact hblk_ok.1
      rcases (edgeCount_lt_iff hsub (C blk)).mp hlt with ⟨e, heF, henf, h1, h2⟩
      have hpref_all : prefSet (blockVerts C blk) ((C blk).card - 1 + 1) = C blk := by
        ext v
        have hlen_eq : (C blk).card - 1 + 1 = (blockVerts C blk).length := by rw [hvlen]; omega
        rw [hlen_eq, prefSet, List.take_length, List.mem_toFinset, mem_blockVerts]
      rw [hpref_all]
      exact ⟨e, heF, henf, h1, h2⟩
    have hCblk_le : (C blk).card ≤ b := hCb blk
    rcases runState_findR M F q C L ans hdec found hsub counts blk L 1 ((C blk).card - 1)
        hLpos le_rfl (by omega) (by omega) (by omega) hnone1 hex_full with
      ⟨R, hR1, hRlt, hnoneR, hexR, hrunR⟩
    rw [hrunR]

    rcases hexR with ⟨e, heF, henf, he1, he2⟩
    rcases (mem_prefSet_iff _ (R + 1) _).mp he1 with ⟨j1, hj1, hj1eq⟩
    rcases (mem_prefSet_iff _ (R + 1) _).mp he2 with ⟨j2, hj2, hj2eq⟩
    have hj1lt2 : j1.val < j2.val := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
      · have : j1 = j2 := Fin.ext heq.symm
        have : e.1 = e.2 := by rw [← hj1eq, ← hj2eq, this]
        exact ne_of_lt (hFlt e heF) this
      · have hlt' := blockVerts_strict C blk j2.isLt j1.isLt hgt
        rw [hj1eq, hj2eq] at hlt'
        exact absurd (lt_trans (hFlt e heF) hlt') (lt_irrefl _)
    have hj2eqR : j2.val = R := by
      by_contra hne
      apply hnoneR
      exact ⟨e, heF, henf,
        (mem_prefSet_iff _ R _).mpr ⟨j1, by omega, hj1eq⟩,
        (mem_prefSet_iff _ R _).mpr ⟨j2, by omega, hj2eq⟩⟩
    have hj2fin : j2 = ⟨R, hRlt⟩ := Fin.ext hj2eqR
    have he_eq : e = ((blockVerts C blk).get j1, (blockVerts C blk).get ⟨R, hRlt⟩) :=
      Prod.ext hj1eq.symm (by rw [← hj2fin, hj2eq])
    have hexL : ∃ j : Fin (blockVerts C blk).length, 0 ≤ j.val ∧ j.val ≤ R - 1 ∧
        ((blockVerts C blk).get j, (blockVerts C blk).get ⟨R, hRlt⟩) ∈ F ∧
        ((blockVerts C blk).get j, (blockVerts C blk).get ⟨R, hRlt⟩) ∉ found :=
      ⟨j1, Nat.zero_le _, by omega, he_eq ▸ heF, he_eq ▸ henf⟩
    exact runState_findL M F q C L ans hdec hFlt found hsub counts blk R hRlt hnoneR
      L 0 (R - 1) hLpos (Nat.zero_le _) (by omega) (by omega) hexL

lemma runState_rounds {p t b : ℕ} (M F : Finset (Fin p × Fin p)) (q : ℕ)
    (C : Fin t → Finset (Fin p)) (hb2 : 2 ≤ b) (hCb : ∀ i, (C i).card ≤ b)
    (hcover : ∀ e ∈ F, ∃ i, e.1 ∈ C i ∧ e.2 ∈ C i)
    (hFlt : ∀ e ∈ F, e.1 < e.2)
    (ans : Finset (Fin p × Fin p) → (Finset (Fin p) × Finset (Fin p)) → ℕ)
    (hdec : ∀ A, decodeCount M q A (ans F (A, ∅)) = edgeCount F A)
    (counts : List ℕ) (hcounts : ∀ i : Fin t, counts.getD i.val 0 = edgeCount F (C i)) :
    let L := 1 + Nat.log2 (b - 1)
    ∀ (m : ℕ) (found : Finset (Fin p × Fin p)), found ⊆ F → F.card - found.card ≤ m →
      (runState M q C L ans F (2 * m * L) (pickNext C L found counts)).foundSet = F := by
  intro L m
  induction m with
  | zero =>
    intro found hsub hdiff
    have hcard : found.card = F.card := by
      have := Finset.card_le_card hsub; omega
    have heq : found = F := Finset.eq_of_subset_of_card_le hsub (by omega)
    subst heq
    have hpick : pickNext C L found counts = St.done found := by
      unfold pickNext
      have hfind : (List.finRange t).find?
          (fun i => decide (edgeCount found (C i) < counts.getD i.val 0 ∧ 2 ≤ (C i).card)) = none := by
        rw [List.find?_eq_none]
        intro i _
        simp only [hcounts i, lt_irrefl, false_and, decide_false, Bool.false_eq_true, not_false_eq_true]
      rw [hfind]
    simp [hpick, runState, St.foundSet]
  | succ m ih =>
    intro found hsub hdiff
    have hsplit : 2 * (m + 1) * L = 2 * L + 2 * m * L := by ring
    rw [hsplit, runState_add]
    rcases runState_round M F q C hb2 hCb hcover hFlt ans hdec counts hcounts found hsub with
      ⟨rfl, hdone⟩ | ⟨e, heF, henf, hnext⟩
    · rw [hdone, runState_done]; rfl
    · rw [hnext]
      have hsub' : insert e found ⊆ F := Finset.insert_subset_iff.mpr ⟨heF, hsub⟩
      have hcard' : (insert e found).card = found.card + 1 := Finset.card_insert_of_notMem henf
      exact ih (insert e found) hsub' (by omega)

lemma ans_singleton_ne_iff_any {p : ℕ} (M : Finset (Fin p × Fin p)) (q : ℕ) (hq2 : 2 ≤ q)
    (e : Fin p × Fin p) (heM : e ∈ M) (he : e.1 < e.2)
    (a : Finset (Fin p) × Finset (Fin p)) (hdisj : Disjoint a.1 a.2)
    (d1 : ∀ X : Finset (Fin p), Decidable (a.1 ⊆ X ∧ Disjoint a.2 X))
    (d2 : ∀ (e' : Fin p × Fin p) (X : Finset (Fin p)), Decidable (e'.1 ∈ X ↔ e'.2 ∈ X)) :
    ((@Finset.filter (Finset (Fin p)) (fun X => a.1 ⊆ X ∧ Disjoint a.2 X) d1 Finset.univ).sum
        (fun X => q ^ (M.card - ({e} : Finset (Fin p × Fin p)).card) *
          ({e} : Finset (Fin p × Fin p)).prod (fun e' => @ite ℕ (e'.1 ∈ X ↔ e'.2 ∈ X) (d2 e' X) (q + 1) (q - 1))) ≠
     (@Finset.filter (Finset (Fin p)) (fun X => a.1 ⊆ X ∧ Disjoint a.2 X) d1 Finset.univ).sum
        (fun X => q ^ (M.card - (∅ : Finset (Fin p × Fin p)).card) *
          (∅ : Finset (Fin p × Fin p)).prod (fun e' => @ite ℕ (e'.1 ∈ X ↔ e'.2 ∈ X) (d2 e' X) (q + 1) (q - 1)))) ↔
    ((e.1 ∈ a.1 ∨ e.1 ∈ a.2) ∧ (e.2 ∈ a.1 ∨ e.2 ∈ a.2)) := by
  have hiff := ans_singleton_ne_iff M q hq2 e heM he a hdisj
  dsimp only at hiff
  have hcongr : ∀ F : Finset (Fin p × Fin p),
      (@Finset.filter (Finset (Fin p)) (fun X => a.1 ⊆ X ∧ Disjoint a.2 X) d1 Finset.univ).sum
        (fun X => q ^ (M.card - F.card) *
          F.prod (fun e' => @ite ℕ (e'.1 ∈ X ↔ e'.2 ∈ X) (d2 e' X) (q + 1) (q - 1))) =
      (Finset.univ.filter (fun X : Finset (Fin p) => a.1 ⊆ X ∧ Disjoint a.2 X)).sum
        (fun X => q ^ (M.card - F.card) *
          F.prod (fun e' => if (e'.1 ∈ X ↔ e'.2 ∈ X) then q + 1 else q - 1)) := by
    intro F
    refine Finset.sum_congr (by ext X; simp) fun X _ => ?_
    congr 1
  rw [hcongr {e}, hcongr ∅]
  simp only [Finset.mem_union] at hiff
  convert hiff

end PEqualNP.Outside.L_lib_1834

theorem PEqualNP.Outside.L_lib_1834 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p b s t q : Nat), 2 ≤ b → 2 ≤ q →
let V := Fin p
let Mask := Finset V
let Edge := V × V
let Probe := Mask × Mask
let E := (Finset.univ : Finset Edge).filter (fun e => e.1 < e.2)
∀ M : Finset Edge, M ⊆ E → Nat.choose M.card 2 + M.card ≤ q →
let mass := fun (F : Finset Edge) (X : Mask) =>
  q^(M.card-F.card) * F.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then q+1 else q-1)
let ans := fun (F : Finset Edge) (a : Probe) =>
  (Finset.univ.filter (fun X => a.1 ⊆ X ∧ Disjoint a.2 X)).sum (mass F)
let trace := fun (ask : List Nat → Probe) (F : Finset Edge) (z : List Nat) =>
  ∀ i : Fin z.length, z.get i = ans F (ask (z.take i.val))
let K := t+2*s*(1+Nat.log2 (b-1))
(∀ C : Fin t → Mask, (∀ i, (C i).card ≤ b) →
  (∀ e ∈ M, ∃ i, e.1 ∈ C i ∧ e.2 ∈ C i) →
  ∃ (ask : List Nat → Probe) (out : List Nat → Finset Edge),
    (∀ z, (ask z).2 = ∅ ∧ (ask z).1.card ≤ b ∧
      ((ask z).1 = ∅ ∨ ∃ i, (ask z).1 ⊆ C i)) ∧
    ∀ F ⊆ M, F.card ≤ s →
      (∃ z : List Nat, z.length = K ∧ trace ask F z) ∧
      (∀ z : List Nat, z.length = K → trace ask F z → out z = F)) ∧
(∀ Q : Finset Probe, (∀ a ∈ Q, Disjoint a.1 a.2 ∧ (a.1 ∪ a.2).card ≤ b) →
  ((∀ e ∈ M, ∃ a ∈ Q, ans {e} a ≠ ans ∅ a) ↔
   (∀ e ∈ M, ∃ a ∈ Q, e.1 ∈ a.1 ∪ a.2 ∧ e.2 ∈ a.1 ∪ a.2)))) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro p b s t q hb2 hq2
  intro V Mask Edge Probe E M hME hMq mass ans trace K
  have hMlt : ∀ e ∈ M, e.1 < e.2 := fun e he => (Finset.mem_filter.mp (hME he)).2
  constructor
  · intro C hCb hcover
    let L := 1 + Nat.log2 (b - 1)
    let ask : List ℕ → Probe := fun z =>
      PEqualNP.Outside.L_lib_1834.queryOf C (PEqualNP.Outside.L_lib_1834.stateOf M q C L z)
    let out : List ℕ → Finset Edge := fun z =>
      (PEqualNP.Outside.L_lib_1834.stateOf M q C L z).foundSet
    refine ⟨ask, out, ?_, ?_⟩
    · intro z
      exact PEqualNP.Outside.L_lib_1834.queryOf_valid C hCb _
    · intro F hFM hFs
      have hFlt : ∀ e ∈ F, e.1 < e.2 := fun e he => hMlt e (hFM he)
      have hFcov : ∀ e ∈ F, ∃ i, e.1 ∈ C i ∧ e.2 ∈ C i := fun e he => hcover e (hFM he)
      have hdec : ∀ A, PEqualNP.Outside.L_lib_1834.decodeCount M q A (ans F (A, ∅)) =
          PEqualNP.Outside.L_lib_1834.edgeCount F A := by
        intro A
        have hdeq := PEqualNP.Outside.L_lib_1834.decodeCount_eq M F A q hq2 hMlt hMq hFM
        dsimp only at hdeq
        rw [← hdeq]
        congr 1
        dsimp only [ans, mass]
        refine Finset.sum_congr (by ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]; intro _; exact Finset.disjoint_empty_left X) fun X _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun e _ => ?_
        by_cases h : e.1 ∈ X ↔ e.2 ∈ X <;> simp [h]
      constructor
      · refine ⟨PEqualNP.Outside.L_lib_1834.runTrace ans ask F K,
          PEqualNP.Outside.L_lib_1834.runTrace_length ans ask F K,
          PEqualNP.Outside.L_lib_1834.runTrace_trace ans ask F K⟩
      · intro z hzlen hztr
        have hzeq := PEqualNP.Outside.L_lib_1834.trace_unique ans ask F K z hzlen hztr
        subst hzeq
        dsimp only [out]
        rw [PEqualNP.Outside.L_lib_1834.stateOf_runTrace]
        dsimp only [K]
        rw [PEqualNP.Outside.L_lib_1834.runState_add]
        rcases PEqualNP.Outside.L_lib_1834.runState_scan M F q C L ans hdec with ⟨counts, hcounts, hscan⟩
        rw [hscan]
        exact PEqualNP.Outside.L_lib_1834.runState_rounds M F q C hb2 hCb hFcov hFlt ans hdec
          counts hcounts s ∅ (Finset.empty_subset F) (by simp [hFs])
  · intro Q hQ
    have hiff_all : ∀ e ∈ M, ∀ a ∈ Q,
        (ans {e} a ≠ ans ∅ a) ↔ (e.1 ∈ a.1 ∪ a.2 ∧ e.2 ∈ a.1 ∪ a.2) := by
      intro e heM a haQ
      have hiff := PEqualNP.Outside.L_lib_1834.ans_singleton_ne_iff_any M q hq2 e heM (hMlt e heM) a (hQ a haQ).1
        (fun X => Classical.propDecidable _) (fun e' X => Classical.propDecidable _)
      rw [Finset.mem_union, Finset.mem_union]
      exact hiff
    constructor
    · intro h e heM
      rcases h e heM with ⟨a, haQ, hne⟩
      exact ⟨a, haQ, (hiff_all e heM a haQ).mp hne⟩
    · intro h e heM
      rcases h e heM with ⟨a, haQ, hmem⟩
      exact ⟨a, haQ, (hiff_all e heM a haQ).mpr hmem⟩

