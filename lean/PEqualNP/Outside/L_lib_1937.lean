import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PEqualNP.Outside.L_lib_1937

open Classical

def order {n : ℕ} (R : Fin (n + 2) → Fin (n + 2) → Prop) : Prop :=
  (∀ u, R u u) ∧ (∀ u v w, R u v → R v w → R u w) ∧ (∀ u v, R u v → R v u → u = v)

def ideal {n : ℕ} (R : Fin (n + 2) → Fin (n + 2) → Prop) (S : Finset (Fin (n + 2))) : Prop :=
  ∀ v ∈ S, ∀ u, R u v → u ∈ S

noncomputable def cellSet {n : ℕ} (R : Fin (n + 2) → Fin (n + 2) → Prop) (x y : Fin (n + 2))
    (a b : Bool) : Finset (Finset (Fin (n + 2))) :=
  (Finset.univ : Finset (Finset (Fin (n + 2)))).filter
    (fun S => ideal R S ∧ (x ∈ S ↔ a = true) ∧ (y ∈ S ↔ b = true))

noncomputable def cell {n : ℕ} (R : Fin (n + 2) → Fin (n + 2) → Prop) (x y : Fin (n + 2))
    (a b : Bool) : ℕ :=
  (cellSet R x y a b).card

def eqCase {n : ℕ} (R : Fin (n + 2) → Fin (n + 2) → Prop) (x y : Fin (n + 2)) : Prop :=
  min (cell R x y true true) (cell R x y false false) = 2 ^ (n / 2) * cell R x y true false

def antichain {n : ℕ} (R : Fin (n + 2) → Fin (n + 2) → Prop) (S : Finset (Fin (n + 2))) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, R u v → u = v

noncomputable def loSet {n : ℕ} (R : Fin (n + 2) → Fin (n + 2) → Prop) (x : Fin (n + 2)) :
    Finset (Fin (n + 2)) :=
  (Finset.univ : Finset (Fin (n + 2))).filter (fun v => v ≠ x ∧ R v x)

noncomputable def hiSet {n : ℕ} (R : Fin (n + 2) → Fin (n + 2) → Prop) (y : Fin (n + 2)) :
    Finset (Fin (n + 2)) :=
  (Finset.univ : Finset (Fin (n + 2))).filter (fun v => v ≠ y ∧ R y v)

theorem fiber_card_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (f : α → β) (K : ℕ)
    (hmaps : ∀ a ∈ A, f a ∈ B)
    (hfib : ∀ b ∈ B, (A.filter (fun a => f a = b)).card ≤ K) :
    A.card ≤ K * B.card := by
  have hbi : A = B.biUnion (fun b => A.filter (fun a => f a = b)) := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro ha; exact ⟨f a, hmaps a ha, ha, rfl⟩
    · rintro ⟨_, _, ha, _⟩; exact ha
  have hdisj : Set.PairwiseDisjoint (B : Set β) (fun b => A.filter (fun a => f a = b)) := by
    intro b1 _ b2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  calc A.card = (B.biUnion (fun b => A.filter (fun a => f a = b))).card := by rw [← hbi]
    _ = ∑ b ∈ B, (A.filter (fun a => f a = b)).card := Finset.card_biUnion hdisj
    _ ≤ ∑ _b ∈ B, K := Finset.sum_le_sum hfib
    _ = K * B.card := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_comm]

theorem fiber_card_eq_of_total {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (f : α → β) (K : ℕ)
    (hmaps : ∀ a ∈ A, f a ∈ B)
    (hfib : ∀ b ∈ B, (A.filter (fun a => f a = b)).card ≤ K)
    (heq : A.card = K * B.card) :
    ∀ b ∈ B, (A.filter (fun a => f a = b)).card = K := by
  have hbi : A = B.biUnion (fun b => A.filter (fun a => f a = b)) := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro ha; exact ⟨f a, hmaps a ha, ha, rfl⟩
    · rintro ⟨_, _, ha, _⟩; exact ha
  have hdisj : Set.PairwiseDisjoint (B : Set β) (fun b => A.filter (fun a => f a = b)) := by
    intro b1 _ b2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsum : ∑ b ∈ B, (A.filter (fun a => f a = b)).card = ∑ _b ∈ B, K := by
    rw [← Finset.card_biUnion hdisj, ← hbi, heq, Finset.sum_const_nat (fun _ _ => rfl), mul_comm]
  intro b0 hb0
  have hsplit1 := Finset.add_sum_erase B (fun b => (A.filter (fun a => f a = b)).card) hb0
  have hsplit2 := Finset.add_sum_erase B (fun _ => K) hb0
  have hrest : ∑ b ∈ B.erase b0, (A.filter (fun a => f a = b)).card ≤ ∑ _b ∈ B.erase b0, K :=
    Finset.sum_le_sum (fun b hb => hfib b (Finset.mem_of_mem_erase hb))
  have hle0 := hfib b0 hb0
  omega

theorem part1 (n : ℕ) (R : Fin (n + 2) → Fin (n + 2) → Prop) (x y : Fin (n + 2))
    (hord : order R) (hnyx : ¬ R y x) :
    min (cell R x y true true) (cell R x y false false) ≤ 2 ^ (n / 2) * cell R x y true false ∧
    (n % 2 = 0 → (eqCase R x y ↔
      (loSet R x).card = n / 2 ∧ (hiSet R y).card = n / 2 ∧
      antichain R (loSet R x) ∧ antichain R (hiSet R y))) := by
  obtain ⟨hrefl, htrans, hanti⟩ := hord
  let lo := loSet R x
  let hi := hiSet R y
  have hxy : x ≠ y := fun h => hnyx (h ▸ hrefl x)
  have hx_not_lo : x ∉ lo := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hy_not_lo : y ∉ lo := fun h => hnyx (Finset.mem_filter.mp h).2.2
  have hx_not_hi : x ∉ hi := fun h => hnyx (Finset.mem_filter.mp h).2.2
  have hy_not_hi : y ∉ hi := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hlohi_disj : Disjoint lo hi := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hnyx (htrans y v x (Finset.mem_filter.mp hv2).2.2 (Finset.mem_filter.mp hv1).2.2)
  have hcard_sum : lo.card + hi.card ≤ n := by
    have hdisj1 : Disjoint ({x, y} : Finset (Fin (n + 2))) (lo ∪ hi) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact hx_not_lo h
      · exact hx_not_hi h
      · exact hy_not_lo h
      · exact hy_not_hi h
    have hle : ({x, y} ∪ (lo ∪ hi) : Finset (Fin (n + 2))).card ≤ (Finset.univ : Finset (Fin (n + 2))).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_pair hxy,
        Finset.card_union_of_disjoint hlohi_disj, Finset.card_univ, Fintype.card_fin] at hle
    omega

  let I11 := cellSet R x y true true
  let I00 := cellSet R x y false false
  let I10 := cellSet R x y true false

  let T0 : Finset (Fin (n + 2)) := insert x lo
  have hT0_mem : T0 ∈ I10 := by
    dsimp only [I10, cellSet]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro v hv u huv
      rcases Finset.mem_insert.mp hv with hvx | hvlo
      · rw [hvx] at huv
        by_cases hux : u = x
        · exact hux ▸ Finset.mem_insert_self x lo
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux, huv⟩)
      · have hvx := (Finset.mem_filter.mp hvlo).2.2
        have hux_r := htrans u v x huv hvx
        by_cases hux : u = x
        · exact hux ▸ Finset.mem_insert_self x lo
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux, hux_r⟩)
    · simp [T0]
    · simp only [T0, Finset.mem_insert, Bool.false_eq_true, iff_false, not_or]
      exact ⟨hxy.symm, hy_not_lo⟩
  have hI10_pos : 0 < I10.card := Finset.card_pos.mpr ⟨T0, hT0_mem⟩

  let Phi : Finset (Fin (n + 2)) → Finset (Fin (n + 2)) := fun S => S \ insert y hi
  have hPhi_maps : ∀ S ∈ I11, Phi S ∈ I10 := by
    intro S hS
    have hS' := (Finset.mem_filter.mp hS).2
    dsimp only [I10, cellSet]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro v hv u huv
      have hv' := Finset.mem_sdiff.mp hv
      refine Finset.mem_sdiff.mpr ⟨hS'.1 v hv'.1 u huv, ?_⟩
      intro hu
      apply hv'.2
      rcases Finset.mem_insert.mp hu with huy | huhi
      · rw [huy] at huv
        by_cases hvy : v = y
        · exact hvy ▸ Finset.mem_insert_self y hi
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy, huv⟩)
      · have hyv := htrans y u v (Finset.mem_filter.mp huhi).2.2 huv
        by_cases hvy : v = y
        · exact hvy ▸ Finset.mem_insert_self y hi
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy, hyv⟩)
    · simp only [Phi, Finset.mem_sdiff, Finset.mem_insert, iff_true]
      exact ⟨hS'.2.1.mpr rfl, by push Not; exact ⟨hxy, hx_not_hi⟩⟩
    · simp only [Phi, Finset.mem_sdiff, Finset.mem_insert, true_or, not_true_eq_false, and_false,
        Bool.false_eq_true]

  have hPhi_inj : ∀ T ∈ I10, Set.InjOn (fun S : Finset (Fin (n + 2)) => S ∩ hi)
      ((I11.filter (fun S => Phi S = T) : Finset _) : Set _) := by
    intro T _ S1 h1 S2 h2 heq
    have h1' := Finset.mem_filter.mp h1
    have h2' := Finset.mem_filter.mp h2
    have h1S := (Finset.mem_filter.mp h1'.1).2
    have h2S := (Finset.mem_filter.mp h2'.1).2
    ext v
    by_cases hvy : v = y
    · subst hvy; exact ⟨fun _ => h2S.2.2.mpr rfl, fun _ => h1S.2.2.mpr rfl⟩
    · by_cases hvhi : v ∈ hi
      · have h1i : v ∈ S1 ∩ hi ↔ v ∈ S1 := by simp [hvhi]
        have h2i : v ∈ S2 ∩ hi ↔ v ∈ S2 := by simp [hvhi]
        dsimp only at heq
        rw [← h1i, ← h2i, heq]
      · have hv_not : v ∉ insert y hi := by simp [hvy, hvhi]
        have h1p : v ∈ Phi S1 ↔ v ∈ S1 := by simp [Phi, hv_not]
        have h2p : v ∈ Phi S2 ↔ v ∈ S2 := by simp [Phi, hv_not]
        rw [← h1p, ← h2p, h1'.2, h2'.2]

  have hPhi_fib : ∀ T ∈ I10, (I11.filter (fun S => Phi S = T)).card ≤ 2 ^ hi.card := by
    intro T hT
    calc (I11.filter (fun S => Phi S = T)).card
        = ((I11.filter (fun S => Phi S = T)).image (fun S => S ∩ hi)).card :=
            (Finset.card_image_of_injOn (hPhi_inj T hT)).symm
      _ ≤ hi.powerset.card := Finset.card_le_card (fun A hA => by
            rcases Finset.mem_image.mp hA with ⟨S, _, rfl⟩
            exact Finset.mem_powerset.mpr Finset.inter_subset_right)
      _ = 2 ^ hi.card := Finset.card_powerset hi

  have hI11_le : I11.card ≤ 2 ^ hi.card * I10.card :=
    fiber_card_bound I11 I10 Phi (2 ^ hi.card) hPhi_maps hPhi_fib

  let Psi : Finset (Fin (n + 2)) → Finset (Fin (n + 2)) := fun S => S ∪ insert x lo
  have hPsi_maps : ∀ S ∈ I00, Psi S ∈ I10 := by
    intro S hS
    have hS' := (Finset.mem_filter.mp hS).2
    dsimp only [I10, cellSet]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro v hv u huv
      rcases Finset.mem_union.mp hv with hvS | hvx
      · exact Finset.mem_union_left _ (hS'.1 v hvS u huv)
      · apply Finset.mem_union_right
        rcases Finset.mem_insert.mp hvx with hveq | hvlo
        · rw [hveq] at huv
          by_cases hux : u = x
          · exact hux ▸ Finset.mem_insert_self x lo
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux, huv⟩)
        · have hux_r := htrans u v x huv (Finset.mem_filter.mp hvlo).2.2
          by_cases hux : u = x
          · exact hux ▸ Finset.mem_insert_self x lo
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux, hux_r⟩)
    · simp [Psi]
    · simp only [Psi, Finset.mem_union, Finset.mem_insert, Bool.false_eq_true, iff_false, not_or]
      exact ⟨fun hyS => by have := hS'.2.2.mp hyS; simp at this, hxy.symm, hy_not_lo⟩

  have hPsi_inj : ∀ T ∈ I10, Set.InjOn (fun S : Finset (Fin (n + 2)) => S ∩ lo)
      ((I00.filter (fun S => Psi S = T) : Finset _) : Set _) := by
    intro T _ S1 h1 S2 h2 heq
    have h1' := Finset.mem_filter.mp h1
    have h2' := Finset.mem_filter.mp h2
    have h1S := (Finset.mem_filter.mp h1'.1).2
    have h2S := (Finset.mem_filter.mp h2'.1).2
    ext v
    by_cases hvx : v = x
    · rw [hvx]
      have hx1 : x ∉ S1 := fun h => by have := h1S.2.1.mp h; simp at this
      have hx2 : x ∉ S2 := fun h => by have := h2S.2.1.mp h; simp at this
      exact ⟨fun h => absurd h hx1, fun h => absurd h hx2⟩
    · by_cases hvlo : v ∈ lo
      · have h1i : v ∈ S1 ∩ lo ↔ v ∈ S1 := by simp [hvlo]
        have h2i : v ∈ S2 ∩ lo ↔ v ∈ S2 := by simp [hvlo]
        dsimp only at heq
        rw [← h1i, ← h2i, heq]
      · have hv_not : v ∉ insert x lo := by simp [hvx, hvlo]
        have h1p : v ∈ Psi S1 ↔ v ∈ S1 := by simp only [Psi, Finset.mem_union, hv_not, or_false]
        have h2p : v ∈ Psi S2 ↔ v ∈ S2 := by simp only [Psi, Finset.mem_union, hv_not, or_false]
        rw [← h1p, ← h2p, h1'.2, h2'.2]

  have hPsi_fib : ∀ T ∈ I10, (I00.filter (fun S => Psi S = T)).card ≤ 2 ^ lo.card := by
    intro T hT
    calc (I00.filter (fun S => Psi S = T)).card
        = ((I00.filter (fun S => Psi S = T)).image (fun S => S ∩ lo)).card :=
            (Finset.card_image_of_injOn (hPsi_inj T hT)).symm
      _ ≤ lo.powerset.card := Finset.card_le_card (fun A hA => by
            rcases Finset.mem_image.mp hA with ⟨S, _, rfl⟩
            exact Finset.mem_powerset.mpr Finset.inter_subset_right)
      _ = 2 ^ lo.card := Finset.card_powerset lo

  have hI00_le : I00.card ≤ 2 ^ lo.card * I10.card :=
    fiber_card_bound I00 I10 Psi (2 ^ lo.card) hPsi_maps hPsi_fib

  have hineq : min I11.card I00.card ≤ 2 ^ (n / 2) * I10.card := by
    by_cases hle : hi.card ≤ lo.card
    · have hhi : hi.card ≤ n / 2 := by omega
      calc min I11.card I00.card ≤ I11.card := min_le_left _ _
        _ ≤ 2 ^ hi.card * I10.card := hI11_le
        _ ≤ 2 ^ (n / 2) * I10.card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hhi)
    · have hlo : lo.card ≤ n / 2 := by omega
      calc min I11.card I00.card ≤ I00.card := min_le_right _ _
        _ ≤ 2 ^ lo.card * I10.card := hI00_le
        _ ≤ 2 ^ (n / 2) * I10.card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hlo)

  refine ⟨hineq, fun heven => ?_⟩
  constructor
  · intro heq
    change min I11.card I00.card = 2 ^ (n / 2) * I10.card at heq
    have h11_ge : 2 ^ (n / 2) * I10.card ≤ I11.card := heq ▸ min_le_left _ _
    have h00_ge : 2 ^ (n / 2) * I10.card ≤ I00.card := heq ▸ min_le_right _ _
    have hpow_hi : 2 ^ (n / 2) ≤ 2 ^ hi.card :=
      Nat.le_of_mul_le_mul_right (le_trans h11_ge hI11_le) hI10_pos
    have hpow_lo : 2 ^ (n / 2) ≤ 2 ^ lo.card :=
      Nat.le_of_mul_le_mul_right (le_trans h00_ge hI00_le) hI10_pos
    have hhi_ge : n / 2 ≤ hi.card := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_hi
    have hlo_ge : n / 2 ≤ lo.card := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_lo
    have hlo_eq : lo.card = n / 2 := by omega
    have hhi_eq : hi.card = n / 2 := by omega
    have hI11_eq : I11.card = 2 ^ hi.card * I10.card := le_antisymm hI11_le (by rwa [hhi_eq])
    have hI00_eq : I00.card = 2 ^ lo.card * I10.card := le_antisymm hI00_le (by rwa [hlo_eq])
    have hfib11_T0 : (I11.filter (fun S => Phi S = T0)).card = 2 ^ hi.card :=
      fiber_card_eq_of_total I11 I10 Phi (2 ^ hi.card) hPhi_maps hPhi_fib hI11_eq T0 hT0_mem
    have hfib00_T0 : (I00.filter (fun S => Psi S = T0)).card = 2 ^ lo.card :=
      fiber_card_eq_of_total I00 I10 Psi (2 ^ lo.card) hPsi_maps hPsi_fib hI00_eq T0 hT0_mem
    have hanti_hi : antichain R hi := by
      have himg_eq : (I11.filter (fun S => Phi S = T0)).image (fun S => S ∩ hi) = hi.powerset := by
        apply Finset.eq_of_subset_of_card_le
        · intro A hA
          rcases Finset.mem_image.mp hA with ⟨S, _, rfl⟩
          exact Finset.mem_powerset.mpr Finset.inter_subset_right
        · rw [Finset.card_image_of_injOn (hPhi_inj T0 hT0_mem), hfib11_T0, Finset.card_powerset]
      intro u hu v hv huv
      have hv_mem : ({v} : Finset (Fin (n + 2))) ∈ hi.powerset :=
        Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hv)
      rw [← himg_eq] at hv_mem
      rcases Finset.mem_image.mp hv_mem with ⟨S, hS, hS_inter⟩
      have hS' := Finset.mem_filter.mp hS
      have hS_ideal := (Finset.mem_filter.mp hS'.1).2.1
      have hvS : v ∈ S := (Finset.mem_inter.mp (by rw [hS_inter]; exact Finset.mem_singleton_self v)).1
      have huS : u ∈ S := hS_ideal v hvS u huv
      have hu_inter : u ∈ S ∩ hi := Finset.mem_inter.mpr ⟨huS, hu⟩
      rw [hS_inter, Finset.mem_singleton] at hu_inter
      exact hu_inter
    have hanti_lo : antichain R lo := by
      have himg_eq : (I00.filter (fun S => Psi S = T0)).image (fun S => S ∩ lo) = lo.powerset := by
        apply Finset.eq_of_subset_of_card_le
        · intro A hA
          rcases Finset.mem_image.mp hA with ⟨S, _, rfl⟩
          exact Finset.mem_powerset.mpr Finset.inter_subset_right
        · rw [Finset.card_image_of_injOn (hPsi_inj T0 hT0_mem), hfib00_T0, Finset.card_powerset]
      intro u hu v hv huv
      have hv_mem : ({v} : Finset (Fin (n + 2))) ∈ lo.powerset :=
        Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hv)
      rw [← himg_eq] at hv_mem
      rcases Finset.mem_image.mp hv_mem with ⟨S, hS, hS_inter⟩
      have hS' := Finset.mem_filter.mp hS
      have hS_ideal := (Finset.mem_filter.mp hS'.1).2.1
      have hvS : v ∈ S := (Finset.mem_inter.mp (by rw [hS_inter]; exact Finset.mem_singleton_self v)).1
      have huS : u ∈ S := hS_ideal v hvS u huv
      have hu_inter : u ∈ S ∩ lo := Finset.mem_inter.mpr ⟨huS, hu⟩
      rw [hS_inter, Finset.mem_singleton] at hu_inter
      exact hu_inter
    exact ⟨hlo_eq, hhi_eq, hanti_lo, hanti_hi⟩
  · rintro ⟨hlo_eq, hhi_eq, hanti_lo, hanti_hi⟩
    have huniv : ({x, y} ∪ (lo ∪ hi) : Finset (Fin (n + 2))) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      have hdisj1 : Disjoint ({x, y} : Finset (Fin (n + 2))) (lo ∪ hi) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h
        · exact hx_not_lo h
        · exact hx_not_hi h
        · exact hy_not_lo h
        · exact hy_not_hi h
      rw [Finset.card_union_of_disjoint hdisj1, Finset.card_pair hxy,
          Finset.card_union_of_disjoint hlohi_disj, Finset.card_univ, Fintype.card_fin]
      change lo.card = n / 2 at hlo_eq
      change hi.card = n / 2 at hhi_eq
      omega
    have hcov : ∀ v : Fin (n + 2), v = x ∨ v = y ∨ v ∈ lo ∨ v ∈ hi := by
      intro v
      have hv : v ∈ ({x, y} ∪ (lo ∪ hi) : Finset (Fin (n + 2))) := by rw [huniv]; exact Finset.mem_univ v
      simpa only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc] using hv
    have hI10_eq : I10 = {T0} := by
      ext S
      simp only [Finset.mem_singleton]
      constructor
      · intro hS
        have hS' := (Finset.mem_filter.mp hS).2
        have hxS : x ∈ S := hS'.2.1.mpr rfl
        have hyS : y ∉ S := fun h => by have := hS'.2.2.mp h; simp at this
        ext v
        simp only [T0, Finset.mem_insert]
        constructor
        · intro hvS
          rcases hcov v with rfl | rfl | hvlo | hvhi
          · exact Or.inl rfl
          · exact absurd hvS hyS
          · exact Or.inr hvlo
          · exact absurd (hS'.1 v hvS y (Finset.mem_filter.mp hvhi).2.2) hyS
        · rintro (rfl | hvlo)
          · exact hxS
          · exact hS'.1 x hxS v (Finset.mem_filter.mp hvlo).2.2
      · rintro rfl; exact hT0_mem
    have hI10_card : I10.card = 1 := by rw [hI10_eq, Finset.card_singleton]
    have hI11_eq : I11 = hi.powerset.image (fun A => insert y T0 ∪ A) := by
      ext S
      simp only [Finset.mem_image, Finset.mem_powerset]
      constructor
      · intro hS
        have hS' := (Finset.mem_filter.mp hS).2
        have hxS : x ∈ S := hS'.2.1.mpr rfl
        have hyS : y ∈ S := hS'.2.2.mpr rfl
        refine ⟨S ∩ hi, Finset.inter_subset_right, ?_⟩
        ext v
        simp only [Finset.mem_union, Finset.mem_insert, T0, Finset.mem_inter]
        constructor
        · rintro ((rfl | rfl | hvlo) | ⟨hvS, _⟩)
          · exact hyS
          · exact hxS
          · exact hS'.1 x hxS v (Finset.mem_filter.mp hvlo).2.2
          · exact hvS
        · intro hvS
          rcases hcov v with rfl | rfl | hvlo | hvhi
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inr hvlo))
          · exact Or.inr ⟨hvS, hvhi⟩
      · rintro ⟨A, hA, rfl⟩
        dsimp only [I11, cellSet]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · intro v hv u huv
          simp only [Finset.mem_union, Finset.mem_insert, T0] at hv ⊢
          rcases hv with (hvy | hvx | hvlo) | hvA
          · rw [hvy] at huv
            rcases hcov u with rfl | rfl | hulo | huhi
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inr hulo))
            · exact absurd (hanti u y huv (Finset.mem_filter.mp huhi).2.2) (Finset.mem_filter.mp huhi).2.1
          · rw [hvx] at huv
            by_cases hux : u = x
            · exact Or.inl (Or.inr (Or.inl hux))
            · exact Or.inl (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux, huv⟩)))
          · have hux_r := htrans u v x huv (Finset.mem_filter.mp hvlo).2.2
            by_cases hux : u = x
            · exact Or.inl (Or.inr (Or.inl hux))
            · exact Or.inl (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux, hux_r⟩)))
          · rcases hcov u with rfl | rfl | hulo | huhi
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inr hulo))
            · exact Or.inr ((hanti_hi u huhi v (hA hvA) huv).symm ▸ hvA)
        · simp [T0]
        · simp
    have hI11_card : I11.card = 2 ^ (n / 2) := by
      rw [hI11_eq, Finset.card_image_of_injOn, Finset.card_powerset, hhi_eq]
      intro A1 hA1 A2 hA2 heq
      have hA1' := Finset.mem_powerset.mp hA1
      have hA2' := Finset.mem_powerset.mp hA2
      ext v
      by_cases hvhi : v ∈ hi
      · have hnot : v ∉ insert y T0 := by
          simp only [Finset.mem_insert, T0, not_or]
          exact ⟨fun h => hy_not_hi (h ▸ hvhi), fun h => hx_not_hi (h ▸ hvhi),
                 fun h => Finset.disjoint_left.mp hlohi_disj h hvhi⟩
        have h1 : v ∈ insert y T0 ∪ A1 ↔ v ∈ A1 := by simp only [Finset.mem_union, hnot, false_or]
        have h2 : v ∈ insert y T0 ∪ A2 ↔ v ∈ A2 := by simp only [Finset.mem_union, hnot, false_or]
        dsimp only at heq
        rw [← h1, ← h2, heq]
      · exact ⟨fun h => absurd (hA1' h) hvhi, fun h => absurd (hA2' h) hvhi⟩
    have hI00_eq : I00 = lo.powerset := by
      ext S
      simp only [Finset.mem_powerset]
      constructor
      · intro hS
        have hS' := (Finset.mem_filter.mp hS).2
        have hxS : x ∉ S := fun h => by have := hS'.2.1.mp h; simp at this
        have hyS : y ∉ S := fun h => by have := hS'.2.2.mp h; simp at this
        intro v hvS
        rcases hcov v with rfl | rfl | hvlo | hvhi
        · exact absurd hvS hxS
        · exact absurd hvS hyS
        · exact hvlo
        · exact absurd (hS'.1 v hvS y (Finset.mem_filter.mp hvhi).2.2) hyS
      · intro hS
        dsimp only [I00, cellSet]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · intro v hvS u huv
          have hvlo := hS hvS
          have hux_r := htrans u v x huv (Finset.mem_filter.mp hvlo).2.2
          have hux_ne : u ≠ x := fun h =>
            (Finset.mem_filter.mp hvlo).2.1 (hanti v x (Finset.mem_filter.mp hvlo).2.2 (h ▸ huv))
          have hulo : u ∈ lo := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux_ne, hux_r⟩
          exact (hanti_lo u hulo v hvlo huv).symm ▸ hvS
        · simp only [Bool.false_eq_true, iff_false]
          exact fun h => hx_not_lo (hS h)
        · simp only [Bool.false_eq_true, iff_false]
          exact fun h => hy_not_lo (hS h)
    have hI00_card : I00.card = 2 ^ (n / 2) := by rw [hI00_eq, Finset.card_powerset, hlo_eq]
    change min I11.card I00.card = 2 ^ (n / 2) * I10.card
    rw [hI11_card, hI00_card, hI10_card, min_self, mul_one]

theorem part2 (n : ℕ) :
    ∃ (R : Fin (n + 2) → Fin (n + 2) → Prop) (x y : Fin (n + 2)),
      order R ∧ ¬ R y x ∧ eqCase R x y := by
  let x : Fin (n + 2) := ⟨0, by omega⟩
  let y : Fin (n + 2) := ⟨1, by omega⟩
  have hxval : x.val = 0 := rfl
  have hyval : y.val = 1 := rfl
  let m := n / 2
  let isLo (v : Fin (n + 2)) : Prop := 2 ≤ v.val ∧ v.val < 2 + m
  let isHi (v : Fin (n + 2)) : Prop := 2 + m ≤ v.val
  let R : Fin (n + 2) → Fin (n + 2) → Prop :=
    fun u v => u = v ∨ (isLo u ∧ v = x) ∨ (u = y ∧ isHi v)
  have hord : order R := by
    refine ⟨fun u => Or.inl rfl, ?_, ?_⟩
    · intro u v w huv hvw
      rcases huv with rfl | ⟨hu, rfl⟩ | ⟨rfl, hv⟩
      · exact hvw
      · rcases hvw with rfl | ⟨hx, _⟩ | ⟨hxy, _⟩
        · exact Or.inr (Or.inl ⟨hu, rfl⟩)
        · exfalso; dsimp [isLo] at hx; rw [hxval] at hx; omega
        · exfalso; have := congrArg Fin.val hxy; rw [hxval, hyval] at this; omega
      · rcases hvw with rfl | ⟨hvlo, _⟩ | ⟨hvy, _⟩
        · exact Or.inr (Or.inr ⟨rfl, hv⟩)
        · exfalso; dsimp [isLo, isHi] at hvlo hv; omega
        · exfalso; rw [hvy] at hv; dsimp [isHi] at hv; rw [hyval] at hv; omega
    · intro u v huv hvu
      rcases huv with rfl | ⟨hu, rfl⟩ | ⟨rfl, hv⟩
      · rfl
      · rcases hvu with h | ⟨hx, _⟩ | ⟨hxy, _⟩
        · exact h.symm
        · exfalso; dsimp [isLo] at hx; rw [hxval] at hx; omega
        · exfalso; have := congrArg Fin.val hxy; rw [hxval, hyval] at this; omega
      · rcases hvu with h | ⟨hvlo, _⟩ | ⟨hvy, _⟩
        · exact h.symm
        · exfalso; dsimp [isLo, isHi] at hvlo hv; omega
        · exfalso; rw [hvy] at hv; dsimp [isHi] at hv; rw [hyval] at hv; omega
  have hnyx : ¬ R y x := by
    rintro (h | ⟨hy, _⟩ | ⟨_, hx⟩)
    · have := congrArg Fin.val h; rw [hxval, hyval] at this; omega
    · dsimp [isLo] at hy; rw [hyval] at hy; omega
    · dsimp [isHi] at hx; rw [hxval] at hx; omega
  refine ⟨R, x, y, hord, hnyx, ?_⟩
  let loF : Finset (Fin (n + 2)) := Finset.univ.filter isLo
  let hiF : Finset (Fin (n + 2)) := Finset.univ.filter isHi
  have hloF_card : loF.card = m := by
    have hbij : loF.card = (Finset.univ : Finset (Fin m)).card := by
      apply Finset.card_bij (fun (v : Fin (n + 2)) hv => ⟨v.val - 2, by
        have h := (Finset.mem_filter.mp hv).2; dsimp [isLo] at h; omega⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro v1 h1 v2 h2 heq
        have hv1 := (Finset.mem_filter.mp h1).2; have hv2 := (Finset.mem_filter.mp h2).2
        dsimp [isLo] at hv1 hv2
        have hval := congrArg Fin.val heq; dsimp only at hval
        exact Fin.ext (by omega)
      · intro k _
        refine ⟨⟨k.val + 2, by dsimp [m] at k; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [isLo]; omega⟩, ?_⟩
        exact Fin.ext (by dsimp only; omega)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hhiF_card : m ≤ hiF.card := by
    have hsub : (Finset.univ : Finset (Fin m)).image (fun k : Fin m => (⟨k.val + (2 + m), by dsimp [m] at k ⊢; omega⟩ : Fin (n + 2))) ⊆ hiF := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [isHi]; omega⟩
    have hinj : Set.InjOn (fun k : Fin m => (⟨k.val + (2 + m), by dsimp [m] at k ⊢; omega⟩ : Fin (n + 2))) ((Finset.univ : Finset (Fin m)) : Set (Fin m)) := by
      intro k1 _ k2 _ heq
      have hval := congrArg Fin.val heq; dsimp only at hval
      exact Fin.ext (by omega)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hcov : ∀ v : Fin (n + 2), v = x ∨ v = y ∨ v ∈ loF ∨ v ∈ hiF := by
    intro v
    by_cases h0 : v.val = 0
    · exact Or.inl (Fin.ext h0)
    · by_cases h1 : v.val = 1
      · exact Or.inr (Or.inl (Fin.ext h1))
      · by_cases h2 : v.val < 2 + m
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [isLo]; omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [isHi]; omega⟩)))
  have hI10_eq : cellSet R x y true false = {insert x loF} := by
    ext S
    simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      iff_true, Bool.false_eq_true, iff_false]
    constructor
    · rintro ⟨hideal, hxS, hyS⟩
      ext v
      simp only [Finset.mem_insert]
      constructor
      · intro hvS
        rcases hcov v with rfl | rfl | hvlo | hvhi
        · exact Or.inl rfl
        · exact absurd hvS hyS
        · exact Or.inr hvlo
        · exact absurd (hideal v hvS y (Or.inr (Or.inr ⟨rfl, (Finset.mem_filter.mp hvhi).2⟩))) hyS
      · rintro (rfl | hvlo)
        · exact hxS
        · exact hideal x hxS v (Or.inr (Or.inl ⟨(Finset.mem_filter.mp hvlo).2, rfl⟩))
    · rintro rfl
      refine ⟨?_, Finset.mem_insert_self x loF, ?_⟩
      · intro v hv u huv
        rcases huv with rfl | ⟨hu, rfl⟩ | ⟨rfl, hvhi⟩
        · exact hv
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
        · exfalso
          rcases Finset.mem_insert.mp hv with rfl | hvlo
          · dsimp [isHi] at hvhi; rw [hxval] at hvhi; omega
          · have h1 := (Finset.mem_filter.mp hvlo).2; dsimp [isLo, isHi] at h1 hvhi; omega
      · simp only [Finset.mem_insert, not_or]
        refine ⟨by intro h; have := congrArg Fin.val h; rw [hxval, hyval] at this; omega,
                fun h => by have h' := (Finset.mem_filter.mp h).2; dsimp [isLo] at h'; rw [hyval] at h'; omega⟩
  have hI00_eq : cellSet R x y false false = loF.powerset := by
    ext S
    simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      Bool.false_eq_true, iff_false]
    constructor
    · rintro ⟨hideal, hxS, hyS⟩ v hvS
      rcases hcov v with rfl | rfl | hvlo | hvhi
      · exact absurd hvS hxS
      · exact absurd hvS hyS
      · exact hvlo
      · exact absurd (hideal v hvS y (Or.inr (Or.inr ⟨rfl, (Finset.mem_filter.mp hvhi).2⟩))) hyS
    · intro hS
      refine ⟨?_, ?_, ?_⟩
      · intro v hvS u huv
        rcases huv with rfl | ⟨_, rfl⟩ | ⟨_, hvhi⟩
        · exact hvS
        · exfalso; have h' := (Finset.mem_filter.mp (hS hvS)).2; dsimp [isLo] at h'; rw [hxval] at h'; omega
        · exfalso; have h' := (Finset.mem_filter.mp (hS hvS)).2; dsimp [isLo, isHi] at h' hvhi; omega
      · exact fun hxS => by have h' := (Finset.mem_filter.mp (hS hxS)).2; dsimp [isLo] at h'; rw [hxval] at h'; omega
      · exact fun hyS => by have h' := (Finset.mem_filter.mp (hS hyS)).2; dsimp [isLo] at h'; rw [hyval] at h'; omega
  have hI11_ge : 2 ^ hiF.card ≤ cell R x y true true := by
    have hsub : hiF.powerset.image (fun A => insert y (insert x loF) ∪ A) ⊆ cellSet R x y true true := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨A, hA, rfl⟩
      rw [cellSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, by simp, by simp⟩
      intro v hv u huv
      rcases huv with rfl | ⟨hu, rfl⟩ | ⟨rfl, _⟩
      · exact hv
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_insert_self y _)
    have hinj : Set.InjOn (fun A : Finset (Fin (n + 2)) => insert y (insert x loF) ∪ A) (hiF.powerset : Set _) := by
      intro A1 hA1 A2 hA2 heq
      have hA1' := Finset.mem_powerset.mp hA1
      have hA2' := Finset.mem_powerset.mp hA2
      ext v
      by_cases hvhi : v ∈ hiF
      · have hnot : v ∉ insert y (insert x loF) := by
          simp only [Finset.mem_insert, not_or]
          have hvi := (Finset.mem_filter.mp hvhi).2; dsimp [isHi] at hvi
          refine ⟨fun h => by rw [h, hyval] at hvi; omega,
                  fun h => by rw [h, hxval] at hvi; omega,
                  fun h => by have := (Finset.mem_filter.mp h).2; dsimp [isLo] at this; omega⟩
        have h1 : v ∈ insert y (insert x loF) ∪ A1 ↔ v ∈ A1 := by simp only [Finset.mem_union, hnot, false_or]
        have h2 : v ∈ insert y (insert x loF) ∪ A2 ↔ v ∈ A2 := by simp only [Finset.mem_union, hnot, false_or]
        dsimp only at heq
        rw [← h1, ← h2, heq]
      · exact ⟨fun h => absurd (hA1' h) hvhi, fun h => absurd (hA2' h) hvhi⟩
    calc 2 ^ hiF.card = hiF.powerset.card := (Finset.card_powerset hiF).symm
      _ = (hiF.powerset.image (fun A => insert y (insert x loF) ∪ A)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (cellSet R x y true true).card := Finset.card_le_card hsub
  have h10 : cell R x y true false = 1 := by unfold cell; rw [hI10_eq, Finset.card_singleton]
  have h00 : cell R x y false false = 2 ^ m := by unfold cell; rw [hI00_eq, Finset.card_powerset, hloF_card]
  have h11 : 2 ^ m ≤ cell R x y true true :=
    le_trans (Nat.pow_le_pow_right (by omega) hhiF_card) hI11_ge
  unfold eqCase
  rw [h10, h00, mul_one, min_eq_right h11]

theorem filter_eq_any {α : Type*} (s : Finset α) (p : α → Prop) (d1 d2 : DecidablePred p) :
    @Finset.filter α p d1 s = @Finset.filter α p d2 s := by
  ext a; rw [@Finset.mem_filter α p d1 s a, @Finset.mem_filter α p d2 s a]

end PEqualNP.Outside.L_lib_1937

theorem PEqualNP.Outside.L_lib_1937 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ n : Nat,
  let U := Fin (n+2)
  let Rel := U → U → Prop
  let order := fun R : Rel => (∀ u, R u u) ∧
    (∀ u v w, R u v → R v w → R u w) ∧ (∀ u v, R u v → R v u → u = v)
  let ideal := fun (R : Rel) (S : Finset U) => ∀ v ∈ S, ∀ u, R u v → u ∈ S
  let cell := fun (R : Rel) (x y : U) (a b : Bool) =>
    ((Finset.univ : Finset (Finset U)).filter (fun S => ideal R S ∧
      (x ∈ S ↔ a = true) ∧ (y ∈ S ↔ b = true))).card
  let eqCase := fun (R : Rel) (x y : U) =>
    min (cell R x y true true) (cell R x y false false) =
      2^(n/2) * cell R x y true false
  let antichain := fun (R : Rel) (S : Finset U) => ∀ u ∈ S, ∀ v ∈ S, R u v → u = v
  (∀ (R : Rel) (x y : U), order R → ¬R y x →
    let lo := (Finset.univ : Finset U).filter (fun v => v ≠ x ∧ R v x)
    let hi := (Finset.univ : Finset U).filter (fun v => v ≠ y ∧ R y v)
    min (cell R x y true true) (cell R x y false false) ≤ 2^(n/2) * cell R x y true false ∧
    (n % 2 = 0 → (eqCase R x y ↔
      lo.card = n/2 ∧ hi.card = n/2 ∧ antichain R lo ∧ antichain R hi))) ∧
  (∃ (R : Rel) (x y : U), order R ∧ ¬R y x ∧ eqCase R x y)
  ) := by
  intro n
  dsimp only
  have hcell_eq : ∀ (R : Fin (n + 2) → Fin (n + 2) → Prop) (x y : Fin (n + 2)) (a b : Bool),
      (@Finset.filter _ (fun S => (∀ v ∈ S, ∀ u, R u v → u ∈ S) ∧ (x ∈ S ↔ a = true) ∧ (y ∈ S ↔ b = true))
        (fun _ => Classical.propDecidable _) (Finset.univ : Finset (Finset (Fin (n + 2))))).card =
        PEqualNP.Outside.L_lib_1937.cell R x y a b := fun R x y a b =>
    congrArg Finset.card (PEqualNP.Outside.L_lib_1937.filter_eq_any _ _ _ _)
  have hlo_eq : ∀ (R : Fin (n + 2) → Fin (n + 2) → Prop) (x : Fin (n + 2)),
      @Finset.filter _ (fun v => v ≠ x ∧ R v x) (fun _ => Classical.propDecidable _)
        (Finset.univ : Finset (Fin (n + 2))) = PEqualNP.Outside.L_lib_1937.loSet R x := fun R x =>
    PEqualNP.Outside.L_lib_1937.filter_eq_any _ _ _ _
  have hhi_eq : ∀ (R : Fin (n + 2) → Fin (n + 2) → Prop) (y : Fin (n + 2)),
      @Finset.filter _ (fun v => v ≠ y ∧ R y v) (fun _ => Classical.propDecidable _)
        (Finset.univ : Finset (Fin (n + 2))) = PEqualNP.Outside.L_lib_1937.hiSet R y := fun R y =>
    PEqualNP.Outside.L_lib_1937.filter_eq_any _ _ _ _
  refine ⟨fun R x y hord hnyx => ?_, ?_⟩
  · simp only [hcell_eq, hlo_eq, hhi_eq]
    exact PEqualNP.Outside.L_lib_1937.part1 n R x y hord hnyx
  · simp only [hcell_eq]
    exact PEqualNP.Outside.L_lib_1937.part2 n
