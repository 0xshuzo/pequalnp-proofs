import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3032

open Classical
open Finset

theorem succ_pow_ge (m k : ℕ) : m ^ (k + 1) + (k + 1) * m ^ k ≤ (m + 1) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (m + 1) ^ (k + 1 + 1) = (m + 1) * (m + 1) ^ (k + 1) := by ring
    have h2 : m ^ (k + 1 + 1) = m * (m * m ^ k) := by ring
    have h3 : m ^ (k + 1) = m * m ^ k := by ring
    rw [h1]
    refine le_trans ?_ (Nat.mul_le_mul_left _ ih)
    rw [h2, h3]
    nlinarith [Nat.zero_le (m ^ k), Nat.zero_le (k * m ^ k)]

theorem two_mul_pred_pow (M : ℕ) (hM : 1 ≤ M) : 2 * (M - 1) ^ M ≤ M ^ M := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have h := succ_pow_ge m m
  have h3 : m ^ (m + 1) = m * m ^ m := by ring
  simp only [Nat.add_sub_cancel]
  rw [h3] at h ⊢
  nlinarith [Nat.zero_le (m ^ m)]

theorem greedy {Ω P : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [DecidableEq P]
    (R : Ω → P → Prop) [∀ g p, Decidable (R g p)] (M : ℕ) (Q : Finset P)
    (hR : ∀ p ∈ Q, Fintype.card Ω ≤ (univ.filter (fun g => R g p)).card * M) :
    ∀ r : ℕ, ∃ F : Finset Ω, F.card ≤ r ∧
      (Q.filter (fun p => ∀ g ∈ F, ¬ R g p)).card * M ^ r ≤ Q.card * (M - 1) ^ r := by
  intro r
  induction r with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨F, hF, hU⟩ := ih
    obtain ⟨U, hUdef⟩ : ∃ U, U = Q.filter (fun p => ∀ g ∈ F, ¬ R g p) := ⟨_, rfl⟩
    rw [← hUdef] at hU
    have hUQ : U ⊆ Q := by
      rw [hUdef]
      exact filter_subset _ _
    have hsum : ∑ g : Ω, (U.filter (fun p => R g p)).card
        = ∑ p ∈ U, (univ.filter (fun g => R g p)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    have hex : ∃ g : Ω, U.card ≤ (U.filter (fun p => R g p)).card * M := by
      by_contra hno
      push Not at hno
      have h1 : ∑ g : Ω, (U.filter (fun p => R g p)).card * M < ∑ _g : Ω, U.card :=
        Finset.sum_lt_sum_of_nonempty univ_nonempty (fun g _ => hno g)
      have h2 : ∑ p ∈ U, Fintype.card Ω ≤ ∑ p ∈ U, (univ.filter (fun g => R g p)).card * M :=
        Finset.sum_le_sum (fun p hp => hR p (hUQ hp))
      rw [← Finset.sum_mul, hsum, Finset.sum_mul] at h1
      simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ] at h1 h2
      have h3 : U.card * Fintype.card Ω = Fintype.card Ω * U.card := Nat.mul_comm _ _
      omega
    obtain ⟨g, hg⟩ := hex
    refine ⟨insert g F, (card_insert_le _ _).trans (by omega), ?_⟩
    have heq : Q.filter (fun p => ∀ g' ∈ insert g F, ¬ R g' p) = U.filter (fun p => ¬ R g p) := by
      rw [hUdef]
      ext p
      simp only [mem_filter, mem_insert, forall_eq_or_imp]
      tauto
    rw [heq]
    have hsplit := Finset.card_filter_add_card_filter_not (s := U) (fun p => R g p)
    have hpow : M ^ (r + 1) = M * M ^ r := by ring
    have hpow' : (M - 1) ^ (r + 1) = (M - 1) ^ r * (M - 1) := by ring
    have hstep : (U.filter (fun p => ¬ R g p)).card * M ≤ U.card * (M - 1) := by
      have e1 : ((U.filter (fun p => R g p)).card + (U.filter (fun p => ¬ R g p)).card) * M
          = U.card * M := by rw [hsplit]
      have e2 : U.card * (M - 1) = U.card * M - U.card := by
        rw [Nat.mul_sub, Nat.mul_one]
      rw [e2]
      rw [Nat.add_mul] at e1
      omega
    calc (U.filter (fun p => ¬ R g p)).card * M ^ (r + 1)
        = ((U.filter (fun p => ¬ R g p)).card * M) * M ^ r := by rw [hpow]; ring
      _ ≤ (U.card * (M - 1)) * M ^ r := Nat.mul_le_mul_right _ hstep
      _ = (U.card * M ^ r) * (M - 1) := by ring
      _ ≤ (Q.card * (M - 1) ^ r) * (M - 1) := Nat.mul_le_mul_right _ hU
      _ = Q.card * (M - 1) ^ (r + 1) := by rw [hpow']; ring

theorem pow_le_four_pow_mul_factorial (n : ℕ) : n ^ n ≤ 4 ^ n * n.factorial := by
  have h1 : n.factorial * (n + 1) ^ n ≤ (n + n).factorial := Nat.factorial_mul_pow_le_factorial
  have h2 : (n + n).choose n * n.factorial * n.factorial = (n + n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n n)
    simpa using h
  have h3 : (n + n).choose n ≤ 2 ^ (n + n) := Nat.choose_le_two_pow _ _
  have h4 : n ^ n ≤ (n + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ n) n
  have h5 : (2 : ℕ) ^ (n + n) = 4 ^ n := by
    rw [← two_mul, pow_mul]
    norm_num
  have hpos : 0 < n.factorial := Nat.factorial_pos n
  have h6 : n.factorial * n ^ n ≤ n.factorial * (4 ^ n * n.factorial) := by
    calc n.factorial * n ^ n ≤ n.factorial * (n + 1) ^ n := Nat.mul_le_mul_left _ h4
      _ ≤ (n + n).factorial := h1
      _ = (n + n).choose n * n.factorial * n.factorial := h2.symm
      _ ≤ 2 ^ (n + n) * n.factorial * n.factorial :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
      _ = n.factorial * (4 ^ n * n.factorial) := by
          rw [h5]
          ring
  exact Nat.le_of_mul_le_mul_left h6 hpos

theorem count_inj {Y : Type} [Fintype Y] [DecidableEq Y] (n : ℕ) (P : Finset Y)
    (hP : P.card = n) :
    Fintype.card (Y → Fin n) ≤
      (univ.filter (fun g : Y → Fin n => Set.InjOn g (P : Set Y))).card * 4 ^ n := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (↥P ≃ Fin n) × ({y : Y // y ∉ P} → Fin n) → (Y → Fin n),
      ∀ eh y, Φ eh y = if hy : y ∈ P then eh.1 ⟨y, hy⟩ else eh.2 ⟨y, hy⟩ := ⟨_, fun _ _ => rfl⟩
  have hΦinj : Function.Injective Φ := by
    intro a b hab
    apply Prod.ext
    · apply Equiv.ext
      rintro ⟨y, hy⟩
      have h := congrFun hab y
      rw [hΦ, hΦ, dif_pos hy, dif_pos hy] at h
      exact h
    · funext ⟨y, hy⟩
      have h := congrFun hab y
      rw [hΦ, hΦ, dif_neg hy, dif_neg hy] at h
      exact h
  have hΦgood : ∀ a, Φ a ∈ univ.filter (fun g : Y → Fin n => Set.InjOn g (P : Set Y)) := by
    intro a
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    intro y hy z hz hyz
    have hy' : y ∈ P := hy
    have hz' : z ∈ P := hz
    rw [hΦ, hΦ, dif_pos hy', dif_pos hz'] at hyz
    exact congrArg Subtype.val (a.1.injective hyz)
  have hcard : Fintype.card ((↥P ≃ Fin n) × ({y : Y // y ∉ P} → Fin n)) ≤
      (univ.filter (fun g : Y → Fin n => Set.InjOn g (P : Set Y))).card := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card_of_injOn Φ (fun a _ => hΦgood a) (hΦinj.injOn)
  have e1 : Fintype.card (↥P ≃ Fin n) = n.factorial := by
    rw [Fintype.card_equiv (P.equivFinOfCardEq hP), Fintype.card_coe, hP]
  have e2 : Fintype.card ({y : Y // y ∉ P} → Fin n) = n ^ (Fintype.card Y - n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, hP]
  have e3 : Fintype.card (Y → Fin n) = n ^ Fintype.card Y := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hle : n ≤ Fintype.card Y := hP ▸ Finset.card_le_univ P
  rw [Fintype.card_prod, e1, e2] at hcard
  rw [e3]
  have e4 : n ^ Fintype.card Y = n ^ n * n ^ (Fintype.card Y - n) := by
    rw [← pow_add]
    congr 1
    omega
  calc n ^ Fintype.card Y = n ^ n * n ^ (Fintype.card Y - n) := e4
    _ ≤ (4 ^ n * n.factorial) * n ^ (Fintype.card Y - n) :=
        Nat.mul_le_mul_right _ (pow_le_four_pow_mul_factorial n)
    _ = (n.factorial * n ^ (Fintype.card Y - n)) * 4 ^ n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

theorem hash {Y : Type} [Fintype Y] [DecidableEq Y] (n : ℕ) (hn : 1 ≤ n)
    (hY : Fintype.card Y < 4 ^ n) :
    ∃ F : Finset (Y → Fin n), F.card ≤ 16 ^ n ∧
      ∀ P : Finset Y, P.card ≤ n → ∃ g ∈ F, Set.InjOn g (P : Set Y) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_cases hsmall : Fintype.card Y ≤ n
  · obtain ⟨e⟩ : Nonempty (Y ↪ Fin n) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hsmall)
    refine ⟨{(e : Y → Fin n)}, ?_, ?_⟩
    · rw [card_singleton]
      exact Nat.one_le_pow _ _ (by norm_num)
    · intro P _
      exact ⟨e, mem_singleton_self _, e.injective.injOn⟩
  · have hbig : n ≤ Fintype.card Y := by omega
    obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = 4 ^ n := ⟨_, rfl⟩
    have hM : 1 ≤ M := by
      rw [hMdef]
      exact Nat.one_le_pow _ _ (by norm_num)
    obtain ⟨F, hF, hU⟩ := greedy (Ω := Y → Fin n) (P := Finset Y)
      (fun g P => Set.InjOn g (P : Set Y)) M (univ.powersetCard n)
      (fun P hP => by
        rw [hMdef]
        exact count_inj n P (Finset.mem_powersetCard.mp hP).2) (M * M)
    refine ⟨F, ?_, ?_⟩
    · calc F.card ≤ M * M := hF
        _ = 16 ^ n := by
          rw [hMdef, ← mul_pow]
          norm_num
    · have hempty : (univ.powersetCard n : Finset (Finset Y)).filter
          (fun P : Finset Y => ∀ g ∈ F, ¬ Set.InjOn g (P : Set Y)) = ∅ := by
        by_contra hne
        have hpos : 1 ≤ ((univ.powersetCard n : Finset (Finset Y)).filter
            (fun P : Finset Y => ∀ g ∈ F, ¬ Set.InjOn g (P : Set Y))).card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        have hQ : (univ.powersetCard n : Finset (Finset Y)).card ≤ 2 ^ Fintype.card Y := by
          rw [Finset.card_powersetCard, Finset.card_univ]
          exact Nat.choose_le_two_pow _ _
        have h2 : 2 * 2 ^ Fintype.card Y ≤ 2 ^ M := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by norm_num) (by rw [hMdef]; exact hY)
        have h3 : (2 * (M - 1) ^ M) ^ M ≤ (M ^ M) ^ M :=
          Nat.pow_le_pow_left (two_mul_pred_pow M hM) M
        rw [mul_pow, ← pow_mul, ← pow_mul] at h3
        have h4 : M ^ (M * M) ≤ 2 ^ Fintype.card Y * (M - 1) ^ (M * M) := by
          calc M ^ (M * M) = 1 * M ^ (M * M) := (one_mul _).symm
            _ ≤ ((univ.powersetCard n : Finset (Finset Y)).filter
                (fun P : Finset Y => ∀ g ∈ F, ¬ Set.InjOn g (P : Set Y))).card * M ^ (M * M) :=
              Nat.mul_le_mul_right _ hpos
            _ ≤ (univ.powersetCard n : Finset (Finset Y)).card * (M - 1) ^ (M * M) := hU
            _ ≤ _ := Nat.mul_le_mul_right _ hQ
        have h5 : 2 * (2 ^ Fintype.card Y * (M - 1) ^ (M * M)) ≤ M ^ (M * M) := by
          calc 2 * (2 ^ Fintype.card Y * (M - 1) ^ (M * M))
              = (2 * 2 ^ Fintype.card Y) * (M - 1) ^ (M * M) := by ring
            _ ≤ 2 ^ M * (M - 1) ^ (M * M) := Nat.mul_le_mul_right _ h2
            _ ≤ M ^ (M * M) := h3
        have h6 : 0 < M ^ (M * M) := Nat.pow_pos (by omega)
        omega
      intro P hP
      obtain ⟨P', hsub, hcard⟩ := Finset.exists_superset_card_eq hP
        hbig
      have hmem : P' ∈ (univ.powersetCard n : Finset (Finset Y)) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
      by_contra hno
      have hbad : P' ∈ (univ.powersetCard n : Finset (Finset Y)).filter
          (fun P : Finset Y => ∀ g ∈ F, ¬ Set.InjOn g (P : Set Y)) := by
        refine Finset.mem_filter.mpr ⟨hmem, fun g hg hinj => hno ⟨g, hg, hinj.mono ?_⟩⟩
        exact Finset.coe_subset.mpr hsub
      rw [hempty] at hbad
      exact absurd hbad (Finset.notMem_empty _)

def Cov {X : Type} (G : SimpleGraph X) (k : ℕ) (W : Finset X) : Prop :=
  ∃ A : Finset X, A.card ≤ k ∧ ∀ u v, u ∈ W → v ∈ W → G.Adj u v → u ∈ A ∨ v ∈ A

theorem crit_bound {X : Type} [DecidableEq X] (G : SimpleGraph X) (k : ℕ) (W : Finset X)
    (hW : ¬ Cov G k W) (hmin : ∀ x ∈ W, Cov G k (W.erase x)) : W.card ≤ 2 * k + 2 := by
  rcases W.eq_empty_or_nonempty with hE | ⟨v0, hv0⟩
  · rw [hE]
    simp
  obtain ⟨C0, hC0card, hC0⟩ := hmin v0 hv0
  obtain ⟨C, hCdef⟩ : ∃ C : Finset X, C = W.filter (fun w => w = v0 ∨ w ∈ C0) := ⟨_, rfl⟩
  have hCW : C ⊆ W := by
    rw [hCdef]
    exact filter_subset _ _
  have hCcard : C.card ≤ k + 1 := by
    have hsub : C ⊆ insert v0 C0 := by
      intro w hw
      rw [hCdef, mem_filter] at hw
      rcases hw.2 with h | h
      · rw [h]
        exact mem_insert_self _ _
      · exact mem_insert_of_mem h
    calc C.card ≤ (insert v0 C0).card := card_le_card hsub
      _ ≤ C0.card + 1 := card_insert_le _ _
      _ ≤ k + 1 := by omega
  have hmemC : ∀ w, w ∈ W → w ∉ C → w ≠ v0 ∧ w ∉ C0 := by
    intro w hw hwC
    rw [hCdef, mem_filter] at hwC
    constructor
    · intro h
      exact hwC ⟨hw, Or.inl h⟩
    · intro h
      exact hwC ⟨hw, Or.inr h⟩
  have hind : ∀ u v, u ∈ W → u ∉ C → v ∈ W → G.Adj u v → v ∈ C := by
    intro u v hu huC hv hadj
    by_contra hvC
    obtain ⟨hu0, huC0⟩ := hmemC u hu huC
    obtain ⟨hv0', hvC0⟩ := hmemC v hv hvC
    rcases hC0 u v (mem_erase.mpr ⟨hu0, hu⟩) (mem_erase.mpr ⟨hv0', hv⟩) hadj with h | h
    · exact huC0 h
    · exact hvC0 h
  have hall : ∀ T : Finset X, T ⊆ W \ C →
      T.card ≤ (C.filter (fun c => ∃ x ∈ T, G.Adj x c)).card := by
    intro T
    induction T using Finset.strongInduction with
    | H T ih =>
      intro hT
      by_contra hlt
      rw [not_le] at hlt
      have hTne : T.Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro h
        rw [h] at hlt
        simp at hlt
      obtain ⟨x, hx⟩ := hTne
      have hxW : x ∈ W := (mem_sdiff.mp (hT hx)).1
      have hxC : x ∉ C := (mem_sdiff.mp (hT hx)).2
      obtain ⟨C', hC'card, hC'⟩ := hmin x hxW
      apply hW
      obtain ⟨N, hN⟩ : ∃ N : Finset X, N = C.filter (fun c => ∃ y ∈ T, G.Adj y c) := ⟨_, rfl⟩
      obtain ⟨Z, hZ⟩ : ∃ Z : Finset X, Z = (T.erase x) \ C' := ⟨_, rfl⟩
      obtain ⟨NZ, hNZ⟩ : ∃ NZ : Finset X, NZ = C.filter (fun c => ∃ y ∈ Z, G.Adj y c) :=
        ⟨_, rfl⟩
      rw [← hN] at hlt
      have hZsub : Z ⊆ T := by
        rw [hZ]
        exact sdiff_subset.trans (erase_subset _ _)
      have hZT : Z ⊂ T := by
        refine (Finset.ssubset_iff_of_subset hZsub).mpr ⟨x, hx, ?_⟩
        intro h
        rw [hZ] at h
        exact (notMem_erase x T) (mem_sdiff.mp h).1
      have hZcard : Z.card ≤ NZ.card := by
        rw [hNZ]
        exact ih Z hZT (hZsub.trans hT)
      have hNZsub : NZ ⊆ N ∩ C' := by
        intro c hc
        rw [hNZ, mem_filter] at hc
        obtain ⟨hcC, y, hy, hadj⟩ := hc
        rw [hZ, mem_sdiff, mem_erase] at hy
        obtain ⟨⟨hyx, hyT⟩, hyC'⟩ := hy
        rw [mem_inter]
        refine ⟨?_, ?_⟩
        · rw [hN, mem_filter]
          exact ⟨hcC, y, hyT, hadj⟩
        · have hyW : y ∈ W := (mem_sdiff.mp (hT hyT)).1
          have hcW : c ∈ W := hCW hcC
          have hcx : c ≠ x := by
            intro h
            rw [h] at hcC
            exact hxC hcC
          rcases hC' y c (mem_erase.mpr ⟨hyx, hyW⟩) (mem_erase.mpr ⟨hcx, hcW⟩) hadj with h | h
          · exact absurd h hyC'
          · exact h
      have hNA : ∀ c ∈ N, c ∈ (C' \ T.erase x) ∪ (N \ C') := by
        intro c hc
        by_cases hcC' : c ∈ C'
        · apply mem_union_left
          rw [mem_sdiff]
          refine ⟨hcC', fun h => ?_⟩
          have hcT : c ∈ T := mem_of_mem_erase h
          have hcC : c ∈ C := by
            rw [hN, mem_filter] at hc
            exact hc.1
          exact (mem_sdiff.mp (hT hcT)).2 hcC
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hc, hcC'⟩)
      refine ⟨(C' \ T.erase x) ∪ (N \ C'), ?_, ?_⟩
      · have h1 := card_union_le (C' \ T.erase x) (N \ C')
        have h2 := card_sdiff_add_card_inter C' (T.erase x)
        have h3 := card_sdiff_add_card_inter (T.erase x) C'
        have h4 := card_sdiff_add_card_inter N C'
        have h5 : (C' ∩ T.erase x).card = (T.erase x ∩ C').card := by rw [inter_comm]
        have h6 : (T.erase x).card = T.card - 1 := card_erase_of_mem hx
        have h7 : NZ.card ≤ (N ∩ C').card := card_le_card hNZsub
        have h8 : 0 < T.card := card_pos.mpr ⟨x, hx⟩
        rw [← hZ] at h3
        omega
      · intro u v hu hv hadj
        by_cases huT : u ∈ T
        · right
          apply hNA
          have hvC : v ∈ C := hind u v hu (mem_sdiff.mp (hT huT)).2 hv hadj
          rw [hN, mem_filter]
          exact ⟨hvC, u, huT, hadj⟩
        · by_cases hvT : v ∈ T
          · left
            apply hNA
            have huC : u ∈ C := hind v u hv (mem_sdiff.mp (hT hvT)).2 hu hadj.symm
            rw [hN, mem_filter]
            exact ⟨huC, v, hvT, hadj.symm⟩
          · have hux : u ≠ x := by
              intro h
              rw [h] at huT
              exact huT hx
            have hvx : v ≠ x := by
              intro h
              rw [h] at hvT
              exact hvT hx
            rcases hC' u v (mem_erase.mpr ⟨hux, hu⟩) (mem_erase.mpr ⟨hvx, hv⟩) hadj with h | h
            · left
              exact mem_union_left _ (mem_sdiff.mpr ⟨h, fun h' => huT (mem_of_mem_erase h')⟩)
            · right
              exact mem_union_left _ (mem_sdiff.mpr ⟨h, fun h' => hvT (mem_of_mem_erase h')⟩)
  have hI := hall (W \ C) (Subset.refl _)
  have h2 : (C.filter (fun c => ∃ x ∈ W \ C, G.Adj x c)).card ≤ C.card := card_filter_le _ _
  have h3 : (W \ C).card + C.card = W.card := card_sdiff_add_card_eq_card hCW
  omega

theorem crit {X : Type} [DecidableEq X] (G : SimpleGraph X) (k : ℕ) :
    ∀ m : ℕ, ∀ W : Finset X, W.card = m → ¬ Cov G k W →
      ∃ W' : Finset X, W'.card ≤ 2 * k + 2 ∧ ¬ Cov G k W' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro W hWm hW
    by_cases hmin : ∀ x ∈ W, Cov G k (W.erase x)
    · exact ⟨W, crit_bound G k W hW hmin, hW⟩
    · rw [not_forall] at hmin
      obtain ⟨x, hx⟩ := hmin
      rw [Classical.not_imp] at hx
      obtain ⟨hxW, hnc⟩ := hx
      have hlt : (W.erase x).card < m := by
        rw [card_erase_of_mem hxW]
        have := card_pos.mpr ⟨x, hxW⟩
        omega
      exact ih (W.erase x).card hlt (W.erase x) rfl hnc

theorem separate {l : ℕ} (W : Finset (Fin l → Bool)) :
    ∃ S : Finset (Fin l), S.card ≤ W.card - 1 ∧
      ∀ u ∈ W, ∀ v ∈ W, (∀ i ∈ S, u i = v i) → u = v := by
  induction W using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert a W ha ih =>
    obtain ⟨S, hS, hsep⟩ := ih
    have hcard : (insert a W).card = W.card + 1 := card_insert_of_notMem ha
    by_cases hex : ∃ w ∈ W, ∀ i ∈ S, a i = w i
    · obtain ⟨w, hw, haw⟩ := hex
      have hne : a ≠ w := by
        intro h
        rw [h] at ha
        exact ha hw
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ w i := by
        by_contra h
        apply hne
        funext j
        by_contra hj
        exact h ⟨j, hj⟩
      have hkey : ∀ v ∈ W, (∀ j ∈ insert i S, a j = v j) → False := by
        intro v hv hav
        have hvw : v = w := hsep v hv w hw
          (fun j hj => (hav j (mem_insert_of_mem hj)).symm.trans (haw j hj))
        rw [hvw] at hav
        exact hi (hav i (mem_insert_self _ _))
      refine ⟨insert i S, ?_, ?_⟩
      · have h1 := card_insert_le i S
        have h3 : 0 < W.card := card_pos.mpr ⟨w, hw⟩
        omega
      · intro u hu v hv huv
        rw [mem_insert] at hu hv
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · rw [hu, hv]
        · rw [hu] at huv
          exact (hkey v hv huv).elim
        · rw [hv] at huv
          exact (hkey u hu (fun j hj => (huv j hj).symm)).elim
        · exact hsep u hu v hv (fun j hj => huv j (mem_insert_of_mem hj))
    · refine ⟨S, ?_, ?_⟩
      · omega
      · intro u hu v hv huv
        rw [mem_insert] at hu hv
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · rw [hu, hv]
        · rw [hu] at huv
          exact (hex ⟨v, hv, huv⟩).elim
        · rw [hv] at huv
          exact (hex ⟨u, hu, fun j hj => (huv j hj).symm⟩).elim
        · exact hsep u hu v hv huv

theorem main (l k : ℕ) : ∃ H : Finset ((Fin l → Bool) → Fin (2*k+2)),
    H.card ≤ 2^(l+8*(k+1)) ∧
    (∀ f ∈ H, ∃ S : Finset (Fin l), S.card ≤ 2*k+1 ∧
      ∀ u v : Fin l → Bool, (∀ i ∈ S, u i = v i) → f u = f v) ∧
    ∀ G : SimpleGraph (Fin l → Bool),
      ((∃ A : Finset (Fin l → Bool), A.card ≤ k ∧
         ∀ u v, G.Adj u v → u ∈ A ∨ v ∈ A) ↔
       ∀ f ∈ H, ∃ D : Finset (Fin (2*k+2)), D.card ≤ k ∧
         ∀ u v, G.Adj u v → f u ∈ D ∨ f v ∈ D) := by
  have hh : ∀ S : Finset (Fin l), ∃ F : Finset ((↥S → Bool) → Fin (2*k+2)),
      F.card ≤ 16 ^ (2*k+2) ∧ (S.card ≤ 2*k+1 →
        ∀ P : Finset (↥S → Bool), P.card ≤ 2*k+2 → ∃ g ∈ F, Set.InjOn g (P : Set (↥S → Bool))) := by
    intro S
    by_cases hS : S.card ≤ 2*k+1
    · have hY : Fintype.card (↥S → Bool) < 4 ^ (2*k+2) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
        calc 2 ^ S.card ≤ 2 ^ (2*k+1) := Nat.pow_le_pow_right (by norm_num) hS
          _ < 2 ^ (2*k+2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
          _ ≤ 4 ^ (2*k+2) := Nat.pow_le_pow_left (by norm_num) _
      obtain ⟨F, hF, hFP⟩ := hash (Y := ↥S → Bool) (2*k+2) (by omega) hY
      exact ⟨F, hF, fun _ => hFP⟩
    · exact ⟨∅, by simp, fun h => absurd h hS⟩
  choose F hFcard hFprop using hh
  obtain ⟨res, hres⟩ : ∃ res : (S : Finset (Fin l)) → (Fin l → Bool) → (↥S → Bool),
      ∀ S u i, res S u i = u i.1 := ⟨fun S u i => u i.1, fun _ _ _ => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Finset ((Fin l → Bool) → Fin (2*k+2)),
      H = (univ.filter (fun S : Finset (Fin l) => S.card ≤ 2*k+1)).biUnion
        (fun S => (F S).image (fun g => fun u : Fin l → Bool => g (res S u))) := ⟨_, rfl⟩
  have hHmem : ∀ f, f ∈ H ↔ ∃ S : Finset (Fin l), S.card ≤ 2*k+1 ∧ ∃ g ∈ F S,
      f = fun u : Fin l → Bool => g (res S u) := by
    intro f
    rw [hH, mem_biUnion]
    constructor
    · rintro ⟨S, hS, hf⟩
      rw [mem_filter] at hS
      rw [mem_image] at hf
      obtain ⟨g, hg, hgf⟩ := hf
      exact ⟨S, hS.2, g, hg, hgf.symm⟩
    · rintro ⟨S, hS, g, hg, hgf⟩
      exact ⟨S, mem_filter.mpr ⟨mem_univ _, hS⟩, mem_image.mpr ⟨g, hg, hgf.symm⟩⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · have h1 : H.card ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin l) => S.card ≤ 2*k+1),
        ((F S).image (fun g => fun u : Fin l → Bool => g (res S u))).card := by
      rw [hH]
      exact card_biUnion_le
    have h2 : ∑ S ∈ univ.filter (fun S : Finset (Fin l) => S.card ≤ 2*k+1),
        ((F S).image (fun g => fun u : Fin l → Bool => g (res S u))).card ≤
        (univ.filter (fun S : Finset (Fin l) => S.card ≤ 2*k+1)).card • 16 ^ (2*k+2) :=
      Finset.sum_le_card_nsmul _ _ _ (fun S _ => card_image_le.trans (hFcard S))
    have h3 : (univ.filter (fun S : Finset (Fin l) => S.card ≤ 2*k+1)).card ≤ 2 ^ l := by
      calc (univ.filter (fun S : Finset (Fin l) => S.card ≤ 2*k+1)).card
          ≤ (univ : Finset (Finset (Fin l))).card := card_filter_le _ _
        _ = 2 ^ l := by rw [card_univ, Fintype.card_finset, Fintype.card_fin]
    have h4 : (16 : ℕ) ^ (2*k+2) = 2 ^ (8*(k+1)) := by
      have : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [this, ← pow_mul]
      congr 1
      ring
    calc H.card ≤ _ := h1
      _ ≤ (univ.filter (fun S : Finset (Fin l) => S.card ≤ 2*k+1)).card • 16 ^ (2*k+2) := h2
      _ = (univ.filter (fun S : Finset (Fin l) => S.card ≤ 2*k+1)).card * 16 ^ (2*k+2) :=
          smul_eq_mul _ _
      _ ≤ 2 ^ l * 16 ^ (2*k+2) := Nat.mul_le_mul_right _ h3
      _ = 2 ^ (l + 8*(k+1)) := by rw [h4, pow_add]
  · intro f hf
    obtain ⟨S, hS, g, _, hgf⟩ := (hHmem f).mp hf
    refine ⟨S, hS, fun u v huv => ?_⟩
    rw [hgf]
    have hr : res S u = res S v := by
      funext i
      rw [hres, hres]
      exact huv i.1 i.2
    show g (res S u) = g (res S v)
    rw [hr]
  · intro G
    constructor
    · rintro ⟨A, hA, hcov⟩ f _
      refine ⟨A.image f, card_image_le.trans hA, fun u v hadj => ?_⟩
      rcases hcov u v hadj with h | h
      · exact Or.inl (mem_image_of_mem f h)
      · exact Or.inr (mem_image_of_mem f h)
    · intro hall
      by_contra hno
      have hnc : ¬ Cov G k (univ : Finset (Fin l → Bool)) := by
        rintro ⟨A, hA, hcov⟩
        exact hno ⟨A, hA, fun u v hadj => hcov u v (mem_univ _) (mem_univ _) hadj⟩
      obtain ⟨W, hWcard, hW⟩ := crit G k _ univ rfl hnc
      obtain ⟨S, hScard, hsep⟩ := separate W
      have hS : S.card ≤ 2*k+1 := by omega
      obtain ⟨g, hg, hinj⟩ := hFprop S hS (W.image (res S)) (card_image_le.trans hWcard)
      obtain ⟨D, hD, hDcov⟩ := hall (fun u : Fin l → Bool => g (res S u))
        ((hHmem _).mpr ⟨S, hS, g, hg, rfl⟩)
      apply hW
      refine ⟨W.filter (fun u => g (res S u) ∈ D), ?_, ?_⟩
      · refine le_trans (card_le_card_of_injOn (fun u : Fin l → Bool => g (res S u)) ?_ ?_) hD
        · intro u hu
          exact (mem_filter.mp hu).2
        · intro u hu v hv huv
          have huW : u ∈ W := (mem_filter.mp (mem_coe.mp hu)).1
          have hvW : v ∈ W := (mem_filter.mp (mem_coe.mp hv)).1
          have hr : res S u = res S v :=
            hinj (mem_coe.mpr (mem_image_of_mem _ huW)) (mem_coe.mpr (mem_image_of_mem _ hvW)) huv
          refine hsep u huW v hvW (fun i hi => ?_)
          have h := congrFun hr ⟨i, hi⟩
          rw [hres, hres] at h
          exact h
      · intro u v hu hv hadj
        rcases hDcov u v hadj with h | h
        · exact Or.inl (mem_filter.mpr ⟨hu, h⟩)
        · exact Or.inr (mem_filter.mpr ⟨hv, h⟩)

end PEqualNP.Outside.L_lib_3032

theorem PEqualNP.Outside.L_lib_3032 : (
  ∀ l k : ℕ, ∃ H : Finset ((Fin l → Bool) → Fin (2*k+2)),
    H.card ≤ 2^(l+8*(k+1)) ∧
    (∀ f ∈ H, ∃ S : Finset (Fin l), S.card ≤ 2*k+1 ∧
      ∀ u v : Fin l → Bool, (∀ i ∈ S, u i = v i) → f u = f v) ∧
    ∀ G : SimpleGraph (Fin l → Bool),
      ((∃ A : Finset (Fin l → Bool), A.card ≤ k ∧
         ∀ u v, G.Adj u v → u ∈ A ∨ v ∈ A) ↔
       ∀ f ∈ H, ∃ D : Finset (Fin (2*k+2)), D.card ≤ k ∧
         ∀ u v, G.Adj u v → f u ∈ D ∨ f v ∈ D)
  ) := by
  intro l k
  exact PEqualNP.Outside.L_lib_3032.main l k
