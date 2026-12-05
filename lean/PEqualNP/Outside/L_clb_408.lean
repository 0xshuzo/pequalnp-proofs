import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_408

open Finset
open Classical

theorem exists_perm (v : ℕ) (Y Y' : Finset (Fin v)) (h : Y.card = Y'.card) :
    ∃ σ : Equiv.Perm (Fin v), Y.map σ.toEmbedding = Y' := by
  classical
  have e : {a // a ∈ Y} ≃ {a // a ∈ Y'} := Fintype.equivOfCardEq (by simpa using h)
  have f : {a // a ∉ Y} ≃ {a // a ∉ Y'} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]; simp [h])
  refine ⟨Equiv.subtypeCongr e f, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro b hb
    rw [Finset.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    simp only [Equiv.subtypeCongr, Equiv.toEmbedding_apply, Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_pos ha, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (e ⟨a, ha⟩).2
  · simp [h]

theorem desc_le (a v : ℕ) (hav : a ≤ v) : ∀ y : ℕ,
    a.descFactorial y * v ^ y ≤ v.descFactorial y * a ^ y
  | 0 => by simp
  | y + 1 => by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have ih := desc_le a v hav y
    have h2 : (a - y) * v ≤ (v - y) * a := by
      rw [Nat.sub_mul, Nat.sub_mul]
      have : y * a ≤ y * v := Nat.mul_le_mul_left _ hav
      have : a * v = v * a := Nat.mul_comm _ _
      omega
    calc (a - y) * a.descFactorial y * (v ^ y * v)
        = (a.descFactorial y * v ^ y) * ((a - y) * v) := by ring
      _ ≤ (v.descFactorial y * a ^ y) * ((v - y) * a) := Nat.mul_le_mul ih h2
      _ = (v - y) * v.descFactorial y * (a ^ y * a) := by ring

theorem choose_le (a v y : ℕ) (hav : a ≤ v) : a.choose y * v ^ y ≤ v.choose y * a ^ y := by
  have := desc_le a v hav y
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at this
  have hp := Nat.factorial_pos y
  nlinarith

theorem choose_ratio (a v y : ℕ) (hav : a ≤ v) (hyv : y ≤ v) :
    (a.choose y : ℝ) / (v.choose y : ℝ) ≤ ((a : ℝ) / v) ^ y := by
  have hc : (0 : ℝ) < v.choose y := by exact_mod_cast Nat.choose_pos hyv
  rcases Nat.eq_zero_or_pos v with hv | hv
  · subst hv; have : a = 0 := by omega
    subst this; have : y = 0 := by omega
    subst this; simp
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  rw [div_pow, div_le_div_iff₀ hc (pow_pos hvr _)]
  have := choose_le a v y hav
  rw [mul_comm ((a : ℝ) ^ y)]
  exact_mod_cast this

abbrev Pre (v : ℕ) := (Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v))

def forced {v : ℕ} (B : Fin 3 → Finset (Fin v)) : Finset (Finset (Fin v)) :=
  (Finset.univ : Finset (Fin 3)).biUnion fun i => (B i).powersetCard 2

def bg {v : ℕ} (B : Fin 3 → Finset (Fin v)) : Finset (Finset (Fin v)) :=
  (Finset.univ : Finset (Fin v)).powersetCard 2 \ forced B

def Wu {v : ℕ} (B : Fin 3 → Finset (Fin v)) : Finset (Fin v) := Finset.univ.biUnion B

def PV {v : ℕ} (k : ℕ) (p : Pre v) : Prop :=
  ((∀ i, (p.1 i).card = k) ∧ ∀ i j, i ≠ j → Disjoint (p.1 i) (p.1 j)) ∧
  ∀ i, (∀ j, p.2.2 i j ∈ (p.1 i).powersetCard 2) ∧ ∀ j j', j ≠ j' → Disjoint (p.2.2 i j) (p.2.2 i j')

theorem card_Wu {v k : ℕ} (B : Fin 3 → Finset (Fin v)) (hc : ∀ i, (B i).card = k)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) : (Wu B).card = 3 * k := by
  unfold Wu
  rw [Finset.card_biUnion]
  · simp [hc]
  · intro i _ j _ hij; exact hd i j hij

theorem card_forced {v k : ℕ} (B : Fin 3 → Finset (Fin v)) (hc : ∀ i, (B i).card = k)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) : (forced B).card = 3 * k.choose 2 := by
  unfold forced
  rw [Finset.card_biUnion]
  · simp [hc, Finset.card_powersetCard]
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a hai haj
    rw [Finset.mem_powersetCard] at hai haj
    obtain ⟨z, hz⟩ : a.Nonempty := by rw [← Finset.card_pos]; omega
    exact Finset.disjoint_left.mp (hd i j hij) (hai.1 hz) (haj.1 hz)

theorem forced_sub {v : ℕ} (B : Fin 3 → Finset (Fin v)) :
    forced B ⊆ (Finset.univ : Finset (Fin v)).powersetCard 2 := by
  unfold forced
  intro a ha
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powersetCard] at ha ⊢
  obtain ⟨i, _, h2⟩ := ha
  exact ⟨Finset.subset_univ _, h2⟩

theorem card_bg {v k : ℕ} (B : Fin 3 → Finset (Fin v)) (hc : ∀ i, (B i).card = k)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    (bg B).card = v.choose 2 - 3 * k.choose 2 := by
  unfold bg
  rw [Finset.card_sdiff_of_subset (forced_sub B), card_forced B hc hd, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

theorem mem_forced {v : ℕ} {B : Fin 3 → Finset (Fin v)} {e : Finset (Fin v)} (h : e ∈ forced B) :
    e ⊆ Wu B ∧ e.card = 2 := by
  unfold forced at h; unfold Wu
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powersetCard] at h
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨fun z hz => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h1 hz⟩, h2⟩

def phi {v : ℕ} (σ : Equiv.Perm (Fin v)) (p : Pre v) : Pre v :=
  (fun i => (p.1 i).map σ.toEmbedding, p.2.1, fun i j => (p.2.2 i j).map σ.toEmbedding)

theorem phi_PV {v k : ℕ} (σ : Equiv.Perm (Fin v)) (p : Pre v) (h : PV k p) : PV k (phi σ p) := by
  obtain ⟨⟨hc, hd⟩, hm⟩ := h
  refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, fun i => ⟨fun j => ?_, fun j j' hjj => ?_⟩⟩
  · simp [phi, hc i]
  · simp only [phi, Finset.disjoint_map]; exact hd i j hij
  · have := (hm i).1 j
    rw [Finset.mem_powersetCard] at this ⊢
    simp only [phi, Finset.map_subset_map, Finset.card_map]; exact this
  · simp only [phi, Finset.disjoint_map]; exact (hm i).2 j j' hjj

theorem phi_inj {v : ℕ} (σ : Equiv.Perm (Fin v)) : Function.Injective (phi σ) := by
  intro p q h
  simp only [phi, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : p.1 = q.1 := funext fun i => Finset.map_injective _ (congrFun h1 i)
  have e3 : p.2.2 = q.2.2 := funext fun i => funext fun j =>
    Finset.map_injective _ (congrFun (congrFun h3 i) j)
  exact Prod.ext e1 (Prod.ext h2 e3)

theorem Wu_phi {v : ℕ} (σ : Equiv.Perm (Fin v)) (p : Pre v) :
    Wu (phi σ p).1 = (Wu p.1).map σ.toEmbedding := by
  unfold Wu phi
  ext z; simp

theorem cY_le {v k : ℕ} (Y Y' : Finset (Fin v)) (h : Y.card = Y'.card) :
    ((Finset.univ.filter (fun p : Pre v => PV k p)).filter (fun p => Y ⊆ Wu p.1)).card ≤
    ((Finset.univ.filter (fun p : Pre v => PV k p)).filter (fun p => Y' ⊆ Wu p.1)).card := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm v Y Y' h
  apply Finset.card_le_card_of_injOn (phi σ)
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, phi_PV σ p hp.1.2⟩, ?_⟩
    rw [Wu_phi, ← hσ]
    exact Finset.map_subset_map.mpr hp.2
  · intro p _ q _ hpq; exact phi_inj σ hpq

theorem sum_cY {v k y : ℕ} :
    ∑ Y' ∈ (Finset.univ : Finset (Fin v)).powersetCard y,
      ((Finset.univ.filter (fun p : Pre v => PV k p)).filter (fun p => Y' ⊆ Wu p.1)).card =
    (Finset.univ.filter (fun p : Pre v => PV k p)).card * (3 * k).choose y := by
  classical
  rw [Finset.sum_congr rfl (fun Y' _ => Finset.card_filter _ _), Finset.sum_comm]
  apply Finset.sum_const_nat
  intro p hp
  rw [Finset.mem_filter] at hp
  rw [← Finset.card_filter, ← card_Wu p.1 hp.2.1.1 hp.2.1.2, ← Finset.card_powersetCard]
  congr 1
  ext Y'
  simp [Finset.mem_powersetCard, and_comm]

theorem cY_bound {v k : ℕ} (Y : Finset (Fin v)) (hYv : Y.card ≤ v) :
    (((Finset.univ.filter (fun p : Pre v => PV k p)).filter (fun p => Y ⊆ Wu p.1)).card : ℝ) ≤
    ((Finset.univ.filter (fun p : Pre v => PV k p)).card : ℝ) * (3 * (k : ℝ) / v) ^ Y.card := by
  classical
  set c := ((Finset.univ.filter (fun p : Pre v => PV k p)).filter (fun p => Y ⊆ Wu p.1)).card
  set P := (Finset.univ.filter (fun p : Pre v => PV k p)).card
  have key : c * v.choose Y.card ≤ P * (3 * k).choose Y.card := by
    have hcard : ((Finset.univ : Finset (Fin v)).powersetCard Y.card).card = v.choose Y.card := by
      simp
    rw [← sum_cY]
    calc c * v.choose Y.card = ∑ _Y' ∈ (Finset.univ : Finset (Fin v)).powersetCard Y.card, c := by
          rw [Finset.sum_const, hcard, smul_eq_mul, mul_comm]
      _ ≤ _ := ?_
    apply Finset.sum_le_sum
    intro Y' hY'
    rw [Finset.mem_powersetCard] at hY'
    exact cY_le Y Y' hY'.2.symm
  by_cases hP : P = 0
  · have : c = 0 := by
      apply Nat.eq_zero_of_le_zero
      calc c ≤ P := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 0 := hP
    rw [this, hP]; simp
  obtain ⟨p, hp⟩ : (Finset.univ.filter (fun p : Pre v => PV k p)).Nonempty := by
    rw [← Finset.card_pos]; omega
  rw [Finset.mem_filter] at hp
  have h3k : 3 * k ≤ v := by
    rw [← card_Wu p.1 hp.2.1.1 hp.2.1.2]
    simpa using Finset.card_le_univ (Wu p.1)
  have hr := choose_ratio (3 * k) v Y.card h3k hYv
  have hc : (0 : ℝ) < v.choose Y.card := by exact_mod_cast Nat.choose_pos hYv
  rw [div_le_iff₀ hc] at hr
  have key' : (c : ℝ) * v.choose Y.card ≤ P * (3 * k).choose Y.card := by exact_mod_cast key
  have hP0 : (0 : ℝ) ≤ P := by positivity
  push_cast at hr key'
  apply le_of_mul_le_mul_right _ hc
  calc (c : ℝ) * v.choose Y.card ≤ P * (((3 * k).choose Y.card : ℕ) : ℝ) := key'
    _ ≤ P * ((3 * k / v) ^ Y.card * v.choose Y.card) := mul_le_mul_of_nonneg_left hr hP0
    _ = P * (3 * k / v) ^ Y.card * v.choose Y.card := by ring

theorem S_bound {v : ℕ} (bgset : Finset (Finset (Fin v))) (N s : ℕ) (hN : bgset.card = N)
    (hsN : s < N) (F : Finset (Finset (Fin v))) :
    (((bgset.powersetCard s).filter (fun S => F ⊆ S)).card : ℝ) ≤
      (N.choose s : ℝ) * ((s : ℝ) / N) ^ F.card := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hRnn : (0 : ℝ) ≤ (N.choose s : ℝ) * ((s : ℝ) / N) ^ F.card := by positivity
  by_cases hF : F ⊆ bgset ∧ F.card ≤ s
  swap
  · have : (bgset.powersetCard s).filter (fun S => F ⊆ S) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro S hS hFS
      rw [Finset.mem_powersetCard] at hS
      exact hF ⟨hFS.trans hS.1, hS.2 ▸ Finset.card_le_card hFS⟩
    rw [this]; simpa using hRnn
  obtain ⟨hFb, hFs⟩ := hF
  set f := F.card with hf
  have h1 : ((bgset.powersetCard s).filter (fun S => F ⊆ S)).card ≤
      ((bgset \ F).powersetCard (s - f)).card := by
    apply Finset.card_le_card_of_injOn (fun S => S \ F)
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.sdiff_subset_sdiff hS.1.1 (le_refl _), by
        rw [Finset.card_sdiff_of_subset hS.2, hS.1.2]⟩
    · intro S hS S' hS' h
      rw [Finset.mem_coe, Finset.mem_filter] at hS hS'
      have e1 := Finset.sdiff_union_of_subset hS.2
      have e2 := Finset.sdiff_union_of_subset hS'.2
      simp only at h
      rw [← e1, ← e2, h]
  rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hFb, hN, ← hf] at h1
  have hfN : f ≤ N := by omega
  have hcm := Nat.choose_mul (n := N) (k := s) (s := f) hFs
  have hr := choose_ratio s N f (by omega) hfN
  have hcN : (0 : ℝ) < N.choose f := by exact_mod_cast Nat.choose_pos hfN
  rw [div_le_iff₀ hcN] at hr
  have h1r : (((bgset.powersetCard s).filter (fun S => F ⊆ S)).card : ℝ) ≤ ((N - f).choose (s - f) : ℕ) := by
    exact_mod_cast h1
  have hcmr : (N.choose s : ℝ) * (s.choose f : ℕ) = (N.choose f : ℝ) * ((N - f).choose (s - f) : ℕ) := by
    exact_mod_cast hcm
  have hX : (((N - f).choose (s - f) : ℕ) : ℝ) ≤ (N.choose s : ℝ) * ((s : ℝ) / N) ^ f := by
    apply le_of_mul_le_mul_left _ hcN
    rw [← hcmr]
    have hc0 : (0 : ℝ) ≤ N.choose s := by positivity
    calc (N.choose s : ℝ) * (s.choose f : ℕ) ≤ (N.choose s : ℝ) * (((s : ℝ) / N) ^ f * N.choose f) :=
          mul_le_mul_of_nonneg_left hr hc0
      _ = (N.choose f : ℝ) * ((N.choose s : ℝ) * ((s : ℝ) / N) ^ f) := by ring
  exact h1r.trans hX

abbrev Out (v : ℕ) := (Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) ×
  Finset (Finset (Fin v))

def Valid {v : ℕ} (k s : ℕ) (w : Out v) : Prop :=
  ((∀ i, (w.1 i).card = k) ∧ ∀ i j, i ≠ j → Disjoint (w.1 i) (w.1 j)) ∧
  (∀ i, (∀ j, w.2.2.1 i j ∈ (w.1 i).powersetCard 2) ∧ ∀ j j', j ≠ j' → Disjoint (w.2.2.1 i j) (w.2.2.1 i j')) ∧
  w.2.2.2 ⊆ bg w.1 ∧ w.2.2.2.card = s

noncomputable def Om (v k s : ℕ) : Finset (Out v) :=
  @Finset.filter _ (Valid k s) (fun w => Classical.propDecidable (Valid k s w)) Finset.univ

theorem main (v k s x : ℕ) (T : Finset (Finset (Fin v))) :
  0 < s → s < v.choose 2 - 3 * k.choose 2 → 2 ≤ x →
  ((((@Finset.filter _ (fun o : Out v => T ⊆ forced o.1 ∪ o.2.2.2 ∧ x.choose 2 ≤ (T ∩ forced o.1).card)
      (fun w => Classical.propDecidable _) (Om v k s)).card : ℚ) / ((Om v k s).card : ℚ) : ℚ) : ℝ) ≤
    ∑ y ∈ Finset.Icc x (T.biUnion id).card,
      ((T.biUnion id).card.choose y : ℝ) * (3 * (k : ℝ) / v) ^ y *
        ((s : ℝ) / ((v.choose 2 - 3 * k.choose 2 : ℕ) : ℝ)) ^ ((((T.biUnion id).card : ℝ) - y) / 2) := by
  intro hs hsN hx
  set N := v.choose 2 - 3 * k.choose 2 with hN
  set V := T.biUnion id with hV
  set n := V.card with hn
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq0 : (0 : ℝ) < (s : ℝ) / (N : ℝ) := div_pos (by exact_mod_cast hs) hNpos
  have hq1 : (s : ℝ) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]; exact_mod_cast hsN.le
  have hθ0 : (0 : ℝ) ≤ 3 * (k : ℝ) / v := by positivity
  set R := ∑ y ∈ Finset.Icc x n, (n.choose y : ℝ) * (3 * (k : ℝ) / v) ^ y *
        ((s : ℝ) / (N : ℝ)) ^ (((n : ℝ) - y) / 2) with hR
  have hRnn : 0 ≤ R := by
    apply Finset.sum_nonneg; intro y _
    have := Real.rpow_nonneg hq0.le (((n : ℝ) - y) / 2)
    positivity
  set E := @Finset.filter _ (fun o : Out v => T ⊆ forced o.1 ∪ o.2.2.2 ∧ x.choose 2 ≤ (T ∩ forced o.1).card)
      (fun w => Classical.propDecidable _) (Om v k s) with hE
  have hEeq : E = (Om v k s).filter (fun o : Out v => T ⊆ forced o.1 ∪ o.2.2.2 ∧
      x.choose 2 ≤ (T ∩ forced o.1).card) := by
    rw [hE]; exact Finset.filter_congr_decidable _ _ _
  have key : (E.card : ℝ) ≤ ((Om v k s).card : ℝ) * R := by
    by_cases hT : ∀ e ∈ T, e.card = 2
    swap
    · have : E = ∅ := by
        rw [hEeq]
        apply Finset.filter_eq_empty_iff.mpr
        intro o ho hev
        apply hT
        intro e he
        rcases Finset.mem_union.mp (hev.1 he) with h | h
        · exact (mem_forced h).2
        · have hv : Valid k s o := (Finset.mem_filter.mp ho).2
          have := hv.2.2.1 h
          unfold bg at this
          exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp this).1).2
      rw [this, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hRnn

    have hEsub : E ⊆ (Finset.Icc x n).biUnion (fun y => (V.powersetCard y).biUnion
        (fun Y => (Om v k s).filter (fun o => Y ⊆ Wu o.1 ∧ T.filter (fun e => ¬ e ⊆ Y) ⊆ o.2.2.2))) := by
      intro o ho
      rw [hEeq, Finset.mem_filter] at ho
      obtain ⟨hoO, hsub, hcnt⟩ := ho
      have hYV : V ∩ Wu o.1 ⊆ V := Finset.inter_subset_left
      have hint : T ∩ forced o.1 ⊆ (V ∩ Wu o.1).powersetCard 2 := by
        intro e he
        rw [Finset.mem_inter] at he
        rw [Finset.mem_powersetCard]
        have hf := mem_forced he.2
        exact ⟨Finset.subset_inter (Finset.subset_biUnion_of_mem id he.1) hf.1, hf.2⟩
      have hxY : x ≤ (V ∩ Wu o.1).card := by
        have h1 := (Finset.card_le_card hint).trans' hcnt
        rw [Finset.card_powersetCard] at h1
        by_contra hlt
        push Not at hlt
        obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
        have h2 : (V ∩ Wu o.1).card.choose 2 ≤ m.choose 2 := Nat.choose_le_choose 2 (by omega)
        have h3 : (m + 1).choose 2 = m + m.choose 2 := by
          rw [Nat.choose_succ_succ', Nat.choose_one_right]
        omega
      rw [Finset.mem_biUnion]
      refine ⟨(V ∩ Wu o.1).card, Finset.mem_Icc.mpr ⟨hxY, Finset.card_le_card hYV⟩, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨V ∩ Wu o.1, Finset.mem_powersetCard.mpr ⟨hYV, rfl⟩, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨hoO, Finset.inter_subset_right, ?_⟩
      intro e he
      rw [Finset.mem_filter] at he
      rcases Finset.mem_union.mp (hsub he.1) with h | h
      · exact absurd (Finset.subset_inter (Finset.subset_biUnion_of_mem id he.1) (mem_forced h).1) he.2
      · exact h

    have hEY : ∀ Y : Finset (Fin v), Y.card ≤ n →
        ((((Om v k s).filter (fun o => Y ⊆ Wu o.1 ∧ T.filter (fun e => ¬ e ⊆ Y) ⊆ o.2.2.2)).card : ℕ) : ℝ) ≤
        ((Finset.univ.filter (fun p : Pre v => PV k p)).card : ℝ) * (3 * (k : ℝ) / v) ^ Y.card *
          (N.choose s : ℝ) * ((s : ℝ) / N) ^ (T.filter (fun e => ¬ e ⊆ Y)).card := by
      intro Y hYn
      set FY := T.filter (fun e => ¬ e ⊆ Y) with hFY
      have hinj : ((Om v k s).filter (fun o => Y ⊆ Wu o.1 ∧ FY ⊆ o.2.2.2)).card ≤
          (((Finset.univ.filter (fun p : Pre v => PV k p)).filter (fun p => Y ⊆ Wu p.1)).sigma
            (fun p => ((bg p.1).powersetCard s).filter (fun S => FY ⊆ S))).card := by
        apply Finset.card_le_card_of_injOn
          (fun o => (⟨(o.1, o.2.1, o.2.2.1), o.2.2.2⟩ : Σ _p : Pre v, Finset (Finset (Fin v))))
        · intro o ho
          rw [Finset.mem_coe, Finset.mem_filter] at ho
          have hv : Valid k s o := (Finset.mem_filter.mp ho.1).2
          rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
            Finset.mem_powersetCard]
          exact ⟨⟨⟨Finset.mem_univ _, hv.1, hv.2.1⟩, ho.2.1⟩, ⟨hv.2.2.1, hv.2.2.2⟩, ho.2.2⟩
        · intro o _ o' _ h
          simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at h
          obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
          exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
      rw [Finset.card_sigma] at hinj
      have hinjr := (Nat.cast_le (α := ℝ)).mpr hinj
      push_cast at hinjr
      refine hinjr.trans ?_
      have hsum : ∑ p ∈ (Finset.univ.filter (fun p : Pre v => PV k p)).filter (fun p => Y ⊆ Wu p.1),
          ((((bg p.1).powersetCard s).filter (fun S => FY ⊆ S)).card : ℝ) ≤
          ∑ p ∈ (Finset.univ.filter (fun p : Pre v => PV k p)).filter (fun p => Y ⊆ Wu p.1),
          (N.choose s : ℝ) * ((s : ℝ) / N) ^ FY.card := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Finset.mem_filter, Finset.mem_filter] at hp
        exact S_bound (bg p.1) N s (card_bg p.1 hp.1.2.1.1 hp.1.2.1.2) hsN FY
      refine hsum.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc := cY_bound (k := k) Y (hYn.trans (by
        rw [hn, hV]; simpa using Finset.card_le_univ (T.biUnion id)))
      have hpos : (0 : ℝ) ≤ (N.choose s : ℝ) * ((s : ℝ) / N) ^ FY.card := by positivity
      calc _ ≤ ((Finset.univ.filter (fun p : Pre v => PV k p)).card : ℝ) * (3 * (k : ℝ) / v) ^ Y.card *
            ((N.choose s : ℝ) * ((s : ℝ) / N) ^ FY.card) := mul_le_mul_of_nonneg_right hc hpos
        _ = _ := by ring

    have hexp : ∀ Y : Finset (Fin v), Y ⊆ V →
        ((s : ℝ) / N) ^ (T.filter (fun e => ¬ e ⊆ Y)).card ≤ ((s : ℝ) / N) ^ (((n : ℝ) - Y.card) / 2) := by
      intro Y hYV
      have hcov : V \ Y ⊆ (T.filter (fun e => ¬ e ⊆ Y)).biUnion id := by
        intro z hz
        rw [Finset.mem_sdiff, hV, Finset.mem_biUnion] at hz
        obtain ⟨⟨e, he, hze⟩, hzY⟩ := hz
        rw [Finset.mem_biUnion]
        exact ⟨e, Finset.mem_filter.mpr ⟨he, fun h => hzY (h hze)⟩, hze⟩
      have h1 := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      have h1' : ∑ a ∈ T.filter (fun e => ¬ e ⊆ Y), (id a).card = (T.filter (fun e => ¬ e ⊆ Y)).card * 2 :=
        Finset.sum_const_nat (fun e he => hT e (Finset.mem_filter.mp he).1)
      rw [h1', Finset.card_sdiff_of_subset hYV] at h1
      have hYn : Y.card ≤ n := Finset.card_le_card hYV
      have h2 : ((n : ℝ) - Y.card) / 2 ≤ ((T.filter (fun e => ¬ e ⊆ Y)).card : ℝ) := by
        have : ((n - Y.card : ℕ) : ℝ) ≤ ((T.filter (fun e => ¬ e ⊆ Y)).card * 2 : ℕ) := by exact_mod_cast h1
        push_cast [hYn] at this
        linarith
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1 h2

    have hO : ((Finset.univ.filter (fun p : Pre v => PV k p)).card : ℝ) * (N.choose s : ℝ) ≤
        ((Om v k s).card : ℝ) := by
      have hinj : ((Finset.univ.filter (fun p : Pre v => PV k p)).sigma
            (fun p => (bg p.1).powersetCard s)).card ≤ (Om v k s).card := by
        apply Finset.card_le_card_of_injOn
          (fun ps => ((ps.1.1, ps.1.2.1, ps.1.2.2, ps.2) : Out v))
        · intro ps hps
          rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hps
          rw [Finset.mem_coe, Om, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hps.1.2.1, hps.1.2.2, hps.2.1, hps.2.2⟩
        · intro ps _ ps' _ h
          simp only [Prod.mk.injEq] at h
          obtain ⟨h1, h2, h3, h4⟩ := h
          exact Sigma.ext (Prod.ext h1 (Prod.ext h2 h3)) (heq_of_eq h4)
      rw [Finset.card_sigma] at hinj
      rw [Finset.sum_congr rfl (fun p hp => by
        rw [Finset.card_powersetCard, card_bg p.1 (Finset.mem_filter.mp hp).2.1.1
          (Finset.mem_filter.mp hp).2.1.2])] at hinj
      rw [Finset.sum_const, smul_eq_mul] at hinj
      exact_mod_cast hinj

    have hcard := (Finset.card_le_card hEsub).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun y _ => Finset.card_biUnion_le)))
    have hcardr := (Nat.cast_le (α := ℝ)).mpr hcard
    push_cast at hcardr
    refine hcardr.trans ?_
    set P := ((Finset.univ.filter (fun p : Pre v => PV k p)).card : ℝ) with hP
    have hP0 : 0 ≤ P := by positivity
    calc _ ≤ ∑ y ∈ Finset.Icc x n, ∑ Y ∈ V.powersetCard y,
            P * (3 * (k : ℝ) / v) ^ y * (N.choose s : ℝ) * ((s : ℝ) / N) ^ (((n : ℝ) - y) / 2) := by
          apply Finset.sum_le_sum; intro y _
          apply Finset.sum_le_sum; intro Y hY
          rw [Finset.mem_powersetCard] at hY
          refine (hEY Y (hY.2 ▸ Finset.card_le_card hY.1)).trans ?_
          rw [hY.2]
          have := hexp Y hY.1
          rw [hY.2] at this
          have h0 : (0 : ℝ) ≤ P * (3 * (k : ℝ) / v) ^ y * (N.choose s : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left this h0
      _ = P * (N.choose s : ℝ) * R := by
          rw [hR, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
          ring
      _ ≤ ((Om v k s).card : ℝ) * R := mul_le_mul_of_nonneg_right hO hRnn
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  by_cases h0 : (Om v k s).card = 0
  · rw [h0, Nat.cast_zero, div_zero]; exact hRnn
  · have hpos : (0 : ℝ) < (Om v k s).card := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [div_le_iff₀ hpos]
    linarith [key]

end PEqualNP.Outside.L_clb_408

theorem PEqualNP.Outside.L_clb_408 : ∀ (v k s x : ℕ) (T : Finset (Finset (Fin v))),
  let forcedEdges : (Fin 3 → Finset (Fin v)) → Finset (Finset (Fin v)) :=
    fun B0 => (Finset.univ : Finset (Fin 3)).biUnion fun i => (B0 i).powersetCard 2;
  let background : (Fin 3 → Finset (Fin v)) → Finset (Finset (Fin v)) :=
    fun B0 => (Finset.univ : Finset (Fin v)).powersetCard 2 \ forcedEdges B0;
  let IsBlockTriple : (Fin 3 → Finset (Fin v)) → Prop :=
    fun B0 => (∀ i, (B0 i).card = k) ∧ ∀ i j, i ≠ j → Disjoint (B0 i) (B0 j);
  let IsOrderedMatching : Finset (Fin v) → (Fin 4 → Finset (Fin v)) → Prop :=
    fun S0 m0 => (∀ j, m0 j ∈ S0.powersetCard 2) ∧ ∀ j j', j ≠ j' → Disjoint (m0 j) (m0 j');
  let IsValid : ((Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) × Finset (Finset (Fin v))) → Prop :=
    fun w => IsBlockTriple w.1 ∧ (∀ i, IsOrderedMatching (w.1 i) (w.2.2.1 i)) ∧
      w.2.2.2 ⊆ background w.1 ∧ w.2.2.2.card = s;
  let outcomes : Finset ((Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) × Finset (Finset (Fin v))) :=
    @Finset.filter _ IsValid (fun w => Classical.propDecidable (IsValid w)) Finset.univ;
  let outcomeProb : (((Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) × Finset (Finset (Fin v))) → Prop) → ℚ :=
    fun P => ((@Finset.filter _ P (fun w => Classical.propDecidable (P w)) outcomes).card : ℚ) /
      (outcomes.card : ℚ);
  let backgroundSize : ℕ := v.choose 2 - 3 * k.choose 2;
  let fullGraph : ((Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) × Finset (Finset (Fin v))) → Finset (Finset (Fin v)) := fun w => forcedEdges w.1 ∪ w.2.2.2;
  let internalCount : ((Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) × Finset (Finset (Fin v))) → Finset (Finset (Fin v)) → ℕ :=
    fun w T' => (T' ∩ forcedEdges w.1).card;
  0 < s → s < backgroundSize → 2 ≤ x →
  ((outcomeProb (fun o => T ⊆ fullGraph o ∧ x.choose 2 ≤ internalCount o T) : ℚ) : ℝ) ≤
    ∑ y ∈ Finset.Icc x (T.biUnion id).card,
      ((T.biUnion id).card.choose y : ℝ) * (3 * (k : ℝ) / v) ^ y *
        ((s : ℝ) / (backgroundSize : ℝ)) ^ ((((T.biUnion id).card : ℝ) - y) / 2) := by
  intro v k s x T
  exact PEqualNP.Outside.L_clb_408.main v k s x T
