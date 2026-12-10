import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171476

open PEqualNP.MetaComplexity

def leavesIn {N : ℕ} (B : Finset (Fin N)) : DMFormula N → ℕ
  | .lit i _ => if i ∈ B then 1 else 0
  | .and φ ψ => leavesIn B φ + leavesIn B ψ
  | .or φ ψ => leavesIn B φ + leavesIn B ψ

lemma sum_leavesIn_le {α : Type*} [DecidableEq α] {N : ℕ} (I : Finset α) (B : α → Finset (Fin N))
    (hdisj : ∀ b₁ ∈ I, ∀ b₂ ∈ I, b₁ ≠ b₂ → Disjoint (B b₁) (B b₂))
    (φ : DMFormula N) :
    ∑ b ∈ I, leavesIn (B b) φ ≤ φ.leaves := by
  induction φ with
  | lit i c =>
    simp only [leavesIn, DMFormula.leaves]
    by_cases h : ∃ b ∈ I, i ∈ B b
    · rcases h with ⟨b₀, hb₀, hi₀⟩
      have hsub : ∑ b ∈ I, (if i ∈ B b then (1 : ℕ) else 0) =
          ∑ b ∈ I, (if b = b₀ then (1 : ℕ) else 0) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        by_cases hbb : b = b₀
        · subst hbb
          simp [hi₀]
        · have hnot : i ∉ B b := fun hib =>
            Finset.disjoint_left.mp (hdisj b hb b₀ hb₀ hbb) hib hi₀
          simp [hbb, hnot]
      rw [hsub, Finset.sum_ite_eq' I b₀]
      simp [hb₀]
    · push Not at h
      have hzero : ∑ b ∈ I, (if i ∈ B b then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun b hb => by simp [h b hb]
      omega
  | and φ ψ ih₁ ih₂ =>
    simp only [leavesIn, DMFormula.leaves, Finset.sum_add_distrib]
    exact Nat.add_le_add ih₁ ih₂
  | or φ ψ ih₁ ih₂ =>
    simp only [leavesIn, DMFormula.leaves, Finset.sum_add_distrib]
    exact Nat.add_le_add ih₁ ih₂

noncomputable section Nechiporuk

open Classical

def subfn {N : ℕ} (B : Finset (Fin N)) (φ : DMFormula N) (r : Fin N → Bool) :
    (B → Bool) → Bool :=
  fun y => φ.eval (fun e => if h : e ∈ B then y ⟨e, h⟩ else r e)

def nonConstSubfns {N : ℕ} (B : Finset (Fin N)) (φ : DMFormula N) :
    Finset ((B → Bool) → Bool) :=
  (Finset.univ.image (subfn B φ)).filter
    (fun f => f ≠ (fun _ => false) ∧ f ≠ (fun _ => true))

lemma subfn_and {N : ℕ} (B : Finset (Fin N)) (φ ψ : DMFormula N) (r : Fin N → Bool) :
    subfn B (.and φ ψ) r = fun y => subfn B φ r y && subfn B ψ r y := by
  funext y
  rfl

lemma subfn_or {N : ℕ} (B : Finset (Fin N)) (φ ψ : DMFormula N) (r : Fin N → Bool) :
    subfn B (.or φ ψ) r = fun y => subfn B φ r y || subfn B ψ r y := by
  funext y
  rfl

lemma subfn_const_of_leavesIn_zero {N : ℕ} (B : Finset (Fin N)) (φ : DMFormula N)
    (h0 : leavesIn B φ = 0) (r : Fin N → Bool) :
    subfn B φ r = (fun _ => false) ∨ subfn B φ r = (fun _ => true) := by
  induction φ with
  | lit i b =>
    have hi : i ∉ B := by
      intro him
      simp [leavesIn, him] at h0
    cases hval : (if b then r i else !r i) with
    | false =>
      left
      funext y
      simp only [subfn, DMFormula.eval, dif_neg hi, hval]
    | true =>
      right
      funext y
      simp only [subfn, DMFormula.eval, dif_neg hi, hval]
  | and φ ψ ih₁ ih₂ =>
    simp only [leavesIn, Nat.add_eq_zero_iff] at h0
    rcases ih₁ h0.1 with h₁ | h₁ <;> rcases ih₂ h0.2 with h₂ | h₂
    · left; rw [subfn_and, h₁, h₂]; funext y; rfl
    · left; rw [subfn_and, h₁, h₂]; funext y; rfl
    · left; rw [subfn_and, h₁, h₂]; funext y; rfl
    · right; rw [subfn_and, h₁, h₂]; funext y; rfl
  | or φ ψ ih₁ ih₂ =>
    simp only [leavesIn, Nat.add_eq_zero_iff] at h0
    rcases ih₁ h0.1 with h₁ | h₁ <;> rcases ih₂ h0.2 with h₂ | h₂
    · left; rw [subfn_or, h₁, h₂]; funext y; rfl
    · right; rw [subfn_or, h₁, h₂]; funext y; rfl
    · right; rw [subfn_or, h₁, h₂]; funext y; rfl
    · right; rw [subfn_or, h₁, h₂]; funext y; rfl

lemma card_nonConstSubfns_zero {N : ℕ} (B : Finset (Fin N)) (φ : DMFormula N)
    (h0 : leavesIn B φ = 0) :
    (nonConstSubfns B φ).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro f hf
  simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hf
  rcases hf with ⟨⟨r, rfl⟩, hne1, hne2⟩
  rcases subfn_const_of_leavesIn_zero B φ h0 r with h | h
  · exact hne1 h
  · exact hne2 h

lemma card_nonConstSubfns_le {N : ℕ} (B : Finset (Fin N)) (φ : DMFormula N)
    (hpos : 1 ≤ leavesIn B φ) :
    (nonConstSubfns B φ).card + 1 ≤ 2 ^ (leavesIn B φ) := by
  induction φ with
  | lit i b =>
    have hi : i ∈ B := by
      by_contra hni
      simp [leavesIn, hni] at hpos
    have hL : leavesIn B (.lit i b) = 1 := by simp [leavesIn, hi]
    rw [hL]
    have hsub : nonConstSubfns B (.lit i b) ⊆ {fun y => if b then y ⟨i, hi⟩ else !y ⟨i, hi⟩} := by
      intro f hf
      simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and] at hf
      rcases hf with ⟨⟨r, rfl⟩, _, _⟩
      rw [Finset.mem_singleton]
      funext y
      simp only [subfn, DMFormula.eval, dif_pos hi]
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    omega
  | and φ ψ ih₁ ih₂ =>
    simp only [leavesIn] at hpos ⊢
    by_cases h1 : leavesIn B φ = 0
    · have h2 : 1 ≤ leavesIn B ψ := by omega
      have hsub : nonConstSubfns B (.and φ ψ) ⊆ nonConstSubfns B ψ := by
        intro f hf
        simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
          true_and] at hf ⊢
        rcases hf with ⟨⟨r, rfl⟩, hne1, hne2⟩
        rcases subfn_const_of_leavesIn_zero B φ h1 r with hc | hc
        · exfalso
          apply hne1
          rw [subfn_and, hc]
          funext y
          rfl
        · have heq : subfn B (.and φ ψ) r = subfn B ψ r := by
            rw [subfn_and, hc]
            funext y
            simp
          rw [heq] at hne1 hne2 ⊢
          exact ⟨⟨r, rfl⟩, hne1, hne2⟩
      have hle := Finset.card_le_card hsub
      have := ih₂ h2
      rw [h1, zero_add]
      omega
    · by_cases h2 : leavesIn B ψ = 0
      · have h1p : 1 ≤ leavesIn B φ := by omega
        have hsub : nonConstSubfns B (.and φ ψ) ⊆ nonConstSubfns B φ := by
          intro f hf
          simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
            true_and] at hf ⊢
          rcases hf with ⟨⟨r, rfl⟩, hne1, hne2⟩
          rcases subfn_const_of_leavesIn_zero B ψ h2 r with hc | hc
          · exfalso
            apply hne1
            rw [subfn_and, hc]
            funext y
            simp
          · have heq : subfn B (.and φ ψ) r = subfn B φ r := by
              rw [subfn_and, hc]
              funext y
              simp
            rw [heq] at hne1 hne2 ⊢
            exact ⟨⟨r, rfl⟩, hne1, hne2⟩
        have hle := Finset.card_le_card hsub
        have := ih₁ h1p
        rw [h2, add_zero]
        omega
      · have h1p : 1 ≤ leavesIn B φ := by omega
        have h2p : 1 ≤ leavesIn B ψ := by omega
        let A₁ : Finset ((B → Bool) → Bool) := insert (fun _ => true) (nonConstSubfns B φ)
        let A₂ : Finset ((B → Bool) → Bool) := insert (fun _ => true) (nonConstSubfns B ψ)
        have hsub : insert (fun _ => true) (nonConstSubfns B (.and φ ψ)) ⊆
            (A₁ ×ˢ A₂).image (fun p y => p.1 y && p.2 y) := by
          intro f hf
          rw [Finset.mem_insert] at hf
          rcases hf with rfl | hf
          · rw [Finset.mem_image]
            refine ⟨((fun _ => true), (fun _ => true)), ?_, by funext y; rfl⟩
            exact Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
          · simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
              true_and] at hf
            rcases hf with ⟨⟨r, rfl⟩, hne1, hne2⟩
            have h1_nf : subfn B φ r ≠ (fun _ => false) := by
              intro h
              apply hne1
              rw [subfn_and, h]
              funext y
              rfl
            have h2_nf : subfn B ψ r ≠ (fun _ => false) := by
              intro h
              apply hne1
              rw [subfn_and, h]
              funext y
              simp
            have hm1 : subfn B φ r ∈ A₁ := by
              by_cases ht : subfn B φ r = (fun _ => true)
              · rw [ht]; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (by
                  simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image,
                    Finset.mem_univ, true_and]
                  exact ⟨⟨r, rfl⟩, h1_nf, ht⟩)
            have hm2 : subfn B ψ r ∈ A₂ := by
              by_cases ht : subfn B ψ r = (fun _ => true)
              · rw [ht]; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (by
                  simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image,
                    Finset.mem_univ, true_and]
                  exact ⟨⟨r, rfl⟩, h2_nf, ht⟩)
            rw [Finset.mem_image]
            exact ⟨(subfn B φ r, subfn B ψ r), Finset.mem_product.mpr ⟨hm1, hm2⟩,
              (subfn_and B φ ψ r).symm⟩
        have hnt : (fun _ : B → Bool => true) ∉ nonConstSubfns B (.and φ ψ) := by
          simp [nonConstSubfns]
        have hnt1 : (fun _ : B → Bool => true) ∉ nonConstSubfns B φ := by
          simp [nonConstSubfns]
        have hnt2 : (fun _ : B → Bool => true) ∉ nonConstSubfns B ψ := by
          simp [nonConstSubfns]
        have hcard : (nonConstSubfns B (.and φ ψ)).card + 1 ≤ A₁.card * A₂.card := by
          calc (nonConstSubfns B (.and φ ψ)).card + 1
              = (insert (fun _ => true) (nonConstSubfns B (.and φ ψ))).card := by
                rw [Finset.card_insert_of_notMem hnt]
            _ ≤ ((A₁ ×ˢ A₂).image (fun p y => p.1 y && p.2 y)).card := Finset.card_le_card hsub
            _ ≤ (A₁ ×ˢ A₂).card := Finset.card_image_le
            _ = A₁.card * A₂.card := Finset.card_product A₁ A₂
        have hA1 : A₁.card = (nonConstSubfns B φ).card + 1 := Finset.card_insert_of_notMem hnt1
        have hA2 : A₂.card = (nonConstSubfns B ψ).card + 1 := Finset.card_insert_of_notMem hnt2
        rw [hA1, hA2] at hcard
        rw [pow_add]
        exact le_trans hcard (Nat.mul_le_mul (ih₁ h1p) (ih₂ h2p))
  | or φ ψ ih₁ ih₂ =>
    simp only [leavesIn] at hpos ⊢
    by_cases h1 : leavesIn B φ = 0
    · have h2 : 1 ≤ leavesIn B ψ := by omega
      have hsub : nonConstSubfns B (.or φ ψ) ⊆ nonConstSubfns B ψ := by
        intro f hf
        simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
          true_and] at hf ⊢
        rcases hf with ⟨⟨r, rfl⟩, hne1, hne2⟩
        rcases subfn_const_of_leavesIn_zero B φ h1 r with hc | hc
        · have heq : subfn B (.or φ ψ) r = subfn B ψ r := by
            rw [subfn_or, hc]
            funext y
            simp
          rw [heq] at hne1 hne2 ⊢
          exact ⟨⟨r, rfl⟩, hne1, hne2⟩
        · exfalso
          apply hne2
          rw [subfn_or, hc]
          funext y
          rfl
      have hle := Finset.card_le_card hsub
      have := ih₂ h2
      rw [h1, zero_add]
      omega
    · by_cases h2 : leavesIn B ψ = 0
      · have h1p : 1 ≤ leavesIn B φ := by omega
        have hsub : nonConstSubfns B (.or φ ψ) ⊆ nonConstSubfns B φ := by
          intro f hf
          simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
            true_and] at hf ⊢
          rcases hf with ⟨⟨r, rfl⟩, hne1, hne2⟩
          rcases subfn_const_of_leavesIn_zero B ψ h2 r with hc | hc
          · have heq : subfn B (.or φ ψ) r = subfn B φ r := by
              rw [subfn_or, hc]
              funext y
              simp
            rw [heq] at hne1 hne2 ⊢
            exact ⟨⟨r, rfl⟩, hne1, hne2⟩
          · exfalso
            apply hne2
            rw [subfn_or, hc]
            funext y
            simp
        have hle := Finset.card_le_card hsub
        have := ih₁ h1p
        rw [h2, add_zero]
        omega
      · have h1p : 1 ≤ leavesIn B φ := by omega
        have h2p : 1 ≤ leavesIn B ψ := by omega
        let A₁ : Finset ((B → Bool) → Bool) := insert (fun _ => false) (nonConstSubfns B φ)
        let A₂ : Finset ((B → Bool) → Bool) := insert (fun _ => false) (nonConstSubfns B ψ)
        have hsub : insert (fun _ => false) (nonConstSubfns B (.or φ ψ)) ⊆
            (A₁ ×ˢ A₂).image (fun p y => p.1 y || p.2 y) := by
          intro f hf
          rw [Finset.mem_insert] at hf
          rcases hf with rfl | hf
          · rw [Finset.mem_image]
            refine ⟨((fun _ => false), (fun _ => false)), ?_, by funext y; rfl⟩
            exact Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
          · simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
              true_and] at hf
            rcases hf with ⟨⟨r, rfl⟩, hne1, hne2⟩
            have h1_nt : subfn B φ r ≠ (fun _ => true) := by
              intro h
              apply hne2
              rw [subfn_or, h]
              funext y
              rfl
            have h2_nt : subfn B ψ r ≠ (fun _ => true) := by
              intro h
              apply hne2
              rw [subfn_or, h]
              funext y
              simp
            have hm1 : subfn B φ r ∈ A₁ := by
              by_cases hf0 : subfn B φ r = (fun _ => false)
              · rw [hf0]; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (by
                  simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image,
                    Finset.mem_univ, true_and]
                  exact ⟨⟨r, rfl⟩, hf0, h1_nt⟩)
            have hm2 : subfn B ψ r ∈ A₂ := by
              by_cases hf0 : subfn B ψ r = (fun _ => false)
              · rw [hf0]; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (by
                  simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image,
                    Finset.mem_univ, true_and]
                  exact ⟨⟨r, rfl⟩, hf0, h2_nt⟩)
            rw [Finset.mem_image]
            exact ⟨(subfn B φ r, subfn B ψ r), Finset.mem_product.mpr ⟨hm1, hm2⟩,
              (subfn_or B φ ψ r).symm⟩
        have hnf : (fun _ : B → Bool => false) ∉ nonConstSubfns B (.or φ ψ) := by
          simp [nonConstSubfns]
        have hnf1 : (fun _ : B → Bool => false) ∉ nonConstSubfns B φ := by
          simp [nonConstSubfns]
        have hnf2 : (fun _ : B → Bool => false) ∉ nonConstSubfns B ψ := by
          simp [nonConstSubfns]
        have hcard : (nonConstSubfns B (.or φ ψ)).card + 1 ≤ A₁.card * A₂.card := by
          calc (nonConstSubfns B (.or φ ψ)).card + 1
              = (insert (fun _ => false) (nonConstSubfns B (.or φ ψ))).card := by
                rw [Finset.card_insert_of_notMem hnf]
            _ ≤ ((A₁ ×ˢ A₂).image (fun p y => p.1 y || p.2 y)).card := Finset.card_le_card hsub
            _ ≤ (A₁ ×ˢ A₂).card := Finset.card_image_le
            _ = A₁.card * A₂.card := Finset.card_product A₁ A₂
        have hA1 : A₁.card = (nonConstSubfns B φ).card + 1 := Finset.card_insert_of_notMem hnf1
        have hA2 : A₂.card = (nonConstSubfns B ψ).card + 1 := Finset.card_insert_of_notMem hnf2
        rw [hA1, hA2] at hcard
        rw [pow_add]
        exact le_trans hcard (Nat.mul_le_mul (ih₁ h1p) (ih₂ h2p))

lemma nechiporuk_block_le {N : ℕ} {γ : Type*} (B : Finset (Fin N)) (φ : DMFormula N)
    (M : ℕ) (hM : 1 ≤ M) (Fam : Finset γ) (ρ : γ → (Fin N → Bool))
    (hcard : 2 ^ M ≤ Fam.card + 1)
    (hnc : ∀ c ∈ Fam, subfn B φ (ρ c) ≠ (fun _ => false) ∧ subfn B φ (ρ c) ≠ (fun _ => true))
    (hinj : ∀ c₁ ∈ Fam, ∀ c₂ ∈ Fam, subfn B φ (ρ c₁) = subfn B φ (ρ c₂) → c₁ = c₂) :
    M ≤ leavesIn B φ := by
  have himg : Fam.image (fun c => subfn B φ (ρ c)) ⊆ nonConstSubfns B φ := by
    intro f hf
    rw [Finset.mem_image] at hf
    rcases hf with ⟨c, hc, rfl⟩
    simp only [nonConstSubfns, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨ρ c, rfl⟩, (hnc c hc).1, (hnc c hc).2⟩
  have hle_nc : Fam.card ≤ (nonConstSubfns B φ).card := by
    calc Fam.card
        = (Fam.image (fun c => subfn B φ (ρ c))).card :=
          (Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ heq => hinj c₁ hc₁ c₂ hc₂ heq).symm
      _ ≤ (nonConstSubfns B φ).card := Finset.card_le_card himg
  have hpow2 : 2 ≤ 2 ^ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hM
  have hpos_L : 1 ≤ leavesIn B φ := by
    by_contra h0
    have hz : leavesIn B φ = 0 := by omega
    have hcz := card_nonConstSubfns_zero B φ hz
    omega
  have hpow : 2 ^ M ≤ 2 ^ (leavesIn B φ) := by
    calc 2 ^ M ≤ Fam.card + 1 := hcard
      _ ≤ (nonConstSubfns B φ).card + 1 := Nat.add_le_add_right hle_nc 1
      _ ≤ 2 ^ (leavesIn B φ) := card_nonConstSubfns_le B φ hpos_L
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow

end Nechiporuk

def edgeIdx (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

lemma two_dvd_mul_pred (j : ℕ) : 2 ∣ j * (j - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    cases j with
    | zero => simp
    | succ k =>
      have heq : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      rw [Nat.add_sub_cancel, heq]
      exact dvd_add ih (dvd_mul_right 2 (k + 1))

lemma edgeIdx_succ_bound (j : ℕ) : j * (j - 1) / 2 + j = (j + 1) * j / 2 := by
  have hd : 2 ∣ j * (j - 1) := two_dvd_mul_pred j
  rcases hd with ⟨t, ht⟩
  have h1 : j * (j - 1) / 2 = t := by
    rw [ht]
    exact Nat.mul_div_right t (by omega)
  have h2 : (j + 1) * j = 2 * (t + j) := by
    cases j with
    | zero =>
      simp at ht
      omega
    | succ m =>
      have : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      rw [this]
      simp only [Nat.add_sub_cancel] at ht
      omega
  rw [h1, h2]
  exact (Nat.mul_div_right (t + j) (by omega)).symm

lemma edgeIdx_lt {n i j : ℕ} (hij : i < j) (hj : j < n) :
    edgeIdx i j < n * (n - 1) / 2 := by
  have h1 : edgeIdx i j < (j + 1) * j / 2 := by
    rw [edgeIdx, ← edgeIdx_succ_bound j]
    omega
  have h2 : (j + 1) * j ≤ n * (n - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact lt_of_lt_of_le h1 (Nat.div_le_div_right h2)

lemma edgeIdx_lt_of_lt {i₁ j₁ i₂ j₂ : ℕ} (h1 : i₁ < j₁) (hj : j₁ < j₂) :
    edgeIdx i₁ j₁ < edgeIdx i₂ j₂ := by
  have ha : edgeIdx i₁ j₁ < (j₁ + 1) * j₁ / 2 := by
    rw [edgeIdx, ← edgeIdx_succ_bound j₁]
    omega
  have hb : (j₁ + 1) * j₁ / 2 ≤ j₂ * (j₂ - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  have hc : j₂ * (j₂ - 1) / 2 ≤ edgeIdx i₂ j₂ := Nat.le_add_right _ _
  exact lt_of_lt_of_le ha (le_trans hb hc)

lemma edgeIdx_inj {i₁ j₁ i₂ j₂ : ℕ} (h1 : i₁ < j₁) (h2 : i₂ < j₂)
    (heq : edgeIdx i₁ j₁ = edgeIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exfalso
    exact ne_of_lt (edgeIdx_lt_of_lt h1 hlt) heq
  · simp only [edgeIdx, Nat.add_left_cancel_iff] at heq
    exact ⟨heq, rfl⟩
  · exfalso
    exact ne_of_gt (edgeIdx_lt_of_lt h2 hgt) heq

lemma getD_ofFn_eq {N : ℕ} (x : Fin N → Bool) (idx : ℕ) (h : idx < N) :
    (List.ofFn x).getD idx false = x ⟨idx, h⟩ := by
  have hlen : idx < (List.ofFn x).length := by simp [h]
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_ofFn]

inductive VTag (g a a' u : ℕ) : Type
  | center : VTag g a a' u
  | leftPart : Fin a → Fin g → VTag g a a' u
  | rightPart : Fin a' → Fin g → VTag g a a' u
  | leftTrans : (Fin a → Fin g) → VTag g a a' u
  | rightTrans : (Fin a' → Fin g) → VTag g a a' u
  | univVert : Fin u → VTag g a a' u
  deriving DecidableEq

def vtagEquiv (g a a' u : ℕ) :
    VTag g a a' u ≃
      Unit ⊕ (Fin a × Fin g) ⊕ (Fin a' × Fin g) ⊕
      (Fin a → Fin g) ⊕ (Fin a' → Fin g) ⊕ Fin u where
  toFun
    | .center => Sum.inl ()
    | .leftPart r c => Sum.inr (Sum.inl (r, c))
    | .rightPart r c => Sum.inr (Sum.inr (Sum.inl (r, c)))
    | .leftTrans t => Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))
    | .rightTrans t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))
    | .univVert v => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr v))))
  invFun
    | Sum.inl () => .center
    | Sum.inr (Sum.inl (r, c)) => .leftPart r c
    | Sum.inr (Sum.inr (Sum.inl (r, c))) => .rightPart r c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => .leftTrans t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) => .rightTrans t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr v)))) => .univVert v
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨r, c⟩ | ⟨r, c⟩ | t | t | v <;> rfl

instance instFintypeVTag (g a a' u : ℕ) : Fintype (VTag g a a' u) :=
  Fintype.ofEquiv _ (vtagEquiv g a a' u).symm

abbrev TransPair (g a a' : ℕ) := (Fin a → Fin g) × (Fin a' → Fin g)

abbrev StarLeaf (g a a' : ℕ) := (Fin a × Fin g) ⊕ (Fin a' × Fin g)

def starAdj {g a a' u : ℕ} (F : Finset (TransPair g a a'))
    (y : StarLeaf g a a' → Bool) : VTag g a a' u → VTag g a a' u → Bool
  | .center, .center => false
  | .center, .leftPart r c => y (Sum.inl (r, c))
  | .center, .rightPart r c => y (Sum.inr (r, c))
  | .center, .leftTrans _ => true
  | .center, .rightTrans _ => true
  | .center, .univVert _ => true
  | .leftPart r c, .center => y (Sum.inl (r, c))
  | .leftPart r₁ _, .leftPart r₂ _ => decide (r₁ ≠ r₂)
  | .leftPart _ _, .rightPart _ _ => true
  | .leftPart r c, .leftTrans t => decide (t r = c)
  | .leftPart _ _, .rightTrans _ => true
  | .leftPart _ _, .univVert _ => true
  | .rightPart r c, .center => y (Sum.inr (r, c))
  | .rightPart _ _, .leftPart _ _ => true
  | .rightPart r₁ _, .rightPart r₂ _ => decide (r₁ ≠ r₂)
  | .rightPart _ _, .leftTrans _ => true
  | .rightPart r c, .rightTrans t => decide (t r = c)
  | .rightPart _ _, .univVert _ => true
  | .leftTrans _, .center => true
  | .leftTrans t, .leftPart r c => decide (t r = c)
  | .leftTrans _, .rightPart _ _ => true
  | .leftTrans _, .leftTrans _ => false
  | .leftTrans t₁, .rightTrans t₂ => decide ((t₁, t₂) ∈ F)
  | .leftTrans _, .univVert _ => true
  | .rightTrans _, .center => true
  | .rightTrans _, .leftPart _ _ => true
  | .rightTrans t, .rightPart r c => decide (t r = c)
  | .rightTrans t₂, .leftTrans t₁ => decide ((t₁, t₂) ∈ F)
  | .rightTrans _, .rightTrans _ => false
  | .rightTrans _, .univVert _ => true
  | .univVert _, .center => true
  | .univVert _, .leftPart _ _ => true
  | .univVert _, .rightPart _ _ => true
  | .univVert _, .leftTrans _ => true
  | .univVert _, .rightTrans _ => true
  | .univVert v₁, .univVert v₂ => decide (v₁ ≠ v₂)

lemma starAdj_symm {g a a' u : ℕ} (F : Finset (TransPair g a a'))
    (y : StarLeaf g a a' → Bool) (v₁ v₂ : VTag g a a' u) :
    starAdj F y v₁ v₂ = starAdj F y v₂ v₁ := by
  cases v₁ <;> cases v₂ <;> simp [starAdj, ne_comm]

def coreColor {g a a' u : ℕ} : VTag g a a' u → Option (Fin (a + a' + 3))
  | .center => some ⟨0, by omega⟩
  | .leftPart r _ => some ⟨1 + r.1, by omega⟩
  | .rightPart r _ => some ⟨1 + a + r.1, by omega⟩
  | .leftTrans _ => some ⟨1 + a + a', by omega⟩
  | .rightTrans _ => some ⟨2 + a + a', by omega⟩
  | .univVert _ => none

lemma starAdj_ne_color {g a a' u : ℕ} (F : Finset (TransPair g a a'))
    (y : StarLeaf g a a' → Bool) (v₁ v₂ : VTag g a a' u) (c : Fin (a + a' + 3))
    (h1 : coreColor v₁ = some c) (h2 : coreColor v₂ = some c) :
    starAdj F y v₁ v₂ = false := by
  cases v₁ with
  | center =>
    cases v₂ <;> simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at h1 h2 <;>
      first | contradiction | omega | (simp [starAdj]; done)
  | leftPart r₁ c₁ =>
    cases v₂ with
    | leftPart r₂ c₂ =>
      simp only [coreColor, Option.some.injEq, Fin.ext_iff] at h1 h2
      have hr : r₁ = r₂ := Fin.ext (by omega)
      simp [starAdj, hr]
    | _ =>
      simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at h1 h2 <;>
        first | contradiction | omega
  | rightPart r₁ c₁ =>
    cases v₂ with
    | rightPart r₂ c₂ =>
      simp only [coreColor, Option.some.injEq, Fin.ext_iff] at h1 h2
      have hr : r₁ = r₂ := Fin.ext (by omega)
      simp [starAdj, hr]
    | _ =>
      simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at h1 h2 <;>
        first | contradiction | omega
  | leftTrans t₁ =>
    cases v₂ <;> simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at h1 h2 <;>
      first | contradiction | omega | (simp [starAdj]; done)
  | rightTrans t₁ =>
    cases v₂ <;> simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at h1 h2 <;>
      first | contradiction | omega | (simp [starAdj]; done)
  | univVert w₁ =>
    simp [coreColor] at h1

lemma tag_clique_iff {g a a' u : ℕ} (F : Finset (TransPair g a a'))
    (y : StarLeaf g a a' → Bool) :
    (∃ S : Finset (VTag g a a' u), S.card = a + a' + 3 + u ∧
      ∀ v₁ ∈ S, ∀ v₂ ∈ S, v₁ ≠ v₂ → starAdj F y v₁ v₂ = true) ↔
    ∃ p ∈ F, (∀ r : Fin a, y (Sum.inl (r, p.1 r)) = true) ∧
      (∀ r : Fin a', y (Sum.inr (r, p.2 r)) = true) := by
  constructor
  · rintro ⟨S, hcard, hclq⟩
    let S_core := S.filter (fun v => (coreColor v).isSome = true)
    let S_univ := S.filter (fun v => ¬ ((coreColor v).isSome = true))
    have hdisj_cu : Disjoint S_core S_univ := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [S_core, S_univ, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hunion_cu : S_core ∪ S_univ = S := by
      ext v
      simp only [S_core, S_univ, Finset.mem_union, Finset.mem_filter]
      tauto
    have hpart : S_core.card + S_univ.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj_cu, hunion_cu]
    have huniv_sub : S_univ ⊆ Finset.univ.image (VTag.univVert : Fin u → VTag g a a' u) := by
      intro v hv
      simp only [S_univ, Finset.mem_filter] at hv
      cases v with
      | univVert w => exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩
      | _ => simp [coreColor] at hv
    have huniv_le : S_univ.card ≤ u := by
      calc S_univ.card ≤ (Finset.univ.image (VTag.univVert : Fin u → VTag g a a' u)).card :=
            Finset.card_le_card huniv_sub
        _ ≤ (Finset.univ : Finset (Fin u)).card := Finset.card_image_le
        _ = u := Finset.card_fin u
    have hcore_ge : a + a' + 3 ≤ S_core.card := by omega
    let colOf : VTag g a a' u → Fin (a + a' + 3) :=
      fun v => (coreColor v).getD ⟨0, by omega⟩
    have hcol_some : ∀ v ∈ S_core, coreColor v = some (colOf v) := by
      intro v hv
      simp only [S_core, Finset.mem_filter] at hv
      cases h : coreColor v with
      | none => simp [h] at hv
      | some c => simp [colOf, h]
    have hcol_inj : Set.InjOn colOf (S_core : Set (VTag g a a' u)) := by
      intro v₁ hv₁ v₂ hv₂ heq
      by_contra hne
      have hadj := hclq v₁ (Finset.mem_filter.mp hv₁).1 v₂ (Finset.mem_filter.mp hv₂).1 hne
      have hfalse := starAdj_ne_color F y v₁ v₂ (colOf v₁)
        (hcol_some v₁ hv₁) (heq ▸ hcol_some v₂ hv₂)
      rw [hfalse] at hadj
      contradiction
    have himg_card : (S_core.image colOf).card = S_core.card :=
      Finset.card_image_of_injOn hcol_inj
    have himg_univ : S_core.image colOf = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hle : (S_core.image colOf).card ≤ Fintype.card (Fin (a + a' + 3)) :=
        Finset.card_le_univ _
      rw [Fintype.card_fin] at hle
      rw [Fintype.card_fin]
      omega
    have hex_color : ∀ c : Fin (a + a' + 3), ∃ v ∈ S_core, coreColor v = some c := by
      intro c
      have hc : c ∈ S_core.image colOf := by rw [himg_univ]; exact Finset.mem_univ c
      rcases Finset.mem_image.mp hc with ⟨v, hv, rfl⟩
      exact ⟨v, hv, hcol_some v hv⟩
    have hcenter : VTag.center ∈ S := by
      rcases hex_color ⟨0, by omega⟩ with ⟨v, hv, hcv⟩
      have hvs : v ∈ S := (Finset.mem_filter.mp hv).1
      cases v with
      | center => exact hvs
      | _ =>
        simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at hcv <;>
          first | contradiction | omega
    have hleftTrans : ∃ T₁ : Fin a → Fin g, VTag.leftTrans T₁ ∈ S := by
      rcases hex_color ⟨1 + a + a', by omega⟩ with ⟨v, hv, hcv⟩
      have hvs : v ∈ S := (Finset.mem_filter.mp hv).1
      cases v with
      | leftTrans T₁ => exact ⟨T₁, hvs⟩
      | _ =>
        simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at hcv <;>
          first | contradiction | omega
    have hrightTrans : ∃ T₂ : Fin a' → Fin g, VTag.rightTrans T₂ ∈ S := by
      rcases hex_color ⟨2 + a + a', by omega⟩ with ⟨v, hv, hcv⟩
      have hvs : v ∈ S := (Finset.mem_filter.mp hv).1
      cases v with
      | rightTrans T₂ => exact ⟨T₂, hvs⟩
      | _ =>
        simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at hcv <;>
          first | contradiction | omega
    rcases hleftTrans with ⟨T₁, hT₁⟩
    rcases hrightTrans with ⟨T₂, hT₂⟩
    have hF : (T₁, T₂) ∈ F := by
      have hadj := hclq (VTag.leftTrans T₁) hT₁ (VTag.rightTrans T₂) hT₂ (by simp)
      simpa [starAdj] using hadj
    refine ⟨(T₁, T₂), hF, ?_, ?_⟩
    · intro r
      rcases hex_color ⟨1 + r.1, by omega⟩ with ⟨v, hv, hcv⟩
      have hvs : v ∈ S := (Finset.mem_filter.mp hv).1
      cases v with
      | leftPart r' c =>
        simp only [coreColor, Option.some.injEq, Fin.ext_iff] at hcv
        have hr : r' = r := Fin.ext (by omega)
        subst hr
        have htc := hclq (VTag.leftPart r' c) hvs (VTag.leftTrans T₁) hT₁ (by simp)
        simp only [starAdj, decide_eq_true_eq] at htc
        dsimp only
        rw [htc]
        have hcc := hclq VTag.center hcenter (VTag.leftPart r' c) hvs (by simp)
        simpa [starAdj] using hcc
      | _ =>
        simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at hcv <;>
          first | contradiction | omega
    · intro r
      rcases hex_color ⟨1 + a + r.1, by omega⟩ with ⟨v, hv, hcv⟩
      have hvs : v ∈ S := (Finset.mem_filter.mp hv).1
      cases v with
      | rightPart r' c =>
        simp only [coreColor, Option.some.injEq, Fin.ext_iff] at hcv
        have hr : r' = r := Fin.ext (by omega)
        subst hr
        have htc := hclq (VTag.rightPart r' c) hvs (VTag.rightTrans T₂) hT₂ (by simp)
        simp only [starAdj, decide_eq_true_eq] at htc
        dsimp only
        rw [htc]
        have hcc := hclq VTag.center hcenter (VTag.rightPart r' c) hvs (by simp)
        simpa [starAdj] using hcc
      | _ =>
        simp only [coreColor, Option.some.injEq, Fin.ext_iff, reduceCtorEq] at hcv <;>
          first | contradiction | omega
  · rintro ⟨⟨T₁, T₂⟩, hF, hy₁, hy₂⟩
    let S1 : Finset (VTag g a a' u) := {VTag.center, VTag.leftTrans T₁, VTag.rightTrans T₂}
    let S2 : Finset (VTag g a a' u) := Finset.univ.image (fun r : Fin a => VTag.leftPart r (T₁ r))
    let S3 : Finset (VTag g a a' u) := Finset.univ.image (fun r : Fin a' => VTag.rightPart r (T₂ r))
    let S4 : Finset (VTag g a a' u) := Finset.univ.image (fun v : Fin u => VTag.univVert v)
    let S : Finset (VTag g a a' u) := S1 ∪ S2 ∪ S3 ∪ S4
    have hS1 : S1.card = 3 := by
      simp [S1]
    have hS2 : S2.card = a := by
      rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by injection h), Finset.card_fin]
    have hS3 : S3.card = a' := by
      rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by injection h), Finset.card_fin]
    have hS4 : S4.card = u := by
      rw [Finset.card_image_of_injective _ (fun v₁ v₂ h => by injection h), Finset.card_fin]
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [S1, S2, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and] at hv1 hv2
      rcases hv2 with ⟨r, rfl⟩
      rcases hv1 with h | h | h <;> cases h
    have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]
      intro v hv12 hv3
      simp only [S1, S2, S3, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hv12 hv3
      rcases hv3 with ⟨r, rfl⟩
      rcases hv12 with (h | h | h) | ⟨r', h⟩ <;> cases h
    have hd123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := by
      rw [Finset.disjoint_left]
      intro v hv123 hv4
      simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hv123 hv4
      rcases hv4 with ⟨w, rfl⟩
      rcases hv123 with ((h | h | h) | ⟨r, h⟩) | ⟨r, h⟩ <;> cases h
    have hcard : S.card = a + a' + 3 + u := by
      simp only [S]
      rw [Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
        Finset.card_union_of_disjoint hd12, hS1, hS2, hS3, hS4]
      omega
    refine ⟨S, hcard, ?_⟩
    intro v₁ hv₁ v₂ hv₂ hne
    simp only [S, S1, S2, S3, S4, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hv₁ hv₂
    rcases hv₁ with (((rfl | rfl | rfl) | ⟨r₁, rfl⟩) | ⟨r₁, rfl⟩) | ⟨w₁, rfl⟩ <;>
    rcases hv₂ with (((rfl | rfl | rfl) | ⟨r₂, rfl⟩) | ⟨r₂, rfl⟩) | ⟨w₂, rfl⟩ <;>
    simp only [starAdj, decide_eq_true_eq] <;>
    first | rfl | exact hF | exact hy₁ _ | exact hy₂ _ | exact absurd rfl hne | (intro h; subst h; exact hne rfl)

noncomputable section BlockEmbedding

open Classical

def blockStarIdx {n g a a' : ℕ} (i q : ℕ) (t : Fin (g * (a + a')))
    (hq : q < (n - 1 - i) / (g * (a + a'))) : Fin n :=
  ⟨i + 1 + q * (g * (a + a')) + t.1, by
    have hmul : (q + 1) * (g * (a + a')) ≤ n - 1 - i := by
      calc (q + 1) * (g * (a + a'))
          ≤ ((n - 1 - i) / (g * (a + a'))) * (g * (a + a')) :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hq)
        _ ≤ n - 1 - i := Nat.div_mul_le_self _ _
    have hlt : i + 1 + q * (g * (a + a')) + t.1 < i + 1 + (q + 1) * (g * (a + a')) := by
      have : (q + 1) * (g * (a + a')) = q * (g * (a + a')) + g * (a + a') := by ring
      omega
    have hpos : 0 < n - 1 - i := by
      have : 0 < (n - 1 - i) / (g * (a + a')) := Nat.zero_lt_of_lt hq
      exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at this)
    omega⟩

def starLeafIdx {g a a' : ℕ} : StarLeaf g a a' → Fin (g * (a + a'))
  | Sum.inl (r, c) => ⟨r.1 * g + c.1, by
      have h1 : (r.1 + 1) * g ≤ a * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt r.2)
      have h2 : a * g ≤ (a + a') * g := Nat.mul_le_mul_right g (Nat.le_add_right a a')
      have h3 : r.1 * g + c.1 < (r.1 + 1) * g := by
        have : (r.1 + 1) * g = r.1 * g + g := by ring
        omega
      have h4 : (a + a') * g = g * (a + a') := Nat.mul_comm _ _
      omega⟩
  | Sum.inr (r, c) => ⟨a * g + r.1 * g + c.1, by
      have h1 : (r.1 + 1) * g ≤ a' * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt r.2)
      have h2 : r.1 * g + c.1 < (r.1 + 1) * g := by
        have : (r.1 + 1) * g = r.1 * g + g := by ring
        omega
      have h3 : g * (a + a') = a * g + a' * g := by ring
      omega⟩

lemma starLeafIdx_inj {g a a' : ℕ} : Function.Injective (@starLeafIdx g a a') := by
  intro x₁ x₂ heq
  rcases x₁ with ⟨r₁, c₁⟩ | ⟨r₁, c₁⟩ <;> rcases x₂ with ⟨r₂, c₂⟩ | ⟨r₂, c₂⟩ <;>
  simp only [starLeafIdx, Fin.ext_iff] at heq
  · have hr : r₁.1 = r₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : (r₁.1 + 1) * g ≤ r₂.1 * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt h)
        have : (r₁.1 + 1) * g = r₁.1 * g + g := by ring
        omega
      · have : (r₂.1 + 1) * g ≤ r₁.1 * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt h)
        have : (r₂.1 + 1) * g = r₂.1 * g + g := by ring
        omega
    have hc : c₁.1 = c₂.1 := by rw [hr] at heq; omega
    rw [Fin.ext hr, Fin.ext hc]
  · exfalso
    have h1 : (r₁.1 + 1) * g ≤ a * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt r₁.2)
    have h2 : (r₁.1 + 1) * g = r₁.1 * g + g := by ring
    omega
  · exfalso
    have h1 : (r₂.1 + 1) * g ≤ a * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt r₂.2)
    have h2 : (r₂.1 + 1) * g = r₂.1 * g + g := by ring
    omega
  · have hr : r₁.1 = r₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : (r₁.1 + 1) * g ≤ r₂.1 * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt h)
        have : (r₁.1 + 1) * g = r₁.1 * g + g := by ring
        omega
      · have : (r₂.1 + 1) * g ≤ r₁.1 * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt h)
        have : (r₂.1 + 1) * g = r₂.1 * g + g := by ring
        omega
    have hc : c₁.1 = c₂.1 := by rw [hr] at heq; omega
    rw [Fin.ext hr, Fin.ext hc]

def blockEdgeFin {n g a a' : ℕ} (i q : ℕ) (hq : q < (n - 1 - i) / (g * (a + a')))
    (t : Fin (g * (a + a'))) : Fin (n * (n - 1) / 2) :=
  ⟨edgeIdx i (blockStarIdx i q t hq).1, edgeIdx_lt (by simp [blockStarIdx]; omega) (blockStarIdx i q t hq).2⟩

def blockEdges {n g a a' : ℕ} (i q : ℕ) (hq : q < (n - 1 - i) / (g * (a + a'))) :
    Finset (Fin (n * (n - 1) / 2)) :=
  Finset.univ.image (blockEdgeFin i q hq)

lemma blockEdges_disjoint {n g a a' : ℕ}
    (i₁ q₁ : ℕ) (hq₁ : q₁ < (n - 1 - i₁) / (g * (a + a')))
    (i₂ q₂ : ℕ) (hq₂ : q₂ < (n - 1 - i₂) / (g * (a + a')))
    (hne : (i₁, q₁) ≠ (i₂, q₂)) :
    Disjoint (blockEdges i₁ q₁ hq₁) (blockEdges i₂ q₂ hq₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  simp only [blockEdges, Finset.mem_image, Finset.mem_univ, true_and] at he₁ he₂
  rcases he₁ with ⟨t₁, rfl⟩
  rcases he₂ with ⟨t₂, ht₂⟩
  have hval : edgeIdx i₂ (blockStarIdx i₂ q₂ t₂ hq₂).1 =
      edgeIdx i₁ (blockStarIdx i₁ q₁ t₁ hq₁).1 := congrArg Fin.val ht₂
  have hinj := edgeIdx_inj (by simp [blockStarIdx]; omega) (by simp [blockStarIdx]; omega) hval
  have hi : i₂ = i₁ := hinj.1
  have hv : blockStarIdx i₂ q₂ t₂ hq₂ = ⟨(blockStarIdx i₁ q₁ t₁ hq₁).1,
      (blockStarIdx i₁ q₁ t₁ hq₁).2⟩ := Fin.ext hinj.2
  have hv' : i₂ + 1 + q₂ * (g * (a + a')) + t₂.1 =
      i₁ + 1 + q₁ * (g * (a + a')) + t₁.1 := hinj.2
  rw [hi] at hv'
  have hqt : q₂ * (g * (a + a')) + t₂.1 = q₁ * (g * (a + a')) + t₁.1 := by omega
  have hqeq : q₂ = q₁ := by
    by_contra hqne
    rcases lt_or_gt_of_ne hqne with hlt | hgt
    · have : (q₂ + 1) * (g * (a + a')) ≤ q₁ * (g * (a + a')) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
      have : (q₂ + 1) * (g * (a + a')) = q₂ * (g * (a + a')) + g * (a + a') := by ring
      omega
    · have : (q₁ + 1) * (g * (a + a')) ≤ q₂ * (g * (a + a')) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hgt)
      have : (q₁ + 1) * (g * (a + a')) = q₁ * (g * (a + a')) + g * (a + a') := by ring
      omega
  exact hne (Prod.ext hi.symm hqeq.symm)

lemma exists_block_embedding {n k g a a' : ℕ}
    (hg : 2 ≤ g) (ha : 1 ≤ a + a') (hk : a + a' + 3 ≤ k)
    (hroom : g ^ a + g ^ a' + (g - 1) * (a + a') + k ≤ n + 2)
    (i q : ℕ) (hi : i < n) (hq : q < (n - 1 - i) / (g * (a + a'))) :
    ∃ emb : VTag g a a' (k - (a + a' + 3)) ↪ Fin n,
      emb VTag.center = ⟨i, hi⟩ ∧
      (∀ r c, emb (VTag.leftPart r c) = blockStarIdx i q (starLeafIdx (Sum.inl (r, c))) hq) ∧
      (∀ r c, emb (VTag.rightPart r c) = blockStarIdx i q (starLeafIdx (Sum.inr (r, c))) hq) := by
  let u := k - (a + a' + 3)
  let leavesSet : Finset (Fin n) := Finset.univ.image (fun t => blockStarIdx i q t hq)
  let usedSet : Finset (Fin n) := insert ⟨i, hi⟩ leavesSet
  let restSet : Finset (Fin n) := Finset.univ \ usedSet
  have hleaves_card : leavesSet.card = g * (a + a') := by
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => by
      simp only [blockStarIdx, Fin.ext_iff] at h
      exact Fin.ext (by omega)), Finset.card_fin]
  have hnot_in : (⟨i, hi⟩ : Fin n) ∉ leavesSet := by
    simp only [leavesSet, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro t h
    simp only [blockStarIdx, Fin.ext_iff] at h
    omega
  have hused_card : usedSet.card = 1 + g * (a + a') := by
    rw [Finset.card_insert_of_notMem hnot_in, hleaves_card]
    omega
  have hrest_card : restSet.card = n - (1 + g * (a + a')) := by
    have h1 : restSet.card + usedSet.card = (Finset.univ : Finset (Fin n)).card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    rw [Finset.card_univ, Fintype.card_fin, hused_card] at h1
    omega
  have hga_pos : 1 ≤ g ^ a := Nat.one_le_pow _ _ (by omega)
  have hga'_pos : 1 ≤ g ^ a' := Nat.one_le_pow _ _ (by omega)
  have hneed_le : g ^ a + g ^ a' + u ≤ restSet.card := by
    rw [hrest_card]
    have hmul : (g - 1) * (a + a') + (a + a') = g * (a + a') := by
      have : (g - 1 + 1) * (a + a') = g * (a + a') := by rw [Nat.sub_add_cancel (by omega)]
      linarith
    omega
  let Extra := (Fin a → Fin g) ⊕ (Fin a' → Fin g) ⊕ Fin u
  have hExtra_card : Fintype.card Extra = g ^ a + g ^ a' + u := by
    simp [Extra, Fintype.card_sum, Fintype.card_pi, Fintype.card_fin, add_assoc]
  let eExtra : Extra ≃ Fin (g ^ a + g ^ a' + u) := Fintype.equivFinOfCardEq hExtra_card
  let eRest : restSet ≃ Fin restSet.card := Fintype.equivFinOfCardEq (Fintype.card_coe restSet)
  let placeExtra : Extra → Fin n := fun z =>
    (eRest.symm ⟨(eExtra z).1, lt_of_lt_of_le (eExtra z).2 hneed_le⟩).1
  have hplace_mem : ∀ z, placeExtra z ∈ restSet := fun z => (eRest.symm _).2
  have hplace_inj : Function.Injective placeExtra := by
    intro z₁ z₂ h
    have hs : eRest.symm ⟨(eExtra z₁).1, lt_of_lt_of_le (eExtra z₁).2 hneed_le⟩ =
        eRest.symm ⟨(eExtra z₂).1, lt_of_lt_of_le (eExtra z₂).2 hneed_le⟩ := Subtype.ext h
    have hf := eRest.symm.injective hs
    exact eExtra.injective (Fin.ext (by simpa [Fin.ext_iff] using hf))
  let f : VTag g a a' u → Fin n
    | .center => ⟨i, hi⟩
    | .leftPart r c => blockStarIdx i q (starLeafIdx (Sum.inl (r, c))) hq
    | .rightPart r c => blockStarIdx i q (starLeafIdx (Sum.inr (r, c))) hq
    | .leftTrans t => placeExtra (Sum.inl t)
    | .rightTrans t => placeExtra (Sum.inr (Sum.inl t))
    | .univVert v => placeExtra (Sum.inr (Sum.inr v))
  have hf_used_leaf : ∀ sl : StarLeaf g a a',
      blockStarIdx i q (starLeafIdx sl) hq ∈ usedSet := fun sl =>
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨starLeafIdx sl, Finset.mem_univ _, rfl⟩)
  have hf_used_center : (⟨i, hi⟩ : Fin n) ∈ usedSet := Finset.mem_insert_self _ _
  have hdisj_ur : ∀ v₁ v₂, v₁ ∈ usedSet → v₂ ∈ restSet → v₁ ≠ v₂ := by
    intro v₁ v₂ h1 h2 heq
    subst heq
    exact (Finset.mem_sdiff.mp h2).2 h1
  have hstar_inj : ∀ sl₁ sl₂ : StarLeaf g a a',
      blockStarIdx i q (starLeafIdx sl₁) hq = blockStarIdx i q (starLeafIdx sl₂) hq →
      sl₁ = sl₂ := by
    intro sl₁ sl₂ h
    simp only [blockStarIdx, Fin.ext_iff] at h
    exact starLeafIdx_inj (Fin.ext (by omega))
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ h
    cases x₁ with
    | center =>
      cases x₂ with
      | center => rfl
      | leftPart r c =>
        exfalso
        dsimp only [f] at h
        exact hnot_in (by rw [h]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      | rightPart r c =>
        exfalso
        dsimp only [f] at h
        exact hnot_in (by rw [h]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      | leftTrans t =>
        exfalso; exact hdisj_ur _ _ hf_used_center (hplace_mem _) h
      | rightTrans t =>
        exfalso; exact hdisj_ur _ _ hf_used_center (hplace_mem _) h
      | univVert v =>
        exfalso; exact hdisj_ur _ _ hf_used_center (hplace_mem _) h
    | leftPart r₁ c₁ =>
      cases x₂ with
      | center =>
        exfalso
        dsimp only [f] at h
        exact hnot_in (by rw [← h]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      | leftPart r₂ c₂ =>
        have := hstar_inj (Sum.inl (r₁, c₁)) (Sum.inl (r₂, c₂)) h
        cases this; rfl
      | rightPart r₂ c₂ =>
        have := hstar_inj (Sum.inl (r₁, c₁)) (Sum.inr (r₂, c₂)) h
        cases this
      | leftTrans t =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inl (r₁, c₁))) (hplace_mem _) h
      | rightTrans t =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inl (r₁, c₁))) (hplace_mem _) h
      | univVert v =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inl (r₁, c₁))) (hplace_mem _) h
    | rightPart r₁ c₁ =>
      cases x₂ with
      | center =>
        exfalso
        dsimp only [f] at h
        exact hnot_in (by rw [← h]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      | leftPart r₂ c₂ =>
        have := hstar_inj (Sum.inr (r₁, c₁)) (Sum.inl (r₂, c₂)) h
        cases this
      | rightPart r₂ c₂ =>
        have := hstar_inj (Sum.inr (r₁, c₁)) (Sum.inr (r₂, c₂)) h
        cases this; rfl
      | leftTrans t =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inr (r₁, c₁))) (hplace_mem _) h
      | rightTrans t =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inr (r₁, c₁))) (hplace_mem _) h
      | univVert v =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inr (r₁, c₁))) (hplace_mem _) h
    | leftTrans t₁ =>
      cases x₂ with
      | center =>
        exfalso; exact hdisj_ur _ _ hf_used_center (hplace_mem _) h.symm
      | leftPart r c =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inl (r, c))) (hplace_mem _) h.symm
      | rightPart r c =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inr (r, c))) (hplace_mem _) h.symm
      | leftTrans t₂ =>
        have := hplace_inj h
        cases this; rfl
      | rightTrans t₂ =>
        have := hplace_inj h
        cases this
      | univVert v =>
        have := hplace_inj h
        cases this
    | rightTrans t₁ =>
      cases x₂ with
      | center =>
        exfalso; exact hdisj_ur _ _ hf_used_center (hplace_mem _) h.symm
      | leftPart r c =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inl (r, c))) (hplace_mem _) h.symm
      | rightPart r c =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inr (r, c))) (hplace_mem _) h.symm
      | leftTrans t₂ =>
        have := hplace_inj h
        cases this
      | rightTrans t₂ =>
        have := hplace_inj h
        cases this; rfl
      | univVert v =>
        have := hplace_inj h
        cases this
    | univVert v₁ =>
      cases x₂ with
      | center =>
        exfalso; exact hdisj_ur _ _ hf_used_center (hplace_mem _) h.symm
      | leftPart r c =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inl (r, c))) (hplace_mem _) h.symm
      | rightPart r c =>
        exfalso; exact hdisj_ur _ _ (hf_used_leaf (Sum.inr (r, c))) (hplace_mem _) h.symm
      | leftTrans t₂ =>
        have := hplace_inj h
        cases this
      | rightTrans t₂ =>
        have := hplace_inj h
        cases this
      | univVert v₂ =>
        have := hplace_inj h
        cases this; rfl
  exact ⟨⟨f, hf_inj⟩, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def edgeVecOf {n g a a' u : ℕ} (emb : VTag g a a' u ↪ Fin n)
    (F : Finset (TransPair g a a')) (y : StarLeaf g a a' → Bool) :
    Fin (n * (n - 1) / 2) → Bool :=
  fun e =>
    if h : ∃ v₁ v₂ : VTag g a a' u, (emb v₁).1 < (emb v₂).1 ∧
        edgeIdx (emb v₁).1 (emb v₂).1 = e.1
    then starAdj F y h.choose h.choose_spec.choose
    else false

lemma edgeVecOf_pair {n g a a' u : ℕ} (emb : VTag g a a' u ↪ Fin n)
    (F : Finset (TransPair g a a')) (y : StarLeaf g a a' → Bool)
    (v₁ v₂ : VTag g a a' u) (hlt : (emb v₁).1 < (emb v₂).1) :
    edgeVecOf emb F y ⟨edgeIdx (emb v₁).1 (emb v₂).1, edgeIdx_lt hlt (emb v₂).2⟩ =
      starAdj F y v₁ v₂ := by
  have hex : ∃ w₁ w₂ : VTag g a a' u, (emb w₁).1 < (emb w₂).1 ∧
      edgeIdx (emb w₁).1 (emb w₂).1 = edgeIdx (emb v₁).1 (emb v₂).1 :=
    ⟨v₁, v₂, hlt, rfl⟩
  simp only [edgeVecOf, dif_pos hex]
  have hw := hex.choose_spec.choose_spec
  have hinj := edgeIdx_inj hw.1 hlt hw.2
  have h1 : hex.choose = v₁ := emb.injective (Fin.ext hinj.1)
  have h2 : hex.choose_spec.choose = v₂ := emb.injective (Fin.ext hinj.2)
  exact congrArg₂ (starAdj F y) h1 h2

lemma edgeVecOf_false_outside {n g a a' u : ℕ} (emb : VTag g a a' u ↪ Fin n)
    (F : Finset (TransPair g a a')) (y : StarLeaf g a a' → Bool)
    (p q : Fin n) (hlt : p.1 < q.1)
    (hmiss : (∀ v, emb v ≠ p) ∨ (∀ v, emb v ≠ q)) :
    edgeVecOf emb F y ⟨edgeIdx p.1 q.1, edgeIdx_lt hlt q.2⟩ = false := by
  have hnex : ¬ ∃ w₁ w₂ : VTag g a a' u, (emb w₁).1 < (emb w₂).1 ∧
      edgeIdx (emb w₁).1 (emb w₂).1 = edgeIdx p.1 q.1 := by
    rintro ⟨w₁, w₂, hwlt, hweq⟩
    have hinj := edgeIdx_inj hwlt hlt hweq
    rcases hmiss with hm | hm
    · exact hm w₁ (Fin.ext hinj.1)
    · exact hm w₂ (Fin.ext hinj.2)
  simp only [edgeVecOf, dif_neg hnex]

lemma clique_on_edgeVecOf_iff {n k g a a' : ℕ} (hk : a + a' + 3 ≤ k)
    (emb : VTag g a a' (k - (a + a' + 3)) ↪ Fin n)
    (F : Finset (TransPair g a a')) (y : StarLeaf g a a' → Bool) :
    (∃ S : Finset (Fin n), S.card = k ∧
      ∀ p ∈ S, ∀ q ∈ S, (p : ℕ) < (q : ℕ) →
        (List.ofFn (edgeVecOf emb F y)).getD ((q : ℕ) * ((q : ℕ) - 1) / 2 + (p : ℕ)) false = true) ↔
    ∃ pr ∈ F, (∀ r : Fin a, y (Sum.inl (r, pr.1 r)) = true) ∧
      (∀ r : Fin a', y (Sum.inr (r, pr.2 r)) = true) := by
  have hk_eq : a + a' + 3 + (k - (a + a' + 3)) = k := by omega
  rw [← tag_clique_iff F y, hk_eq]
  constructor
  · rintro ⟨S, hcard, hclq⟩
    have hsub : ∀ p ∈ S, ∃ v, emb v = p := by
      intro p hp
      by_contra hno
      push Not at hno
      have hgt1 : 1 < S.card := by omega
      rcases Finset.exists_mem_ne hgt1 p with ⟨q, hq, hne⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have htrue := hclq q hq p hp hlt
        change (List.ofFn (edgeVecOf emb F y)).getD (edgeIdx q.1 p.1) false = true at htrue
        rw [getD_ofFn_eq _ _ (edgeIdx_lt hlt p.2)] at htrue
        rw [edgeVecOf_false_outside emb F y q p hlt (Or.inr hno)] at htrue
        contradiction
      · have htrue := hclq p hp q hq hlt
        change (List.ofFn (edgeVecOf emb F y)).getD (edgeIdx p.1 q.1) false = true at htrue
        rw [getD_ofFn_eq _ _ (edgeIdx_lt hlt q.2)] at htrue
        rw [edgeVecOf_false_outside emb F y p q hlt (Or.inl hno)] at htrue
        contradiction
    let T : Finset (VTag g a a' (k - (a + a' + 3))) := S.attach.image (fun p => (hsub p.1 p.2).choose)
    have hmap : T.image emb = S := by
      ext p
      simp only [T, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨v, ⟨q, hq, rfl⟩, rfl⟩
        rw [(hsub q hq).choose_spec]
        exact hq
      · intro hp
        exact ⟨(hsub p hp).choose, ⟨p, hp, rfl⟩, (hsub p hp).choose_spec⟩
    have hTcard : T.card = k := by
      calc T.card = (T.image emb).card := (Finset.card_image_of_injective T emb.injective).symm
        _ = S.card := by rw [hmap]
        _ = k := hcard
    refine ⟨T, hTcard, ?_⟩
    intro v₁ hv₁ v₂ hv₂ hne
    have hp₁ : emb v₁ ∈ S := hmap ▸ Finset.mem_image_of_mem emb hv₁
    have hp₂ : emb v₂ ∈ S := hmap ▸ Finset.mem_image_of_mem emb hv₂
    have hne_val : (emb v₁).1 ≠ (emb v₂).1 := fun h => hne (emb.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hne_val with hlt | hlt
    · have htrue := hclq (emb v₁) hp₁ (emb v₂) hp₂ hlt
      change (List.ofFn (edgeVecOf emb F y)).getD (edgeIdx (emb v₁).1 (emb v₂).1) false = true at htrue
      rw [getD_ofFn_eq _ _ (edgeIdx_lt hlt (emb v₂).2)] at htrue
      rwa [edgeVecOf_pair emb F y v₁ v₂ hlt] at htrue
    · have htrue := hclq (emb v₂) hp₂ (emb v₁) hp₁ hlt
      change (List.ofFn (edgeVecOf emb F y)).getD (edgeIdx (emb v₂).1 (emb v₁).1) false = true at htrue
      rw [getD_ofFn_eq _ _ (edgeIdx_lt hlt (emb v₁).2)] at htrue
      rw [edgeVecOf_pair emb F y v₂ v₁ hlt, starAdj_symm] at htrue
      exact htrue
  · rintro ⟨T, hcard, hclq⟩
    refine ⟨T.image emb, by rw [Finset.card_image_of_injective T emb.injective, hcard], ?_⟩
    intro p hp q hq hlt
    rcases Finset.mem_image.mp hp with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨v₂, hv₂, rfl⟩
    have hne : v₁ ≠ v₂ := fun h => by subst h; omega
    change (List.ofFn (edgeVecOf emb F y)).getD (edgeIdx (emb v₁).1 (emb v₂).1) false = true
    rw [getD_ofFn_eq _ _ (edgeIdx_lt hlt (emb v₂).2), edgeVecOf_pair emb F y v₁ v₂ hlt]
    exact hclq v₁ hv₁ v₂ hv₂ hne

lemma block_leavesIn_ge {n k g a a' : ℕ}
    (hg : 2 ≤ g) (ha : 1 ≤ a + a') (hk : a + a' + 3 ≤ k)
    (hroom : g ^ a + g ^ a' + (g - 1) * (a + a') + k ≤ n + 2)
    (φ : DMFormula (n * (n - 1) / 2))
    (hφ : ∀ x : Fin (n * (n - 1) / 2) → Bool,
      φ.eval x = decide (∃ S : Finset (Fin n), S.card = k ∧
        ∀ p ∈ S, ∀ q ∈ S, (p : ℕ) < (q : ℕ) →
          (List.ofFn x).getD ((q : ℕ) * ((q : ℕ) - 1) / 2 + (p : ℕ)) false = true))
    (i q : ℕ) (hi : i < n) (hq : q < (n - 1 - i) / (g * (a + a'))) :
    g ^ (a + a') ≤ leavesIn (blockEdges i q hq) φ := by
  rcases exists_block_embedding hg ha hk hroom i q hi hq with ⟨emb, hcenter, hleft, hright⟩
  let B : Finset (Fin (n * (n - 1) / 2)) := blockEdges i q hq
  let Fam : Finset (Finset (TransPair g a a')) := Finset.univ.erase ∅
  let ρ : Finset (TransPair g a a') → (Fin (n * (n - 1) / 2) → Bool) :=
    fun F => edgeVecOf emb F (fun _ => false)
  let mkY : (StarLeaf g a a' → Bool) → (B → Bool) :=
    fun y e =>
      if h : ∃ sl : StarLeaf g a a', blockEdgeFin i q hq (starLeafIdx sl) = e.1
      then y h.choose
      else false
  have hmerge_eq : ∀ (F : Finset (TransPair g a a')) (y : StarLeaf g a a' → Bool),
      (fun e => if h : e ∈ B then mkY y ⟨e, h⟩ else ρ F e) = edgeVecOf emb F y := by
    intro F y
    funext e
    by_cases he : e ∈ B
    · rw [dif_pos he]
      simp only [B, blockEdges, Finset.mem_image, Finset.mem_univ, true_and] at he
      rcases he with ⟨t, rfl⟩
      have hsl : ∃ sl : StarLeaf g a a', starLeafIdx sl = t := by
        by_cases ht : t.1 < a * g
        · refine ⟨Sum.inl (⟨t.1 / g, ?_⟩, ⟨t.1 % g, Nat.mod_lt _ (by omega)⟩), ?_⟩
          · exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq ht (Nat.mul_comm a g))
          · simp only [starLeafIdx, Fin.ext_iff]
            have := Nat.div_add_mod t.1 g
            rw [Nat.mul_comm] at this
            omega
        · refine ⟨Sum.inr (⟨(t.1 - a * g) / g, ?_⟩, ⟨(t.1 - a * g) % g, Nat.mod_lt _ (by omega)⟩), ?_⟩
          · have hlt : t.1 - a * g < g * a' := by
              have h1 : g * (a + a') = a * g + g * a' := by ring
              omega
            exact Nat.div_lt_of_lt_mul hlt
          · simp only [starLeafIdx, Fin.ext_iff]
            have := Nat.div_add_mod (t.1 - a * g) g
            rw [Nat.mul_comm] at this
            omega
      rcases hsl with ⟨sl, rfl⟩
      have hex_sl : ∃ sl' : StarLeaf g a a',
          blockEdgeFin i q hq (starLeafIdx sl') = blockEdgeFin i q hq (starLeafIdx sl) :=
        ⟨sl, rfl⟩
      have hchoose_eq : hex_sl.choose = sl := by
        have h1 : edgeIdx i (blockStarIdx i q (starLeafIdx hex_sl.choose) hq).1 =
            edgeIdx i (blockStarIdx i q (starLeafIdx sl) hq).1 := congrArg Fin.val hex_sl.choose_spec
        have h2 := edgeIdx_inj (by simp [blockStarIdx]; omega) (by simp [blockStarIdx]; omega) h1
        have h3 : (starLeafIdx hex_sl.choose).1 = (starLeafIdx sl).1 := by
          have := h2.2
          simp only [blockStarIdx] at this
          omega
        exact starLeafIdx_inj (Fin.ext h3)
      simp only [mkY, dif_pos hex_sl, hchoose_eq]
      rcases sl with ⟨r, c⟩ | ⟨r, c⟩
      · have hlt : (emb VTag.center).1 < (emb (VTag.leftPart r c)).1 := by
          rw [hcenter, hleft]
          simp [blockStarIdx]
          omega
        have heq_fin : blockEdgeFin i q hq (starLeafIdx (Sum.inl (r, c))) =
            ⟨edgeIdx (emb VTag.center).1 (emb (VTag.leftPart r c)).1,
              edgeIdx_lt hlt (emb (VTag.leftPart r c)).2⟩ := by
          apply Fin.ext
          simp [blockEdgeFin, hcenter, hleft]
        rw [heq_fin, edgeVecOf_pair emb F y VTag.center (VTag.leftPart r c) hlt]
        rfl
      · have hlt : (emb VTag.center).1 < (emb (VTag.rightPart r c)).1 := by
          rw [hcenter, hright]
          simp [blockStarIdx]
          omega
        have heq_fin : blockEdgeFin i q hq (starLeafIdx (Sum.inr (r, c))) =
            ⟨edgeIdx (emb VTag.center).1 (emb (VTag.rightPart r c)).1,
              edgeIdx_lt hlt (emb (VTag.rightPart r c)).2⟩ := by
          apply Fin.ext
          simp [blockEdgeFin, hcenter, hright]
        rw [heq_fin, edgeVecOf_pair emb F y VTag.center (VTag.rightPart r c) hlt]
        rfl
    · rw [dif_neg he]
      simp only [ρ, edgeVecOf]
      by_cases hex : ∃ v₁ v₂ : VTag g a a' (k - (a + a' + 3)),
          (emb v₁).1 < (emb v₂).1 ∧ edgeIdx (emb v₁).1 (emb v₂).1 = e.1
      · simp only [dif_pos hex]
        have hvlt : (emb hex.choose).1 < (emb hex.choose_spec.choose).1 := hex.choose_spec.choose_spec.1
        have hveq : edgeIdx (emb hex.choose).1 (emb hex.choose_spec.choose).1 = e.1 := hex.choose_spec.choose_spec.2
        have hneq : ∀ v₁ v₂ : VTag g a a' (k - (a + a' + 3)),
            (emb v₁).1 < (emb v₂).1 → edgeIdx (emb v₁).1 (emb v₂).1 = e.1 →
            starAdj F (fun _ => false) v₁ v₂ = starAdj F y v₁ v₂ := by
          intro v₁ v₂ hlt' heq'
          cases v₁ with
          | center =>
            cases v₂ with
            | leftPart r c =>
              exfalso
              apply he
              simp only [B, blockEdges, Finset.mem_image, Finset.mem_univ, true_and]
              refine ⟨starLeafIdx (Sum.inl (r, c)), Fin.ext ?_⟩
              simp only [blockEdgeFin]
              rw [← heq', hcenter, hleft]
            | rightPart r c =>
              exfalso
              apply he
              simp only [B, blockEdges, Finset.mem_image, Finset.mem_univ, true_and]
              refine ⟨starLeafIdx (Sum.inr (r, c)), Fin.ext ?_⟩
              simp only [blockEdgeFin]
              rw [← heq', hcenter, hright]
            | _ => rfl
          | leftPart r c =>
            cases v₂ with
            | center =>
              exfalso
              rw [hcenter, hleft] at hlt'
              simp [blockStarIdx] at hlt'
              omega
            | _ => rfl
          | rightPart r c =>
            cases v₂ with
            | center =>
              exfalso
              rw [hcenter, hright] at hlt'
              simp [blockStarIdx] at hlt'
              omega
            | _ => rfl
          | _ => cases v₂ <;> rfl
        exact hneq hex.choose hex.choose_spec.choose hvlt hveq
      · simp only [dif_neg hex]
  have hsubfn_eval : ∀ (F : Finset (TransPair g a a')) (y : StarLeaf g a a' → Bool),
      subfn B φ (ρ F) (mkY y) = true ↔
        ∃ pr ∈ F, (∀ r : Fin a, y (Sum.inl (r, pr.1 r)) = true) ∧
          (∀ r : Fin a', y (Sum.inr (r, pr.2 r)) = true) := by
    intro F y
    simp only [subfn, hmerge_eq, hφ, decide_eq_true_eq]
    exact clique_on_edgeVecOf_iff hk emb F y
  let indY : TransPair g a a' → StarLeaf g a a' → Bool := fun pr sl =>
    match sl with
    | Sum.inl (r, c) => decide (c = pr.1 r)
    | Sum.inr (r, c) => decide (c = pr.2 r)
  have hindY_eval : ∀ (F : Finset (TransPair g a a')) (pr : TransPair g a a'),
      subfn B φ (ρ F) (mkY (indY pr)) = true ↔ pr ∈ F := by
    intro F pr
    rw [hsubfn_eval]
    constructor
    · rintro ⟨pr', hpr', h1, h2⟩
      have heq : pr' = pr := by
        apply Prod.ext
        · funext r
          simpa [indY] using h1 r
        · funext r
          simpa [indY] using h2 r
      rwa [← heq]
    · intro hpr
      exact ⟨pr, hpr, fun r => by simp [indY], fun r => by simp [indY]⟩
  have hfalse_eval : ∀ F : Finset (TransPair g a a'),
      subfn B φ (ρ F) (mkY (fun _ => false)) = false := by
    intro F
    cases h : subfn B φ (ρ F) (mkY (fun _ => false)) with
    | false => rfl
    | true =>
      exfalso
      rcases (hsubfn_eval F (fun _ => false)).mp h with ⟨pr, _, h1, h2⟩
      by_cases ha0 : 1 ≤ a
      · have := h1 ⟨0, by omega⟩
        contradiction
      · have ha'0 : 1 ≤ a' := by omega
        have := h2 ⟨0, by omega⟩
        contradiction
  have hM : 1 ≤ g ^ (a + a') := Nat.one_le_pow _ _ (by omega)
  have hFam_card : 2 ^ (g ^ (a + a')) ≤ Fam.card + 1 := by
    have hTP : Fintype.card (TransPair g a a') = g ^ (a + a') := by
      simp [TransPair, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, pow_add]
    have hU : (Finset.univ : Finset (Finset (TransPair g a a'))).card = 2 ^ (g ^ (a + a')) := by
      rw [Finset.card_univ, Fintype.card_finset, hTP]
    have hmem : (∅ : Finset (TransPair g a a')) ∈ (Finset.univ : Finset (Finset (TransPair g a a'))) :=
      Finset.mem_univ _
    have herase : Fam.card = 2 ^ (g ^ (a + a')) - 1 := by
      simp only [Fam, Finset.card_erase_of_mem hmem, hU]
    have hpos2 : 1 ≤ 2 ^ (g ^ (a + a')) := Nat.one_le_pow _ _ (by omega)
    omega
  refine nechiporuk_block_le B φ (g ^ (a + a')) hM Fam ρ hFam_card ?_ ?_
  · intro F hF
    have hne : F ≠ ∅ := (Finset.mem_erase.mp hF).1
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨pr, hpr⟩
    constructor
    · intro heq
      have ht := (hindY_eval F pr).mpr hpr
      have hf : subfn B φ (ρ F) (mkY (indY pr)) = false := congrFun heq (mkY (indY pr))
      rw [hf] at ht
      contradiction
    · intro heq
      have hf := hfalse_eval F
      have ht : subfn B φ (ρ F) (mkY (fun _ => false)) = true :=
        congrFun heq (mkY (fun _ => false))
      rw [ht] at hf
      contradiction
  · intro F₁ _ F₂ _ heq
    ext pr
    have h1 := hindY_eval F₁ pr
    have h2 := hindY_eval F₂ pr
    rw [heq] at h1
    exact h1.symm.trans h2

end BlockEmbedding

end PEqualNP.Outside.L_meta_171476

theorem PEqualNP.Outside.L_meta_171476 : (
  ∀ (n k g a a' s : ℕ), 2 ≤ g → 1 ≤ a + a' → a + a' + 3 ≤ k →
    g ^ a + g ^ a' + (g - 1) * (a + a') + k ≤ n + 2 →
    PEqualNP.MetaComplexity.HasLeafSize (n * (n - 1) / 2) (fun x : Fin (n * (n - 1) / 2) → Bool => decide (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) s →
    (∑ i ∈ Finset.range n, (n - 1 - i) / (g * (a + a'))) * g ^ (a + a') ≤ s
  ) := by
  intro n k g a a' s hg ha hk hroom ⟨φ, hleaves, hφ⟩
  let blocks : Finset (Σ i : ℕ, ℕ) :=
    (Finset.range n).sigma (fun i => Finset.range ((n - 1 - i) / (g * (a + a'))))
  let B : (Σ _ : ℕ, ℕ) → Finset (Fin (n * (n - 1) / 2)) := fun b =>
    if hq : b.2 < (n - 1 - b.1) / (g * (a + a')) then
      PEqualNP.Outside.L_meta_171476.blockEdges b.1 b.2 hq
    else ∅
  have hdisj : ∀ b₁ ∈ blocks, ∀ b₂ ∈ blocks, b₁ ≠ b₂ → Disjoint (B b₁) (B b₂) := by
    intro b₁ hb₁ b₂ hb₂ hne
    rcases b₁ with ⟨i₁, q₁⟩
    rcases b₂ with ⟨i₂, q₂⟩
    simp only [blocks, Finset.mem_sigma, Finset.mem_range] at hb₁ hb₂
    simp only [B, dif_pos hb₁.2, dif_pos hb₂.2]
    exact PEqualNP.Outside.L_meta_171476.blockEdges_disjoint i₁ q₁ hb₁.2 i₂ q₂ hb₂.2 (fun h =>
      hne (by rcases h with ⟨rfl, rfl⟩; rfl))
  have hcard : blocks.card = ∑ i ∈ Finset.range n, (n - 1 - i) / (g * (a + a')) := by
    simp [blocks]
  have heach : ∀ b ∈ blocks, g ^ (a + a') ≤ PEqualNP.Outside.L_meta_171476.leavesIn (B b) φ := by
    intro b hb
    rcases b with ⟨i, q⟩
    simp only [blocks, Finset.mem_sigma, Finset.mem_range] at hb
    simp only [B, dif_pos hb.2]
    exact PEqualNP.Outside.L_meta_171476.block_leavesIn_ge hg ha hk hroom φ hφ i q hb.1 hb.2
  calc (∑ i ∈ Finset.range n, (n - 1 - i) / (g * (a + a'))) * g ^ (a + a')
      = blocks.card * g ^ (a + a') := by rw [hcard]
    _ = ∑ _b ∈ blocks, g ^ (a + a') := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ b ∈ blocks, PEqualNP.Outside.L_meta_171476.leavesIn (B b) φ := Finset.sum_le_sum heach
    _ ≤ φ.leaves := PEqualNP.Outside.L_meta_171476.sum_leavesIn_le blocks B hdisj φ
    _ ≤ s := hleaves
