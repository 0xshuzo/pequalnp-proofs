import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_113

section M0
namespace Q.Helpers
open PEqualNP.ProofComplexity

open PEqualNP.Expanders

def permGraph {n b : ℕ} (σ : Fin b → Equiv.Perm (Fin (n + 1))) : BipGraph (n + 1) n :=
  fun i => Finset.univ.filter (fun j : Fin n => ∃ k, σ k i = j.castSucc)

def PermCountStmt : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (T Y : Finset α),
    (Finset.univ.filter (fun σ : Equiv.Perm α => ∀ x ∈ T, σ x ∈ Y)).card ≤
      Y.card.descFactorial T.card * (Fintype.card α - T.card).factorial

def ArithStmt : Prop :=
  ∃ s₀ n₀ : ℕ, 5 ≤ s₀ ∧ ∀ n : ℕ, n₀ ≤ n →
    ∑ t ∈ Finset.Icc 1 (n / s₀),
      ((n + 1).choose t : ℝ) * ((n + 1).choose (5 * t) : ℝ) *
        (((5 * t).descFactorial t : ℝ) / ((n + 1).descFactorial t : ℝ)) ^ 8 < 1

end Q.Helpers
end M0

section M1
namespace Q.Helpers
open PEqualNP.ProofComplexity

open PEqualNP.Expanders

theorem permGraph_leftDegLe {n b : ℕ} (σ : Fin b → Equiv.Perm (Fin (n + 1))) :
    PEqualNP.Expanders.LeftDegLe (permGraph σ) b := by
  intro i
  have hsub : (permGraph σ i).map Fin.castSuccEmb ⊆ Finset.univ.image (fun k => σ k i) := by
    intro x hx
    simp only [Finset.mem_map, permGraph, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.coe_castSuccEmb] at hx
    obtain ⟨j, ⟨k, hk⟩, rfl⟩ := hx
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩
  calc (permGraph σ i).card = ((permGraph σ i).map Fin.castSuccEmb).card := (Finset.card_map _).symm
    _ ≤ (Finset.univ.image (fun k => σ k i)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_image_le
    _ = b := by simp

theorem permGraph_rightDegLe {n b : ℕ} (σ : Fin b → Equiv.Perm (Fin (n + 1))) :
    PEqualNP.Expanders.RightDegLe (permGraph σ) b := by
  intro j
  have hsub : rightNbrs (permGraph σ) j ⊆
      Finset.univ.image (fun k => (σ k).symm j.castSucc) := by
    intro i hi
    simp only [rightNbrs, permGraph, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨k, hk⟩ := hi
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, by rw [← hk]; simp⟩
  calc (rightNbrs (permGraph σ) j).card
      ≤ (Finset.univ.image (fun k => (σ k).symm j.castSucc)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_image_le
    _ = b := by simp

theorem permGraph_trap {n : ℕ} (σ : Fin 8 → Equiv.Perm (Fin (n + 1))) (T : Finset (Fin (n + 1)))
    (hT : 5 * T.card ≤ n + 1)
    (hbad : (PEqualNP.Expanders.uniqueNbrs (permGraph σ) T).card < 2 * T.card) :
    ∃ Y : Finset (Fin (n + 1)), Y.card = 5 * T.card ∧ ∀ k, ∀ x ∈ T, σ k x ∈ Y := by
  set G := permGraph σ with hG
  set N := T.biUnion G with hN
  set U := uniqueNbrs G T with hU

  have he : ∑ i ∈ T, (G i).card = ∑ j ∈ N, (T.filter (fun i => j ∈ G i)).card := by
    have h1 : ∀ i ∈ T, (G i).card = ∑ j ∈ N, if j ∈ G i then 1 else 0 := by
      intro i hi
      rw [← Finset.card_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, hN, Finset.mem_biUnion]
      exact ⟨fun h => ⟨⟨i, hi, h⟩, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_filter]
  have hle8 : ∑ i ∈ T, (G i).card ≤ 8 * T.card := by
    have := Finset.sum_le_card_nsmul T (fun i => (G i).card) 8
      (fun i _ => permGraph_leftDegLe σ i)
    simpa [mul_comm] using this
  have hpt : ∀ j ∈ N, 2 ≤ (T.filter (fun i => j ∈ G i)).card + if j ∈ U then 1 else 0 := by
    intro j hj
    have hpos : 0 < (T.filter (fun i => j ∈ G i)).card := by
      rw [hN, Finset.mem_biUnion] at hj
      obtain ⟨i, hi, hji⟩ := hj
      exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, hji⟩⟩
    by_cases h1 : (T.filter (fun i => j ∈ G i)).card = 1
    · have : j ∈ U := by
        simp only [hU, uniqueNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact h1
      simp [this, h1]
    · split_ifs <;> omega
  have hsum : 2 * N.card ≤ ∑ i ∈ T, (G i).card + U.card := by
    have h2 : ∑ j ∈ N, 2 ≤ ∑ j ∈ N,
        ((T.filter (fun i => j ∈ G i)).card + if j ∈ U then 1 else 0) :=
      Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.card_filter, ← he] at h2
    have h3 : (N.filter (fun j => j ∈ U)).card ≤ U.card :=
      Finset.card_le_card (fun j hj => (Finset.mem_filter.1 hj).2)
    simp only [Finset.sum_const, smul_eq_mul] at h2
    omega
  have hNc : N.card + 1 ≤ 5 * T.card := by omega
  set Y0 := N.map Fin.castSuccEmb ∪ {Fin.last n} with hY0
  have hY0c : Y0.card ≤ 5 * T.card := by
    calc Y0.card ≤ (N.map Fin.castSuccEmb).card + ({Fin.last n} : Finset _).card :=
          Finset.card_union_le _ _
      _ = N.card + 1 := by simp
      _ ≤ 5 * T.card := hNc
  obtain ⟨Y, hY0Y, hYc⟩ := Finset.exists_superset_card_eq hY0c (by simpa using hT)
  refine ⟨Y, hYc, fun k x hx => hY0Y ?_⟩
  induction h : σ k x using Fin.lastCases with
  | last => simp [hY0]
  | cast j =>
    have hj : j ∈ N := by
      rw [hN, Finset.mem_biUnion]
      refine ⟨x, hx, ?_⟩
      simp only [hG, permGraph, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨k, h⟩
    simp only [hY0, Finset.mem_union, Finset.mem_map, Fin.coe_castSuccEmb]
    exact Or.inl ⟨j, hj, rfl⟩

end Q.Helpers
end M1

section M2
namespace Q.Helpers
open PEqualNP.ProofComplexity

open Finset

theorem permCount : PermCountStmt := by
  intro α _ _ T Y
  classical
  set S := Finset.univ.filter (fun σ : Equiv.Perm α => ∀ x ∈ T, σ x ∈ Y) with hS
  let f : Equiv.Perm α → (T → α) := fun σ x => σ x
  let t : Finset (T → α) :=
    Finset.univ.filter (fun g => Function.Injective g ∧ ∀ x, g x ∈ Y)
  have hmaps : ∀ σ ∈ S, f σ ∈ t := by
    intro σ hσ
    simp only [hS, mem_filter, mem_univ, true_and] at hσ
    simp only [t, mem_filter, mem_univ, true_and]
    refine ⟨?_, fun x => hσ x.1 x.2⟩
    intro a b hab
    exact Subtype.ext (σ.injective hab)

  have ht : #t ≤ Y.card.descFactorial T.card := by
    have hinj : Function.Injective
        (fun g : t => (⟨fun x => ⟨g.1 x, ((mem_filter.mp g.2).2.2 x)⟩,
          fun a b hab => (mem_filter.mp g.2).2.1 (congrArg Subtype.val hab)⟩ : T ↪ Y)) := by
      intro g h hgh
      apply Subtype.ext
      funext x
      exact congrArg Subtype.val (DFunLike.congr_fun hgh x)
    have := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_embedding_eq] at this
    simpa using this

  have hfib : ∀ g ∈ t, #{σ ∈ S | f σ = g} ≤ (Fintype.card α - T.card).factorial := by
    intro g _
    rcases Finset.eq_empty_or_nonempty {σ ∈ S | f σ = g} with h | ⟨σ₀, hσ₀⟩
    · rw [h]; simp
    have hσ₀g : f σ₀ = g := (mem_filter.mp hσ₀).2
    let P := {τ : Equiv.Perm α // ∀ a, ¬ (a ∉ T) → τ a = a}
    have hcardP : Fintype.card P = (Fintype.card α - T.card).factorial := by
      rw [← Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm (fun a => a ∉ T)),
        Fintype.card_perm]
      congr 1
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    let F : {σ // σ ∈ ({σ ∈ S | f σ = g} : Finset _)} → P := fun σ =>
      ⟨σ₀⁻¹ * σ.1, by
        intro a ha
        have ha' : a ∈ T := not_not.mp ha
        have h1 : f σ.1 = g := (mem_filter.mp σ.2).2
        have h2 : σ.1 a = σ₀ a := by
          have e := congrFun (h1.trans hσ₀g.symm) ⟨a, ha'⟩
          simpa [f] using e
        simp [Equiv.Perm.mul_apply, h2]⟩
    have hF : Function.Injective F := by
      intro a b hab
      apply Subtype.ext
      have := congrArg Subtype.val hab
      simpa [F] using this
    have := Fintype.card_le_of_injective F hF
    rw [hcardP, Fintype.card_coe] at this
    exact this
  have := Finset.card_le_mul_card_image_of_maps_to hmaps _ hfib
  calc #S ≤ (Fintype.card α - T.card).factorial * #t := this
    _ ≤ (Fintype.card α - T.card).factorial * Y.card.descFactorial T.card :=
        Nat.mul_le_mul_left _ ht
    _ = _ := Nat.mul_comm _ _

end Q.Helpers
end M2

section M3
namespace Q.Helpers
open PEqualNP.ProofComplexity

open Finset

lemma arith_choose_le (N r : ℕ) (hr : 0 < r) : (N.choose r : ℝ) ≤ (3 * N / r) ^ r := by
  have h1 : (N.choose r : ℝ) ≤ (N : ℝ) ^ r / r.factorial := Nat.choose_le_pow_div r N
  have h2 : (r : ℝ) ^ r / r.factorial ≤ Real.exp r :=
    Real.pow_div_factorial_le_exp (r : ℝ) (by positivity) r
  have h3 : Real.exp r ≤ 3 ^ r := by
    have : Real.exp (r : ℝ) = Real.exp 1 ^ r := by rw [← Real.exp_nat_mul]; simp
    rw [this]
    gcongr
    linarith [Real.exp_one_lt_d9]
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hrr : (0 : ℝ) < (r : ℝ) ^ r := by positivity
  calc (N.choose r : ℝ) ≤ (N : ℝ) ^ r / r.factorial := h1
    _ = (N : ℝ) ^ r / (r : ℝ) ^ r * ((r : ℝ) ^ r / r.factorial) := by field_simp
    _ ≤ (N : ℝ) ^ r / (r : ℝ) ^ r * 3 ^ r := by gcongr; exact h2.trans h3
    _ = (3 * N / r) ^ r := by rw [div_pow, mul_pow]; ring

lemma arith_ratio_le (N t : ℕ) (ht : 1 ≤ t) (hN : 2 * t ≤ N) :
    ((5 * t).descFactorial t : ℝ) / (N.descFactorial t : ℝ) ≤ (10 * t / N) ^ t := by
  have hnum : ((5 * t).descFactorial t : ℝ) ≤ ((5 * t : ℕ) : ℝ) ^ t := by
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have hden0 : ((N + 1 - t : ℕ) : ℝ) ^ t ≤ (N.descFactorial t : ℝ) := by
    exact_mod_cast Nat.pow_sub_le_descFactorial N t
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hsub : (N : ℝ) / 2 ≤ ((N + 1 - t : ℕ) : ℝ) := by
    have hle : t ≤ N + 1 := by omega
    rw [Nat.cast_sub hle]
    have : (2 * t : ℝ) ≤ N := by exact_mod_cast hN
    push_cast
    linarith
  have hden : ((N : ℝ) / 2) ^ t ≤ (N.descFactorial t : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hsub t).trans hden0
  calc ((5 * t).descFactorial t : ℝ) / (N.descFactorial t : ℝ)
      ≤ ((5 * t : ℕ) : ℝ) ^ t / ((N : ℝ) / 2) ^ t :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = (10 * t / N) ^ t := by
        rw [← div_pow]
        congr 1
        push_cast
        field_simp
        ring

lemma arith_term_le (n t : ℕ) (ht : 1 ≤ t) (hts : t * 100000 ≤ n) :
    ((n + 1).choose t : ℝ) * ((n + 1).choose (5 * t) : ℝ) *
        (((5 * t).descFactorial t : ℝ) / ((n + 1).descFactorial t : ℝ)) ^ 8 ≤
      (1 / 4 : ℝ) ^ t := by
  have htpos : (0 : ℝ) < t := by
    have : 0 < t := by omega
    exact_mod_cast this
  have hN : ((n + 1 : ℕ) : ℝ) ≥ 100000 * t := by
    have : t * 100000 ≤ n + 1 := by omega
    have h : ((t * 100000 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h ⊢
    linarith
  have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h1 := arith_choose_le (n + 1) t (by omega)
  have h2 := arith_choose_le (n + 1) (5 * t) (by omega)
  have h3 := arith_ratio_le (n + 1) t ht (by omega)
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hNdef
  have hratio0 : (0 : ℝ) ≤ ((5 * t).descFactorial t : ℝ) / ((n + 1).descFactorial t : ℝ) := by
    positivity
  have h5 : ((5 * t : ℕ) : ℝ) = 5 * (t : ℝ) := by push_cast; ring
  rw [h5] at h2
  have hbase : (3 * N / t) * (3 * N / (5 * t)) ^ 5 * (10 * t / N) ^ 8 = 23328000 * t ^ 2 / N ^ 2 := by
    field_simp
    ring
  have hq : (23328000 : ℝ) * t ^ 2 / N ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hq0 : (0 : ℝ) ≤ (3 * N / t) * (3 * N / (5 * t)) ^ 5 * (10 * t / N) ^ 8 := by positivity
  calc ((n + 1).choose t : ℝ) * ((n + 1).choose (5 * t) : ℝ) *
        (((5 * t).descFactorial t : ℝ) / ((n + 1).descFactorial t : ℝ)) ^ 8
      ≤ (3 * N / t) ^ t * (3 * N / (5 * t)) ^ (5 * t) * ((10 * t / N) ^ t) ^ 8 := by
        gcongr
    _ = ((3 * N / t) * (3 * N / (5 * t)) ^ 5 * (10 * t / N) ^ 8) ^ t := by
        rw [pow_mul (3 * N / (5 * t)) 5 t, ← pow_mul (10 * t / N) t 8, mul_comm t 8,
          pow_mul (10 * t / N) 8 t, mul_pow, mul_pow]
    _ ≤ (1 / 4 : ℝ) ^ t := by
        rw [hbase] at hq0 ⊢
        exact pow_le_pow_left₀ hq0 hq t

theorem arith : ArithStmt := by
  refine ⟨100000, 0, by norm_num, fun n _ => ?_⟩
  calc ∑ t ∈ Finset.Icc 1 (n / 100000),
        ((n + 1).choose t : ℝ) * ((n + 1).choose (5 * t) : ℝ) *
          (((5 * t).descFactorial t : ℝ) / ((n + 1).descFactorial t : ℝ)) ^ 8
      ≤ ∑ t ∈ Finset.Icc 1 (n / 100000), (1 / 4 : ℝ) ^ t := by
        apply Finset.sum_le_sum
        intro t ht
        rw [Finset.mem_Icc] at ht
        exact arith_term_le n t ht.1 ((Nat.le_div_iff_mul_le (by norm_num)).1 ht.2)
    _ = ∑ t ∈ Finset.Ico 1 (n / 100000 + 1), (1 / 4 : ℝ) ^ t := by
        rw [Finset.Ico_add_one_right_eq_Icc]
    _ ≤ (1 / 4 : ℝ) ^ 1 / (1 - 1 / 4) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ < 1 := by norm_num

end Q.Helpers
end M3

section M4
namespace Q.Helpers
open PEqualNP.ProofComplexity

open PEqualNP.Expanders

theorem expander_of_parts (hP : PermCountStmt) (hA : ArithStmt)
    (hL : ∀ {n b : ℕ} (σ : Fin b → Equiv.Perm (Fin (n + 1))),
      PEqualNP.Expanders.LeftDegLe (permGraph σ) b)
    (hR : ∀ {n b : ℕ} (σ : Fin b → Equiv.Perm (Fin (n + 1))),
      PEqualNP.Expanders.RightDegLe (permGraph σ) b)
    (hT : ∀ {n : ℕ} (σ : Fin 8 → Equiv.Perm (Fin (n + 1))) (T : Finset (Fin (n + 1))),
      5 * T.card ≤ n + 1 →
      (PEqualNP.Expanders.uniqueNbrs (permGraph σ) T).card < 2 * T.card →
      ∃ Y : Finset (Fin (n + 1)), Y.card = 5 * T.card ∧ ∀ k, ∀ x ∈ T, σ k x ∈ Y) :
    ∃ (b s₀ n₀ : ℕ), 0 < s₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ G : PEqualNP.Expanders.BipGraph (n + 1) n,
        PEqualNP.Expanders.LeftDegLe G b ∧ PEqualNP.Expanders.RightDegLe G b ∧
        PEqualNP.Expanders.IsBdryExpander G (n / s₀) 2 := by
  classical
  obtain ⟨s₀, n₀, h5, hsum⟩ := hA
  refine ⟨8, s₀, n₀, by omega, ?_⟩
  intro n hn
  have hs1 := hsum n hn
  have hsn : 5 * (n / s₀) ≤ n := by
    have h1 := Nat.div_mul_le_self n s₀
    have h2 : 5 * (n / s₀) ≤ n / s₀ * s₀ := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left (n / s₀) h5
    omega
  set s := n / s₀ with hs
  suffices h : ∃ σ : Fin 8 → Equiv.Perm (Fin (n + 1)), IsBdryExpander (permGraph σ) s 2 by
    obtain ⟨σ, hσ⟩ := h
    exact ⟨permGraph σ, hL σ, hR σ, hσ⟩
  by_contra hno
  push Not at hno

  let A : Finset (Fin (n + 1)) → Finset (Fin (n + 1)) → Finset (Equiv.Perm (Fin (n + 1))) :=
    fun T Y => Finset.univ.filter (fun τ => ∀ x ∈ T, τ x ∈ Y)
  let U : Finset (Fin 8 → Equiv.Perm (Fin (n + 1))) :=
    (Finset.Icc 1 s).biUnion (fun t =>
      (Finset.powersetCard t (Finset.univ : Finset (Fin (n + 1)))).biUnion (fun T =>
        (Finset.powersetCard (5 * t) (Finset.univ : Finset (Fin (n + 1)))).biUnion (fun Y =>
          Fintype.piFinset (fun _ : Fin 8 => A T Y))))
  have hsub : (Finset.univ : Finset (Fin 8 → Equiv.Perm (Fin (n + 1)))) ⊆ U := by
    intro σ _
    have hbad := hno σ
    unfold IsBdryExpander at hbad
    push Not at hbad
    obtain ⟨T, hTs, hTlt⟩ := hbad
    have ht1 : 1 ≤ T.card := by
      rcases Nat.eq_zero_or_pos T.card with h0 | h0
      · rw [h0] at hTlt; omega
      · exact h0
    obtain ⟨Y, hYc, hY⟩ := hT σ T (by omega) hTlt
    simp only [U, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard,
      Fintype.mem_piFinset]
    refine ⟨T.card, ⟨ht1, hTs⟩, T, ⟨Finset.subset_univ _, rfl⟩, Y,
      ⟨Finset.subset_univ _, hYc⟩, ?_⟩
    intro k
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun x hx => hY k x hx
  have hAcard : ∀ t, ∀ T ∈ Finset.powersetCard t (Finset.univ : Finset (Fin (n + 1))),
      ∀ Y ∈ Finset.powersetCard (5 * t) (Finset.univ : Finset (Fin (n + 1))),
      (A T Y).card ≤ (5 * t).descFactorial t * (n + 1 - t).factorial := by
    intro t T hT' Y hY'
    rw [Finset.mem_powersetCard] at hT' hY'
    have h := hP (Fin (n + 1)) T Y
    rw [hT'.2, hY'.2, Fintype.card_fin] at h
    convert h
  have hUcard : U.card ≤ ∑ t ∈ Finset.Icc 1 s, (n + 1).choose t * ((n + 1).choose (5 * t) *
      ((5 * t).descFactorial t * (n + 1 - t).factorial) ^ 8) := by
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun t _ => ?_)
    refine (Finset.card_biUnion_le).trans ?_
    calc _ ≤ ∑ T ∈ Finset.powersetCard t (Finset.univ : Finset (Fin (n + 1))),
          (n + 1).choose (5 * t) * ((5 * t).descFactorial t * (n + 1 - t).factorial) ^ 8 := by
          apply Finset.sum_le_sum
          intro T hT'
          refine (Finset.card_biUnion_le).trans ?_
          calc _ ≤ ∑ Y ∈ Finset.powersetCard (5 * t) (Finset.univ : Finset (Fin (n + 1))),
                ((5 * t).descFactorial t * (n + 1 - t).factorial) ^ 8 := by
                apply Finset.sum_le_sum
                intro Y hY'
                rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                exact Nat.pow_le_pow_left (hAcard t T hT' Y hY') 8
            _ = _ := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                  Fintype.card_fin, smul_eq_mul]
      _ = _ := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
  have hcardΩ : (Finset.univ : Finset (Fin 8 → Equiv.Perm (Fin (n + 1)))).card =
      ((n + 1).factorial) ^ 8 := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]
  have hle : ((n + 1).factorial) ^ 8 ≤ ∑ t ∈ Finset.Icc 1 s, (n + 1).choose t *
      ((n + 1).choose (5 * t) * ((5 * t).descFactorial t * (n + 1 - t).factorial) ^ 8) :=
    hcardΩ ▸ (Finset.card_le_card hsub).trans hUcard
  have hleR : (((n + 1).factorial : ℕ) : ℝ) ^ 8 ≤ ∑ t ∈ Finset.Icc 1 s,
      ((n + 1).choose t : ℝ) * (((n + 1).choose (5 * t) : ℝ) *
        (((5 * t).descFactorial t : ℝ) * ((n + 1 - t).factorial : ℝ)) ^ 8) := by
    exact_mod_cast hle
  have hid : ∑ t ∈ Finset.Icc 1 s,
      ((n + 1).choose t : ℝ) * (((n + 1).choose (5 * t) : ℝ) *
        (((5 * t).descFactorial t : ℝ) * ((n + 1 - t).factorial : ℝ)) ^ 8) =
      (((n + 1).factorial : ℕ) : ℝ) ^ 8 * ∑ t ∈ Finset.Icc 1 s,
        ((n + 1).choose t : ℝ) * ((n + 1).choose (5 * t) : ℝ) *
          (((5 * t).descFactorial t : ℝ) / ((n + 1).descFactorial t : ℝ)) ^ 8 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_Icc] at ht
    have htn : t ≤ n + 1 := by omega
    have hEF : ((n + 1 - t).factorial : ℝ) * ((n + 1).descFactorial t : ℝ) =
        (((n + 1).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial htn
    have hE : ((n + 1).descFactorial t : ℝ) ≠ 0 := by
      have : (n + 1).descFactorial t ≠ 0 := by
        rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
      exact_mod_cast this
    rw [← hEF]
    field_simp
  have hpos : (0 : ℝ) < (((n + 1).factorial : ℕ) : ℝ) ^ 8 := by
    have := Nat.factorial_pos (n + 1)
    positivity
  have hlt := mul_lt_mul_of_pos_left hs1 hpos
  rw [hid] at hleR
  linarith

end Q.Helpers
end M4

section M5
namespace Q
open PEqualNP.ProofComplexity

theorem L043 : ∃ (b s₀ n₀ : ℕ), 0 < s₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∃ G : PEqualNP.Expanders.BipGraph (n + 1) n, PEqualNP.Expanders.LeftDegLe G b ∧ PEqualNP.Expanders.RightDegLe G b ∧ PEqualNP.Expanders.IsBdryExpander G (n / s₀) 2 :=
  Helpers.expander_of_parts Helpers.permCount Helpers.arith
    (fun σ => Helpers.permGraph_leftDegLe σ) (fun σ => Helpers.permGraph_rightDegLe σ)
    (fun σ T hT hbad => Helpers.permGraph_trap σ T hT hbad)

end Q
end M5

section M6
namespace Q.Helpers
open PEqualNP.ProofComplexity

open MvPolynomial

variable {σ τ : Type}

theorem pcDerivable_mono {F F' : Set (MvPolynomial σ (ZMod 2))} {B B' : ℕ}
    {p : MvPolynomial σ (ZMod 2)} (h : PCDerivable F B p) (hB : B ≤ B') (hF : F ⊆ F') :
    PCDerivable F' B' p := by
  induction h with
  | ax hp hdeg => exact .ax (hF hp) (hdeg.trans hB)
  | zero => exact .zero
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | mulX j _ hdeg ih => exact .mulX j ih (hdeg.trans hB)

theorem pcDerivable_monomial_mul {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    (a : σ →₀ ℕ) : ∀ {g : MvPolynomial σ (ZMod 2)}, PCDerivable F B g →
      (a.sum fun _ e => e) + g.totalDegree ≤ B → PCDerivable F B (monomial a 1 * g) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    intro g hg _
    have : (monomial (0 : σ →₀ ℕ) (1 : ZMod 2)) = 1 := rfl
    rw [this, one_mul]
    exact hg
  | add a b iha ihb =>
    intro g hg hdeg
    have hsplit : monomial (a + b) (1 : ZMod 2) * g = monomial a 1 * (monomial b 1 * g) := by
      rw [← mul_assoc, monomial_mul_monomial, one_mul]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hdeg
    have hb : (monomial b (1 : ZMod 2) * g).totalDegree
        ≤ (b.sum fun _ e => e) + g.totalDegree :=
      (totalDegree_mul _ _).trans (Nat.add_le_add_right (totalDegree_monomial_le b 1) _)
    rw [hsplit]
    exact iha (ihb hg (by omega)) (by omega)
  | single j n =>
    induction n with
    | zero =>
      intro g hg _
      have : (monomial (Finsupp.single j 0) (1 : ZMod 2)) = 1 := by simp
      rw [this, one_mul]
      exact hg
    | succ n ih =>
      intro g hg hdeg
      have hsplit : monomial (Finsupp.single j (n + 1)) (1 : ZMod 2) * g
          = X j * (monomial (Finsupp.single j n) 1 * g) := by
        rw [← mul_assoc, X, monomial_mul_monomial, one_mul, ← Finsupp.single_add, add_comm 1 n]
      have hd1 : ((Finsupp.single j (n + 1)).sum fun _ e => e) = n + 1 :=
        Finsupp.sum_single_index rfl
      have hd2 : ((Finsupp.single j n).sum fun _ e => e) = n :=
        Finsupp.sum_single_index rfl
      rw [hd1] at hdeg
      have hlow : (monomial (Finsupp.single j n) (1 : ZMod 2) * g).totalDegree
          ≤ n + g.totalDegree :=
        (totalDegree_mul _ _).trans (Nat.add_le_add_right
          ((totalDegree_monomial_le _ 1).trans_eq hd2) _)
      rw [hsplit]
      refine .mulX j (ih hg (by omega)) ?_
      refine (totalDegree_mul _ _).trans ?_
      have := totalDegree_X (R := ZMod 2) j
      omega

theorem pcDerivable_sum {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ} {ι : Type}
    (s : Finset ι) (f : ι → MvPolynomial σ (ZMod 2)) (h : ∀ i ∈ s, PCDerivable F B (f i)) :
    PCDerivable F B (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PCDerivable.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem pcDerivable_mul_left {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    {g : MvPolynomial σ (ZMod 2)} (hg : PCDerivable F B g) (q : MvPolynomial σ (ZMod 2)) :
    PCDerivable F (max B (q.totalDegree + g.totalDegree)) (q * g) := by
  have hg' : PCDerivable F (max B (q.totalDegree + g.totalDegree)) g :=
    pcDerivable_mono hg (le_max_left _ _) subset_rfl
  have hq : q * g = ∑ a ∈ q.support, monomial a (q.coeff a) * g := by
    conv_lhs => rw [q.as_sum]
    rw [Finset.sum_mul]
  rw [hq]
  refine pcDerivable_sum _ _ fun a ha => ?_
  have hc : q.coeff a = 1 := by
    have h0 : q.coeff a ≠ 0 := mem_support_iff.mp ha
    generalize q.coeff a = c at h0
    revert h0; revert c; decide
  rw [hc]
  refine pcDerivable_monomial_mul a hg' ?_
  have : (a.sum fun _ e => e) ≤ q.totalDegree := le_totalDegree ha
  exact (Nat.add_le_add_right this _).trans (le_max_right _ _)

theorem pcDerivable_eval_eq_zero {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    {p : MvPolynomial σ (ZMod 2)} (h : PCDerivable F B p) (a : σ → ZMod 2)
    (ha : ∀ f ∈ F, eval a f = 0) : eval a p = 0 := by
  induction h with
  | ax hp _ => exact ha _ hp
  | zero => simp
  | add _ _ ih1 ih2 => simp [ih1, ih2]
  | mulX j _ _ ih => simp [ih]

theorem pcRefutable_no_common_zero {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    (h : PCRefutable F B) : ¬ ∃ a : σ → ZMod 2, ∀ f ∈ F, eval a f = 0 := by
  rintro ⟨a, ha⟩
  have := pcDerivable_eval_eq_zero h a ha
  simp at this

theorem totalDegree_bind₁_le (φ : σ → MvPolynomial τ (ZMod 2)) {T : ℕ}
    (hφ : ∀ j, (φ j).totalDegree ≤ T) (p : MvPolynomial σ (ZMod 2)) :
    (bind₁ φ p).totalDegree ≤ T * p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun a ha => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ a.support, (φ i ^ a i).totalDegree
      ≤ ∑ i ∈ a.support, T * a i := Finset.sum_le_sum fun i _ =>
        (totalDegree_pow _ _).trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (hφ i))
    _ = T * ∑ i ∈ a.support, a i := by rw [Finset.mul_sum]
    _ ≤ T * p.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree ha)

theorem pcDerivable_replay {F : Set (MvPolynomial σ (ZMod 2))}
    {G : Set (MvPolynomial τ (ZMod 2))} {T D s : ℕ}
    (φ : σ → MvPolynomial τ (ZMod 2)) (hφ : ∀ j, (φ j).totalDegree ≤ T)
    (w : MvPolynomial τ (ZMod 2)) (hw : w.totalDegree ≤ s)
    (hax : ∀ a ∈ F, a.totalDegree ≤ D → PCDerivable G (T * D + s) (w * bind₁ φ a))
    {p : MvPolynomial σ (ZMod 2)} (h : PCDerivable F D p) :
    PCDerivable G (T * D + s) (w * bind₁ φ p) := by
  induction h with
  | ax hp hdeg => exact hax _ hp hdeg
  | zero => simpa using PCDerivable.zero
  | add _ _ ih1 ih2 =>
    rw [map_add, mul_add]
    exact .add ih1 ih2
  | @mulX j p _ hdeg ih =>
    by_cases hp0 : p = 0
    · subst hp0
      simpa using PCDerivable.zero
    have hXp : (X j * p).totalDegree = 1 + p.totalDegree := by
      rw [totalDegree_mul_of_isDomain (X_ne_zero j) hp0, totalDegree_X]
    have hrw : w * bind₁ φ (X j * p) = φ j * (w * bind₁ φ p) := by
      rw [map_mul, bind₁_X_right]
      ring
    rw [hrw]
    have hb := totalDegree_bind₁_le φ hφ p
    have hwb : (w * bind₁ φ p).totalDegree ≤ s + T * p.totalDegree :=
      (totalDegree_mul _ _).trans (Nat.add_le_add hw hb)
    have hbound : (φ j).totalDegree + (w * bind₁ φ p).totalDegree ≤ T * D + s := by
      have h1 : T * (1 + p.totalDegree) ≤ T * D :=
        Nat.mul_le_mul_left _ (hXp ▸ hdeg)
      have h2 := hφ j
      rw [mul_add, mul_one] at h1
      omega
    have := pcDerivable_mul_left ih (φ j)
    rwa [max_eq_left hbound] at this

theorem bitPHPSystem_injective {m l : ℕ} (a : Fin m × Fin l → ZMod 2)
    (ha : ∀ f ∈ bitPHPSystem m l, eval a f = 0) :
    Function.Injective (fun (i : Fin m) (t : Fin l) => a (i, t)) := by
  intro i i' hii
  by_contra hne
  have h := ha _ (Or.inr ⟨i, i', hne, rfl⟩)
  rw [map_prod] at h
  obtain ⟨t, -, ht⟩ := Finset.prod_eq_zero_iff.mp h
  have hEq : a (i, t) = a (i', t) := congrFun hii t
  simp only [map_add, map_one, eval_X, hEq] at ht
  generalize a (i', t) = c at ht
  revert ht; revert c; decide

theorem bitPHPSystem_no_common_zero {m l : ℕ} (hml : 2 ^ l < m) :
    ¬ ∃ a : Fin m × Fin l → ZMod 2, ∀ f ∈ bitPHPSystem m l, eval a f = 0 := by
  rintro ⟨a, ha⟩
  have := Fintype.card_le_of_injective _ (bitPHPSystem_injective a ha)
  simp at this
  omega

end Q.Helpers
end M6

section M7
namespace Q.Helpers
open PEqualNP.ProofComplexity

open MvPolynomial PEqualNP.ProofComplexity

section Generic

variable {σ : Type}

theorem char2_add_self (x : MvPolynomial σ (ZMod 2)) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

theorem totalDegree_mul_le' {p q : MvPolynomial σ (ZMod 2)} {a b : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) : (p * q).totalDegree ≤ a + b :=
  (totalDegree_mul _ _).trans (Nat.add_le_add hp hq)

theorem pcDerivable_mul_le {F : Set (MvPolynomial σ (ZMod 2))} {B B' : ℕ}
    {p : MvPolynomial σ (ZMod 2)} (hp : PCDerivable F B p) (q : MvPolynomial σ (ZMod 2))
    {dq dp : ℕ} (hq : q.totalDegree ≤ dq) (hpd : p.totalDegree ≤ dp) (hB : B ≤ B')
    (hd : dq + dp ≤ B') : PCDerivable F B' (q * p) :=
  pcDerivable_mono (pcDerivable_mul_left hp q) (max_le hB (by omega)) subset_rfl

theorem totalDegree_prod_one_add_le {ι : Type} (s : Finset ι)
    (a : ι → MvPolynomial σ (ZMod 2)) {e : ℕ} (ha : ∀ u ∈ s, (a u).totalDegree ≤ e) :
    (∏ u ∈ s, (1 + a u)).totalDegree ≤ e * s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ u ∈ s, (1 + a u).totalDegree ≤ ∑ _u ∈ s, e := by
        refine Finset.sum_le_sum fun u hu => ?_
        refine (totalDegree_add _ _).trans ?_
        rw [totalDegree_one]
        exact max_le (Nat.zero_le _) (ha u hu)
    _ = e * s.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem pcDerivable_prod_absorb {F : Set (MvPolynomial σ (ZMod 2))} {B e dQ : ℕ} {ι : Type}
    [DecidableEq ι] (s : Finset ι) (a : ι → MvPolynomial σ (ZMod 2))
    (Q : MvPolynomial σ (ZMod 2)) (hdQ : Q.totalDegree ≤ dQ)
    (ha : ∀ u ∈ s, PCDerivable F B (a u * Q))
    (hdeg : ∀ u ∈ s, (a u).totalDegree ≤ e)
    (hB : e * s.card + dQ ≤ B) :
    PCDerivable F B ((∏ u ∈ s, (1 + a u)) * Q + Q) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, one_mul, char2_add_self]
    exact .zero
  | insert u s hu ih =>
    rw [Finset.card_insert_of_notMem hu, Nat.mul_succ] at hB
    have h1 := ih (fun v hv => ha v (Finset.mem_insert_of_mem hv))
      (fun v hv => hdeg v (Finset.mem_insert_of_mem hv)) (by omega)
    have h2 := pcDerivable_mul_le (ha u (Finset.mem_insert_self u s)) (∏ v ∈ s, (1 + a v))
      (totalDegree_prod_one_add_le s a fun v hv => hdeg v (Finset.mem_insert_of_mem hv))
      (totalDegree_mul_le' (hdeg u (Finset.mem_insert_self u s)) hdQ) le_rfl (by omega)
    have h3 := h1.add h2
    have hEq : (∏ v ∈ insert u s, (1 + a v)) * Q + Q
        = (∏ v ∈ s, (1 + a v)) * Q + Q + (∏ v ∈ s, (1 + a v)) * (a u * Q) := by
      rw [Finset.prod_insert hu]
      ring
    rw [hEq]
    exact h3

theorem sum_mul_self_add (ι : Type) [DecidableEq ι] (s : Finset ι)
    (x : ι → MvPolynomial σ (ZMod 2)) :
    (∑ v ∈ s, x v) * (∑ v ∈ s, x v) + ∑ v ∈ s, x v = ∑ v ∈ s, (x v * x v + x v) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert u s hu ih =>
    rw [Finset.sum_insert hu, Finset.sum_insert hu, ← ih]
    linear_combination char2_add_self (x u * ∑ v ∈ s, x v)

end Generic

section Blocks

variable {V : Type} {F : Set (MvPolynomial V (ZMod 2))} {h M W : ℕ}
  {g : Fin M → Fin W → MvPolynomial V (ZMod 2)}

theorem totalDegree_rename_inl_le (p : MvPolynomial V (ZMod 2)) {d : ℕ}
    (hp : p.totalDegree ≤ d) :
    (rename (Sum.inl : V → BlockVar V h M W) p).totalDegree ≤ d :=
  (totalDegree_rename_le _ _).trans hp

theorem totalDegree_blockFactor_le (j : Fin M) (u : Fin h)
    (hg : ∀ i, (g j i).totalDegree ≤ 1) :
    (∑ i : Fin W, X (Sum.inr (j, u, i)) * rename (Sum.inl : V → BlockVar V h M W)
      (g j i)).totalDegree ≤ 2 := by
  refine totalDegree_finsetSum_le fun i _ => ?_
  have := totalDegree_mul_le' (a := 1) (b := 1)
    (p := (X (Sum.inr (j, u, i)) : MvPolynomial (BlockVar V h M W) (ZMod 2)))
    (q := rename Sum.inl (g j i)) (totalDegree_X _).le (totalDegree_rename_inl_le _ (hg i))
  exact this

theorem totalDegree_blockProduct_le (j : Fin M) (hg : ∀ i, (g j i).totalDegree ≤ 1) :
    (blockProduct h M W g j).totalDegree ≤ 2 * h := by
  have := totalDegree_prod_one_add_le (Finset.univ : Finset (Fin h))
    (fun u => ∑ i : Fin W, X (Sum.inr (j, u, i)) * rename (Sum.inl : V → BlockVar V h M W)
      (g j i)) (e := 2) (fun u _ => totalDegree_blockFactor_le j u hg)
  simpa [blockProduct] using this

theorem block_transfer (j : Fin M) (hg : ∀ i, (g j i).totalDegree ≤ 1) {B dQ : ℕ}
    (Q : MvPolynomial (BlockVar V h M W) (ZMod 2)) (hdQ : Q.totalDegree ≤ dQ)
    (hB : 2 * h + dQ ≤ B)
    (hP : PCDerivable (blockSystem F h M W g) B (blockProduct h M W g j))
    (hQ : ∀ i, PCDerivable (blockSystem F h M W g) B (rename Sum.inl (g j i) * Q)) :
    PCDerivable (blockSystem F h M W g) B Q := by
  classical
  have ha : ∀ u ∈ (Finset.univ : Finset (Fin h)), PCDerivable (blockSystem F h M W g) B
      ((∑ i : Fin W, X (Sum.inr (j, u, i)) * rename (Sum.inl : V → BlockVar V h M W)
        (g j i)) * Q) := by
    intro u _
    have hh : 1 ≤ h := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
    rw [Finset.sum_mul]
    refine pcDerivable_sum _ _ fun i _ => ?_
    rw [mul_assoc]
    exact pcDerivable_mul_le (hQ i) _ (totalDegree_X _).le
      (totalDegree_mul_le' (totalDegree_rename_inl_le _ (hg i)) hdQ) le_rfl (by omega)
  have h1 := pcDerivable_prod_absorb (Finset.univ : Finset (Fin h)) _ Q hdQ ha
    (fun u _ => totalDegree_blockFactor_le j u hg) (by simpa using hB)
  have h2 := pcDerivable_mul_le hP Q hdQ (totalDegree_blockProduct_le j hg) le_rfl (by omega)
  have h3 := h1.add h2
  have hEq : (∏ u : Fin h, (1 + ∑ i : Fin W, X (Sum.inr (j, u, i)) *
      rename (Sum.inl : V → BlockVar V h M W) (g j i))) * Q + Q
      + Q * blockProduct h M W g j = Q := by
    unfold blockProduct
    linear_combination char2_add_self ((∏ u : Fin h, (1 + ∑ i : Fin W, X (Sum.inr (j, u, i)) *
      rename (Sum.inl : V → BlockVar V h M W) (g j i))) * Q)
  rw [hEq] at h3
  exact h3

end Blocks

section Clauses

variable {V : Type} [DecidableEq V]

noncomputable def eqPoly (q : LinEq V) : MvPolynomial V (ZMod 2) :=
  ∑ v ∈ q.1, X v + C (if q.2 = true then 0 else 1)

omit [DecidableEq V] in
theorem totalDegree_eqPoly_le (q : LinEq V) : (eqPoly q).totalDegree ≤ 1 := by
  unfold eqPoly
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact totalDegree_finsetSum_le fun v _ => (totalDegree_X v).le
  · rw [totalDegree_C]
    exact Nat.zero_le _

noncomputable def clauseInputs {M W : ℕ} (e : Fin W → LinEq V) (cl : Fin M → LinClause V) :
    Fin M → Fin W → MvPolynomial V (ZMod 2) :=
  fun j i => if e i ∈ cl j then eqPoly (e i) else 0

theorem totalDegree_clauseInputs_le {M W : ℕ} (e : Fin W → LinEq V)
    (cl : Fin M → LinClause V) (j : Fin M) (i : Fin W) :
    (clauseInputs e cl j i).totalDegree ≤ 1 := by
  unfold clauseInputs
  split_ifs
  · exact totalDegree_eqPoly_le _
  · simp

variable {F : Set (MvPolynomial V (ZMod 2))} {h M W : ℕ} {e : Fin W → LinEq V}
  {cl : Fin M → LinClause V}

theorem block_companion (he : Function.Surjective e) (j : Fin M) {q : LinEq V}
    (hq : q ∈ cl j) {B : ℕ} (hB : 2 * h + 1 ≤ B) :
    PCDerivable (blockSystem F h M W (clauseInputs e cl)) B
      (rename Sum.inl (eqPoly q) * blockProduct h M W (clauseInputs e cl) j) := by
  obtain ⟨i, rfl⟩ := he q
  have hgi : clauseInputs e cl j i = eqPoly (e i) := by simp [clauseInputs, hq]
  rw [← hgi]
  refine .ax (Or.inr (Or.inr ⟨j, i, rfl⟩)) ?_
  have := totalDegree_mul_le'
    (totalDegree_rename_inl_le (h := h) (M := M) (W := W) _
      (totalDegree_clauseInputs_le e cl j i))
    (totalDegree_blockProduct_le (h := h) j (totalDegree_clauseInputs_le e cl j))
  omega

theorem clause_transfer (j : Fin M) {B dQ : ℕ}
    (Q : MvPolynomial (BlockVar V h M W) (ZMod 2)) (hdQ : Q.totalDegree ≤ dQ)
    (hB : 2 * h + dQ ≤ B)
    (hP : PCDerivable (blockSystem F h M W (clauseInputs e cl)) B
      (blockProduct h M W (clauseInputs e cl) j))
    (hQ : ∀ q ∈ cl j, PCDerivable (blockSystem F h M W (clauseInputs e cl)) B
      (rename Sum.inl (eqPoly q) * Q)) :
    PCDerivable (blockSystem F h M W (clauseInputs e cl)) B Q := by
  refine block_transfer j (totalDegree_clauseInputs_le e cl j) Q hdQ hB hP fun i => ?_
  unfold clauseInputs
  split_ifs with hi
  · exact hQ _ hi
  · rw [map_zero, zero_mul]
    exact .zero

theorem block_weak (he : Function.Surjective e) (jC jD : Fin M) {B : ℕ}
    (hB : 4 * h + 1 ≤ B) (hh : 1 ≤ h)
    (halt : ∀ q ∈ cl jC, ∃ J : Finset (LinEq V), J ⊆ cl jD ∧
      (∑ d ∈ J, eqPoly d = 1 ∨ ∑ d ∈ J, eqPoly d = eqPoly q))
    (hP : PCDerivable (blockSystem F h M W (clauseInputs e cl)) B
      (blockProduct h M W (clauseInputs e cl) jC)) :
    PCDerivable (blockSystem F h M W (clauseInputs e cl)) B
      (blockProduct h M W (clauseInputs e cl) jD) := by
  have hdP := totalDegree_blockProduct_le (h := h) jD (totalDegree_clauseInputs_le e cl jD)
  refine clause_transfer jC _ hdP (by omega) hP fun q hq => ?_
  obtain ⟨J, hJ, hsum⟩ := halt q hq
  have hcomp : ∀ d ∈ J, PCDerivable (blockSystem F h M W (clauseInputs e cl)) B
      (rename Sum.inl (eqPoly d) * blockProduct h M W (clauseInputs e cl) jD) :=
    fun d hd => block_companion he jD (hJ hd) (by omega)
  rcases hsum with h1 | h1
  · have hEq : rename (Sum.inl : V → BlockVar V h M W) (eqPoly q)
          * blockProduct h M W (clauseInputs e cl) jD
        = ∑ d ∈ J, rename Sum.inl (eqPoly q) *
          (rename Sum.inl (eqPoly d) * blockProduct h M W (clauseInputs e cl) jD) := by
      have := congrArg (rename (Sum.inl : V → BlockVar V h M W)) h1
      rw [map_sum, map_one] at this
      rw [← Finset.mul_sum, ← Finset.sum_mul, this, one_mul]
    rw [hEq]
    refine pcDerivable_sum _ _ fun d hd => ?_
    exact pcDerivable_mul_le (hcomp d hd) _
      (totalDegree_rename_inl_le _ (totalDegree_eqPoly_le q))
      (totalDegree_mul_le' (totalDegree_rename_inl_le _ (totalDegree_eqPoly_le d)) hdP)
      le_rfl (by omega)
  · have hEq : rename (Sum.inl : V → BlockVar V h M W) (eqPoly q)
          * blockProduct h M W (clauseInputs e cl) jD
        = ∑ d ∈ J,
          (rename Sum.inl (eqPoly d) * blockProduct h M W (clauseInputs e cl) jD) := by
      rw [← h1, map_sum, Finset.sum_mul]
    rw [hEq]
    exact pcDerivable_sum _ _ hcomp

theorem block_bool (hbool : ∀ v : V, X v * X v + X v ∈ F) (q : LinEq V) {B : ℕ}
    (hB : 2 ≤ B) :
    PCDerivable (blockSystem F h M W (clauseInputs e cl)) B
      (rename Sum.inl (eqPoly q) * rename Sum.inl (eqPoly q) + rename Sum.inl (eqPoly q)) := by
  have hc : ∀ c : ZMod 2, c * c + c = 0 := by decide
  have hEq : rename (Sum.inl : V → BlockVar V h M W) (eqPoly q) * rename Sum.inl (eqPoly q)
        + rename Sum.inl (eqPoly q)
      = ∑ v ∈ q.1, (X (Sum.inl v) * X (Sum.inl v) + X (Sum.inl v)) := by
    rw [← sum_mul_self_add]
    simp only [eqPoly, map_add, map_sum, rename_X, rename_C]
    have hC : (C (if q.2 = true then (0 : ZMod 2) else 1) :
        MvPolynomial (BlockVar V h M W) (ZMod 2)) * C (if q.2 = true then 0 else 1)
        + C (if q.2 = true then 0 else 1) = 0 := by
      rw [← C_mul, ← C_add, hc, C_0]
    linear_combination hC + char2_add_self ((∑ v ∈ q.1, X (Sum.inl v)) *
      (C (if q.2 = true then (0 : ZMod 2) else 1) : MvPolynomial (BlockVar V h M W) (ZMod 2)))
  rw [hEq]
  refine pcDerivable_sum _ _ fun v _ => ?_
  refine .ax (Or.inl ⟨_, hbool v, by simp⟩) ?_
  refine ((totalDegree_add _ _).trans (max_le ?_ ?_)).trans hB
  · exact totalDegree_mul_le' (totalDegree_X _).le (totalDegree_X _).le
  · exact (totalDegree_X _).le.trans (by omega)

theorem block_res (he : Function.Surjective e) (hbool : ∀ v : V, X v * X v + X v ∈ F)
    (jC jD jR : Fin M) {B : ℕ} (hB : 4 * h + 1 ≤ B) (hh : 1 ≤ h)
    (hres : IsLinResolvent (cl jC) (cl jD) (cl jR))
    (hPC : PCDerivable (blockSystem F h M W (clauseInputs e cl)) B
      (blockProduct h M W (clauseInputs e cl) jC))
    (hPD : PCDerivable (blockSystem F h M W (clauseInputs e cl)) B
      (blockProduct h M W (clauseInputs e cl) jD)) :
    PCDerivable (blockSystem F h M W (clauseInputs e cl)) B
      (blockProduct h M W (clauseInputs e cl) jR) := by
  obtain ⟨f, hfC, hfD, hR⟩ := hres
  have hdP := totalDegree_blockProduct_le (h := h) jR (totalDegree_clauseInputs_le e cl jR)
  have hdu := totalDegree_rename_inl_le (h := h) (M := M) (W := W) _
    (totalDegree_eqPoly_le (f, true))
  have hu1 : rename (Sum.inl : V → BlockVar V h M W) (eqPoly (f, false))
      = rename Sum.inl (eqPoly (f, true)) + 1 := by
    simp [eqPoly]

  have hstep1 : PCDerivable (blockSystem F h M W (clauseInputs e cl)) B
      (rename Sum.inl (eqPoly (f, true)) * blockProduct h M W (clauseInputs e cl) jR) := by
    refine clause_transfer jC _ (totalDegree_mul_le' hdu hdP) (by omega) hPC fun q hq => ?_
    by_cases hqf : q = (f, false)
    · subst hqf
      have hb := block_bool (F := F) (h := h) (M := M) (W := W) (e := e) (cl := cl) hbool
        (f, true) (B := B) (by omega)
      have hm := pcDerivable_mul_le hb (blockProduct h M W (clauseInputs e cl) jR) hdP
        (dp := 2) ((totalDegree_add _ _).trans (max_le
          (totalDegree_mul_le' hdu hdu) (hdu.trans (by omega)))) le_rfl (by omega)
      rw [hu1]
      have hEq : (rename (Sum.inl : V → BlockVar V h M W) (eqPoly (f, true)) + 1) *
          (rename Sum.inl (eqPoly (f, true)) * blockProduct h M W (clauseInputs e cl) jR)
          = blockProduct h M W (clauseInputs e cl) jR *
            (rename Sum.inl (eqPoly (f, true)) * rename Sum.inl (eqPoly (f, true))
              + rename Sum.inl (eqPoly (f, true))) := by ring
      rw [hEq]
      exact hm
    · have hqR : q ∈ cl jR := by
        rw [hR]
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hqf, hq⟩)
      have hc := block_companion (F := F) (h := h) he jR hqR (B := B) (by omega)
      have hm := pcDerivable_mul_le hc (rename Sum.inl (eqPoly (f, true))) hdu
        (totalDegree_mul_le' (totalDegree_rename_inl_le _ (totalDegree_eqPoly_le q)) hdP)
        le_rfl (by omega)
      have hEq : rename (Sum.inl : V → BlockVar V h M W) (eqPoly q) *
          (rename Sum.inl (eqPoly (f, true)) * blockProduct h M W (clauseInputs e cl) jR)
          = rename Sum.inl (eqPoly (f, true)) *
            (rename Sum.inl (eqPoly q) * blockProduct h M W (clauseInputs e cl) jR) := by
        ring
      rw [hEq]
      exact hm

  refine clause_transfer jD _ hdP (by omega) hPD fun q hq => ?_
  by_cases hqf : q = (f, true)
  · subst hqf
    exact hstep1
  · have hqR : q ∈ cl jR := by
      rw [hR]
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hqf, hq⟩)
    exact block_companion he jR hqR (by omega)

end Clauses

section Axioms

variable {m l h M W : ℕ} {e : Fin W → LinEq (Fin m × Fin l)}
  {cl : Fin M → LinClause (Fin m × Fin l)}

theorem block_ax (he : Function.Surjective e) (j : Fin M) {B : ℕ}
    (hB1 : 2 * h + l ≤ B) (hB2 : 2 * h + 1 ≤ B)
    (hax : cl j ∈ (fun C => linOfClause C) '' BPHP m l) :
    PCDerivable (blockSystem (bitPHPSystem m l) h M W (clauseInputs e cl)) B
      (blockProduct h M W (clauseInputs e cl) j) := by
  classical
  obtain ⟨A, ⟨i, i', α, hii, rfl⟩, hA⟩ := hax
  have hdP := totalDegree_blockProduct_le (h := h) j (totalDegree_clauseInputs_le e cl j)
  have hmem1 : ∀ t : Fin l, (({(i, t)} : Finset (Fin m × Fin l)), !α t) ∈ cl j := by
    intro t
    rw [← hA]
    simp only [linOfClause, Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and]
    exact ⟨((i, t), !α t), Or.inl ⟨t, rfl⟩, rfl⟩
  have hmem2 : ∀ t : Fin l, (({(i', t)} : Finset (Fin m × Fin l)), !α t) ∈ cl j := by
    intro t
    rw [← hA]
    simp only [linOfClause, Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and]
    exact ⟨((i', t), !α t), Or.inr ⟨t, rfl⟩, rfl⟩
  set S := blockSystem (bitPHPSystem m l) h M W (clauseInputs e cl) with hS
  set P := blockProduct h M W (clauseInputs e cl) j with hPdef
  let a : Fin l → MvPolynomial (BlockVar (Fin m × Fin l) h M W) (ZMod 2) :=
    fun t => X (Sum.inl (i, t)) + X (Sum.inl (i', t))
  have hda : ∀ t ∈ (Finset.univ : Finset (Fin l)), (a t).totalDegree ≤ 1 := fun t _ =>
    (totalDegree_add _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  have ha : ∀ t ∈ (Finset.univ : Finset (Fin l)), PCDerivable S B (a t * P) := by
    intro t _
    have h1 := block_companion (F := bitPHPSystem m l) (h := h) he j (hmem1 t) (B := B) hB2
    have h2 := block_companion (F := bitPHPSystem m l) (h := h) he j (hmem2 t) (B := B) hB2
    have h3 := h1.add h2
    have hEq : rename (Sum.inl : _ → BlockVar (Fin m × Fin l) h M W)
          (eqPoly (({(i, t)} : Finset (Fin m × Fin l)), !α t)) * P
        + rename Sum.inl (eqPoly (({(i', t)} : Finset (Fin m × Fin l)), !α t)) * P
        = a t * P := by
      simp only [eqPoly, Finset.sum_singleton, map_add, rename_X, rename_C, a]
      linear_combination char2_add_self
        ((C (if (!α t) = true then (0 : ZMod 2) else 1) :
          MvPolynomial (BlockVar (Fin m × Fin l) h M W) (ZMod 2)) * P)
    rw [← hEq]
    exact h3
  have h1 := pcDerivable_prod_absorb (Finset.univ : Finset (Fin l)) a P hdP ha hda
    (by simpa using (by omega : 1 * l + 2 * h ≤ B))
  have hE : PCDerivable S B (∏ t : Fin l, (1 + a t)) := by
    refine .ax (Or.inl ⟨_, Or.inr ⟨i, i', hii, rfl⟩, ?_⟩) ?_
    · simp [a, add_assoc]
    · have := totalDegree_prod_one_add_le (Finset.univ : Finset (Fin l)) a hda
      simp only [Finset.card_univ, Fintype.card_fin, one_mul] at this
      omega
  have h2 := pcDerivable_mul_le hE P hdP
    (by simpa using totalDegree_prod_one_add_le (Finset.univ : Finset (Fin l)) a hda)
    le_rfl (by omega)
  have h3 := h1.add h2
  have hEq : (∏ t : Fin l, (1 + a t)) * P + P + P * ∏ t : Fin l, (1 + a t) = P := by
    linear_combination char2_add_self ((∏ t : Fin l, (1 + a t)) * P)
  rw [hEq] at h3
  exact h3

end Axioms

end Q.Helpers
end M7

section M8
namespace Q.Helpers
open PEqualNP.ProofComplexity

open MvPolynomial PEqualNP.ProofComplexity

variable {V : Type} [Fintype V] [DecidableEq V]

def eqVec (q : LinEq V) : (V → ZMod 2) × ZMod 2 :=
  (fun v => if v ∈ q.1 then 1 else 0, if q.2 = true then 0 else 1)

noncomputable def affPoly : ((V → ZMod 2) × ZMod 2) →ₗ[ZMod 2] MvPolynomial V (ZMod 2) :=
  (Fintype.linearCombination (ZMod 2) (fun v : V => (X v : MvPolynomial V (ZMod 2)))).coprod
    (Algebra.linearMap (ZMod 2) (MvPolynomial V (ZMod 2)))

theorem affPoly_eqVec (q : LinEq V) : affPoly (eqVec q) = eqPoly q := by
  simp [affPoly, eqVec, eqPoly, Fintype.linearCombination_apply, MvPolynomial.algebraMap_eq,
    Finset.sum_ite_mem]

omit [DecidableEq V] in
theorem affPoly_one : affPoly ((0, 1) : (V → ZMod 2) × ZMod 2) = 1 := by
  simp [affPoly, Fintype.linearCombination_apply]

omit [Fintype V] [DecidableEq V] in

theorem linEqSat_iff_sum (a : V → ZMod 2) (q : LinEq V) :
    LinEqSat (fun v => decide (a v = 1)) q ↔
      ∑ v ∈ q.1, a v + (if q.2 = true then 0 else 1) = 1 := by
  unfold LinEqSat
  have hs : ∑ v ∈ q.1, a v
      = ((q.1.filter (fun v => decide (a v = 1) = true)).card : ZMod 2) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    generalize a v = x
    revert x
    decide
  rw [hs, ← ZMod.natCast_eq_one_iff_odd]
  generalize ((q.1.filter (fun v => decide (a v = 1) = true)).card : ZMod 2) = x
  rcases q with ⟨f, b⟩
  cases b
  · simp only [Bool.false_eq_true, iff_false, ite_false]
    revert x
    decide
  · simp

theorem dual_apply (φ : Module.Dual (ZMod 2) ((V → ZMod 2) × ZMod 2))
    (h1 : φ (0, 1) = 1) (q : LinEq V) :
    φ (eqVec q) = ∑ v ∈ q.1, φ (fun j => if v = j then 1 else 0, 0) + (if q.2 = true then 0 else 1) := by
  have hsplit : eqVec q = LinearMap.inl (ZMod 2) (V → ZMod 2) (ZMod 2)
      (fun v => if v ∈ q.1 then 1 else 0)
      + (if q.2 = true then (0 : ZMod 2) else 1) • ((0, 1) : (V → ZMod 2) × ZMod 2) := by
    rcases q with ⟨f, b⟩
    cases b <;> simp [eqVec]
  rw [hsplit, map_add, map_smul, h1, ← LinearMap.comp_apply, LinearMap.pi_apply_eq_sum_univ]
  simp [Finset.sum_ite_mem]

theorem lin_altern (q : LinEq V) (D : LinClause V)
    (himp : ∀ a : V → Bool, LinEqSat a q → LinClauseSat a D) :
    ∃ J : Finset (LinEq V), J ⊆ D ∧
      (∑ d ∈ J, eqPoly d = 1 ∨ ∑ d ∈ J, eqPoly d = eqPoly q) := by
  have hmem : ((0, 1) : (V → ZMod 2) × ZMod 2) ∈ Submodule.span (ZMod 2)
      (insert (eqVec q + (0, 1)) (eqVec '' (D : Set (LinEq V)))) := by
    by_contra hx
    obtain ⟨φ, hφx, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    have hvan : ∀ z ∈ Submodule.span (ZMod 2)
        (insert (eqVec q + (0, 1)) (eqVec '' (D : Set (LinEq V)))), φ z = 0 := by
      intro z hz
      have : φ z ∈ Submodule.map φ (Submodule.span (ZMod 2)
          (insert (eqVec q + (0, 1)) (eqVec '' (D : Set (LinEq V))))) :=
        Submodule.mem_map_of_mem hz
      rw [hφ] at this
      simpa using this
    have h1 : φ (0, 1) = 1 := by
      generalize φ (0, 1) = x at hφx
      revert x
      decide
    have hq : LinEqSat (fun v => decide (φ (fun j => if v = j then 1 else 0, 0) = 1)) q := by
      rw [linEqSat_iff_sum, ← dual_apply φ h1]
      have := hvan _ (Submodule.subset_span (Set.mem_insert _ _))
      rw [map_add, h1] at this
      generalize φ (eqVec q) = x at this
      revert x
      decide
    obtain ⟨d, hd, hsat⟩ := himp _ hq
    rw [linEqSat_iff_sum, ← dual_apply φ h1] at hsat
    have := hvan _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨d, hd, rfl⟩))
    rw [this] at hsat
    exact zero_ne_one hsat
  rw [Submodule.mem_span_insert] at hmem
  obtain ⟨c, z, hz, hEq⟩ := hmem
  rw [Finsupp.mem_span_image_iff_linearCombination] at hz
  obtain ⟨lc, hlc, rfl⟩ := hz
  have hJ : lc.support ⊆ D := by
    intro d hd
    exact Finsupp.mem_supported _ _ |>.mp hlc hd
  have hsum : affPoly (Finsupp.linearCombination (ZMod 2) eqVec lc)
      = ∑ d ∈ lc.support, eqPoly d := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h0 : lc d ≠ 0 := Finsupp.mem_support_iff.mp hd
    have h1 : lc d = 1 := by
      generalize lc d = x at h0
      revert x
      decide
    rw [h1, one_smul, affPoly_eqVec]
  have hP := congrArg affPoly hEq
  rw [map_add, map_smul, map_add, affPoly_one, affPoly_eqVec, hsum] at hP
  refine ⟨lc.support, hJ, ?_⟩
  have hc : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hc c with rfl | rfl
  · left
    rw [zero_smul, zero_add] at hP
    exact hP.symm
  · right
    rw [one_smul] at hP
    linear_combination hP + char2_add_self (∑ d ∈ lc.support, eqPoly d)

end Q.Helpers
end M8

section M9
namespace Q.Helpers
open PEqualNP.ProofComplexity

open MvPolynomial Module

def rowLinearSet (m l k : ℕ) : Set ((Fin m × Fin l) →₀ ℕ) :=
  {u | (u.sum fun _ e => e) ≤ k ∧ ∀ i, ∑ t, u (i, t) ≤ 1}

noncomputable def rowLinear (m l k : ℕ) : Submodule (ZMod 2) (MvPolynomial (Fin m × Fin l) (ZMod 2)) :=
  restrictSupport (ZMod 2) (rowLinearSet m l k)

theorem rowLinearSet_finite (m l k : ℕ) : (rowLinearSet m l k).Finite := by
  have h : {u : (Fin m × Fin l) →₀ ℕ | ∀ a, u a ≤ 1}.Finite :=
    (Set.Finite.pi' fun _ ↦ Set.finite_le_nat _).preimage DFunLike.coe_injective.injOn
  refine h.subset fun u hu a => ?_
  refine le_trans ?_ (hu.2 a.1)
  exact Finset.single_le_sum (f := fun t => u (a.1, t)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ a.2)

theorem rowLinear_le_restrictTotalDegree (m l k : ℕ) :
    rowLinear m l k ≤ restrictTotalDegree (Fin m × Fin l) (ZMod 2) k :=
  restrictSupport_mono (ZMod 2) fun _ hu => hu.1

theorem totalDegree_le_of_mem_rowLinear {m l k : ℕ}
    {f : MvPolynomial (Fin m × Fin l) (ZMod 2)} (hf : f ∈ rowLinear m l k) :
    f.totalDegree ≤ k :=
  (mem_restrictTotalDegree _ _ _).1 (rowLinear_le_restrictTotalDegree m l k hf)

noncomputable def rowMonomial {m l : ℕ} (S : Finset (Fin m)) (c : S → Fin l) :
    (Fin m × Fin l) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    fun x => if h : x.1 ∈ S then (if c ⟨x.1, h⟩ = x.2 then 1 else 0) else 0

theorem rowMonomial_apply {m l : ℕ} (S : Finset (Fin m)) (c : S → Fin l) (x : Fin m × Fin l) :
    rowMonomial S c x = if h : x.1 ∈ S then (if c ⟨x.1, h⟩ = x.2 then 1 else 0) else 0 :=
  rfl

theorem rowMonomial_row_sum {m l : ℕ} (S : Finset (Fin m)) (c : S → Fin l) (i : Fin m) :
    ∑ t, rowMonomial S c (i, t) = if i ∈ S then 1 else 0 := by
  by_cases h : i ∈ S
  · simp only [rowMonomial_apply, h, dite_true, ite_true]
    exact (Finset.sum_ite_eq Finset.univ (c ⟨i, h⟩) (fun _ => 1)).trans (by simp)
  · simp [rowMonomial_apply, h]

theorem rowMonomial_mem {m l k : ℕ} (S : Finset (Fin m)) (hS : S.card = k) (c : S → Fin l) :
    rowMonomial S c ∈ rowLinearSet m l k := by
  refine ⟨?_, fun i => ?_⟩
  · rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp [rowMonomial_row_sum, hS]
  · rw [rowMonomial_row_sum]
    split_ifs <;> simp

theorem rowMonomial_injective {m l : ℕ} {S S' : Finset (Fin m)} {c : S → Fin l}
    {c' : S' → Fin l} (h : rowMonomial S c = rowMonomial S' c') : S = S' ∧ HEq c c' := by
  have hS : S = S' := by
    ext i
    have := congrArg (fun u : (Fin m × Fin l) →₀ ℕ => ∑ t, u (i, t)) h
    simp only [rowMonomial_row_sum] at this
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ S' <;> simp_all
  subst hS
  refine ⟨rfl, heq_of_eq (funext fun i => ?_)⟩
  by_contra hne
  have hne' : ¬ c' i = c i := fun h' => hne h'.symm
  have := DFunLike.congr_fun h (i.1, c i)
  simp [rowMonomial_apply, hne'] at this

theorem le_finrank_rowLinear (m l k : ℕ) :
    m.choose k * l ^ k ≤ finrank (ZMod 2) (rowLinear m l k) := by
  classical
  have hfin : Finite (rowLinearSet m l k) := (rowLinearSet_finite m l k).to_subtype
  have hrank : finrank (ZMod 2) (rowLinear m l k) = Nat.card (rowLinearSet m l k) :=
    Module.finrank_eq_nat_card_basis (basisRestrictSupport (ZMod 2) (rowLinearSet m l k))
  rw [hrank]
  let g : (Σ S : {S : Finset (Fin m) // S.card = k}, (S.1 → Fin l)) → rowLinearSet m l k :=
    fun p => ⟨rowMonomial p.1.1 p.2, rowMonomial_mem p.1.1 p.1.2 p.2⟩
  have hg : Function.Injective g := by
    rintro ⟨⟨S, hS⟩, c⟩ ⟨⟨S', hS'⟩, c'⟩ h
    obtain ⟨rfl, hc⟩ := rowMonomial_injective (congrArg Subtype.val h)
    obtain rfl := eq_of_heq hc
    rfl
  have hcard : Nat.card (Σ S : {S : Finset (Fin m) // S.card = k}, (S.1 → Fin l))
      = m.choose k * l ^ k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have : ∀ S : {S : Finset (Fin m) // S.card = k}, Fintype.card (S.1 → Fin l) = l ^ k := by
      intro S
      simp [S.2]
    rw [Finset.sum_congr rfl fun S _ => this S]
    simp
  rw [← hcard]
  exact Nat.card_le_card_of_injective g hg

theorem exists_ne_zero_forall_eq_zero {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (f : ∀ i, V →ₗ[K] W i) (D : ι → ℕ)
    (hD : ∀ i, finrank K (LinearMap.range (f i)) ≤ D i) (h : ∑ i, D i < finrank K V) :
    ∃ v, v ≠ 0 ∧ ∀ i, f i v = 0 := by
  have hV : Module.Finite K V := Module.finite_of_finrank_pos (lt_of_le_of_lt (Nat.zero_le _) h)
  by_contra hcon
  push Not at hcon
  let F : V →ₗ[K] (∀ i, LinearMap.range (f i)) := LinearMap.pi fun i => (f i).rangeRestrict
  have hF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hv0
    obtain ⟨i, hi⟩ := hcon v hv0
    exact hi (congrArg Subtype.val (congrFun hv i))
  have h1 := LinearMap.finrank_le_finrank_of_injective hF
  rw [Module.finrank_pi_fintype] at h1
  exact absurd (lt_of_le_of_lt (h1.trans (Finset.sum_le_sum fun i _ => hD i)) h) (lt_irrefl _)

theorem totalDegree_aeval_le {σ τ K : Type*} [Field K]
    (φ : σ → MvPolynomial τ K) (hφ : ∀ x, (φ x).totalDegree ≤ 1) (f : MvPolynomial σ K) :
    (aeval φ f).totalDegree ≤ f.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun u hu => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hu)
  refine (totalDegree_pow _ _).trans ?_
  exact (Nat.mul_le_mul_left _ (hφ i)).trans (le_of_eq (mul_one _))

theorem card_degree_le (d k : ℕ) :
    Nat.card {u : Fin d →₀ ℕ | (u.sum fun _ e => e) ≤ k} ≤ (d + k).choose k := by
  classical
  let g : {u : Fin d →₀ ℕ | (u.sum fun _ e => e) ≤ k} → Sym (Option (Fin d)) k := fun u =>
    ⟨(Finsupp.toMultiset u.1).map some
        + Multiset.replicate (k - (u.1.sum fun _ e => e)) none, by
      have h : (u.1.sum fun _ e => e) ≤ k := u.2
      have e : (u.1.sum fun _ => id) = u.1.sum fun _ e => e := rfl
      simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate,
        Finsupp.card_toMultiset, e]
      omega⟩
  have hg : Function.Injective g := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ h
    apply Subtype.ext
    ext x
    have h1 := congrArg (fun s : Sym (Option (Fin d)) k => Multiset.count (some x) s.1) h
    simpa [g, Multiset.count_map_eq_count' some _ (Option.some_injective _),
      Multiset.count_replicate] using h1
  have h2 := Nat.card_le_card_of_injective g hg
  have h3 : Nat.card (Sym (Option (Fin d)) k) = (d + k).choose k := by
    rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_multichoose, Nat.multichoose_eq]
    simp
  exact h3 ▸ h2

theorem finrank_restrictTotalDegree_le (K : Type*) [Field K] (d k : ℕ) :
    finrank K (restrictTotalDegree (Fin d) K k) ≤ (d + k).choose k := by
  have h : finrank K (restrictTotalDegree (Fin d) K k)
      = Nat.card {u : Fin d →₀ ℕ | (u.sum fun _ e => e) ≤ k} :=
    Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)
  rw [h]
  exact card_degree_le d k

theorem finrank_range_aeval_rowLinear_le {m l k d : ℕ}
    (φ : Fin m × Fin l → MvPolynomial (Fin d) (ZMod 2)) (hφ : ∀ x, (φ x).totalDegree ≤ 1) :
    finrank (ZMod 2)
      (LinearMap.range ((aeval φ).toLinearMap ∘ₗ (rowLinear m l k).subtype))
      ≤ (d + k).choose k := by
  refine le_trans (Submodule.finrank_mono ?_) (finrank_restrictTotalDegree_le (ZMod 2) d k)
  rintro _ ⟨f, rfl⟩
  rw [mem_restrictTotalDegree]
  exact (totalDegree_aeval_le φ hφ f.1).trans (totalDegree_le_of_mem_rowLinear f.2)

theorem exists_cofactors_monomial {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]
    (ψ : σ → MvPolynomial σ K) (hψ : ∀ x, (ψ x).totalDegree ≤ 1) :
    ∀ (n : ℕ) (s : σ →₀ ℕ) (c : K), (s.sum fun _ e => e) = n →
      ∃ a : σ → MvPolynomial σ K,
        monomial s c - aeval ψ (monomial s c) = ∑ x, a x * (X x - ψ x) ∧
        ∀ x, a x = 0 ∨ (a x).totalDegree + 1 ≤ n := by
  intro n
  induction n with
  | zero =>
    intro s c hs
    have hs0 : s = 0 := by
      ext y
      by_contra hy
      have hmem : y ∈ s.support := Finsupp.mem_support_iff.2 hy
      have h1 : s y ≤ ∑ i ∈ s.support, s i :=
        Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) hmem
      have h2 : ∑ i ∈ s.support, s i = 0 := hs
      exact hy (by simpa using Nat.le_zero.1 (h2 ▸ h1))
    subst hs0
    refine ⟨fun _ => 0, ?_, fun _ => Or.inl rfl⟩
    have : (monomial (0 : σ →₀ ℕ) c : MvPolynomial σ K) = C c := rfl
    simp [this]
  | succ n ih =>
    intro s c hs
    obtain ⟨x, hx⟩ : ∃ x, s x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have : s = 0 := Finsupp.ext hcon
      subst this
      simp at hs
    set s' : σ →₀ ℕ := s - Finsupp.single x 1 with hs'
    have hsplit : s = s' + Finsupp.single x 1 := by
      ext y
      by_cases hy : y = x
      · subst hy
        simp only [hs', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]
        omega
      · simp [hs', Ne.symm hy]
    have hsum : (s'.sum fun _ e => e) = n := by
      have h1 : (s.sum fun _ e => e) = (s'.sum fun _ e => e) + 1 := by
        conv_lhs => rw [hsplit]
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
        simp
      omega
    obtain ⟨a, ha, hdeg⟩ := ih s' c hsum
    set p : MvPolynomial σ K := monomial s' c with hp
    have hmon : monomial s c = p * X x := by
      rw [hsplit, monomial_add_single, pow_one]
    have hpdeg : p.totalDegree ≤ n := by
      have := totalDegree_monomial_le s' c
      exact this.trans (le_of_eq hsum)
    refine ⟨fun y => ψ x * a y + if y = x then p else 0, ?_, fun y => Or.inr ?_⟩
    · have e1 : ∑ y, (ψ x * a y + if y = x then p else 0) * (X y - ψ y)
          = ψ x * ∑ y, a y * (X y - ψ y) + p * (X x - ψ x) := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, ite_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [e1, ← ha, hmon, map_mul, aeval_X]
      ring
    · show (ψ x * a y + if y = x then p else 0).totalDegree + 1 ≤ n + 1
      have h1 : (ψ x * a y).totalDegree ≤ n := by
        rcases hdeg y with h0 | h0
        · simp [h0]
        · have := totalDegree_mul (ψ x) (a y)
          have := hψ x
          omega
      have h2 : (if y = x then p else 0 : MvPolynomial σ K).totalDegree ≤ n := by
        split_ifs
        · exact hpdeg
        · simp
      have := totalDegree_add (ψ x * a y) (if y = x then p else 0)
      have := max_le h1 h2
      omega

theorem exists_cofactors {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]
    (ψ : σ → MvPolynomial σ K) (hψ : ∀ x, (ψ x).totalDegree ≤ 1)
    (f : MvPolynomial σ K) (k : ℕ) (hf : f.totalDegree ≤ k) :
    ∃ a : σ → MvPolynomial σ K,
      f - aeval ψ f = ∑ x, a x * (X x - ψ x) ∧ ∀ x, (a x).totalDegree ≤ k - 1 := by
  choose A hA1 hA2 using fun (u : σ →₀ ℕ) (c : K) =>
    exists_cofactors_monomial ψ hψ _ u c rfl
  refine ⟨fun x => ∑ u ∈ f.support, A u (f.coeff u) x, ?_, fun x => ?_⟩
  · conv_lhs => rw [← support_sum_monomial_coeff f]
    rw [map_sum, ← Finset.sum_sub_distrib]
    simp_rw [hA1, Finset.sum_mul]
    exact Finset.sum_comm
  · refine totalDegree_finsetSum_le fun u hu => ?_
    rcases hA2 u (f.coeff u) x with h0 | h0
    · simp [h0]
    · have h1 : (u.sum fun _ e => e) ≤ f.totalDegree := le_totalDegree hu
      omega

theorem choose_mul_pow_le {m l k d : ℕ} (hkm : k ≤ m)
    (hd : d + 3 * l * (k + 1) + 1 ≤ m * l) :
    (d + k).choose k * m ^ k ≤ m.choose k * l ^ k * (m - k) ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
  have hsub : k + j - k = j := by omega
  rw [hsub]
  have hkl : k ≤ l * k := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp at hd
    · exact Nat.le_mul_of_pos_left k hl
  have h1 : d + k + l * k ≤ j * l := by nlinarith
  have key : (d + k) * (k + j) ≤ l * (j + 1) * j := by
    nlinarith [Nat.mul_le_mul_right (k + j) h1]
  have hA : (d + k).choose k * k.factorial ≤ (d + k) ^ k := by
    have := Nat.descFactorial_le_pow (d + k) k
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    rwa [mul_comm]
  have hB : (j + 1) ^ k ≤ k.factorial * (k + j).choose k := by
    have := Nat.pow_sub_le_descFactorial (k + j) k
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    have e : k + j + 1 - k = j + 1 := by omega
    rwa [e] at this
  have hpos : 0 < (j + 1) ^ k := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc (j + 1) ^ k * ((d + k).choose k * (k + j) ^ k)
      ≤ (k.factorial * (k + j).choose k) * ((d + k).choose k * (k + j) ^ k) :=
        Nat.mul_le_mul_right _ hB
    _ = ((d + k).choose k * k.factorial) * ((k + j) ^ k * (k + j).choose k) := by ring
    _ ≤ (d + k) ^ k * ((k + j) ^ k * (k + j).choose k) := Nat.mul_le_mul_right _ hA
    _ = ((d + k) * (k + j)) ^ k * (k + j).choose k := by rw [mul_pow]; ring
    _ ≤ (l * (j + 1) * j) ^ k * (k + j).choose k :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left key k)
    _ = (j + 1) ^ k * ((k + j).choose k * l ^ k * j ^ k) := by rw [mul_pow, mul_pow]; ring

theorem mul_choose_lt {m l k M d : ℕ} (hl : 1 ≤ l) (hkm : k ≤ m)
    (hlog : (m : ℝ) * Real.log (4 * M) ≤ (k : ℝ) ^ 2)
    (hd : d + 3 * l * (k + 1) + 1 ≤ m * l) :
    M * (d + k).choose k < m.choose k * l ^ k := by
  have hBpos : 0 < m.choose k * l ^ k :=
    Nat.mul_pos (Nat.choose_pos hkm) (by positivity)
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa using hBpos
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hd
    · exact h
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hN := choose_mul_pow_le hkm hd
  have hNR : ((d + k).choose k : ℝ) * (m : ℝ) ^ k
      ≤ (m.choose k : ℝ) * (l : ℝ) ^ k * ((m : ℝ) - k) ^ k := by
    have := (Nat.cast_le (α := ℝ)).2 hN
    push_cast [Nat.cast_sub hkm] at this
    exact this

  have hjm : (0 : ℝ) ≤ (m : ℝ) - k := by
    have : (k : ℝ) ≤ m := by exact_mod_cast hkm
    linarith
  have h1 : ((m : ℝ) - k) / m ≤ Real.exp (-(k / m)) := by
    have := Real.add_one_le_exp (-((k : ℝ) / m))
    have e : ((m : ℝ) - k) / m = -((k : ℝ) / m) + 1 := by field_simp; ring
    rw [e]; exact this
  have h2 : (((m : ℝ) - k) / m) ^ k ≤ Real.exp (-((k : ℝ) ^ 2 / m)) := by
    refine (pow_le_pow_left₀ (div_nonneg hjm hmR.le) h1 k).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h3 : (4 * M : ℝ) ≤ Real.exp ((k : ℝ) ^ 2 / m) := by
    have hpos : (0 : ℝ) < 4 * M := by positivity
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.2
    rw [le_div_iff₀ hmR]
    linarith
  have h4 : ((m : ℝ) - k) ^ k * (4 * M) ≤ (m : ℝ) ^ k := by
    have h5 : (((m : ℝ) - k) / m) ^ k * (4 * M) ≤ 1 := by
      calc (((m : ℝ) - k) / m) ^ k * (4 * M)
          ≤ Real.exp (-((k : ℝ) ^ 2 / m)) * Real.exp ((k : ℝ) ^ 2 / m) :=
            mul_le_mul h2 h3 (by positivity) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)] at h5
    exact h5
  have hBR : (0 : ℝ) ≤ (m.choose k : ℝ) * (l : ℝ) ^ k := by positivity
  have h6 : (4 * M * (d + k).choose k : ℝ) * (m : ℝ) ^ k
      ≤ ((m.choose k : ℝ) * (l : ℝ) ^ k) * (m : ℝ) ^ k := by
    calc (4 * M * (d + k).choose k : ℝ) * (m : ℝ) ^ k
        = (4 * M) * (((d + k).choose k : ℝ) * (m : ℝ) ^ k) := by ring
      _ ≤ (4 * M) * ((m.choose k : ℝ) * (l : ℝ) ^ k * ((m : ℝ) - k) ^ k) :=
          mul_le_mul_of_nonneg_left hNR (by positivity)
      _ = ((m.choose k : ℝ) * (l : ℝ) ^ k) * (((m : ℝ) - k) ^ k * (4 * M)) := by ring
      _ ≤ ((m.choose k : ℝ) * (l : ℝ) ^ k) * (m : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left h4 hBR
  have h7 : (4 * M * (d + k).choose k : ℝ) ≤ (m.choose k : ℝ) * (l : ℝ) ^ k :=
    le_of_mul_le_mul_right h6 (by positivity)
  have h8 : 4 * M * (d + k).choose k ≤ m.choose k * l ^ k := by exact_mod_cast h7
  have h9 : 4 * (M * (d + k).choose k) ≤ m.choose k * l ^ k := by rw [← mul_assoc]; exact h8
  omega

theorem exists_rowLinear_aeval_eq_zero {m l k M : ℕ} (hl : 1 ≤ l) (hkm : k ≤ m)
    (hlog : (m : ℝ) * Real.log (4 * M) ≤ (k : ℝ) ^ 2)
    (d : Fin M → ℕ) (hd : ∀ j, d j + 3 * l * (k + 1) + 1 ≤ m * l)
    (φ : ∀ j, Fin m × Fin l → MvPolynomial (Fin (d j)) (ZMod 2))
    (hφ : ∀ j x, (φ j x).totalDegree ≤ 1) :
    ∃ f : MvPolynomial (Fin m × Fin l) (ZMod 2),
      f ∈ rowLinear m l k ∧ f ≠ 0 ∧ ∀ j, aeval (φ j) f = 0 := by
  have hsum : ∑ j, (d j + k).choose k < finrank (ZMod 2) (rowLinear m l k) := by
    refine lt_of_lt_of_le ?_ (le_finrank_rowLinear m l k)
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simpa using Nat.mul_pos (Nat.choose_pos hkm) (pow_pos hl k)
    ·
      obtain ⟨d0, hd0, hmax⟩ : ∃ d0, d0 + 3 * l * (k + 1) + 1 ≤ m * l ∧ ∀ j, d j ≤ d0 := by
        refine ⟨m * l - (3 * l * (k + 1) + 1), ?_, fun j => ?_⟩
        · have := hd ⟨0, hM⟩
          omega
        · have := hd j
          omega
      refine lt_of_le_of_lt ?_ (mul_choose_lt (M := M) hl hkm hlog hd0)
      calc ∑ j, (d j + k).choose k ≤ ∑ _j : Fin M, (d0 + k).choose k :=
            Finset.sum_le_sum fun j _ => Nat.choose_le_choose k (by have := hmax j; omega)
        _ = M * (d0 + k).choose k := by simp
  obtain ⟨v, hv, hzero⟩ := exists_ne_zero_forall_eq_zero
    (fun j => (aeval (φ j)).toLinearMap ∘ₗ (rowLinear m l k).subtype)
    (fun j => (d j + k).choose k)
    (fun j => finrank_range_aeval_rowLinear_le (φ j) (hφ j)) hsum
  exact ⟨v.1, v.2, fun h => hv (Subtype.ext h), fun j => hzero j⟩

theorem exists_rowLinear_eq_sum_mul {m l k M : ℕ} (hl : 1 ≤ l) (hkm : k ≤ m)
    (hlog : (m : ℝ) * Real.log (4 * M) ≤ (k : ℝ) ^ 2)
    (d : Fin M → ℕ) (hd : ∀ j, d j + 3 * l * (k + 1) + 1 ≤ m * l)
    (φ : ∀ j, Fin m × Fin l → MvPolynomial (Fin (d j)) (ZMod 2))
    (hφ : ∀ j x, (φ j x).totalDegree ≤ 1)
    (ι : ∀ j, Fin (d j) → Fin m × Fin l) :
    ∃ f : MvPolynomial (Fin m × Fin l) (ZMod 2),
      f ∈ rowLinear m l k ∧ f ≠ 0 ∧ ∀ j,
        ∃ a : Fin m × Fin l → MvPolynomial (Fin m × Fin l) (ZMod 2),
          f = ∑ x, a x * (X x - rename (ι j) (φ j x)) ∧ ∀ x, (a x).totalDegree ≤ k - 1 := by
  obtain ⟨f, hf, hf0, hzero⟩ := exists_rowLinear_aeval_eq_zero hl hkm hlog d hd φ hφ
  refine ⟨f, hf, hf0, fun j => ?_⟩
  have hcomp : aeval (fun x => rename (ι j) (φ j x))
      = ((rename (ι j)).comp (aeval (φ j)) :
          MvPolynomial (Fin m × Fin l) (ZMod 2) →ₐ[ZMod 2] _) := by
    apply algHom_ext
    intro x
    simp
  have hker : aeval (fun x => rename (ι j) (φ j x)) f = 0 := by
    rw [hcomp, AlgHom.comp_apply, hzero j, map_zero]
  obtain ⟨a, ha, hdeg⟩ := exists_cofactors (fun x => rename (ι j) (φ j x))
    (fun x => (totalDegree_rename_le _ _).trans (hφ j x)) f k
    (totalDegree_le_of_mem_rowLinear hf)
  rw [hker, sub_zero] at ha
  exact ⟨a, ha, hdeg⟩

end Q.Helpers
end M9

section M10
namespace Q.Helpers.BoolVanish
open PEqualNP.ProofComplexity

open MvPolynomial PEqualNP.ProofComplexity Q.Helpers

variable {σ : Type}

noncomputable def boolAxioms (σ : Type) : Set (MvPolynomial σ (ZMod 2)) :=
  Set.range fun v : σ => X v * X v + X v

noncomputable def mlin (a : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.mapRange (fun n => min n 1) (by simp) a

theorem mlin_apply (a : σ →₀ ℕ) (v : σ) : mlin a v = min (a v) 1 := by
  simp [mlin]

theorem boolDerivable_monomial (d : ℕ) :
    ∀ (n : ℕ) (a : σ →₀ ℕ), (a.sum fun _ e => e) = n → n ≤ d →
      PCDerivable (boolAxioms σ) d (monomial a 1 + monomial (mlin a) 1) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a hn hd
  by_cases hall : ∀ v, a v ≤ 1
  · have : mlin a = a := by
      ext v; rw [mlin_apply]; have := hall v; omega
    rw [this, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]
    exact .zero
  simp only [not_forall, not_le] at hall
  obtain ⟨v, hv⟩ := hall
  set b := a - Finsupp.single v 2 with hb
  have ha : a = b + Finsupp.single v 2 := by
    ext w
    simp only [hb, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  set a' := b + Finsupp.single v 1 with ha'
  have hsum : ∀ c : σ →₀ ℕ, ∀ k, ((c + Finsupp.single v k).sum fun _ e => e)
      = (c.sum fun _ e => e) + k := by
    intro c k
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  have hmlin : mlin a' = mlin a := by
    ext w
    simp only [mlin_apply, ha, ha', Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hna : (a.sum fun _ e => e) = (b.sum fun _ e => e) + 2 := by rw [ha, hsum]
  have hna' : (a'.sum fun _ e => e) = (b.sum fun _ e => e) + 1 := by rw [ha', hsum]
  have hstep : PCDerivable (boolAxioms σ) d (monomial a 1 + monomial a' 1) := by
    have hid : monomial a (1 : ZMod 2) + monomial a' 1
        = monomial b 1 * (X v * X v + X v) := by
      rw [mul_add, X, monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial,
        ← Finsupp.single_add, ha, ha', one_mul, one_mul]
    rw [hid]
    have hax : PCDerivable (boolAxioms σ) d (X v * X v + X v) := by
      refine .ax ⟨v, rfl⟩ ?_
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X]; omega
      · rw [totalDegree_X]; omega
    refine pcDerivable_monomial_mul b hax ?_
    have : (X v * X v + X v : MvPolynomial σ (ZMod 2)).totalDegree ≤ 2 := by
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X]
      · rw [totalDegree_X]; omega
    omega
  have hrest := ih _ (by omega) a' rfl (by omega)
  rw [hmlin] at hrest
  have := PCDerivable.add hstep hrest
  have e : monomial a (1 : ZMod 2) + monomial a' 1 + (monomial a' 1 + monomial (mlin a) 1)
      = monomial a 1 + monomial (mlin a) 1 := by
    rw [add_assoc, ← add_assoc (monomial a' 1), ← two_smul (ZMod 2) (monomial a' 1),
      show (2 : ZMod 2) = 0 from rfl, zero_smul, zero_add]
  rwa [e] at this

theorem eq_zero_of_multilinear (q : MvPolynomial σ (ZMod 2))
    (hq : ∀ a ∈ q.support, ∀ v, a v ≤ 1) (h0 : ∀ x : σ → ZMod 2, eval x q = 0) : q = 0 := by
  classical
  obtain ⟨s, r, rfl⟩ := exists_finset_rename q
  have hinj : Function.Injective (Subtype.val : s → σ) := Subtype.val_injective
  have hr : r = 0 := by
    refine MvPolynomial.eq_zero_of_eval_eq_zero s (ZMod 2) r (fun y => ?_) ?_
    · have := h0 (fun v => if h : v ∈ s then y ⟨v, h⟩ else 0)
      rw [eval_rename] at this
      have hy : ((fun v => if h : v ∈ s then y ⟨v, h⟩ else 0) ∘ Subtype.val) = y := by
        funext w
        simp
      rwa [hy] at this
    · rw [mem_restrictDegree]
      intro c hc i
      have hc' : Finsupp.mapDomain Subtype.val c ∈ (rename Subtype.val r).support := by
        rw [mem_support_iff, coeff_rename_mapDomain _ hinj]
        exact mem_support_iff.mp hc
      have := hq _ hc' i
      rw [Finsupp.mapDomain_apply_of_injective hinj] at this
      simpa using this
  rw [hr, map_zero]

theorem vanish_derivable : ∀ (σ : Type) (F : Set (MvPolynomial σ (ZMod 2))) (d : ℕ) (p : MvPolynomial σ (ZMod 2)), (∀ v : σ, MvPolynomial.X v * MvPolynomial.X v + MvPolynomial.X v ∈ F) → p.totalDegree ≤ d → (∀ x : σ → ZMod 2, MvPolynomial.eval x p = 0) → PEqualNP.ProofComplexity.PCDerivable F d p := by
  classical
  intro σ F d p hF hd hvan
  set p' : MvPolynomial σ (ZMod 2) :=
    ∑ a ∈ p.support, monomial (mlin a) (p.coeff a) with hp'
  have hcoeff : ∀ a ∈ p.support, p.coeff a = 1 := by
    intro a ha
    have h0 : p.coeff a ≠ 0 := mem_support_iff.mp ha
    generalize p.coeff a = c at h0
    revert h0; revert c; decide
  have hder : PCDerivable (boolAxioms σ) d (p + p') := by
    have : p + p' = ∑ a ∈ p.support, (monomial a 1 + monomial (mlin a) 1) := by
      conv_lhs => rw [p.as_sum]
      rw [hp', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hcoeff a ha]
    rw [this]
    refine pcDerivable_sum _ _ fun a ha => boolDerivable_monomial d _ a rfl ?_
    exact (le_totalDegree ha).trans hd
  have hbool : ∀ x : σ → ZMod 2, ∀ f ∈ boolAxioms σ, eval x f = 0 := by
    rintro x f ⟨v, rfl⟩
    simp only [map_add, map_mul, eval_X]
    generalize x v = c
    revert c; decide
  have hp'0 : p' = 0 := by
    refine eq_zero_of_multilinear p' ?_ ?_
    · intro c hc v
      obtain ⟨a, -, hca⟩ := Finset.mem_biUnion.mp (support_sum hc)
      rw [support_monomial] at hca
      split_ifs at hca
      · simp at hca
      · rw [Finset.mem_singleton.mp hca, mlin_apply]; omega
    · intro x
      have h1 := pcDerivable_eval_eq_zero hder x (hbool x)
      rwa [map_add, hvan x, zero_add] at h1
  have hpp : p = p + p' := by rw [hp'0, add_zero]
  rw [hpp]
  refine pcDerivable_mono hder le_rfl ?_
  rintro f ⟨v, rfl⟩
  exact hF v

end Q.Helpers.BoolVanish
end M10

section M11
namespace Q.Helpers.LowRankBlock
open PEqualNP.ProofComplexity

open MvPolynomial

theorem prod_one_add_telescope {R : Type*} [CommRing R] (G : ℕ → R) (n : ℕ) :
    ∏ a ∈ Finset.range n, (1 + G a) =
      1 + ∑ a ∈ Finset.range n, G a * ∏ b ∈ Finset.range a, (1 + G b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ih]
    ring

theorem totalDegree_prod_one_add_le {σ : Type} (G : ℕ → MvPolynomial σ (ZMod 2))
    (hG : ∀ a, (G a).totalDegree ≤ 1) (n : ℕ) :
    (∏ a ∈ Finset.range n, (1 + G a)).totalDegree ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (1 + G n).totalDegree ≤ 1 := by
      refine (totalDegree_add _ _).trans ?_
      simp [hG n]
    omega

theorem zmod_two_eq_one_of_ne_zero {y : ZMod 2} (hy : y ≠ 0) : y = 1 := by
  revert y
  decide

theorem zmod_two_one_add_one : (1 : ZMod 2) + 1 = 0 := by
  decide

theorem low_rank : ∀ (σ : Type) (s h k : ℕ) (g : Fin s → MvPolynomial σ (ZMod 2)), (∀ i, (g i).totalDegree ≤ 1) → 1 ≤ h → 1 ≤ k → Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range g)) ≤ h * (k + 1) → ∃ c : Fin h → Fin s → MvPolynomial σ (ZMod 2), (∀ u i, (c u i).totalDegree ≤ k) ∧ ∀ i : Fin s, (g i * ∏ u : Fin h, (1 + ∑ i' : Fin s, c u i' * g i')).totalDegree ≤ h * (k + 1) + 1 ∧ ∀ x : σ → ZMod 2, MvPolynomial.eval x (g i * ∏ u : Fin h, (1 + ∑ i' : Fin s, c u i' * g i')) = 0 := by
  intro σ s h k g hg _ _ hr
  set V := Submodule.span (ZMod 2) (Set.range g) with hV
  have : Module.Finite (ZMod 2) V := Module.Finite.span_of_finite (ZMod 2) (Set.finite_range g)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set r := Module.finrank (ZMod 2) V with hrdef
  let b : Module.Basis (Fin r) (ZMod 2) V := Module.finBasis (ZMod 2) V

  have hVdeg : V ≤ restrictTotalDegree σ (ZMod 2) 1 := by
    rw [hV, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (mem_restrictTotalDegree _ _ _).2 (hg i)

  let G : ℕ → ℕ → MvPolynomial σ (ZMod 2) := fun u a =>
    if hl : u * (k + 1) + a < r then (b ⟨_, hl⟩ : MvPolynomial σ (ZMod 2)) else 0
  have hGV : ∀ u a, G u a ∈ V := by
    intro u a
    simp only [G]
    split_ifs
    · exact (b _).2
    · exact V.zero_mem
  have hGdeg : ∀ u a, (G u a).totalDegree ≤ 1 := fun u a =>
    (mem_restrictTotalDegree _ _ _).1 (hVdeg (hGV u a))
  have hμ : ∀ u a, ∃ μ : Fin s → ZMod 2, ∑ i, μ i • g i = G u a := fun u a =>
    (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 (hGV u a)
  choose μ hμ using hμ
  let P : ℕ → ℕ → MvPolynomial σ (ZMod 2) := fun u n =>
    ∏ a ∈ Finset.range n, (1 + G u a)
  refine ⟨fun u i => ∑ a ∈ Finset.range (k + 1), μ u a i • P u a, ?_, ?_⟩
  · intro u i
    refine (totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun a ha => ?_
    refine (totalDegree_smul_le _ _).trans ?_
    have : (P u a).totalDegree ≤ a := totalDegree_prod_one_add_le (G u) (hGdeg u) a
    have := Finset.mem_range.1 ha
    omega
  have hfac : ∀ u : Fin h,
      1 + ∑ i' : Fin s, (∑ a ∈ Finset.range (k + 1), μ u a i' • P u a) * g i' = P u (k + 1) := by
    intro u
    rw [show P u (k + 1) = _ from prod_one_add_telescope (G u) (k + 1)]
    congr 1
    simp_rw [Finset.sum_mul, smul_mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hμ u a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, mul_comm]
  simp_rw [hfac]
  intro i
  refine ⟨?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    have h1 : (∏ u : Fin h, P u (k + 1)).totalDegree ≤ h * (k + 1) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_sum fun (u : Fin h) _ =>
        totalDegree_prod_one_add_le (G u) (hGdeg u) (k + 1)).trans ?_
      simp
    have := hg i
    omega
  · intro x
    rw [map_mul, map_prod]
    by_cases hall : ∀ (u : Fin h) a, a < k + 1 → eval x (G u a) = 0
    ·
      have hF : ∀ j : Fin r, eval x (b j : MvPolynomial σ (ZMod 2)) = 0 := by
        intro j
        have hj : (j : ℕ) / (k + 1) < h := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          exact lt_of_lt_of_le j.2 hr
        have ha : (j : ℕ) % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
        have := hall ⟨_, hj⟩ _ ha
        have hidx : (j : ℕ) / (k + 1) * (k + 1) + (j : ℕ) % (k + 1) = j := by
          rw [mul_comm]; exact Nat.div_add_mod _ _
        simp only [G] at this
        rw [dite_eq_left (by rw [hidx]; exact j.2)] at this
        convert this using 4
        exact Fin.ext hidx.symm
      have hgi : g i ∈ V := Submodule.subset_span ⟨i, rfl⟩
      have hsum := b.sum_repr ⟨g i, hgi⟩
      have hsum' : g i = ∑ j, (b.repr ⟨g i, hgi⟩ j) • (b j : MvPolynomial σ (ZMod 2)) := by
        have := congrArg Subtype.val hsum
        rw [Submodule.coe_sum] at this
        simpa using this.symm
      rw [hsum', map_sum]
      simp [hF]
    · push Not at hall
      obtain ⟨u, a, ha, hne⟩ := hall
      have h1 : eval x (G u a) = 1 := by
        exact zmod_two_eq_one_of_ne_zero hne
      apply mul_eq_zero_of_right
      refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
      simp only [P]
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_range.2 ha) ?_
      rw [map_add, map_one, h1]
      exact zmod_two_one_add_one

end Q.Helpers.LowRankBlock
end M11

section M12
namespace Q.Helpers.BlockRemoval
open PEqualNP.ProofComplexity

open MvPolynomial

theorem block_exists
    (H1 : ∀ (σ : Type) (F : Set (MvPolynomial σ (ZMod 2))) (d : ℕ) (p : MvPolynomial σ (ZMod 2)), (∀ v : σ, MvPolynomial.X v * MvPolynomial.X v + MvPolynomial.X v ∈ F) → p.totalDegree ≤ d → (∀ x : σ → ZMod 2, MvPolynomial.eval x p = 0) → PEqualNP.ProofComplexity.PCDerivable F d p)
    (H2 : ∀ (σ : Type) (s h k : ℕ) (g : Fin s → MvPolynomial σ (ZMod 2)), (∀ i, (g i).totalDegree ≤ 1) → 1 ≤ h → 1 ≤ k → Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range g)) ≤ h * (k + 1) → ∃ c : Fin h → Fin s → MvPolynomial σ (ZMod 2), (∀ u i, (c u i).totalDegree ≤ k) ∧ ∀ i : Fin s, (g i * ∏ u : Fin h, (1 + ∑ i' : Fin s, c u i' * g i')).totalDegree ≤ h * (k + 1) + 1 ∧ ∀ x : σ → ZMod 2, MvPolynomial.eval x (g i * ∏ u : Fin h, (1 + ∑ i' : Fin s, c u i' * g i')) = 0)
    {σ : Type} {s h k D : ℕ} (F : Set (MvPolynomial σ (ZMod 2)))
    (g : Fin s → MvPolynomial σ (ZMod 2)) (f : MvPolynomial σ (ZMod 2))
    (hBool : ∀ v : σ, MvPolynomial.X v * MvPolynomial.X v + MvPolynomial.X v ∈ F)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (hh : 1 ≤ h) (hk : 1 ≤ k) (hD : 2 * h + 1 ≤ D)
    (hf : f.totalDegree ≤ k)
    (hblock : h * (k + 1) < Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range g)) →
      (1 : MvPolynomial σ (ZMod 2)) ∈ Submodule.span (ZMod 2) (Set.range g) ∨
        ∃ a : Fin s → MvPolynomial σ (ZMod 2), (∀ i, (a i).totalDegree ≤ k - 1) ∧
          f = ∑ i, a i * g i) :
    ∃ c : Fin h → Fin s → MvPolynomial σ (ZMod 2), (∀ u i, (c u i).totalDegree ≤ k) ∧
      ∀ i, PCDerivable F (k * D + k)
        (f * (g i * ∏ u : Fin h, (1 + ∑ i' : Fin s, c u i' * g i'))) := by
  classical
  have hkD : k * (2 * h + 1) ≤ k * D := Nat.mul_le_mul_left _ hD
  let u0 : Fin h := ⟨0, by omega⟩
  by_cases hlow : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range g)) ≤ h * (k + 1)
  · obtain ⟨c, hc, hP⟩ := H2 σ s h k g hg hh hk hlow
    refine ⟨c, hc, fun i => H1 σ F _ _ hBool ?_ ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      have := (hP i).1
      have : h * (k + 1) + 1 ≤ k * D := by nlinarith
      omega
    · intro x
      rw [map_mul, (hP i).2 x, mul_zero]
  · rcases hblock (by omega) with hone | ⟨a, ha, hfa⟩
    · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hone
      refine ⟨fun u i => if u = u0 then C (l i) else 0, ?_, fun i => ?_⟩
      · intro u i
        dsimp only; split_ifs
        · rw [totalDegree_C]; omega
        · rw [totalDegree_zero]; omega
      · have hprod : ∏ u : Fin h, (1 + ∑ i' : Fin s,
            (fun u i => if u = u0 then C (l i) else 0) u i' * g i') = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ u0) ?_
          simp only [ite_true]
          have : ∑ i' : Fin s, C (l i') * g i' = 1 := by
            rw [← hl]
            exact Finset.sum_congr rfl fun i' _ => (smul_eq_C_mul _ _).symm
          rw [this]
          exact CharTwo.add_self_eq_zero 1
        rw [hprod, mul_zero, mul_zero]
        exact .zero
    · refine ⟨fun u i => if u = u0 then a i else 0, ?_, fun i => ?_⟩
      · intro u i
        dsimp only; split_ifs
        · exact (ha i).trans (Nat.sub_le _ _)
        · rw [totalDegree_zero]; omega
      · have hprod : ∏ u : Fin h, (1 + ∑ i' : Fin s,
            (fun u i => if u = u0 then a i else 0) u i' * g i') = 1 + f := by
          rw [Finset.prod_eq_single u0]
          · simp only [ite_true]
            rw [hfa]
          · intro u _ hu
            simp [hu]
          · intro hu
            exact absurd (Finset.mem_univ u0) hu
        rw [hprod]
        refine H1 σ F _ _ hBool ?_ ?_
        · have h1f : (1 + f).totalDegree ≤ k := by
            refine (totalDegree_add _ _).trans ?_
            rw [totalDegree_one]
            exact max_le (Nat.zero_le _) hf
          have h2 : (g i * (1 + f)).totalDegree ≤ 1 + k :=
            (totalDegree_mul _ _).trans (Nat.add_le_add (hg i) h1f)
          have h3 : (f * (g i * (1 + f))).totalDegree ≤ k + (1 + k) :=
            (totalDegree_mul _ _).trans (Nat.add_le_add hf h2)
          refine h3.trans ?_
          nlinarith
        · intro x
          simp only [map_mul, map_add, map_one]
          generalize eval x f = y
          generalize eval x (g i) = z
          revert y z
          decide

theorem of_lemmas : (∀ (σ : Type) (F : Set (MvPolynomial σ (ZMod 2))) (d : ℕ) (p : MvPolynomial σ (ZMod 2)), (∀ v : σ, MvPolynomial.X v * MvPolynomial.X v + MvPolynomial.X v ∈ F) → p.totalDegree ≤ d → (∀ x : σ → ZMod 2, MvPolynomial.eval x p = 0) → PEqualNP.ProofComplexity.PCDerivable F d p
) → (∀ (σ : Type) (s h k : ℕ) (g : Fin s → MvPolynomial σ (ZMod 2)), (∀ i, (g i).totalDegree ≤ 1) → 1 ≤ h → 1 ≤ k → Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range g)) ≤ h * (k + 1) → ∃ c : Fin h → Fin s → MvPolynomial σ (ZMod 2), (∀ u i, (c u i).totalDegree ≤ k) ∧ ∀ i : Fin s, (g i * ∏ u : Fin h, (1 + ∑ i' : Fin s, c u i' * g i')).totalDegree ≤ h * (k + 1) + 1 ∧ ∀ x : σ → ZMod 2, MvPolynomial.eval x (g i * ∏ u : Fin h, (1 + ∑ i' : Fin s, c u i' * g i')) = 0
) → ∀ (σ β : Type) (s h k D : ℕ) (F : Set (MvPolynomial σ (ZMod 2))) (g : β → Fin s → MvPolynomial σ (ZMod 2)) (f : MvPolynomial σ (ZMod 2)), (∀ v : σ, MvPolynomial.X v * MvPolynomial.X v + MvPolynomial.X v ∈ F) → (∀ b i, (g b i).totalDegree ≤ 1) → 1 ≤ h → 1 ≤ k → 2 * h + 1 ≤ D → f.totalDegree ≤ k → (∀ b : β, h * (k + 1) < Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (g b))) → (1 : MvPolynomial σ (ZMod 2)) ∈ Submodule.span (ZMod 2) (Set.range (g b)) ∨ ∃ a : Fin s → MvPolynomial σ (ZMod 2), (∀ i, (a i).totalDegree ≤ k - 1) ∧ f = ∑ i, a i * g b i) → PEqualNP.ProofComplexity.PCRefutable ((MvPolynomial.rename (Sum.inl : σ → σ ⊕ (β × Fin h × Fin s))) '' F ∪ {p | ∃ (b : β) (i : Fin s), p = MvPolynomial.rename Sum.inl (g b i) * ∏ u : Fin h, (1 + ∑ i' : Fin s, MvPolynomial.X (Sum.inr (b, u, i')) * MvPolynomial.rename Sum.inl (g b i'))} ∪ {p | ∃ t : β × Fin h × Fin s, p = MvPolynomial.X (Sum.inr t) * MvPolynomial.X (Sum.inr t) + MvPolynomial.X (Sum.inr t)}) D → PEqualNP.ProofComplexity.PCDerivable F (k * (D + 1)) f := by
  intro H1 H2 σ β s h k D F g f hBool hg hh hk hD hf hblock hRef
  classical
  have hex := fun b => block_exists H1 H2 F (g b) f hBool (hg b) hh hk hD hf (hblock b)
  choose c hc hcomp using hex
  let φ : σ ⊕ (β × Fin h × Fin s) → MvPolynomial σ (ZMod 2) :=
    Sum.elim X (fun t => c t.1 t.2.1 t.2.2)
  have hφ : ∀ j, (φ j).totalDegree ≤ k := by
    rintro (v | ⟨b, u, i⟩)
    · simp only [φ, Sum.elim_inl, totalDegree_X]; exact hk
    · exact hc b u i
  have hinl : ∀ q : MvPolynomial σ (ZMod 2), bind₁ φ (rename Sum.inl q) = q := by
    intro q
    rw [bind₁_rename]
    have : φ ∘ Sum.inl = X := rfl
    rw [this, bind₁_X_left]
    rfl
  have hkD : k * (2 * h + 1) ≤ k * D := Nat.mul_le_mul_left _ hD
  have hmain := pcDerivable_replay (G := F) (T := k) (s := k) φ hφ f hf ?_ hRef
  · rw [map_one, mul_one] at hmain
    have : k * (D + 1) = k * D + k := by ring
    rw [this]
    exact hmain
  intro a ha hdeg
  rcases ha with (⟨q, hq, rfl⟩ | ⟨b, i, rfl⟩) | ⟨t, rfl⟩
  · rw [hinl]
    have hq' : q.totalDegree ≤ k * D := by
      have := totalDegree_bind₁_le φ hφ (rename Sum.inl q)
      rw [hinl] at this
      exact this.trans (Nat.mul_le_mul_left _ hdeg)
    have := pcDerivable_mul_left (PCDerivable.ax (B := k * D) hq hq') f
    refine pcDerivable_mono this (max_le (by omega) (by omega)) subset_rfl
  · have himg : bind₁ φ (rename Sum.inl (g b i) * ∏ u : Fin h,
        (1 + ∑ i' : Fin s, X (Sum.inr (b, u, i')) * rename Sum.inl (g b i')))
        = g b i * ∏ u : Fin h, (1 + ∑ i' : Fin s, c b u i' * g b i') := by
      simp only [map_mul, map_prod, map_add, map_one, map_sum, hinl, bind₁_X_right]
      rfl
    rw [himg]
    exact hcomp b i
  · simp only [map_mul, map_add, bind₁_X_right]
    refine H1 σ F _ _ hBool ?_ ?_
    · have h1 := hφ (Sum.inr t)
      have h2 : (φ (Sum.inr t) * φ (Sum.inr t) + φ (Sum.inr t)).totalDegree ≤ k + k :=
        (totalDegree_add _ _).trans (max_le
          ((totalDegree_mul _ _).trans (Nat.add_le_add h1 h1)) (h1.trans (by omega)))
      have h3 : (f * (φ (Sum.inr t) * φ (Sum.inr t) + φ (Sum.inr t))).totalDegree
          ≤ k + (k + k) := (totalDegree_mul _ _).trans (Nat.add_le_add hf h2)
      refine h3.trans ?_
      nlinarith
    · intro x
      simp only [map_mul, map_add]
      generalize eval x f = y
      generalize eval x (φ (Sum.inr t)) = z
      revert y z
      decide

end Q.Helpers.BlockRemoval
end M12

section M13
namespace Q
open PEqualNP.ProofComplexity

theorem L038 : ∀ (σ β : Type) (s h k D : ℕ) (F : Set (MvPolynomial σ (ZMod 2))) (g : β → Fin s → MvPolynomial σ (ZMod 2)) (f : MvPolynomial σ (ZMod 2)), (∀ v : σ, MvPolynomial.X v * MvPolynomial.X v + MvPolynomial.X v ∈ F) → (∀ b i, (g b i).totalDegree ≤ 1) → 1 ≤ h → 1 ≤ k → 2 * h + 1 ≤ D → f.totalDegree ≤ k → (∀ b : β, h * (k + 1) < Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (g b))) → (1 : MvPolynomial σ (ZMod 2)) ∈ Submodule.span (ZMod 2) (Set.range (g b)) ∨ ∃ a : Fin s → MvPolynomial σ (ZMod 2), (∀ i, (a i).totalDegree ≤ k - 1) ∧ f = ∑ i, a i * g b i) → PEqualNP.ProofComplexity.PCRefutable ((MvPolynomial.rename (Sum.inl : σ → σ ⊕ (β × Fin h × Fin s))) '' F ∪ {p | ∃ (b : β) (i : Fin s), p = MvPolynomial.rename Sum.inl (g b i) * ∏ u : Fin h, (1 + ∑ i' : Fin s, MvPolynomial.X (Sum.inr (b, u, i')) * MvPolynomial.rename Sum.inl (g b i'))} ∪ {p | ∃ t : β × Fin h × Fin s, p = MvPolynomial.X (Sum.inr t) * MvPolynomial.X (Sum.inr t) + MvPolynomial.X (Sum.inr t)}) D → PEqualNP.ProofComplexity.PCDerivable F (k * (D + 1)) f :=
  Helpers.BlockRemoval.of_lemmas Helpers.BoolVanish.vanish_derivable Helpers.LowRankBlock.low_rank

end Q
end M13

section M14
namespace Q.Helpers
open PEqualNP.ProofComplexity

open MvPolynomial Module

theorem two_eq_zero_mvPolynomial {σ : Type} : (2 : MvPolynomial σ (ZMod 2)) = 0 := by
  calc (2 : MvPolynomial σ (ZMod 2)) = C (1 + 1) := by rw [C_add, C_1, one_add_one_eq_two]
    _ = 0 := by rw [show (1 + 1 : ZMod 2) = 0 from rfl, C_0]

theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

section Param

variable {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def affLin (σ : Type) [Fintype σ] :
    (Option σ → ZMod 2) →ₗ[ZMod 2] MvPolynomial σ (ZMod 2) :=
  Fintype.linearCombination (ZMod 2) (fun o : Option σ => o.elim 1 X)

omit [DecidableEq σ] in
theorem affLin_apply (c : Option σ → ZMod 2) :
    affLin σ c = C (c none) + ∑ x, C (c (some x)) * X x := by
  rw [affLin, Fintype.linearCombination_apply, Fintype.sum_option]
  simp [smul_eq_C_mul]

theorem exists_affLin_eq (p : MvPolynomial σ (ZMod 2)) (hp : p.totalDegree ≤ 1) :
    ∃ c, affLin σ c = p := by
  obtain ⟨a, ha, hdeg⟩ := exists_cofactors (fun _ : σ => (0 : MvPolynomial σ (ZMod 2)))
    (fun _ => by simp) p 1 hp
  have ha0 : ∀ x, a x = C ((a x).coeff 0) := fun x =>
    totalDegree_eq_zero_iff_eq_C.1 (by have := hdeg x; omega)
  have h0 : aeval (fun _ : σ => (0 : MvPolynomial σ (ZMod 2))) p = C (constantCoeff p) := by
    simpa using aeval_zero' (S₁ := MvPolynomial σ (ZMod 2)) p
  rw [h0] at ha
  refine ⟨fun o => o.elim (constantCoeff p) (fun x => (a x).coeff 0), ?_⟩
  rw [affLin_apply]
  calc C (constantCoeff p) + ∑ x, C ((a x).coeff 0) * X x
      = C (constantCoeff p) + ∑ x, a x * (X x - 0) := by
        congr 1
        exact Finset.sum_congr rfl fun x _ => by rw [sub_zero, ← ha0 x]
    _ = p := by rw [← ha]; ring

theorem exists_param {W : ℕ} (g : Fin W → MvPolynomial σ (ZMod 2))
    (hg : ∀ i, (g i).totalDegree ≤ 1)
    (h1 : (1 : MvPolynomial σ (ZMod 2)) ∉ Submodule.span (ZMod 2) (Set.range g)) :
    ∃ (d : ℕ) (φ : σ → MvPolynomial (Fin d) (ZMod 2)) (ι : Fin d → σ),
      d + finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range g)) ≤ Fintype.card σ ∧
      (∀ x, (φ x).totalDegree ≤ 1) ∧
      ∀ x, X x - rename ι (φ x) ∈ Submodule.span (ZMod 2) (Set.range g) := by
  classical
  set S := Submodule.span (ZMod 2) (Set.range g) with hS
  set S' := S.comap (affLin σ) with hS'
  let P : Finset σ → Prop := fun Fr => ∀ c ∈ S', (∀ x, x ∉ Fr → c (some x) = 0) → c = 0
  have hP0 : P ∅ := by
    intro c hc h0
    have hlin : affLin σ c = C (c none) := by
      rw [affLin_apply]
      simp [h0]
    rcases zmod2_cases (c none) with hn | hn
    · funext o
      cases o with
      | none => exact hn
      | some x => exact h0 x (Finset.notMem_empty x)
    · exfalso
      apply h1
      have : affLin σ c ∈ S := hc
      rwa [hlin, hn, C_1] at this
  obtain ⟨Fr, hFr, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, by simp [hP0]⟩
  have hPFr : P Fr := (Finset.mem_filter.1 hFr).2
  have hstep : ∀ x, ∃ c' : Option σ → ZMod 2,
      (∀ y, y ∉ Fr → c' (some y) = 0) ∧ X x - affLin σ c' ∈ S := by
    intro x
    by_cases hx : x ∈ Fr
    · refine ⟨Pi.single (some x) 1, fun y hy => ?_, ?_⟩
      · have hne : some y ≠ some x := fun h => hy (Option.some.inj h ▸ hx)
        exact Pi.single_eq_of_ne hne 1
      · have : affLin σ (Pi.single (some x) 1) = X x := by
          rw [affLin, Fintype.linearCombination_apply_single]
          simp
        rw [this, sub_self]
        exact S.zero_mem
    · have hnP : ¬ P (insert x Fr) := by
        intro hP
        have := hmax (insert x Fr) (by simp [hP])
        rw [Finset.card_insert_of_notMem hx] at this
        omega
      simp only [P] at hnP
      push Not at hnP
      obtain ⟨c, hcS, hc0, hcne⟩ := hnP
      have hcx : c (some x) = 1 := by
        rcases zmod2_cases (c (some x)) with h0 | h0
        · exfalso
          apply hcne
          refine hPFr c hcS fun y hy => ?_
          by_cases hyx : y = x
          · rw [hyx]; exact h0
          · exact hc0 y (by simp [hyx, hy])
        · exact h0
      refine ⟨Function.update c (some x) 0, fun y hy => ?_, ?_⟩
      · by_cases hyx : y = x
        · subst hyx; simp
        · have hne : some y ≠ some x := fun h => hyx (Option.some.inj h)
          rw [Function.update_of_ne hne]
          exact hc0 y (by simp [hyx, hy])
      · have hsum : c = Function.update c (some x) 0 + Pi.single (some x) 1 := by
          funext o
          by_cases ho : o = some x
          · subst ho; simp [hcx]
          · simp [Function.update_of_ne ho, Pi.single_eq_of_ne ho]
        have hX : affLin σ (Pi.single (some x) 1) = X x := by
          rw [affLin, Fintype.linearCombination_apply_single]
          simp
        have hlin : affLin σ c = affLin σ (Function.update c (some x) 0) + X x := by
          conv_lhs => rw [hsum]
          rw [map_add, hX]
        have hmem : affLin σ c ∈ S := hcS
        have h2 := two_eq_zero_mvPolynomial (σ := σ)
        have : X x - affLin σ (Function.update c (some x) 0) = affLin σ c := by
          rw [hlin]
          linear_combination (-(affLin σ (Function.update c (some x) 0))) * h2
        rw [this]
        exact hmem
  choose c' hc'0 hc'S using hstep
  let e : Fin Fr.card ≃ Fr := Fr.equivFin.symm
  refine ⟨Fr.card, fun x => C (c' x none) + ∑ t, C (c' x (some (e t).1)) * X t,
    fun t => (e t).1, ?_, fun x => ?_, fun x => ?_⟩
  · have hSle : S ≤ LinearMap.range (affLin σ) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_range.2 (exists_affLin_eq _ (hg i))
    have hmap : S'.map (affLin σ) = S := Submodule.map_comap_eq_of_le hSle
    have hr1 : finrank (ZMod 2) S ≤ finrank (ZMod 2) S' := by
      rw [← hmap]
      exact Submodule.finrank_map_le _ _
    let π : S' →ₗ[ZMod 2] ({x : σ // x ∉ Fr} → ZMod 2) :=
      LinearMap.pi fun x => (LinearMap.proj (some x.1)) ∘ₗ S'.subtype
    have hπ : Function.Injective π := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      apply Subtype.ext
      exact hPFr c.1 c.2 fun x hx => congrFun hc ⟨x, hx⟩
    have hr2 := LinearMap.finrank_le_finrank_of_injective hπ
    have hcard : Fintype.card {x : σ // x ∉ Fr} = Fintype.card σ - Fr.card := by
      simp [Fintype.card_subtype_compl]
    rw [Module.finrank_fintype_fun_eq_card, hcard] at hr2
    have := Finset.card_le_univ Fr
    omega
  · refine (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le fun t _ => ?_))
    refine (totalDegree_mul _ _).trans ?_
    simp
  · have hren : rename (fun t => (e t).1) (C (c' x none) + ∑ t, C (c' x (some (e t).1)) * X t)
        = affLin σ (c' x) := by
      rw [affLin_apply]
      simp only [map_add, map_sum, map_mul, rename_C, rename_X]
      congr 1
      calc ∑ t, C (c' x (some (e t).1)) * X (e t).1
          = ∑ y : Fr, C (c' x (some y.1)) * X y.1 :=
            Equiv.sum_comp e
              (fun y : Fr => C (c' x (some y.1)) * (X y.1 : MvPolynomial σ (ZMod 2)))
        _ = ∑ y ∈ Fr, C (c' x (some y)) * X y :=
            Finset.sum_coe_sort Fr
              (fun y => C (c' x (some y)) * (X y : MvPolynomial σ (ZMod 2)))
        _ = ∑ y, C (c' x (some y)) * X y :=
            Finset.sum_subset (Finset.subset_univ Fr)
              (fun y _ hy => by rw [hc'0 x y hy, C_0, zero_mul])
    rw [hren]
    exact hc'S x

end Param

theorem exists_weight {m l k M W : ℕ} (hl : 1 ≤ l) (hkm : k ≤ m)
    (hlog : (m : ℝ) * Real.log (4 * M) ≤ (k : ℝ) ^ 2)
    (g : Fin M → Fin W → MvPolynomial (Fin m × Fin l) (ZMod 2))
    (hg : ∀ j i, (g j i).totalDegree ≤ 1) :
    ∃ f : MvPolynomial (Fin m × Fin l) (ZMod 2), f ≠ 0 ∧ f ∈ rowLinear m l k ∧
      ∀ j, (1 : MvPolynomial (Fin m × Fin l) (ZMod 2))
          ∉ Submodule.span (ZMod 2) (Set.range (g j)) →
        3 * l * (k + 1) < finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (g j))) →
        ∃ a : Fin W → MvPolynomial (Fin m × Fin l) (ZMod 2),
          (∀ i, (a i).totalDegree ≤ k - 1) ∧ f = ∑ i, a i * g j i := by
  classical
  have hpar : ∀ j, (1 : MvPolynomial (Fin m × Fin l) (ZMod 2))
        ∉ Submodule.span (ZMod 2) (Set.range (g j)) →
      3 * l * (k + 1) < finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (g j))) →
      ∃ (d : ℕ) (φ : Fin m × Fin l → MvPolynomial (Fin d) (ZMod 2))
        (ι : Fin d → Fin m × Fin l), d + 3 * l * (k + 1) + 1 ≤ m * l ∧
        (∀ x, (φ x).totalDegree ≤ 1) ∧
        ∀ x, X x - rename ι (φ x) ∈ Submodule.span (ZMod 2) (Set.range (g j)) := by
    intro j h1 hr
    obtain ⟨d, φ, ι, hd, hφ, hmem⟩ := exists_param (g j) (hg j) h1
    refine ⟨d, φ, ι, ?_, hφ, hmem⟩
    simp only [Fintype.card_prod, Fintype.card_fin] at hd
    omega
  by_cases hsmall : 3 * l * (k + 1) + 1 ≤ m * l
  · have hall : ∀ j, ∃ (d : ℕ) (φ : Fin m × Fin l → MvPolynomial (Fin d) (ZMod 2))
        (ι : Fin d → Fin m × Fin l), d + 3 * l * (k + 1) + 1 ≤ m * l ∧
        (∀ x, (φ x).totalDegree ≤ 1) ∧
        ((1 : MvPolynomial (Fin m × Fin l) (ZMod 2))
            ∉ Submodule.span (ZMod 2) (Set.range (g j)) →
          3 * l * (k + 1) < finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (g j))) →
          ∀ x, X x - rename ι (φ x) ∈ Submodule.span (ZMod 2) (Set.range (g j))) := by
      intro j
      by_cases hj : (1 : MvPolynomial (Fin m × Fin l) (ZMod 2))
            ∉ Submodule.span (ZMod 2) (Set.range (g j)) ∧
          3 * l * (k + 1) < finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (g j)))
      · obtain ⟨d, φ, ι, hd, hφ, hmem⟩ := hpar j hj.1 hj.2
        exact ⟨d, φ, ι, hd, hφ, fun _ _ => hmem⟩
      · exact ⟨0, fun _ => 0, Fin.elim0, by omega, fun _ => by simp,
          fun h1 hr => absurd ⟨h1, hr⟩ hj⟩
    choose d φ ι hd hφ hmem using hall
    obtain ⟨f, hf, hf0, hcomb⟩ := exists_rowLinear_eq_sum_mul hl hkm hlog d hd φ hφ ι
    refine ⟨f, hf0, hf, fun j h1 hr => ?_⟩
    obtain ⟨a, ha, hdeg⟩ := hcomb j
    have hc : ∀ x, ∃ c : Fin W → ZMod 2,
        ∑ i, c i • g j i = X x - rename (ι j) (φ j x) := fun x =>
      (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 (hmem j h1 hr x)
    choose c hc using hc
    refine ⟨fun i => ∑ x, C (c x i) * a x, fun i => ?_, ?_⟩
    · refine totalDegree_finsetSum_le fun x _ => ?_
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact hdeg x
    · rw [ha]
      simp_rw [← hc, Finset.mul_sum, Finset.sum_mul, smul_eq_C_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  · refine ⟨1, one_ne_zero, ?_, fun j h1 hr => ?_⟩
    · intro u hu
      have hu' : u ∈ (1 : MvPolynomial (Fin m × Fin l) (ZMod 2)).support := hu
      have h1 : (1 : MvPolynomial (Fin m × Fin l) (ZMod 2)) = monomial 0 1 := rfl
      rw [h1, support_monomial] at hu'
      have : u = 0 := by simpa using hu'
      subst this
      exact ⟨by simp, fun i => by simp⟩
    · obtain ⟨d, φ, ι, hd, -, -⟩ := hpar j h1 hr
      omega

theorem chainD : ∀ (m l k D M W : ℕ) (g : Fin M → Fin W → MvPolynomial (Fin m × Fin l) (ZMod 2)), 0 < m → 1 ≤ l → 1 ≤ k → 1 ≤ M → k ≤ m → (m : ℝ) * Real.log (4 * (M : ℝ)) ≤ (k : ℝ) ^ 2 → 2 * (3 * l) + 1 ≤ D → (∀ (j : Fin M) (i : Fin W), (g j i).totalDegree ≤ 1) → PEqualNP.ProofComplexity.PCRefutable (PEqualNP.ProofComplexity.blockSystem (PEqualNP.ProofComplexity.bitPHPSystem m l) (3 * l) M W g) D → ∃ f : MvPolynomial (Fin m × Fin l) (ZMod 2), f ≠ 0 ∧ PEqualNP.ProofComplexity.IsRowLinear m l k f ∧ PEqualNP.ProofComplexity.PCDerivable (PEqualNP.ProofComplexity.bitPHPSystem m l) (k * (D + 1)) f := by
  intro m l k D M W g _hm hl hk _hM hkm hlog hD hg href
  classical
  obtain ⟨f, hf0, hfmem, hfw⟩ := exists_weight hl hkm hlog g hg
  refine ⟨f, hf0, fun u hu => hfmem (Finset.mem_coe.2 hu), ?_⟩
  refine L038 (Fin m × Fin l) (Fin M) W (3 * l) k D (bitPHPSystem m l) g f
    (fun v => Or.inl ⟨v, rfl⟩) hg (by omega) hk hD (totalDegree_le_of_mem_rowLinear hfmem)
    (fun b hb => ?_) ?_
  · by_cases h1 : (1 : MvPolynomial (Fin m × Fin l) (ZMod 2))
        ∈ Submodule.span (ZMod 2) (Set.range (g b))
    · exact Or.inl h1
    · exact Or.inr (hfw b h1 hb)
  · refine pcDerivable_mono href le_rfl ?_
    rintro p (⟨q, hq, rfl⟩ | ⟨r, rfl⟩ | ⟨j, i, rfl⟩)
    · exact Or.inl (Or.inl ⟨q, hq, rfl⟩)
    · exact Or.inr ⟨r, rfl⟩
    · exact Or.inl (Or.inr ⟨j, i, rfl⟩)

end Q.Helpers
end M14

section M15
namespace Q.Helpers
open PEqualNP.ProofComplexity

open MvPolynomial Module PEqualNP.ProofComplexity

section Axiom

variable {V : Type} [DecidableEq V] {h M W : ℕ} {e : Fin W → LinEq V}
  {cl : Fin M → LinClause V}

omit [DecidableEq V] in

theorem clausePoly_eq_prod (A : Clause V) :
    clausePoly A = ∏ l ∈ A, (1 + eqPoly ((({l.1} : Finset V), l.2) : LinEq V)) := by
  unfold clausePoly
  refine Finset.prod_congr rfl fun l _ => ?_
  rcases l with ⟨v, b⟩
  cases b
  · simp only [eqPoly, Finset.sum_singleton, Bool.false_eq_true, ite_false, C_1]
    linear_combination (-(1 : MvPolynomial V (ZMod 2))) * two_eq_zero_mvPolynomial (σ := V)
  · simp [eqPoly]

theorem block_ax_cnf {F : Set (Clause V)} {w : ℕ} (hw : ∀ A ∈ F, A.card ≤ w)
    (he : Function.Surjective e) (j : Fin M) {B : ℕ}
    (hB1 : 2 * h + w ≤ B) (hB2 : 2 * h + 1 ≤ B)
    (hax : cl j ∈ (fun A => linOfClause A) '' F) :
    PCDerivable (blockSystem (cnfSystem F) h M W (clauseInputs e cl)) B
      (blockProduct h M W (clauseInputs e cl) j) := by
  classical
  obtain ⟨A, hAF, hA⟩ := hax
  have hAw := hw A hAF
  have hdP := totalDegree_blockProduct_le (h := h) j (totalDegree_clauseInputs_le e cl j)
  set S := blockSystem (cnfSystem F) h M W (clauseInputs e cl) with hS
  set P := blockProduct h M W (clauseInputs e cl) j with hPdef
  let a : Literal V → MvPolynomial (BlockVar V h M W) (ZMod 2) :=
    fun l => rename Sum.inl (eqPoly ((({l.1} : Finset V), l.2) : LinEq V))
  have hda : ∀ l ∈ A, (a l).totalDegree ≤ 1 := fun l _ =>
    totalDegree_rename_inl_le _ (totalDegree_eqPoly_le _)
  have ha : ∀ l ∈ A, PCDerivable S B (a l * P) := by
    intro l hl
    refine block_companion (F := cnfSystem F) (h := h) he j ?_ (B := B) hB2
    rw [← hA]
    exact Finset.mem_image.2 ⟨l, hl, rfl⟩
  have h1 := pcDerivable_prod_absorb A a P hdP ha hda (by omega)
  have hprod : rename (Sum.inl : V → BlockVar V h M W) (clausePoly A)
      = ∏ l ∈ A, (1 + a l) := by
    rw [clausePoly_eq_prod, map_prod]
    exact Finset.prod_congr rfl fun l _ => by simp [a]
  have hdE : (∏ l ∈ A, (1 + a l)).totalDegree ≤ A.card := by
    have := totalDegree_prod_one_add_le A a hda
    omega
  have hE : PCDerivable S B (∏ l ∈ A, (1 + a l)) := by
    refine .ax (Or.inl ⟨clausePoly A, Or.inr ⟨A, hAF, rfl⟩, hprod.symm⟩) ?_
    omega
  have h2 := pcDerivable_mul_le hE P hdP hdE le_rfl (by omega)
  have h3 := h1.add h2
  have hEq : (∏ l ∈ A, (1 + a l)) * P + P + P * ∏ l ∈ A, (1 + a l) = P := by
    linear_combination char2_add_self ((∏ l ∈ A, (1 + a l)) * P)
  rw [hEq] at h3
  exact h3

end Axiom

theorem chainC_cnf {V : Type} [Fintype V] [DecidableEq V] (F : Set (Clause V))
    (π : List (LinClause V)) (w h : ℕ) (hh : 1 ≤ h) (hw : ∀ A ∈ F, A.card ≤ w)
    (href : IsLinRefutation F π) :
    ∃ (W : ℕ) (g : Fin π.length → Fin W → MvPolynomial V (ZMod 2)),
      (∀ (j : Fin π.length) (i : Fin W), (g j i).totalDegree ≤ 1) ∧
      PCRefutable (blockSystem (cnfSystem F) h π.length W g)
        (max (2 * h + w) (4 * h + 1)) := by
  obtain ⟨hder, hemp⟩ := href
  classical
  let e : Fin (Fintype.card (LinEq V)) → LinEq V := (Fintype.equivFin _).symm
  have he : Function.Surjective e := (Fintype.equivFin _).symm.surjective
  refine ⟨_, clauseInputs e π.get, totalDegree_clauseInputs_le e π.get, ?_⟩
  have hbool : ∀ v : V, X v * X v + X v ∈ cnfSystem F := fun v => Or.inl ⟨v, rfl⟩
  have inv : ∀ σ, IsLinDerivation ((fun C => linOfClause C) '' F) σ →
      (∀ C ∈ σ, C ∈ π) → ∀ C ∈ σ, ∀ j : Fin π.length, π.get j = C →
      PCDerivable (blockSystem (cnfSystem F) h π.length _ (clauseInputs e π.get))
        (max (2 * h + w) (4 * h + 1))
        (blockProduct h π.length _ (clauseInputs e π.get) j) := by
    intro σ hσ
    induction hσ with
    | nil =>
      intro _ C hC
      simp at hC
    | @ax σ A _ hA ih =>
      intro hsub C hC j hj
      rcases List.mem_cons.mp hC with rfl | hC'
      · exact block_ax_cnf hw he j (le_max_left _ _) (le_max_of_le_right (by omega))
          (by rw [hj]; exact hA)
      · exact ih (fun C hC => hsub C (List.mem_cons_of_mem _ hC)) C hC' j hj
    | @res σ C D R _ hC hD hres ih =>
      intro hsub C' hC' j hj
      have ih' := ih (fun C hC => hsub C (List.mem_cons_of_mem _ hC))
      rcases List.mem_cons.mp hC' with rfl | hC''
      · obtain ⟨jC, hjC⟩ := List.mem_iff_get.mp (hsub C (List.mem_cons_of_mem _ hC))
        obtain ⟨jD, hjD⟩ := List.mem_iff_get.mp (hsub D (List.mem_cons_of_mem _ hD))
        exact block_res he hbool jC jD j (le_max_right _ _) hh
          (by rw [hjC, hjD, hj]; exact hres) (ih' C hC jC hjC) (ih' D hD jD hjD)
      · exact ih' C' hC'' j hj
    | @weak σ C D _ hC himp ih =>
      intro hsub C' hC' j hj
      have ih' := ih (fun C hC => hsub C (List.mem_cons_of_mem _ hC))
      rcases List.mem_cons.mp hC' with rfl | hC''
      · obtain ⟨jC, hjC⟩ := List.mem_iff_get.mp (hsub C (List.mem_cons_of_mem _ hC))
        refine block_weak he jC j (le_max_right _ _) hh ?_ (ih' C hC jC hjC)
        intro q hq
        rw [hjC] at hq
        rw [hj]
        exact lin_altern q _ fun a ha => himp a ⟨q, hq, ha⟩
      · exact ih' C' hC'' j hj
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hemp
  have hfin := inv π hder (fun C hC => hC) ∅ hemp j hj
  have hone : blockProduct h π.length _ (clauseInputs e π.get) j = 1 := by
    have hj' : π[(j : ℕ)] = ∅ := hj
    simp [blockProduct, clauseInputs, hj']
  rw [hone] at hfin
  exact hfin

theorem exists_weight_general {σ : Type} [Fintype σ] [DecidableEq σ] {k r M W : ℕ}
    (U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    (hU : ∀ f ∈ U, f.totalDegree ≤ k)
    (g : Fin M → Fin W → MvPolynomial σ (ZMod 2))
    (hg : ∀ j i, (g j i).totalDegree ≤ 1)
    (hcount : M * (Fintype.card σ - (r + 1) + k).choose k < finrank (ZMod 2) U) :
    ∃ f ∈ U, f ≠ 0 ∧
      ∀ j, (1 : MvPolynomial σ (ZMod 2)) ∉ Submodule.span (ZMod 2) (Set.range (g j)) →
        r < finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (g j))) →
        ∃ a : Fin W → MvPolynomial σ (ZMod 2),
          (∀ i, (a i).totalDegree ≤ k - 1) ∧ f = ∑ i, a i * g j i := by
  classical
  have hall : ∀ j, ∃ (d : ℕ) (φ : σ → MvPolynomial (Fin d) (ZMod 2)) (ι : Fin d → σ),
      d ≤ Fintype.card σ - (r + 1) ∧ (∀ x, (φ x).totalDegree ≤ 1) ∧
      ((1 : MvPolynomial σ (ZMod 2)) ∉ Submodule.span (ZMod 2) (Set.range (g j)) →
        r < finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (g j))) →
        ∀ x, X x - rename ι (φ x) ∈ Submodule.span (ZMod 2) (Set.range (g j))) := by
    intro j
    by_cases hj : (1 : MvPolynomial σ (ZMod 2)) ∉ Submodule.span (ZMod 2) (Set.range (g j)) ∧
        r < finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (g j)))
    · obtain ⟨d, φ, ι, hd, hφ, hmem⟩ := exists_param (g j) (hg j) hj.1
      exact ⟨d, φ, ι, by omega, hφ, fun _ _ => hmem⟩
    · exact ⟨0, fun _ => 0, Fin.elim0, Nat.zero_le _, fun _ => by simp,
        fun h1 hr => absurd ⟨h1, hr⟩ hj⟩
  choose d φ ι hd hφ hmem using hall
  have hrange : ∀ j, finrank (ZMod 2)
      (LinearMap.range ((aeval (φ j)).toLinearMap ∘ₗ U.subtype))
      ≤ (Fintype.card σ - (r + 1) + k).choose k := by
    intro j
    refine le_trans (le_trans (Submodule.finrank_mono ?_)
      (finrank_restrictTotalDegree_le (ZMod 2) (d j) k))
      (Nat.choose_le_choose k (Nat.add_le_add_right (hd j) k))
    rintro _ ⟨f, rfl⟩
    rw [mem_restrictTotalDegree]
    exact (totalDegree_aeval_le (φ j) (hφ j) f.1).trans (hU f.1 f.2)
  obtain ⟨v, hv, hzero⟩ := exists_ne_zero_forall_eq_zero
    (fun j => (aeval (φ j)).toLinearMap ∘ₗ U.subtype)
    (fun _ => (Fintype.card σ - (r + 1) + k).choose k) hrange
    (by simpa using hcount)
  refine ⟨v.1, v.2, fun h0 => hv (Subtype.ext h0), fun j h1 hr => ?_⟩
  have hcomp : aeval (fun x => rename (ι j) (φ j x))
      = ((rename (ι j)).comp (aeval (φ j)) : MvPolynomial σ (ZMod 2) →ₐ[ZMod 2] _) := by
    apply algHom_ext
    intro x
    simp
  have hker : aeval (fun x => rename (ι j) (φ j x)) v.1 = 0 := by
    have hz : aeval (φ j) v.1 = 0 := hzero j
    rw [hcomp, AlgHom.comp_apply, hz, map_zero]
  obtain ⟨a, ha, hdeg⟩ := exists_cofactors (fun x => rename (ι j) (φ j x))
    (fun x => (totalDegree_rename_le _ _).trans (hφ j x)) v.1 k (hU v.1 v.2)
  rw [hker, sub_zero] at ha
  have hc : ∀ x, ∃ c : Fin W → ZMod 2,
      ∑ i, c i • g j i = X x - rename (ι j) (φ j x) := fun x =>
    (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 (hmem j h1 hr x)
  choose c hc using hc
  refine ⟨fun i => ∑ x, C (c x i) * a x, fun i => ?_, ?_⟩
  · refine totalDegree_finsetSum_le fun x _ => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact hdeg x
  · rw [ha]
    simp_rw [← hc, Finset.mul_sum, Finset.sum_mul, smul_eq_C_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

theorem generalCriterion : ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Set (PEqualNP.ProofComplexity.Clause V)) (π : List (PEqualNP.ProofComplexity.LinClause V)) (w h k : ℕ) (U : Submodule (ZMod 2) (MvPolynomial V (ZMod 2))), 1 ≤ h → 1 ≤ k → (∀ C ∈ F, C.card ≤ w) → PEqualNP.ProofComplexity.IsLinRefutation F π → (∀ f ∈ U, f.totalDegree ≤ k) → (∀ f ∈ U, f ≠ 0 → ¬ PEqualNP.ProofComplexity.PCDerivable (PEqualNP.ProofComplexity.cnfSystem F) (k * (max (2 * h + w) (4 * h + 1) + 1)) f) → Module.finrank (ZMod 2) U ≤ π.length * (Fintype.card V - (h * (k + 1) + 1) + k).choose k := by
  intro V _ _ F π w h k U hh hk hw href hU hnot
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨W, g, hg, hrefut⟩ := chainC_cnf F π w h hh hw href
  obtain ⟨f, hfU, hf0, hfw⟩ := exists_weight_general (r := h * (k + 1)) U hU g hg hlt
  refine hnot f hfU hf0 ?_
  refine L038 V (Fin π.length) W h k (max (2 * h + w) (4 * h + 1)) (cnfSystem F) g f
    (fun v => Or.inl ⟨v, rfl⟩) hg hh hk (le_max_of_le_right (by omega)) (hU f hfU)
    (fun b hb => ?_) ?_
  · by_cases h1 : (1 : MvPolynomial V (ZMod 2)) ∈ Submodule.span (ZMod 2) (Set.range (g b))
    · exact Or.inl h1
    · exact Or.inr (hfw b h1 hb)
  · refine pcDerivable_mono hrefut le_rfl ?_
    rintro p (⟨q, hq, rfl⟩ | ⟨r, rfl⟩ | ⟨j, i, rfl⟩)
    · exact Or.inl (Or.inl ⟨q, hq, rfl⟩)
    · exact Or.inr ⟨r, rfl⟩
    · exact Or.inl (Or.inr ⟨j, i, rfl⟩)

end Q.Helpers
end M15

section M16
namespace Q.DegSizePlan
open PEqualNP.ProofComplexity

open MvPolynomial Module PEqualNP.ProofComplexity Q.Helpers

section Abstract

variable {σ : Type}

def pcClosure (A : Set (MvPolynomial σ (ZMod 2))) (D : ℕ) :
    Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)) where
  carrier := {p | PCDerivable A D p}; add_mem' := fun hp hq => PCDerivable.add hp hq
  zero_mem' := PCDerivable.zero
  smul_mem' := by
    intro c p hp
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl
    · simpa using (PCDerivable.zero : PCDerivable A D 0)
    · simpa using hp

theorem mem_pcClosure {A : Set (MvPolynomial σ (ZMod 2))} {D : ℕ}
    {p : MvPolynomial σ (ZMod 2)} : p ∈ pcClosure A D ↔ PCDerivable A D p := Iff.rfl

structure DegClosed (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (D : ℕ) : Prop where
  two_le : 2 ≤ D
  mulX : ∀ (v : σ) (f : MvPolynomial σ (ZMod 2)), f ∈ C → f.totalDegree + 1 ≤ D → X v * f ∈ C
  bool : ∀ v : σ, X v * X v + X v ∈ C

theorem degClosed_pcClosure (A : Set (MvPolynomial σ (ZMod 2))) (D : ℕ) (hD : 2 ≤ D)
    (hA : ∀ v : σ, X v * X v + X v ∈ A) : DegClosed (pcClosure A D) D where
  two_le := hD
  mulX := fun v f hf hdeg => PCDerivable.mulX v hf
    ((totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega))
  bool := fun v => PCDerivable.ax (hA v) (by
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · rw [totalDegree_X]; omega
    · rw [totalDegree_X]; omega)

noncomputable abbrev polyLE (σ : Type) (k : ℕ) : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)) :=
  restrictTotalDegree σ (ZMod 2) k

noncomputable def errKer (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    (M : Set (MvPolynomial σ (ZMod 2))) (k : ℕ) : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)) :=
  polyLE σ k ⊓ ⨅ m ∈ M, C.comap (LinearMap.mulLeft (ZMod 2) m)

theorem mem_errKer {C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))}
    {M : Set (MvPolynomial σ (ZMod 2))} {k : ℕ} {f : MvPolynomial σ (ZMod 2)} :
    f ∈ errKer C M k ↔ f.totalDegree ≤ k ∧ ∀ m ∈ M, m * f ∈ C := by
  simp [errKer, polyLE, mem_restrictTotalDegree]

noncomputable def errRank (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    (M : Set (MvPolynomial σ (ZMod 2))) (k : ℕ) : ℕ :=
  finrank (ZMod 2) (polyLE σ k) - finrank (ZMod 2) (errKer C M k)

noncomputable def zMul (P : MvPolynomial σ (ZMod 2)) (G : Set (MvPolynomial σ (ZMod 2))) :
    Set (MvPolynomial σ (ZMod 2)) := (fun g => P * g) '' G

def numMono (n k : ℕ) : ℕ := ∑ j ∈ Finset.range (k + 1), n.choose j

noncomputable def hCodim (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (K : ℕ) : ℕ :=
  finrank (ZMod 2) (polyLE σ K) - finrank (ZMod 2) ↥(C ⊓ polyLE σ K)

noncomputable def eta (n K : ℕ) : ℝ := (numMono n (K - 1) : ℝ) / (2 * numMono n K)

example : Prop :=
  ∀ (σ : Type) (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (D : ℕ), DegClosed C D →
    ∀ f g : MvPolynomial σ (ZMod 2), f ∈ C → g.totalDegree + f.totalDegree ≤ D → g * f ∈ C

example : Prop :=
  ∀ (σ : Type) (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (D : ℕ), DegClosed C D →
    ∀ g : MvPolynomial σ (ZMod 2), g.totalDegree ≤ 1 → g * g + g ∈ C

example : Prop :=
  ∀ (σ : Type) [Fintype σ] (Z : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (K : ℕ),
    (∀ (v : σ) (f : MvPolynomial σ (ZMod 2)), f ∈ Z → f.totalDegree + 1 ≤ K → X v * f ∈ Z) →
    (∀ (v : σ) (u : σ →₀ ℕ), (u.sum fun _ e => e) + 2 ≤ K →
      (X v * X v + X v) * monomial u (1 : ZMod 2) ∈ Z) →
    ∀ k k' : ℕ, k ≤ k' → k' ≤ K →
      (finrank (ZMod 2) (polyLE σ k') - finrank (ZMod 2) ↥(Z ⊓ polyLE σ k')) *
          numMono (Fintype.card σ) k
        ≤ (finrank (ZMod 2) (polyLE σ k) - finrank (ZMod 2) ↥(Z ⊓ polyLE σ k)) *
          numMono (Fintype.card σ) k'

example : Prop :=
  ∀ (σ : Type) [Fintype σ] (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (D a K : ℕ)
    (P : MvPolynomial σ (ZMod 2)) (G : Set (MvPolynomial σ (ZMod 2))),
    DegClosed C D → P.totalDegree ≤ a → (∀ g ∈ G, g.totalDegree ≤ 1) → a + K + 1 ≤ D →
    ∀ k k' : ℕ, k ≤ k' → k' ≤ K →
      errRank C (zMul P G) k' * numMono (Fintype.card σ) k
        ≤ errRank C (zMul P G) k * numMono (Fintype.card σ) k'

example : Prop :=
  ∀ (ι r n : Type) [Fintype ι] [Fintype r] [Fintype n] [DecidableEq n]
    (E : Type) [Field E] [Algebra (ZMod 2) E] (lam : ι → E)
    (M : ι → Matrix r n (ZMod 2)),
    LinearIndependent (ZMod 2) lam →
    (∀ u : n → E, (∑ i, lam i • (M i).map (algebraMap (ZMod 2) E)).mulVec u = 0 →
      (∑ i, lam i ^ 2 • (M i).map (algebraMap (ZMod 2) E)).mulVec u = 0) →
    ∃ c : ι → ZMod 2,
      (Matrix.of fun (p : ι × r) (j : n) => M p.1 p.2 j).rank ≤ 2 * (∑ i, c i • M i).rank

example : Prop :=
  ∀ (σ : Type) [Fintype σ] (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (D b k : ℕ)
    (H : Set (MvPolynomial σ (ZMod 2))) (G : Finset (MvPolynomial σ (ZMod 2))),
    DegClosed C D → (∀ h ∈ H, h.totalDegree ≤ b) → (∀ g ∈ G, g.totalDegree ≤ 1) →
    b + k + 2 ≤ D →
    ∃ J : Finset (MvPolynomial σ (ZMod 2)), J ⊆ G ∧
      errRank C (Set.image2 (fun h g => h * g) H ↑G) k
        ≤ 2 * errRank C ((fun h => h * ∑ g ∈ J, g) '' H) k

example : Prop :=
  ∀ (σ : Type) [Fintype σ] (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (D a K : ℕ)
    (P : MvPolynomial σ (ZMod 2)) (G : Finset (MvPolynomial σ (ZMod 2))),
    DegClosed C D → P.totalDegree ≤ a → (∀ g ∈ G, g.totalDegree ≤ 1) → 1 ≤ K →
    a + K + 2 ≤ D →
    ∃ q ∈ Submodule.span (ZMod 2) (↑G : Set (MvPolynomial σ (ZMod 2))),
      2 * errRank C (zMul (P * (1 + q)) ↑G) K + errRank C (zMul P ↑G) (K - 1)
        ≤ 2 * errRank C (zMul P ↑G) K

example : Prop :=
  ∀ (σ : Type) [Fintype σ] (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (D K t : ℕ)
    (G : Finset (MvPolynomial σ (ZMod 2))),
    DegClosed C D → (∀ g ∈ G, g.totalDegree ≤ 1) → 1 ≤ K → K + t + 1 ≤ D →
    ∃ qs : Fin t → MvPolynomial σ (ZMod 2),
      (∀ j, qs j ∈ Submodule.span (ZMod 2) (↑G : Set (MvPolynomial σ (ZMod 2)))) ∧
      (errRank C (zMul (∏ j, (1 + qs j)) ↑G) K : ℝ)
        ≤ hCodim C K * (1 - eta (Fintype.card σ) K) ^ t

example : Prop :=
  ∀ (σ : Type) [Fintype σ] (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (D K t : ℕ)
    (ι : Type) (S : Finset ι) (G : ι → Finset (MvPolynomial σ (ZMod 2))),
    DegClosed C D → (1 : MvPolynomial σ (ZMod 2)) ∉ C →
    (∀ ν ∈ S, ∀ g ∈ G ν, g.totalDegree ≤ 1) → 1 ≤ K → K + t + 1 ≤ D →
    (S.card : ℝ) * (1 - eta (Fintype.card σ) K) ^ t < 1 →
    ∃ (f : MvPolynomial σ (ZMod 2)) (qs : ι → Fin t → MvPolynomial σ (ZMod 2)),
      f.totalDegree ≤ K ∧ f ∉ C ∧
      (∀ ν ∈ S, ∀ j, qs ν j ∈ Submodule.span (ZMod 2) (↑(G ν) : Set (MvPolynomial σ (ZMod 2)))) ∧
      ∀ ν ∈ S, ∀ g ∈ G ν, (∏ j, (1 + qs ν j)) * g * f ∈ C

end Abstract

example : Prop :=
  ∀ (σ : Type) (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (D K t r : ℕ)
    (G : Set (MvPolynomial σ (ZMod 2))) (qs : Fin t → MvPolynomial σ (ZMod 2))
    (f R : MvPolynomial σ (ZMod 2)),
    DegClosed C D → (∀ g ∈ G, g.totalDegree ≤ 1) →
    (∀ j, qs j ∈ Submodule.span (ZMod 2) G) → f.totalDegree ≤ K → R.totalDegree ≤ r →
    K + t + r ≤ D →
    (∏ j, (1 + qs j)) * f ∈ C → (∀ g ∈ G, g * R * f ∈ C) → R * f ∈ C

example : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Set (Clause V)) (π : List (LinClause V))
    (w D K t : ℕ) (f : MvPolynomial V (ZMod 2))
    (qs : LinClause V → Fin t → MvPolynomial V (ZMod 2)),
    (∀ A ∈ F, A.card ≤ w) → IsLinDerivation ((fun A => linOfClause A) '' F) π →
    K + max (2 * t + 2) (t + w) ≤ D → f.totalDegree ≤ K →
    (∀ L ∈ π, ∀ j, qs L j ∈ Submodule.span (ZMod 2) ((fun q => eqPoly q) '' (↑L : Set (LinEq V)))) →
    (∀ L ∈ π, ∀ q ∈ L, PCDerivable (cnfSystem F) D ((∏ j, (1 + qs L j)) * eqPoly q * f)) →
    ∀ L ∈ π, PCDerivable (cnfSystem F) D ((∏ j, (1 + qs L j)) * f)

example : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Set (Clause V)) (π : List (LinClause V))
    (w D K t : ℕ) (f : MvPolynomial V (ZMod 2))
    (qs : LinClause V → Fin t → MvPolynomial V (ZMod 2)),
    (∀ A ∈ F, A.card ≤ w) → IsLinRefutation F π →
    K + max (2 * t + 2) (t + w) ≤ D → f.totalDegree ≤ K →
    (∀ L ∈ π, ∀ j, qs L j ∈ Submodule.span (ZMod 2) ((fun q => eqPoly q) '' (↑L : Set (LinEq V)))) →
    (∀ L ∈ π, ∀ q ∈ L, PCDerivable (cnfSystem F) D ((∏ j, (1 + qs L j)) * eqPoly q * f)) →
    PCDerivable (cnfSystem F) D f

example : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Set (Clause V)) (π : List (LinClause V))
    (w D K t : ℕ),
    (∀ A ∈ F, A.card ≤ w) → IsLinRefutation F π → ¬ PCRefutable (cnfSystem F) D →
    1 ≤ K → K + max (2 * t + 2) (t + w) ≤ D →
    1 ≤ (π.length : ℝ) * (1 - eta (Fintype.card V) K) ^ t

example : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Set (Clause V)) (w D : ℕ),
    (∀ A ∈ F, A.card ≤ w) → ¬ Satisfiable F → w ≤ D → Fintype.card V ≤ D →
    PCRefutable (cnfSystem F) D

example : Prop :=
  ∀ n K : ℕ, 1 ≤ K → K ≤ n + 1 → (K : ℝ) / (2 * (n + 1)) ≤ eta n K

example : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Set (PEqualNP.ProofComplexity.Clause V)) (π : List (PEqualNP.ProofComplexity.LinClause V)) (w D : ℕ), (∀ C ∈ F, C.card ≤ w) → 32 * w ≤ D → 32 ≤ D → ¬ PEqualNP.ProofComplexity.PCRefutable (PEqualNP.ProofComplexity.cnfSystem F) D → PEqualNP.ProofComplexity.IsLinRefutation F π → Real.exp ((D : ℝ) ^ 2 / (1024 * (Fintype.card V : ℝ))) ≤ (π.length : ℝ)

example : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Set (PEqualNP.ProofComplexity.Clause V)) (π : List (PEqualNP.ProofComplexity.LinClause V)) (w D : ℕ), (∀ C ∈ F, C.card ≤ w) → 2 * w ≤ D → 32 ≤ D → ¬ PEqualNP.ProofComplexity.PCRefutable (PEqualNP.ProofComplexity.cnfSystem F) D → PEqualNP.ProofComplexity.IsLinRefutation F π → Real.exp ((D : ℝ) ^ 2 / (256 * (Fintype.card V : ℝ))) ≤ (π.length : ℝ)

end Q.DegSizePlan
end M16

section M17
namespace Q.DegSizeSim
open PEqualNP.ProofComplexity

open MvPolynomial PEqualNP.ProofComplexity Q.Helpers
  Q.DegSizePlan

section Abstract

variable {σ : Type} {C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))} {D : ℕ}

theorem monomial_mul_mem (hC : DegClosed C D) (a : σ →₀ ℕ) :
    ∀ {g : MvPolynomial σ (ZMod 2)}, g ∈ C → (a.sum fun _ e => e) + g.totalDegree ≤ D →
      monomial a 1 * g ∈ C := by
  induction a using Finsupp.induction_linear with
  | zero =>
    intro g hg _
    have : (monomial (0 : σ →₀ ℕ) (1 : ZMod 2)) = 1 := rfl
    rw [this, one_mul]
    exact hg
  | add a b iha ihb =>
    intro g hg hdeg
    have hsplit : monomial (a + b) (1 : ZMod 2) * g = monomial a 1 * (monomial b 1 * g) := by
      rw [← mul_assoc, monomial_mul_monomial, one_mul]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hdeg
    have hb : (monomial b (1 : ZMod 2) * g).totalDegree
        ≤ (b.sum fun _ e => e) + g.totalDegree :=
      (totalDegree_mul _ _).trans (Nat.add_le_add_right (totalDegree_monomial_le b 1) _)
    rw [hsplit]
    exact iha (ihb hg (by omega)) (by omega)
  | single j n =>
    induction n with
    | zero =>
      intro g hg _
      have : (monomial (Finsupp.single j 0) (1 : ZMod 2)) = 1 := by simp
      rw [this, one_mul]
      exact hg
    | succ n ih =>
      intro g hg hdeg
      have hsplit : monomial (Finsupp.single j (n + 1)) (1 : ZMod 2) * g
          = X j * (monomial (Finsupp.single j n) 1 * g) := by
        rw [← mul_assoc, X, monomial_mul_monomial, one_mul, ← Finsupp.single_add, add_comm 1 n]
      have hd1 : ((Finsupp.single j (n + 1)).sum fun _ e => e) = n + 1 :=
        Finsupp.sum_single_index rfl
      have hd2 : ((Finsupp.single j n).sum fun _ e => e) = n :=
        Finsupp.sum_single_index rfl
      rw [hd1] at hdeg
      have hlow : (monomial (Finsupp.single j n) (1 : ZMod 2) * g).totalDegree
          ≤ n + g.totalDegree :=
        (totalDegree_mul _ _).trans (Nat.add_le_add_right
          ((totalDegree_monomial_le _ 1).trans_eq hd2) _)
      rw [hsplit]
      exact hC.mulX j _ (ih hg (by omega)) (by omega)

theorem absorb_le (hC : DegClosed C D) (g : MvPolynomial σ (ZMod 2))
    {f : MvPolynomial σ (ZMod 2)} (hf : f ∈ C) {a b : ℕ} (hg : g.totalDegree ≤ a)
    (hfd : f.totalDegree ≤ b) (hB : a + b ≤ D) : g * f ∈ C := by
  have hq : g * f = ∑ u ∈ g.support, monomial u (g.coeff u) * f := by
    conv_lhs => rw [g.as_sum]
    rw [Finset.sum_mul]
  rw [hq]
  refine Submodule.sum_mem _ fun u hu => ?_
  have hc : g.coeff u = 1 := by
    have h0 : g.coeff u ≠ 0 := mem_support_iff.mp hu
    generalize g.coeff u = c at h0
    revert h0; revert c; decide
  rw [hc]
  have : (u.sum fun _ e => e) ≤ g.totalDegree := le_totalDegree hu
  exact monomial_mul_mem hC u hf (by omega)

theorem absorb : ∀ (σ : Type) (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (D : ℕ),
    DegClosed C D →
    ∀ f g : MvPolynomial σ (ZMod 2), f ∈ C → g.totalDegree + f.totalDegree ≤ D → g * f ∈ C :=
  fun _ _ _ hC _ g hf hdeg => absorb_le hC g hf le_rfl le_rfl hdeg

theorem idem_sum {ι : Type} (s : Finset ι) (h : ι → MvPolynomial σ (ZMod 2))
    (hh : ∀ i ∈ s, h i * h i + h i ∈ C) :
    (∑ i ∈ s, h i) * (∑ i ∈ s, h i) + ∑ i ∈ s, h i ∈ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have e : (h i + ∑ x ∈ s, h x) * (h i + ∑ x ∈ s, h x) + (h i + ∑ x ∈ s, h x)
        = (h i * h i + h i) + ((∑ x ∈ s, h x) * (∑ x ∈ s, h x) + ∑ x ∈ s, h x) := by
      linear_combination char2_add_self (h i * ∑ x ∈ s, h x)
    rw [e]
    exact C.add_mem (hh i (Finset.mem_insert_self i s))
      (ih fun k hk => hh k (Finset.mem_insert_of_mem hk))

theorem exponent_le_one (u : σ →₀ ℕ) (hu : (u.sum fun _ e => e) ≤ 1) :
    u = 0 ∨ ∃ v, u = Finsupp.single v 1 := by
  classical
  by_cases h0 : u = 0
  · exact Or.inl h0
  right
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr h0
  refine ⟨v, ?_⟩
  have hsum : u v + ∑ x ∈ u.support.erase v, u x ≤ 1 := by
    rw [Finset.add_sum_erase _ _ hv]
    exact hu
  have hv1 : u v ≠ 0 := Finsupp.mem_support_iff.mp hv
  have hrest : ∑ x ∈ u.support.erase v, u x = 0 := by omega
  ext x
  by_cases hx : x = v
  · subst hx
    rw [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_eq_of_ne hx]
    by_contra hne
    have hmem : x ∈ u.support.erase v :=
      Finset.mem_erase.mpr ⟨hx, Finsupp.mem_support_iff.mpr hne⟩
    exact hne ((Finset.sum_eq_zero_iff.mp hrest) x hmem)

theorem affine_idem' (hC : DegClosed C D) {g : MvPolynomial σ (ZMod 2)}
    (hg : g.totalDegree ≤ 1) : g * g + g ∈ C := by
  have hsum : g = ∑ u ∈ g.support, monomial u (g.coeff u) := g.as_sum
  have key := idem_sum (C := C) g.support (fun u => monomial u (g.coeff u)) (fun u hu => by
    have hc : g.coeff u = 1 := by
      have h0 : g.coeff u ≠ 0 := mem_support_iff.mp hu
      generalize g.coeff u = c at h0
      revert h0; revert c; decide
    rw [hc]
    have hdu : (u.sum fun _ e => e) ≤ 1 := (le_totalDegree hu).trans hg
    rcases exponent_le_one u hdu with rfl | ⟨v, rfl⟩
    · have h1 : (monomial (0 : σ →₀ ℕ) (1 : ZMod 2)) = 1 := rfl
      rw [h1, one_mul, char2_add_self]
      exact C.zero_mem
    · exact hC.bool v)
  rw [← hsum] at key
  exact key

theorem affine_idem : ∀ (σ : Type) (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (D : ℕ),
    DegClosed C D →
    ∀ g : MvPolynomial σ (ZMod 2), g.totalDegree ≤ 1 → g * g + g ∈ C :=
  fun _ _ _ hC _ hg => affine_idem' hC hg

theorem totalDegree_one_add_le {p : MvPolynomial σ (ZMod 2)} (h : p.totalDegree ≤ 1) :
    (1 + p).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans ?_
  rw [totalDegree_one]
  exact max_le (Nat.zero_le _) h

theorem totalDegree_prod_le {ι : Type} (s : Finset ι) (a : ι → MvPolynomial σ (ZMod 2))
    (ha : ∀ u ∈ s, (a u).totalDegree ≤ 1) : (∏ u ∈ s, (1 + a u)).totalDegree ≤ s.card := by
  have := Helpers.totalDegree_prod_one_add_le s a (e := 1) ha
  omega

theorem prod_absorb (hC : DegClosed C D) {ι : Type} (s : Finset ι)
    (a : ι → MvPolynomial σ (ZMod 2)) (Q : MvPolynomial σ (ZMod 2)) {dQ : ℕ}
    (hdQ : Q.totalDegree ≤ dQ) (ha : ∀ u ∈ s, a u * Q ∈ C)
    (hdeg : ∀ u ∈ s, (a u).totalDegree ≤ 1) (hB : s.card + dQ ≤ D) :
    (∏ u ∈ s, (1 + a u)) * Q + Q ∈ C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, one_mul, char2_add_self]
    exact C.zero_mem
  | insert u s hu ih =>
    rw [Finset.card_insert_of_notMem hu] at hB
    have hdeg' : ∀ v ∈ s, (a v).totalDegree ≤ 1 := fun v hv =>
      hdeg v (Finset.mem_insert_of_mem hv)
    have ih' := ih (fun v hv => ha v (Finset.mem_insert_of_mem hv)) hdeg' (by omega)
    have hd : ((∏ v ∈ s, (1 + a v)) * Q + Q).totalDegree ≤ s.card + dQ := by
      refine (totalDegree_add _ _).trans (max_le ?_ (by omega))
      exact totalDegree_mul_le' (totalDegree_prod_le s a hdeg') hdQ
    have h1 : (1 + a u).totalDegree ≤ 1 :=
      totalDegree_one_add_le (hdeg u (Finset.mem_insert_self u s))
    have h2 := absorb_le hC (1 + a u) ih' h1 hd (by omega)
    have h3 := C.add_mem h2 (ha u (Finset.mem_insert_self u s))
    have e : (∏ v ∈ insert u s, (1 + a v)) * Q + Q
        = (1 + a u) * ((∏ v ∈ s, (1 + a v)) * Q + Q) + a u * Q := by
      rw [Finset.prod_insert hu]
      linear_combination (-1 : MvPolynomial σ (ZMod 2)) * char2_add_self (a u * Q)
    rw [e]
    exact h3

theorem totalDegree_span_le {G : Set (MvPolynomial σ (ZMod 2))}
    (hG : ∀ g ∈ G, g.totalDegree ≤ 1) {q : MvPolynomial σ (ZMod 2)}
    (hq : q ∈ Submodule.span (ZMod 2) G) : q.totalDegree ≤ 1 := by
  induction hq using Submodule.span_induction with
  | mem g hg => exact hG g hg
  | zero => simp
  | add x y _ _ hx hy => exact (totalDegree_add _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    rcases zmod2_cases c with rfl | rfl
    · simp
    · simpa using hx

theorem totalDegree_appr_le {t : ℕ} (qs : Fin t → MvPolynomial σ (ZMod 2))
    (h : ∀ j, (qs j).totalDegree ≤ 1) : (∏ j, (1 + qs j)).totalDegree ≤ t := by
  have := totalDegree_prod_le Finset.univ qs (fun j _ => h j)
  simpa using this

theorem transfer' (hC : DegClosed C D) {K t r : ℕ} {G : Set (MvPolynomial σ (ZMod 2))}
    (qs : Fin t → MvPolynomial σ (ZMod 2)) {f R : MvPolynomial σ (ZMod 2)}
    (hG : ∀ g ∈ G, g.totalDegree ≤ 1) (hqs : ∀ j, qs j ∈ Submodule.span (ZMod 2) G)
    (hf : f.totalDegree ≤ K) (hR : R.totalDegree ≤ r) (hB : K + t + r ≤ D)
    (hP : (∏ j, (1 + qs j)) * f ∈ C) (hg : ∀ g ∈ G, g * R * f ∈ C) : R * f ∈ C := by
  have hQ : (R * f).totalDegree ≤ r + K := totalDegree_mul_le' hR hf
  have hspan : ∀ q ∈ Submodule.span (ZMod 2) G, q * (R * f) ∈ C := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem g hg' =>
      rw [← mul_assoc]
      exact hg g hg'
    | zero => simp
    | add x y _ _ hx hy =>
      rw [add_mul]
      exact C.add_mem hx hy
    | smul c x _ hx =>
      rcases zmod2_cases c with rfl | rfl
      · simp
      · simpa using hx
  have hdq : ∀ j, (qs j).totalDegree ≤ 1 := fun j => totalDegree_span_le hG (hqs j)
  have h1 := prod_absorb hC Finset.univ qs (R * f) hQ (fun u _ => hspan _ (hqs u))
    (fun u _ => hdq u) (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
  have hPd : ((∏ j, (1 + qs j)) * f).totalDegree ≤ t + K :=
    totalDegree_mul_le' (totalDegree_appr_le qs hdq) hf
  have h2 := absorb_le hC R hP hR hPd (by omega)
  have h3 := C.add_mem h1 h2
  have e : (∏ j, (1 + qs j)) * (R * f) + R * f + R * ((∏ j, (1 + qs j)) * f) = R * f := by
    linear_combination char2_add_self ((∏ j, (1 + qs j)) * (R * f))
  rwa [e] at h3

theorem transfer : ∀ (σ : Type) (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (D K t r : ℕ)
    (G : Set (MvPolynomial σ (ZMod 2))) (qs : Fin t → MvPolynomial σ (ZMod 2))
    (f R : MvPolynomial σ (ZMod 2)),
    DegClosed C D → (∀ g ∈ G, g.totalDegree ≤ 1) →
    (∀ j, qs j ∈ Submodule.span (ZMod 2) G) → f.totalDegree ≤ K → R.totalDegree ≤ r →
    K + t + r ≤ D →
    (∏ j, (1 + qs j)) * f ∈ C → (∀ g ∈ G, g * R * f ∈ C) → R * f ∈ C :=
  fun _ _ _ _ _ _ _ qs _ _ hC hG hqs hf hR hB hP hg => transfer' hC qs hG hqs hf hR hB hP hg

end Abstract

section Lines

variable {V : Type} [Fintype V] [DecidableEq V]
  {C : Submodule (ZMod 2) (MvPolynomial V (ZMod 2))} {D K t : ℕ}
  {f : MvPolynomial V (ZMod 2)}

omit [Fintype V] [DecidableEq V] in
theorem totalDegree_eqImage_le (L : LinClause V) :
    ∀ g ∈ (fun q => eqPoly q) '' (↑L : Set (LinEq V)), g.totalDegree ≤ 1 := by
  rintro _ ⟨q, _, rfl⟩
  exact totalDegree_eqPoly_le q

omit [Fintype V] [DecidableEq V] in
theorem totalDegree_clausePoly_le (A : Clause V) : (clausePoly A).totalDegree ≤ A.card := by
  rw [clausePoly_eq_prod]
  exact totalDegree_prod_le A _ fun l _ => totalDegree_eqPoly_le _

omit [Fintype V] in

theorem step_ax (hC : DegClosed C D) (A : Clause V) {w : ℕ} (hA : clausePoly A ∈ C)
    (hw : A.card ≤ w) (qs : Fin t → MvPolynomial V (ZMod 2))
    (hqs : ∀ j, qs j ∈ Submodule.span (ZMod 2)
      ((fun q => eqPoly q) '' (↑(linOfClause A) : Set (LinEq V))))
    (hf : f.totalDegree ≤ K) (hB : K + t + w ≤ D)
    (hH : ∀ q ∈ linOfClause A, (∏ j, (1 + qs j)) * eqPoly q * f ∈ C) :
    (∏ j, (1 + qs j)) * f ∈ C := by
  have hdq : ∀ j, (qs j).totalDegree ≤ 1 := fun j =>
    totalDegree_span_le (totalDegree_eqImage_le _) (hqs j)
  have hQ : ((∏ j, (1 + qs j)) * f).totalDegree ≤ t + K :=
    totalDegree_mul_le' (totalDegree_appr_le qs hdq) hf
  have h1 := prod_absorb hC A
    (fun l : Literal V => eqPoly ((({l.1} : Finset V), l.2) : LinEq V))
    ((∏ j, (1 + qs j)) * f) hQ
    (fun l hl => by
      have := hH _ (Finset.mem_image.2 ⟨l, hl, rfl⟩)
      have e : eqPoly ((({l.1} : Finset V), l.2) : LinEq V) * ((∏ j, (1 + qs j)) * f)
          = (∏ j, (1 + qs j)) * eqPoly ((({l.1} : Finset V), l.2) : LinEq V) * f := by ring
      rw [e]
      exact this)
    (fun l _ => totalDegree_eqPoly_le _) (by omega)
  rw [← clausePoly_eq_prod] at h1
  have h2 := absorb_le hC ((∏ j, (1 + qs j)) * f) hA hQ (totalDegree_clausePoly_le A)
    (by omega)
  have h3 := C.add_mem h1 h2
  have e : clausePoly A * ((∏ j, (1 + qs j)) * f) + (∏ j, (1 + qs j)) * f
      + (∏ j, (1 + qs j)) * f * clausePoly A = (∏ j, (1 + qs j)) * f := by
    linear_combination char2_add_self (clausePoly A * ((∏ j, (1 + qs j)) * f))
  rwa [e] at h3

theorem step_weak (hC : DegClosed C D) (L M : LinClause V)
    (qL qM : Fin t → MvPolynomial V (ZMod 2))
    (hqL : ∀ j, qL j ∈ Submodule.span (ZMod 2) ((fun q => eqPoly q) '' (↑L : Set (LinEq V))))
    (hqM : ∀ j, qM j ∈ Submodule.span (ZMod 2) ((fun q => eqPoly q) '' (↑M : Set (LinEq V))))
    (hf : f.totalDegree ≤ K) (hB1 : K + 2 * t ≤ D) (hB2 : K + t + 1 ≤ D)
    (himp : ∀ a : V → Bool, LinClauseSat a L → LinClauseSat a M)
    (hPL : (∏ j, (1 + qL j)) * f ∈ C)
    (hHM : ∀ q ∈ M, (∏ j, (1 + qM j)) * eqPoly q * f ∈ C) :
    (∏ j, (1 + qM j)) * f ∈ C := by
  have hdM : (∏ j, (1 + qM j)).totalDegree ≤ t :=
    totalDegree_appr_le qM fun j => totalDegree_span_le (totalDegree_eqImage_le _) (hqM j)
  refine transfer' hC qL (totalDegree_eqImage_le L) hqL hf hdM (by omega) hPL ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨J, hJ, hcase⟩ := lin_altern q M fun a ha => himp a ⟨q, hq, ha⟩
  have hsum : (∑ d ∈ J, eqPoly d) * (∏ j, (1 + qM j)) * f ∈ C := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Submodule.sum_mem _ fun d hd => ?_
    have e : eqPoly d * (∏ j, (1 + qM j)) * f = (∏ j, (1 + qM j)) * eqPoly d * f := by ring
    rw [e]
    exact hHM d (hJ hd)
  rcases hcase with h1 | h2
  · rw [h1, one_mul] at hsum
    have := absorb_le hC (eqPoly q) hsum (totalDegree_eqPoly_le q)
      (totalDegree_mul_le' hdM hf) (by omega)
    rw [mul_assoc]
    exact this
  · rw [h2] at hsum
    exact hsum

omit [Fintype V] in

theorem step_half (hC : DegClosed C D) (L M : LinClause V) (q0 : LinEq V)
    (e' : MvPolynomial V (ZMod 2)) (qL qM : Fin t → MvPolynomial V (ZMod 2))
    (hqL : ∀ j, qL j ∈ Submodule.span (ZMod 2) ((fun q => eqPoly q) '' (↑L : Set (LinEq V))))
    (hqM : ∀ j, qM j ∈ Submodule.span (ZMod 2) ((fun q => eqPoly q) '' (↑M : Set (LinEq V))))
    (hf : f.totalDegree ≤ K) (hB : K + 2 * t + 2 ≤ D) (he' : e'.totalDegree ≤ 1)
    (hbad : eqPoly q0 * e' * ((∏ j, (1 + qM j)) * f) ∈ C)
    (hsub : ∀ q ∈ L, q ≠ q0 → q ∈ M)
    (hPL : (∏ j, (1 + qL j)) * f ∈ C)
    (hHM : ∀ q ∈ M, (∏ j, (1 + qM j)) * eqPoly q * f ∈ C) :
    e' * (∏ j, (1 + qM j)) * f ∈ C := by
  have hdM : (∏ j, (1 + qM j)).totalDegree ≤ t :=
    totalDegree_appr_le qM fun j => totalDegree_span_le (totalDegree_eqImage_le _) (hqM j)
  have hdR : (e' * ∏ j, (1 + qM j)).totalDegree ≤ 1 + t := totalDegree_mul_le' he' hdM
  refine transfer' hC qL (totalDegree_eqImage_le L) hqL hf hdR (by omega) hPL ?_
  rintro _ ⟨q, hq, rfl⟩
  by_cases hq0 : q = q0
  · subst hq0
    have e : eqPoly q * (e' * ∏ j, (1 + qM j)) * f
        = eqPoly q * e' * ((∏ j, (1 + qM j)) * f) := by ring
    rw [e]
    exact hbad
  · have hmem := hHM q (hsub q hq hq0)
    have hd : ((∏ j, (1 + qM j)) * eqPoly q * f).totalDegree ≤ t + 1 + K :=
      totalDegree_mul_le' (totalDegree_mul_le' hdM (totalDegree_eqPoly_le q)) hf
    have := absorb_le hC e' hmem he' hd (by omega)
    have e : eqPoly q * (e' * ∏ j, (1 + qM j)) * f
        = e' * ((∏ j, (1 + qM j)) * eqPoly q * f) := by ring
    rw [e]
    exact this

omit [Fintype V] in

theorem step_res (hC : DegClosed C D) (L1 L2 M : LinClause V)
    (q1 q2 qM : Fin t → MvPolynomial V (ZMod 2))
    (hq1 : ∀ j, q1 j ∈ Submodule.span (ZMod 2) ((fun q => eqPoly q) '' (↑L1 : Set (LinEq V))))
    (hq2 : ∀ j, q2 j ∈ Submodule.span (ZMod 2) ((fun q => eqPoly q) '' (↑L2 : Set (LinEq V))))
    (hqM : ∀ j, qM j ∈ Submodule.span (ZMod 2) ((fun q => eqPoly q) '' (↑M : Set (LinEq V))))
    (hf : f.totalDegree ≤ K) (hB : K + 2 * t + 2 ≤ D)
    (hres : IsLinResolvent L1 L2 M)
    (hP1 : (∏ j, (1 + q1 j)) * f ∈ C) (hP2 : (∏ j, (1 + q2 j)) * f ∈ C)
    (hHM : ∀ q ∈ M, (∏ j, (1 + qM j)) * eqPoly q * f ∈ C) :
    (∏ j, (1 + qM j)) * f ∈ C := by
  obtain ⟨g, hg1, hg2, rfl⟩ := hres
  have hdM : (∏ j, (1 + qM j)).totalDegree ≤ t :=
    totalDegree_appr_le qM fun j => totalDegree_span_le (totalDegree_eqImage_le _) (hqM j)
  have hQ : ((∏ j, (1 + qM j)) * f).totalDegree ≤ t + K := totalDegree_mul_le' hdM hf
  have he : eqPoly ((g, false) : LinEq V) = eqPoly ((g, true) : LinEq V) + 1 := by
    simp [eqPoly]
  have hd1 : (eqPoly ((g, true) : LinEq V)).totalDegree ≤ 1 := totalDegree_eqPoly_le _
  have hd0 : (eqPoly ((g, false) : LinEq V)).totalDegree ≤ 1 := totalDegree_eqPoly_le _
  have hidem := affine_idem' hC hd1
  have hdi : (eqPoly ((g, true) : LinEq V) * eqPoly ((g, true) : LinEq V)
      + eqPoly ((g, true) : LinEq V)).totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans (max_le (totalDegree_mul_le' hd1 hd1) (by omega))
  have hbad := absorb_le hC ((∏ j, (1 + qM j)) * f) hidem hQ hdi (by omega)
  have hA := step_half hC L1 _ (g, false) (eqPoly ((g, true) : LinEq V)) q1 qM hq1 hqM hf hB
    hd1
    (by
      have e : eqPoly ((g, false) : LinEq V) * eqPoly ((g, true) : LinEq V)
            * ((∏ j, (1 + qM j)) * f)
          = (∏ j, (1 + qM j)) * f * (eqPoly ((g, true) : LinEq V) * eqPoly ((g, true) : LinEq V)
            + eqPoly ((g, true) : LinEq V)) := by
        rw [he]; ring
      rw [e]
      exact hbad)
    (fun q hq hne => Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hq⟩)) hP1 hHM
  have hB' := step_half hC L2 _ (g, true) (eqPoly ((g, false) : LinEq V)) q2 qM hq2 hqM hf hB
    hd0
    (by
      have e : eqPoly ((g, true) : LinEq V) * eqPoly ((g, false) : LinEq V)
            * ((∏ j, (1 + qM j)) * f)
          = (∏ j, (1 + qM j)) * f * (eqPoly ((g, true) : LinEq V) * eqPoly ((g, true) : LinEq V)
            + eqPoly ((g, true) : LinEq V)) := by
        rw [he]; ring
      rw [e]
      exact hbad)
    (fun q hq hne => Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hq⟩)) hP2 hHM
  have h3 := C.add_mem hA hB'
  have e : eqPoly ((g, true) : LinEq V) * (∏ j, (1 + qM j)) * f
      + eqPoly ((g, false) : LinEq V) * (∏ j, (1 + qM j)) * f = (∏ j, (1 + qM j)) * f := by
    rw [he]
    linear_combination char2_add_self (eqPoly ((g, true) : LinEq V) * (∏ j, (1 + qM j)) * f)
  rwa [e] at h3

end Lines

theorem simulation : ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Set (Clause V))
    (π : List (LinClause V))
    (w D K t : ℕ) (f : MvPolynomial V (ZMod 2))
    (qs : LinClause V → Fin t → MvPolynomial V (ZMod 2)),
    (∀ A ∈ F, A.card ≤ w) → IsLinDerivation ((fun A => linOfClause A) '' F) π →
    K + max (2 * t + 2) (t + w) ≤ D → f.totalDegree ≤ K →
    (∀ L ∈ π, ∀ j, qs L j ∈ Submodule.span (ZMod 2) ((fun q => eqPoly q) '' (↑L : Set (LinEq V)))) →
    (∀ L ∈ π, ∀ q ∈ L, PCDerivable (cnfSystem F) D ((∏ j, (1 + qs L j)) * eqPoly q * f)) →
    ∀ L ∈ π, PCDerivable (cnfSystem F) D ((∏ j, (1 + qs L j)) * f) := by
  intro V _ _ F π w D K t f qs hw hder hB hf
  have hB1 : K + (2 * t + 2) ≤ D := (Nat.add_le_add_left (le_max_left _ _) K).trans hB
  have hB2 : K + (t + w) ≤ D := (Nat.add_le_add_left (le_max_right _ _) K).trans hB
  have hC : DegClosed (pcClosure (cnfSystem F) D) D :=
    degClosed_pcClosure _ _ (by omega) fun v => Or.inl ⟨v, rfl⟩
  have key : ∀ ρ : List (LinClause V), IsLinDerivation ((fun A => linOfClause A) '' F) ρ →
      (∀ L ∈ ρ, ∀ j, qs L j ∈ Submodule.span (ZMod 2)
        ((fun q => eqPoly q) '' (↑L : Set (LinEq V)))) →
      (∀ L ∈ ρ, ∀ q ∈ L, (∏ j, (1 + qs L j)) * eqPoly q * f ∈ pcClosure (cnfSystem F) D) →
      ∀ L ∈ ρ, (∏ j, (1 + qs L j)) * f ∈ pcClosure (cnfSystem F) D := by
    intro ρ hρ
    induction hρ with
    | nil =>
      intro _ _ L hL
      simp at hL
    | @ax ρ L0 _ hL0 ih =>
      intro hs hH L hL
      have ih' := ih (fun L hL => hs L (List.mem_cons_of_mem _ hL))
        (fun L hL => hH L (List.mem_cons_of_mem _ hL))
      rcases List.mem_cons.mp hL with hL' | hL'
      · subst hL'
        obtain ⟨A, hAF, hA⟩ := hL0
        subst hA
        have hAw := hw A hAF
        have hmem : clausePoly A ∈ pcClosure (cnfSystem F) D :=
          PCDerivable.ax (Or.inr ⟨A, hAF, rfl⟩)
            ((totalDegree_clausePoly_le A).trans (by omega))
        exact step_ax hC A hmem hAw (qs (linOfClause A))
          (hs _ List.mem_cons_self) hf (by omega) (hH _ List.mem_cons_self)
      · exact ih' L hL'
    | @res ρ L1 L2 M _ h1 h2 hres ih =>
      intro hs hH L hL
      have ih' := ih (fun L hL => hs L (List.mem_cons_of_mem _ hL))
        (fun L hL => hH L (List.mem_cons_of_mem _ hL))
      rcases List.mem_cons.mp hL with hL' | hL'
      · subst hL'
        exact step_res hC L1 L2 L (qs L1) (qs L2) (qs L)
          (hs L1 (List.mem_cons_of_mem _ h1)) (hs L2 (List.mem_cons_of_mem _ h2))
          (hs L List.mem_cons_self) hf (by omega) hres (ih' L1 h1) (ih' L2 h2)
          (hH L List.mem_cons_self)
      · exact ih' L hL'
    | @weak ρ L1 M _ h1 himp ih =>
      intro hs hH L hL
      have ih' := ih (fun L hL => hs L (List.mem_cons_of_mem _ hL))
        (fun L hL => hH L (List.mem_cons_of_mem _ hL))
      rcases List.mem_cons.mp hL with hL' | hL'
      · subst hL'
        exact step_weak hC L1 L (qs L1) (qs L)
          (hs L1 (List.mem_cons_of_mem _ h1)) (hs L List.mem_cons_self) hf (by omega)
          (by omega) himp (ih' L1 h1) (hH L List.mem_cons_self)
      · exact ih' L hL'
  intro hs hH
  exact key π hder hs hH

theorem simulation_refutation : ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Set (Clause V))
    (π : List (LinClause V))
    (w D K t : ℕ) (f : MvPolynomial V (ZMod 2))
    (qs : LinClause V → Fin t → MvPolynomial V (ZMod 2)),
    (∀ A ∈ F, A.card ≤ w) → IsLinRefutation F π →
    K + max (2 * t + 2) (t + w) ≤ D → f.totalDegree ≤ K →
    (∀ L ∈ π, ∀ j, qs L j ∈ Submodule.span (ZMod 2) ((fun q => eqPoly q) '' (↑L : Set (LinEq V)))) →
    (∀ L ∈ π, ∀ q ∈ L, PCDerivable (cnfSystem F) D ((∏ j, (1 + qs L j)) * eqPoly q * f)) →
    PCDerivable (cnfSystem F) D f := by
  intro V _ _ F π w D K t f qs hw href hB hf hs hH
  obtain ⟨hder, hemp⟩ := href
  have h := simulation V F π w D K t f qs hw hder hB hf hs hH ∅ hemp
  have hq : ∀ j, qs ∅ j = 0 := by
    intro j
    have := hs ∅ hemp j
    simpa using this
  simpa [hq] using h

end Q.DegSizeSim
end M17

section M18
namespace Q.Helpers
open PEqualNP.ProofComplexity
namespace MonoRank

open Finset MvPolynomial
open scoped FinsetFamily MonomialOrder

section Combinatorial

variable {σ : Type*} [DecidableEq σ] [Fintype σ]

theorem slice_succ_mul_le (𝒜 : Finset (Finset σ)) (h : IsLowerSet (𝒜 : Set (Finset σ)))
    (j : ℕ) :
    (j + 1) * #(𝒜 # (j + 1)) ≤ (Fintype.card σ - j) * #(𝒜 # j) := by
  rcases Nat.lt_or_ge (Fintype.card σ) (j + 1) with hj | hj
  · have h0 : 𝒜 # (j + 1) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro s hs
      have h1 := (Finset.mem_slice.1 hs).2
      have h2 := Finset.card_le_univ s
      omega
    simp [h0]
  · have h1 := Finset.local_lubell_yamamoto_meshalkin_inequality_mul
      (Finset.sized_slice (𝒜 := 𝒜) (r := j + 1))
    have hsub : ∂ (𝒜 # (j + 1)) ⊆ 𝒜 # j := by
      intro t ht
      obtain ⟨s, hs, a, ha, rfl⟩ := Finset.mem_shadow_iff.1 ht
      rw [Finset.mem_slice] at hs ⊢
      refine ⟨h (Finset.erase_subset a s) (Finset.mem_coe.2 hs.1), ?_⟩
      rw [Finset.card_erase_of_mem ha, hs.2]
      rfl
    have h2 := Finset.card_le_card hsub
    have h3 : Fintype.card σ - (j + 1) + 1 = Fintype.card σ - j := by omega
    rw [h3] at h1
    calc (j + 1) * #(𝒜 # (j + 1)) = #(𝒜 # (j + 1)) * (j + 1) := Nat.mul_comm _ _
      _ ≤ #(∂ (𝒜 # (j + 1))) * (Fintype.card σ - j) := h1
      _ ≤ #(𝒜 # j) * (Fintype.card σ - j) := Nat.mul_le_mul_right _ h2
      _ = (Fintype.card σ - j) * #(𝒜 # j) := Nat.mul_comm _ _

theorem slice_succ_mul_choose_le (𝒜 : Finset (Finset σ))
    (h : IsLowerSet (𝒜 : Set (Finset σ))) (j : ℕ) :
    #(𝒜 # (j + 1)) * (Fintype.card σ).choose j
      ≤ #(𝒜 # j) * (Fintype.card σ).choose (j + 1) := by
  have h1 := slice_succ_mul_le 𝒜 h j
  have h2 := Nat.choose_succ_right_eq (Fintype.card σ) j
  refine Nat.le_of_mul_le_mul_left (?_ : (j + 1) * _ ≤ (j + 1) * _) (Nat.succ_pos j)
  calc (j + 1) * (#(𝒜 # (j + 1)) * (Fintype.card σ).choose j)
      = ((j + 1) * #(𝒜 # (j + 1))) * (Fintype.card σ).choose j := by ring
    _ ≤ ((Fintype.card σ - j) * #(𝒜 # j)) * (Fintype.card σ).choose j :=
        Nat.mul_le_mul_right _ h1
    _ = #(𝒜 # j) * ((Fintype.card σ).choose j * (Fintype.card σ - j)) := by ring
    _ = #(𝒜 # j) * ((Fintype.card σ).choose (j + 1) * (j + 1)) := by rw [h2]
    _ = (j + 1) * (#(𝒜 # j) * (Fintype.card σ).choose (j + 1)) := by ring

omit [DecidableEq σ] [Fintype σ] in

theorem mediant_partial_sums (b c : ℕ → ℕ) (k : ℕ) (hc : ∀ j ≤ k, 0 < c j)
    (h : ∀ j ≤ k, b (j + 1) * c j ≤ b j * c (j + 1)) :
    (∑ j ∈ range (k + 2), b j) * (∑ j ∈ range (k + 1), c j)
      ≤ (∑ j ∈ range (k + 1), b j) * (∑ j ∈ range (k + 2), c j) := by
  have key : ∀ l, l ≤ k + 1 → ∀ j ≤ l, b l * c j ≤ b j * c l := by
    intro l
    induction l with
    | zero =>
      intro _ j hj
      obtain rfl : j = 0 := by omega
      exact le_rfl
    | succ l ih =>
      intro hl j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hj'
      · exact le_rfl
      have i1 := ih (by omega) j (by omega)
      have i2 := h l (by omega)
      have hp := hc l (by omega)
      refine Nat.le_of_mul_le_mul_left (?_ : c l * _ ≤ c l * _) hp
      calc c l * (b (l + 1) * c j) = (b (l + 1) * c l) * c j := by ring
        _ ≤ (b l * c (l + 1)) * c j := Nat.mul_le_mul_right _ i2
        _ = (b l * c j) * c (l + 1) := by ring
        _ ≤ (b j * c l) * c (l + 1) := Nat.mul_le_mul_right _ i1
        _ = c l * (b j * c (l + 1)) := by ring
  rw [Finset.sum_range_succ b (k + 1), Finset.sum_range_succ c (k + 1)]
  have h1 : b (k + 1) * ∑ j ∈ range (k + 1), c j ≤ (∑ j ∈ range (k + 1), b j) * c (k + 1) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj =>
      key (k + 1) le_rfl j (by have := Finset.mem_range.1 hj; omega)
  rw [add_mul, mul_add]
  exact Nat.add_le_add_left h1 _

theorem downClosed_partial_sums (𝒜 : Finset (Finset σ))
    (h : IsLowerSet (𝒜 : Set (Finset σ))) (k : ℕ) :
    (∑ j ∈ range (k + 2), #(𝒜 # j)) * (∑ j ∈ range (k + 1), (Fintype.card σ).choose j)
      ≤ (∑ j ∈ range (k + 1), #(𝒜 # j))
          * (∑ j ∈ range (k + 2), (Fintype.card σ).choose j) := by
  rcases Nat.lt_or_ge (Fintype.card σ) (k + 1) with hk | hk
  · have h0 : #(𝒜 # (k + 1)) = 0 := by
      rw [Finset.card_eq_zero]
      apply Finset.eq_empty_of_forall_notMem
      intro s hs
      have h1 := (Finset.mem_slice.1 hs).2
      have h2 := Finset.card_le_univ s
      omega
    rw [Finset.sum_range_succ (fun j => #(𝒜 # j)) (k + 1), h0, add_zero]
    exact Nat.mul_le_mul_left _
      (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega)))
  · exact mediant_partial_sums (fun j => #(𝒜 # j)) (fun j => (Fintype.card σ).choose j) k
      (fun j hj => Nat.choose_pos (by omega)) (fun j _ => slice_succ_mul_choose_le 𝒜 h j)

omit [Fintype σ] in

theorem sum_slice_eq_card_filter (𝒜 : Finset (Finset σ)) (k : ℕ) :
    ∑ j ∈ range (k + 1), #(𝒜 # j) = #(𝒜.filter (fun s => #s ≤ k)) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := range (k + 1))
    (fun s hs => Finset.mem_range.2 (by have := (Finset.mem_filter.1 hs).2; omega))]
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  ext s
  have := Finset.mem_range.1 hj
  simp only [Finset.mem_slice, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by omega⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨h1, h2⟩

omit [Fintype σ] in

theorem isLowerSet_of_erase (𝒜 : Finset (Finset σ))
    (h : ∀ s ∈ 𝒜, ∀ a ∈ s, s.erase a ∈ 𝒜) : IsLowerSet (𝒜 : Set (Finset σ)) := by
  intro s t hts hs
  have key : ∀ u : Finset σ, u ⊆ s → s \ u ∈ 𝒜 := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro _; simpa using hs
    | insert a u ha ih =>
      intro hu
      rw [Finset.sdiff_insert]
      refine h _ (ih ((Finset.subset_insert a u).trans hu)) a ?_
      exact Finset.mem_sdiff.2 ⟨hu (Finset.mem_insert_self a u), ha⟩
  have h1 := key (s \ t) Finset.sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self hts] at h1
  exact Finset.mem_coe.2 h1

end Combinatorial

section Algebraic

variable {σ : Type*} {F : Type*} [Field F]

def leadSet (m : MonomialOrder σ) (Z : Submodule F (MvPolynomial σ F)) : Set (σ →₀ ℕ) :=
  {d | ∃ q ∈ Z, q ≠ 0 ∧ m.degree q = d}

theorem degree_sub_lt_of_lead_eq (m : MonomialOrder σ) {f g : MvPolynomial σ F}
    (hd : m.degree f = m.degree g) (hc : m.leadingCoeff f = m.leadingCoeff g)
    (hne : f - g ≠ 0) : m.degree (f - g) ≺[m] m.degree f := by
  apply lt_of_le_of_ne
  · have h1 := m.degree_sub_le (f := f) (g := g)
    rw [← hd, sup_idem] at h1
    exact h1
  · intro h'
    have h'' : m.degree (f - g) = m.degree f := m.toSyn.injective h'
    have h2 := m.degree_mem_support hne
    rw [h'', mem_support_iff, coeff_sub] at h2
    apply h2
    have h3 : g.coeff (m.degree f) = m.leadingCoeff g := by rw [hd]; rfl
    rw [h3, ← hc]
    exact sub_self _

theorem linearIndependent_std (m : MonomialOrder σ) (Z : Submodule F (MvPolynomial σ F)) :
    LinearIndependent F
      (fun d : ((leadSet m Z)ᶜ : Set (σ →₀ ℕ)) => Z.mkQ (monomial (d : σ →₀ ℕ) (1 : F))) := by
  have hli : LinearIndependent F
      (fun d : ((leadSet m Z)ᶜ : Set (σ →₀ ℕ)) => monomial (d : σ →₀ ℕ) (1 : F)) := by
    have := (MvPolynomial.basisMonomials σ F).linearIndependent.comp
      (fun d : ((leadSet m Z)ᶜ : Set (σ →₀ ℕ)) => (d : σ →₀ ℕ)) Subtype.val_injective
    simpa [Function.comp_def] using this
  refine hli.map ?_
  rw [Submodule.ker_mkQ, Submodule.disjoint_def]
  intro p hp hZ
  by_contra hne
  have hsupp : p ∈ restrictSupport F ((leadSet m Z)ᶜ : Set (σ →₀ ℕ)) := by
    rw [restrictSupport_eq_span, Set.image_eq_range]
    exact hp
  have h1 : m.degree p ∈ ((leadSet m Z)ᶜ : Set (σ →₀ ℕ)) :=
    ((mem_restrictSupport_iff F).1 hsupp) (Finset.mem_coe.2 (m.degree_mem_support hne))
  exact h1 ⟨p, hZ, hne, rfl⟩

theorem mkQ_mem_span_std (m : MonomialOrder σ) (Z : Submodule F (MvPolynomial σ F))
    (p : MvPolynomial σ F) :
    Z.mkQ p ∈ Submodule.span F ((fun d : σ →₀ ℕ => Z.mkQ (monomial d (1 : F))) ''
      {d | d ∉ leadSet m Z ∧ d ≼[m] m.degree p}) := by
  suffices H : ∀ a : m.syn, ∀ p : MvPolynomial σ F, m.toSyn (m.degree p) = a →
      Z.mkQ p ∈ Submodule.span F ((fun d : σ →₀ ℕ => Z.mkQ (monomial d (1 : F))) ''
        {d | d ∉ leadSet m Z ∧ d ≼[m] m.degree p}) from H _ p rfl
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro p hpa
    by_cases hp : p = 0
    · rw [hp, map_zero]
      exact Submodule.zero_mem _
    have hc : m.leadingCoeff p ≠ 0 := m.leadingCoeff_ne_zero_iff.2 hp

    obtain ⟨g, hgd, hgc, hgmem⟩ : ∃ g : MvPolynomial σ F, m.degree g = m.degree p ∧
        m.leadingCoeff g = m.leadingCoeff p ∧
        Z.mkQ g ∈ Submodule.span F ((fun d : σ →₀ ℕ => Z.mkQ (monomial d (1 : F))) ''
          {d | d ∉ leadSet m Z ∧ d ≼[m] m.degree p}) := by
      by_cases hd : m.degree p ∈ leadSet m Z
      · obtain ⟨q, hqZ, hq0, hqd⟩ := hd
        have hcq : m.leadingCoeff q ≠ 0 := m.leadingCoeff_ne_zero_iff.2 hq0
        have hr : m.leadingCoeff p / m.leadingCoeff q ≠ 0 := div_ne_zero hc hcq
        have hdeg : m.degree ((m.leadingCoeff p / m.leadingCoeff q) • q) = m.degree p := by
          rw [m.degree_smul_of_isRegular (IsRegular.of_ne_zero hr), hqd]
        refine ⟨(m.leadingCoeff p / m.leadingCoeff q) • q, hdeg, ?_, ?_⟩
        · show ((m.leadingCoeff p / m.leadingCoeff q) • q).coeff
            (m.degree ((m.leadingCoeff p / m.leadingCoeff q) • q)) = _
          rw [hdeg, coeff_smul, smul_eq_mul, ← hqd]
          exact div_mul_cancel₀ _ hcq
        · have : Z.mkQ ((m.leadingCoeff p / m.leadingCoeff q) • q) = 0 := by
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact Z.smul_mem _ hqZ
          rw [this]
          exact Submodule.zero_mem _
      · classical
        refine ⟨monomial (m.degree p) (m.leadingCoeff p), ?_, ?_, ?_⟩
        · rw [m.degree_monomial, if_neg hc]
        · exact m.leadingCoeff_monomial _
        · have : monomial (m.degree p) (m.leadingCoeff p)
              = m.leadingCoeff p • monomial (m.degree p) (1 : F) := by
            rw [smul_monomial, smul_eq_mul, mul_one]
          rw [this, map_smul]
          exact Submodule.smul_mem _ _
            (Submodule.subset_span ⟨m.degree p, ⟨hd, le_rfl⟩, rfl⟩)
    have hsplit : Z.mkQ p = Z.mkQ (p - g) + Z.mkQ g := by
      rw [← map_add, sub_add_cancel]
    rw [hsplit]
    refine Submodule.add_mem _ ?_ hgmem
    by_cases hpg : p - g = 0
    · rw [hpg, map_zero]
      exact Submodule.zero_mem _
    have hlt : m.degree (p - g) ≺[m] m.degree p :=
      degree_sub_lt_of_lead_eq m hgd.symm hgc.symm hpg
    have h1 := ih (m.toSyn (m.degree (p - g))) (hpa ▸ hlt) (p - g) rfl
    refine Submodule.span_mono (Set.image_mono ?_) h1
    rintro d ⟨hd1, hd2⟩
    exact ⟨hd1, hd2.trans hlt.le⟩

theorem finrank_quotient_comap_eq_finrank_map (Z V : Submodule F (MvPolynomial σ F)) :
    Module.finrank F (V ⧸ Z.comap V.subtype) = Module.finrank F (V.map Z.mkQ) := by
  have h1 : LinearMap.ker (Z.mkQ ∘ₗ V.subtype) = Z.comap V.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have h2 : LinearMap.range (Z.mkQ ∘ₗ V.subtype) = V.map Z.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  exact ((Submodule.quotEquivOfEq _ _ h1.symm).trans
    ((Z.mkQ ∘ₗ V.subtype).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ h2))).finrank_eq

section DegLex

variable [LinearOrder σ] [WellFoundedGT σ]

theorem map_restrictTotalDegree_eq_span (Z : Submodule F (MvPolynomial σ F)) (k : ℕ) :
    (restrictTotalDegree σ F k).map Z.mkQ
      = Submodule.span F (Set.range
          (fun d : {d : σ →₀ ℕ // d ∉ leadSet MonomialOrder.degLex Z ∧ d.degree ≤ k} =>
            Z.mkQ (monomial (d : σ →₀ ℕ) (1 : F)))) := by
  apply le_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    have hp' : p.totalDegree ≤ k := (mem_restrictTotalDegree σ k p).1 hp
    refine Submodule.span_mono ?_ (mkQ_mem_span_std MonomialOrder.degLex Z p)
    rintro _ ⟨d, ⟨hd1, hd2⟩, rfl⟩
    have h1 : d.degree ≤ (MonomialOrder.degLex.degree p).degree :=
      Finsupp.DegLex.monotone_degree hd2
    rw [degree_degLexDegree] at h1
    exact ⟨⟨d, hd1, h1.trans hp'⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨d, hd1, hd2⟩, rfl⟩
    refine ⟨monomial d 1, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_restrictTotalDegree, totalDegree_monomial _ one_ne_zero]
    exact hd2

theorem finrank_map_restrictTotalDegree (Z : Submodule F (MvPolynomial σ F)) (k : ℕ) :
    Module.finrank F ((restrictTotalDegree σ F k).map Z.mkQ)
      = Set.ncard {d : σ →₀ ℕ | d ∉ leadSet MonomialOrder.degLex Z ∧ d.degree ≤ k} := by
  have hli : LinearIndependent F
      (fun d : {d : σ →₀ ℕ // d ∉ leadSet MonomialOrder.degLex Z ∧ d.degree ≤ k} =>
        Z.mkQ (monomial (d : σ →₀ ℕ) (1 : F))) := by
    have := (linearIndependent_std MonomialOrder.degLex Z).comp
      (fun d : {d : σ →₀ ℕ // d ∉ leadSet MonomialOrder.degLex Z ∧ d.degree ≤ k} =>
        (⟨d.1, d.2.1⟩ : ((leadSet MonomialOrder.degLex Z)ᶜ : Set (σ →₀ ℕ))))
      (by intro a b hab; simp only [Subtype.mk.injEq] at hab; exact Subtype.ext hab)
    simpa [Function.comp_def] using this
  rw [map_restrictTotalDegree_eq_span, Module.finrank_eq_nat_card_basis (Module.Basis.span hli)]
  rfl

noncomputable def ind (s : Finset σ) : σ →₀ ℕ := ∑ i ∈ s, Finsupp.single i 1

omit [WellFoundedGT σ] in
theorem ind_apply (s : Finset σ) (i : σ) : ind s i = if i ∈ s then 1 else 0 := by
  classical
  simp [ind, Finsupp.single_apply]

omit [WellFoundedGT σ] in
theorem ind_degree (s : Finset σ) : (ind s).degree = #s := by
  simp [ind]

omit [WellFoundedGT σ] in
theorem ind_injective : Function.Injective (ind : Finset σ → σ →₀ ℕ) := by
  intro s t h
  ext i
  have h1 := DFunLike.congr_fun h i
  rw [ind_apply, ind_apply] at h1
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all

omit [WellFoundedGT σ] in
theorem ind_support_of_le_one (d : σ →₀ ℕ) (h : ∀ i, d i ≤ 1) : ind d.support = d := by
  ext i
  rw [ind_apply]
  have := h i
  by_cases hi : i ∈ d.support
  · rw [if_pos hi]
    have := Finsupp.mem_support_iff.1 hi
    omega
  · rw [if_neg hi]
    exact (Finsupp.notMem_support_iff.1 hi).symm

variable (Z : Submodule F (MvPolynomial σ F)) (K : ℕ)

theorem std_le_one
    (hB : ∀ (d : σ →₀ ℕ) (i : σ), d.degree + 2 ≤ K →
      monomial d (1 : F) * (X i ^ 2 - X i) ∈ Z)
    (d : σ →₀ ℕ) (hd : d ∉ leadSet MonomialOrder.degLex Z) (hK : d.degree ≤ K) (i : σ) :
    d i ≤ 1 := by
  classical
  by_contra hi
  apply hd
  set e : σ →₀ ℕ := d - Finsupp.single i 2 with he
  have hde : d = e + Finsupp.single i 2 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [he]; omega
    · simp [he, Finsupp.single_apply, Ne.symm hj]
  have hdeg : e.degree + 2 = d.degree := by
    rw [hde, map_add, Finsupp.degree_single]
  have hq : monomial e (1 : F) * (X i ^ 2 - X i)
      = monomial (e + Finsupp.single i 2) (1 : F) - monomial (e + Finsupp.single i 1) (1 : F) := by
    rw [mul_sub, X_pow_eq_monomial, monomial_mul, X, monomial_mul, mul_one]
  have hlt : MonomialOrder.degLex.degree (monomial (e + Finsupp.single i 1) (1 : F))
      ≺[MonomialOrder.degLex]
      MonomialOrder.degLex.degree (monomial (e + Finsupp.single i 2) (1 : F)) := by
    rw [MonomialOrder.degree_monomial, MonomialOrder.degree_monomial, if_neg one_ne_zero,
      if_neg one_ne_zero]
    apply MonomialOrder.degLex.toSyn_strictMono
    apply lt_of_le_of_ne
    · exact add_le_add le_rfl (Finsupp.single_le_single.2 (show (1 : ℕ) ≤ 2 by omega))
    · intro h
      have := DFunLike.congr_fun h i
      simp at this
  refine ⟨monomial e (1 : F) * (X i ^ 2 - X i), hB e i (by omega), ?_, ?_⟩
  · rw [hq]
    intro h0
    rw [sub_eq_zero] at h0
    rw [h0] at hlt
    exact lt_irrefl _ hlt
  · rw [hq, MonomialOrder.degree_sub_of_lt hlt, MonomialOrder.degree_monomial,
      if_neg one_ne_zero, ← hde]

theorem std_sub_single
    (hX : ∀ p ∈ Z, p.totalDegree < K → ∀ i : σ, X i * p ∈ Z)
    (d : σ →₀ ℕ) (hd : d ∉ leadSet MonomialOrder.degLex Z) (hK : d.degree ≤ K) (i : σ)
    (hi : 1 ≤ d i) : d - Finsupp.single i 1 ∉ leadSet MonomialOrder.degLex Z := by
  classical
  rintro ⟨q, hqZ, hq0, hqd⟩
  apply hd
  have hde : d = Finsupp.single i 1 + (d - Finsupp.single i 1) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Finsupp.single_apply, Ne.symm hj]
  have hdeg : 1 + (d - Finsupp.single i 1).degree = d.degree := by
    conv_rhs => rw [hde, map_add, Finsupp.degree_single]
  have hqt : q.totalDegree < K := by
    rw [← degree_degLexDegree, hqd]
    omega
  have hXne : (X i : MvPolynomial σ F) ≠ 0 := X_ne_zero i
  refine ⟨X i * q, hX q hqZ hqt i, mul_ne_zero hXne hq0, ?_⟩
  rw [MonomialOrder.degree_mul hXne hq0, MonomialOrder.degree_X, hqd, ← hde]

end DegLex

end Algebraic

section Combined

variable {σ : Type*} [Fintype σ] {F : Type*} [Field F]

theorem exists_downClosed_family [DecidableEq σ] (Z : Submodule F (MvPolynomial σ F)) (K : ℕ)
    (hX : ∀ p ∈ Z, p.totalDegree < K → ∀ i : σ, X i * p ∈ Z)
    (hB : ∀ (d : σ →₀ ℕ) (i : σ), d.degree + 2 ≤ K →
      monomial d (1 : F) * (X i ^ 2 - X i) ∈ Z) :
    ∃ 𝒜 : Finset (Finset σ), IsLowerSet (𝒜 : Set (Finset σ)) ∧ ∀ k ≤ K,
      Module.finrank F ((restrictTotalDegree σ F k).map Z.mkQ)
        = ∑ j ∈ range (k + 1), #(𝒜 # j) := by
  classical
  letI : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  set L := leadSet (F := F) MonomialOrder.degLex Z with hL
  refine ⟨Finset.univ.filter (fun s => ind s ∉ L ∧ #s ≤ K), ?_, ?_⟩
  · apply isLowerSet_of_erase
    intro s hs a ha
    rw [Finset.mem_filter] at hs ⊢
    obtain ⟨-, hs1, hs2⟩ := hs
    refine ⟨Finset.mem_univ _, ?_, (Finset.card_erase_le).trans hs2⟩
    have h1 : ind (s.erase a) = ind s - Finsupp.single a 1 := by
      ext j
      rw [Finsupp.tsub_apply, ind_apply, ind_apply, Finsupp.single_apply]
      by_cases hj : a = j
      · subst hj; simp [ha]
      · simp [hj, Ne.symm hj]
    rw [h1]
    exact std_sub_single Z K hX (ind s) hs1 (by rw [ind_degree]; exact hs2) a
      (by rw [ind_apply, if_pos ha])
  · intro k hk
    rw [finrank_map_restrictTotalDegree, sum_slice_eq_card_filter, ← Set.ncard_coe_finset,
      ← Set.ncard_image_of_injective _ ind_injective]
    congr 1
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hd1, hd2⟩
      have h1 : ind d.support = d :=
        ind_support_of_le_one d (std_le_one Z K hB d hd1 (hd2.trans hk))
      have h2 : #d.support = d.degree := by rw [← ind_degree, h1]
      refine ⟨d.support, ⟨⟨?_, ?_⟩, ?_⟩, h1⟩
      · rw [h1]; exact hd1
      · omega
      · omega
    · rintro ⟨s, ⟨⟨hs1, _⟩, hs3⟩, rfl⟩
      exact ⟨hs1, by rw [ind_degree]; exact hs3⟩

theorem rank_ratio_monotone (Z : Submodule F (MvPolynomial σ F)) (K : ℕ)
    (hX : ∀ p ∈ Z, p.totalDegree < K → ∀ i : σ, X i * p ∈ Z)
    (hB : ∀ (d : σ →₀ ℕ) (i : σ), d.degree + 2 ≤ K →
      monomial d (1 : F) * (X i ^ 2 - X i) ∈ Z)
    (k : ℕ) (hk : k + 1 ≤ K) :
    Module.finrank F ((restrictTotalDegree σ F (k + 1)).map Z.mkQ)
        * (∑ j ∈ range (k + 1), (Fintype.card σ).choose j)
      ≤ Module.finrank F ((restrictTotalDegree σ F k).map Z.mkQ)
        * (∑ j ∈ range (k + 2), (Fintype.card σ).choose j) := by
  classical
  obtain ⟨𝒜, h𝒜, hc⟩ := exists_downClosed_family Z K hX hB
  rw [hc (k + 1) hk, hc k (by omega)]
  exact downClosed_partial_sums 𝒜 h𝒜 k

end Combined

end MonoRank
end Q.Helpers
end M18

section M19
namespace Q.Helpers
open PEqualNP.ProofComplexity

open Module

section Abstract

variable {F U : Type*} [Field F] [AddCommGroup U] [Module F U]

theorem threeTerm_finrank [FiniteDimensional F U] (I A B L : Submodule F U)
    (h : L ⊓ (A ⊔ B) ≤ A ⊓ B) :
    finrank F ↥(I ⊓ A) + finrank F ↥(I ⊓ B) + finrank F ↥(I ⊓ L)
      ≤ finrank F ↥I + 2 * finrank F ↥(I ⊓ A ⊓ B) := by
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq (I ⊓ A) (I ⊓ B)
  have e2 := Submodule.finrank_sup_add_finrank_inf_eq ((I ⊓ A) ⊔ (I ⊓ B)) (I ⊓ L)
  have hPQ : (I ⊓ A) ⊓ (I ⊓ B) = I ⊓ A ⊓ B := by
    rw [← inf_inf_distrib_left, inf_assoc]
  have hup : ((I ⊓ A) ⊔ (I ⊓ B)) ⊔ (I ⊓ L) ≤ I :=
    sup_le (sup_le inf_le_left inf_le_left) inf_le_left
  have hdown : ((I ⊓ A) ⊔ (I ⊓ B)) ⊓ (I ⊓ L) ≤ I ⊓ A ⊓ B := by
    rw [inf_assoc]
    refine le_inf ?_ ?_
    · exact inf_le_right.trans inf_le_left
    · refine le_trans ?_ h
      exact le_inf (inf_le_right.trans inf_le_right)
        (inf_le_left.trans (sup_le_sup inf_le_right inf_le_right))
  have h1 := Submodule.finrank_mono hup
  have h2 := Submodule.finrank_mono hdown
  rw [hPQ] at e1
  omega

variable {G : Type*}

noncomputable def subDim (S : Submodule F U) : ℕ := finrank F ↥S

theorem subDim_mono [FiniteDimensional F U] {S T : Submodule F U} (h : S ≤ T) :
    subDim S ≤ subDim T := Submodule.finrank_mono h

theorem subDim_top : subDim (⊤ : Submodule F U) = finrank F U := finrank_top F U

noncomputable def kerSum [Add G] (K : G → Submodule F U) : G → List G → ℕ
  | c, [] => subDim (K c)
  | c, b :: bs => kerSum K c bs + kerSum K (c + b) bs

def listInf (K : G → Submodule F U) : List G → Submodule F U
  | [] => ⊤
  | b :: bs => K b ⊓ listInf K bs

theorem listInf_le (K : G → Submodule F U) {b : G} :
    ∀ {bs : List G}, b ∈ bs → listInf K bs ≤ K b
  | [], hb => by simp at hb
  | a :: bs, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact inf_le_left
    · exact inf_le_right.trans (listInf_le K hb)

private theorem arith_step (N S1 S2 dI dU d1 d2 d3 dJ dJ' : ℕ)
    (ih1 : 2 * S1 + N * dI ≤ N * dU + 2 * (N * d1))
    (ih2 : 2 * S2 + N * dI ≤ N * dU + 2 * (N * d2))
    (tt : d1 + d2 + d3 ≤ dI + 2 * dJ) (hJ : dJ ≤ dJ') :
    2 * (S1 + S2) + (2 * N) * d3 ≤ (2 * N) * dU + 2 * ((2 * N) * dJ') := by
  nlinarith [Nat.mul_le_mul_left N tt, Nat.mul_le_mul_left N hJ]

theorem kerSum_le [Add G] [FiniteDimensional F U] (K : G → Submodule F U)
    (hadd : ∀ c b, K c ⊓ K (c + b) ≤ K b)
    (hthree : ∀ c b, K b ⊓ (K c ⊔ K (c + b)) ≤ K c ⊓ K (c + b)) :
    ∀ (bs : List G) (c : G),
      2 * kerSum K c bs + 2 ^ bs.length * subDim (listInf K bs)
        ≤ 2 ^ bs.length * finrank F U
          + 2 * (2 ^ bs.length * subDim (listInf K bs ⊓ K c))
  | [], c => by
    have h1 : listInf K ([] : List G) = ⊤ := rfl
    have h2 : kerSum K c [] = subDim (K c) := rfl
    rw [h1, h2, top_inf_eq, subDim_top]
    simp only [List.length_nil, pow_zero, one_mul]
    omega
  | b :: bs, c => by
    have ih1 := kerSum_le K hadd hthree bs c
    have ih2 := kerSum_le K hadd hthree bs (c + b)
    have tt : subDim (listInf K bs ⊓ K c) + subDim (listInf K bs ⊓ K (c + b))
        + subDim (K b ⊓ listInf K bs)
        ≤ subDim (listInf K bs) + 2 * subDim (listInf K bs ⊓ K c ⊓ K (c + b)) := by
      have := threeTerm_finrank (listInf K bs) (K c) (K (c + b)) (K b) (hthree c b)
      rw [inf_comm (listInf K bs) (K b)] at this
      exact this
    have hJ : listInf K bs ⊓ K c ⊓ K (c + b) ≤ K b ⊓ listInf K bs ⊓ K c := by
      refine le_inf (le_inf ?_ (inf_le_left.trans inf_le_left)) (inf_le_left.trans inf_le_right)
      exact le_trans (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (hadd c b)
    have hJ' := subDim_mono hJ
    have h1 : listInf K (b :: bs) = K b ⊓ listInf K bs := rfl
    have h2 : kerSum K c (b :: bs) = kerSum K c bs + kerSum K (c + b) bs := rfl
    have hp : 2 ^ (b :: bs).length = 2 * 2 ^ bs.length := by
      rw [List.length_cons, pow_succ, mul_comm]
    rw [h1, h2, hp]
    have hU := arith_step (2 ^ bs.length) _ _ _ (finrank F U) _ _ _ _ _ ih1 ih2 tt hJ'
    exact hU

theorem exists_le_kerSum [Add G] (K : G → Submodule F U) :
    ∀ (bs : List G) (c : G), ∃ c', 2 ^ bs.length * subDim (K c') ≤ kerSum K c bs
  | [], c => ⟨c, by simp [kerSum]⟩
  | b :: bs, c => by
    obtain ⟨c1, h1⟩ := exists_le_kerSum K bs c
    obtain ⟨c2, h2⟩ := exists_le_kerSum K bs (c + b)
    have e : kerSum K c (b :: bs) = kerSum K c bs + kerSum K (c + b) bs := rfl
    have hp : 2 ^ (b :: bs).length = 2 * 2 ^ bs.length := by
      rw [List.length_cons, pow_succ, mul_comm]
    rw [e, hp]
    rcases le_total (subDim (K c1)) (subDim (K c2)) with h | h
    · refine ⟨c1, ?_⟩
      have := Nat.mul_le_mul_left (2 ^ bs.length) h
      nlinarith
    · refine ⟨c2, ?_⟩
      have := Nat.mul_le_mul_left (2 ^ bs.length) h
      nlinarith

end Abstract

section Maps

variable {F U W G : Type*} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup W]
  [Module F W] [AddCommGroup G]

theorem exists_two_mul_finrank_ker_le [FiniteDimensional F U] (Φ : G →+ (U →ₗ[F] W))
    (h2 : ∀ a : G, a + a = 0)
    (hthree : ∀ a b : G, ∀ f : U, Φ (a + b) f = 0 →
      f ∈ LinearMap.ker (Φ a) ⊔ LinearMap.ker (Φ b) → Φ a f = 0)
    (bs : List G) :
    ∃ c : G, 2 * finrank F ↥(LinearMap.ker (Φ c))
      ≤ finrank F U + finrank F ↥(listInf (fun c => LinearMap.ker (Φ c)) bs) := by
  set K : G → Submodule F U := fun c => LinearMap.ker (Φ c) with hKdef
  have hcancel : ∀ c b : G, c + (c + b) = b := fun c b => by
    rw [← add_assoc, h2, zero_add]
  have hadd : ∀ c b, K c ⊓ K (c + b) ≤ K b := by
    intro c b f hf
    have h1 : Φ c f = 0 := hf.1
    have h3 : Φ (c + b) f = 0 := hf.2
    have : Φ b f = 0 := by
      rw [map_add, LinearMap.add_apply, h1, zero_add] at h3
      exact h3
    exact this
  have hthree' : ∀ c b, K b ⊓ (K c ⊔ K (c + b)) ≤ K c ⊓ K (c + b) := by
    intro c b f hf
    have hb : Φ b f = 0 := hf.1
    refine ⟨?_, ?_⟩
    · exact hthree c (c + b) f (by rw [hcancel]; exact hb) hf.2
    · refine hthree (c + b) c f ?_ ?_
      · rw [add_comm, hcancel]; exact hb
      · have := hf.2
        rwa [sup_comm] at this
  have key := kerSum_le K hadd hthree' bs 0
  obtain ⟨c, hc⟩ := exists_le_kerSum K bs (0 : G)
  refine ⟨c, ?_⟩
  have hle : subDim (listInf K bs ⊓ K 0) ≤ subDim (listInf K bs) := subDim_mono inf_le_left
  have hpos : 0 < 2 ^ bs.length := by positivity
  have t := Nat.mul_le_mul_left (2 ^ bs.length) hle
  have : 2 ^ bs.length * (2 * subDim (K c))
      ≤ 2 ^ bs.length * (finrank F U + subDim (listInf K bs)) := by nlinarith
  exact Nat.le_of_mul_le_mul_left this hpos

theorem rank_retention [FiniteDimensional F U] {W' : Type*} [AddCommGroup W'] [Module F W']
    (Φ : G →+ (U →ₗ[F] W)) (h2 : ∀ a : G, a + a = 0)
    (hthree : ∀ a b : G, ∀ f : U, Φ (a + b) f = 0 →
      f ∈ LinearMap.ker (Φ a) ⊔ LinearMap.ker (Φ b) → Φ a f = 0)
    (S : U →ₗ[F] W') (bs : List G)
    (hS : ∀ f : U, (∀ b ∈ bs, Φ b f = 0) → S f = 0) :
    ∃ c : G, finrank F ↥(LinearMap.range S) ≤ 2 * finrank F ↥(LinearMap.range (Φ c)) := by
  obtain ⟨c, hc⟩ := exists_two_mul_finrank_ker_le Φ h2 hthree bs
  refine ⟨c, ?_⟩
  have hI : listInf (fun c => LinearMap.ker (Φ c)) bs ≤ LinearMap.ker S := by
    intro f hf
    exact hS f fun b hb => listInf_le (fun c => LinearMap.ker (Φ c)) hb hf
  have hI' := Submodule.finrank_mono hI
  have r1 := LinearMap.finrank_range_add_finrank_ker S
  have r2 := LinearMap.finrank_range_add_finrank_ker (Φ c)
  omega

theorem rank_retention_pi {ι U W : Type*} [Fintype ι] [AddCommGroup U] [Module (ZMod 2) U]
    [FiniteDimensional (ZMod 2) U] [AddCommGroup W] [Module (ZMod 2) W]
    (M : ι → U →ₗ[ZMod 2] W)
    (hthree : ∀ a b : ι → ZMod 2, ∀ f : U, (∑ i, (a i + b i) • M i) f = 0 →
      f ∈ LinearMap.ker (∑ i, a i • M i) ⊔ LinearMap.ker (∑ i, b i • M i) →
      (∑ i, a i • M i) f = 0) :
    ∃ c : ι → ZMod 2, finrank (ZMod 2) ↥(LinearMap.range (LinearMap.pi M))
      ≤ 2 * finrank (ZMod 2) ↥(LinearMap.range (∑ i, c i • M i)) := by
  classical
  let Φ : (ι → ZMod 2) →+ (U →ₗ[ZMod 2] W) :=
    { toFun := fun c => ∑ i, c i • M i
      map_zero' := by simp
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib] }
  have h2 : ∀ a : ι → ZMod 2, a + a = 0 := fun a => by
    funext i
    exact CharTwo.add_self_eq_zero (a i)
  have hsingle : ∀ i : ι, Φ (Pi.single i 1) = M i := fun i => by
    show ∑ j, (Pi.single i (1 : ZMod 2) : ι → ZMod 2) j • M j = M i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  refine rank_retention Φ h2 (fun a b f h1 h3 => hthree a b f h1 h3) (LinearMap.pi M)
    (Finset.univ.toList.map fun i => Pi.single i 1) ?_
  intro f hf
  funext i
  have := hf (Pi.single i 1) (List.mem_map.2 ⟨i, by simp, rfl⟩)
  rw [hsingle] at this
  simpa using this

end Maps

section Multiplication

open MvPolynomial

variable {σ ι τ : Type*}

noncomputable def mulMap (C U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    (h : τ → MvPolynomial σ (ZMod 2)) (q : MvPolynomial σ (ZMod 2)) :
    ↥U →ₗ[ZMod 2] (τ → MvPolynomial σ (ZMod 2) ⧸ C) :=
  LinearMap.pi fun α => C.mkQ ∘ₗ LinearMap.mulRight (ZMod 2) (q * h α) ∘ₗ U.subtype

theorem mulMap_apply_eq_zero (C U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    (h : τ → MvPolynomial σ (ZMod 2)) (q : MvPolynomial σ (ZMod 2)) (f : ↥U) :
    mulMap C U h q f = 0 ↔ ∀ α, (f : MvPolynomial σ (ZMod 2)) * q * h α ∈ C := by
  rw [funext_iff]
  refine forall_congr' fun α => ?_
  simp [mulMap, mul_assoc]

noncomputable def comb [Fintype ι] (g : ι → MvPolynomial σ (ZMod 2)) (c : ι → ZMod 2) :
    MvPolynomial σ (ZMod 2) := ∑ i, c i • g i

theorem rank_retention_mul [Fintype ι]
    (C U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) [FiniteDimensional (ZMod 2) ↥U]
    (g : ι → MvPolynomial σ (ZMod 2)) (h : τ → MvPolynomial σ (ZMod 2))
    (hmul : ∀ (c c' : ι → ZMod 2) (α : τ), ∀ f ∈ U,
      f * comb g c * h α ∈ C → f * comb g c * comb g c' * h α ∈ C)
    (hidem : ∀ (c : ι → ZMod 2) (α : τ), ∀ f ∈ U,
      f * (comb g c * comb g c + comb g c) * h α ∈ C) :
    ∃ c : ι → ZMod 2,
      finrank (ZMod 2) ↥(LinearMap.range (LinearMap.pi fun i => mulMap C U h (g i)))
        ≤ 2 * finrank (ZMod 2) ↥(LinearMap.range (mulMap C U h (comb g c))) := by
  classical
  have hcomb_add : ∀ a b : ι → ZMod 2, comb g (a + b) = comb g a + comb g b := fun a b => by
    simp [comb, add_smul, Finset.sum_add_distrib]
  have hcomb_single : ∀ i : ι, comb g (Pi.single i 1) = g i := fun i => by
    show ∑ j, (Pi.single i (1 : ZMod 2) : ι → ZMod 2) j • g j = g i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  let Φ : (ι → ZMod 2) →+ (↥U →ₗ[ZMod 2] (τ → MvPolynomial σ (ZMod 2) ⧸ C)) :=
    { toFun := fun c => mulMap C U h (comb g c)
      map_zero' := by
        ext f α
        simp [mulMap, comb]
      map_add' := fun a b => by
        ext f α
        simp [mulMap, hcomb_add, add_mul, mul_add, mul_assoc] }
  have h2 : ∀ a : ι → ZMod 2, a + a = 0 := fun a => by
    funext i
    exact CharTwo.add_self_eq_zero (a i)
  have hthree : ∀ a b : ι → ZMod 2, ∀ f : ↥U, Φ (a + b) f = 0 →
      f ∈ LinearMap.ker (Φ a) ⊔ LinearMap.ker (Φ b) → Φ a f = 0 := by
    intro a b f hab hf
    obtain ⟨fa, hfa, fb, hfb, rfl⟩ := Submodule.mem_sup.1 hf
    have hfa' : ∀ α, (fa : MvPolynomial σ (ZMod 2)) * comb g a * h α ∈ C :=
      (mulMap_apply_eq_zero C U h (comb g a) fa).1 hfa
    have hfb' : ∀ α, (fb : MvPolynomial σ (ZMod 2)) * comb g b * h α ∈ C :=
      (mulMap_apply_eq_zero C U h (comb g b) fb).1 hfb
    have hab' : ∀ α, ((fa + fb : ↥U) : MvPolynomial σ (ZMod 2)) * comb g (a + b) * h α ∈ C :=
      (mulMap_apply_eq_zero C U h (comb g (a + b)) (fa + fb)).1 hab
    refine (mulMap_apply_eq_zero C U h (comb g a) (fa + fb)).2 fun α => ?_
    have A1 := hmul a b α fa fa.2 (hfa' α)
    have A2 := hmul b a α fb fb.2 (hfb' α)
    have A3 := hmul (a + b) a α _ (fa + fb).2 (hab' α)
    have A4 := hidem a α _ (fa + fb).2
    have e : ((fa + fb : ↥U) : MvPolynomial σ (ZMod 2)) * comb g a * h α
        = ((fa + fb : ↥U) : MvPolynomial σ (ZMod 2)) * (comb g a * comb g a + comb g a) * h α
          - ((fa + fb : ↥U) : MvPolynomial σ (ZMod 2)) * comb g (a + b) * comb g a * h α
          + ((fa : MvPolynomial σ (ZMod 2)) * comb g a * comb g b * h α
            + (fb : MvPolynomial σ (ZMod 2)) * comb g b * comb g a * h α) := by
      rw [hcomb_add, Submodule.coe_add]
      ring
    rw [e]
    exact C.add_mem (C.sub_mem A4 A3) (C.add_mem A1 A2)
  obtain ⟨c, hc⟩ := rank_retention Φ h2 hthree
    (LinearMap.pi fun i => mulMap C U h (g i))
    (Finset.univ.toList.map fun i => Pi.single i 1) (by
      intro f hf
      funext i
      have := hf (Pi.single i 1) (List.mem_map.2 ⟨i, by simp, rfl⟩)
      have e : Φ (Pi.single i 1) = mulMap C U h (g i) := by
        show mulMap C U h (comb g (Pi.single i 1)) = _
        rw [hcomb_single]
      rw [e] at this
      simpa using this)
  exact ⟨c, hc⟩

noncomputable def affine [Fintype σ] (a : ZMod 2) (B : σ → ZMod 2) : MvPolynomial σ (ZMod 2) :=
  C a + ∑ j, C (B j) * X j

theorem comb_affine [Fintype σ] [Fintype ι] (a : ι → ZMod 2) (B : ι → σ → ZMod 2)
    (c : ι → ZMod 2) :
    comb (fun i => affine (a i) (B i)) c
      = affine (∑ i, c i * a i) (fun j => ∑ i, c i * B i j) := by
  simp only [comb, affine, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  congr 1
  · simp [map_sum, smul_eq_C_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [map_sum, Finset.sum_mul, smul_eq_C_mul, mul_assoc]

theorem affine_totalDegree_le [Fintype σ] (a : ZMod 2) (B : σ → ZMod 2) :
    (affine a B).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine totalDegree_finsetSum_le fun j _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  simp [totalDegree_X]

theorem affine_idem [Fintype σ] (a : ZMod 2) (B : σ → ZMod 2) :
    affine a B * affine a B + affine a B = ∑ j, C (B j) * (X j * X j + X j) := by
  have ha : ∀ x : ZMod 2, x * x = x := by decide
  have hC : ∀ x : ZMod 2, (C x : MvPolynomial σ (ZMod 2)) * C x = C x := fun x => by
    rw [← C_mul, ha]
  have e1 : (∑ j, (C (B j) : MvPolynomial σ (ZMod 2)) * X j) * (∑ j, C (B j) * X j)
      = ∑ j, C (B j) * (X j * X j) := by
    rw [← sq, CharTwo.sum_sq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq]
    calc (C (B j) : MvPolynomial σ (ZMod 2)) * X j * (C (B j) * X j)
        = (C (B j) * C (B j)) * (X j * X j) := by ring
      _ = C (B j) * (X j * X j) := by rw [hC]
  rw [affine, CharTwo.add_mul_self, hC, e1]
  have e2 : ∀ u v w : MvPolynomial σ (ZMod 2), u + v + (u + w) = (u + u) + (v + w) :=
    fun u v w => by ring
  rw [e2, CharTwo.add_self_eq_zero, zero_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem rank_retention_closure [Fintype σ] [Fintype ι]
    (Cl U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) [FiniteDimensional (ZMod 2) ↥U]
    (D k d : ℕ)
    (hX : ∀ p ∈ Cl, p.totalDegree < D → ∀ j, X j * p ∈ Cl)
    (hBool : ∀ p : MvPolynomial σ (ZMod 2), p.totalDegree + 2 ≤ D →
      ∀ j, p * (X j * X j + X j) ∈ Cl)
    (hU : ∀ f ∈ U, f.totalDegree ≤ k)
    (a : ι → ZMod 2) (B : ι → σ → ZMod 2) (h : τ → MvPolynomial σ (ZMod 2))
    (hh : ∀ α, (h α).totalDegree ≤ d) (hD : d + k + 2 ≤ D) :
    ∃ c : ι → ZMod 2,
      finrank (ZMod 2)
          ↥(LinearMap.range (LinearMap.pi fun i => mulMap Cl U h (affine (a i) (B i))))
        ≤ 2 * finrank (ZMod 2)
          ↥(LinearMap.range (mulMap Cl U h (comb (fun i => affine (a i) (B i)) c))) := by
  have hmulaff : ∀ p ∈ Cl, p.totalDegree < D → ∀ (a' : ZMod 2) (B' : σ → ZMod 2),
      p * affine a' B' ∈ Cl := by
    intro p hp hdeg a' B'
    have e : p * affine a' B' = a' • p + ∑ j, B' j • (X j * p) := by
      rw [affine, mul_add, Finset.mul_sum]
      congr 1
      · rw [smul_eq_C_mul, mul_comm]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_eq_C_mul]
        ring
    rw [e]
    exact Cl.add_mem (Cl.smul_mem _ hp)
      (Cl.sum_mem fun j _ => Cl.smul_mem _ (hX p hp hdeg j))
  refine rank_retention_mul Cl U (fun i => affine (a i) (B i)) h ?_ ?_
  · intro c c' α f hf hmem
    rw [comb_affine] at hmem ⊢
    rw [comb_affine]
    have hdeg : (f * affine (∑ i, c i * a i) (fun j => ∑ i, c i * B i j) * h α).totalDegree
        < D := by
      have h1 := totalDegree_mul
        (f * affine (∑ i, c i * a i) (fun j => ∑ i, c i * B i j)) (h α)
      have h2 := totalDegree_mul f (affine (∑ i, c i * a i) (fun j => ∑ i, c i * B i j))
      have h3 := hU f hf
      have h4 := hh α
      have h5 := affine_totalDegree_le (∑ i, c i * a i) (fun j => ∑ i, c i * B i j)
      omega
    have := hmulaff _ hmem hdeg (∑ i, c' i * a i) (fun j => ∑ i, c' i * B i j)
    have e : ∀ u v w x : MvPolynomial σ (ZMod 2), u * v * w * x = u * v * x * w :=
      fun u v w x => by ring
    rw [e]
    exact this
  · intro c α f hf
    rw [comb_affine, affine_idem]
    have e : f * (∑ j, C (∑ i, c i * B i j) * (X j * X j + X j)) * h α
        = ∑ j, (∑ i, c i * B i j) • ((f * h α) * (X j * X j + X j)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq_C_mul]
      ring
    rw [e]
    refine Cl.sum_mem fun j _ => Cl.smul_mem _ (hBool _ ?_ j)
    have h1 := totalDegree_mul f (h α)
    have h3 := hU f hf
    have h4 := hh α
    omega

end Multiplication

section Counterexample

theorem coordinate_maps_no_rank_retention :
    ¬ ∃ c : Fin 3 → ZMod 2,
      finrank (ZMod 2) ↥(LinearMap.range (LinearMap.pi
          fun i => (LinearMap.proj i : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2)))
        ≤ 2 * finrank (ZMod 2) ↥(LinearMap.range
          (∑ i, c i • (LinearMap.proj i : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2))) := by
  rintro ⟨c, hc⟩
  have h1 : finrank (ZMod 2) ↥(LinearMap.range
      (∑ i, c i • (LinearMap.proj i : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2))) ≤ 1 := by
    refine (Submodule.finrank_le _).trans ?_
    simp
  have hid : (LinearMap.pi fun i => (LinearMap.proj i : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2))
      = LinearMap.id := by
    ext u i
    simp
  rw [hid, LinearMap.range_id, finrank_top] at hc
  have h3 : finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := by simp
  omega

end Counterexample

end Q.Helpers
end M19

section M20
namespace Q.DegSizeRank
open PEqualNP.ProofComplexity

open MvPolynomial Module PEqualNP.ProofComplexity Q.Helpers
  Q.DegSizePlan

section Glue

variable {σ : Type}

theorem exists_single_add (d : σ →₀ ℕ) (hd : d ≠ 0) :
    ∃ (i : σ) (e : σ →₀ ℕ), d = Finsupp.single i 1 + e ∧ e.degree + 1 = d.degree := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (Finsupp.ext h)
  have hde : d = Finsupp.single i 1 + (d - Finsupp.single i 1) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp
      omega
    · simp [Ne.symm hj]
  refine ⟨i, d - Finsupp.single i 1, hde, ?_⟩
  have h := congrArg Finsupp.degree hde
  rw [map_add, Finsupp.degree_single] at h
  omega

theorem totalDegree_monomial_one (d : σ →₀ ℕ) :
    (monomial d (1 : ZMod 2)).totalDegree = d.degree := by
  rw [totalDegree_monomial _ one_ne_zero]
  rfl

theorem bool_totalDegree_le (v : σ) :
    (X v * X v + X v : MvPolynomial σ (ZMod 2)).totalDegree ≤ 2 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
  · rw [totalDegree_X]
  · rw [totalDegree_X]
    omega

theorem monomial_mul_mem {C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))} {D : ℕ}
    (hC : DegClosed C D) :
    ∀ (n : ℕ) (d : σ →₀ ℕ), d.degree = n → ∀ f ∈ C, n + f.totalDegree ≤ D →
      monomial d (1 : ZMod 2) * f ∈ C := by
  intro n
  induction n with
  | zero =>
    intro d hd f hf _
    have h0 : d = 0 := by
      by_contra hne
      obtain ⟨i, e, -, he⟩ := exists_single_add d hne
      omega
    subst h0
    simpa using hf
  | succ n ih =>
    intro d hd f hf hdeg
    have hne : d ≠ 0 := by
      rintro rfl
      simp at hd
    obtain ⟨i, e, hde, he⟩ := exists_single_add d hne
    have h1 := ih e (by omega) f hf (by omega)
    have h2 : (monomial e (1 : ZMod 2) * f).totalDegree + 1 ≤ D := by
      have h3 := totalDegree_mul (monomial e (1 : ZMod 2)) f
      have h4 := totalDegree_monomial_one e
      omega
    have h5 := hC.mulX i _ h1 h2
    have e5 : monomial d (1 : ZMod 2) * f = X i * (monomial e 1 * f) := by
      rw [hde, ← mul_assoc]
      congr 1
      rw [X, monomial_mul_monomial, mul_one]
    rw [e5]
    exact h5

theorem absorb {C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))} {D : ℕ} (hC : DegClosed C D)
    (f g : MvPolynomial σ (ZMod 2)) (hf : f ∈ C) (hdeg : g.totalDegree + f.totalDegree ≤ D) :
    g * f ∈ C := by
  have e : g * f = ∑ v ∈ g.support, g.coeff v • (monomial v (1 : ZMod 2) * f) := by
    conv_lhs => rw [g.as_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [e]
  refine C.sum_mem fun v hv => C.smul_mem _ (monomial_mul_mem hC _ v rfl f hf ?_)
  have h1 : v.degree ≤ g.totalDegree := le_totalDegree hv
  omega

instance finite_restrictTotalDegree [Finite σ] (k : ℕ) :
    Module.Finite (ZMod 2) ↥(restrictTotalDegree σ (ZMod 2) k) := by
  have hfin : Finite ↥{u : σ →₀ ℕ | (u.sum fun _ e => e) ≤ k} :=
    Set.Finite.to_subtype ((Finsupp.finite_of_degree_le k).subset fun u hu => hu)
  exact Module.Finite.of_basis
    (basisRestrictSupport (ZMod 2) {u : σ →₀ ℕ | (u.sum fun _ e => e) ≤ k})

theorem errRank_eq_range [Finite σ] {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (M : Set (MvPolynomial σ (ZMod 2)))
    (k : ℕ) (L : ↥(polyLE σ k) →ₗ[ZMod 2] W)
    (hL : ∀ f : ↥(polyLE σ k), L f = 0 ↔ ∀ m ∈ M, m * (f : MvPolynomial σ (ZMod 2)) ∈ C) :
    finrank (ZMod 2) ↥(LinearMap.range L) = errRank C M k := by
  have hle : errKer C M k ≤ polyLE σ k := inf_le_left
  have hker : LinearMap.ker L = (errKer C M k).comap (polyLE σ k).subtype := by
    ext f
    rw [LinearMap.mem_ker, hL, Submodule.mem_comap, mem_errKer]
    exact ⟨fun h => ⟨(mem_restrictTotalDegree σ k _).1 f.2, h⟩, fun h => h.2⟩
  have r := LinearMap.finrank_range_add_finrank_ker L
  rw [hker, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at r
  unfold errRank
  omega

noncomputable def annih (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    (M : Set (MvPolynomial σ (ZMod 2))) : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)) :=
  ⨅ m ∈ M, C.comap (LinearMap.mulLeft (ZMod 2) m)

theorem mem_annih {C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))}
    {M : Set (MvPolynomial σ (ZMod 2))} {f : MvPolynomial σ (ZMod 2)} :
    f ∈ annih C M ↔ ∀ m ∈ M, m * f ∈ C := by
  simp [annih]

theorem errRank_eq_map [Finite σ] (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    (M : Set (MvPolynomial σ (ZMod 2))) (k : ℕ) :
    errRank C M k = finrank (ZMod 2) ↥((polyLE σ k).map (annih C M).mkQ) := by
  rw [← errRank_eq_range C M k ((annih C M).mkQ ∘ₗ (polyLE σ k).subtype)
    (fun f => by simp [mem_annih]), LinearMap.range_comp, Submodule.range_subtype]

theorem iterate_ratio (c N : ℕ → ℕ) (K : ℕ) (hpos : ∀ j, 0 < N j)
    (step : ∀ j, j + 1 ≤ K → c (j + 1) * N j ≤ c j * N (j + 1)) (k : ℕ) :
    ∀ t, k + t ≤ K → c (k + t) * N k ≤ c k * N (k + t) := by
  intro t
  induction t with
  | zero => intro _; exact le_rfl
  | succ t ih =>
    intro hK
    have h1 := ih (by omega)
    have h2 := step (k + t) (by omega)
    have h3 : c (k + t + 1) * N k * N (k + t) ≤ c k * N (k + t + 1) * N (k + t) := by
      calc c (k + t + 1) * N k * N (k + t) = c (k + t + 1) * N (k + t) * N k := by ring
        _ ≤ c (k + t) * N (k + t + 1) * N k := Nat.mul_le_mul_right _ h2
        _ = c (k + t) * N k * N (k + t + 1) := by ring
        _ ≤ c k * N (k + t) * N (k + t + 1) := Nat.mul_le_mul_right _ h1
        _ = c k * N (k + t + 1) * N (k + t) := by ring
    exact Nat.le_of_mul_le_mul_right h3 (hpos (k + t))

theorem exists_affine [Fintype σ] (g : MvPolynomial σ (ZMod 2)) (hg : g.totalDegree ≤ 1) :
    ∃ (a : ZMod 2) (B : σ → ZMod 2), g = affine a B := by
  classical
  refine ⟨g.coeff 0, fun j => g.coeff (Finsupp.single j 1), ?_⟩
  ext d
  by_cases hd : 1 < d.degree
  · rw [coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hg hd),
      coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt (affine_totalDegree_le _ _) hd)]
  · by_cases h0 : d = 0
    · subst h0
      simp [affine, coeff_C_mul]
    · obtain ⟨i, e, hde, he⟩ := exists_single_add d h0
      have he0 : e = 0 := by
        by_contra hne
        obtain ⟨_, _, -, he'⟩ := exists_single_add e hne
        omega
      subst he0
      rw [add_zero] at hde
      subst hde
      have h0' : ¬ ((0 : σ →₀ ℕ) = Finsupp.single i 1) := fun h => h0 h.symm
      simp [affine, coeff_C_mul, coeff_X, Finsupp.single_left_inj, h0']

end Glue

theorem monoRank_used :
    ∀ (σ : Type) [Fintype σ] (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (D a K : ℕ)
      (P : MvPolynomial σ (ZMod 2)) (G : Set (MvPolynomial σ (ZMod 2))),
      DegClosed C D → P.totalDegree ≤ a → (∀ g ∈ G, g.totalDegree ≤ 1) → a + K + 1 ≤ D →
      ∀ k k' : ℕ, k ≤ k' → k' ≤ K →
        errRank C (zMul P G) k' * numMono (Fintype.card σ) k
          ≤ errRank C (zMul P G) k * numMono (Fintype.card σ) k' := by
  intro σ _ C D a K P G hC hP hG hD
  have hmdeg : ∀ m ∈ zMul P G, m.totalDegree ≤ a + 1 := by
    rintro _ ⟨g, hg, rfl⟩
    show (P * g).totalDegree ≤ a + 1
    have h1 := totalDegree_mul P g
    have h2 := hG g hg
    omega
  have hX : ∀ p ∈ annih C (zMul P G), p.totalDegree < K → ∀ i : σ,
      X i * p ∈ annih C (zMul P G) := by
    intro p hp hdeg i
    rw [mem_annih] at hp ⊢
    intro m hm
    have h1 := hC.mulX i (m * p) (hp m hm) (by
      have h2 := totalDegree_mul m p
      have h3 := hmdeg m hm
      omega)
    have e : m * (X i * p) = X i * (m * p) := by ring
    rw [e]
    exact h1
  have hB : ∀ (d : σ →₀ ℕ) (i : σ), d.degree + 2 ≤ K →
      monomial d (1 : ZMod 2) * (X i ^ 2 - X i) ∈ annih C (zMul P G) := by
    intro d i hd
    rw [mem_annih]
    intro m hm
    have e : m * (monomial d (1 : ZMod 2) * (X i ^ 2 - X i))
        = (m * monomial d 1) * (X i * X i + X i) := by
      rw [CharTwo.sub_eq_add]
      ring
    rw [e]
    refine absorb hC _ _ (hC.bool i) ?_
    have h1 := totalDegree_mul m (monomial d (1 : ZMod 2))
    have h2 := totalDegree_monomial_one d
    have h3 := bool_totalDegree_le i
    have h4 := hmdeg m hm
    omega
  have step : ∀ j, j + 1 ≤ K →
      errRank C (zMul P G) (j + 1) * numMono (Fintype.card σ) j
        ≤ errRank C (zMul P G) j * numMono (Fintype.card σ) (j + 1) := by
    intro j hj
    rw [errRank_eq_map, errRank_eq_map]
    exact MonoRank.rank_ratio_monotone (annih C (zMul P G)) K hX hB j hj
  have hpos : ∀ j, 0 < numMono (Fintype.card σ) j := by
    intro j
    unfold numMono
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩
  intro k k' hkk' hk'
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  exact iterate_ratio (fun j => errRank C (zMul P G) j) (fun j => numMono (Fintype.card σ) j)
    K hpos step k t hk'

theorem rankRetention_used :
    ∀ (σ : Type) [Fintype σ] (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (D b k : ℕ)
      (H : Set (MvPolynomial σ (ZMod 2))) (G : Finset (MvPolynomial σ (ZMod 2))),
      DegClosed C D → (∀ h ∈ H, h.totalDegree ≤ b) → (∀ g ∈ G, g.totalDegree ≤ 1) →
      b + k + 2 ≤ D →
      ∃ J : Finset (MvPolynomial σ (ZMod 2)), J ⊆ G ∧
        errRank C (Set.image2 (fun h g => h * g) H ↑G) k
          ≤ 2 * errRank C ((fun h => h * ∑ g ∈ J, g) '' H) k := by
  classical
  intro σ _ C D b k H G hC hH hG hD
  have haff : ∀ i : ↥G, ∃ (a : ZMod 2) (B : σ → ZMod 2),
      (i : MvPolynomial σ (ZMod 2)) = affine a B := fun i => exists_affine _ (hG i i.2)
  choose a B hab using haff
  let hfun : ↥H → MvPolynomial σ (ZMod 2) := fun α => α
  obtain ⟨c, hc⟩ := rank_retention_closure (ι := ↥G) (τ := ↥H) C (polyLE σ k) D k b
    (fun p hp hdeg j => hC.mulX j p hp (by omega))
    (fun p hp j => absorb hC _ _ (hC.bool j) (by
      have h1 := bool_totalDegree_le (σ := σ) j
      omega))
    (fun f hf => (mem_restrictTotalDegree σ k f).1 hf)
    a B hfun (fun α => hH α α.2) hD
  set J : Finset (MvPolynomial σ (ZMod 2)) :=
    (Finset.univ.filter fun i : ↥G => c i = 1).map (Function.Embedding.subtype _) with hJdef
  have hJ : J ⊆ G := by
    intro g hg
    rw [hJdef, Finset.mem_map] at hg
    obtain ⟨i, -, rfl⟩ := hg
    exact i.2
  have hcomb : comb (fun i => affine (a i) (B i)) c = ∑ g ∈ J, g := by
    rw [hJdef, Finset.sum_map, Finset.sum_filter]
    unfold comb
    refine Finset.sum_congr rfl fun i _ => ?_
    show c i • affine (a i) (B i) = if c i = 1 then (i : MvPolynomial σ (ZMod 2)) else 0
    rw [← hab i]
    have hci : c i = 0 ∨ c i = 1 := by
      generalize c i = x
      revert x
      decide
    rcases hci with h | h
    · simp [h]
    · simp [h]
  have e1 : finrank (ZMod 2) ↥(LinearMap.range
        (LinearMap.pi fun i => mulMap C (polyLE σ k) hfun (affine (a i) (B i))))
      = errRank C (Set.image2 (fun h g => h * g) H ↑G) k := by
    refine errRank_eq_range C _ k _ fun f => ?_
    constructor
    · intro hz m hm
      obtain ⟨h, hh, g, hg, rfl⟩ := hm
      have hz' : mulMap C (polyLE σ k) hfun (affine (a ⟨g, hg⟩) (B ⟨g, hg⟩)) f = 0 :=
        congrFun hz ⟨g, hg⟩
      have h1 := (mulMap_apply_eq_zero C (polyLE σ k) hfun _ f).1 hz' ⟨h, hh⟩
      rw [← hab ⟨g, hg⟩] at h1
      have e : h * g * (f : MvPolynomial σ (ZMod 2)) = (f : MvPolynomial σ (ZMod 2)) * g * h := by
        ring
      rw [e]
      exact h1
    · intro hz
      funext i
      show mulMap C (polyLE σ k) hfun (affine (a i) (B i)) f = 0
      rw [mulMap_apply_eq_zero]
      intro α
      rw [← hab i]
      have h1 := hz ((α : MvPolynomial σ (ZMod 2)) * (i : MvPolynomial σ (ZMod 2)))
        (Set.mem_image2_of_mem α.2 (Finset.mem_coe.2 i.2))
      have e : (f : MvPolynomial σ (ZMod 2)) * (i : MvPolynomial σ (ZMod 2)) * hfun α
          = (α : MvPolynomial σ (ZMod 2)) * (i : MvPolynomial σ (ZMod 2)) * f := by
        show (f : MvPolynomial σ (ZMod 2)) * (i : MvPolynomial σ (ZMod 2)) * α = _
        ring
      rw [e]
      exact h1
  have e2 : finrank (ZMod 2) ↥(LinearMap.range
        (mulMap C (polyLE σ k) hfun (comb (fun i => affine (a i) (B i)) c)))
      = errRank C ((fun h => h * ∑ g ∈ J, g) '' H) k := by
    refine errRank_eq_range C _ k _ fun f => ?_
    rw [mulMap_apply_eq_zero, hcomb]
    constructor
    · rintro hz _ ⟨h, hh, rfl⟩
      have h1 := hz ⟨h, hh⟩
      have e : h * (∑ g ∈ J, g) * (f : MvPolynomial σ (ZMod 2))
          = (f : MvPolynomial σ (ZMod 2)) * (∑ g ∈ J, g) * h := by ring
      rw [e]
      exact h1
    · intro hz α
      have h1 := hz ((α : MvPolynomial σ (ZMod 2)) * ∑ g ∈ J, g) ⟨α, α.2, rfl⟩
      have e : (f : MvPolynomial σ (ZMod 2)) * (∑ g ∈ J, g) * hfun α
          = (α : MvPolynomial σ (ZMod 2)) * (∑ g ∈ J, g) * f := by
        show (f : MvPolynomial σ (ZMod 2)) * (∑ g ∈ J, g) * α = _
        ring
      rw [e]
      exact h1
  rw [e1, e2] at hc
  exact ⟨J, hJ, hc⟩

end Q.DegSizeRank
end M20

section M21
namespace Q.DegSizeGain
open PEqualNP.ProofComplexity

open MvPolynomial Module PEqualNP.ProofComplexity Q.DegSizePlan

def Stmt41 : Prop :=
  ∀ (σ : Type) [Fintype σ] (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (D a K : ℕ)
    (P : MvPolynomial σ (ZMod 2)) (G : Set (MvPolynomial σ (ZMod 2))),
    DegClosed C D → P.totalDegree ≤ a → (∀ g ∈ G, g.totalDegree ≤ 1) → a + K + 1 ≤ D →
    ∀ k k' : ℕ, k ≤ k' → k' ≤ K →
      errRank C (zMul P G) k' * numMono (Fintype.card σ) k
        ≤ errRank C (zMul P G) k * numMono (Fintype.card σ) k'

def Stmt35 : Prop :=
  ∀ (σ : Type) [Fintype σ] (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (D b k : ℕ)
    (H : Set (MvPolynomial σ (ZMod 2))) (G : Finset (MvPolynomial σ (ZMod 2))),
    DegClosed C D → (∀ h ∈ H, h.totalDegree ≤ b) → (∀ g ∈ G, g.totalDegree ≤ 1) →
    b + k + 2 ≤ D →
    ∃ J : Finset (MvPolynomial σ (ZMod 2)), J ⊆ G ∧
      errRank C (Set.image2 (fun h g => h * g) H ↑G) k
        ≤ 2 * errRank C ((fun h => h * ∑ g ∈ J, g) '' H) k

section LinearAlgebra

variable {V V' : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup V']
  [Module (ZMod 2) V']

theorem finrank_eq_map_add_inf_ker (g : V →ₗ[ZMod 2] V') (S : Submodule (ZMod 2) V)
    [FiniteDimensional (ZMod 2) S] :
    finrank (ZMod 2) S
      = finrank (ZMod 2) ↥(S.map g) + finrank (ZMod 2) ↥(S ⊓ LinearMap.ker g) := by
  have h := (g ∘ₗ S.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp] at h
  have e : finrank (ZMod 2) ↥((LinearMap.ker g).comap S.subtype)
      = finrank (ZMod 2) ↥(S ⊓ LinearMap.ker g) := by
    rw [← Submodule.map_comap_subtype]
    exact (Submodule.equivMapOfInjective S.subtype S.injective_subtype _).finrank_eq
  omega

theorem finrank_add_le (f : V →ₗ[ZMod 2] V) (A W : Submodule (ZMod 2) V)
    [FiniteDimensional (ZMod 2) A] [FiniteDimensional (ZMod 2) W] :
    finrank (ZMod 2) A + finrank (ZMod 2) W
      ≤ finrank (ZMod 2) ↥(A ⊓ W.comap f) + finrank (ZMod 2) ↥(A.map f ⊔ W) := by
  have h1 := finrank_eq_map_add_inf_ker (W.mkQ ∘ₗ f) A
  have h2 := finrank_eq_map_add_inf_ker W.mkQ (A.map f ⊔ W)
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at h1
  rw [Submodule.ker_mkQ, inf_eq_right.mpr le_sup_right] at h2
  have h3 : finrank (ZMod 2) ↥(A.map (W.mkQ ∘ₗ f))
      ≤ finrank (ZMod 2) ↥((A.map f ⊔ W).map W.mkQ) := by
    rw [Submodule.map_comp]
    exact Submodule.finrank_mono (Submodule.map_mono le_sup_left)
  omega

theorem codim_iInf {ι : Type} (E : Submodule (ZMod 2) V) [FiniteDimensional (ZMod 2) E]
    (W : ι → Submodule (ZMod 2) V) (hW : ∀ ν, W ν ≤ E) (S : Finset ι) :
    finrank (ZMod 2) E
      ≤ finrank (ZMod 2) ↥(E ⊓ ⨅ ν ∈ S, W ν)
        + ∑ ν ∈ S, (finrank (ZMod 2) E - finrank (ZMod 2) (W ν)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : (⨅ ν ∈ (∅ : Finset ι), W ν) = ⊤ := by simp
    rw [h0, inf_top_eq]
    exact Nat.le_add_right _ _
  | insert a s ha ih =>
    rw [Finset.iInf_insert, Finset.sum_insert ha, inf_left_comm]
    have : FiniteDimensional (ZMod 2) ↥(W a) := Submodule.finiteDimensional_of_le (hW a)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W a) (E ⊓ ⨅ ν ∈ s, W ν)
    have h2 : finrank (ZMod 2) ↥(W a ⊔ (E ⊓ ⨅ ν ∈ s, W ν)) ≤ finrank (ZMod 2) E :=
      Submodule.finrank_mono (sup_le (hW a) inf_le_left)
    have h3 : finrank (ZMod 2) (W a) ≤ finrank (ZMod 2) E := Submodule.finrank_mono (hW a)
    omega

end LinearAlgebra

section Poly

variable {σ : Type}

theorem mem_polyLE {k : ℕ} {f : MvPolynomial σ (ZMod 2)} :
    f ∈ polyLE σ k ↔ f.totalDegree ≤ k := by
  simp [polyLE, mem_restrictTotalDegree]

theorem deg_mul_le {p q : MvPolynomial σ (ZMod 2)} {a b : ℕ} (hp : p.totalDegree ≤ a)
    (hq : q.totalDegree ≤ b) : (p * q).totalDegree ≤ a + b :=
  (totalDegree_mul p q).trans (add_le_add hp hq)

theorem deg_one_add_le {q : MvPolynomial σ (ZMod 2)} (hq : q.totalDegree ≤ 1) :
    (1 + q).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le (by simp) hq)

theorem deg_idem_le {q : MvPolynomial σ (ZMod 2)} (hq : q.totalDegree ≤ 1) :
    (q * q + q).totalDegree ≤ 2 :=
  (totalDegree_add _ _).trans (max_le (deg_mul_le hq hq) (by omega))

theorem deg_le_one_of_mem_span {G : Set (MvPolynomial σ (ZMod 2))}
    (hG : ∀ g ∈ G, g.totalDegree ≤ 1) {q : MvPolynomial σ (ZMod 2)}
    (hq : q ∈ Submodule.span (ZMod 2) G) : q.totalDegree ≤ 1 :=
  mem_polyLE.mp (Submodule.span_le.mpr (fun g hg => mem_polyLE.mpr (hG g hg)) hq)

theorem deg_prod_le {t : ℕ} (qs : Fin t → MvPolynomial σ (ZMod 2))
    (h : ∀ j, (qs j).totalDegree ≤ 1) : (∏ j, (1 + qs j)).totalDegree ≤ t := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ j : Fin t, (1 + qs j).totalDegree ≤ ∑ _j : Fin t, 1 :=
        Finset.sum_le_sum (fun j _ => deg_one_add_le (h j))
    _ = t := by simp

theorem eq_zero_of_sum_eq_zero (u : σ →₀ ℕ) (h : (u.sum fun _ e => e) = 0) : u = 0 := by
  rw [Finsupp.sum] at h
  ext i
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hi
  exact hi ((Finset.sum_eq_zero_iff.mp h) i (Finsupp.mem_support_iff.mpr hi))

theorem exists_single_add (u : σ →₀ ℕ) (h : u ≠ 0) :
    ∃ (v : σ) (u' : σ →₀ ℕ), u = Finsupp.single v 1 + u' ∧
      (u.sum fun _ e => e) = 1 + (u'.sum fun _ e => e) := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, u v ≠ 0 := by
    by_contra hcon
    refine h (Finsupp.ext (fun a => ?_))
    by_contra ha
    exact hcon ⟨a, ha⟩
  have hu : u = Finsupp.single v 1 + (u - Finsupp.single v 1) := by
    ext i
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hvi
    · subst hvi; omega
    · omega
  refine ⟨v, u - Finsupp.single v 1, hu, ?_⟩
  conv_lhs => rw [hu]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

variable {C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))} {D : ℕ}

theorem absorb_monomial (hC : DegClosed C D) :
    ∀ (n : ℕ) (u : σ →₀ ℕ) (c : ZMod 2) (f : MvPolynomial σ (ZMod 2)),
      (u.sum fun _ e => e) = n → f ∈ C → n + f.totalDegree ≤ D → monomial u c * f ∈ C := by
  intro n
  induction n with
  | zero =>
    intro u c f hu hf _
    have h0 : u = 0 := eq_zero_of_sum_eq_zero u hu
    subst h0
    have hm : monomial (0 : σ →₀ ℕ) c = MvPolynomial.C c := rfl
    rw [hm, C_mul']
    exact C.smul_mem c hf
  | succ n ih =>
    intro u c f hu hf hd
    have h0 : u ≠ 0 := by rintro rfl; simp at hu
    obtain ⟨v, u', rfl, hs⟩ := exists_single_add u h0
    rw [monomial_single_add, pow_one, mul_assoc]
    have hm := ih u' c f (by omega) hf (by omega)
    refine hC.mulX v _ hm ?_
    have h1 := totalDegree_mul (monomial u' c) f
    have h2 : (monomial u' c).totalDegree ≤ (u'.sum fun _ e => e) := totalDegree_monomial_le u' c
    omega

theorem absorb (hC : DegClosed C D) {f g : MvPolynomial σ (ZMod 2)} (hf : f ∈ C)
    (h : g.totalDegree + f.totalDegree ≤ D) : g * f ∈ C := by
  have e : g * f = ∑ u ∈ g.support, monomial u (g.coeff u) * f := by
    rw [← Finset.sum_mul, support_sum_monomial_coeff]
  rw [e]
  refine C.sum_mem fun u hu => ?_
  have h1 : (u.sum fun _ e => e) ≤ g.totalDegree := le_totalDegree hu
  exact absorb_monomial hC _ u _ f rfl hf (by omega)

theorem idem_monomial (hC : DegClosed C D) (u : σ →₀ ℕ) (c : ZMod 2)
    (hu : (u.sum fun _ e => e) ≤ 1) :
    monomial u c * monomial u c + monomial u c ∈ C := by
  have hc : c = 0 ∨ c = 1 := by revert c; decide
  rcases hc with rfl | rfl
  · simp
  · by_cases h0 : u = 0
    · subst h0
      have hm : (monomial (0 : σ →₀ ℕ) (1 : ZMod 2)) = 1 := rfl
      rw [hm, one_mul, CharTwo.add_self_eq_zero]
      exact C.zero_mem
    · obtain ⟨v, u', rfl, hs⟩ := exists_single_add u h0
      have hu' : u' = 0 := eq_zero_of_sum_eq_zero u' (by omega)
      subst hu'
      rw [add_zero]
      exact hC.bool v

theorem affine_idem (hC : DegClosed C D) (g : MvPolynomial σ (ZMod 2))
    (hg : g.totalDegree ≤ 1) : g * g + g ∈ C := by
  classical
  have key : ∀ (s : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → ZMod 2),
      (∀ u ∈ s, (u.sum fun _ e => e) ≤ 1) →
      (∑ u ∈ s, monomial u (c u)) * (∑ u ∈ s, monomial u (c u))
        + ∑ u ∈ s, monomial u (c u) ∈ C := by
    intro s c
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha]
      have e : ∀ m r : MvPolynomial σ (ZMod 2),
          (m + r) * (m + r) + (m + r) = (m * m + m) + (r * r + r) := by
        intro m r
        linear_combination CharTwo.add_self_eq_zero (m * r)
      rw [e]
      exact C.add_mem (idem_monomial hC a (c a) (hs a (Finset.mem_insert_self a s)))
        (ih (fun u hu => hs u (Finset.mem_insert_of_mem hu)))
  have h := key g.support (fun u => g.coeff u)
    (fun u hu => (le_totalDegree hu).trans hg)
  rwa [support_sum_monomial_coeff] at h

theorem errKer_le (M : Set (MvPolynomial σ (ZMod 2))) (k : ℕ) :
    errKer C M k ≤ polyLE σ k := by
  unfold errKer
  exact inf_le_left

instance errKer_finite [Fintype σ] (M : Set (MvPolynomial σ (ZMod 2))) (k : ℕ) :
    FiniteDimensional (ZMod 2) ↥(errKer C M k) :=
  Submodule.finiteDimensional_of_le (errKer_le M k)

theorem mem_errKer_zMul {P : MvPolynomial σ (ZMod 2)} {G : Set (MvPolynomial σ (ZMod 2))}
    {k : ℕ} {f : MvPolynomial σ (ZMod 2)} :
    f ∈ errKer C (zMul P G) k ↔ f.totalDegree ≤ k ∧ ∀ g ∈ G, P * g * f ∈ C := by
  rw [mem_errKer]
  simp [zMul]

theorem numMono_pos (n k : ℕ) : 0 < numMono n k := by
  unfold numMono
  have h : ∑ j ∈ Finset.range 1, n.choose j ≤ ∑ j ∈ Finset.range (k + 1), n.choose j :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have h1 : ∑ j ∈ Finset.range 1, n.choose j = 1 := by simp
  omega

theorem numMono_mono (n : ℕ) {k k' : ℕ} (h : k ≤ k') : numMono n k ≤ numMono n k' := by
  unfold numMono
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

theorem errRank_one_le [Fintype σ] (hC : DegClosed C D) {G : Set (MvPolynomial σ (ZMod 2))}
    (hG : ∀ g ∈ G, g.totalDegree ≤ 1) {K : ℕ} (hD : K + 1 ≤ D) :
    errRank C (zMul 1 G) K ≤ hCodim C K := by
  have hle : C ⊓ polyLE σ K ≤ errKer C (zMul 1 G) K := by
    intro f hf
    have hfC : f ∈ C := hf.1
    have hfE : f.totalDegree ≤ K := mem_polyLE.mp hf.2
    rw [mem_errKer_zMul]
    refine ⟨hfE, fun g hg => ?_⟩
    rw [one_mul]
    have h1 := hG g hg
    exact absorb hC hfC (by omega)
  have h2 := Submodule.finrank_mono hle
  unfold errRank hCodim
  omega

end Poly

theorem gain (h35 : Stmt35) :
    ∀ (σ : Type) [Fintype σ] (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (D a K : ℕ)
      (P : MvPolynomial σ (ZMod 2)) (G : Finset (MvPolynomial σ (ZMod 2))),
      DegClosed C D → P.totalDegree ≤ a → (∀ g ∈ G, g.totalDegree ≤ 1) → 1 ≤ K →
      a + K + 2 ≤ D →
      ∃ q ∈ Submodule.span (ZMod 2) (↑G : Set (MvPolynomial σ (ZMod 2))),
        2 * errRank C (zMul (P * (1 + q)) ↑G) K + errRank C (zMul P ↑G) (K - 1)
          ≤ 2 * errRank C (zMul P ↑G) K := by
  intro σ _ C D a K P G hC hP hG hK hD
  have hG' : ∀ g ∈ (↑G : Set (MvPolynomial σ (ZMod 2))), g.totalDegree ≤ 1 :=
    fun g hg => hG g (Finset.mem_coe.mp hg)
  obtain ⟨J, hJ, hrr⟩ := h35 σ C D a (K - 1) {P} G hC
    (by intro h hh; rw [Set.mem_singleton_iff.mp hh]; exact hP) hG (by omega)
  obtain ⟨q, hqdef⟩ : ∃ q, q = ∑ g ∈ J, g := ⟨_, rfl⟩
  rw [← hqdef, Set.image_singleton, Set.image2_singleton_left] at hrr
  have hrr' : errRank C (zMul P ↑G) (K - 1) ≤ 2 * errRank C {P * q} (K - 1) := hrr
  have hqs : q ∈ Submodule.span (ZMod 2) (↑G : Set (MvPolynomial σ (ZMod 2))) := by
    rw [hqdef]
    exact Submodule.sum_mem _ (fun g hg => Submodule.subset_span (Finset.mem_coe.mpr (hJ hg)))
  have hq1 : q.totalDegree ≤ 1 := deg_le_one_of_mem_span hG' hqs
  have hidem : q * q + q ∈ C := affine_idem hC q hq1
  have hidem2 := deg_idem_le hq1
  refine ⟨q, hqs, ?_⟩

  have hi : polyLE σ (K - 1) ⊓ (errKer C (zMul P ↑G) K).comap (LinearMap.mulLeft (ZMod 2) q)
      ≤ errKer C {P * q} (K - 1) := by
    intro f hf
    have hfd : f.totalDegree ≤ K - 1 := mem_polyLE.mp hf.1
    have hfW : q * f ∈ errKer C (zMul P ↑G) K := hf.2
    rw [mem_errKer_zMul] at hfW
    rw [mem_errKer]
    refine ⟨hfd, ?_⟩
    intro m hm
    rw [Set.mem_singleton_iff.mp hm]
    have hsum : P * q * (q * f) ∈ C := by
      have e : ∑ g ∈ J, P * g * (q * f) = P * q * (q * f) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, ← hqdef]
      rw [← e]
      exact C.sum_mem (fun g hg => hfW.2 g (Finset.mem_coe.mpr (hJ hg)))
    have hid : (P * f) * (q * q + q) ∈ C := by
      have hd1 := deg_mul_le hP hfd
      exact absorb hC hidem (by omega)
    have e : P * q * (q * f) + (P * f) * (q * q + q) = P * q * f := by
      linear_combination CharTwo.add_self_eq_zero (P * q * (q * f))
    rw [← e]
    exact C.add_mem hsum hid

  have hii : (polyLE σ (K - 1)).map (LinearMap.mulLeft (ZMod 2) q) ⊔ errKer C (zMul P ↑G) K
      ≤ errKer C (zMul (P * (1 + q)) ↑G) K := by
    refine sup_le ?_ ?_
    · rintro _ ⟨f, hfA, rfl⟩
      have hfd : f.totalDegree ≤ K - 1 := mem_polyLE.mp hfA
      change q * f ∈ errKer C (zMul (P * (1 + q)) ↑G) K
      rw [mem_errKer_zMul]
      have hd0 := deg_mul_le hq1 hfd
      refine ⟨by omega, ?_⟩
      intro g hg
      have hd1 := deg_mul_le (deg_mul_le hP (hG' g hg)) hfd
      have e : P * (1 + q) * g * (q * f) = (P * g * f) * (q * q + q) := by ring
      rw [e]
      exact absorb hC hidem (by omega)
    · intro f hf
      rw [mem_errKer_zMul] at hf ⊢
      refine ⟨hf.1, ?_⟩
      intro g hg
      have hd1 := deg_mul_le (deg_mul_le hP (hG' g hg)) hf.1
      have hd2 := deg_one_add_le hq1
      have e : P * (1 + q) * g * f = (1 + q) * (P * g * f) := by ring
      rw [e]
      exact absorb hC (hf.2 g hg) (by omega)
  have key := finrank_add_le (LinearMap.mulLeft (ZMod 2) q) (polyLE σ (K - 1))
    (errKer C (zMul P ↑G) K)
  have k1 := Submodule.finrank_mono hi
  have k2 := Submodule.finrank_mono hii
  have k3 : finrank (ZMod 2) ↥(errKer C {P * q} (K - 1)) ≤ finrank (ZMod 2) (polyLE σ (K - 1)) :=
    Submodule.finrank_mono (errKer_le _ _)
  have k4 : finrank (ZMod 2) ↥(errKer C (zMul (P * (1 + q)) ↑G) K)
      ≤ finrank (ZMod 2) (polyLE σ K) := Submodule.finrank_mono (errKer_le _ _)
  have k5 : finrank (ZMod 2) ↥(errKer C (zMul P ↑G) K) ≤ finrank (ZMod 2) (polyLE σ K) :=
    Submodule.finrank_mono (errKer_le _ _)
  unfold errRank at hrr' ⊢
  omega

theorem greedy_arith {c c' c1 h n K t : ℕ} (h1 : 2 * c' + c1 ≤ 2 * c)
    (h2 : c * numMono n (K - 1) ≤ c1 * numMono n K)
    (hb : (c : ℝ) ≤ h * (1 - eta n K) ^ t) :
    (c' : ℝ) ≤ h * (1 - eta n K) ^ (t + 1) := by
  have hN : (0 : ℝ) < numMono n K := by exact_mod_cast numMono_pos n K
  have hN1 : (numMono n (K - 1) : ℝ) ≤ numMono n K := by
    exact_mod_cast numMono_mono n (Nat.sub_le K 1)
  have h1' : (2 : ℝ) * c' + c1 ≤ 2 * c := by exact_mod_cast h1
  have h2' : (c : ℝ) * numMono n (K - 1) ≤ c1 * numMono n K := by exact_mod_cast h2
  have hx : 0 ≤ 1 - eta n K := by
    have hle : eta n K ≤ 1 := by
      unfold eta
      exact (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have he : (c : ℝ) * eta n K ≤ c1 / 2 := by
    unfold eta
    have e1 : (c : ℝ) * (numMono n (K - 1) / (2 * numMono n K))
        = (c * numMono n (K - 1)) / (2 * numMono n K) := by ring
    have e2 : (c1 : ℝ) / 2 = (c1 * numMono n K) / (2 * numMono n K) := by field_simp
    rw [e1, e2]
    gcongr
  calc (c' : ℝ) ≤ c * (1 - eta n K) := by linarith
    _ ≤ (h * (1 - eta n K) ^ t) * (1 - eta n K) := mul_le_mul_of_nonneg_right hb hx
    _ = h * (1 - eta n K) ^ (t + 1) := by ring

theorem greedy (h41 : Stmt41) (h35 : Stmt35) :
    ∀ (σ : Type) [Fintype σ] (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (D K t : ℕ)
      (G : Finset (MvPolynomial σ (ZMod 2))),
      DegClosed C D → (∀ g ∈ G, g.totalDegree ≤ 1) → 1 ≤ K → K + t + 1 ≤ D →
      ∃ qs : Fin t → MvPolynomial σ (ZMod 2),
        (∀ j, qs j ∈ Submodule.span (ZMod 2) (↑G : Set (MvPolynomial σ (ZMod 2)))) ∧
        (errRank C (zMul (∏ j, (1 + qs j)) ↑G) K : ℝ)
          ≤ hCodim C K * (1 - eta (Fintype.card σ) K) ^ t := by
  intro σ _ C D K t G hC hG hK
  have hG' : ∀ g ∈ (↑G : Set (MvPolynomial σ (ZMod 2))), g.totalDegree ≤ 1 :=
    fun g hg => hG g (Finset.mem_coe.mp hg)
  induction t with
  | zero =>
    intro hD
    refine ⟨fun _ => 0, fun j => j.elim0, ?_⟩
    rw [Fin.prod_univ_zero, pow_zero, mul_one]
    exact_mod_cast errRank_one_le hC hG' (by omega)
  | succ t ih =>
    intro hD
    obtain ⟨qs, hqs, hb⟩ := ih (by omega)
    have hP : (∏ j, (1 + qs j)).totalDegree ≤ t :=
      deg_prod_le qs (fun j => deg_le_one_of_mem_span hG' (hqs j))
    obtain ⟨q, hq, hgain⟩ := gain h35 σ C D t K _ G hC hP hG hK (by omega)
    have h41' := h41 σ C D t K _ (↑G) hC hP hG' (by omega) (K - 1) K (by omega) le_rfl
    refine ⟨Fin.snoc (α := fun _ => MvPolynomial σ (ZMod 2)) qs q, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [Fin.snoc_last]; exact hq
      · rw [Fin.snoc_castSucc]; exact hqs i
    · rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact greedy_arith hgain h41' hb

theorem common (h41 : Stmt41) (h35 : Stmt35) :
    ∀ (σ : Type) [Fintype σ] (C : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (D K t : ℕ)
      (ι : Type) (S : Finset ι) (G : ι → Finset (MvPolynomial σ (ZMod 2))),
      DegClosed C D → (1 : MvPolynomial σ (ZMod 2)) ∉ C →
      (∀ ν ∈ S, ∀ g ∈ G ν, g.totalDegree ≤ 1) → 1 ≤ K → K + t + 1 ≤ D →
      (S.card : ℝ) * (1 - eta (Fintype.card σ) K) ^ t < 1 →
      ∃ (f : MvPolynomial σ (ZMod 2)) (qs : ι → Fin t → MvPolynomial σ (ZMod 2)),
        f.totalDegree ≤ K ∧ f ∉ C ∧
        (∀ ν ∈ S, ∀ j,
          qs ν j ∈ Submodule.span (ZMod 2) (↑(G ν) : Set (MvPolynomial σ (ZMod 2)))) ∧
        ∀ ν ∈ S, ∀ g ∈ G ν, (∏ j, (1 + qs ν j)) * g * f ∈ C := by
  classical
  intro σ _ C D K t ι S G hC h1 hG hK hD hlt
  have hg : ∀ ν, ∃ qs : Fin t → MvPolynomial σ (ZMod 2), ν ∈ S →
      ((∀ j, qs j ∈ Submodule.span (ZMod 2) (↑(G ν) : Set (MvPolynomial σ (ZMod 2)))) ∧
        (errRank C (zMul (∏ j, (1 + qs j)) ↑(G ν)) K : ℝ)
          ≤ hCodim C K * (1 - eta (Fintype.card σ) K) ^ t) := by
    intro ν
    by_cases hν : ν ∈ S
    · obtain ⟨qs, h⟩ := greedy h41 h35 σ C D K t (G ν) hC (hG ν hν) hK hD
      exact ⟨qs, fun _ => h⟩
    · exact ⟨fun _ => 0, fun h => absurd h hν⟩
  choose qs hqs using hg
  have : FiniteDimensional (ZMod 2) ↥(C ⊓ polyLE σ K) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hCE : finrank (ZMod 2) ↥(C ⊓ polyLE σ K) ≤ finrank (ZMod 2) (polyLE σ K) :=
    Submodule.finrank_mono inf_le_right

  have hpos : 0 < hCodim C K := by
    by_contra h0
    have hle : finrank (ZMod 2) (polyLE σ K) ≤ finrank (ZMod 2) ↥(C ⊓ polyLE σ K) := by
      unfold hCodim at h0
      omega
    have heq := Submodule.eq_of_le_of_finrank_le
      (inf_le_right : C ⊓ polyLE σ K ≤ polyLE σ K) hle
    have hone : (1 : MvPolynomial σ (ZMod 2)) ∈ C ⊓ polyLE σ K := by
      rw [heq]
      exact mem_polyLE.mpr (by simp)
    exact h1 hone.1

  have hsum : ∑ ν ∈ S, errRank C (zMul (∏ j, (1 + qs ν j)) ↑(G ν)) K < hCodim C K := by
    have hR : ((∑ ν ∈ S, errRank C (zMul (∏ j, (1 + qs ν j)) ↑(G ν)) K : ℕ) : ℝ)
        < (hCodim C K : ℝ) := by
      push_cast
      calc ∑ ν ∈ S, (errRank C (zMul (∏ j, (1 + qs ν j)) ↑(G ν)) K : ℝ)
          ≤ ∑ _ν ∈ S, ((hCodim C K : ℝ) * (1 - eta (Fintype.card σ) K) ^ t) :=
            Finset.sum_le_sum (fun ν hν => (hqs ν hν).2)
        _ = (hCodim C K : ℝ) * ((S.card : ℝ) * (1 - eta (Fintype.card σ) K) ^ t) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ < (hCodim C K : ℝ) * 1 := mul_lt_mul_of_pos_left hlt (by exact_mod_cast hpos)
        _ = (hCodim C K : ℝ) := mul_one _
    exact_mod_cast hR
  have hcod : finrank (ZMod 2) (polyLE σ K)
      ≤ finrank (ZMod 2)
          ↥(polyLE σ K ⊓ ⨅ ν ∈ S, errKer C (zMul (∏ j, (1 + qs ν j)) ↑(G ν)) K)
        + ∑ ν ∈ S, errRank C (zMul (∏ j, (1 + qs ν j)) ↑(G ν)) K :=
    codim_iInf (polyLE σ K) (fun ν => errKer C (zMul (∏ j, (1 + qs ν j)) ↑(G ν)) K)
      (fun ν => errKer_le _ _) S
  have hnot : ¬ (polyLE σ K ⊓ ⨅ ν ∈ S, errKer C (zMul (∏ j, (1 + qs ν j)) ↑(G ν)) K)
      ≤ C ⊓ polyLE σ K := by
    intro hle
    have hm := Submodule.finrank_mono hle
    unfold hCodim at hsum
    omega
  obtain ⟨f, hfI, hfC⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  have hfE : f ∈ polyLE σ K := hfI.1
  refine ⟨f, qs, mem_polyLE.mp hfE, fun hc => hfC ⟨hc, hfE⟩, fun ν hν => (hqs ν hν).1, ?_⟩
  intro ν hν g hg
  have hfW : f ∈ errKer C (zMul (∏ j, (1 + qs ν j)) ↑(G ν)) K := by
    exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hfI.2 ν) hν
  exact (mem_errKer_zMul.mp hfW).2 g (Finset.mem_coe.mpr hg)

end Q.DegSizeGain
end M21

section M22
namespace Q.Helpers
open PEqualNP.ProofComplexity

open PEqualNP.ProofComplexity

theorem resolvent_sound {V : Type} [DecidableEq V] (a : V → Bool) {C D R : Clause V}
    (h : IsResolvent C D R) (hC : ClauseSat a C) (hD : ClauseSat a D) : ClauseSat a R := by
  obtain ⟨v, -, -, rfl⟩ := h
  obtain ⟨l, hl, hal⟩ := hC
  obtain ⟨l', hl', hal'⟩ := hD
  by_cases h : l = (v, true)
  · subst h
    refine ⟨l', Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hl'⟩), hal'⟩
    rintro rfl
    simp_all
  · exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, hl⟩), hal⟩

theorem derivation_sound {V : Type} [DecidableEq V] (a : V → Bool) {F : Set (Clause V)}
    {π : List (Clause V)} (h : IsDerivation F π) (ha : Satisfies a F) :
    ∀ C ∈ π, ClauseSat a C := by
  induction h with
  | nil => intro C hC; simp at hC
  | ax _ hCF ih =>
    intro E hE
    rcases List.mem_cons.mp hE with rfl | hE
    · exact ha _ hCF
    · exact ih E hE
  | res _ hC hD hR ih =>
    intro E hE
    rcases List.mem_cons.mp hE with rfl | hE
    · exact resolvent_sound a hR (ih _ hC) (ih _ hD)
    · exact ih E hE

end Q.Helpers
end M22

section M23
namespace Q.Helpers
open PEqualNP.ProofComplexity

open PEqualNP.ProofComplexity

abbrev PVar (n : ℕ) : Type := Fin (n + 1) × Fin n

abbrev Crit (n : ℕ) : Type := Fin (n + 1) ≃ Option (Fin n)

def asg {n : ℕ} (e : Crit n) : PVar n → Bool := fun p => decide (e p.1 = some p.2)

def Ext {n : ℕ} (ρ : Finset (PVar n)) (e : Crit n) : Prop := ∀ p ∈ ρ, e p.1 = some p.2

def freeP {n : ℕ} (ρ : Finset (PVar n)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i => ∀ p ∈ ρ, p.1 ≠ i)

def freeH {n : ℕ} (ρ : Finset (PVar n)) : Finset (Fin n) :=
  Finset.univ.filter (fun j => ∀ p ∈ ρ, p.2 ≠ j)

def Valid {n : ℕ} (ρ : Finset (PVar n)) : Prop := ∀ i ∈ freeP ρ, ∃ e : Crit n, Ext ρ e ∧ e i = none

def Imp {n : ℕ} (ρ : Finset (PVar n)) (S : Finset (Fin (n + 1))) (C : Clause (PVar n)) : Prop :=
  ∀ e : Crit n, Ext ρ e → (∀ i ∈ S, e i ≠ none) → ClauseSat (asg e) C

def mono {n : ℕ} (C : Clause (PVar n)) : Finset (PVar n) :=
  Finset.univ.filter (fun p => (p, true) ∈ C ∨ ∃ i : Fin (n + 1), i ≠ p.1 ∧ ((i, p.2), false) ∈ C)

def monoFree {n : ℕ} (ρ : Finset (PVar n)) (C : Clause (PVar n)) : Finset (PVar n) :=
  (mono C).filter (fun p => p.1 ∈ freeP ρ ∧ p.2 ∈ freeH ρ)

theorem mem_freeP {n : ℕ} {ρ : Finset (PVar n)} {i : Fin (n + 1)} :
    i ∈ freeP ρ ↔ ∀ p ∈ ρ, p.1 ≠ i := by simp [freeP]

theorem mem_freeH {n : ℕ} {ρ : Finset (PVar n)} {j : Fin n} :
    j ∈ freeH ρ ↔ ∀ p ∈ ρ, p.2 ≠ j := by simp [freeH]

theorem mem_mono {n : ℕ} {C : Clause (PVar n)} {p : PVar n} :
    p ∈ mono C ↔ ((p, true) ∈ C ∨ ∃ i : Fin (n + 1), i ≠ p.1 ∧ ((i, p.2), false) ∈ C) := by
  simp [mono]

theorem sat_of_mem_mono {n : ℕ} {C : Clause (PVar n)} {e : Crit n} {p : PVar n}
    (hp : p ∈ mono C) (he : e p.1 = some p.2) : ClauseSat (asg e) C := by
  rcases mem_mono.mp hp with h | ⟨i, hi, h⟩
  · exact ⟨(p, true), h, by simp [asg, he]⟩
  · refine ⟨((i, p.2), false), h, ?_⟩
    have : e i ≠ some p.2 := fun h' => hi (e.injective (h'.trans he.symm))
    simp [asg, this]

theorem imp_axiom {n : ℕ} (ρ : Finset (PVar n)) {C : Clause (PVar n)} (hC : C ∈ PHP (n + 1) n) :
    ∃ S : Finset (Fin (n + 1)), Imp ρ S C ∧ S.card ≤ 1 := by
  rcases hC with ⟨i, rfl⟩ | ⟨i, i', j, hii, rfl⟩
  · refine ⟨{i}, ?_, by simp⟩
    intro e _ hS
    have hi : e i ≠ none := hS i (Finset.mem_singleton_self i)
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hi
    exact ⟨((i, j), true), Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, by simp [asg, hj]⟩
  · refine ⟨∅, ?_, by simp⟩
    intro e _ _
    by_cases h : e i = some j
    · refine ⟨((i', j), false), by simp, ?_⟩
      have : e i' ≠ some j := fun h' => hii (e.injective (h.trans h'.symm))
      simp [asg, this]
    · exact ⟨((i, j), false), by simp, by simp [asg, h]⟩

theorem imp_resolvent {n : ℕ} (ρ : Finset (PVar n)) {S T : Finset (Fin (n + 1))}
    {C D R : Clause (PVar n)} (hR : IsResolvent C D R) (hC : Imp ρ S C) (hD : Imp ρ T D) :
    Imp ρ (S ∪ T) R := by
  intro e he hST
  exact resolvent_sound _ hR
    (hC e he fun i hi => hST i (Finset.mem_union_left _ hi))
    (hD e he fun i hi => hST i (Finset.mem_union_right _ hi))

theorem freeP_subset_of_imp_empty {n : ℕ} {ρ : Finset (PVar n)} (hρ : Valid ρ)
    {S : Finset (Fin (n + 1))} (hS : Imp ρ S ∅) : freeP ρ ⊆ S := by
  intro i hi
  by_contra hiS
  obtain ⟨e, he, hei⟩ := hρ i hi
  have hsat : ClauseSat (asg e) ∅ := by
    apply hS e he
    intro i' hi' h'
    exact hiS (e.injective (hei.trans h'.symm) ▸ hi')
  obtain ⟨l, hl, -⟩ := hsat
  simp at hl

theorem exists_min_imp {n : ℕ} (ρ : Finset (PVar n)) {S : Finset (Fin (n + 1))}
    {C : Clause (PVar n)} (hS : Imp ρ S C) :
    ∃ S₀ : Finset (Fin (n + 1)), Imp ρ S₀ C ∧ S₀.card ≤ S.card ∧
      ∀ S' : Finset (Fin (n + 1)), Imp ρ S' C → S₀.card ≤ S'.card := by
  classical
  have hex : ∃ k, ∃ S' : Finset (Fin (n + 1)), Imp ρ S' C ∧ S'.card = k := ⟨_, S, hS, rfl⟩
  obtain ⟨S₀, hS₀, hcard⟩ := Nat.find_spec hex
  refine ⟨S₀, hS₀, ?_, ?_⟩
  · rw [hcard]; exact Nat.find_min' hex ⟨S, hS, rfl⟩
  · intro S' hS'
    rw [hcard]; exact Nat.find_min' hex ⟨S', hS', rfl⟩

def Medium {n : ℕ} (ρ : Finset (PVar n)) (C : Clause (PVar n)) : Prop :=
  ∃ S : Finset (Fin (n + 1)), Imp ρ S C ∧
    (∀ S' : Finset (Fin (n + 1)), Imp ρ S' C → S.card ≤ S'.card) ∧
    (freeP ρ).card < 3 * S.card ∧ 3 * S.card ≤ 2 * (freeP ρ).card

theorem medium_or_small {n : ℕ} (ρ : Finset (PVar n)) (hf : 2 ≤ (freeP ρ).card)
    {π : List (Clause (PVar n))} (hπ : IsDerivation (PHP (n + 1) n) π) :
    (∃ C ∈ π, Medium ρ C) ∨
      ∀ C ∈ π, ∃ S : Finset (Fin (n + 1)), Imp ρ S C ∧ 3 * S.card ≤ (freeP ρ).card := by
  have step : ∀ (C : Clause (PVar n)) (S : Finset (Fin (n + 1))), Imp ρ S C →
      3 * S.card ≤ 2 * (freeP ρ).card →
      Medium ρ C ∨ ∃ S : Finset (Fin (n + 1)), Imp ρ S C ∧ 3 * S.card ≤ (freeP ρ).card := by
    intro C S hS hcard
    obtain ⟨S₀, hS₀, hle, hmin⟩ := exists_min_imp ρ hS
    by_cases h : 3 * S₀.card ≤ (freeP ρ).card
    · exact Or.inr ⟨S₀, hS₀, h⟩
    · exact Or.inl ⟨S₀, hS₀, hmin, by omega, by omega⟩
  induction hπ with
  | nil => exact Or.inr (by simp)
  | @ax π C _ hC ih =>
    rcases ih with ⟨E, hE, hmed⟩ | hsmall
    · exact Or.inl ⟨E, List.mem_cons_of_mem _ hE, hmed⟩
    · obtain ⟨S, hS, hcard⟩ := imp_axiom ρ hC
      rcases step C S hS (by omega) with hmed | hsm
      · exact Or.inl ⟨C, List.mem_cons_self, hmed⟩
      · refine Or.inr fun E hE => ?_
        rcases List.mem_cons.mp hE with rfl | hE
        · exact hsm
        · exact hsmall E hE
  | @res π C D R _ hC hD hR ih =>
    rcases ih with ⟨E, hE, hmed⟩ | hsmall
    · exact Or.inl ⟨E, List.mem_cons_of_mem _ hE, hmed⟩
    · obtain ⟨S, hS, hScard⟩ := hsmall C hC
      obtain ⟨T, hT, hTcard⟩ := hsmall D hD
      have hU := imp_resolvent ρ hR hS hT
      have hUcard : (S ∪ T).card ≤ S.card + T.card := Finset.card_union_le S T
      rcases step R (S ∪ T) hU (by omega) with hmed | hsm
      · exact Or.inl ⟨R, List.mem_cons_self, hmed⟩
      · refine Or.inr fun E hE => ?_
        rcases List.mem_cons.mp hE with rfl | hE
        · exact hsm
        · exact hsmall E hE

theorem exists_medium {n : ℕ} {ρ : Finset (PVar n)} (hρ : Valid ρ) (hf : 2 ≤ (freeP ρ).card)
    {π : List (Clause (PVar n))} (hπ : IsRefutation (PHP (n + 1) n) π) :
    ∃ C ∈ π, Medium ρ C := by
  rcases medium_or_small ρ hf hπ.1 with h | h
  · exact h
  · obtain ⟨S, hS, hcard⟩ := h ∅ hπ.2
    have := Finset.card_le_card (freeP_subset_of_imp_empty hρ hS)
    omega

end Q.Helpers
end M23

section M24
namespace Q.Helpers
open PEqualNP.ProofComplexity

open PEqualNP.ProofComplexity

theorem mem_mono_of_swap {n : ℕ} {C : Clause (PVar n)} {e : Crit n} {i j : Fin (n + 1)}
    {l : Fin n} (hei : e i = none) (hej : e j = some l) (hfalse : ¬ ClauseSat (asg e) C)
    (hsat : ClauseSat (asg ((Equiv.swap i j).trans e)) C) : (i, l) ∈ mono C := by
  obtain ⟨⟨⟨p, q⟩, s⟩, hlit, hval⟩ := hsat
  have hval' : asg e (p, q) ≠ s := fun h => hfalse ⟨((p, q), s), hlit, h⟩
  cases s
  · have h1 : e (Equiv.swap i j p) ≠ some q := of_decide_eq_false hval
    have h2 : e p = some q := by simpa [asg] using hval'
    by_cases hpi : p = i
    · subst hpi
      rw [hei] at h2
      exact absurd h2 (Option.some_ne_none q).symm
    · by_cases hpj : p = j
      · subst hpj
        have hq : l = q := Option.some.inj (hej.symm.trans h2)
        subst hq
        exact mem_mono.mpr (Or.inr ⟨p, hpi, hlit⟩)
      · rw [Equiv.swap_apply_of_ne_of_ne hpi hpj] at h1
        exact absurd h2 h1
  · have h1 : e (Equiv.swap i j p) = some q := of_decide_eq_true hval
    have h2 : e p ≠ some q := by simpa [asg] using hval'
    by_cases hpi : p = i
    · subst hpi
      rw [Equiv.swap_apply_left, hej] at h1
      have hq : l = q := Option.some.inj h1
      subst hq
      exact mem_mono.mpr (Or.inl hlit)
    · by_cases hpj : p = j
      · subst hpj
        rw [Equiv.swap_apply_right, hei] at h1
        exact absurd h1 (Option.some_ne_none q).symm
      · rw [Equiv.swap_apply_of_ne_of_ne hpi hpj] at h1
        exact absurd h1 h2

theorem medium_wide {n : ℕ} {ρ : Finset (PVar n)} {C : Clause (PVar n)} (hmed : Medium ρ C) :
    (∀ p ∈ ρ, p ∉ mono C) ∧ 2 * (freeP ρ).card ^ 2 ≤ 9 * (monoFree ρ C).card := by
  classical
  obtain ⟨S, hS, hmin, hlo, hhi⟩ := hmed
  refine ⟨?_, ?_⟩
  · intro p hpρ hp
    have h0 : Imp ρ ∅ C := fun e he _ => sat_of_mem_mono hp (he p hpρ)
    have := hmin ∅ h0
    rw [Finset.card_empty] at this
    omega

  have key : ∀ i ∈ S, ∃ e : Crit n, Ext ρ e ∧ e i = none ∧ ¬ ClauseSat (asg e) C ∧
      ∀ i' ∈ S, i' ≠ i → e i' ≠ none := by
    intro i hi
    have hnot : ¬ Imp ρ (S.erase i) C := by
      intro h
      have h1 := hmin _ h
      have h2 := Finset.card_erase_lt_of_mem hi
      omega
    simp only [Imp, not_forall] at hnot
    obtain ⟨e, he, herase, hfalse⟩ := hnot
    have hrest : ∀ i' ∈ S, i' ≠ i → e i' ≠ none :=
      fun i' hi' hne => herase i' (Finset.mem_erase.mpr ⟨hne, hi'⟩)
    refine ⟨e, he, ?_, hfalse, hrest⟩
    by_contra hei
    apply hfalse
    apply hS e he
    intro i' hi'
    by_cases h : i' = i
    · rw [h]; exact hei
    · exact hrest i' hi' h
  have hSfree : S ⊆ freeP ρ := by
    intro i hi
    obtain ⟨e, he, hei, -, -⟩ := key i hi
    refine mem_freeP.mpr fun p hp hpi => ?_
    have := he p hp
    rw [hpi, hei] at this
    exact Option.some_ne_none _ this.symm
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hlo
  obtain ⟨i₀, hi₀⟩ := hSne
  obtain ⟨e₀, -⟩ := key i₀ hi₀
  have : Nonempty (Crit n) := ⟨e₀⟩
  choose! E hE using key

  let g : Fin (n + 1) × Fin (n + 1) → Fin (n + 1) × Option (Fin n) := fun x => (x.1, E x.1 x.2)
  let emb : PVar n → Fin (n + 1) × Option (Fin n) := fun p => (p.1, some p.2)
  have hsub : (S ×ˢ (freeP ρ \ S)).image g ⊆ (monoFree ρ C).image emb := by
    intro y hy
    obtain ⟨⟨i, j⟩, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hx
    obtain ⟨hjfree, hjS⟩ := Finset.mem_sdiff.mp hj
    simp only at hi hjfree hjS
    obtain ⟨hext, hei, hfalse, hrest⟩ := hE i hi
    have hij : i ≠ j := fun h => hjS (h ▸ hi)
    have hejne : E i j ≠ none := fun h => hij ((E i).injective (hei.trans h.symm))
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hejne
    have hifree := hSfree hi
    have hsat : ClauseSat (asg ((Equiv.swap i j).trans (E i))) C := by
      apply hS
      · intro p hp
        have h1 : p.1 ≠ i := mem_freeP.mp hifree p hp
        have h2 : p.1 ≠ j := mem_freeP.mp hjfree p hp
        rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact hext p hp
      · intro i' hi'
        rw [Equiv.trans_apply]
        by_cases h : i' = i
        · rw [h, Equiv.swap_apply_left, hl]; exact Option.some_ne_none l
        · have h2 : i' ≠ j := fun h' => hjS (h' ▸ hi')
          rw [Equiv.swap_apply_of_ne_of_ne h h2]
          exact hrest i' hi' h
    have hmem := mem_mono_of_swap hei hl hfalse hsat
    have hlfree : l ∈ freeH ρ := by
      refine mem_freeH.mpr fun p hp hpl => ?_
      have h1 := hext p hp
      rw [hpl, ← hl] at h1
      exact mem_freeP.mp hjfree p hp ((E i).injective h1)
    refine Finset.mem_image.mpr ⟨(i, l), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hmem, hifree, hlfree⟩
    · simp [emb, g, hl]
  have hginj : Set.InjOn g ↑(S ×ˢ (freeP ρ \ S)) := by
    rintro ⟨i, j⟩ - ⟨i', j'⟩ - h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    rw [(E i).injective h2]
  have hcard : S.card * ((freeP ρ).card - S.card) ≤ (monoFree ρ C).card := by
    calc S.card * ((freeP ρ).card - S.card)
        = (S ×ˢ (freeP ρ \ S)).card := by
          rw [Finset.card_product, Finset.card_sdiff_of_subset hSfree]
      _ = ((S ×ˢ (freeP ρ \ S)).image g).card := (Finset.card_image_of_injOn hginj).symm
      _ ≤ ((monoFree ρ C).image emb).card := Finset.card_le_card hsub
      _ ≤ (monoFree ρ C).card := Finset.card_image_le
  have hle := Finset.card_le_card hSfree
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hle
  rw [hu] at hlo hhi ⊢
  rw [hu, Nat.add_sub_cancel_left] at hcard
  have h1 : u ≤ 2 * S.card := by omega
  have h2 : S.card ≤ 2 * u := by omega
  have h3 : 2 * (S.card + u) ^ 2 ≤ 9 * (S.card * u) := by
    zify at h1 h2 ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  omega

end Q.Helpers
end M24

section M25
namespace Q.Helpers
open PEqualNP.ProofComplexity

open PEqualNP.ProofComplexity

theorem freeP_empty {n : ℕ} : freeP (∅ : Finset (PVar n)) = Finset.univ := by
  ext i; simp [freeP]

theorem freeH_empty {n : ℕ} : freeH (∅ : Finset (PVar n)) = Finset.univ := by
  ext j; simp [freeH]

theorem valid_empty {n : ℕ} : Valid (∅ : Finset (PVar n)) := by
  intro i _
  refine ⟨(Equiv.swap i 0).trans (finSuccEquiv n), ?_, ?_⟩
  · intro p hp; simp at hp
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]; exact finSuccEquiv_zero

theorem freeP_insert {n : ℕ} (ρ : Finset (PVar n)) (i : Fin (n + 1)) (j : Fin n) :
    freeP (insert (i, j) ρ) = (freeP ρ).erase i := by
  ext x
  simp only [mem_freeP, Finset.mem_erase, Finset.mem_insert, forall_eq_or_imp]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 h.symm, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 h.symm, h2⟩

theorem freeH_insert_subset {n : ℕ} (ρ : Finset (PVar n)) (p : PVar n) :
    freeH (insert p ρ) ⊆ freeH ρ := by
  intro x hx
  exact mem_freeH.mpr fun q hq => mem_freeH.mp hx q (Finset.mem_insert_of_mem hq)

theorem valid_insert {n : ℕ} {ρ : Finset (PVar n)} (hρ : Valid ρ) {i : Fin (n + 1)} {j : Fin n}
    (hi : i ∈ freeP ρ) (hj : j ∈ freeH ρ) : Valid (insert (i, j) ρ) := by
  intro i₀ hi₀
  rw [freeP_insert, Finset.mem_erase] at hi₀
  obtain ⟨hne, hi₀free⟩ := hi₀
  obtain ⟨e, he, hei₀⟩ := hρ i₀ hi₀free

  have hk : e (e.symm (some j)) = some j := e.apply_symm_apply _
  have hkfree : ∀ p ∈ ρ, p.1 ≠ e.symm (some j) := by
    intro p hp hpk
    have h1 := he p hp
    rw [hpk, hk] at h1
    exact mem_freeH.mp hj p hp (Option.some.inj h1).symm
  have hk0 : i₀ ≠ e.symm (some j) := by
    intro h
    rw [← h, hei₀] at hk
    exact Option.some_ne_none j hk.symm
  refine ⟨(Equiv.swap i (e.symm (some j))).trans e, ?_, ?_⟩
  · intro p hp
    rw [Equiv.trans_apply]
    rcases Finset.mem_insert.mp hp with rfl | hp
    · rw [Equiv.swap_apply_left]; exact hk
    · rw [Equiv.swap_apply_of_ne_of_ne (mem_freeP.mp hi p hp) (hkfree p hp)]
      exact he p hp
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne hk0]
    exact hei₀

theorem exists_wide {n : ℕ} {ρ : Finset (PVar n)} (hρ : Valid ρ) (hf : 2 ≤ (freeP ρ).card)
    {π : List (Clause (PVar n))} (hπ : IsRefutation (PHP (n + 1) n) π) :
    ∃ C ∈ π, (∀ p ∈ ρ, p ∉ mono C) ∧ 2 * (freeP ρ).card ^ 2 ≤ 9 * (monoFree ρ C).card := by
  obtain ⟨C, hC, hmed⟩ := exists_medium hρ hf hπ
  exact ⟨C, hC, medium_wide hmed⟩

end Q.Helpers
end M25

section M26
namespace Q.Helpers
open PEqualNP.ProofComplexity

open PEqualNP.ProofComplexity

theorem linEqSat_singleton {V : Type} [DecidableEq V] (a : V → Bool) (v : V) (s : Bool) :
    LinEqSat a (({v} : Finset V), s) ↔ a v = s := by
  unfold LinEqSat
  rw [Finset.filter_singleton]
  cases h : a v <;> cases s <;> simp

theorem linOfClause_sat {V : Type} [DecidableEq V] (a : V → Bool) (C : Clause V) :
    LinClauseSat a (linOfClause C) ↔ ClauseSat a C := by
  constructor
  · rintro ⟨q, hq, hsat⟩
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨l, hl, (linEqSat_singleton a l.1 l.2).mp hsat⟩
  · rintro ⟨l, hl, hsat⟩
    exact ⟨_, Finset.mem_image.mpr ⟨l, hl, rfl⟩, (linEqSat_singleton a l.1 l.2).mpr hsat⟩

theorem lin_resolvent_sound {V : Type} [DecidableEq V] (a : V → Bool) {C D R : LinClause V}
    (h : IsLinResolvent C D R) (hC : LinClauseSat a C) (hD : LinClauseSat a D) :
    LinClauseSat a R := by
  obtain ⟨f, -, -, rfl⟩ := h
  obtain ⟨q, hq, hqs⟩ := hC
  obtain ⟨q', hq', hqs'⟩ := hD
  by_cases h : q = (f, false)
  · subst h
    refine ⟨q', Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hq'⟩), hqs'⟩
    rintro rfl
    simp only [LinEqSat] at hqs hqs'
    simp_all
  · exact ⟨q, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, hq⟩), hqs⟩

theorem lin_derivation_sound {V : Type} [DecidableEq V] (a : V → Bool) {F : Set (LinClause V)}
    {π : List (LinClause V)} (h : IsLinDerivation F π) (ha : ∀ C ∈ F, LinClauseSat a C) :
    ∀ C ∈ π, LinClauseSat a C := by
  induction h with
  | nil => intro C hC; simp at hC
  | ax _ hCF ih =>
    intro E hE
    rcases List.mem_cons.mp hE with rfl | hE
    · exact ha _ hCF
    · exact ih E hE
  | res _ hC hD hR ih =>
    intro E hE
    rcases List.mem_cons.mp hE with rfl | hE
    · exact lin_resolvent_sound a hR (ih _ hC) (ih _ hD)
    · exact ih E hE
  | weak _ hC hw ih =>
    intro E hE
    rcases List.mem_cons.mp hE with rfl | hE
    · exact hw a (ih _ hC)
    · exact ih E hE

theorem lin_refutation_unsat {V : Type} [DecidableEq V] {F : Set (Clause V)}
    {π : List (LinClause V)} (h : IsLinRefutation F π) : ¬ Satisfiable F := by
  rintro ⟨a, ha⟩
  have hax : ∀ C ∈ (fun C => linOfClause C) '' F, LinClauseSat a C := by
    rintro _ ⟨C, hC, rfl⟩
    exact (linOfClause_sat a C).mpr (ha C hC)
  obtain ⟨q, hq, -⟩ := lin_derivation_sound a h.1 hax ∅ h.2
  simp at hq

def LImp {n : ℕ} (S : Finset (Fin (n + 1))) (C : LinClause (PVar n)) : Prop :=
  ∀ e : Crit n, (∀ i ∈ S, e i ≠ none) → LinClauseSat (asg e) C

theorem limp_axiom {n : ℕ} {C : LinClause (PVar n)}
    (hC : C ∈ (fun C => linOfClause C) '' PHP (n + 1) n) :
    ∃ S : Finset (Fin (n + 1)), LImp S C ∧ S.card ≤ 1 := by
  obtain ⟨C₀, hC₀, rfl⟩ := hC
  obtain ⟨S, hS, hcard⟩ := imp_axiom ∅ hC₀
  refine ⟨S, fun e he => ?_, hcard⟩
  exact (linOfClause_sat _ C₀).mpr (hS e (fun p hp => by simp at hp) he)

theorem univ_subset_of_limp_empty {n : ℕ} {S : Finset (Fin (n + 1))} (hS : LImp S ∅) :
    Finset.univ ⊆ S := by
  intro i _
  by_contra hiS
  obtain ⟨e, -, hei⟩ := valid_empty (n := n) i (by rw [freeP_empty]; exact Finset.mem_univ i)
  have hsat : LinClauseSat (asg e) ∅ := by
    apply hS e
    intro i' hi' h'
    exact hiS (e.injective (hei.trans h'.symm) ▸ hi')
  obtain ⟨q, hq, -⟩ := hsat
  simp at hq

theorem exists_min_limp {n : ℕ} {S : Finset (Fin (n + 1))} {C : LinClause (PVar n)}
    (hS : LImp S C) :
    ∃ S₀ : Finset (Fin (n + 1)), LImp S₀ C ∧ S₀.card ≤ S.card ∧
      ∀ S' : Finset (Fin (n + 1)), LImp S' C → S₀.card ≤ S'.card := by
  classical
  have hex : ∃ k, ∃ S' : Finset (Fin (n + 1)), LImp S' C ∧ S'.card = k := ⟨_, S, hS, rfl⟩
  obtain ⟨S₀, hS₀, hcard⟩ := Nat.find_spec hex
  refine ⟨S₀, hS₀, ?_, ?_⟩
  · rw [hcard]; exact Nat.find_min' hex ⟨S, hS, rfl⟩
  · intro S' hS'
    rw [hcard]; exact Nat.find_min' hex ⟨S', hS', rfl⟩

def LMedium {n : ℕ} (C : LinClause (PVar n)) : Prop :=
  ∃ S : Finset (Fin (n + 1)), n + 1 < 3 * S.card ∧ 3 * S.card ≤ 2 * (n + 1) ∧ LImp S C ∧
    ∀ S' : Finset (Fin (n + 1)), LImp S' C → S.card ≤ S'.card

theorem lmedium_or_small {n : ℕ} (hn : 1 ≤ n) {π : List (LinClause (PVar n))}
    (hπ : IsLinDerivation ((fun C => linOfClause C) '' PHP (n + 1) n) π) :
    (∃ C ∈ π, LMedium C) ∨
      ∀ C ∈ π, ∃ S : Finset (Fin (n + 1)), LImp S C ∧ 3 * S.card ≤ n + 1 := by
  have step : ∀ (C : LinClause (PVar n)) (S : Finset (Fin (n + 1))), LImp S C →
      3 * S.card ≤ 2 * (n + 1) →
      LMedium C ∨ ∃ S : Finset (Fin (n + 1)), LImp S C ∧ 3 * S.card ≤ n + 1 := by
    intro C S hS hcard
    obtain ⟨S₀, hS₀, hle, hmin⟩ := exists_min_limp hS
    by_cases h : 3 * S₀.card ≤ n + 1
    · exact Or.inr ⟨S₀, hS₀, h⟩
    · exact Or.inl ⟨S₀, by omega, by omega, hS₀, hmin⟩
  have close : ∀ (π : List (LinClause (PVar n))) (C : LinClause (PVar n)),
      (∀ E ∈ π, ∃ S : Finset (Fin (n + 1)), LImp S E ∧ 3 * S.card ≤ n + 1) →
      (LMedium C ∨ ∃ S : Finset (Fin (n + 1)), LImp S C ∧ 3 * S.card ≤ n + 1) →
      (∃ E ∈ C :: π, LMedium E) ∨
        ∀ E ∈ C :: π, ∃ S : Finset (Fin (n + 1)), LImp S E ∧ 3 * S.card ≤ n + 1 := by
    intro π C hsmall h
    rcases h with hmed | hsm
    · exact Or.inl ⟨C, List.mem_cons_self, hmed⟩
    · refine Or.inr fun E hE => ?_
      rcases List.mem_cons.mp hE with rfl | hE
      · exact hsm
      · exact hsmall E hE
  induction hπ with
  | nil => exact Or.inr (by simp)
  | @ax π C _ hC ih =>
    rcases ih with ⟨E, hE, hmed⟩ | hsmall
    · exact Or.inl ⟨E, List.mem_cons_of_mem _ hE, hmed⟩
    · obtain ⟨S, hS, hcard⟩ := limp_axiom hC
      exact close π C hsmall (step C S hS (by omega))
  | @res π C D R _ hC hD hR ih =>
    rcases ih with ⟨E, hE, hmed⟩ | hsmall
    · exact Or.inl ⟨E, List.mem_cons_of_mem _ hE, hmed⟩
    · obtain ⟨S, hS, hScard⟩ := hsmall C hC
      obtain ⟨T, hT, hTcard⟩ := hsmall D hD
      have hU : LImp (S ∪ T) R := fun e he => lin_resolvent_sound _ hR
        (hS e fun i hi => he i (Finset.mem_union_left _ hi))
        (hT e fun i hi => he i (Finset.mem_union_right _ hi))
      have hUcard : (S ∪ T).card ≤ S.card + T.card := Finset.card_union_le S T
      exact close π R hsmall (step R (S ∪ T) hU (by omega))
  | @weak π C D _ hC hw ih =>
    rcases ih with ⟨E, hE, hmed⟩ | hsmall
    · exact Or.inl ⟨E, List.mem_cons_of_mem _ hE, hmed⟩
    · obtain ⟨S, hS, hScard⟩ := hsmall C hC
      exact close π D hsmall (step D S (fun e he => hw _ (hS e he)) (by omega))

theorem exists_lmedium {n : ℕ} (hn : 1 ≤ n) {π : List (LinClause (PVar n))}
    (hπ : IsLinRefutation (PHP (n + 1) n) π) : ∃ C ∈ π, LMedium C := by
  rcases lmedium_or_small hn hπ.1 with h | h
  · exact h
  · obtain ⟨S, hS, hcard⟩ := h ∅ hπ.2
    have := Finset.card_le_card (univ_subset_of_limp_empty hS)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega

end Q.Helpers
end M26

section M27
namespace Q.DegSizeArith
open PEqualNP.ProofComplexity

open MvPolynomial PEqualNP.ProofComplexity Q.Helpers
  Q.DegSizePlan

section Completeness

variable {V : Type}

noncomputable def fac (a : V → Bool) (v : V) : MvPolynomial V (ZMod 2) :=
  if a v = true then X v else 1 + X v

theorem totalDegree_fac_le (a : V → Bool) (v : V) : (fac a v).totalDegree ≤ 1 := by
  unfold fac
  split_ifs
  · rw [totalDegree_X]
  · refine (totalDegree_add _ _).trans ?_
    rw [totalDegree_one, totalDegree_X]
    simp

theorem totalDegree_prod_fac_le (a : V → Bool) (S : Finset V) :
    (∏ v ∈ S, fac a v).totalDegree ≤ S.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ v ∈ S, (fac a v).totalDegree ≤ ∑ _v ∈ S, 1 :=
        Finset.sum_le_sum fun v _ => totalDegree_fac_le a v
    _ = S.card := by simp

theorem eval_fac (a : V → Bool) (x : V → ZMod 2) (v : V) :
    eval x (fac a v) = if (x v = 1 ↔ a v = true) then 1 else 0 := by
  unfold fac
  have hx : x v = 0 ∨ x v = 1 := by
    generalize x v = c
    revert c
    decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hx with h | h <;> cases a v <;> simp [h, h11]

theorem complete_deg :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Set (Clause V)) (w D : ℕ),
      (∀ A ∈ F, A.card ≤ w) → ¬ Satisfiable F → w ≤ D → Fintype.card V ≤ D →
      PCRefutable (cnfSystem F) D := by
  classical
  intro V _ _ F w D hw hunsat hwD hVD
  have hfals : ∀ a : V → Bool, ∃ A ∈ F, ¬ ClauseSat a A := by
    intro a
    by_contra hb
    exact hunsat ⟨a, fun A hA => by_contra fun hn => hb ⟨A, hA, hn⟩⟩
  have hind : ∀ a : V → Bool, PCDerivable (cnfSystem F) D (∏ v, fac a v) := by
    intro a
    obtain ⟨A, hAF, hA⟩ := hfals a
    have hne : ∀ l ∈ A, a l.1 = !l.2 := by
      intro l hl
      have h0 : ¬ a l.1 = l.2 := fun h => hA ⟨l, hl, h⟩
      revert h0
      cases a l.1 <;> cases l.2 <;> simp
    have hinj : Set.InjOn (fun l : Literal V => l.1) (↑A : Set (Literal V)) := by
      intro l hl l' hl' h
      have h' : l.1 = l'.1 := h
      have h1 := hne l hl
      have h2 := hne l' hl'
      rw [h'] at h1
      have h3 : (!l.2) = !l'.2 := h1.symm.trans h2
      have h4 : l.2 = l'.2 := by simpa using h3
      exact Prod.ext h' h4
    set S : Finset V := A.image (fun l => l.1) with hS
    have hcl : clausePoly A = ∏ v ∈ S, fac a v := by
      rw [hS, Finset.prod_image hinj]
      unfold clausePoly
      refine Finset.prod_congr rfl fun l hl => ?_
      have h1 := hne l hl
      unfold fac
      rw [h1]
      cases l.2 <;> simp
    have hsplit : ∏ v, fac a v = (∏ v ∈ Sᶜ, fac a v) * clausePoly A := by
      rw [hcl, Finset.prod_compl_mul_prod]
    have hdegc : (clausePoly A).totalDegree ≤ S.card := by
      rw [hcl]
      exact totalDegree_prod_fac_le a S
    have hScard : S.card ≤ w := Finset.card_image_le.trans (hw A hAF)
    have hax : PCDerivable (cnfSystem F) D (clausePoly A) :=
      .ax (Or.inr ⟨A, hAF, rfl⟩) (hdegc.trans (hScard.trans hwD))
    rw [hsplit]
    refine pcDerivable_mono (pcDerivable_mul_left hax (∏ v ∈ Sᶜ, fac a v)) ?_ subset_rfl
    refine max_le le_rfl ?_
    have h1 := totalDegree_prod_fac_le a Sᶜ
    have h2 : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
    omega
  set p : MvPolynomial V (ZMod 2) := ∑ a : V → Bool, ∏ v, fac a v with hp
  have hpder : PCDerivable (cnfSystem F) D p := pcDerivable_sum _ _ fun a _ => hind a
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hvan : ∀ x : V → ZMod 2, eval x (1 + p) = 0 := by
    intro x
    have hx : eval x p = 1 := by
      rw [hp, map_sum]
      simp only [map_prod, eval_fac, Finset.prod_boole]
      rw [Finset.sum_eq_single (fun v => decide (x v = 1))]
      · simp
      · intro b _ hb
        split_ifs with h
        · exfalso
          apply hb
          funext v
          have := h v (Finset.mem_univ v)
          cases hbv : b v <;> simp_all
        · rfl
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [map_add, map_one, hx, h11]
  have hdeg : (1 + p).totalDegree ≤ D := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_one]
      exact Nat.zero_le _
    · rw [hp]
      refine totalDegree_finsetSum_le fun a _ => ?_
      refine (totalDegree_prod_fac_le a Finset.univ).trans ?_
      rwa [Finset.card_univ]
  have h1 := BoolVanish.vanish_derivable V (cnfSystem F) D (1 + p)
    (fun v => Or.inl ⟨v, rfl⟩) hdeg hvan
  have h2 := PCDerivable.add h1 hpder
  have e : 1 + p + p = 1 := by
    rw [add_assoc, ← two_smul (ZMod 2) p, show (2 : ZMod 2) = 0 from rfl, zero_smul, add_zero]
  rw [e] at h2
  exact h2

end Completeness

section Binomial

theorem numMono_succ (n k : ℕ) : numMono n (k + 1) = numMono n k + n.choose (k + 1) := by
  unfold numMono
  rw [Finset.sum_range_succ]

theorem choose_le_numMono (n k : ℕ) : n.choose k ≤ numMono n k := by
  unfold numMono
  exact Finset.single_le_sum (f := fun j => n.choose j) (fun _ _ => Nat.zero_le _)
    (Finset.self_mem_range_succ k)

theorem numMono_pos (n k : ℕ) : 0 < numMono n k := by
  unfold numMono
  have h : n.choose 0 ≤ ∑ j ∈ Finset.range (k + 1), n.choose j :=
    Finset.single_le_sum (f := fun j => n.choose j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.succ_pos k))
  rw [Nat.choose_zero_right] at h
  exact h

theorem numMono_ratio (n k : ℕ) (hk : k ≤ n) :
    (k + 1) * numMono n (k + 1) ≤ (n + 1) * numMono n k := by
  have h1 : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := Nat.choose_succ_right_eq n k
  have h2 := choose_le_numMono n k
  have h3 : n.choose k * (n - k) ≤ numMono n k * (n - k) := Nat.mul_le_mul_right _ h2
  have h4 : numMono n k * (k + 1) + numMono n k * (n - k) = numMono n k * (n + 1) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  rw [numMono_succ]
  calc (k + 1) * (numMono n k + n.choose (k + 1))
      = numMono n k * (k + 1) + n.choose (k + 1) * (k + 1) := by ring
    _ ≤ numMono n k * (k + 1) + numMono n k * (n - k) := by rw [h1]; exact Nat.add_le_add_left h3 _
    _ = (n + 1) * numMono n k := by rw [h4]; ring

theorem eta_le_one (n K : ℕ) (hK : 1 ≤ K) : eta n K ≤ 1 := by
  unfold eta
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have hpos : (0 : ℝ) < numMono n (k + 1) := by exact_mod_cast numMono_pos n (k + 1)
  have hle : (numMono n k : ℝ) ≤ numMono n (k + 1) := by
    exact_mod_cast (numMono_succ n k) ▸ Nat.le_add_right _ _
  rw [Nat.add_sub_cancel, div_le_one (by positivity)]
  linarith

theorem eta_ge : ∀ n K : ℕ, 1 ≤ K → K ≤ n + 1 → (K : ℝ) / (2 * (n + 1)) ≤ eta n K := by
  intro n K hK hKn
  unfold eta
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have hpos : (0 : ℝ) < numMono n (k + 1) := by exact_mod_cast numMono_pos n (k + 1)
  have hnat : (((k + 1 : ℕ) : ℝ)) * numMono n (k + 1) ≤ ((n : ℝ) + 1) * numMono n k := by
    exact_mod_cast numMono_ratio n k (by omega)
  have hn : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  rw [Nat.add_sub_cancel, div_le_div_iff₀ hn (by positivity)]
  nlinarith

end Binomial

section Final

theorem final_of_assembly_256 :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Set (Clause V)) (π : List (LinClause V))
      (w D : ℕ),
      (∀ C ∈ F, C.card ≤ w) → 2 * w ≤ D → 32 ≤ D → ¬ PCRefutable (cnfSystem F) D →
      IsLinRefutation F π →
      (∀ K t : ℕ, 1 ≤ K → K + max (2 * t + 2) (t + w) ≤ D →
        1 ≤ (π.length : ℝ) * (1 - eta (Fintype.card V) K) ^ t) →
      Real.exp ((D : ℝ) ^ 2 / (256 * (Fintype.card V : ℝ))) ≤ (π.length : ℝ) := by
  intro V _ _ F π w D hw hwD hD hnr href hasm
  have hunsat : ¬ Satisfiable F := lin_refutation_unsat href
  set n := Fintype.card V with hn
  have hDn : D < n := by
    by_contra hcon
    exact hnr (complete_deg V F w D hw hunsat (by omega) (by omega))
  set K := D / 4 with hKdef
  have hK1 : 1 ≤ K := by omega
  have hbud : K + max (2 * K + 2) (K + w) ≤ D := by
    rcases max_cases (2 * K + 2) (K + w) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  have h := hasm K K hK1 hbud
  set x := eta n K with hx
  have hx1 : x ≤ 1 := eta_le_one n K hK1
  have hxge : (K : ℝ) / (2 * (n + 1)) ≤ x := eta_ge n K hK1 (by omega)
  have hpow : (1 - x) ^ K ≤ Real.exp (-((K : ℝ) * x)) := by
    have h1 : 1 - x ≤ Real.exp (-x) := Real.one_sub_le_exp_neg x
    have h2 : (1 - x) ^ K ≤ Real.exp (-x) ^ K := pow_le_pow_left₀ (by linarith) h1 K
    rw [← Real.exp_nat_mul] at h2
    rwa [mul_neg] at h2
  have hlen0 : (0 : ℝ) ≤ (π.length : ℝ) := Nat.cast_nonneg _
  have h3 : 1 ≤ (π.length : ℝ) * Real.exp (-((K : ℝ) * x)) :=
    h.trans (mul_le_mul_of_nonneg_left hpow hlen0)
  have h4 : Real.exp ((K : ℝ) * x) ≤ (π.length : ℝ) := by
    have hpos : 0 < Real.exp ((K : ℝ) * x) := Real.exp_pos _
    calc Real.exp ((K : ℝ) * x) = Real.exp ((K : ℝ) * x) * 1 := (mul_one _).symm
      _ ≤ Real.exp ((K : ℝ) * x) * ((π.length : ℝ) * Real.exp (-((K : ℝ) * x))) :=
          mul_le_mul_of_nonneg_left h3 hpos.le
      _ = (π.length : ℝ) * (Real.exp ((K : ℝ) * x) * Real.exp (-((K : ℝ) * x))) := by ring
      _ = (π.length : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  refine le_trans (Real.exp_le_exp.mpr ?_) h4
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have hD8 : (D : ℝ) ≤ 8 * (K : ℝ) := by exact_mod_cast (by omega : D ≤ 8 * K)
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hstep : (D : ℝ) ^ 2 / (256 * (n : ℝ)) ≤ (K : ℝ) * ((K : ℝ) / (2 * ((n : ℝ) + 1))) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (D : ℝ) ^ 2 ≤ 64 * ((K : ℝ) * (K : ℝ)) := by nlinarith
    have hKK : (0 : ℝ) ≤ (K : ℝ) * (K : ℝ) := mul_nonneg hKnn hKnn
    calc (D : ℝ) ^ 2 * (2 * ((n : ℝ) + 1)) ≤ 64 * ((K : ℝ) * (K : ℝ)) * (2 * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ ≤ 64 * ((K : ℝ) * (K : ℝ)) * (4 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (K : ℝ) * (K : ℝ) * (256 * (n : ℝ)) := by ring
  exact hstep.trans (mul_le_mul_of_nonneg_left hxge hKnn)

theorem final_of_assembly :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Set (Clause V)) (π : List (LinClause V))
      (w D : ℕ),
      (∀ C ∈ F, C.card ≤ w) → 32 * w ≤ D → 32 ≤ D → ¬ PCRefutable (cnfSystem F) D →
      IsLinRefutation F π →
      (∀ K t : ℕ, 1 ≤ K → K + max (2 * t + 2) (t + w) ≤ D →
        1 ≤ (π.length : ℝ) * (1 - eta (Fintype.card V) K) ^ t) →
      Real.exp ((D : ℝ) ^ 2 / (1024 * (Fintype.card V : ℝ))) ≤ (π.length : ℝ) := by
  intro V _ _ F π w D hw hwD hD hnr href hasm
  refine le_trans (Real.exp_le_exp.mpr ?_)
    (final_of_assembly_256 V F π w D hw (by omega) hD hnr href hasm)
  have hD0 : (0 : ℝ) ≤ (D : ℝ) ^ 2 := by positivity
  have hn0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_left hD0
    (by
      have hunsat : ¬ Satisfiable F := lin_refutation_unsat href
      have hpos : 0 < Fintype.card V := by
        by_contra hcon
        exact hnr (complete_deg V F w D hw hunsat (by omega) (by omega))
      have : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hpos
      positivity)
    (by nlinarith)

end Final

end Q.DegSizeArith
end M27

section M28
namespace Q.DegSizeAssembly
open PEqualNP.ProofComplexity

open MvPolynomial PEqualNP.ProofComplexity Q.Helpers
  Q.DegSizePlan

theorem assembly :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Set (Clause V)) (π : List (LinClause V))
      (w D K t : ℕ),
      (∀ A ∈ F, A.card ≤ w) → IsLinRefutation F π → ¬ PCRefutable (cnfSystem F) D →
      1 ≤ K → K + max (2 * t + 2) (t + w) ≤ D →
      1 ≤ (π.length : ℝ) * (1 - eta (Fintype.card V) K) ^ t := by
  classical
  intro V _ _ F π w D K t hw href hnr hK hB
  by_contra hlt
  rw [not_le] at hlt
  have hD2 : 2 ≤ D := by omega
  have hC : DegClosed (pcClosure (cnfSystem F) D) D :=
    degClosed_pcClosure (cnfSystem F) D hD2 (fun v => Or.inl ⟨v, rfl⟩)
  have h1 : (1 : MvPolynomial V (ZMod 2)) ∉ pcClosure (cnfSystem F) D := hnr
  have hnn : (0 : ℝ) ≤ (1 - eta (Fintype.card V) K) ^ t :=
    pow_nonneg (sub_nonneg.mpr (DegSizeArith.eta_le_one _ K hK)) t
  have hcard : (π.toFinset.card : ℝ) ≤ (π.length : ℝ) := by
    exact_mod_cast List.toFinset_card_le π
  have hS : (π.toFinset.card : ℝ) * (1 - eta (Fintype.card V) K) ^ t < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcard hnn) hlt
  obtain ⟨f, qs, hf, hfC, hspan, hmem⟩ :=
    DegSizeGain.common DegSizeRank.monoRank_used DegSizeRank.rankRetention_used
      V (pcClosure (cnfSystem F) D) D K t (LinClause V) π.toFinset
      (fun L => L.image (fun q => eqPoly q)) hC h1
      (by
        intro L _ g hg
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hg
        exact totalDegree_eqPoly_le q)
      hK (by omega) hS
  apply hfC
  refine DegSizeSim.simulation_refutation V F π w D K t f qs hw href hB hf ?_ ?_
  · intro L hL j
    have := hspan L (List.mem_toFinset.mpr hL) j
    simpa [Finset.coe_image] using this
  · intro L hL q hq
    exact hmem L (List.mem_toFinset.mpr hL) (eqPoly q) (Finset.mem_image_of_mem _ hq)

theorem degree_to_size :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Set (Clause V)) (π : List (LinClause V))
      (w D : ℕ), (∀ C ∈ F, C.card ≤ w) → 32 * w ≤ D → 32 ≤ D → IsLinRefutation F π →
      ¬ PCRefutable (cnfSystem F) D →
      Real.exp (((D : ℝ) ^ 2) / (1024 * (Fintype.card V : ℝ))) ≤ (π.length : ℝ) := by
  intro V _ _ F π w D hw hwD hD href hnr
  exact DegSizeArith.final_of_assembly V F π w D hw hwD hD hnr href
    (fun K t hK hB => assembly V F π w D K t hw href hnr hK hB)

theorem degree_to_size_256 :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Set (Clause V)) (π : List (LinClause V))
      (w D : ℕ), (∀ C ∈ F, C.card ≤ w) → 2 * w ≤ D → 32 ≤ D → IsLinRefutation F π →
      ¬ PCRefutable (cnfSystem F) D →
      Real.exp (((D : ℝ) ^ 2) / (256 * (Fintype.card V : ℝ))) ≤ (π.length : ℝ) := by
  intro V _ _ F π w D hw hwD hD href hnr
  exact DegSizeArith.final_of_assembly_256 V F π w D hw hwD hD hnr href
    (fun K t hK hB => assembly V F π w D K t hw href hnr hK hB)

end Q.DegSizeAssembly
end M28

section M29
namespace Q.Helpers
open PEqualNP.ProofComplexity

theorem poly_eval_le_coeffSum_mul_pow (p : Polynomial ℕ) (n : ℕ) (hn : 1 ≤ n) :
    p.eval n ≤ (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * n ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hi')

theorem pow_four_le_two_pow (l : ℕ) (hl : 16 ≤ l) : l ^ 4 ≤ 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : 16 * n ≤ n ^ 2 := by nlinarith
    have h3 : 16 * n ^ 2 ≤ n ^ 3 := by nlinarith
    have h4 : 16 * n ^ 3 ≤ n ^ 4 := by nlinarith
    have : (n + 1) ^ 4 ≤ 2 * n ^ 4 := by
      have e : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
      rw [e]; omega
    calc (n + 1) ^ 4 ≤ 2 * n ^ 4 := this
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (n + 1) := by ring

theorem exists_exp_beats_poly (p : Polynomial ℕ) :
    ∃ l : ℕ, 32 ≤ l ∧
      ((p.eval (2 ^ l) : ℕ) : ℝ) ≤ Real.exp ((2 : ℝ) ^ l / (32768 * (l : ℝ) ^ 2)) := by
  set d := p.natDegree with hd
  set C := ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i with hC
  set K := C + d + 1 with hK
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = 32768 * K := ⟨_, rfl⟩
  refine ⟨l, by omega, ?_⟩
  have hl16 : 16 ≤ l := by omega
  have hlpos : (0 : ℝ) < (l : ℝ) := by
    have : 0 < l := by omega
    exact_mod_cast this
  have hpoly : ((p.eval (2 ^ l) : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ l) ^ d := by
    have := poly_eval_le_coeffSum_mul_pow p (2 ^ l) Nat.one_le_two_pow
    exact_mod_cast this
  have hpow : ((l : ℝ)) ^ 4 ≤ (2 : ℝ) ^ l := by
    have := pow_four_le_two_pow l hl16
    exact_mod_cast this
  have hCexp : (C : ℝ) ≤ Real.exp (C : ℝ) := by
    have := Real.add_one_le_exp (C : ℝ)
    linarith
  have h2exp : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hpd : ((2 : ℝ) ^ l) ^ d ≤ Real.exp ((l : ℝ) * (d : ℝ)) := by
    rw [← pow_mul]
    have e : Real.exp ((l : ℝ) * (d : ℝ)) = Real.exp 1 ^ (l * d) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e]
    exact pow_le_pow_left₀ (by norm_num) h2exp _
  have hlK : (l : ℝ) = 32768 * (K : ℝ) := by rw [hl]; push_cast; ring
  have hKreal : (K : ℝ) = (C : ℝ) + (d : ℝ) + 1 := by rw [hK]; push_cast; ring
  have hCnn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg _
  have hdnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by
    have : 1 ≤ l := by omega
    exact_mod_cast this
  have hexpo : (C : ℝ) + (l : ℝ) * (d : ℝ) ≤ (2 : ℝ) ^ l / (32768 * (l : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (C : ℝ) + (l : ℝ) * (d : ℝ) ≤ (l : ℝ) * (K : ℝ) := by
      rw [hKreal]
      have := mul_le_mul_of_nonneg_right hl1 hCnn
      linarith
    have h2 : (l : ℝ) * (K : ℝ) * (32768 * (l : ℝ) ^ 2) = (l : ℝ) ^ 4 := by
      linear_combination (-(l : ℝ) ^ 3) * hlK
    calc ((C : ℝ) + (l : ℝ) * (d : ℝ)) * (32768 * (l : ℝ) ^ 2)
        ≤ (l : ℝ) * (K : ℝ) * (32768 * (l : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (l : ℝ) ^ 4 := h2
      _ ≤ (2 : ℝ) ^ l := hpow
  calc ((p.eval (2 ^ l) : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ l) ^ d := hpoly
    _ ≤ Real.exp (C : ℝ) * Real.exp ((l : ℝ) * (d : ℝ)) :=
        mul_le_mul hCexp hpd (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((C : ℝ) + (l : ℝ) * (d : ℝ)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((2 : ℝ) ^ l / (32768 * (l : ℝ) ^ 2)) := Real.exp_le_exp.mpr hexpo

end Q.Helpers
end M29

section M30
namespace Q.PhpFinal
open PEqualNP.ProofComplexity

open PEqualNP.ProofComplexity PEqualNP.Expanders

def Stmt046 : Prop := ∀ (m N : ℕ) (G : PEqualNP.Expanders.BipGraph m N) (s D : ℕ), PEqualNP.Expanders.IsBdryExpander G s 2 → 2 * (D + 1) ≤ s → ¬ PEqualNP.ProofComplexity.PCRefutable (PEqualNP.ProofComplexity.cnfSystem (PEqualNP.Expanders.graphPHP G)) D

def Stmt047 : Prop := ∀ (m N : ℕ) (G : PEqualNP.Expanders.BipGraph m N) (π : List (PEqualNP.ProofComplexity.LinClause (Fin m × Fin N))), PEqualNP.ProofComplexity.IsLinRefutation (PEqualNP.ProofComplexity.PHP m N) π → ∃ π' : List (PEqualNP.ProofComplexity.LinClause (PEqualNP.Expanders.GEdge G)), PEqualNP.ProofComplexity.IsLinRefutation (PEqualNP.Expanders.graphPHP G) π' ∧ π'.length ≤ 2 * π.length

theorem card_gedge_le {m N : ℕ} (G : BipGraph m N) (b : ℕ) (hb : LeftDegLe G b) :
    Fintype.card (GEdge G) ≤ m * b := by
  classical
  rw [Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      ((Finset.univ.filter (fun e : Fin m × Fin N => e.2 ∈ G e.1)).filter
        (fun e => e.1 = i)).card ≤ b := by
    intro i _
    refine le_trans (Finset.card_le_card_of_injOn Prod.snd ?_ ?_) (hb i)
    · intro e he
      have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
      have h1 := (Finset.mem_filter.mp he'.1).2
      rw [he'.2] at h1
      exact Finset.mem_coe.mpr h1
    · intro e he e' he' h
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp he')).2
      exact Prod.ext (h1.trans h2.symm) h
  calc _ ≤ ∑ _i : Fin m, b := Finset.sum_le_sum hfib
    _ = m * b := by simp

theorem graphPHP_width {m N : ℕ} (G : BipGraph m N) (b : ℕ) (hb : LeftDegLe G b) :
    ∀ C ∈ graphPHP G, C.card ≤ max b 2 := by
  classical
  intro C hC
  rcases hC with ⟨i, rfl⟩ | ⟨e, e', -, -, rfl⟩
  · refine le_trans (le_trans
      (Finset.card_le_card_of_injOn (fun l : Literal (GEdge G) => l.1.1.2) ?_ ?_) (hb i))
      (le_max_left _ _)
    · intro l hl
      have hl' := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
      have h1 : l.1.1.2 ∈ G l.1.1.1 := l.1.2
      rw [hl'.1] at h1
      exact Finset.mem_coe.mpr h1
    · intro l hl l' hl' h
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hl')).2
      exact Prod.ext (Subtype.ext (Prod.ext (h1.1.trans h2.1.symm) h)) (h1.2.trans h2.2.symm)
  · exact le_trans Finset.card_le_two (le_max_right _ _)

theorem exp_arith (s₀ w n D card : ℕ) (hs : 0 < s₀) (hw : 0 < w) (hn : 0 < n)
    (hcard_pos : 0 < card) (hcard : card ≤ (n + 1) * w) (hnD : n ≤ 4 * s₀ * D) :
    (n : ℝ) / (8192 * (s₀ : ℝ) ^ 2 * w) ≤ ((D : ℝ) ^ 2) / (256 * (card : ℝ)) := by
  have hsR : (0 : ℝ) < s₀ := by exact_mod_cast hs
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcR : (0 : ℝ) < card := by exact_mod_cast hcard_pos
  have hDR : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have h1 : (card : ℝ) ≤ 2 * n * w := by
    have : card ≤ 2 * n * w :=
      le_trans hcard (Nat.mul_le_mul_right _ (by omega))
    exact_mod_cast this
  have h2 : (n : ℝ) ^ 2 ≤ 16 * (s₀ : ℝ) ^ 2 * (D : ℝ) ^ 2 := by
    have h : (n : ℝ) ≤ 4 * s₀ * D := by exact_mod_cast hnD
    have := pow_le_pow_left₀ hnR.le h 2
    calc (n : ℝ) ^ 2 ≤ (4 * s₀ * D) ^ 2 := this
      _ = 16 * (s₀ : ℝ) ^ 2 * (D : ℝ) ^ 2 := by ring
  have hden1 : (0 : ℝ) < 8192 * (s₀ : ℝ) ^ 2 * w :=
    mul_pos (mul_pos (by norm_num) (pow_pos hsR 2)) hwR
  have hden2 : (0 : ℝ) < 256 * (card : ℝ) := mul_pos (by norm_num) hcR
  rw [div_le_div_iff₀ hden1 hden2]
  have h512 : (0 : ℝ) ≤ 512 * w := by linarith
  calc (n : ℝ) * (256 * (card : ℝ)) ≤ (n : ℝ) * (256 * (2 * n * w)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) hnR.le
    _ = 512 * w * (n : ℝ) ^ 2 := by ring
    _ ≤ 512 * w * (16 * (s₀ : ℝ) ^ 2 * (D : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h2 h512
    _ = (D : ℝ) ^ 2 * (8192 * (s₀ : ℝ) ^ 2 * w) := by ring

theorem php_exp (h46 : Stmt046) (h47 : Stmt047) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n ≥ n₀, ∀ π : List (LinClause (Fin (n + 1) × Fin n)),
      IsLinRefutation (PHP (n + 1) n) π → Real.exp (c * n) ≤ (π.length : ℝ) := by
  obtain ⟨b, s₀, n₀, hs₀, hG⟩ := Q.L043
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = max b 2 := ⟨_, rfl⟩
  have hw2 : 2 ≤ w := hw ▸ le_max_right _ _
  have hbw : b ≤ w := hw ▸ le_max_left _ _
  have hsR : (0 : ℝ) < s₀ := by exact_mod_cast hs₀
  have hwR : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hden : (0 : ℝ) < 16384 * (s₀ : ℝ) ^ 2 * w :=
    mul_pos (mul_pos (by norm_num) (pow_pos hsR 2)) hwR
  refine ⟨1 / (16384 * (s₀ : ℝ) ^ 2 * w),
    max (max n₀ (2 * s₀ * (34 + 2 * w))) (16384 * s₀ ^ 2 * w), div_pos one_pos hden, ?_⟩
  intro n hn π hπ
  have hn0 : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1 : 2 * s₀ * (34 + 2 * w) ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : 16384 * s₀ ^ 2 * w ≤ n := le_trans (le_max_right _ _) hn
  have h2s : 0 < 2 * s₀ := Nat.mul_pos (by norm_num) hs₀
  have hnpos : 0 < n := lt_of_lt_of_le (Nat.mul_pos h2s (by omega)) hn1
  obtain ⟨G, hL, -, hE⟩ := hG n hn0
  obtain ⟨π', hπ', hlen⟩ := h47 (n + 1) n G π hπ

  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = n / (2 * s₀) := ⟨_, rfl⟩
  have hq1 : 34 + 2 * w ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le h2s]
    calc (34 + 2 * w) * (2 * s₀) = 2 * s₀ * (34 + 2 * w) := by ring
      _ ≤ n := hn1
  have hq2 : 2 * q ≤ n / s₀ := by
    rw [Nat.le_div_iff_mul_le hs₀]
    calc 2 * q * s₀ = 2 * s₀ * q := by ring
      _ ≤ n := by rw [hq]; exact Nat.mul_div_le n (2 * s₀)
  have hq3 : n < 2 * s₀ * (q + 1) := by
    rw [hq]; exact Nat.lt_mul_div_succ n h2s
  obtain ⟨D, hD⟩ : ∃ D : ℕ, q = D + 1 := ⟨q - 1, by omega⟩
  rw [hD] at hq1 hq2 hq3
  have hD32 : 32 ≤ D := by omega
  have hDw : 2 * w ≤ D := by omega
  have hnD : n ≤ 4 * s₀ * D := by
    have h : 2 * s₀ * 2 ≤ 2 * s₀ * D := Nat.mul_le_mul_left _ (by omega)
    have e1 : 2 * s₀ * (D + 1 + 1) = 2 * s₀ * D + 2 * s₀ * 2 := by ring
    have e2 : 4 * s₀ * D = 2 * s₀ * D + 2 * s₀ * D := by ring
    rw [e1] at hq3
    rw [e2]
    omega
  have hnr := h46 (n + 1) n G (n / s₀) D hE hq2

  have hcard_pos : 0 < Fintype.card (GEdge G) := by
    have h := hE {0} (by rw [Finset.card_singleton]; exact le_trans (by omega) hq2)
    rw [Finset.card_singleton] at h
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) h)
    unfold uniqueNbrs at hj
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hj).2
    have hi' : i ∈ Finset.filter (fun i => j ∈ G i) {0} := by
      rw [hi]; exact Finset.mem_singleton_self i
    exact Fintype.card_pos_iff.mpr ⟨⟨(i, j), (Finset.mem_filter.mp hi').2⟩⟩
  have hcard : Fintype.card (GEdge G) ≤ (n + 1) * w :=
    le_trans (card_gedge_le G b hL) (Nat.mul_le_mul_left _ hbw)
  have hsize := DegSizeAssembly.degree_to_size_256 (GEdge G) (graphPHP G) π' w D
    (fun C hC => hw ▸ graphPHP_width G b hL C hC) hDw hD32 hπ' hnr
  have harith := exp_arith s₀ w n D (Fintype.card (GEdge G)) hs₀ (by omega) hnpos hcard_pos
    hcard hnD

  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 / (16384 * (s₀ : ℝ) ^ 2 * w) * n := ⟨_, rfl⟩
  rw [← hy]
  have hy1 : 1 ≤ y := by
    rw [hy, one_div, inv_mul_eq_div, le_div_iff₀ hden, one_mul]
    exact_mod_cast hn2
  have hx : (n : ℝ) / (8192 * (s₀ : ℝ) ^ 2 * w) = y + y := by rw [hy]; ring
  have h2 : (2 : ℝ) ≤ Real.exp y := by
    have := Real.add_one_le_exp y
    linarith
  have hchain : Real.exp y * Real.exp y ≤ 2 * (π.length : ℝ) := by
    rw [← Real.exp_add, ← hx]
    calc Real.exp ((n : ℝ) / (8192 * (s₀ : ℝ) ^ 2 * w))
        ≤ Real.exp (((D : ℝ) ^ 2) / (256 * (Fintype.card (GEdge G) : ℝ))) :=
          Real.exp_le_exp.mpr harith
      _ ≤ (π'.length : ℝ) := hsize
      _ ≤ 2 * (π.length : ℝ) := by exact_mod_cast hlen
  have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos y).le
  linarith

theorem php_not_poly (h46 : Stmt046) (h47 : Stmt047) :
    ∀ p : Polynomial ℕ, ∃ n : ℕ, ∀ π : List (PEqualNP.ProofComplexity.LinClause (Fin (n + 1) × Fin n)), PEqualNP.ProofComplexity.IsLinRefutation (PEqualNP.ProofComplexity.PHP (n + 1) n) π → p.eval n < π.length := by
  intro p
  obtain ⟨c, n₀, hc, hexp⟩ := php_exp h46 h47
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = p.natDegree := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i := ⟨_, rfl⟩
  have hcpow : (0 : ℝ) < c ^ (d + 1) := pow_pos hc _
  have hfact : (0 : ℝ) < ((d + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨k, hk⟩ := exists_nat_gt ((C : ℝ) * ((d + 1).factorial : ℝ) / c ^ (d + 1))
  obtain ⟨n, hn0, hnk, hn1⟩ : ∃ n : ℕ, n₀ ≤ n ∧ k ≤ n ∧ 1 ≤ n :=
    ⟨max (max n₀ k) 1, le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), le_max_right _ _⟩
  refine ⟨n, ?_⟩
  intro π hπ
  have h1 := hexp n hn0 π hπ
  have hpoly : ((p.eval n : ℕ) : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ d := by
    have := Helpers.poly_eval_le_coeffSum_mul_pow p n hn1
    rw [← hC, ← hd] at this
    exact_mod_cast this
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hkn : (C : ℝ) * ((d + 1).factorial : ℝ) / c ^ (d + 1) < n :=
    lt_of_lt_of_le hk (by exact_mod_cast hnk)
  rw [div_lt_iff₀ hcpow] at hkn
  have hfac := Real.pow_div_factorial_le_exp (x := c * n)
    (mul_nonneg hc.le hnR.le) (d + 1)
  have hlt : (C : ℝ) * (n : ℝ) ^ d < (c * n) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
    rw [lt_div_iff₀ hfact]
    calc (C : ℝ) * (n : ℝ) ^ d * ((d + 1).factorial : ℝ)
        = (C : ℝ) * ((d + 1).factorial : ℝ) * (n : ℝ) ^ d := by ring
      _ < (n : ℝ) * c ^ (d + 1) * (n : ℝ) ^ d :=
          mul_lt_mul_of_pos_right hkn (pow_pos hnR d)
      _ = (c * n) ^ (d + 1) := by ring
  have hfin : ((p.eval n : ℕ) : ℝ) < (π.length : ℝ) := by linarith
  exact_mod_cast hfin

end Q.PhpFinal
end M30

section M31
namespace Q.Helpers.ThreeCnf
open PEqualNP.ProofComplexity

open MvPolynomial PEqualNP.ProofComplexity Q.Helpers

variable {V : Type}

def idx (w i : ℕ) : Fin (w + 1) := ⟨min i w, by omega⟩

theorem idx_val (w i : ℕ) : (idx w i).val = min i w := rfl

open Classical in

noncomputable def to3 (F : Set (Clause V)) (w : ℕ) :
    Set (Clause (V ⊕ (↥F × Fin (w + 1)))) :=
  {K | ∃ C : ↥F,
      K = {(Sum.inr (C, idx w 0), true)} ∨
      (∃ (i : ℕ) (l : Literal V), C.1.toList[i]? = some l ∧
        K = {(Sum.inr (C, idx w i), false), (Sum.inl l.1, l.2),
          (Sum.inr (C, idx w (i + 1)), true)}) ∨
      K = {(Sum.inr (C, idx w C.1.card), false)}}

theorem to3_width (F : Set (Clause V)) (w : ℕ) : ∀ K ∈ to3 F w, K.card ≤ 3 := by
  classical
  rintro K ⟨C, rfl | ⟨i, l, -, rfl⟩ | rfl⟩
  · simp
  · exact Finset.card_le_three
  · simp

theorem to3_unsat (F : Set (Clause V)) (w : ℕ) (h : ¬ Satisfiable F) :
    ¬ Satisfiable (to3 F w) := by
  classical
  rintro ⟨a, ha⟩
  apply h
  refine ⟨fun v => a (Sum.inl v), fun C hC => ?_⟩
  by_contra hns
  have hall : ∀ i, i ≤ C.card → a (Sum.inr (⟨C, hC⟩, idx w i)) = true := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨l, hl, hal⟩ := ha _ ⟨⟨C, hC⟩, Or.inl rfl⟩
      rw [Finset.mem_singleton] at hl
      subst hl
      exact hal
    | succ i ih =>
      intro hi
      have hlen : i < C.toList.length := by
        rw [Finset.length_toList]
        omega
      have hget : C.toList[i]? = some C.toList[i] := List.getElem?_eq_getElem hlen
      obtain ⟨l, hl, hal⟩ := ha _ ⟨⟨C, hC⟩, Or.inr (Or.inl ⟨i, C.toList[i], hget, rfl⟩)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · have := ih (by omega)
        rw [this] at hal
        exact absurd hal (by simp)
      · exfalso
        exact hns ⟨C.toList[i], Finset.mem_toList.mp (List.getElem_mem hlen), hal⟩
      · exact hal
  obtain ⟨l, hl, hal⟩ := ha _ ⟨⟨C, hC⟩, Or.inr (Or.inr rfl)⟩
  rw [Finset.mem_singleton] at hl
  subst hl
  have := hall C.card le_rfl
  rw [this] at hal
  exact absurd hal (by simp)

noncomputable def litPoly (l : Literal V) : MvPolynomial V (ZMod 2) :=
  if l.2 = true then 1 + X l.1 else X l.1

theorem totalDegree_litPoly_le (l : Literal V) : (litPoly l).totalDegree ≤ 1 := by
  unfold litPoly
  split_ifs
  · refine (totalDegree_add _ _).trans ?_
    rw [totalDegree_one, totalDegree_X]
    simp
  · rw [totalDegree_X]

noncomputable def pre (C : Clause V) (i : ℕ) : MvPolynomial V (ZMod 2) :=
  ((C.toList.take i).map litPoly).prod

theorem pre_zero (C : Clause V) : pre C 0 = 1 := by
  simp [pre]

theorem pre_succ (C : Clause V) (i : ℕ) (l : Literal V) (hl : C.toList[i]? = some l) :
    pre C (i + 1) = pre C i * litPoly l := by
  unfold pre
  rw [List.take_add_one, hl]
  simp

theorem pre_card (C : Clause V) : pre C C.card = clausePoly C := by
  unfold pre
  have h : C.toList.take C.card = C.toList :=
    List.take_of_length_le (by rw [Finset.length_toList])
  rw [h, Finset.prod_map_toList]
  rfl

theorem totalDegree_list_le (L : List (Literal V)) :
    ((L.map litPoly).prod).totalDegree ≤ L.length := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons]
    refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_litPoly_le l
    omega

theorem totalDegree_pre_le (C : Clause V) (i : ℕ) : (pre C i).totalDegree ≤ i := by
  unfold pre
  refine (totalDegree_list_le _).trans ?_
  rw [List.length_take]
  exact min_le_left _ _

noncomputable def sub (F : Set (Clause V)) (w : ℕ) :
    V ⊕ (↥F × Fin (w + 1)) → MvPolynomial V (ZMod 2) :=
  Sum.elim X (fun p => pre p.1.1 p.2.val)

theorem totalDegree_sub_le (F : Set (Clause V)) (w : ℕ) (hw1 : 1 ≤ w)
    (j : V ⊕ (↥F × Fin (w + 1))) : (sub F w j).totalDegree ≤ w := by
  rcases j with v | ⟨C, j⟩
  · simp only [sub, Sum.elim_inl]
    rw [totalDegree_X]
    exact hw1
  · simp only [sub, Sum.elim_inr]
    exact (totalDegree_pre_le _ _).trans (Nat.lt_succ_iff.mp j.isLt)

theorem bind_clausePoly {σ τ : Type} (φ : σ → MvPolynomial τ (ZMod 2)) (K : Clause σ) :
    bind₁ φ (clausePoly K) = ∏ l ∈ K, (if l.2 = true then 1 + φ l.1 else φ l.1) := by
  unfold clausePoly
  rw [map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs
  · rw [map_add, map_one, bind₁_X_right]
  · rw [bind₁_X_right]

theorem eval_sq_add (x : V → ZMod 2) (g : MvPolynomial V (ZMod 2)) :
    eval x (g * g + g) = 0 := by
  rw [map_add, map_mul]
  generalize eval x g = c
  revert c
  decide

theorem eval_mul_one_add (x : V → ZMod 2) (g f : MvPolynomial V (ZMod 2)) :
    eval x (g * (f * (1 + g * f))) = 0 := by
  simp only [map_add, map_mul, map_one]
  generalize eval x g = c
  generalize eval x f = d
  revert c d
  decide

theorem to3_pc (F : Set (Clause V)) (w D : ℕ) (hw1 : 1 ≤ w) (hw : ∀ C ∈ F, C.card ≤ w)
    (h : PCRefutable (cnfSystem (to3 F w)) D) :
    PCRefutable (cnfSystem F) (w * D + 2 * w) := by
  classical
  have hbool : ∀ v : V, (X v * X v + X v : MvPolynomial V (ZMod 2)) ∈ cnfSystem F :=
    fun v => Or.inl ⟨v, rfl⟩
  have hB : 2 * w ≤ w * D + 2 * w := Nat.le_add_left _ _
  have hax : ∀ a ∈ cnfSystem (to3 F w), a.totalDegree ≤ D →
      PCDerivable (cnfSystem F) (w * D + 2 * w) (1 * bind₁ (sub F w) a) := by
    intro a ha _
    rw [one_mul]
    rcases ha with ⟨y, rfl⟩ | ⟨K, hK, rfl⟩
    ·
      rw [map_add, map_mul, bind₁_X_right]
      refine pcDerivable_mono (BoolVanish.vanish_derivable V (cnfSystem F) (2 * w) _ hbool ?_
        (fun x => eval_sq_add x _)) hB subset_rfl
      have hd := totalDegree_sub_le F w hw1 y
      refine (totalDegree_add _ _).trans (max_le ?_ (by omega))
      refine (totalDegree_mul _ _).trans ?_
      omega
    · rw [bind_clausePoly]
      obtain ⟨C, rfl | ⟨i, l, hl, rfl⟩ | rfl⟩ := hK
      ·
        rw [Finset.prod_singleton]
        have : (1 : MvPolynomial V (ZMod 2)) + 1 = 0 := by
          rw [← two_smul (ZMod 2) (1 : MvPolynomial V (ZMod 2)),
            show (2 : ZMod 2) = 0 from rfl, zero_smul]
        simp only [sub, Sum.elim_inr, idx_val, Nat.zero_min, pre_zero, ite_true, this]
        exact .zero
      ·
        have hi : i < C.1.card := by
          have := (List.getElem?_eq_some_iff.mp hl).1
          rwa [Finset.length_toList] at this
        have hCw : C.1.card ≤ w := hw C.1 C.2
        rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]
        have e1 : min i w = i := by omega
        have e2 : min (i + 1) w = i + 1 := by omega
        have e3 : (if l.2 = true then (1 : MvPolynomial V (ZMod 2)) + X l.1 else X l.1)
            = litPoly l := rfl
        simp only [sub, Sum.elim_inr, Sum.elim_inl, idx_val, e1, e2, ite_true, e3,
          Bool.false_eq_true, ite_false]
        rw [pre_succ C.1 i l hl]
        refine pcDerivable_mono (BoolVanish.vanish_derivable V (cnfSystem F) (2 * w) _ hbool ?_
          (fun x => eval_mul_one_add x _ _)) hB subset_rfl
        have d1 := totalDegree_pre_le C.1 i
        have d2 := totalDegree_litPoly_le l
        have d3 : (pre C.1 i * litPoly l).totalDegree ≤ i + 1 :=
          (totalDegree_mul _ _).trans (by omega)
        have d4 : (1 + pre C.1 i * litPoly l).totalDegree ≤ i + 1 := by
          refine (totalDegree_add _ _).trans (max_le ?_ d3)
          rw [totalDegree_one]
          omega
        have d5 : (litPoly l * (1 + pre C.1 i * litPoly l)).totalDegree ≤ 1 + (i + 1) :=
          (totalDegree_mul _ _).trans (by omega)
        refine (totalDegree_mul _ _).trans ?_
        omega
      ·
        have hCw : C.1.card ≤ w := hw C.1 C.2
        rw [Finset.prod_singleton]
        have e1 : min C.1.card w = C.1.card := by omega
        simp only [sub, Sum.elim_inr, idx_val, e1, Bool.false_eq_true, ite_false, pre_card]
        refine .ax (Or.inr ⟨C.1, C.2, rfl⟩) ?_
        rw [← pre_card]
        have := totalDegree_pre_le C.1 C.1.card
        omega
  have key := pcDerivable_replay (G := cnfSystem F) (T := w) (D := D) (s := 2 * w)
    (sub F w) (totalDegree_sub_le F w hw1) 1 (by rw [totalDegree_one]; omega) hax h
  rw [map_one, one_mul] at key
  exact key

theorem to3_pc_lower (F : Set (Clause V)) (w D : ℕ) (hw1 : 1 ≤ w) (hw : ∀ C ∈ F, C.card ≤ w)
    (h : ¬ PCRefutable (cnfSystem F) (w * D + 2 * w)) :
    ¬ PCRefutable (cnfSystem (to3 F w)) D :=
  fun h3 => h (to3_pc F w D hw1 hw h3)

theorem to3_card (F : Set (Clause V)) (w : ℕ) [Fintype V] [Fintype ↥F] :
    Fintype.card (V ⊕ (↥F × Fin (w + 1))) = Fintype.card V + Fintype.card ↥F * (w + 1) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

end Q.Helpers.ThreeCnf
end M31

section M32
namespace Q.ThreeCnfFamily
open PEqualNP.ProofComplexity

open PEqualNP.ProofComplexity PEqualNP.Expanders Q.Helpers.ThreeCnf

theorem graphPHP_unsat {m N : ℕ} (G : BipGraph m N) (h : N < m) :
    ¬ Satisfiable (graphPHP G) := by
  classical
  rintro ⟨a, ha⟩
  have hp : ∀ i : Fin m, ∃ e : GEdge G, e.1.1 = i ∧ a e = true := by
    intro i
    obtain ⟨l, hl, hal⟩ := ha _ (Or.inl ⟨i, rfl⟩)
    have h2 := (Finset.mem_filter.mp hl).2
    exact ⟨l.1, h2.1, by rw [hal, h2.2]⟩
  choose g hg1 hg2 using hp
  obtain ⟨i, i', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => (g i).1.2)
    (by simpa using h)
  obtain ⟨l, hl, hal⟩ := ha _ (Or.inr ⟨g i, g i', heq, by rw [hg1, hg1]; exact hne, rfl⟩)
  rcases Finset.mem_insert.mp hl with rfl | hl
  · simp [hg2] at hal
  · rw [Finset.mem_singleton] at hl
    subst hl
    simp [hg2] at hal

theorem card_pairs_le {m N : ℕ} (G : BipGraph m N) (b : ℕ) (hR : RightDegLe G b) :
    ((Finset.univ : Finset (GEdge G × GEdge G)).filter (fun p => p.1.1.2 = p.2.1.2)).card
      ≤ Fintype.card (GEdge G) * b := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ e ∈ (Finset.univ : Finset (GEdge G)),
      (((Finset.univ : Finset (GEdge G × GEdge G)).filter
        (fun p => p.1.1.2 = p.2.1.2)).filter (fun p => p.1 = e)).card ≤ b := by
    intro e _
    refine le_trans (Finset.card_le_card_of_injOn (t := rightNbrs G e.1.2)
      (fun p : GEdge G × GEdge G => p.2.1.1) ?_ ?_) (hR e.1.2)
    · intro p hp
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have h1 := (Finset.mem_filter.mp hp'.1).2
      have h2 : p.2.1.2 ∈ G p.2.1.1 := p.2.2
      rw [← h1, hp'.2] at h2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    · intro p hp p' hp' h
      have hq := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hp')
      have h1 := (Finset.mem_filter.mp hq.1).2
      have h1' := (Finset.mem_filter.mp hq'.1).2
      have e1 : p.1 = p'.1 := hq.2.trans hq'.2.symm
      have e2 : p.2.1.2 = p'.2.1.2 := by rw [← h1, ← h1', e1]
      exact Prod.ext e1 (Subtype.ext (Prod.ext h e2))
  calc _ ≤ ∑ _e : GEdge G, b := Finset.sum_le_sum hfib
    _ = Fintype.card (GEdge G) * b := by simp

theorem card_graphPHP_le {m N : ℕ} (G : BipGraph m N) (b : ℕ) (hL : LeftDegLe G b)
    (hR : RightDegLe G b) [Fintype ↥(graphPHP G)] :
    Fintype.card ↥(graphPHP G) ≤ m + m * b * b := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (GEdge G × GEdge G),
      S = Finset.univ.filter (fun p => p.1.1.2 = p.2.1.2) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (Clause (GEdge G)),
      T = (Finset.univ : Finset (Fin m)).image
          (fun i => Finset.univ.filter (fun l : Literal (GEdge G) => l.1.1.1 = i ∧ l.2 = true))
        ∪ S.image (fun p => {(p.1, false), (p.2, false)}) := ⟨_, rfl⟩
  have hsub : ∀ C, C ∈ graphPHP G → C ∈ T := by
    rintro C (⟨i, rfl⟩ | ⟨e, e', h, -, rfl⟩)
    · rw [hT]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · rw [hT]
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(e, e'), ?_, rfl⟩)
      rw [hS]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have hinj : Function.Injective
      (fun x : ↥(graphPHP G) => (⟨x.1, hsub x.1 x.2⟩ : {C // C ∈ T})) :=
    fun x y h => Subtype.ext (congrArg (fun z : {C // C ∈ T} => z.1) h)
  have hSc : S.card ≤ m * b * b := by
    rw [hS]
    exact le_trans (card_pairs_le G b hR)
      (Nat.mul_le_mul_right _ (PhpFinal.card_gedge_le G b hL))
  have hTc : T.card ≤ m + S.card := by
    rw [hT]
    refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add ?_ Finset.card_image_le)
    refine le_trans Finset.card_image_le ?_
    simp
  calc Fintype.card ↥(graphPHP G) ≤ Fintype.card {C // C ∈ T} :=
        Fintype.card_le_of_injective _ hinj
    _ = T.card := Fintype.card_coe T
    _ ≤ m + S.card := hTc
    _ ≤ m + m * b * b := Nat.add_le_add_left hSc _

section Rename

variable {V W : Type} [DecidableEq V] [DecidableEq W] (e : V ≃ W)

def ren (C : Clause V) : Clause W := C.image (fun l => (e l.1, l.2))

def back (q : LinEq W) : LinEq V := (q.1.map e.symm.toEmbedding, q.2)

def backLin (L : LinClause W) : LinClause V := L.image (back e)

omit [DecidableEq V] [DecidableEq W] in
theorem back_injective : Function.Injective (back e) := by
  intro q q' h
  have h' : (q.1.map e.symm.toEmbedding, q.2) = (q'.1.map e.symm.toEmbedding, q'.2) := h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  exact Prod.ext (Finset.map_injective _ h1) h2

omit [DecidableEq V] [DecidableEq W] in
theorem back_sat (a : V → Bool) (q : LinEq W) :
    LinEqSat a (back e q) ↔ LinEqSat (fun x => a (e.symm x)) q := by
  have hmap : (q.1.map e.symm.toEmbedding).filter (fun v => a v = true)
      = (q.1.filter (fun x => a (e.symm x) = true)).map e.symm.toEmbedding := by
    ext v
    constructor
    · intro hv
      obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv1
      exact Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hv2⟩, rfl⟩
    · intro hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, hx1, rfl⟩, hx2⟩
  unfold LinEqSat back
  dsimp only
  rw [hmap, Finset.card_map]

omit [DecidableEq W] in
theorem backLin_sat (a : V → Bool) (L : LinClause W) :
    LinClauseSat a (backLin e L) ↔ LinClauseSat (fun x => a (e.symm x)) L := by
  constructor
  · rintro ⟨q', hq', hs⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
    exact ⟨q, hq, (back_sat e a q).mp hs⟩
  · rintro ⟨q, hq, hs⟩
    exact ⟨back e q, Finset.mem_image.mpr ⟨q, hq, rfl⟩, (back_sat e a q).mpr hs⟩

theorem backLin_ren (C : Clause V) : backLin e (linOfClause (ren e C)) = linOfClause C := by
  unfold backLin linOfClause ren
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr (fun l _ => ?_)
  simp [back, Function.comp]

theorem back_derivation (F : Set (Clause V)) {π : List (LinClause W)}
    (h : IsLinDerivation ((fun C => linOfClause C) '' (ren e '' F)) π) :
    IsLinDerivation ((fun C => linOfClause C) '' F) (π.map (backLin e)) := by
  induction h with
  | nil => exact IsLinDerivation.nil
  | @ax π L hπ hL ih =>
    obtain ⟨C', ⟨C, hC, rfl⟩, rfl⟩ := hL
    rw [List.map_cons]
    exact IsLinDerivation.ax ih ⟨C, hC, (backLin_ren e C).symm⟩
  | @res π C D R hπ hC hD hR ih =>
    obtain ⟨f, hfC, hfD, rfl⟩ := hR
    rw [List.map_cons]
    have h0 : back e (f, false) ∈ backLin e C := Finset.mem_image_of_mem _ hfC
    have h1 : back e (f, true) ∈ backLin e D := Finset.mem_image_of_mem _ hfD
    refine IsLinDerivation.res ih (List.mem_map.mpr ⟨C, hC, rfl⟩)
      (List.mem_map.mpr ⟨D, hD, rfl⟩) ⟨f.map e.symm.toEmbedding, h0, h1, ?_⟩
    unfold backLin
    rw [Finset.image_union, Finset.image_erase (back_injective e),
      Finset.image_erase (back_injective e)]
    rfl
  | @weak π C D hπ hC hw ih =>
    rw [List.map_cons]
    refine IsLinDerivation.weak ih (List.mem_map.mpr ⟨C, hC, rfl⟩) (fun a ha => ?_)
    rw [backLin_sat] at ha ⊢
    exact hw _ ha

theorem back_refutation (F : Set (Clause V)) (π : List (LinClause W))
    (h : IsLinRefutation (ren e '' F) π) :
    IsLinRefutation F (π.map (backLin e)) :=
  ⟨back_derivation e F h.1, List.mem_map.mpr ⟨∅, h.2, Finset.image_empty _⟩⟩

omit [DecidableEq V] in

theorem ren_unsat (F : Set (Clause V)) (h : ¬ Satisfiable F) : ¬ Satisfiable (ren e '' F) := by
  rintro ⟨a, ha⟩
  refine h ⟨fun v => a (e v), fun C hC => ?_⟩
  obtain ⟨l', hl', hal⟩ := ha _ ⟨C, hC, rfl⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hl'
  exact ⟨l, hl, hal⟩

end Rename

theorem to_fin {V : Type} [Fintype V] [DecidableEq V] (F : Set (Clause V))
    (hw : ∀ C ∈ F, C.card ≤ 3) (hun : ¬ Satisfiable F) :
    ∃ F' : Finset (Clause (Fin (Fintype.card V))), (∀ C ∈ F', C.card ≤ 3) ∧
      ¬ Satisfiable (↑F' : Set (Clause (Fin (Fintype.card V)))) ∧
      ∀ π : List (LinClause (Fin (Fintype.card V))),
        IsLinRefutation (↑F' : Set (Clause (Fin (Fintype.card V)))) π →
        ∃ π' : List (LinClause V), IsLinRefutation F π' ∧ π'.length = π.length := by
  have hfin : (ren (Fintype.equivFin V) '' F).Finite := Set.toFinite _
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨C0, hC0, rfl⟩ := hfin.mem_toFinset.mp hC
    exact le_trans Finset.card_image_le (hw C0 hC0)
  · rw [Set.Finite.coe_toFinset]
    exact ren_unsat _ F hun
  · intro π hπ
    rw [Set.Finite.coe_toFinset] at hπ
    exact ⟨π.map (backLin (Fintype.equivFin V)), back_refutation _ F π hπ, List.length_map _⟩

theorem eval_mono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i))

theorem exp_arith3 (K A₀ N D card : ℕ) (hK : 0 < K) (hA : 0 < A₀) (hN : 0 < N)
    (hcard_pos : 0 < card) (hcard : card ≤ 2 * A₀ * N) (hND : N ≤ 2 * K * D) :
    (N : ℝ) / (2048 * (K : ℝ) ^ 2 * A₀) ≤ ((D : ℝ) ^ 2) / (256 * (card : ℝ)) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hAR : (0 : ℝ) < A₀ := by exact_mod_cast hA
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hcR : (0 : ℝ) < card := by exact_mod_cast hcard_pos
  have h1 : (card : ℝ) ≤ 2 * A₀ * N := by exact_mod_cast hcard
  have h2 : (N : ℝ) ^ 2 ≤ 4 * (K : ℝ) ^ 2 * (D : ℝ) ^ 2 := by
    have h : (N : ℝ) ≤ 2 * K * D := by exact_mod_cast hND
    have := pow_le_pow_left₀ hNR.le h 2
    calc (N : ℝ) ^ 2 ≤ (2 * K * D) ^ 2 := this
      _ = 4 * (K : ℝ) ^ 2 * (D : ℝ) ^ 2 := by ring
  have hden1 : (0 : ℝ) < 2048 * (K : ℝ) ^ 2 * A₀ :=
    mul_pos (mul_pos (by norm_num) (pow_pos hKR 2)) hAR
  have hden2 : (0 : ℝ) < 256 * (card : ℝ) := mul_pos (by norm_num) hcR
  rw [div_le_div_iff₀ hden1 hden2]
  have h512 : (0 : ℝ) ≤ 512 * A₀ := by linarith
  calc (N : ℝ) * (256 * (card : ℝ)) ≤ (N : ℝ) * (256 * (2 * A₀ * N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) hNR.le
    _ = 512 * A₀ * (N : ℝ) ^ 2 := by ring
    _ ≤ 512 * A₀ * (4 * (K : ℝ) ^ 2 * (D : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h2 h512
    _ = (D : ℝ) ^ 2 * (2048 * (K : ℝ) ^ 2 * A₀) := by ring

theorem graph3_exp (h46 : PhpFinal.Stmt046) :
    ∃ (c : ℝ) (A n₀ : ℕ), 0 < c ∧ 0 < A ∧ ∀ N ≥ n₀, 1 ≤ N ∧
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F : Set (Clause V)),
        (∀ C ∈ F, C.card ≤ 3) ∧ ¬ Satisfiable F ∧ Fintype.card V ≤ A * N ∧
        ∀ π : List (LinClause V), IsLinRefutation F π →
          Real.exp (c * (N : ℝ)) ≤ (π.length : ℝ) := by
  classical
  obtain ⟨b, s₀, n₀, hs₀, hG⟩ := Q.L043
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = max b 2 := ⟨_, rfl⟩
  have hw2 : 2 ≤ w := hw ▸ le_max_right _ _
  have hbw : b ≤ w := hw ▸ le_max_left _ _
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 4 * s₀ * w := ⟨_, rfl⟩
  have hKpos : 0 < K := by
    rw [hK]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hs₀) (by omega)
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℕ, A₀ = w + (1 + w * w) * (w + 1) := ⟨_, rfl⟩
  have hApos : 0 < A₀ := by omega
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hAR : (0 : ℝ) < A₀ := by exact_mod_cast hApos
  have hden : (0 : ℝ) < 2048 * (K : ℝ) ^ 2 * A₀ :=
    mul_pos (mul_pos (by norm_num) (pow_pos hKR 2)) hAR
  refine ⟨1 / (2048 * (K : ℝ) ^ 2 * A₀), 2 * A₀,
    max (max n₀ (32 * K)) (2 * ((4 * w + 2) * s₀)), div_pos one_pos hden, by omega, ?_⟩
  intro N hN
  have hn0 : n₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hn1 : 32 * K ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hn2 : 2 * ((4 * w + 2) * s₀) ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : 0 < N := by omega
  refine ⟨hNpos, ?_⟩
  obtain ⟨G, hL, hR, hE⟩ := hG N hn0

  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = N / K := ⟨_, rfl⟩
  have hD32 : 32 ≤ D := by
    rw [hD, Nat.le_div_iff_mul_le hKpos]
    exact hn1
  have hDK : D * K ≤ N := by
    rw [hD]
    exact Nat.div_mul_le_self N K
  have hND : N ≤ 2 * K * D := by
    have h1 : N < K * (D + 1) := by
      rw [hD]
      exact Nat.lt_mul_div_succ N hKpos
    have h2 : K ≤ K * D := Nat.le_mul_of_pos_right K (by omega)
    have e1 : K * (D + 1) = K * D + K := by ring
    have e2 : 2 * K * D = K * D + K * D := by ring
    rw [e1] at h1
    rw [e2]
    omega
  have hdeg : 2 * (w * D + 2 * w + 1) ≤ N / s₀ := by
    rw [Nat.le_div_iff_mul_le hs₀]
    have h1 : 4 * (s₀ * w * D) ≤ N := by
      calc 4 * (s₀ * w * D) = D * K := by rw [hK]; ring
        _ ≤ N := hDK
    have e : 2 * (w * D + 2 * w + 1) * s₀ = 2 * (s₀ * w * D) + (4 * w + 2) * s₀ := by ring
    rw [e]
    omega
  have hnr := h46 (N + 1) N G (N / s₀) (w * D + 2 * w) hE hdeg
  have hwid : ∀ C ∈ graphPHP G, C.card ≤ w := fun C hC => hw ▸ PhpFinal.graphPHP_width G b hL C hC
  have hnr3 : ¬ PCRefutable (cnfSystem (to3 (graphPHP G) w)) D :=
    to3_pc_lower (graphPHP G) w D (by omega) hwid hnr
  have instF : Fintype ↥(graphPHP G) := Fintype.ofFinite _
  refine ⟨GEdge G ⊕ (↥(graphPHP G) × Fin (w + 1)), inferInstance, inferInstance,
    to3 (graphPHP G) w, to3_width _ _,
    to3_unsat _ _ (graphPHP_unsat G (Nat.lt_succ_self N)), ?_, ?_⟩
  ·
    have hcE : Fintype.card (GEdge G) ≤ (N + 1) * w :=
      le_trans (PhpFinal.card_gedge_le G b hL) (Nat.mul_le_mul_left _ hbw)
    have hcF : Fintype.card ↥(graphPHP G) ≤ (N + 1) * (1 + w * w) := by
      calc Fintype.card ↥(graphPHP G) ≤ (N + 1) + (N + 1) * b * b := card_graphPHP_le G b hL hR
        _ ≤ (N + 1) + (N + 1) * w * w :=
          Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ hbw) hbw) _
        _ = (N + 1) * (1 + w * w) := by ring
    calc Fintype.card (GEdge G ⊕ (↥(graphPHP G) × Fin (w + 1)))
        = Fintype.card (GEdge G) + Fintype.card ↥(graphPHP G) * (w + 1) :=
          to3_card (graphPHP G) w
      _ ≤ (N + 1) * w + (N + 1) * (1 + w * w) * (w + 1) :=
          Nat.add_le_add hcE (Nat.mul_le_mul_right _ hcF)
      _ = (N + 1) * A₀ := by rw [hA₀]; ring
      _ ≤ (2 * N) * A₀ := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * A₀ * N := by ring
  · intro π hπ
    have hcard : Fintype.card (GEdge G ⊕ (↥(graphPHP G) × Fin (w + 1))) ≤ 2 * A₀ * N := by
      have hcE : Fintype.card (GEdge G) ≤ (N + 1) * w :=
        le_trans (PhpFinal.card_gedge_le G b hL) (Nat.mul_le_mul_left _ hbw)
      have hcF : Fintype.card ↥(graphPHP G) ≤ (N + 1) * (1 + w * w) := by
        calc Fintype.card ↥(graphPHP G) ≤ (N + 1) + (N + 1) * b * b :=
              card_graphPHP_le G b hL hR
          _ ≤ (N + 1) + (N + 1) * w * w :=
            Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ hbw) hbw) _
          _ = (N + 1) * (1 + w * w) := by ring
      calc Fintype.card (GEdge G ⊕ (↥(graphPHP G) × Fin (w + 1)))
          = Fintype.card (GEdge G) + Fintype.card ↥(graphPHP G) * (w + 1) :=
            to3_card (graphPHP G) w
        _ ≤ (N + 1) * w + (N + 1) * (1 + w * w) * (w + 1) :=
            Nat.add_le_add hcE (Nat.mul_le_mul_right _ hcF)
        _ = (N + 1) * A₀ := by rw [hA₀]; ring
        _ ≤ (2 * N) * A₀ := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * A₀ * N := by ring
    have hcard_pos : 0 < Fintype.card (GEdge G ⊕ (↥(graphPHP G) × Fin (w + 1))) :=
      Fintype.card_pos_iff.mpr
        ⟨Sum.inr (⟨_, (Or.inl ⟨(0 : Fin (N + 1)), rfl⟩ : _ ∈ graphPHP G)⟩, (0 : Fin (w + 1)))⟩
    have hsize := DegSizeAssembly.degree_to_size_256
      (GEdge G ⊕ (↥(graphPHP G) × Fin (w + 1))) (to3 (graphPHP G) w) π 3 D
      (to3_width _ _) (by omega) hD32 hπ hnr3
    have harith := exp_arith3 K A₀ N D _ hKpos hApos hNpos hcard_pos hcard hND
    have he : 1 / (2048 * (K : ℝ) ^ 2 * A₀) * (N : ℝ) = (N : ℝ) / (2048 * (K : ℝ) ^ 2 * A₀) := by
      ring
    rw [he]
    exact le_trans (Real.exp_le_exp.mpr harith) hsize

theorem three_cnf_hard (h46 : PhpFinal.Stmt046) :
    ∀ p : Polynomial ℕ, ∃ (n : ℕ) (F : Finset (PEqualNP.ProofComplexity.Clause (Fin n))), (∀ C ∈ F, C.card ≤ 3) ∧ ¬ PEqualNP.ProofComplexity.Satisfiable (↑F : Set (PEqualNP.ProofComplexity.Clause (Fin n))) ∧ ∀ π : List (PEqualNP.ProofComplexity.LinClause (Fin n)), PEqualNP.ProofComplexity.IsLinRefutation (↑F : Set (PEqualNP.ProofComplexity.Clause (Fin n))) π → p.eval n < π.length := by
  intro p
  obtain ⟨c, A, n₀, hc, hA, hmain⟩ := graph3_exp h46
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = p.natDegree := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i := ⟨_, rfl⟩
  obtain ⟨CA, hCA⟩ : ∃ CA : ℝ, CA = (C : ℝ) * (A : ℝ) ^ d := ⟨_, rfl⟩
  have hcpow : (0 : ℝ) < c ^ (d + 1) := pow_pos hc _
  have hfact : (0 : ℝ) < ((d + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨k, hk⟩ := exists_nat_gt (CA * ((d + 1).factorial : ℝ) / c ^ (d + 1))
  obtain ⟨N, hN0, hNk⟩ : ∃ N : ℕ, n₀ ≤ N ∧ k ≤ N := ⟨max n₀ k, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨hN1, V, instV, instD, F, hw, hun, hcard, hlen⟩ := hmain N hN0
  obtain ⟨F', h1, h2, h3⟩ := to_fin F hw hun
  refine ⟨Fintype.card V, F', h1, h2, ?_⟩
  intro π hπ
  obtain ⟨π', hπ', hl⟩ := h3 π hπ
  have hexp := hlen π' hπ'
  rw [hl] at hexp
  have hAN : 1 ≤ A * N := Nat.mul_pos hA hN1
  have hpoly : ((p.eval (Fintype.card V) : ℕ) : ℝ) ≤ CA * (N : ℝ) ^ d := by
    have hnat : p.eval (Fintype.card V) ≤ C * (A * N) ^ d := by
      have := Helpers.poly_eval_le_coeffSum_mul_pow p (A * N) hAN
      rw [← hC, ← hd] at this
      exact le_trans (eval_mono p hcard) this
    have hR : ((p.eval (Fintype.card V) : ℕ) : ℝ) ≤ (C : ℝ) * ((A : ℝ) * (N : ℝ)) ^ d := by
      exact_mod_cast hnat
    rw [hCA]
    calc ((p.eval (Fintype.card V) : ℕ) : ℝ) ≤ (C : ℝ) * ((A : ℝ) * (N : ℝ)) ^ d := hR
      _ = (C : ℝ) * (A : ℝ) ^ d * (N : ℝ) ^ d := by ring
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
  have hkn : CA * ((d + 1).factorial : ℝ) / c ^ (d + 1) < N :=
    lt_of_lt_of_le hk (by exact_mod_cast hNk)
  rw [div_lt_iff₀ hcpow] at hkn
  have hfac := Real.pow_div_factorial_le_exp (x := c * N)
    (mul_nonneg hc.le hNR.le) (d + 1)
  have hlt : CA * (N : ℝ) ^ d < (c * N) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
    rw [lt_div_iff₀ hfact]
    calc CA * (N : ℝ) ^ d * ((d + 1).factorial : ℝ)
        = CA * ((d + 1).factorial : ℝ) * (N : ℝ) ^ d := by ring
      _ < (N : ℝ) * c ^ (d + 1) * (N : ℝ) ^ d :=
          mul_lt_mul_of_pos_right hkn (pow_pos hNR d)
      _ = (c * N) ^ (d + 1) := by ring
  have hfin : ((p.eval (Fintype.card V) : ℕ) : ℝ) < (π.length : ℝ) := by linarith
  exact_mod_cast hfin

end Q.ThreeCnfFamily
end M32

section M33
namespace Q.Helpers
open PEqualNP.ProofComplexity

open MvPolynomial

theorem not_pcRefutable_of_pseudoReduction {σ : Type}
    {F : Set (MvPolynomial σ (ZMod 2))} {D : ℕ}
    (R : MvPolynomial σ (ZMod 2) →ₗ[ZMod 2] MvPolynomial σ (ZMod 2))
    (hax : ∀ f ∈ F, f.totalDegree ≤ D → R f = 0)
    (hmul : ∀ (v : σ) (a : σ →₀ ℕ), a.degree + 1 ≤ D →
      R (X v * monomial a 1) = R (X v * R (monomial a 1)))
    (hone : R 1 ≠ 0) :
    ¬ PCRefutable F D := by

  have hsum : ∀ (v : σ) (s : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → ZMod 2),
      (∀ a ∈ s, a.degree + 1 ≤ D) →
      R (X v * ∑ a ∈ s, c a • monomial a 1) =
        R (X v * R (∑ a ∈ s, c a • monomial a 1)) := by
    intro v s c hs
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul]
    exact Finset.sum_congr rfl fun a ha => by rw [hmul v a (hs a ha)]
  have key : ∀ {p : MvPolynomial σ (ZMod 2)}, PCDerivable F D p → R p = 0 := by
    intro p h
    induction h with
    | ax hp hdeg => exact hax _ hp hdeg
    | zero => exact map_zero R
    | add _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
    | @mulX j p _ hdeg ih =>
      by_cases hp0 : p = 0
      · rw [hp0, mul_zero, map_zero]
      · have hdeg' : p.totalDegree + 1 ≤ D := by
          rw [totalDegree_mul_of_isDomain (X_ne_zero j) hp0, totalDegree_X] at hdeg
          omega
        have hp : p = ∑ a ∈ p.support, p.coeff a • monomial a (1 : ZMod 2) := by
          conv_lhs => rw [p.as_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [smul_monomial, smul_eq_mul, mul_one]
        have hs : ∀ a ∈ p.support, a.degree + 1 ≤ D := by
          intro a ha
          have h1 : a.degree ≤ p.totalDegree := le_totalDegree ha
          omega
        have h2 := hsum j p.support (fun a => p.coeff a) hs
        rw [← hp, ih, mul_zero, map_zero] at h2
        exact h2
  intro href
  exact hone (key href)

end Q.Helpers
end M33

section M34
namespace Q.Helpers
open PEqualNP.ProofComplexity

open MvPolynomial

section Static

variable {σ : Type}

noncomputable def staticSpan (F : Set (MvPolynomial σ (ZMod 2))) (k : ℕ) :
    Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)) :=
  Submodule.span (ZMod 2)
    {q | ∃ (a : σ →₀ ℕ) (f : MvPolynomial σ (ZMod 2)),
      f ∈ F ∧ (monomial a 1 * f).totalDegree ≤ k ∧ q = monomial a 1 * f}

theorem monomial_one_mul_X (a : σ →₀ ℕ) (v : σ) :
    monomial a (1 : ZMod 2) * X v = monomial (a + Finsupp.single v 1) 1 := by
  rw [X, monomial_mul_monomial, mul_one]

theorem totalDegree_monomial_one (a : σ →₀ ℕ) :
    (monomial a (1 : ZMod 2)).totalDegree = a.degree := by
  rw [totalDegree_monomial _ one_ne_zero]
  rfl

theorem X_mul_mem_staticSpan {F : Set (MvPolynomial σ (ZMod 2))} {k : ℕ} (j : σ)
    {g : MvPolynomial σ (ZMod 2)} (hg : g ∈ staticSpan F k) :
    X j * g ∈ staticSpan F (k + 1) := by
  induction hg using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨a, f, hf, hdeg, rfl⟩ := hq
    have heq : X j * (monomial a 1 * f) =
        monomial (a + Finsupp.single j 1) (1 : ZMod 2) * f := by
      rw [← monomial_one_mul_X]
      ring
    refine Submodule.subset_span ⟨a + Finsupp.single j 1, f, hf, ?_, heq⟩
    rw [← heq]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    omega
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hx

theorem pcDerivable_mem_staticSpan {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    (hint : ∀ k < B, ∀ p, p ∈ staticSpan F (k + 1) → p.totalDegree ≤ k → p ∈ staticSpan F k)
    {p : MvPolynomial σ (ZMod 2)} (h : PCDerivable F B p) : p ∈ staticSpan F B := by
  induction h with
  | @ax p hp hdeg =>
    exact Submodule.subset_span ⟨0, p, hp, by simpa using hdeg, by simp⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
  | @mulX j p _ hdeg ih =>
    by_cases hp0 : p = 0
    · subst hp0
      simp
    have hXp : (X j * p).totalDegree = 1 + p.totalDegree := by
      rw [totalDegree_mul_of_isDomain (X_ne_zero j) hp0, totalDegree_X]
    obtain ⟨k, rfl⟩ : ∃ k, B = k + 1 := ⟨B - 1, by omega⟩
    exact X_mul_mem_staticSpan j (hint k (Nat.lt_succ_self k) p ih (by omega))

theorem one_mem_staticSpan_zero {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    (hint : ∀ k < B, ∀ p, p ∈ staticSpan F (k + 1) → p.totalDegree ≤ k → p ∈ staticSpan F k)
    (h : (1 : MvPolynomial σ (ZMod 2)) ∈ staticSpan F B) :
    (1 : MvPolynomial σ (ZMod 2)) ∈ staticSpan F 0 := by
  induction B with
  | zero => exact h
  | succ k ih =>
    exact ih (fun k' hk' => hint k' (by omega)) (hint k (by omega) 1 h (by simp))

theorem dual_eq_of_monomial_eq {k : ℕ}
    (f g : MvPolynomial σ (ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (h : ∀ a : σ →₀ ℕ, a.degree ≤ k → f (monomial a 1) = g (monomial a 1))
    (p : MvPolynomial σ (ZMod 2)) (hp : p.totalDegree ≤ k) : f p = g p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hm : monomial a (p.coeff a) = p.coeff a • monomial a (1 : ZMod 2) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, map_smul, h a ((le_totalDegree ha).trans hp)]

theorem support_add_single_one [DecidableEq σ] (a : σ →₀ ℕ) (v : σ) :
    (a + Finsupp.single v 1).support = insert v a.support := by
  ext u
  by_cases h : v = u
  · subst h
    simp
  · simp [Ne.symm h]

theorem card_support_le_degree (a : σ →₀ ℕ) : a.support.card ≤ a.degree := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun v hv => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)

end Static

section Matching

variable {m N : ℕ}

def IsPartialMatching (T : Finset (Fin m × Fin N)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, (a.1 = b.1 ∨ a.2 = b.2) → a = b

def MomentConsistent (m N k : ℕ) (z : Finset (Fin m × Fin N) → ZMod 2) : Prop :=
  ∀ T : Finset (Fin m × Fin N), IsPartialMatching T → T.card < k →
    ∀ i : Fin m, (∀ a ∈ T, a.1 ≠ i) →
      z T = ∑ j ∈ Finset.univ.filter (fun j : Fin N => ∀ a ∈ T, a.2 ≠ j), z (insert (i, j) T)

def MomentExt (m N k : ℕ) : Prop :=
  ∀ z : Finset (Fin m × Fin N) → ZMod 2, MomentConsistent m N k z →
    ∃ z' : Finset (Fin m × Fin N) → ZMod 2, MomentConsistent m N (k + 1) z' ∧
      ∀ T : Finset (Fin m × Fin N), IsPartialMatching T → T.card ≤ k → z' T = z T

theorem isPartialMatching_empty : IsPartialMatching (∅ : Finset (Fin m × Fin N)) := by
  intro a ha
  simp at ha

theorem IsPartialMatching.mono {S T : Finset (Fin m × Fin N)} (hT : IsPartialMatching T)
    (hST : S ⊆ T) : IsPartialMatching S :=
  fun a ha b hb h => hT a (hST ha) b (hST hb) h

theorem isPartialMatching_insert_iff {S : Finset (Fin m × Fin N)} (hS : IsPartialMatching S)
    {i : Fin m} (hrow : ∀ a ∈ S, a.1 ≠ i) (j : Fin N) :
    IsPartialMatching (insert (i, j) S) ↔ ∀ a ∈ S, a.2 ≠ j := by
  constructor
  · intro h a ha haj
    have := h a (Finset.mem_insert_of_mem ha) (i, j) (Finset.mem_insert_self _ _) (Or.inr haj)
    exact hrow a ha (by rw [this])
  · intro hcol a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
    · rfl
    · rcases hab with h | h
      · exact absurd h.symm (hrow b hb')
      · exact absurd h.symm (hcol b hb')
    · rcases hab with h | h
      · exact absurd h (hrow a ha')
      · exact absurd h (hcol a ha')
    · exact hS a ha' b hb' hab

theorem not_isPartialMatching_insert {S : Finset (Fin m × Fin N)} {i : Fin m} {j j0 : Fin N}
    (h0 : (i, j0) ∈ S) (hj : j ≠ j0) : ¬ IsPartialMatching (insert (i, j) S) := by
  intro h
  have := h (i, j) (Finset.mem_insert_self _ _) (i, j0) (Finset.mem_insert_of_mem h0)
    (Or.inl rfl)
  exact hj (congrArg Prod.snd this)

open Classical in

noncomputable def momentWeight (z : Finset (Fin m × Fin N) → ZMod 2)
    (S : Finset (Fin m × Fin N)) : ZMod 2 :=
  if IsPartialMatching S then z S else 0

theorem momentWeight_of_not {z : Finset (Fin m × Fin N) → ZMod 2}
    {S : Finset (Fin m × Fin N)} (h : ¬ IsPartialMatching S) : momentWeight z S = 0 :=
  ite_eq_right h

theorem momentWeight_of_matching {z : Finset (Fin m × Fin N) → ZMod 2}
    {S : Finset (Fin m × Fin N)} (h : IsPartialMatching S) : momentWeight z S = z S :=
  ite_eq_left h

theorem momentWeight_row_sum {z : Finset (Fin m × Fin N) → ZMod 2} {k : ℕ}
    (hz : MomentConsistent m N k z) (S : Finset (Fin m × Fin N))
    (hS : IsPartialMatching S → S.card < k) (i : Fin m) :
    ∑ j : Fin N, momentWeight z (insert (i, j) S) = momentWeight z S := by
  by_cases hM : IsPartialMatching S
  · by_cases hrow : ∀ a ∈ S, a.1 ≠ i
    · rw [momentWeight_of_matching hM, hz S hM (hS hM) i hrow, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hc : ∀ a ∈ S, a.2 ≠ j
      · rw [ite_eq_left hc,
          momentWeight_of_matching ((isPartialMatching_insert_iff hM hrow j).mpr hc)]
      · rw [ite_eq_right hc, momentWeight_of_not
          (fun h => hc ((isPartialMatching_insert_iff hM hrow j).mp h))]
    · push Not at hrow
      obtain ⟨⟨i', j0⟩, ha, hi⟩ := hrow
      simp only at hi
      subst hi
      rw [Finset.sum_eq_single j0]
      · rw [Finset.insert_eq_of_mem ha]
      · intro j _ hj
        exact momentWeight_of_not (not_isPartialMatching_insert ha hj)
      · intro h
        exact absurd (Finset.mem_univ _) h
  · rw [momentWeight_of_not hM]
    refine Finset.sum_eq_zero fun j _ => ?_
    exact momentWeight_of_not fun h => hM (h.mono (Finset.subset_insert _ _))

noncomputable def momentFunctional (z : Finset (Fin m × Fin N) → ZMod 2) :
    MvPolynomial (Fin m × Fin N) (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  (basisMonomials (Fin m × Fin N) (ZMod 2)).constr (ZMod 2)
    fun a => momentWeight z a.support

theorem momentFunctional_monomial (z : Finset (Fin m × Fin N) → ZMod 2)
    (a : Fin m × Fin N →₀ ℕ) :
    momentFunctional z (monomial a 1) = momentWeight z a.support := by
  have h := (basisMonomials (Fin m × Fin N) (ZMod 2)).constr_basis (ZMod 2)
    (fun a => momentWeight z a.support) a
  rw [coe_basisMonomials] at h
  exact h

theorem rowAxiom_totalDegree_le (i : Fin m) :
    ((∑ j : Fin N, X (i, j)) + 1 : MvPolynomial (Fin m × Fin N) (ZMod 2)).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine totalDegree_finsetSum_le fun j _ => ?_
  rw [totalDegree_X]

theorem one_le_rowAxiom_totalDegree (hN : 1 ≤ N) (i : Fin m) :
    1 ≤ ((∑ j : Fin N, X (i, j)) + 1 : MvPolynomial (Fin m × Fin N) (ZMod 2)).totalDegree := by
  by_contra hlt
  have h0 : ((∑ j : Fin N, X (i, j)) + 1 :
      MvPolynomial (Fin m × Fin N) (ZMod 2)).totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  have e0 := congrArg (eval (fun _ : Fin m × Fin N => (0 : ZMod 2))) h0
  have e1 := congrArg
    (eval (fun v : Fin m × Fin N => if v = (i, (⟨0, hN⟩ : Fin N)) then (1 : ZMod 2) else 0)) h0
  simp only [map_add, map_sum, eval_X, map_one, eval_C, Finset.sum_const_zero, zero_add] at e0 e1
  rw [← e0] at e1
  simp [Prod.mk.injEq] at e1

theorem monomial_one_mul_rowAxiom (a : Fin m × Fin N →₀ ℕ) (i : Fin m) :
    monomial a (1 : ZMod 2) * ((∑ j : Fin N, X (i, j)) + 1) =
      (∑ j : Fin N, monomial (a + Finsupp.single (i, j) 1) 1) + monomial a 1 := by
  rw [mul_add, mul_one, Finset.mul_sum]
  simp only [monomial_one_mul_X]

theorem momentFunctional_staticSpan (hN : 1 ≤ N) {z : Finset (Fin m × Fin N) → ZMod 2}
    {k : ℕ} (hz : MomentConsistent m N k z) {p : MvPolynomial (Fin m × Fin N) (ZMod 2)}
    (hp : p ∈ staticSpan (funPHPSystem m N) k) : momentFunctional z p = 0 := by
  induction hp using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]
  | mem q hq =>
    obtain ⟨a, f, hf, hdeg, rfl⟩ := hq
    rcases hf with ⟨v, rfl⟩ | ⟨i, j, j', hne, rfl⟩ | ⟨i, i', j, hne, rfl⟩ | ⟨i, rfl⟩
    · rw [mul_add, ← mul_assoc, monomial_one_mul_X, monomial_one_mul_X, map_add,
        momentFunctional_monomial, momentFunctional_monomial, support_add_single_one,
        support_add_single_one, Finset.insert_idem v a.support]
      exact CharTwo.add_self_eq_zero _
    · rw [← mul_assoc, monomial_one_mul_X, monomial_one_mul_X, momentFunctional_monomial,
        support_add_single_one, support_add_single_one]
      refine momentWeight_of_not fun h => hne ?_
      have := h (i, j) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (i, j')
        (Finset.mem_insert_self _ _) (Or.inl rfl)
      exact congrArg Prod.snd this
    · rw [← mul_assoc, monomial_one_mul_X, monomial_one_mul_X, momentFunctional_monomial,
        support_add_single_one, support_add_single_one]
      refine momentWeight_of_not fun h => hne ?_
      have := h (i, j) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (i', j)
        (Finset.mem_insert_self _ _) (Or.inr rfl)
      exact congrArg Prod.fst this
    · have hrow := one_le_rowAxiom_totalDegree (m := m) hN i
      have hne0 :
          ((∑ j : Fin N, X (i, j)) + 1 : MvPolynomial (Fin m × Fin N) (ZMod 2)) ≠ 0 := by
        intro h0
        rw [h0, totalDegree_zero] at hrow
        omega
      have hmon : monomial a (1 : ZMod 2) ≠ 0 := by
        rw [Ne, monomial_eq_zero]
        exact one_ne_zero
      rw [totalDegree_mul_of_isDomain hmon hne0, totalDegree_monomial_one] at hdeg
      have hcard := card_support_le_degree a
      rw [monomial_one_mul_rowAxiom, map_add, map_sum, momentFunctional_monomial]
      simp only [momentFunctional_monomial, support_add_single_one]
      rw [momentWeight_row_sum hz a.support (fun _ => by omega) i]
      exact CharTwo.add_self_eq_zero _

noncomputable def indMon (T : Finset (Fin m × Fin N)) : Fin m × Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => if v ∈ T then 1 else 0

theorem indMon_apply (T : Finset (Fin m × Fin N)) (v : Fin m × Fin N) :
    indMon T v = if v ∈ T then 1 else 0 := rfl

theorem indMon_support (T : Finset (Fin m × Fin N)) : (indMon T).support = T := by
  ext v
  simp [indMon_apply]

theorem indMon_degree (T : Finset (Fin m × Fin N)) : (indMon T).degree = T.card := by
  rw [Finsupp.degree_eq_sum]
  simp [indMon_apply]

theorem indMon_insert {T : Finset (Fin m × Fin N)} {v : Fin m × Fin N} (hv : v ∉ T) :
    indMon (insert v T) = indMon T + Finsupp.single v 1 := by
  ext u
  by_cases h : u = v
  · subst h
    simp [indMon_apply, hv]
  · simp [indMon_apply, h]

theorem eq_indMon_support {a : Fin m × Fin N →₀ ℕ} (h : ∀ v, a v ≤ 1) :
    a = indMon a.support := by
  ext v
  have := h v
  by_cases h0 : a v = 0
  · simp [indMon_apply, h0]
  · simp [indMon_apply, h0]
    omega

theorem dual_monomial_eq_indMon {k : ℕ}
    {φ : MvPolynomial (Fin m × Fin N) (ZMod 2) →ₗ[ZMod 2] ZMod 2}
    (hφ : ∀ q ∈ staticSpan (funPHPSystem m N) k, φ q = 0) :
    ∀ (n : ℕ) (a : Fin m × Fin N →₀ ℕ), a.degree = n → a.degree ≤ k →
      φ (monomial a 1) = φ (monomial (indMon a.support) 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a han hak
    by_cases h : ∀ v, a v ≤ 1
    · rw [← eq_indMon_support h]
    push Not at h
    obtain ⟨v, hv⟩ := h
    have hle : Finsupp.single v 2 ≤ a := by
      intro u
      by_cases huv : v = u
      · subst huv
        rw [Finsupp.single_eq_same]
        omega
      · simp [huv]
    obtain ⟨b, hb⟩ : ∃ b, a = b + Finsupp.single v 2 :=
      ⟨a - Finsupp.single v 2, (tsub_add_cancel_of_le hle).symm⟩
    set c := b + Finsupp.single v 1 with hc
    have hac : a = c + Finsupp.single v 1 := by
      rw [hb, hc, add_assoc, ← Finsupp.single_add]
    have hdeg : a.degree = c.degree + 1 := by
      rw [hac, map_add, Finsupp.degree_single]
    have hq : monomial b (1 : ZMod 2) * (X v * X v + X v) = monomial a 1 + monomial c 1 := by
      rw [mul_add, ← mul_assoc, monomial_one_mul_X, monomial_one_mul_X, ← hc, ← hac]
    have hmem : monomial a (1 : ZMod 2) + monomial c 1 ∈ staticSpan (funPHPSystem m N) k := by
      refine Submodule.subset_span ⟨b, _, Or.inl ⟨v, rfl⟩, ?_, hq.symm⟩
      rw [hq]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [totalDegree_monomial_one]
        exact hak
      · rw [totalDegree_monomial_one]
        omega
    have h0 := hφ _ hmem
    rw [map_add, CharTwo.add_eq_zero] at h0
    have hsupp : a.support = c.support := by
      rw [hac, support_add_single_one, Finset.insert_eq_of_mem]
      rw [Finsupp.mem_support_iff, hc]
      simp
    rw [h0, hsupp]
    exact ih c.degree (by omega) c rfl (by omega)

theorem dual_monomial_eq_zero {k : ℕ}
    {φ : MvPolynomial (Fin m × Fin N) (ZMod 2) →ₗ[ZMod 2] ZMod 2}
    (hφ : ∀ q ∈ staticSpan (funPHPSystem m N) k, φ q = 0)
    (a : Fin m × Fin N →₀ ℕ) (hak : a.degree ≤ k) (hM : ¬ IsPartialMatching a.support) :
    φ (monomial a 1) = 0 := by
  unfold IsPartialMatching at hM
  push Not at hM
  obtain ⟨u, hu, v, hv, huv, hne⟩ := hM
  have hle : Finsupp.single u 1 + Finsupp.single v 1 ≤ a := by
    intro w
    have h1 := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu)
    have h2 := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    by_cases hwu : u = w
    · subst hwu
      simpa [Finsupp.single_apply, Ne.symm hne] using h1
    · by_cases hwv : v = w
      · subst hwv
        simpa [Finsupp.single_apply, hne] using h2
      · simp [hwu, hwv]
  obtain ⟨b, hb⟩ : ∃ b, a = b + (Finsupp.single u 1 + Finsupp.single v 1) :=
    ⟨a - (Finsupp.single u 1 + Finsupp.single v 1), (tsub_add_cancel_of_le hle).symm⟩
  have hq : monomial b (1 : ZMod 2) * (X u * X v) = monomial a 1 := by
    rw [← mul_assoc, monomial_one_mul_X, monomial_one_mul_X, hb, add_assoc]
  have hF : (X u * X v : MvPolynomial (Fin m × Fin N) (ZMod 2)) ∈ funPHPSystem m N := by
    obtain ⟨i, j⟩ := u
    obtain ⟨i', j'⟩ := v
    rcases huv with h | h
    · simp only at h
      subst h
      exact Or.inr (Or.inl ⟨i, j, j', fun h => hne (by rw [h]), rfl⟩)
    · simp only at h
      subst h
      exact Or.inr (Or.inr (Or.inl ⟨i, i', j, fun h => hne (by rw [h]), rfl⟩))
  refine hφ _ (Submodule.subset_span ⟨b, _, hF, ?_, hq.symm⟩)
  rw [hq, totalDegree_monomial_one]
  exact hak

theorem momentConsistent_of_dual {k : ℕ}
    {φ : MvPolynomial (Fin m × Fin N) (ZMod 2) →ₗ[ZMod 2] ZMod 2}
    (hφ : ∀ q ∈ staticSpan (funPHPSystem m N) k, φ q = 0) :
    MomentConsistent m N k fun T => φ (monomial (indMon T) 1) := by
  intro T hT hcard i hrow
  have hnot : ∀ j : Fin N, (i, j) ∉ T := fun j hj => hrow _ hj rfl
  have hmem : monomial (indMon T) (1 : ZMod 2) * ((∑ j : Fin N, X (i, j)) + 1) ∈
      staticSpan (funPHPSystem m N) k := by
    refine Submodule.subset_span ⟨indMon T, _, Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)), ?_, rfl⟩
    refine (totalDegree_mul _ _).trans ?_
    have h1 := rowAxiom_totalDegree_le (N := N) i
    rw [totalDegree_monomial_one, indMon_degree]
    omega
  have h0 := hφ _ hmem
  rw [monomial_one_mul_rowAxiom, map_add, CharTwo.add_eq_zero, map_sum] at h0
  show φ (monomial (indMon T) 1) = _
  rw [← h0, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← indMon_insert (hnot j)]
  by_cases hc : ∀ a ∈ T, a.2 ≠ j
  · rw [ite_eq_left hc]
  · rw [ite_eq_right hc]
    refine dual_monomial_eq_zero hφ _ ?_ ?_
    · rw [indMon_degree, Finset.card_insert_of_notMem (hnot j)]
      omega
    · rw [indMon_support]
      exact fun h => hc ((isPartialMatching_insert_iff hT hrow j).mp h)

theorem dual_eq_momentFunctional {k : ℕ}
    {φ : MvPolynomial (Fin m × Fin N) (ZMod 2) →ₗ[ZMod 2] ZMod 2}
    (hφ : ∀ q ∈ staticSpan (funPHPSystem m N) k, φ q = 0)
    (p : MvPolynomial (Fin m × Fin N) (ZMod 2)) (hp : p.totalDegree ≤ k) :
    φ p = momentFunctional (fun T => φ (monomial (indMon T) 1)) p := by
  refine dual_eq_of_monomial_eq _ _ (fun a ha => ?_) p hp
  rw [momentFunctional_monomial]
  by_cases hM : IsPartialMatching a.support
  · rw [momentWeight_of_matching hM]
    exact dual_monomial_eq_indMon hφ _ a rfl ha
  · rw [momentWeight_of_not hM]
    exact dual_monomial_eq_zero hφ a ha hM

theorem staticSpan_funPHP_inter (hN : 1 ≤ N) {k : ℕ} (hext : MomentExt m N k)
    (p : MvPolynomial (Fin m × Fin N) (ZMod 2))
    (hp : p ∈ staticSpan (funPHPSystem m N) (k + 1)) (hdeg : p.totalDegree ≤ k) :
    p ∈ staticSpan (funPHPSystem m N) k := by
  by_contra hnot
  obtain ⟨φ, hφp, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hφ : ∀ q ∈ staticSpan (funPHPSystem m N) k, φ q = 0 := by
    intro q hq
    have : φ q ∈ (staticSpan (funPHPSystem m N) k).map φ := Submodule.mem_map_of_mem hq
    rw [hmap] at this
    exact (Submodule.mem_bot _).mp this
  obtain ⟨z', hz', hagree⟩ := hext _ (momentConsistent_of_dual hφ)
  apply hφp
  rw [dual_eq_momentFunctional hφ p hdeg, ← momentFunctional_staticSpan hN hz' hp]
  refine dual_eq_of_monomial_eq _ _ (fun a ha => ?_) p hdeg
  rw [momentFunctional_monomial, momentFunctional_monomial]
  by_cases hM : IsPartialMatching a.support
  · rw [momentWeight_of_matching hM, momentWeight_of_matching hM]
    exact (hagree _ hM ((card_support_le_degree a).trans ha)).symm
  · rw [momentWeight_of_not hM, momentWeight_of_not hM]

theorem no_pc_refutation_of_momentExt :
    ∀ m N B : ℕ, 1 ≤ N → (∀ k < B, MomentExt m N k) →
      ¬ PCRefutable (funPHPSystem m N) B := by
  intro m N B hN hext href
  have hint : ∀ k < B, ∀ p, p ∈ staticSpan (funPHPSystem m N) (k + 1) → p.totalDegree ≤ k →
      p ∈ staticSpan (funPHPSystem m N) k :=
    fun k hk p => staticSpan_funPHP_inter hN (hext k hk) p
  have h0 := one_mem_staticSpan_zero hint (pcDerivable_mem_staticSpan hint href)
  have hz : MomentConsistent m N 0 fun _ => 1 := by
    intro T _ hcard
    omega
  have hval := momentFunctional_staticSpan hN hz h0
  have h1 : (1 : MvPolynomial (Fin m × Fin N) (ZMod 2)) = monomial 0 1 := rfl
  rw [h1, momentFunctional_monomial, Finsupp.support_zero,
    momentWeight_of_matching isPartialMatching_empty] at hval
  exact one_ne_zero hval

theorem momentExt_zero (m N : ℕ) (hN : 1 ≤ N) : MomentExt m N 0 := by
  intro z _
  refine ⟨fun T => if T = ∅ then z ∅ else
    if ∃ i : Fin m, T = {(i, (⟨0, hN⟩ : Fin N))} then z ∅ else 0, ?_, ?_⟩
  · intro T _ hcard i _
    have hT : T = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hT
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
      ite_true, insert_empty_eq, Finset.singleton_ne_empty, ite_false]
    rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
    · rw [ite_eq_left ⟨i, rfl⟩]
    · intro j _ hj
      refine ite_eq_right ?_
      rintro ⟨i', h⟩
      rw [Finset.singleton_inj] at h
      exact hj (congrArg Prod.snd h)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro T _ hcard
    have hT : T = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hT
    simp

theorem not_momentExt_zero_of_no_holes (m : ℕ) (hm : 1 ≤ m) : ¬ MomentExt m 0 0 := by
  intro h
  obtain ⟨z', hz', hagree⟩ := h (fun _ => 1) (fun T _ hcard => by omega)
  have h1 := hz' ∅ isPartialMatching_empty (by simp) ⟨0, hm⟩ (by simp)
  rw [hagree ∅ isPartialMatching_empty (by simp)] at h1
  simp at h1

theorem not_momentExt_two_one_one : ¬ MomentExt 2 1 1 := by
  intro h
  have hz : MomentConsistent 2 1 1 fun _ => 1 := by
    intro T _ hcard i _
    have hT : T = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hT
    simp
  obtain ⟨z', hz', hagree⟩ := h _ hz
  have hM : IsPartialMatching ({((0 : Fin 2), (0 : Fin 1))} : Finset (Fin 2 × Fin 1)) := by
    intro a ha b hb _
    rw [Finset.mem_singleton] at ha hb
    rw [ha, hb]
  have h1 := hz' {((0 : Fin 2), (0 : Fin 1))} hM (by simp) 1 (by simp)
  rw [hagree _ hM (by simp)] at h1
  have hempty : (Finset.univ.filter fun j : Fin 1 =>
      ∀ a ∈ ({((0 : Fin 2), (0 : Fin 1))} : Finset (Fin 2 × Fin 1)), a.2 ≠ j) = ∅ := by
    decide
  rw [hempty, Finset.sum_empty] at h1
  exact one_ne_zero h1

end Matching

end Q.Helpers
end M34

section M35
namespace Q.Helpers
open PEqualNP.ProofComplexity

open MvPolynomial

variable {σ : Type} [Countable σ]

noncomputable def monoKey (a : σ →₀ ℕ) : ℕ ×ₗ ℕ :=
  toLex (a.degree, Classical.choose (Countable.exists_injective_nat (σ →₀ ℕ)) a)

def MonoLt (b a : σ →₀ ℕ) : Prop := monoKey b < monoKey a

theorem monoKey_injective : Function.Injective (monoKey (σ := σ)) := by
  intro a b h
  have h2 := congrArg (fun x => (ofLex x).2) h
  simp only [monoKey, ofLex_toLex] at h2
  exact Classical.choose_spec (Countable.exists_injective_nat (σ →₀ ℕ)) h2

theorem monoLt_of_degree_lt {a b : σ →₀ ℕ} (h : b.degree < a.degree) : MonoLt b a := by
  unfold MonoLt monoKey
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

theorem degree_le_of_monoLt {a b : σ →₀ ℕ} (h : MonoLt b a) : b.degree ≤ a.degree := by
  unfold MonoLt monoKey at h
  rcases Prod.Lex.toLex_lt_toLex.1 h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem monoLt_wellFounded : WellFounded (MonoLt (σ := σ)) :=
  InvImage.wf monoKey wellFounded_lt

theorem monoLt_trans {a b c : σ →₀ ℕ} (h1 : MonoLt a b) (h2 : MonoLt b c) : MonoLt a c :=
  lt_trans (α := ℕ ×ₗ ℕ) h1 h2

def IsStd (U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (a : σ →₀ ℕ) : Prop :=
  monomial a (1 : ZMod 2) ∉ U ⊔ restrictSupport (ZMod 2) {b | MonoLt b a}

noncomputable def echelonStd (U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) :
    Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)) :=
  restrictSupport (ZMod 2) {a | IsStd U a}

omit [Countable σ] in
theorem echelon_restrictSupport_le {s : Set (σ →₀ ℕ)}
    {P : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))}
    (h : ∀ b ∈ s, monomial b (1 : ZMod 2) ∈ P) : restrictSupport (ZMod 2) s ≤ P := by
  rw [restrictSupport_eq_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨b, hb, rfl⟩
  exact h b hb

theorem echelon_disjoint (U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) :
    Disjoint (echelonStd U) U := by
  classical
  rw [Submodule.disjoint_def]
  intro h hS hU
  by_contra hne
  have hsupp : h.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image h.support monoKey hsupp
  have hstd : IsStd U a := ((mem_restrictSupport_iff (R := ZMod 2)).1 hS) ha
  apply hstd
  have key : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  have hc : h.coeff a = 1 := key _ (mem_support_iff.1 ha)
  have hw : h - monomial a 1 ∈ restrictSupport (ZMod 2) {b | MonoLt b a} := by
    rw [mem_restrictSupport_iff]
    intro b hb
    have hb' : (h - monomial a 1).coeff b ≠ 0 := mem_support_iff.1 hb
    rw [coeff_sub, coeff_monomial] at hb'
    by_cases hab : a = b
    · subst hab
      simp [hc] at hb'
    · rw [if_neg hab, sub_zero] at hb'
      have hbS : b ∈ h.support := mem_support_iff.2 hb'
      exact lt_of_le_of_ne (hmax b hbS) (fun e => hab (monoKey_injective e).symm)
  have heq : monomial a (1 : ZMod 2) = h - (h - monomial a 1) := (sub_sub_cancel _ _).symm
  rw [heq]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left hU) (Submodule.mem_sup_right hw)

theorem echelon_monomial_mem (U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    (a : σ →₀ ℕ) :
    monomial a (1 : ZMod 2) ∈
      U ⊔ (echelonStd U ⊓ restrictSupport (ZMod 2) {b | b = a ∨ MonoLt b a}) := by
  induction a using (monoLt_wellFounded (σ := σ)).induction
  rename_i a ih
  by_cases hs : IsStd U a
  · apply Submodule.mem_sup_right
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · exact (monomial_mem_restrictSupport (R := ZMod 2)).2 (Or.inl hs)
    · exact (monomial_mem_restrictSupport (R := ZMod 2)).2 (Or.inl (Or.inl rfl))
  · have hmem : monomial a (1 : ZMod 2) ∈ U ⊔ restrictSupport (ZMod 2) {b | MonoLt b a} :=
      Classical.byContradiction fun h => hs h
    have hle : U ⊔ restrictSupport (ZMod 2) {b | MonoLt b a} ≤
        U ⊔ (echelonStd U ⊓ restrictSupport (ZMod 2) {b | b = a ∨ MonoLt b a}) := by
      refine sup_le le_sup_left ?_
      refine echelon_restrictSupport_le ?_
      intro b hb
      refine (sup_le_sup_left (inf_le_inf_left _ (restrictSupport_mono (R := ZMod 2) ?_)) U)
        (ih b hb)
      intro c hc
      rcases hc with rfl | hc
      · exact Or.inr hb
      · exact Or.inr (monoLt_trans hc hb)
    exact hle hmem

theorem echelon_le_of_downClosed (U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    {s : Set (σ →₀ ℕ)} (hs : ∀ a ∈ s, ∀ b, MonoLt b a → b ∈ s) :
    restrictSupport (ZMod 2) s ≤ U ⊔ (echelonStd U ⊓ restrictSupport (ZMod 2) s) := by
  refine echelon_restrictSupport_le ?_
  intro a ha
  refine (sup_le_sup_left (inf_le_inf_left _ (restrictSupport_mono (R := ZMod 2) ?_)) U)
    (echelon_monomial_mem U a)
  intro b hb
  rcases hb with hb | hb
  · rw [hb]; exact ha
  · exact hs a ha b hb

theorem echelon_isCompl (U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) :
    IsCompl (echelonStd U) U := by
  refine ⟨echelon_disjoint U, ?_⟩
  rw [codisjoint_iff, eq_top_iff]
  intro f _
  have hf : f ∈ restrictSupport (ZMod 2) (Set.univ : Set (σ →₀ ℕ)) := by
    rw [mem_restrictSupport_iff]
    exact Set.subset_univ _
  have h := echelon_le_of_downClosed U (s := Set.univ) (fun _ _ _ _ => trivial) hf
  have hle : U ⊔ (echelonStd U ⊓ restrictSupport (ZMod 2) (Set.univ : Set (σ →₀ ℕ))) ≤
      echelonStd U ⊔ U :=
    sup_le le_sup_right (inf_le_left.trans le_sup_left)
  exact hle h

noncomputable def nf (U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) :
    MvPolynomial σ (ZMod 2) →ₗ[ZMod 2] MvPolynomial σ (ZMod 2) :=
  Submodule.projection (echelonStd U) U (echelon_isCompl U)

theorem nf_mem_echelonStd (U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    (f : MvPolynomial σ (ZMod 2)) : nf U f ∈ echelonStd U :=
  Submodule.projection_apply_mem (echelon_isCompl U) f

theorem nf_sub_mem (U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    (f : MvPolynomial σ (ZMod 2)) : f - nf U f ∈ U :=
  Submodule.sub_projection_mem (echelon_isCompl U) f

theorem nf_support_isStd (U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    (f : MvPolynomial σ (ZMod 2)) : ∀ a ∈ (nf U f).support, IsStd U a :=
  fun _ ha => ((mem_restrictSupport_iff (R := ZMod 2)).1 (nf_mem_echelonStd U f)) ha

theorem nf_unique (U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    {f g : MvPolynomial σ (ZMod 2)} (hg : ∀ a ∈ g.support, IsStd U a) (hfg : f - g ∈ U) :
    nf U f = g := by
  have hgS : g ∈ echelonStd U := (mem_restrictSupport_iff (R := ZMod 2)).2 fun a ha => hg a ha
  have h1 : nf U f - g ∈ echelonStd U := Submodule.sub_mem _ (nf_mem_echelonStd U f) hgS
  have h2 : nf U f - g ∈ U := by
    have h3 := Submodule.sub_mem _ hfg (nf_sub_mem U f)
    rwa [sub_sub_sub_cancel_left] at h3
  exact sub_eq_zero.1 ((Submodule.disjoint_def.1 (echelon_disjoint U)) _ h1 h2)

theorem nf_eq_zero_iff (U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    (f : MvPolynomial σ (ZMod 2)) : nf U f = 0 ↔ f ∈ U := by
  constructor
  · intro h
    have h3 := nf_sub_mem U f
    rwa [h, sub_zero] at h3
  · intro h
    exact nf_unique U (by simp) (by rwa [sub_zero])

theorem nf_mem_of_downClosed (U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    {s : Set (σ →₀ ℕ)} (hs : ∀ a ∈ s, ∀ b, MonoLt b a → b ∈ s)
    {f : MvPolynomial σ (ZMod 2)} (hf : f ∈ restrictSupport (ZMod 2) s) :
    nf U f ∈ restrictSupport (ZMod 2) s := by
  obtain ⟨u, hu, g, hg, hug⟩ := Submodule.mem_sup.1 (echelon_le_of_downClosed U hs hf)
  have hgs := Submodule.mem_inf.1 hg
  have hnf : nf U f = g := by
    refine nf_unique U (fun c hc => (mem_restrictSupport_iff (R := ZMod 2)).1 hgs.1 hc) ?_
    rw [← hug, add_sub_cancel_right]
    exact hu
  rw [hnf]
  exact hgs.2

theorem nf_monomial_support (U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    (a : σ →₀ ℕ) : ∀ b ∈ (nf U (monomial a 1)).support, b = a ∨ MonoLt b a := by
  have hd : ∀ c ∈ {b | b = a ∨ MonoLt b a}, ∀ b, MonoLt b c → b ∈ {b | b = a ∨ MonoLt b a} := by
    intro c hc b hb
    rcases hc with hc | hc
    · rw [hc] at hb
      exact Or.inr hb
    · exact Or.inr (monoLt_trans hb hc)
  have hm : monomial a (1 : ZMod 2) ∈ restrictSupport (ZMod 2) {b | b = a ∨ MonoLt b a} :=
    (monomial_mem_restrictSupport (R := ZMod 2)).2 (Or.inl (Or.inl rfl))
  intro b hb
  exact (mem_restrictSupport_iff (R := ZMod 2)).1 (nf_mem_of_downClosed U hd hm) hb

omit [Countable σ] in
theorem echelon_sum_eq_degree (b : σ →₀ ℕ) : (b.sum fun _ e => e) = b.degree := by
  rw [Finsupp.degree_apply]
  rfl

theorem totalDegree_nf_le (U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    (f : MvPolynomial σ (ZMod 2)) : (nf U f).totalDegree ≤ f.totalDegree := by
  have hd : ∀ c ∈ {b : σ →₀ ℕ | b.degree ≤ f.totalDegree}, ∀ b, MonoLt b c →
      b ∈ {b : σ →₀ ℕ | b.degree ≤ f.totalDegree} :=
    fun _ hc _ hb => le_trans (degree_le_of_monoLt hb) hc
  have hf : f ∈ restrictSupport (ZMod 2) {b : σ →₀ ℕ | b.degree ≤ f.totalDegree} := by
    rw [mem_restrictSupport_iff]
    intro b hb
    exact (echelon_sum_eq_degree b).symm.trans_le (le_totalDegree hb)
  have hg := (mem_restrictSupport_iff (R := ZMod 2)).1 (nf_mem_of_downClosed U hd hf)
  unfold totalDegree
  exact Finset.sup_le fun b hb => (echelon_sum_eq_degree b).trans_le (hg hb)

end Q.Helpers
end M35

section M36
namespace Q.Helpers
open PEqualNP.ProofComplexity

open PEqualNP.Expanders

variable {m N : ℕ} (G : BipGraph m N)

def ContainedIn (s : ℕ) (H : Finset (Fin N)) (T : Finset (Fin m)) : Prop :=
  T.card ≤ s ∧ uniqueNbrs G T ⊆ H

open Classical in

noncomputable def supp (s : ℕ) (H : Finset (Fin N)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => ∃ T, i ∈ T ∧ ContainedIn G s H T)

open Classical in
lemma mem_supp {s : ℕ} {H : Finset (Fin N)} {i : Fin m} :
    i ∈ supp G s H ↔ ∃ T, i ∈ T ∧ ContainedIn G s H T := by
  simp [supp]

def SuppClosed (s : ℕ) (K : Finset (Fin N)) (S : Finset (Fin m)) : Prop :=
  ∀ T : Finset (Fin m), S ⊂ T → T.card ≤ s → ¬ uniqueNbrs G T ⊆ K ∪ S.biUnion G

lemma mem_uniqueNbrs {T : Finset (Fin m)} {j : Fin N} :
    j ∈ uniqueNbrs G T ↔ (T.filter (fun i => j ∈ G i)).card = 1 := by
  simp [uniqueNbrs]

theorem uniqueNbrs_union_subset (A B : Finset (Fin m)) :
    uniqueNbrs G (A ∪ B) ⊆ uniqueNbrs G A ∪ uniqueNbrs G B := by
  intro j hj
  rw [mem_uniqueNbrs, Finset.filter_union] at hj
  rw [Finset.mem_union, mem_uniqueNbrs, mem_uniqueNbrs]
  by_cases hA : (A.filter (fun i => j ∈ G i)).card = 0
  · right
    rw [Finset.card_eq_zero] at hA
    rw [hA, Finset.empty_union] at hj
    exact hj
  · left
    have h1 : (A.filter (fun i => j ∈ G i)).card ≤ 1 :=
      hj ▸ Finset.card_le_card Finset.subset_union_left
    omega

lemma two_mul_card_le_of_containedIn {s : ℕ} (hG : IsBdryExpander G s 2)
    {H : Finset (Fin N)} {T : Finset (Fin m)} (hT : ContainedIn G s H T) :
    2 * T.card ≤ H.card :=
  (hG T hT.1).trans (Finset.card_le_card hT.2)

lemma containedIn_union {s : ℕ} (hG : IsBdryExpander G s 2) {H : Finset (Fin N)}
    (hH : H.card ≤ s) {A B : Finset (Fin m)} (hA : ContainedIn G s H A)
    (hB : ContainedIn G s H B) : ContainedIn G s H (A ∪ B) := by
  refine ⟨?_, ?_⟩
  · have h1 := two_mul_card_le_of_containedIn G hG hA
    have h2 := two_mul_card_le_of_containedIn G hG hB
    have h3 := Finset.card_union_le A B
    omega
  · exact (uniqueNbrs_union_subset G A B).trans (Finset.union_subset hA.2 hB.2)

lemma containedIn_empty (s : ℕ) (H : Finset (Fin N)) :
    ContainedIn G s H (∅ : Finset (Fin m)) := by
  refine ⟨by simp, ?_⟩
  intro j hj
  simp [uniqueNbrs] at hj

theorem supp_containedIn {s : ℕ} (hG : IsBdryExpander G s 2) {H : Finset (Fin N)}
    (hH : H.card ≤ s) : ContainedIn G s H (supp G s H) := by

  have key : ∀ U : Finset (Fin m), U ⊆ supp G s H →
      ∃ T, U ⊆ T ∧ T ⊆ supp G s H ∧ ContainedIn G s H T := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨∅, Finset.empty_subset _, Finset.empty_subset _, containedIn_empty G s H⟩
    | insert i U _ ih =>
      intro hU
      obtain ⟨T, hUT, hTS, hT⟩ := ih ((Finset.subset_insert i U).trans hU)
      have hi : i ∈ supp G s H := hU (Finset.mem_insert_self i U)
      obtain ⟨Ti, hiTi, hTi⟩ := (mem_supp G).mp hi
      have hTiS : Ti ⊆ supp G s H := fun k hk =>
        (mem_supp G).mpr ⟨Ti, hk, hTi⟩
      refine ⟨Ti ∪ T, ?_, Finset.union_subset hTiS hTS, containedIn_union G hG hH hTi hT⟩
      exact Finset.insert_subset (Finset.mem_union_left _ hiTi)
        (hUT.trans Finset.subset_union_right)
  obtain ⟨T, h1, h2, hT⟩ := key (supp G s H) (Finset.Subset.refl _)
  rw [← Finset.Subset.antisymm h2 h1]
  exact hT

theorem two_mul_card_supp_le {s : ℕ} (hG : IsBdryExpander G s 2) {H : Finset (Fin N)}
    (hH : H.card ≤ s) : 2 * (supp G s H).card ≤ H.card :=
  two_mul_card_le_of_containedIn G hG (supp_containedIn G hG hH)

lemma mem_uniqueNbrs_of_subset {S T : Finset (Fin m)} (hST : S ⊆ T) {j : Fin N}
    (hj : j ∈ uniqueNbrs G T) (hjS : j ∈ S.biUnion G) : j ∈ uniqueNbrs G S := by
  rw [mem_uniqueNbrs] at hj ⊢
  obtain ⟨i, hiS, hji⟩ := Finset.mem_biUnion.mp hjS
  have h1 : (S.filter (fun i => j ∈ G i)).card ≤ 1 :=
    hj ▸ Finset.card_le_card (Finset.filter_subset_filter _ hST)
  have h2 : 0 < (S.filter (fun i => j ∈ G i)).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, hji⟩⟩
  omega

theorem suppClosed_supp {s : ℕ} (hG : IsBdryExpander G s 2) {H : Finset (Fin N)}
    (hH : H.card ≤ s) : SuppClosed G s H (supp G s H) := by
  intro T hST hT hsub
  have hS := supp_containedIn G hG hH
  have hTH : uniqueNbrs G T ⊆ H := by
    intro j hj
    rcases Finset.mem_union.mp (hsub hj) with h | h
    · exact h
    · exact hS.2 (mem_uniqueNbrs_of_subset G hST.subset hj h)
  have hTS : T ⊆ supp G s H := fun k hk =>
    (mem_supp G).mpr ⟨T, hk, hT, hTH⟩
  exact (Finset.not_subset.mp hST.2).elim fun k ⟨hkT, hkS⟩ => hkS (hTS hkT)

theorem SuppClosed.mono {s : ℕ} {K K' : Finset (Fin N)} {S : Finset (Fin m)}
    (h : SuppClosed G s K S) (hK : K' ⊆ K ∪ S.biUnion G) : SuppClosed G s K' S := by
  intro T hST hT hsub
  apply h T hST hT
  intro j hj
  rcases Finset.mem_union.mp (hsub hj) with h1 | h1
  · exact hK h1
  · exact Finset.mem_union_right _ h1

theorem SuppClosed.peel {s : ℕ} {K : Finset (Fin N)} {S T : Finset (Fin m)}
    (h : SuppClosed G s K S) (hST : S ⊂ T) (hT : T.card ≤ s) :
    ∃ p ∈ T, p ∉ S ∧ ∃ j ∈ G p, j ∉ K ∧ j ∉ (T.erase p).biUnion G := by
  obtain ⟨j, hj, hjK⟩ := Finset.not_subset.mp (h T hST hT)
  rw [Finset.mem_union, not_or] at hjK
  obtain ⟨hjK, hjS⟩ := hjK
  rw [mem_uniqueNbrs, Finset.card_eq_one] at hj
  obtain ⟨p, hp⟩ := hj
  have hpmem : p ∈ T.filter (fun i => j ∈ G i) := hp ▸ Finset.mem_singleton_self p
  obtain ⟨hpT, hjp⟩ := Finset.mem_filter.mp hpmem
  refine ⟨p, hpT, ?_, j, hjp, hjK, ?_⟩
  · intro hpS
    exact hjS (Finset.mem_biUnion.mpr ⟨p, hpS, hjp⟩)
  · intro hj'
    obtain ⟨q, hq, hjq⟩ := Finset.mem_biUnion.mp hj'
    obtain ⟨hqp, hqT⟩ := Finset.mem_erase.mp hq
    have : q ∈ T.filter (fun i => j ∈ G i) := Finset.mem_filter.mpr ⟨hqT, hjq⟩
    rw [hp, Finset.mem_singleton] at this
    exact hqp this

lemma uniqueNbrs_singleton (i : Fin m) : uniqueNbrs G {i} = G i := by
  ext j
  rw [mem_uniqueNbrs]
  by_cases hj : j ∈ G i
  · simp [Finset.filter_singleton, hj]
  · simp [Finset.filter_singleton, hj]

theorem mem_supp_self {s : ℕ} (hs : 1 ≤ s) (i : Fin m) {H : Finset (Fin N)}
    (hi : G i ⊆ H) : i ∈ supp G s H :=
  (mem_supp G).mpr ⟨{i}, Finset.mem_singleton_self i,
    by simpa using hs, by rw [uniqueNbrs_singleton]; exact hi⟩

end Q.Helpers
end M36

section M37
namespace Q.Helpers
open PEqualNP.ProofComplexity

open MvPolynomial
open PEqualNP.Expanders

variable {m N : ℕ} (G : BipGraph m N)

def localSat (S : Finset (Fin m)) (α : GEdge G → ZMod 2) : Prop :=
  (∀ e e' : GEdge G, e.1.2 = e'.1.2 → e.1.1 ≠ e'.1.1 → α e * α e' = 0) ∧
  ∀ i ∈ S, ∃ e : GEdge G, e.1.1 = i ∧ α e = 1

noncomputable def locIdeal (S : Finset (Fin m)) :
    Submodule (ZMod 2) (MvPolynomial (GEdge G) (ZMod 2)) :=
  ⨅ (α : GEdge G → ZMod 2) (_ : localSat G S α),
    LinearMap.ker (MvPolynomial.aeval (R := ZMod 2) α).toLinearMap

theorem mem_locIdeal {S : Finset (Fin m)} {f : MvPolynomial (GEdge G) (ZMod 2)} :
    f ∈ locIdeal G S ↔ ∀ α, localSat G S α → eval α f = 0 := by
  simp only [locIdeal, Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
  rfl

def monoHoles (a : GEdge G →₀ ℕ) : Finset (Fin N) := a.support.image (fun e => e.1.2)

def pigeonClause (i : Fin m) : Clause (GEdge G) :=
  Finset.univ.filter (fun l : Literal (GEdge G) => l.1.1.1 = i ∧ l.2 = true)

theorem locIdeal_mono {S S' : Finset (Fin m)} (h : S ⊆ S') : locIdeal G S ≤ locIdeal G S' := by
  intro f hf
  rw [mem_locIdeal] at hf ⊢
  exact fun α hα => hf α ⟨hα.1, fun i hi => hα.2 i (h hi)⟩

theorem X_mul_mem_locIdeal {S : Finset (Fin m)} (v : GEdge G)
    {f : MvPolynomial (GEdge G) (ZMod 2)} (hf : f ∈ locIdeal G S) : X v * f ∈ locIdeal G S := by
  rw [mem_locIdeal] at hf ⊢
  intro α hα
  rw [map_mul, hf α hα, mul_zero]

theorem bool_mem_locIdeal (S : Finset (Fin m)) (v : GEdge G) :
    X v * X v + X v ∈ locIdeal G S := by
  rw [mem_locIdeal]
  intro α _
  have h : ∀ x : ZMod 2, x * x + x = 0 := by decide
  simpa using h (α v)

theorem hole_mem_locIdeal (S : Finset (Fin m)) {e e' : GEdge G}
    (h1 : e.1.2 = e'.1.2) (h2 : e.1.1 ≠ e'.1.1) : X e * X e' ∈ locIdeal G S := by
  rw [mem_locIdeal]
  intro α hα
  simpa using hα.1 e e' h1 h2

theorem pigeon_mem_locIdeal {S : Finset (Fin m)} {i : Fin m} (hi : i ∈ S) :
    clausePoly (pigeonClause G i) ∈ locIdeal G S := by
  rw [mem_locIdeal]
  intro α hα
  obtain ⟨e, he, hαe⟩ := hα.2 i hi
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [clausePoly, map_prod]
  refine Finset.prod_eq_zero (i := ((e, true) : Literal (GEdge G))) ?_ ?_
  · simp [pigeonClause, he]
  · simp [hαe, h2]

theorem one_not_mem_locIdeal_empty : (1 : MvPolynomial (GEdge G) (ZMod 2)) ∉ locIdeal G ∅ := by
  rw [mem_locIdeal]
  intro h
  have h0 := h (fun _ => 0) ⟨fun _ _ _ _ => mul_zero _, fun i hi => absurd hi (by simp)⟩
  rw [map_one] at h0
  exact one_ne_zero h0

theorem card_monoHoles_le (a : GEdge G →₀ ℕ) : (monoHoles G a).card ≤ a.degree := by
  refine Finset.card_image_le.trans ?_
  rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun v hv => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)

theorem localSat_clausePoly_pigeonClause (i : Fin m) :
    clausePoly (pigeonClause G i)
      = ∏ l ∈ pigeonClause G i, (1 + X l.1 : MvPolynomial (GEdge G) (ZMod 2)) := by
  rw [clausePoly]
  refine Finset.prod_congr rfl fun l hl => ?_
  have hl2 : l.2 = true := (Finset.mem_filter.mp hl).2.2
  simp only [hl2, ite_true]

theorem localSat_card_pigeonClause (i : Fin m) : (pigeonClause G i).card = (G i).card := by
  refine Finset.card_bij (fun l _ => l.1.1.2) ?_ ?_ ?_
  · intro l hl
    have h := (Finset.mem_filter.mp hl).2.1
    have := l.1.2
    rwa [h] at this
  · rintro ⟨⟨⟨p, j⟩, hpj⟩, b⟩ hl ⟨⟨⟨p', j'⟩, hpj'⟩, b'⟩ hl' hjj
    have h := (Finset.mem_filter.mp hl).2
    have h' := (Finset.mem_filter.mp hl').2
    simp only at h h' hjj
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := h'
    subst hjj
    rfl
  · intro j hj
    exact ⟨((⟨(i, j), hj⟩ : GEdge G), true), by simp [pigeonClause], rfl⟩

theorem totalDegree_pigeonClause (i : Fin m) :
    (clausePoly (pigeonClause G i)).totalDegree = (G i).card := by
  classical
  have hdeg : ∀ v : GEdge G, (1 + X v : MvPolynomial (GEdge G) (ZMod 2)).totalDegree = 1 := by
    intro v
    rw [totalDegree_add_eq_right_of_totalDegree_lt
      (by rw [totalDegree_one, totalDegree_X]; exact Nat.zero_lt_one), totalDegree_X]
  have hne : ∀ v : GEdge G, (1 + X v : MvPolynomial (GEdge G) (ZMod 2)) ≠ 0 := by
    intro v h0
    have := hdeg v
    rw [h0, totalDegree_zero] at this
    exact Nat.zero_ne_one this
  rw [localSat_clausePoly_pigeonClause, ← localSat_card_pigeonClause]
  generalize pigeonClause G i = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      totalDegree_mul_of_isDomain (hne _) (Finset.prod_ne_zero_iff.mpr fun l _ => hne _),
      ih, hdeg, add_comm]

theorem monoHoles_pigeonClause (i : Fin m) :
    ∀ a ∈ (clausePoly (pigeonClause G i)).support, monoHoles G a ⊆ G i := by
  classical
  intro a ha j hj
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
  have hv : e ∈ (clausePoly (pigeonClause G i)).vars :=
    (mem_vars_iff_mem_support e).mpr ⟨a, ha, he⟩
  rw [localSat_clausePoly_pigeonClause] at hv
  obtain ⟨l, hl, hel⟩ := Finset.mem_biUnion.mp (vars_prod _ hv)
  have hel' := vars_add_subset _ _ hel
  rw [vars_one, vars_X, Finset.empty_union, Finset.mem_singleton] at hel'
  have h := (Finset.mem_filter.mp hl).2.1
  subst hel'
  have := l.1.2
  rwa [h] at this

theorem cnfSystem_graphPHP_cases {f : MvPolynomial (GEdge G) (ZMod 2)}
    (hf : f ∈ cnfSystem (graphPHP G)) :
    (∃ v, f = X v * X v + X v) ∨ (∃ i, f = clausePoly (pigeonClause G i)) ∨
    ∃ e e' : GEdge G, e.1.2 = e'.1.2 ∧ e.1.1 ≠ e'.1.1 ∧ f = X e * X e' := by
  rcases hf with ⟨v, rfl⟩ | ⟨C, hC, rfl⟩
  · exact Or.inl ⟨v, rfl⟩
  · rcases hC with ⟨i, rfl⟩ | ⟨e, e', h1, h2, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · refine Or.inr (Or.inr ⟨e, e', h1, h2, ?_⟩)
      have hne : ((e, false) : Literal (GEdge G)) ≠ (e', false) := by
        intro h
        exact h2 (by rw [(Prod.mk.inj h).1])
      rw [clausePoly, Finset.prod_pair hne]
      simp

end Q.Helpers
end M37

section M38
namespace Q.Helpers
open PEqualNP.ProofComplexity

open MvPolynomial
open PEqualNP.Expanders

variable {m N : ℕ} (G : BipGraph m N)

theorem localNF_eval_bind₁ {σ : Type} (α : σ → ZMod 2) (φ : σ → MvPolynomial σ (ZMod 2))
    (f : MvPolynomial σ (ZMod 2)) :
    eval α (bind₁ φ f) = eval (fun e => eval α (φ e)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p e hp => rw [map_mul, map_mul, map_mul, hp, bind₁_X_right, eval_X]

theorem localNF_map_eq_sum (L : MvPolynomial (GEdge G) (ZMod 2) →ₐ[ZMod 2]
    MvPolynomial (GEdge G) (ZMod 2)) (w : MvPolynomial (GEdge G) (ZMod 2)) :
    L w = ∑ c ∈ w.support, L (monomial c (w.coeff c)) := by
  conv_lhs => rw [← support_sum_monomial_coeff w]
  rw [map_sum]

noncomputable def localNF_zeroOut (K : Finset (Fin N)) (e : GEdge G) :
    MvPolynomial (GEdge G) (ZMod 2) :=
  if e.1.2 ∈ K then X e else 0

theorem localNF_zeroOut_monomial (K : Finset (Fin N)) (b : GEdge G →₀ ℕ) (c : ZMod 2) :
    bind₁ (localNF_zeroOut G K) (monomial b c)
      = if monoHoles G b ⊆ K then monomial b c else 0 := by
  rw [bind₁_monomial]
  split_ifs with h
  · have hprod : ∏ e ∈ b.support, localNF_zeroOut G K e ^ b e
        = ∏ e ∈ b.support, (X e : MvPolynomial (GEdge G) (ZMod 2)) ^ b e := by
      refine Finset.prod_congr rfl fun e he => ?_
      rw [localNF_zeroOut, ite_eq_left (h (Finset.mem_image_of_mem _ he))]
    rw [hprod, monomial_eq]
    rfl
  · obtain ⟨x, hx, hxK⟩ := Finset.not_subset.mp h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.prod_eq_zero he, mul_zero]
    rw [localNF_zeroOut, ite_eq_right hxK, zero_pow (Finsupp.mem_support_iff.mp he)]

theorem localNF_zeroOut_mem {S : Finset (Fin m)} {K : Finset (Fin N)} (hK : S.biUnion G ⊆ K)
    {f : MvPolynomial (GEdge G) (ZMod 2)} (hf : f ∈ locIdeal G S) :
    bind₁ (localNF_zeroOut G K) f ∈ locIdeal G S := by
  rw [mem_locIdeal] at hf ⊢
  intro α hα
  rw [localNF_eval_bind₁]
  refine hf _ ⟨?_, ?_⟩
  · intro e e' h1 h2
    show eval α (localNF_zeroOut G K e) * eval α (localNF_zeroOut G K e') = 0
    by_cases h : e.1.2 ∈ K
    · by_cases h' : e'.1.2 ∈ K
      · rw [localNF_zeroOut, localNF_zeroOut, ite_eq_left h, ite_eq_left h', eval_X, eval_X]
        exact hα.1 e e' h1 h2
      · rw [localNF_zeroOut, localNF_zeroOut, ite_eq_right h', map_zero, mul_zero]
    · rw [localNF_zeroOut, ite_eq_right h, map_zero, zero_mul]
  · intro i hi
    obtain ⟨e, he, h1⟩ := hα.2 i hi
    have hmem : e.1.2 ∈ K := by
      refine hK (Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩)
      rw [← he]
      exact e.2
    refine ⟨e, he, ?_⟩
    show eval α (localNF_zeroOut G K e) = 1
    rw [localNF_zeroOut, ite_eq_left hmem, eval_X, h1]

theorem localNF_zeroOut_eq (K : Finset (Fin N)) (r : MvPolynomial (GEdge G) (ZMod 2)) :
    bind₁ (localNF_zeroOut G K) r
      = ∑ b ∈ r.support.filter (fun b => monoHoles G b ⊆ K), monomial b (r.coeff b) := by
  rw [localNF_map_eq_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun b _ => localNF_zeroOut_monomial G K b _

theorem localNF_support_sum_filter (K : Finset (Fin N)) (r : MvPolynomial (GEdge G) (ZMod 2)) :
    (∑ b ∈ r.support.filter (fun b => monoHoles G b ⊆ K),
        monomial b (r.coeff b)).support
      ⊆ r.support.filter (fun b => monoHoles G b ⊆ K) := by
  intro b hb
  obtain ⟨c, hc, hbc⟩ := Finset.mem_biUnion.mp (support_sum hb)
  have hbc' := Finset.mem_singleton.mp (support_monomial_subset hbc)
  rw [hbc']
  exact hc

theorem nf_locIdeal_holes (S : Finset (Fin m)) (a : GEdge G →₀ ℕ) :
    ∀ b ∈ (nf (locIdeal G S) (monomial a 1)).support,
      monoHoles G b ⊆ monoHoles G a ∪ S.biUnion G := by
  have hsub := localNF_support_sum_filter G (monoHoles G a ∪ S.biUnion G)
    (nf (locIdeal G S) (monomial a 1))
  have heq : nf (locIdeal G S) (monomial a 1)
      = ∑ b ∈ (nf (locIdeal G S) (monomial a 1)).support.filter
          (fun b => monoHoles G b ⊆ monoHoles G a ∪ S.biUnion G),
          monomial b ((nf (locIdeal G S) (monomial a 1)).coeff b) := by
    refine nf_unique (locIdeal G S) ?_ ?_
    · intro b hb
      exact nf_support_isStd (locIdeal G S) (monomial a 1) b (Finset.mem_filter.mp (hsub hb)).1
    · have h := localNF_zeroOut_mem G (S := S) (K := monoHoles G a ∪ S.biUnion G)
        Finset.subset_union_right (nf_sub_mem (locIdeal G S) (monomial a 1))
      rw [map_sub, localNF_zeroOut_monomial, ite_eq_left Finset.subset_union_left,
        localNF_zeroOut_eq] at h
      exact h
  intro b hb
  have hb' : b ∈ (∑ b ∈ (nf (locIdeal G S) (monomial a 1)).support.filter
      (fun b => monoHoles G b ⊆ monoHoles G a ∪ S.biUnion G),
      monomial b ((nf (locIdeal G S) (monomial a 1)).coeff b)).support := by
    rw [← heq]
    exact hb
  exact (Finset.mem_filter.mp (hsub hb')).2

noncomputable def localNF_override (p : Fin m) (j : Fin N) (e : GEdge G) :
    MvPolynomial (GEdge G) (ZMod 2) :=
  if e.1.2 = j then (if e.1.1 = p then 1 else 0) else X e

noncomputable def localNF_drop (j : Fin N) (c : GEdge G →₀ ℕ) : GEdge G →₀ ℕ :=
  c.filter (fun e => e.1.2 ≠ j)

theorem localNF_override_monomial_of_notMem (p : Fin m) {j : Fin N} {b : GEdge G →₀ ℕ}
    (hb : j ∉ monoHoles G b) (c : ZMod 2) :
    bind₁ (localNF_override G p j) (monomial b c) = monomial b c := by
  rw [bind₁_monomial]
  have hprod : ∏ e ∈ b.support, localNF_override G p j e ^ b e
      = ∏ e ∈ b.support, (X e : MvPolynomial (GEdge G) (ZMod 2)) ^ b e := by
    refine Finset.prod_congr rfl fun e he => ?_
    have hne : e.1.2 ≠ j := fun h => hb (h ▸ Finset.mem_image_of_mem _ he)
    rw [localNF_override, ite_eq_right hne]
  rw [hprod, monomial_eq]
  rfl

theorem localNF_override_mem {S : Finset (Fin m)} {p : Fin m} {j : Fin N} (hj : j ∈ G p)
    (hjS : j ∉ S.biUnion G) {f : MvPolynomial (GEdge G) (ZMod 2)}
    (hf : f ∈ locIdeal G (insert p S)) :
    bind₁ (localNF_override G p j) f ∈ locIdeal G S := by
  rw [mem_locIdeal] at hf ⊢
  intro α hα
  rw [localNF_eval_bind₁]
  refine hf _ ⟨?_, ?_⟩
  · intro e e' h1 h2
    show eval α (localNF_override G p j e) * eval α (localNF_override G p j e') = 0
    by_cases h : e.1.2 = j
    · have h' : e'.1.2 = j := h1 ▸ h
      by_cases hp : e.1.1 = p
      · have hp' : ¬ e'.1.1 = p := fun h3 => h2 (hp.trans h3.symm)
        rw [localNF_override, localNF_override, ite_eq_left h', ite_eq_right hp', map_zero,
          mul_zero]
      · rw [localNF_override, ite_eq_left h, ite_eq_right hp, map_zero, zero_mul]
    · have h' : ¬ e'.1.2 = j := fun h3 => h (h1.trans h3)
      rw [localNF_override, localNF_override, ite_eq_right h, ite_eq_right h', eval_X, eval_X]
      exact hα.1 e e' h1 h2
  · intro i hi
    rcases Finset.mem_insert.mp hi with h | h
    · refine ⟨⟨(p, j), hj⟩, h.symm, ?_⟩
      show eval α (localNF_override G p j ⟨(p, j), hj⟩) = 1
      rw [localNF_override, ite_eq_left rfl, ite_eq_left rfl, map_one]
    · obtain ⟨e, he, h1⟩ := hα.2 i h
      have hne : ¬ e.1.2 = j := by
        intro h3
        refine hjS (Finset.mem_biUnion.mpr ⟨i, h, ?_⟩)
        rw [← he, ← h3]
        exact e.2
      refine ⟨e, he, ?_⟩
      show eval α (localNF_override G p j e) = 1
      rw [localNF_override, ite_eq_right hne, eval_X, h1]

theorem localNF_override_monomial_one (p : Fin m) (j : Fin N) (c : GEdge G →₀ ℕ) :
    bind₁ (localNF_override G p j) (monomial c 1) = 0 ∨
      bind₁ (localNF_override G p j) (monomial c 1) = monomial (localNF_drop G j c) 1 := by
  rw [bind₁_monomial, C_1, one_mul]
  by_cases hz : ∃ e ∈ c.support, e.1.2 = j ∧ ¬ e.1.1 = p
  · obtain ⟨e, he, h1, h2⟩ := hz
    left
    refine Finset.prod_eq_zero he ?_
    rw [localNF_override, ite_eq_left h1, ite_eq_right h2, zero_pow (Finsupp.mem_support_iff.mp he)]
  · right
    have hz' : ∀ e ∈ c.support, e.1.2 = j → e.1.1 = p := fun e he h =>
      by_contra fun h2 => hz ⟨e, he, h, h2⟩
    rw [monomial_eq, C_1, one_mul, Finsupp.prod, localNF_drop, Finsupp.support_filter,
      Finset.prod_filter]
    refine Finset.prod_congr rfl fun e he => ?_
    by_cases h : e.1.2 = j
    · rw [ite_eq_right (not_not.mpr h), localNF_override, ite_eq_left h,
        ite_eq_left (hz' e he h), one_pow]
    · rw [ite_eq_left h, Finsupp.filter_apply_pos (p := fun e : GEdge G => e.1.2 ≠ j) (f := c) h,
        localNF_override, ite_eq_right h]

theorem localNF_drop_eq_or_degree_lt (j : Fin N) (c : GEdge G →₀ ℕ) :
    localNF_drop G j c = c ∨ (localNF_drop G j c).degree < c.degree := by
  have hsplit : localNF_drop G j c + c.filter (fun e => ¬ e.1.2 ≠ j) = c :=
    Finsupp.filter_add_filter_not c _
  by_cases h0 : c.filter (fun e => ¬ e.1.2 ≠ j) = 0
  · left
    rw [h0, add_zero] at hsplit
    exact hsplit
  · right
    have hdeg : (localNF_drop G j c).degree + (c.filter (fun e => ¬ e.1.2 ≠ j)).degree
        = c.degree := by
      rw [← map_add, hsplit]
    have hpos : 0 < (c.filter (fun e => ¬ e.1.2 ≠ j)).degree :=
      Nat.pos_of_ne_zero fun h => h0 ((Finsupp.degree_eq_zero_iff _).mp h)
    omega

theorem localNF_override_mem_restrictSupport (p : Fin m) (j : Fin N) {b : GEdge G →₀ ℕ}
    {w : MvPolynomial (GEdge G) (ZMod 2)}
    (hw : w ∈ restrictSupport (ZMod 2) {d : GEdge G →₀ ℕ | MonoLt d b}) :
    bind₁ (localNF_override G p j) w
      ∈ restrictSupport (ZMod 2) {d : GEdge G →₀ ℕ | MonoLt d b} := by
  rw [localNF_map_eq_sum]
  refine Submodule.sum_mem _ fun c hc => ?_
  have hcb : MonoLt c b :=
    (show (↑w.support : Set (GEdge G →₀ ℕ)) ⊆ {d | MonoLt d b} from hw) (Finset.mem_coe.mpr hc)
  have hsm : monomial c (w.coeff c)
      = w.coeff c • (monomial c 1 : MvPolynomial (GEdge G) (ZMod 2)) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hsm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  rcases localNF_override_monomial_one G p j c with h | h
  · rw [h]
    exact Submodule.zero_mem _
  · rw [h]
    refine (show (↑(monomial (localNF_drop G j c) (1 : ZMod 2)).support : Set (GEdge G →₀ ℕ))
      ⊆ {d | MonoLt d b} from ?_)
    intro d hd
    have hd' : d = localNF_drop G j c :=
      Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hd))
    rw [hd']
    show MonoLt (localNF_drop G j c) b
    rcases localNF_drop_eq_or_degree_lt G j c with h' | h'
    · rw [h']
      exact hcb
    · exact monoLt_of_degree_lt (lt_of_lt_of_le h' (degree_le_of_monoLt hcb))

theorem nf_locIdeal_insert {S : Finset (Fin m)} {p : Fin m} {j : Fin N}
    (hp : p ∉ S) (hj : j ∈ G p) (hjS : j ∉ S.biUnion G) {a : GEdge G →₀ ℕ}
    (ha : j ∉ monoHoles G a) :
    nf (locIdeal G (insert p S)) (monomial a 1) = nf (locIdeal G S) (monomial a 1) := by
  have _ := hp
  refine nf_unique (locIdeal G (insert p S)) ?_ ?_
  · intro b hb hmem
    have hstd := nf_support_isStd (locIdeal G S) (monomial a 1) b hb
    refine hstd ?_
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hmem
    have hbj : j ∉ monoHoles G b := by
      intro h
      rcases Finset.mem_union.mp (nf_locIdeal_holes G S a b hb h) with h' | h'
      · exact ha h'
      · exact hjS h'
    have himg := congrArg (bind₁ (localNF_override G p j)) huw
    rw [map_add, localNF_override_monomial_of_notMem G p hbj] at himg
    rw [← himg]
    exact Submodule.add_mem_sup (localNF_override_mem G hj hjS hu)
      (localNF_override_mem_restrictSupport G p j hw)
  · exact locIdeal_mono G (Finset.subset_insert p S)
      (nf_sub_mem (locIdeal G S) (monomial a 1))

theorem nf_locIdeal_ext {s : ℕ} {K : Finset (Fin N)} {S T : Finset (Fin m)}
    (hcl : SuppClosed G s K S) (hST : S ⊆ T) (hT : T.card ≤ s)
    {a : GEdge G →₀ ℕ} (ha : monoHoles G a ⊆ K) :
    nf (locIdeal G T) (monomial a 1) = nf (locIdeal G S) (monomial a 1) := by
  have key : ∀ n : ℕ, ∀ T : Finset (Fin m), S ⊆ T → T.card ≤ s → T.card = n →
      nf (locIdeal G T) (monomial a 1) = nf (locIdeal G S) (monomial a 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T hST hT hn
      by_cases hTS : T = S
      · rw [hTS]
      · have hlt : S ⊂ T := hST.ssubset_of_ne (Ne.symm hTS)
        obtain ⟨p, hpT, hpS, j, hj, hjK, hjT⟩ := SuppClosed.peel (G := G) hcl hlt hT
        have h1 := nf_locIdeal_insert G (S := T.erase p) (p := p) (j := j) (by simp) hj hjT
          (a := a) (fun h => hjK (ha h))
        rw [Finset.insert_erase hpT] at h1
        rw [h1]
        refine ih (T.erase p).card ?_ (T.erase p) ?_ ?_ rfl
        · rw [← hn]
          exact Finset.card_erase_lt_of_mem hpT
        · exact Finset.subset_erase.mpr ⟨hST, hpS⟩
        · exact (Finset.card_erase_le).trans hT
  exact key T.card T hST hT rfl

end Q.Helpers
end M38

section M39
namespace Q.Helpers
open PEqualNP.ProofComplexity

open MvPolynomial
open PEqualNP.Expanders

variable {m N : ℕ} (G : BipGraph m N)

noncomputable def pseudoR (s : ℕ) :
    MvPolynomial (GEdge G) (ZMod 2) →ₗ[ZMod 2] MvPolynomial (GEdge G) (ZMod 2) :=
  (basisMonomials (GEdge G) (ZMod 2)).constr (ZMod 2)
    (fun a => nf (locIdeal G (supp G s (monoHoles G a))) (monomial a 1))

theorem pseudoR_monomial (s : ℕ) (a : GEdge G →₀ ℕ) :
    pseudoR G s (monomial a 1) = nf (locIdeal G (supp G s (monoHoles G a))) (monomial a 1) := by
  have h := Module.Basis.constr_basis (basisMonomials (GEdge G) (ZMod 2)) (ZMod 2)
    (fun a => nf (locIdeal G (supp G s (monoHoles G a))) (monomial a 1)) a
  simpa only [pseudoR, coe_basisMonomials] using h

theorem monoHoles_add_single (a : GEdge G →₀ ℕ) (v : GEdge G) :
    monoHoles G (a + Finsupp.single v 1) = insert v.1.2 (monoHoles G a) := by
  unfold monoHoles
  rw [support_add_single_one, Finset.image_insert]

theorem monoHoles_subset_of_vars {f : MvPolynomial (GEdge G) (ZMod 2)} {K : Finset (Fin N)}
    (h : ∀ e ∈ f.vars, e.1.2 ∈ K) : ∀ a ∈ f.support, monoHoles G a ⊆ K := by
  classical
  intro a ha j hj
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
  exact h e ((mem_vars_iff_mem_support e).mpr ⟨a, ha, he⟩)

theorem pseudoR_monomial_eq_nf {s D : ℕ} (hG : IsBdryExpander G s 2) (hD : D ≤ s)
    {K : Finset (Fin N)} (hK : K.card ≤ D) {a : GEdge G →₀ ℕ} (ha : a.degree ≤ D)
    (haK : monoHoles G a ⊆ K ∪ (supp G s K).biUnion G) :
    pseudoR G s (monomial a 1) = nf (locIdeal G (supp G s K)) (monomial a 1) := by
  rw [pseudoR_monomial]
  have h3 := card_monoHoles_le G a
  have hH : (monoHoles G a).card ≤ s := h3.trans (ha.trans hD)
  have hKs : K.card ≤ s := hK.trans hD
  have h1 := two_mul_card_supp_le G hG hH
  have h2 := two_mul_card_supp_le G hG hKs
  have hT : (supp G s (monoHoles G a) ∪ supp G s K).card ≤ s := by
    have := Finset.card_union_le (supp G s (monoHoles G a)) (supp G s K)
    omega
  have e1 := nf_locIdeal_ext G (suppClosed_supp G hG hH) Finset.subset_union_left hT
    (subset_refl (monoHoles G a))
  have e2 := nf_locIdeal_ext G (SuppClosed.mono G (suppClosed_supp G hG hKs) haK)
    Finset.subset_union_right hT (subset_refl (monoHoles G a))
  exact e1.symm.trans e2

theorem pseudoR_eq_nf {s D : ℕ} (hG : IsBdryExpander G s 2) (hD : D ≤ s)
    {K : Finset (Fin N)} (hK : K.card ≤ D) {f : MvPolynomial (GEdge G) (ZMod 2)}
    (hf : f.totalDegree ≤ D)
    (hfK : ∀ a ∈ f.support, monoHoles G a ⊆ K ∪ (supp G s K).biUnion G) :
    pseudoR G s f = nf (locIdeal G (supp G s K)) f := by
  have hf' : f = ∑ a ∈ f.support, f.coeff a • monomial a (1 : ZMod 2) := by
    conv_lhs => rw [f.as_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  have e : ∀ L : MvPolynomial (GEdge G) (ZMod 2) →ₗ[ZMod 2] MvPolynomial (GEdge G) (ZMod 2),
      L f = ∑ a ∈ f.support, f.coeff a • L (monomial a 1) := by
    intro L
    conv_lhs => rw [hf']
    simp only [map_sum, map_smul]
  rw [e (pseudoR G s), e (nf (locIdeal G (supp G s K)))]
  exact Finset.sum_congr rfl fun a ha => by
    rw [pseudoR_monomial_eq_nf G hG hD hK ((le_totalDegree ha).trans hf) (hfK a ha)]

theorem pseudoR_mul {s D : ℕ} (hG : IsBdryExpander G s 2) (hD : D ≤ s)
    (v : GEdge G) (a : GEdge G →₀ ℕ) (ha : a.degree + 1 ≤ D) :
    pseudoR G s (X v * monomial a 1) = pseudoR G s (X v * pseudoR G s (monomial a 1)) := by
  have hdeg : (a + Finsupp.single v 1).degree = a.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  have hK0 : (monoHoles G (a + Finsupp.single v 1)).card ≤ D :=
    (card_monoHoles_le G _).trans (by omega)
  have hmono : X v * monomial a (1 : ZMod 2) = monomial (a + Finsupp.single v 1) 1 := by
    rw [mul_comm, monomial_one_mul_X]
  have haK0 : monoHoles G a ⊆ monoHoles G (a + Finsupp.single v 1) := by
    rw [monoHoles_add_single]
    exact Finset.subset_insert _ _
  have e1 : pseudoR G s (monomial a 1)
      = nf (locIdeal G (supp G s (monoHoles G (a + Finsupp.single v 1)))) (monomial a 1) :=
    pseudoR_monomial_eq_nf G hG hD hK0 (by omega) (haK0.trans Finset.subset_union_left)
  have e2 : pseudoR G s (X v * monomial a 1)
      = nf (locIdeal G (supp G s (monoHoles G (a + Finsupp.single v 1))))
          (X v * monomial a 1) := by
    rw [hmono]
    exact pseudoR_monomial_eq_nf G hG hD hK0 (by omega) Finset.subset_union_left
  have hq : (nf (locIdeal G (supp G s (monoHoles G (a + Finsupp.single v 1))))
      (monomial a 1)).totalDegree ≤ a.degree :=
    (totalDegree_nf_le _ _).trans (totalDegree_monomial_one a).le
  have e3 : pseudoR G s (X v * nf (locIdeal G (supp G s (monoHoles G (a + Finsupp.single v 1))))
        (monomial a 1))
      = nf (locIdeal G (supp G s (monoHoles G (a + Finsupp.single v 1))))
          (X v * nf (locIdeal G (supp G s (monoHoles G (a + Finsupp.single v 1))))
            (monomial a 1)) := by
    refine pseudoR_eq_nf G hG hD hK0 ?_ ?_
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      omega
    · intro b hb
      rw [mul_comm, support_mul_X] at hb
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hb
      have hc' := nf_locIdeal_holes G _ a c hc
      rw [addRightEmbedding_apply, monoHoles_add_single]
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · refine Finset.mem_union_left _ ?_
        rw [monoHoles_add_single]
        exact Finset.mem_insert_self _ _
      · rcases Finset.mem_union.mp (hc' hj) with h | h
        · exact Finset.mem_union_left _ (haK0 h)
        · exact Finset.mem_union_right _ h
  rw [e1, e2, e3]
  have hmem : X v * monomial a 1
      - X v * nf (locIdeal G (supp G s (monoHoles G (a + Finsupp.single v 1)))) (monomial a 1)
      ∈ locIdeal G (supp G s (monoHoles G (a + Finsupp.single v 1))) := by
    rw [← mul_sub]
    exact X_mul_mem_locIdeal G v (nf_sub_mem _ _)
  have h0 := (nf_eq_zero_iff _ _).mpr hmem
  rw [map_sub, sub_eq_zero] at h0
  exact h0

theorem pseudoR_eq_zero_of_mem {s : ℕ} (hG : IsBdryExpander G s 2)
    {K : Finset (Fin N)} (hK : K.card ≤ s) {f : MvPolynomial (GEdge G) (ZMod 2)}
    (hf : f.totalDegree ≤ s) (hfK : ∀ a ∈ f.support, monoHoles G a ⊆ K)
    (hmem : f ∈ locIdeal G (supp G s K)) : pseudoR G s f = 0 := by
  rw [pseudoR_eq_nf G hG le_rfl hK hf (fun a ha => (hfK a ha).trans Finset.subset_union_left)]
  exact (nf_eq_zero_iff _ _).mpr hmem

theorem pseudoR_axiom {s D : ℕ} (hG : IsBdryExpander G s 2) (hs : 1 ≤ s) (hD : D ≤ s)
    {f : MvPolynomial (GEdge G) (ZMod 2)} (hf : f ∈ cnfSystem (graphPHP G))
    (hdeg : f.totalDegree ≤ D) : pseudoR G s f = 0 := by
  rcases cnfSystem_graphPHP_cases G hf with ⟨v, rfl⟩ | ⟨i, rfl⟩ | ⟨e, e', h1, h2, rfl⟩
  · refine pseudoR_eq_zero_of_mem G hG (K := {v.1.2}) (by simpa using hs) (hdeg.trans hD)
      (monoHoles_subset_of_vars G ?_) (bool_mem_locIdeal G _ v)
    intro u hu
    rcases Finset.mem_union.mp (vars_add_subset _ _ hu) with h | h
    · rcases Finset.mem_union.mp (vars_mul _ _ h) with h | h <;>
      · rw [vars_X, Finset.mem_singleton] at h
        rw [h]
        exact Finset.mem_singleton_self _
    · rw [vars_X, Finset.mem_singleton] at h
      rw [h]
      exact Finset.mem_singleton_self _
  · refine pseudoR_eq_zero_of_mem G hG (K := G i) ?_ (hdeg.trans hD)
      (monoHoles_pigeonClause G i)
      (pigeon_mem_locIdeal G (mem_supp_self G hs i (subset_refl _)))
    rw [← totalDegree_pigeonClause G i]
    exact hdeg.trans hD
  · refine pseudoR_eq_zero_of_mem G hG (K := {e.1.2}) (by simpa using hs) (hdeg.trans hD)
      (monoHoles_subset_of_vars G ?_) (hole_mem_locIdeal G _ h1 h2)
    intro u hu
    rcases Finset.mem_union.mp (vars_mul _ _ hu) with h | h
    · rw [vars_X, Finset.mem_singleton] at h
      rw [h]
      exact Finset.mem_singleton_self _
    · rw [vars_X, Finset.mem_singleton] at h
      rw [h, ← h1]
      exact Finset.mem_singleton_self _

theorem pseudoR_one {s : ℕ} (hG : IsBdryExpander G s 2) : pseudoR G s 1 ≠ 0 := by
  have hm : monoHoles G (0 : GEdge G →₀ ℕ) = ∅ := by
    unfold monoHoles
    rw [Finsupp.support_zero, Finset.image_empty]
  have h0 : supp G s (monoHoles G (0 : GEdge G →₀ ℕ)) = ∅ := by
    rw [hm]
    have h := two_mul_card_supp_le G hG (H := ∅) (Nat.zero_le s)
    rw [Finset.card_empty] at h
    exact Finset.card_eq_zero.mp (by omega)
  have h1 : pseudoR G s 1 = nf (locIdeal G ∅) 1 := by
    have h := pseudoR_monomial G s 0
    rw [h0] at h
    exact h
  rw [h1]
  exact fun h => one_not_mem_locIdeal_empty G ((nf_eq_zero_iff _ _).mp h)

theorem graphPHP_no_pc_refutation {s D : ℕ} (hG : IsBdryExpander G s 2) (hs : 1 ≤ s)
    (hD : D ≤ s) : ¬ PCRefutable (cnfSystem (graphPHP G)) D :=
  not_pcRefutable_of_pseudoReduction (pseudoR G s)
    (fun _ hf hdeg => pseudoR_axiom G hG hs hD hf hdeg)
    (fun v a ha => pseudoR_mul G hG hD v a ha)
    (pseudoR_one G hG)

end Q.Helpers
end M39

section M40
namespace Q
open PEqualNP.ProofComplexity

theorem L046 : ∀ (m N : ℕ) (G : PEqualNP.Expanders.BipGraph m N) (s D : ℕ), PEqualNP.Expanders.IsBdryExpander G s 2 → 2 * (D + 1) ≤ s → ¬ PEqualNP.ProofComplexity.PCRefutable (PEqualNP.ProofComplexity.cnfSystem (PEqualNP.Expanders.graphPHP G)) D :=
  fun _ _ G _ _ hG hs => Helpers.graphPHP_no_pc_refutation G hG (by omega) (by omega)

end Q
end M40

section M41
namespace Q
open PEqualNP.ProofComplexity

theorem L048 : ∀ p : Polynomial ℕ, ∃ (n : ℕ) (F : Finset (PEqualNP.ProofComplexity.Clause (Fin n))), (∀ C ∈ F, C.card ≤ 3) ∧ ¬ PEqualNP.ProofComplexity.Satisfiable (↑F : Set (PEqualNP.ProofComplexity.Clause (Fin n))) ∧ ∀ π : List (PEqualNP.ProofComplexity.LinClause (Fin n)), PEqualNP.ProofComplexity.IsLinRefutation (↑F : Set (PEqualNP.ProofComplexity.Clause (Fin n))) π → p.eval n < π.length :=
  ThreeCnfFamily.three_cnf_hard L046

end Q
end M41

section M42
namespace QS.Helpers.RUP
open PEqualNP.Search

open PEqualNP.ProofComplexity PEqualNP.Search

variable {V : Type}

theorem negLit_negLit (l : Literal V) : negLit (negLit l) = l := by
  rcases l with ⟨v, b⟩
  simp [negLit]

theorem negLit_inj {l m : Literal V} (h : negLit l = negLit m) : l = m := by
  rw [← negLit_negLit l, h, negLit_negLit]

inductive UPChain (Γ : Set (Clause V)) (A : Set (Literal V)) : List (Literal V) → Prop
  | nil : UPChain Γ A []
  | cons {L : List (Literal V)} {l : Literal V} {D : Clause V} :
      UPChain Γ A L → l ∉ L → D ∈ Γ → l ∈ D →
      (∀ l' ∈ D, l' ≠ l → negLit l' ∈ A ∨ negLit l' ∈ L) → UPChain Γ A (l :: L)

theorem UPChain.nodup {Γ : Set (Clause V)} {A : Set (Literal V)} {L : List (Literal V)}
    (h : UPChain Γ A L) : L.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons _ hl _ _ _ ih => exact List.nodup_cons.mpr ⟨hl, ih⟩

theorem UPChain.length_le [Fintype V] {Γ : Set (Clause V)} {A : Set (Literal V)}
    {L : List (Literal V)} (h : UPChain Γ A L) : L.length ≤ 2 * Fintype.card V := by
  have := h.nodup.length_le_card
  simpa [Fintype.card_prod, Fintype.card_bool, mul_comm] using this

theorem extend_finset [DecidableEq V] {Γ : Set (Clause V)} {A : Set (Literal V)}
    (T : Finset (Literal V))
    (h : ∀ m ∈ T, ∀ L, UPChain Γ A L →
      ∃ L', UPChain Γ A L' ∧ L ⊆ L' ∧ (negLit m ∈ A ∨ negLit m ∈ L')) :
    ∀ L, UPChain Γ A L →
      ∃ L', UPChain Γ A L' ∧ L ⊆ L' ∧ ∀ m ∈ T, negLit m ∈ A ∨ negLit m ∈ L' := by
  induction T using Finset.induction_on with
  | empty => intro L hL; exact ⟨L, hL, List.Subset.refl _, by simp⟩
  | insert a T _ ih =>
    intro L hL
    obtain ⟨L1, hL1, hs1, h1⟩ :=
      ih (fun m hm => h m (Finset.mem_insert_of_mem hm)) L hL
    obtain ⟨L2, hL2, hs2, h2⟩ := h a (Finset.mem_insert_self a T) L1 hL1
    refine ⟨L2, hL2, List.Subset.trans hs1 hs2, ?_⟩
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact h2
    · exact (h1 m hm).imp id (fun x => hs2 x)

theorem extend_of_forces [DecidableEq V] {Γ : Set (Clause V)} {A : Set (Literal V)}
    {l : Literal V} (h : UPForces Γ A l) :
    ∀ L, UPChain Γ A L → ∃ L', UPChain Γ A L' ∧ L ⊆ L' ∧ (l ∈ A ∨ l ∈ L') := by
  induction h with
  | hyp hl => intro L hL; exact ⟨L, hL, List.Subset.refl _, Or.inl hl⟩
  | @unit D l hD hlD _ ih =>
    intro L hL
    obtain ⟨L1, hL1, hs1, h1⟩ := extend_finset (D.erase l)
      (fun m hm => ih m (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm)) L hL
    by_cases hl : l ∈ L1
    · exact ⟨L1, hL1, hs1, Or.inr hl⟩
    · exact ⟨l :: L1,
        UPChain.cons hL1 hl hD hlD
          (fun l' h' hne => h1 l' (Finset.mem_erase.mpr ⟨hne, h'⟩)),
        List.subset_cons_of_subset _ hs1, Or.inr List.mem_cons_self⟩

theorem available [DecidableEq V] {F : Set (Clause V)} {π : List (Clause V)} {D : Clause V}
    (hπ : IsDerivation F π) (hD : D ∈ F ∨ ∃ D' ∈ π, D' ⊆ D) :
    ∃ π1 D', IsDerivation F π1 ∧ π ⊆ π1 ∧ π1.length ≤ π.length + 1 ∧ D' ∈ π1 ∧ D' ⊆ D := by
  rcases hD with hD | ⟨D', hD', hsub⟩
  · exact ⟨D :: π, D, IsDerivation.ax hπ hD, List.subset_cons_self _ _, le_rfl,
      List.mem_cons_self, Finset.Subset.refl _⟩
  · exact ⟨π, D', hπ, List.Subset.refl _, Nat.le_succ _, hD', hsub⟩

theorem resolvent_of_lit [DecidableEq V] {E D : Clause V} {l : Literal V}
    (hD : l ∈ D) (hE : negLit l ∈ E) :
    IsResolvent D E (E.erase (negLit l) ∪ D.erase l) ∨
      IsResolvent E D (E.erase (negLit l) ∪ D.erase l) := by
  rcases l with ⟨v, b⟩
  cases b with
  | true => exact Or.inl ⟨v, hD, hE, Finset.union_comm _ _⟩
  | false => exact Or.inr ⟨v, hE, hD, rfl⟩

theorem trivial_resolution [DecidableEq V] {F Γ : Set (Clause V)} {A : Set (Literal V)}
    {π₀ : List (Clause V)} (hΓ : ∀ D ∈ Γ, D ∈ F ∨ ∃ D' ∈ π₀, D' ⊆ D)
    {L : List (Literal V)} (hL : UPChain Γ A L) :
    ∀ (π : List (Clause V)) (E : Clause V), IsDerivation F π → π₀ ⊆ π → E ∈ π →
      (∀ m ∈ E, negLit m ∈ A ∨ negLit m ∈ L) →
      ∃ π' E', IsDerivation F π' ∧ π ⊆ π' ∧ π'.length ≤ π.length + 2 * L.length ∧
        E' ∈ π' ∧ ∀ m ∈ E', negLit m ∈ A := by
  induction hL with
  | nil =>
    intro π E hπ _ hE hf
    exact ⟨π, E, hπ, List.Subset.refl _, by simp, hE, fun m hm => (hf m hm).resolve_right (by simp)⟩
  | @cons L l D _ _ hD hlD hfal ih =>
    intro π E hπ h0 hE hf
    by_cases hn : negLit l ∈ E
    · obtain ⟨π1, D', hπ1, hs1, hlen1, hD'1, hsub⟩ := available hπ
        ((hΓ D hD).imp id (fun ⟨D', h1, h2⟩ => ⟨D', h0 h1, h2⟩))
      by_cases hl' : l ∈ D'
      · have hres : IsDerivation F ((E.erase (negLit l) ∪ D'.erase l) :: π1) := by
          rcases resolvent_of_lit hl' hn with h | h
          · exact IsDerivation.res hπ1 hD'1 (hs1 hE) h
          · exact IsDerivation.res hπ1 (hs1 hE) hD'1 h
        obtain ⟨π', E', hπ', hs', hlen', hE', hf'⟩ :=
          ih ((E.erase (negLit l) ∪ D'.erase l) :: π1) _ hres
            (List.subset_cons_of_subset _ (List.Subset.trans h0 hs1)) List.mem_cons_self (by
              intro m hm
              rcases Finset.mem_union.mp hm with hm | hm
              · have hne := Finset.ne_of_mem_erase hm
                rcases hf m (Finset.mem_of_mem_erase hm) with h | h
                · exact Or.inl h
                · rcases List.mem_cons.mp h with h | h
                  · exact absurd (by rw [← h, negLit_negLit]) hne
                  · exact Or.inr h
              · exact hfal m (hsub (Finset.mem_of_mem_erase hm)) (Finset.ne_of_mem_erase hm))
        refine ⟨π', E', hπ', List.Subset.trans (List.Subset.trans hs1 (List.subset_cons_self _ _)) hs', ?_, hE', hf'⟩
        simp only [List.length_cons] at hlen' ⊢
        omega
      · obtain ⟨π', E', hπ', hs', hlen', hE', hf'⟩ :=
          ih π1 D' hπ1 (List.Subset.trans h0 hs1) hD'1 (fun m hm =>
            hfal m (hsub hm) (fun h => hl' (h ▸ hm)))
        refine ⟨π', E', hπ', List.Subset.trans hs1 hs', ?_, hE', hf'⟩
        simp only [List.length_cons] at hlen' ⊢
        omega
    · obtain ⟨π', E', hπ', hs', hlen', hE', hf'⟩ :=
        ih π E hπ h0 hE (fun m hm => by
          rcases hf m hm with h | h
          · exact Or.inl h
          · rcases List.mem_cons.mp h with h | h
            · exact absurd (by rw [← h, negLit_negLit]; exact hm) hn
            · exact Or.inr h)
      refine ⟨π', E', hπ', hs', ?_, hE', hf'⟩
      simp only [List.length_cons] at hlen' ⊢
      omega

theorem learn_step [Fintype V] [DecidableEq V] {F Γ : Set (Clause V)} {π : List (Clause V)}
    {C : Clause V} (hπ : IsDerivation F π) (hΓ : ∀ D ∈ Γ, D ∈ F ∨ ∃ D' ∈ π, D' ⊆ D)
    (h : IsRUP Γ C) :
    ∃ π' C', IsDerivation F π' ∧ π ⊆ π' ∧ π'.length ≤ π.length + 4 * (Fintype.card V + 1) ∧
      C' ∈ π' ∧ C' ⊆ C := by
  obtain ⟨D, hD, hf⟩ := h
  obtain ⟨L, hL, _, hall⟩ :=
    extend_finset D (fun m hm => extend_of_forces (hf m hm)) [] UPChain.nil
  obtain ⟨π1, D', hπ1, hs1, hlen1, hD'1, hsub⟩ := available hπ (hΓ D hD)
  obtain ⟨π', E', hπ', hs', hlen', hE', hf'⟩ :=
    trivial_resolution hΓ hL π1 D' hπ1 hs1 hD'1 (fun m hm => hall m (hsub hm))
  refine ⟨π', E', hπ', List.Subset.trans hs1 hs', ?_, hE', ?_⟩
  · have := hL.length_le
    omega
  · intro m hm
    obtain ⟨c, hc, hcm⟩ := hf' m hm
    rw [← negLit_inj hcm]
    exact hc

theorem derivation_of_run [Fintype V] [DecidableEq V] {F : Set (Clause V)}
    {ρ : List (Clause V)} (h : IsRUPRun F ρ) :
    ∃ π, IsDerivation F π ∧ (∀ C ∈ ρ, ∃ C' ∈ π, C' ⊆ C) ∧
      π.length ≤ 4 * (ρ.length * (Fintype.card V + 1)) := by
  induction h with
  | nil => exact ⟨[], IsDerivation.nil, by simp, by simp⟩
  | @learn ρ C _ hC ih =>
    obtain ⟨π, hπ, hav, hlen⟩ := ih
    obtain ⟨π', C', hπ', hs, hlen', hC', hsub⟩ := learn_step hπ (Γ := F ∪ {D | D ∈ ρ})
      (fun D hD => hD.imp id (fun hD => hav D hD)) hC
    refine ⟨π', hπ', ?_, ?_⟩
    · intro B hB
      rcases List.mem_cons.mp hB with rfl | hB
      · exact ⟨C', hC', hsub⟩
      · obtain ⟨B', hB', hBs⟩ := hav B hB
        exact ⟨B', hs hB', hBs⟩
    · simp only [List.length_cons]
      rw [Nat.add_mul, Nat.mul_add]
      omega

theorem refutation_of_run [Fintype V] [DecidableEq V] {F : Set (Clause V)}
    {ρ : List (Clause V)} (h : IsRUPRun F ρ) (he : (∅ : Clause V) ∈ ρ) :
    ∃ π, IsRefutation F π ∧ π.length ≤ 4 * (ρ.length * (Fintype.card V + 1)) := by
  obtain ⟨π, hπ, hav, hlen⟩ := derivation_of_run h
  obtain ⟨C', hC', hsub⟩ := hav ∅ he
  rw [Finset.subset_empty] at hsub
  exact ⟨π, ⟨hπ, hsub ▸ hC'⟩, hlen⟩

end QS.Helpers.RUP
end M42

section M43
namespace QS.Helpers.RUP
open PEqualNP.Search

open PEqualNP.ProofComplexity PEqualNP.Search

variable {V : Type}

theorem empty_mem_of_run [IsEmpty V] {F : Set (Clause V)} {ρ : List (Clause V)}
    (h : IsRUPRun F ρ) (hne : ρ ≠ []) : (∅ : Clause V) ∈ F := by
  induction h with
  | nil => exact absurd rfl hne
  | @learn ρ C _ hC ih =>
    obtain ⟨D, hD, _⟩ := hC
    rcases hD with hD | hD
    · rwa [Finset.eq_empty_of_isEmpty D] at hD
    · exact ih (List.ne_nil_of_mem hD)

theorem refutation_of_run_quad [Fintype V] [DecidableEq V] {F : Set (Clause V)}
    {ρ : List (Clause V)} (h : IsRUPRun F ρ) (he : (∅ : Clause V) ∈ ρ) :
    ∃ π, IsRefutation F π ∧ π.length ≤ ρ.length * (2 * Fintype.card V + 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    have hF := empty_mem_of_run h (List.ne_nil_of_mem he)
    refine ⟨[∅], ⟨IsDerivation.ax IsDerivation.nil hF, List.mem_cons_self⟩, ?_⟩
    have : 0 < ρ.length := List.length_pos_of_mem he
    simp
    omega
  · obtain ⟨π, hπ, hlen⟩ := refutation_of_run h he
    refine ⟨π, hπ, hlen.trans ?_⟩
    have : 4 * (Fintype.card V + 1) ≤ (2 * Fintype.card V + 1) ^ 2 := by nlinarith
    calc 4 * (ρ.length * (Fintype.card V + 1))
        = ρ.length * (4 * (Fintype.card V + 1)) := by ring
      _ ≤ ρ.length * (2 * Fintype.card V + 1) ^ 2 := Nat.mul_le_mul_left _ this

end QS.Helpers.RUP
end M43

section M44
theorem QL112 : ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Set (PEqualNP.ProofComplexity.Clause V)) (ρ : List (PEqualNP.ProofComplexity.Clause V)), PEqualNP.Search.IsRUPRun F ρ → (∅ : PEqualNP.ProofComplexity.Clause V) ∈ ρ → ∃ π : List (PEqualNP.ProofComplexity.Clause V), PEqualNP.ProofComplexity.IsRefutation F π ∧ π.length ≤ ρ.length * (2 * Fintype.card V + 1) ^ 2 :=
  fun _ _ _ _ _ h he => QS.Helpers.RUP.refutation_of_run_quad h he
end M44

section Final113
open PEqualNP.ProofComplexity


theorem lin_image {V : Type} [DecidableEq V] (C : Clause V) (l : Literal V) :
    linOfClause (C.erase l) = (linOfClause C).erase (({l.1} : Finset V), l.2) := by
  unfold linOfClause
  rw [Finset.image_erase]
  intro x y hxy
  simp only [Prod.mk.injEq, Finset.singleton_inj] at hxy
  exact Prod.ext hxy.1 hxy.2

theorem res_to_lin {V : Type} [DecidableEq V] (F : Set (Clause V)) :
    ∀ π : List (Clause V), IsDerivation F π →
      IsLinDerivation ((fun C => linOfClause C) '' F) (π.map linOfClause) := by
  intro π h
  induction h with
  | nil => exact IsLinDerivation.nil
  | ax _ hC ih => exact IsLinDerivation.ax ih ⟨_, hC, rfl⟩
  | @res π C D R _ hC hD hR ih =>
    obtain ⟨v, hv1, hv2, rfl⟩ := hR
    refine IsLinDerivation.res ih (List.mem_map_of_mem hD) (List.mem_map_of_mem hC) ⟨{v}, ?_, ?_, ?_⟩
    · exact Finset.mem_image_of_mem (fun l => (({l.1} : Finset V), l.2)) hv2
    · exact Finset.mem_image_of_mem (fun l => (({l.1} : Finset V), l.2)) hv1
    · have e : linOfClause (C.erase (v, true) ∪ D.erase (v, false))
          = linOfClause (C.erase (v, true)) ∪ linOfClause (D.erase (v, false)) :=
        Finset.image_union _ _
      rw [e, lin_image, lin_image, Finset.union_comm]

theorem main113 :
    ∀ p : Polynomial ℕ, ∃ (n : ℕ) (F : Finset (PEqualNP.ProofComplexity.Clause (Fin n))), (∀ C ∈ F, C.card ≤ 3) ∧ ¬ PEqualNP.ProofComplexity.Satisfiable (↑F : Set (PEqualNP.ProofComplexity.Clause (Fin n))) ∧ ∀ ρ : List (PEqualNP.ProofComplexity.Clause (Fin n)), PEqualNP.Search.IsRUPRun (↑F : Set (PEqualNP.ProofComplexity.Clause (Fin n))) ρ → (∅ : PEqualNP.ProofComplexity.Clause (Fin n)) ∈ ρ → p.eval n < ρ.length := by
  intro p
  obtain ⟨n, F, h3, hu, hlb⟩ := Q.L048 (p * (2 * Polynomial.X + 1) ^ 2)
  refine ⟨n, F, h3, hu, ?_⟩
  intro ρ hρ he
  obtain ⟨π, ⟨hd, hπe⟩, hlen⟩ := QL112 (Fin n) _ ρ hρ he
  have hlin : IsLinRefutation (↑F : Set (Clause (Fin n))) (π.map linOfClause) := by
    refine ⟨res_to_lin _ π hd, ?_⟩
    have h0 : linOfClause (∅ : Clause (Fin n)) = ∅ := by simp [linOfClause]
    rw [← h0]
    exact List.mem_map_of_mem hπe
  have h1 := hlb _ hlin
  rw [List.length_map] at h1
  rw [Fintype.card_fin] at hlen
  have hq : (p * (2 * Polynomial.X + 1) ^ 2).eval n = p.eval n * (2 * n + 1) ^ 2 := by
    simp
  rw [hq] at h1
  by_contra hc
  have hc' : ρ.length ≤ p.eval n := Nat.le_of_not_lt hc
  have : ρ.length * (2 * n + 1) ^ 2 ≤ p.eval n * (2 * n + 1) ^ 2 := Nat.mul_le_mul_right _ hc'
  omega

end Final113

end PEqualNP.Outside.L_lib_113

theorem PEqualNP.Outside.L_lib_113 : ∀ p : Polynomial ℕ, ∃ (n : ℕ) (F : Finset (PEqualNP.ProofComplexity.Clause (Fin n))), (∀ C ∈ F, C.card ≤ 3) ∧ ¬ PEqualNP.ProofComplexity.Satisfiable (↑F : Set (PEqualNP.ProofComplexity.Clause (Fin n))) ∧ ∀ ρ : List (PEqualNP.ProofComplexity.Clause (Fin n)), PEqualNP.Search.IsRUPRun (↑F : Set (PEqualNP.ProofComplexity.Clause (Fin n))) ρ → (∅ : PEqualNP.ProofComplexity.Clause (Fin n)) ∈ ρ → p.eval n < ρ.length :=
  PEqualNP.Outside.L_lib_113.main113
