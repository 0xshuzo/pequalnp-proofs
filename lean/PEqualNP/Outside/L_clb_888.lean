import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_888

theorem card_low {m : ℕ} (z : Fin m → Bool) (U : Finset (Fin m)) :
    (Finset.univ.filter (fun t : Fin m => (if t ∈ U then false else z t) = true)).card +
      (Finset.univ.filter (fun t : Fin m => (if t ∈ U then false else !z t) = true)).card =
      m - U.card := by
  have hd : Disjoint
      (Finset.univ.filter (fun t : Fin m => (if t ∈ U then false else z t) = true))
      (Finset.univ.filter (fun t : Fin m => (if t ∈ U then false else !z t) = true)) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    by_cases h : t ∈ U <;> cases hz : z t <;> simp [h, hz] at h1 h2
  have hu : (Finset.univ.filter (fun t : Fin m => (if t ∈ U then false else z t) = true)) ∪
      (Finset.univ.filter (fun t : Fin m => (if t ∈ U then false else !z t) = true)) = Uᶜ := by
    ext t
    by_cases h : t ∈ U <;> cases hz : z t <;> simp [h, hz]
  rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_compl, Fintype.card_fin]

theorem card_high {m : ℕ} (z : Fin m → Bool) (U : Finset (Fin m)) :
    (Finset.univ.filter (fun t : Fin m => (if t ∈ U then true else z t) = true)).card +
      (Finset.univ.filter (fun t : Fin m => (if t ∈ U then true else !z t) = true)).card =
      m + U.card := by
  have hi : (Finset.univ.filter (fun t : Fin m => (if t ∈ U then true else z t) = true)) ∩
      (Finset.univ.filter (fun t : Fin m => (if t ∈ U then true else !z t) = true)) = U := by
    ext t
    by_cases h : t ∈ U <;> cases hz : z t <;> simp [h, hz]
  have hu : (Finset.univ.filter (fun t : Fin m => (if t ∈ U then true else z t) = true)) ∪
      (Finset.univ.filter (fun t : Fin m => (if t ∈ U then true else !z t) = true)) =
      Finset.univ := by
    ext t
    by_cases h : t ∈ U <;> cases hz : z t <;> simp [h, hz]
  rw [← Finset.card_union_add_card_inter, hi, hu, Finset.card_univ, Fintype.card_fin]

end PEqualNP.Outside.L_clb_888

open PEqualNP.Outside.L_clb_888 in
theorem PEqualNP.Outside.L_clb_888 : ∀ (m k : ℕ) (g : (Fin m → Bool) → Bool) (F : (Fin m → Bool) → (Fin m → Bool) → Bool),
  (∀ p q : Fin m → Bool, (F p q = true ↔
    k < (Finset.univ.filter (fun t : Fin m => p t = true ∧ q t = true)).card ∨
    ((Finset.univ.filter (fun t : Fin m => p t = false ∧ q t = false)).card ≤ k ∧
      ∀ a : Fin m → Bool, ∃ r : Fin m → Bool, g r = true ∧
        ∀ t : Fin m, (p t = true → q t = false → r t = true) ∧
          (p t = false → q t = true → r t = false) ∧
          (p t = false → q t = false → r t = a t)))) →
  (∀ p q p' q' : Fin m → Bool,
    (∀ t : Fin m, (p t = true → p' t = true) ∧ (q t = true → q' t = true)) →
    F p q = true → F p' q' = true) ∧
  (∀ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M →
    (∀ p q : Fin m → Bool,
      m - k ≤ (Finset.univ.filter (fun t : Fin m => p t = true)).card +
        (Finset.univ.filter (fun t : Fin m => q t = true)).card →
      (Finset.univ.filter (fun t : Fin m => p t = true)).card +
        (Finset.univ.filter (fun t : Fin m => q t = true)).card ≤ m + k →
      M.eval (List.ofFn p ++ List.ofFn q) = F p q) →
    ∀ (z : Fin m → Bool) (U : Finset (Fin m)), U.card ≤ k →
      ((∀ r : Fin m → Bool, (∀ t : Fin m, t ∉ U → r t = z t) → g r = true) →
        M.eval (List.ofFn (fun t : Fin m => if t ∈ U then false else z t) ++
          List.ofFn (fun t : Fin m => if t ∈ U then false else !z t)) = true) ∧
      ((∀ r : Fin m → Bool, (∀ t : Fin m, t ∉ U → r t = z t) → g r = false) →
        M.eval (List.ofFn (fun t : Fin m => if t ∈ U then true else z t) ++
          List.ofFn (fun t : Fin m => if t ∈ U then true else !z t)) = false)) := by
  intro m k g F hF
  refine ⟨?_, ?_⟩
  · intro p q p' q' hle hpq
    rw [hF] at hpq ⊢
    rcases hpq with h1 | ⟨h2, h3⟩
    · left
      refine lt_of_lt_of_le h1 (Finset.card_le_card ?_)
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨(hle t).1 ht.1, (hle t).2 ht.2⟩
    · right
      refine ⟨le_trans (Finset.card_le_card ?_) h2, ?_⟩
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        have h4 := hle t
        cases hp : p t <;> cases hq : q t <;> simp_all
      · intro a
        obtain ⟨r, hr, hc⟩ := h3 (fun t => if p' t = true ∧ q' t = false then true
          else if p' t = false ∧ q' t = true then false else a t)
        refine ⟨r, hr, ?_⟩
        intro t
        have h4 := hc t
        have h5 := hle t
        cases hp : p t <;> cases hq : q t <;> cases hp2 : p' t <;> cases hq2 : q' t <;>
          simp_all
  · intro M _ hM z U hU
    have hlow := card_low z U
    have hhigh := card_high z U
    refine ⟨?_, ?_⟩
    · intro hg
      have e := hM (fun t : Fin m => if t ∈ U then false else z t)
        (fun t : Fin m => if t ∈ U then false else !z t)
        (by rw [hlow]; omega) (by rw [hlow]; omega)
      rw [e, hF]
      right
      refine ⟨?_, ?_⟩
      · refine le_trans (Finset.card_le_card ?_) hU
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        by_contra h
        cases hz : z t <;> simp [h, hz] at ht
      · intro a
        refine ⟨fun t => if t ∈ U then a t else z t, hg _ (fun t ht => by simp [ht]), ?_⟩
        intro t
        by_cases h : t ∈ U <;> cases hz : z t <;> simp [h, hz]
    · intro hg
      have e := hM (fun t : Fin m => if t ∈ U then true else z t)
        (fun t : Fin m => if t ∈ U then true else !z t)
        (by rw [hhigh]; omega) (by rw [hhigh]; omega)
      rw [e, Bool.eq_false_iff]
      intro hT
      rw [hF] at hT
      rcases hT with h1 | ⟨_, h3⟩
      · refine absurd h1 (not_lt.mpr (le_trans (Finset.card_le_card ?_) hU))
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        by_contra h
        cases hz : z t <;> simp [h, hz] at ht
      · obtain ⟨r, hr, hc⟩ := h3 (fun _ => false)
        have hf : g r = false := hg r (fun t ht => by
          have h4 := hc t
          cases hz : z t <;> simp_all)
        rw [hf] at hr
        exact Bool.false_ne_true hr
