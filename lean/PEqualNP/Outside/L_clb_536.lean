import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_536

theorem card_update (n : ℕ) (x : Fin n → Bool) (j : Fin n) (hxj : x j = true) :
    (Finset.univ.filter (fun i : Fin n => Function.update x j false i = true)).card + 1 =
      (Finset.univ.filter (fun i : Fin n => x i = true)).card := by
  have h : Finset.univ.filter (fun i : Fin n => Function.update x j false i = true) =
      (Finset.univ.filter (fun i : Fin n => x i = true)).erase j := by
    ext i
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
    by_cases hij : i = j
    · rw [hij]
      simp
    · rw [Function.update_of_ne hij]
      simp [hij]
  rw [h]
  exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxj⟩)

theorem split (n : ℕ) (x : Fin n → Bool) :
    (Finset.univ.filter (fun i : Fin n => x i = true)).card +
      (Finset.univ.filter (fun i : Fin n => ¬ x i = true)).card = n := by
  have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => x i = true)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  exact hs

end PEqualNP.Outside.L_clb_536

open PEqualNP.Outside.L_clb_536 in
theorem PEqualNP.Outside.L_clb_536 : ∀ (n e top l b : ℕ) (f : (Fin n → Bool) → Bool) (g : Fin n → (Fin n → Bool) → Bool),
  top ≤ n → e ≤ l → l < b → b ≤ top →
  (∀ x y : Fin n → Bool,
    e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
    (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ top →
    (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) →
  (∀ (j : Fin n) (x : Fin n → Bool), g j (Function.update x j false) = g j x) →
  (∀ (j : Fin n) (x : Fin n → Bool), (Finset.univ.filter (fun i : Fin n => x i = true)).card = l →
    f x = true → x j = false → g j x = true) →
  (∀ (j : Fin n) (x : Fin n → Bool), (Finset.univ.filter (fun i : Fin n => x i = true)).card + 1 = b →
    f x = false → x j = false → g j x = false) →
  ∀ x : Fin n → Bool,
    ((Finset.univ.filter (fun i : Fin n => x i = true)).card = l → f x = true →
      n - l ≤ (Finset.univ.filter (fun j : Fin n => g j x = true)).card) ∧
    ((Finset.univ.filter (fun i : Fin n => x i = true)).card = b → f x = false →
      (Finset.univ.filter (fun j : Fin n => g j x = true)).card < n - l) := by
  intro n e top l b f g htop hel hlb hbtop hmono hindep h1 h0 x
  have hs := split n x
  constructor
  · intro hx hf
    have hsub : Finset.univ.filter (fun i : Fin n => ¬ x i = true) ⊆
        Finset.univ.filter (fun j : Fin n => g j x = true) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, h1 j x hx hf (by simpa using hj.2)⟩
    have hc := Finset.card_le_card hsub
    omega
  · intro hx hf
    have hsub : Finset.univ.filter (fun j : Fin n => g j x = true) ⊆
        Finset.univ.filter (fun i : Fin n => ¬ x i = true) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, fun hxj => ?_⟩
      have hcard := card_update n x j hxj
      have hf' : f (Function.update x j false) = false := by
        cases h : f (Function.update x j false) with
        | false => rfl
        | true =>
          have h2 := hmono (Function.update x j false) x (by omega) (by omega) (by
            intro i hi
            by_cases hij : i = j
            · rw [hij]
              exact hxj
            · rw [Function.update_of_ne hij] at hi
              exact hi) h
          rw [hf] at h2
          exact absurd h2 (by decide)
      have hg := h0 j (Function.update x j false) (by omega) hf' (by simp)
      rw [hindep j x] at hg
      rw [hg] at hj
      exact absurd hj.2 (by decide)
    have hc := Finset.card_le_card hsub
    omega
