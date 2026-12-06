import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_29696_aux

theorem mem_flatten_of_mem_getD {N : List (List ℕ)} {w y : ℕ} (h : y ∈ N.getD w []) :
    y ∈ N.flatten := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hw : N[w]? with
  | none => simp [hw] at h
  | some l =>
    rw [hw, Option.getD_some] at h
    exact List.mem_flatten.mpr ⟨l, List.mem_of_getElem? hw, h⟩

/-- A walk that never visits `v` and moves along the lists comes back to `u`. -/
theorem returns {N : List (List ℕ)} {u v : ℕ} {rk : ℕ → ℕ}
    (hrk : ∀ w y : ℕ, y ∈ N.getD w [] → w ≠ u → w ≠ v → y ≠ u → y ≠ v → rk w < rk y)
    (p : ℕ → ℕ) (hp : ∀ i, p (i + 1) ∈ N.getD (p i) []) (hv : ∀ i, p i ≠ v) :
    ∃ a, 0 < a ∧ p a = u := by
  by_contra hcon
  push Not at hcon
  have hbound : ∀ i, rk (p (i + 1)) ≤ (N.flatten.map rk).sum := fun i =>
    List.le_sum_of_mem (List.mem_map.mpr ⟨_, mem_flatten_of_mem_getD (hp i), rfl⟩)
  have hgrow : ∀ i, i ≤ rk (p (i + 1)) := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h1 := hrk (p (k + 1)) (p (k + 1 + 1)) (hp (k + 1)) (hcon _ (by omega)) (hv _)
        (hcon _ (by omega)) (hv _)
      omega
  have h1 := hgrow ((N.flatten.map rk).sum + 1)
  have h2 := hbound ((N.flatten.map rk).sum + 1)
  omega

/-- Repeating the first `a` steps of a walk that is back at its start at step `a`. -/
theorem periodic {N : List (List ℕ)} (p : ℕ → ℕ) (hp : ∀ i, p (i + 1) ∈ N.getD (p i) [])
    (a : ℕ) (ha : 0 < a) (hpa : p a = p 0) :
    (∀ i, p ((i + 1) % a) ∈ N.getD (p (i % a)) []) ∧
      (∀ i, p ((i + a) % a) = p (i % a)) := by
  refine ⟨fun i => ?_, fun i => by rw [Nat.add_mod_right]⟩
  have hdm := Nat.div_add_mod i a
  have hlt := Nat.mod_lt i ha
  by_cases h : i % a + 1 < a
  · have e2 : (i + 1) % a = i % a + 1 := by
      have e : i + 1 = (i % a + 1) + a * (i / a) := by omega
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    rw [e2]
    exact hp _
  · have e1 : i % a + 1 = a := by omega
    have e2 : (i + 1) % a = 0 := by
      have e : i + 1 = a * (i / a + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      rw [e, Nat.mul_mod_right]
    rw [e2, ← hpa]
    have h3 := hp (i % a)
    rw [e1] at h3
    exact h3

end PEqualNP.Outside.L_lib_29696_aux

open PEqualNP.Outside.L_lib_29696_aux in
theorem PEqualNP.Outside.L_lib_29696 : ∀ (N : List (List ℕ)) (s t : ℕ) (rk : ℕ → ℕ),
  (∀ w y : ℕ, y ∈ N.getD w [] → w ≠ s → w ≠ t → y ≠ s → y ≠ t → rk w < rk y) →
  ((∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
     (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
     (∀ i j : ℕ, p i ≠ q j)) ↔
   (∃ (p q : ℕ → ℕ) (a b : ℕ), p 0 = s ∧ q 0 = t ∧ 0 < a ∧ 0 < b ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i : ℕ, (p (i + a) = p i ∧ q (i + b) = q i)) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N s t rk hrk
  constructor
  · rintro ⟨p, q, hp0, hq0, hstep, hdis⟩
    have hpt : ∀ i, p i ≠ t := fun i h => hdis i 0 (by rw [h, hq0])
    have hqs : ∀ j, q j ≠ s := fun j h => hdis 0 j (by rw [h, hp0])
    obtain ⟨a, ha, hpa⟩ := returns hrk p (fun i => (hstep i).1) hpt
    have hrk' : ∀ w y : ℕ, y ∈ N.getD w [] → w ≠ t → w ≠ s → y ≠ t → y ≠ s → rk w < rk y :=
      fun w y h1 h2 h3 h4 h5 => hrk w y h1 h3 h2 h5 h4
    obtain ⟨b, hb, hqb⟩ := returns hrk' q (fun i => (hstep i).2) hqs
    obtain ⟨hp1, hp2⟩ := periodic p (fun i => (hstep i).1) a ha (by rw [hpa, hp0])
    obtain ⟨hq1, hq2⟩ := periodic q (fun i => (hstep i).2) b hb (by rw [hqb, hq0])
    refine ⟨fun i => p (i % a), fun i => q (i % b), a, b, ?_, ?_, ha, hb,
      fun i => ⟨hp1 i, hq1 i⟩, fun i => ⟨hp2 i, hq2 i⟩, fun i j => hdis _ _⟩
    · show p (0 % a) = s
      rw [Nat.zero_mod, hp0]
    · show q (0 % b) = t
      rw [Nat.zero_mod, hq0]
  · rintro ⟨p, q, a, b, hp0, hq0, -, -, hstep, -, hdis⟩
    exact ⟨p, q, hp0, hq0, hstep, hdis⟩
