import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26805_aux

def prefixes (N : List (List ℕ)) : ℕ → ℕ → List (List ℕ)
  | 0, v => [[v]]
  | n + 1, v => (N.getD v []).flatMap fun u => (prefixes N n u).map (v :: ·)

theorem walk_prefix {N : List (List ℕ)} (w : ℕ → ℕ)
    (step : ∀ i, w (i + 1) ∈ N.getD (w i) []) (n i : ℕ) :
    ∃ s ∈ prefixes N n (w i), ∀ v ∈ s, ∃ j, i ≤ j ∧ j ≤ i + n ∧ w j = v := by
  induction n generalizing i with
  | zero =>
    refine ⟨[w i], by simp [prefixes], ?_⟩
    intro v hv
    exact ⟨i, le_rfl, by omega, (List.mem_singleton.mp hv).symm⟩
  | succ n ih =>
    obtain ⟨s, hs, visited⟩ := ih (i + 1)
    refine ⟨w i :: s, List.mem_flatMap.mpr ⟨w (i + 1), step i, List.mem_map.mpr ⟨s, hs, rfl⟩⟩, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with h | h
    · exact ⟨i, le_rfl, by omega, h.symm⟩
    · obtain ⟨j, hlo, hhi, he⟩ := visited v h
      exact ⟨j, by omega, by omega, he⟩

theorem meet_of_prefixes {N : List (List ℕ)} {a b : ℕ} (p q : ℕ → ℕ)
    (hp : p 0 = a) (hq : q 0 = b)
    (step : ∀ i, p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])
    (n : ℕ) (h : (prefixes N n a).all (fun s =>
      (prefixes N n b).all (fun t => s.any (fun v => t.contains v))) = true) :
    ∃ i ≤ n, ∃ j ≤ n, p i = q j := by
  obtain ⟨s, hs, hps⟩ := walk_prefix p (fun i => (step i).1) n 0
  obtain ⟨t, ht, hqt⟩ := walk_prefix q (fun i => (step i).2) n 0
  rw [hp] at hs
  rw [hq] at ht
  have hst := List.all_eq_true.mp (List.all_eq_true.mp h s hs) t ht
  obtain ⟨v, hvs, hvt⟩ := List.any_eq_true.mp hst
  obtain ⟨i, _, hi, hpv⟩ := hps v hvs
  obtain ⟨j, _, hj, hqv⟩ := hqt v (List.contains_iff_mem.mp hvt)
  exact ⟨i, by simpa using hi, j, by simpa using hj, hpv.trans hqv.symm⟩

end PEqualNP.Outside.L_lib_26805_aux

theorem PEqualNP.Outside.L_lib_26805 : (let N : List (List ℕ) := [[2, 3, 4], [0, 2, 6], [0, 3, 5, 7], [0, 4], [0, 1, 2], [0, 3], [0, 2, 5, 7], [3, 5]]
¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  dsimp only
  rintro ⟨p, q, hp, hq, step, avoid⟩
  obtain ⟨i, _, j, _, he⟩ :=
    PEqualNP.Outside.L_lib_26805_aux.meet_of_prefixes p q hp hq step 4 (by decide +kernel)
  exact avoid i j he
