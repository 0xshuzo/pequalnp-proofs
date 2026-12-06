import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26931_aux

def succList : List (List ℕ) := [[5, 6], [2, 3], [3, 4], [0, 4], [0, 1], [1, 2, 6], [1, 2]]

def closedSet (S : Finset (Fin 7)) : Prop :=
  ∀ v ∈ S, ∃ w ∈ S, (w : ℕ) ∈ succList.getD v []

instance (S : Finset (Fin 7)) : Decidable (closedSet S) := by
  unfold closedSet; infer_instance

theorem key : ∀ P Q : Finset (Fin 7), (0 : Fin 7) ∈ P → (2 : Fin 7) ∈ Q → Disjoint P Q →
    closedSet P → closedSet Q → False := by
  decide +kernel

theorem succ_lt (v w : ℕ) (h : w ∈ succList.getD v []) : w < 7 := by
  by_cases hv : v < 7
  · interval_cases v <;> simp [succList] at h <;> omega
  · rw [List.getD_eq_default _ _ (by simp [succList]; omega)] at h
    simp at h

theorem walk_lt (p : ℕ → ℕ) (h0 : p 0 < 7) (hs : ∀ i, p (i + 1) ∈ succList.getD (p i) []) :
    ∀ i, p i < 7 := by
  intro i
  cases i with
  | zero => exact h0
  | succ i => exact succ_lt _ _ (hs i)

noncomputable def rangeSet (p : ℕ → ℕ) : Finset (Fin 7) :=
  @Finset.filter (Fin 7) (fun v => ∃ i, p i = (v : ℕ)) (Classical.decPred _) Finset.univ

theorem mem_rangeSet (p : ℕ → ℕ) (v : Fin 7) : v ∈ rangeSet p ↔ ∃ i, p i = (v : ℕ) := by
  unfold rangeSet
  rw [@Finset.mem_filter (Fin 7) (fun v => ∃ i, p i = (v : ℕ)) (Classical.decPred _) Finset.univ v]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem range_closed (p : ℕ → ℕ) (hlt : ∀ i, p i < 7) (hs : ∀ i, p (i + 1) ∈ succList.getD (p i) []) :
    closedSet (rangeSet p) := by
  intro v hv
  rw [mem_rangeSet] at hv
  obtain ⟨i, hi⟩ := hv
  refine ⟨⟨p (i + 1), hlt _⟩, (mem_rangeSet p _).2 ⟨i + 1, rfl⟩, ?_⟩
  have := hs i; rw [hi] at this; exact this

end PEqualNP.Outside.L_lib_26931_aux

theorem PEqualNP.Outside.L_lib_26931 : (let N : List (List ℕ) := [[5, 6], [2, 3], [3, 4], [0, 4], [0, 1], [1, 2, 6], [1, 2]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have hps : ∀ i, p (i + 1) ∈ PEqualNP.Outside.L_lib_26931_aux.succList.getD (p i) [] := fun i => (hstep i).1
  have hqs : ∀ i, q (i + 1) ∈ PEqualNP.Outside.L_lib_26931_aux.succList.getD (q i) [] := fun i => (hstep i).2
  have hplt := PEqualNP.Outside.L_lib_26931_aux.walk_lt p (by omega) hps
  have hqlt := PEqualNP.Outside.L_lib_26931_aux.walk_lt q (by omega) hqs
  refine PEqualNP.Outside.L_lib_26931_aux.key (PEqualNP.Outside.L_lib_26931_aux.rangeSet p) (PEqualNP.Outside.L_lib_26931_aux.rangeSet q)
    ?_ ?_ ?_ (PEqualNP.Outside.L_lib_26931_aux.range_closed p hplt hps) (PEqualNP.Outside.L_lib_26931_aux.range_closed q hqlt hqs)
  · exact (PEqualNP.Outside.L_lib_26931_aux.mem_rangeSet p 0).2 ⟨0, by rw [hp0]; rfl⟩
  · exact (PEqualNP.Outside.L_lib_26931_aux.mem_rangeSet q 2).2 ⟨0, by rw [hq0]; rfl⟩
  · rw [Finset.disjoint_left]
    intro v hv hw
    obtain ⟨i, hi⟩ := (PEqualNP.Outside.L_lib_26931_aux.mem_rangeSet p v).1 hv
    obtain ⟨j, hj⟩ := (PEqualNP.Outside.L_lib_26931_aux.mem_rangeSet q v).1 hw
    exact hdisj i j (by rw [hi, hj])
