import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30713_aux

open scoped BigOperators

def C : List (List ℕ) := [[0, 2, 4], [5, 6, 8], [1, 3, 10], [11, 6, 8], [1, 2, 12], [13, 14, 16], [0, 3, 18], [19, 14, 17], [20, 22, 24], [25, 7, 8], [20, 22, 26], [27, 6, 9], [21, 22, 18], [19, 14, 16], [20, 23, 12], [18, 14, 17]]
def walks : List (List (List ℕ)) := [[[0, 0, 1], [6, 1, 0]], [[1, 1, 2], [9, 2, 1]], [[2, 0, 1], [4, 1, 0]], [[2, 0, 1], [4, 1, 0]], [[3, 1, 2], [9, 2, 1]], [[3, 1, 2], [11, 2, 1]], [[5, 1, 2], [7, 2, 1]], [[5, 1, 2], [7, 2, 1]], [[7, 0, 1], [15, 1, 0]], [[7, 0, 2], [13, 2, 0]], [[7, 0, 2], [15, 2, 0]], [[8, 0, 1], [12, 1, 0]], [[8, 0, 1], [12, 1, 0]], [[10, 0, 1], [14, 1, 0]], [[10, 0, 1], [14, 1, 0]], [[13, 0, 1], [15, 1, 0]], [[13, 1, 2], [15, 2, 1]], [[13, 1, 2], [15, 2, 1]], [[0, 0, 1], [0, 1, 2], [0, 2, 0]], [[1, 0, 1], [1, 1, 2], [1, 2, 0]], [[4, 0, 2], [4, 2, 1], [6, 1, 0]], [[9, 0, 1], [11, 1, 2], [9, 2, 0]], [[0, 0, 2], [1, 0, 1], [3, 1, 0], [2, 2, 0]], [[0, 1, 2], [1, 0, 2], [3, 2, 0], [2, 2, 1]], [[2, 0, 2], [2, 2, 1], [6, 1, 2], [6, 2, 0]], [[3, 0, 1], [11, 1, 0], [11, 0, 2], [3, 2, 0]], [[4, 0, 2], [5, 0, 1], [7, 1, 0], [6, 2, 0]], [[4, 1, 2], [5, 0, 1], [13, 1, 0], [6, 2, 1]], [[5, 0, 2], [15, 2, 0], [12, 2, 0], [14, 0, 2]], [[5, 0, 2], [13, 2, 0], [12, 2, 1], [14, 1, 2]], [[8, 0, 2], [8, 2, 1], [14, 1, 2], [14, 2, 0]], [[8, 0, 2], [9, 0, 2], [11, 2, 0], [10, 2, 0]], [[10, 0, 2], [10, 2, 1], [12, 1, 2], [12, 2, 0]]]

def len (c : ℕ) := (C.getD c []).length
def lit (c p : ℕ) := (C.getD c []).getD p 0
def wl (a : ℕ) := (walks.getD a []).length
def wk (a t : ℕ) := ((walks.getD a []).getD t []).getD 0 0
def wi (a t : ℕ) := ((walks.getD a []).getD t []).getD 1 0
def wj (a t : ℕ) := ((walks.getD a []).getD t []).getD 2 0

def hits (k i j a t : ℕ) : Prop :=
  wk a t = k ∧ ((wi a t = i ∧ wj a t = j) ∨ (wi a t = j ∧ wj a t = i))

def uses (k i j : ℕ) : ℕ :=
  ∑ a ∈ Finset.range walks.length, ∑ t ∈ Finset.range (wl a),
    (if wk a t = k ∧ ((wi a t = i ∧ wj a t = j) ∨ (wi a t = j ∧ wj a t = i)) then 1 else 0)

set_option maxHeartbeats 3000000 in
lemma legal : ∀ (a : Fin walks.length) (t : Fin (wl a.val)),
    wk a.val t.val < C.length ∧ len (wk a.val t.val) ≤ 3 ∧
    wi a.val t.val < len (wk a.val t.val) ∧ wj a.val t.val < len (wk a.val t.val) ∧
    wi a.val t.val ≠ wj a.val t.val ∧
    lit (wk a.val t.val) (wj a.val t.val) / 2 =
      lit (wk a.val ((t.val+1) % wl a.val)) (wi a.val ((t.val+1) % wl a.val)) / 2 := by
  decide +kernel

lemma parity : ∀ a : Fin walks.length,
    (∑ t ∈ Finset.range (wl a.val),
      (if lit (wk a.val t) (wi a.val t) % 2 = lit (wk a.val t) (wj a.val t) % 2 then (1 : ℕ) else 0)) % 2 = 1 := by
  decide +kernel

set_option maxHeartbeats 4500000 in
lemma smallUses : ∀ (k : Fin C.length) (i j : Fin 3), uses k.val i.val j.val ≤ 2 := by
  decide +kernel

lemma capacity (k i j : ℕ) : uses k i j ≤ 2 := by
  by_cases h : k < C.length ∧ i < 3 ∧ j < 3
  · exact smallUses ⟨k,h.1⟩ ⟨i,h.2.1⟩ ⟨j,h.2.2⟩
  · have hz : uses k i j = 0 := by
      unfold uses
      apply Finset.sum_eq_zero
      intro a ha
      apply Finset.sum_eq_zero
      intro t ht
      apply ite_eq_right
      intro H
      have g := legal ⟨a,Finset.mem_range.mp ha⟩ ⟨t,Finset.mem_range.mp ht⟩
      simp only [] at g
      apply h
      rcases H with ⟨hk,H | H⟩ <;> omega
    omega

lemma size : 2 * (∑ c ∈ Finset.range C.length, (if len c = 3 then (1 : ℕ) else 0)) < walks.length := by
  decide +kernel

end PEqualNP.Outside.L_lib_30713_aux

theorem PEqualNP.Outside.L_lib_30713 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [5, 6, 8], [1, 3, 10], [11, 6, 8], [1, 2, 12], [13, 14, 16], [0, 3, 18], [19, 14, 17], [20, 22, 24], [25, 7, 8], [20, 22, 26], [27, 6, 9], [21, 22, 18], [19, 14, 16], [20, 23, 12], [18, 14, 17]] →
  ¬ ∃ W : List (List (List ℕ)),
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let wl : ℕ → ℕ := fun a => (W.getD a []).length
  let wk : ℕ → ℕ → ℕ := fun a t => ((W.getD a []).getD t []).getD 0 0
  let wi : ℕ → ℕ → ℕ := fun a t => ((W.getD a []).getD t []).getD 1 0
  let wj : ℕ → ℕ → ℕ := fun a t => ((W.getD a []).getD t []).getD 2 0
  (∀ a : ℕ, a < W.length → ∀ t : ℕ, t < wl a →
     (wk a t < Cl.length ∧ len (wk a t) ≤ 3 ∧ wi a t < len (wk a t) ∧ wj a t < len (wk a t) ∧ wi a t ≠ wj a t ∧
      lit (wk a t) (wj a t) / 2 = lit (wk a ((t + 1) % wl a)) (wi a ((t + 1) % wl a)) / 2)) ∧
  (∀ a : ℕ, a < W.length →
     (∑ t ∈ Finset.range (wl a),
        (if lit (wk a t) (wi a t) % 2 = lit (wk a t) (wj a t) % 2 then (1 : ℕ) else 0)) % 2 = 1) ∧
  (∀ k i j : ℕ,
     (∑ a ∈ Finset.range W.length, ∑ t ∈ Finset.range (wl a),
        (if wk a t = k ∧ ((wi a t = i ∧ wj a t = j) ∨ (wi a t = j ∧ wj a t = i)) then (1 : ℕ) else 0)) ≤ 2) ∧
  2 * (∑ c ∈ Finset.range Cl.length, (if len c = 3 then (1 : ℕ) else 0)) < W.length) := by
  intro h
  apply h PEqualNP.Outside.L_lib_30713_aux.C rfl
  exact ⟨PEqualNP.Outside.L_lib_30713_aux.walks,
    fun a ha t ht => PEqualNP.Outside.L_lib_30713_aux.legal ⟨a,ha⟩ ⟨t,ht⟩,
    fun a ha => PEqualNP.Outside.L_lib_30713_aux.parity ⟨a,ha⟩,
    PEqualNP.Outside.L_lib_30713_aux.capacity, PEqualNP.Outside.L_lib_30713_aux.size⟩
