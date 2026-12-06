import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_28897_aux

def base : List (List ℕ) :=
  [[2, 6], [0, 2, 3, 6], [3, 7], [5, 8], [3, 5], [1, 9], [4, 7], [4, 8], [4, 9], [1, 4]]

def edge (extra : List (ℕ × ℕ)) (v w : ℕ) : Prop :=
  (v < 10 ∧ w ∈ base.getD v []) ∨ (v, w) ∈ extra

instance (extra : List (ℕ × ℕ)) (v w : ℕ) : Decidable (edge extra v w) := by
  unfold edge
  infer_instance

def certificate (extra : List (ℕ × ℕ)) (s t : Finset ℕ) : Prop :=
  1 ∈ s ∧ 4 ∈ t ∧
    (∀ v ∈ s, v ∉ t) ∧
    (∀ v ∈ s, ∃ w ∈ s, edge extra v w) ∧
    (∀ v ∈ t, ∃ w ∈ t, edge extra v w)

theorem walk (M : List (List ℕ)) (s : Finset ℕ) (a : ℕ) (ha : a ∈ s)
    (hs : ∀ v ∈ s, ∃ w ∈ s, w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p i ∈ s) ∧
      (∀ i, p (i + 1) ∈ M.getD (p i) []) := by
  have step (v : {v : ℕ // v ∈ s}) :
      ∃ w : {w : ℕ // w ∈ s}, w.val ∈ M.getD v.val [] := by
    obtain ⟨w, hw, hEdge⟩ := hs v.val v.property
    exact ⟨⟨w, hw⟩, hEdge⟩
  let f : ℕ → {v : ℕ // v ∈ s} :=
    Nat.rec ⟨a, ha⟩ (fun _ v => Classical.choose (step v))
  refine ⟨fun i => (f i).val, rfl, fun i => (f i).property, ?_⟩
  intro i
  exact Classical.choose_spec (step (f i))

theorem realize {M : List (List ℕ)} {extra : List (ℕ × ℕ)}
    (hb : ∀ v < 10, ∀ w ∈ base.getD v [], w ∈ M.getD v [])
    (he : ∀ v w, (v, w) ∈ extra → w ∈ M.getD v [])
    (s t : Finset ℕ) (hc : certificate extra s t) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  unfold certificate at hc
  obtain ⟨h1, h4, hdisjoint, hs, ht⟩ := hc
  have transfer (r : Finset ℕ) (hr : ∀ v ∈ r, ∃ w ∈ r, edge extra v w) :
      ∀ v ∈ r, ∃ w ∈ r, w ∈ M.getD v [] := by
    intro v hv
    obtain ⟨w, hw, hEdge⟩ := hr v hv
    refine ⟨w, hw, ?_⟩
    unfold edge at hEdge
    rcases hEdge with ⟨hvlt, hwbase⟩ | hwextra
    · exact hb v hvlt w hwbase
    · exact he v w hwextra
  obtain ⟨p, hp0, hpS, hpEdge⟩ := walk M s 1 h1 (transfer s hs)
  obtain ⟨q, hq0, hqT, hqEdge⟩ := walk M t 4 h4 (transfer t ht)
  refine ⟨p, q, hp0, hq0, fun i => ⟨hpEdge i, hqEdge i⟩, ?_⟩
  intro i j heq
  apply hdisjoint (p i) (hpS i)
  rw [heq]
  exact hqT j

theorem extraNeighbor (M : List (List ℕ)) (v a b : ℕ)
    (hcard : 3 ≤ (M.getD v []).toFinset.card) :
    ∃ w, w ∈ M.getD v [] ∧ w ≠ a ∧ w ≠ b := by
  by_contra h
  have hsub : (M.getD v []).toFinset ⊆ ({a, b} : Finset ℕ) := by
    intro w hw
    by_cases hwa : w = a
    · simp [hwa]
    · by_cases hwb : w = b
      · simp [hwb]
      · exact (h ⟨w, List.mem_toFinset.mp hw, hwa, hwb⟩).elim
  have hle := Finset.card_le_card hsub
  have hpair : ({a, b} : Finset ℕ).card ≤ 2 := by
    by_cases hab : a = b
    · subst b
      simp
    · exact Nat.le_of_eq (Finset.card_pair hab)
  omega

theorem extend {M : List (List ℕ)} {extra : List (ℕ × ℕ)} {v w : ℕ}
    (hw : w ∈ M.getD v [])
    (he : ∀ x y, (x, y) ∈ extra → y ∈ M.getD x []) :
    ∀ x y, (x, y) ∈ (v, w) :: extra → y ∈ M.getD x [] := by
  intro x y hxy
  rcases List.mem_cons.mp hxy with hEq | hMem
  · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact hw
  · exact he x y hMem

set_option maxHeartbeats 1000000 in
theorem complete (M : List (List ℕ))
    (h : ∀ v : ℕ, v < 10 →
      (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hb : ∀ v < 10, ∀ w ∈ base.getD v [], w ∈ M.getD v [] :=
    fun v hv => (h v hv).1
  have he0 : ∀ x y : ℕ, (x, y) ∈ ([] : List (ℕ × ℕ)) → y ∈ M.getD x [] := by
    intro x y hxy
    cases hxy
  obtain ⟨a, ha, ha3, ha5⟩ := extraNeighbor M 4 3 5 (h 4 (by decide)).2.2
  obtain ⟨haLt, ha4⟩ := (h 4 (by decide)).2.1 a ha
  have he4 := extend (M := M) (v := 4) ha he0
  have haCases : a = 0 ∨ a = 2 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 1 := by
    omega
  rcases haCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact realize hb he4 {1, 3, 5} {0, 4, 6} (by unfold certificate; decide)
  · exact realize hb he4 {1, 3, 5} {2, 4, 7} (by unfold certificate; decide)
  · exact realize hb he4 {1, 3, 5} {4, 6} (by unfold certificate; decide)
  · exact realize hb he4 {1, 3, 5} {4, 7} (by unfold certificate; decide)
  · exact realize hb he4 {1, 3, 5} {4, 8} (by unfold certificate; decide)
  · exact realize hb he4 {1, 3, 5} {4, 9} (by unfold certificate; decide)
  · obtain ⟨b, hbMem, hb1, hb9⟩ := extraNeighbor M 5 1 9 (h 5 (by decide)).2.2
    obtain ⟨hbLt, hb5⟩ := (h 5 (by decide)).2.1 b hbMem
    have he5 := extend (M := M) (v := 5) hbMem he4
    have hbCases : b = 0 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by
      omega
    rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact realize hb he5 {1, 3, 8, 9} {0, 4, 5, 6} (by unfold certificate; decide)
    · exact realize hb he5 {1, 3, 8, 9} {2, 4, 5, 7} (by unfold certificate; decide)
    · exact realize hb he5 {1, 2, 7, 8, 9} {3, 4, 5} (by unfold certificate; decide)
    · exact realize hb he5 {1, 3, 8, 9} {4, 5} (by unfold certificate; decide)
    · exact realize hb he5 {1, 3, 8, 9} {4, 5, 6} (by unfold certificate; decide)
    · exact realize hb he5 {1, 3, 8, 9} {4, 5, 7} (by unfold certificate; decide)
    · obtain ⟨c, hc, hc5, hc8⟩ := extraNeighbor M 3 5 8 (h 3 (by decide)).2.2
      obtain ⟨hcLt, hc3⟩ := (h 3 (by decide)).2.1 c hc
      have he3 := extend (M := M) (v := 3) hc he5
      have hcCases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 4 ∨ c = 6 ∨ c = 9 ∨ c = 7 := by
        omega
      rcases hcCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact realize hb he3 {0, 1, 2, 3} {4, 5, 9} (by unfold certificate; decide)
      · exact realize hb he3 {1, 3} {4, 5, 9} (by unfold certificate; decide)
      · exact realize hb he3 {1, 2, 3} {4, 5, 9} (by unfold certificate; decide)
      · exact realize hb he3 {1, 2, 7, 8, 9} {3, 4} (by unfold certificate; decide)
      · exact realize hb he3 {1, 2, 7, 8, 9} {3, 4, 6} (by unfold certificate; decide)
      · exact realize hb he3 {1, 3, 9} {4, 5, 8} (by unfold certificate; decide)
      · obtain ⟨d, hd, hd4, hd8⟩ := extraNeighbor M 7 4 8 (h 7 (by decide)).2.2
        obtain ⟨hdLt, hd7⟩ := (h 7 (by decide)).2.1 d hd
        have he7 := extend (M := M) (v := 7) hd he3
        have hdCases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 9 := by
          omega
        rcases hdCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact realize hb he7 {0, 1, 2, 7} {4, 5, 9} (by unfold certificate; decide)
        · exact realize hb he7 {1, 2, 7} {4, 5, 9} (by unfold certificate; decide)
        · exact realize hb he7 {1, 2, 7} {4, 5, 9} (by unfold certificate; decide)
        · exact realize hb he7 {1, 3, 7} {4, 5, 9} (by unfold certificate; decide)
        · exact realize hb he7 {1, 2, 5, 7} {3, 4, 8} (by unfold certificate; decide)
        · exact realize hb he7 {1, 6, 7} {4, 5, 9} (by unfold certificate; decide)
        · exact realize hb he7 {1, 2, 7, 9} {4, 5, 8} (by unfold certificate; decide)

end PEqualNP.Outside.L_lib_28897_aux

theorem PEqualNP.Outside.L_lib_28897 : (let N : List (List ℕ) := [[2, 6], [0, 2, 3, 6], [3, 7], [5, 8], [3, 5], [1, 9], [4, 7], [4, 8], [4, 9], [1, 4]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_28897_aux.complete M h
