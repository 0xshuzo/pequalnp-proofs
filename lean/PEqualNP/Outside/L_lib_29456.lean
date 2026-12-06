import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29456_aux

private abbrev base : List (List ℕ) :=
  [[1, 9], [2, 11], [3, 13], [4, 14], [5, 6], [6, 7], [7, 15], [0, 8], [0, 17], [1, 10], [1, 2], [2, 12], [2, 3], [3, 4], [4, 5], [7, 16], [7, 8], [0, 1]]

private abbrev Graph := ℕ → List ℕ

private def Walks (g : Graph) :=
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 7 ∧
    (∀ i, p (i+1) ∈ g (p i) ∧ q (i+1) ∈ g (q i)) ∧ ∀ i j, p i ≠ q j

private theorem walk {g : Graph} {s : List ℕ} {a : ℕ} (ha : a ∈ s)
    (h : ∀ v ∈ s, ∃ w ∈ s, w ∈ g v) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p i ∈ s) ∧ ∀ i, p (i+1) ∈ g (p i) := by
  classical
  let step (v : {v // v ∈ s}) : {v // v ∈ s} :=
    ⟨(h v v.property).choose, (h v v.property).choose_spec.1⟩
  let path : ℕ → {v // v ∈ s} := Nat.rec ⟨a, ha⟩ (fun _ v => step v)
  exact ⟨fun i => (path i).val, rfl, fun i => (path i).property,
    fun i => by
      change (step (path i)).val ∈ g (path i).val
      exact (h (path i).val (path i).property).choose_spec.2⟩

private inductive Cert
  | leaf (a b : List ℕ)
  | split (v : ℕ) (s : List ℕ) (yes no : Cert)

private def restrict (d : Graph) (v : ℕ) (keep : ℕ → Bool) : Graph :=
  fun u => if u = v then (d v).filter keep else d u

private def closedSide (d : Graph) (s : List ℕ) : Prop :=
  ∀ v ∈ s, (∃ w ∈ s, w ∈ base.getD v []) ∨ (∀ w ∈ d v, w ∈ s)

private instance (d : Graph) (s : List ℕ) : Decidable (closedSide d s) := by
  unfold closedSide
  infer_instance

private def valid (t : Cert) (d : Graph) : Bool :=
  match t with
  | .leaf a b => decide (4 ∈ a ∧ 7 ∈ b ∧ (∀ v ∈ a, v ∉ b) ∧ (∀ v ∈ a, v < 18) ∧ (∀ v ∈ b, v < 18) ∧ closedSide d a ∧ closedSide d b)
  | .split v s y n => valid y (restrict d v (fun w => w ∈ s)) &&
      valid n (restrict d v (fun w => w ∉ s))

private theorem sound {g : Graph} (baseSub : ∀ v w, w ∈ base.getD v [] → w ∈ g v)
    (t : Cert) (d : Graph) (ok : valid t d = true)
    (avail : ∀ v, v < 18 → ∃ w ∈ d v, w ∈ g v) : Walks g := by
  induction t generalizing d with
  | leaf a b =>
    obtain ⟨ha, hb, dis, ba, bb, ca, cb⟩ := of_decide_eq_true ok
    have close (s : List ℕ) (c : closedSide d s) (bound : ∀ v ∈ s, v < 18) :
        ∀ v ∈ s, ∃ w ∈ s, w ∈ g v := by
      intro v hv
      rcases c v hv with ⟨w, hw, he⟩ | hs
      · exact ⟨w, hw, baseSub v w he⟩
      · obtain ⟨w, hw, he⟩ := avail v (bound v hv)
        exact ⟨w, hs w hw, he⟩
    obtain ⟨p, hp, ps, pe⟩ := walk (g := g) ha (close a ca ba)
    obtain ⟨q, hq, qs, qe⟩ := walk (g := g) hb (close b cb bb)
    exact ⟨p,q,hp,hq,fun i => ⟨pe i, qe i⟩,fun i j h => dis _ (ps i) (h ▸ qs j)⟩
  | split v s y n iy ino =>
    obtain ⟨hy, hn⟩ := Bool.and_eq_true_iff.mp ok
    by_cases h : ∃ w ∈ d v, w ∈ g v ∧ w ∈ s
    · apply iy _ hy
      intro u hu
      by_cases e : u = v
      · subst u
        obtain ⟨w, hw, he, hs⟩ := h
        exact ⟨w, by simp [restrict, hw, hs], he⟩
      · simpa [restrict, e] using avail u hu
    · apply ino _ hn
      intro u hu
      obtain ⟨w, hw, he⟩ := avail u hu
      by_cases e : u = v
      · subst u
        have hs : w ∉ s := fun hm => h ⟨w, hw, he, hm⟩
        exact ⟨w, by simp [restrict, hw, hs], he⟩
      · exact ⟨w, by simpa [restrict, e] using hw, he⟩

private def initial (v : ℕ) : List ℕ :=
  (List.range 18).filter (fun w => w ≠ v ∧ w ∉ base.getD v [])

private def certificate : Cert :=
  (.split 17 [2, 4, 6, 8, 9, 10, 13, 15, 16, 17]
    (.leaf [2, 4, 6, 8, 9, 10, 13, 15, 16, 17] [0, 1, 3, 5, 7, 11, 12, 14])
    (.split 12 [1, 4, 6, 8, 11, 12, 13, 15, 16, 17]
    (.leaf [1, 4, 6, 8, 11, 12, 13, 15, 16, 17] [0, 2, 3, 5, 7, 9, 10, 14])
    (.split 16 [0, 1, 2, 4, 6, 9, 10, 13, 15, 16]
    (.leaf [0, 1, 2, 4, 6, 9, 10, 13, 15, 16] [3, 5, 7, 8, 11, 12, 14, 17])
    (.split 8 [2, 4, 6, 8, 9, 10, 13, 15, 16]
    (.leaf [2, 4, 6, 8, 9, 10, 13, 15, 16] [0, 1, 3, 5, 7, 11, 12, 14, 17])
    (.split 10 [0, 3, 5, 7, 9, 10, 11, 12, 14]
    (.leaf [1, 2, 4, 6, 8, 13, 15, 16, 17] [0, 3, 5, 7, 9, 10, 11, 12, 14])
    (.split 11 [1, 4, 6, 8, 11, 13, 15, 16, 17]
    (.leaf [1, 4, 6, 8, 11, 13, 15, 16, 17] [0, 2, 3, 5, 7, 9, 10, 12, 14])
    (.split 15 [0, 1, 2, 4, 6, 9, 10, 13, 15]
    (.leaf [0, 1, 2, 4, 6, 9, 10, 13, 15] [3, 5, 7, 8, 11, 12, 14, 16, 17])
    (.split 7 [1, 3, 5, 7, 11, 12, 14, 17]
    (.leaf [0, 2, 4, 6, 8, 9, 10, 13, 15, 16] [1, 3, 5, 7, 11, 12, 14, 17])
    (.split 13 [0, 2, 5, 7, 9, 10, 13, 14]
    (.leaf [1, 3, 4, 6, 8, 11, 12, 15, 16, 17] [0, 2, 5, 7, 9, 10, 13, 14])
    (.split 1 [1, 4, 6, 8, 13, 15, 16, 17]
    (.leaf [1, 4, 6, 8, 13, 15, 16, 17] [0, 2, 3, 5, 7, 9, 10, 11, 12, 14])
    (.split 9 [0, 3, 5, 7, 9, 11, 12, 14]
    (.leaf [1, 2, 4, 6, 8, 10, 13, 15, 16, 17] [0, 3, 5, 7, 9, 11, 12, 14])
    (.split 6 [0, 1, 2, 4, 6, 9, 10, 13]
    (.leaf [0, 1, 2, 4, 6, 9, 10, 13] [3, 5, 7, 8, 11, 12, 14, 15, 16, 17])
    (.split 0 [0, 3, 5, 7, 11, 12, 14]
    (.leaf [1, 2, 4, 6, 8, 9, 10, 13, 15, 16, 17] [0, 3, 5, 7, 11, 12, 14])
    (.split 2 [0, 2, 5, 7, 9, 10, 14]
    (.leaf [1, 3, 4, 6, 8, 11, 12, 13, 15, 16, 17] [0, 2, 5, 7, 9, 10, 14])
    (.split 4 [0, 1, 2, 4, 9, 10, 13]
    (.leaf [0, 1, 2, 4, 9, 10, 13] [3, 5, 6, 7, 8, 11, 12, 14, 15, 16, 17])
    (.split 4 [3, 4, 14]
    (.leaf [3, 4, 14] [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17])
    (.split 5 [3, 4, 5, 14]
    (.leaf [3, 4, 5, 14] [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17])
    (.split 16 [2, 3, 4, 6, 13, 15, 16]
    (.leaf [2, 3, 4, 6, 13, 15, 16] [0, 1, 5, 7, 8, 9, 10, 11, 12, 14, 17])
    (.split 16 [2, 4, 6, 11, 13, 15, 16]
    (.leaf [2, 4, 6, 11, 13, 15, 16] [0, 1, 3, 5, 7, 8, 9, 10, 12, 14, 17])
    (.split 16 [2, 4, 6, 12, 13, 15, 16]
    (.leaf [2, 4, 6, 12, 13, 15, 16] [0, 1, 3, 5, 7, 8, 9, 10, 11, 14, 17])
    (.split 16 [0, 2, 4, 6, 9, 10, 13, 15, 16, 17]
    (.leaf [0, 2, 4, 6, 9, 10, 13, 15, 16, 17] [1, 3, 5, 7, 8, 11, 12, 14])
    (.split 3 [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 17]
    (.leaf [4, 5, 6, 14, 15, 16] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 17])
    (.split 12 [0, 1, 7, 8, 9, 10, 11, 12, 17]
    (.leaf [2, 3, 4, 5, 6, 13, 14, 15, 16] [0, 1, 7, 8, 9, 10, 11, 12, 17])
    (.split 13 [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 17]
    (.leaf [3, 4, 5, 6, 14, 15, 16] [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 17])
    (.split 11 [0, 1, 7, 8, 9, 10, 11, 17]
    (.leaf [2, 3, 4, 5, 6, 12, 13, 14, 15, 16] [0, 1, 7, 8, 9, 10, 11, 17])
    (.split 4 [1, 3, 4, 8, 11, 12, 17]
    (.leaf [1, 3, 4, 8, 11, 12, 17] [0, 2, 5, 6, 7, 9, 10, 13, 14, 15, 16])
    (.split 2 [0, 1, 2, 7, 8, 9, 10, 11, 12, 17]
    (.leaf [3, 4, 5, 6, 13, 14, 15, 16] [0, 1, 2, 7, 8, 9, 10, 11, 12, 17])
    (.split 1 [0, 1, 7, 8, 9, 10, 17]
    (.leaf [2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [0, 1, 7, 8, 9, 10, 17])
    (.split 5 [1, 3, 4, 5, 8, 11, 12, 14, 17]
    (.leaf [1, 3, 4, 5, 8, 11, 12, 14, 17] [0, 2, 6, 7, 9, 10, 13, 15, 16])
    (.split 13 [0, 2, 7, 9, 10, 13, 16]
    (.leaf [1, 3, 4, 5, 6, 8, 11, 12, 14, 15, 17] [0, 2, 7, 9, 10, 13, 16])
    (.split 13 [0, 2, 7, 9, 10, 13, 15]
    (.leaf [1, 3, 4, 5, 6, 8, 11, 12, 14, 16, 17] [0, 2, 7, 9, 10, 13, 15])
    (.split 4 [1, 3, 4, 8, 11, 12, 15, 16, 17]
    (.leaf [1, 3, 4, 8, 11, 12, 15, 16, 17] [0, 2, 5, 6, 7, 9, 10, 13, 14])
    (.split 10 [0, 7, 8, 9, 10, 17]
    (.leaf [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [0, 7, 8, 9, 10, 17])
    (.split 5 [1, 3, 4, 5, 8, 11, 12, 14, 15, 16, 17]
    (.leaf [1, 3, 4, 5, 8, 11, 12, 14, 15, 16, 17] [0, 2, 6, 7, 9, 10, 13])
    (.split 3 [1, 3, 6, 7, 8, 11, 12, 15, 16, 17]
    (.leaf [0, 2, 4, 5, 9, 10, 13, 14] [1, 3, 6, 7, 8, 11, 12, 15, 16, 17])
    (.split 14 [1, 3, 6, 7, 8, 11, 12, 14, 15, 16, 17]
    (.leaf [0, 2, 4, 5, 9, 10, 13] [1, 3, 6, 7, 8, 11, 12, 14, 15, 16, 17])
    (.split 16 [4, 5, 6, 15, 16]
    (.leaf [4, 5, 6, 15, 16] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 17])
    (.leaf [4, 6, 14, 15, 16] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 17]))))))))))))))))))))))))))))))))))))))

private theorem checked : valid certificate initial = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_29456_aux

open PEqualNP.Outside.L_lib_29456_aux in
theorem PEqualNP.Outside.L_lib_29456 : (
  let N : List (List ℕ) := [[1, 9], [2, 11], [3, 13], [4, 14], [5, 6], [6, 7], [7, 15], [0, 8], [0, 17], [1, 10], [1, 2], [2, 12], [2, 3], [3, 4], [4, 5], [7, 16], [7, 8], [0, 1]]
  ∀ M : List (List ℕ), M.length = 18 →
    (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ h
  refine sound (g := fun v => M.getD v []) ?_ certificate initial checked ?_
  · intro v w hw
    by_cases hv : v < 18
    · exact (h v hv).1 w hw
    · have hl : base.length ≤ v := by change 18 ≤ v; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl] at hw
  · intro v hv
    obtain ⟨_, bound, card⟩ := h v hv
    suffices ex : ∃ w ∈ M.getD v [], w < 18 ∧ w ≠ v ∧ w ∉ base.getD v [] by
      obtain ⟨w, he, hw, hn, hx⟩ := ex
      exact ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hw, by simp only [decide_eq_true_eq]; exact ⟨hn, hx⟩⟩, he⟩
    by_contra! bad
    have sub : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset := by
      intro w hw
      have he := List.mem_toFinset.mp hw
      exact List.mem_toFinset.mpr (bad w he (bound w he).1 (bound w he).2)
    have small : (base.getD v []).toFinset.card ≤ 2 := by
      interval_cases v <;> decide
    exact (by omega : ¬ 3 ≤ 2) (card.trans ((Finset.card_le_card sub).trans small))
