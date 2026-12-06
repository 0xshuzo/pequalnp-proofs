import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29728_aux

private abbrev base : List (List ℕ) :=
  [[7, 8, 9], [2, 3], [10, 11], [2, 4], [5, 12], [6, 13], [14, 15], [1, 3, 8, 9], [1, 3, 9], [1, 3], [4, 5, 11], [4, 5], [5, 6], [0, 6], [0, 1, 15], [0, 1]]

private abbrev Graph := ℕ → List ℕ

private def Walks (g : Graph) :=
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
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
  | .leaf a b => decide (0 ∈ a ∧ 3 ∈ b ∧ (∀ v ∈ a, v ∉ b) ∧ (∀ v ∈ a, v < 16) ∧ (∀ v ∈ b, v < 16) ∧ closedSide d a ∧ closedSide d b)
  | .split v s y n => valid y (restrict d v (fun w => w ∈ s)) &&
      valid n (restrict d v (fun w => w ∉ s))

private theorem sound {g : Graph} (baseSub : ∀ v w, w ∈ base.getD v [] → w ∈ g v)
    (t : Cert) (d : Graph) (ok : valid t d = true)
    (avail : ∀ v, v < 16 → ∃ w ∈ d v, w ∈ g v) : Walks g := by
  induction t generalizing d with
  | leaf a b =>
    obtain ⟨ha, hb, dis, ba, bb, ca, cb⟩ := of_decide_eq_true ok
    have close (s : List ℕ) (c : closedSide d s) (bound : ∀ v ∈ s, v < 16) :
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
  if (base.getD v []).length > 2 then base.getD v [] else
    (List.range 16).filter (fun w => w ≠ v ∧ w ∉ base.getD v [])

private def certificate : Cert :=
  (.split 9 [0, 2, 5, 7, 8, 9, 10, 11, 13, 14]
    (.leaf [0, 2, 5, 7, 8, 9, 10, 11, 13, 14] [1, 3, 4, 6, 12, 15])
    (.split 13 [1, 2, 3, 5, 7, 8, 10, 11, 13, 14]
    (.leaf [0, 4, 6, 9, 12, 15] [1, 2, 3, 5, 7, 8, 10, 11, 13, 14])
    (.split 15 [3, 4, 6, 8, 9, 11, 12, 14, 15]
    (.leaf [0, 1, 2, 5, 7, 10, 13] [3, 4, 6, 8, 9, 11, 12, 14, 15])
    (.split 5 [1, 2, 3, 5, 7, 8, 10, 11, 14]
    (.leaf [0, 4, 6, 9, 12, 13, 15] [1, 2, 3, 5, 7, 8, 10, 11, 14])
    (.split 11 [1, 2, 3, 7, 8, 10, 11, 14]
    (.leaf [0, 4, 5, 6, 9, 12, 13, 15] [1, 2, 3, 7, 8, 10, 11, 14])
    (.split 9 [0, 5, 6, 9, 12, 13, 15]
    (.split 4 [1, 2, 3, 4, 7, 8, 10, 11, 14]
    (.leaf [0, 5, 6, 9, 12, 13, 15] [1, 2, 3, 4, 7, 8, 10, 11, 14])
    (.split 6 [3, 4, 6, 8, 9, 11, 12]
    (.leaf [0, 1, 2, 5, 7, 10, 13, 14, 15] [3, 4, 6, 8, 9, 11, 12])
    (.split 12 [1, 2, 3, 4, 7, 8, 10, 11, 12, 14]
    (.split 9 [0, 5, 6, 9, 13, 15]
    (.leaf [0, 5, 6, 9, 13, 15] [1, 2, 3, 4, 7, 8, 10, 11, 12, 14])
    (.split 12 [0, 4, 7, 8, 9, 10, 12, 14]
    (.leaf [0, 4, 7, 8, 9, 10, 12, 14] [1, 2, 3, 5, 6, 11, 13, 15])
    (.split 12 [2, 3, 4, 11, 12]
    (.split 1 [0, 1, 5, 6, 7, 8, 9, 10, 13, 14, 15]
    (.leaf [0, 1, 5, 6, 7, 8, 9, 10, 13, 14, 15] [2, 3, 4, 11, 12])
    (.split 12 [3, 4, 8, 9, 11, 12]
    (.leaf [0, 1, 2, 5, 6, 7, 10, 13, 14, 15] [3, 4, 8, 9, 11, 12])
    (.split 11 [0, 2, 9, 11, 12, 13, 15]
    (.leaf [0, 2, 9, 11, 12, 13, 15] [1, 3, 4, 5, 6, 7, 8, 10, 14])
    (.leaf [0, 4, 5, 9, 12, 13] [1, 2, 3, 6, 7, 8, 10, 11, 14, 15]))))
    (.split 2 [1, 2, 3, 6, 7, 8, 14, 15]
    (.leaf [0, 4, 5, 9, 10, 11, 12, 13] [1, 2, 3, 6, 7, 8, 14, 15])
    (.split 1 [0, 1, 4, 8, 9, 11, 12, 14]
    (.leaf [0, 1, 4, 8, 9, 11, 12, 14] [2, 3, 5, 6, 7, 10, 13, 15])
    (.split 13 [1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 15]
    (.leaf [0, 6, 9, 12, 14] [1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 15])
    (.split 1 [0, 1, 6, 7, 14, 15]
    (.leaf [0, 1, 6, 7, 14, 15] [2, 3, 4, 5, 8, 9, 10, 11, 12, 13])
    (.split 11 [0, 1, 2, 6, 7, 11, 14, 15]
    (.leaf [0, 1, 2, 6, 7, 11, 14, 15] [3, 4, 5, 8, 9, 10, 12, 13])
    (.split 15 [3, 4, 5, 6, 7, 8, 10, 14, 15]
    (.leaf [0, 1, 2, 9, 11, 12, 13] [3, 4, 5, 6, 7, 8, 10, 14, 15])
    (.split 15 [2, 3, 4, 6, 8, 9, 11, 12, 14, 15]
    (.leaf [0, 1, 5, 7, 10, 13] [2, 3, 4, 6, 8, 9, 11, 12, 14, 15])
    (.split 11 [0, 1, 2, 9, 11, 12]
    (.leaf [0, 1, 2, 9, 11, 12] [3, 4, 5, 6, 7, 8, 10, 13, 14, 15])
    (.leaf [0, 4, 5, 9, 12, 15] [1, 2, 3, 6, 7, 8, 10, 11, 13, 14]))))))))))))
    (.split 9 [0, 9, 12, 13, 15]
    (.leaf [0, 9, 12, 13, 15] [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14])
    (.split 13 [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 15]
    (.leaf [0, 6, 9, 14] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 15])
    (.split 1 [0, 1, 4, 6, 7, 8, 10, 12, 14, 15]
    (.leaf [0, 1, 4, 6, 7, 8, 10, 12, 14, 15] [2, 3, 5, 9, 11, 13])
    (.split 11 [0, 1, 2, 6, 7, 11, 12, 14, 15]
    (.leaf [0, 1, 2, 6, 7, 11, 12, 14, 15] [3, 4, 5, 8, 9, 10, 13])
    (.split 2 [0, 1, 2, 6, 7, 8, 12, 14, 15]
    (.leaf [0, 1, 2, 6, 7, 8, 12, 14, 15] [3, 4, 5, 9, 10, 11, 13])
    (.split 15 [2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15]
    (.split 1 [0, 1, 9, 11, 13]
    (.leaf [0, 1, 9, 11, 13] [2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15])
    (.leaf [0, 1, 4, 5, 6, 7, 12, 14, 15] [2, 3, 8, 9, 10, 11, 13]))
    (.split 12 [3, 4, 8, 9, 11, 12, 13, 15]
    (.leaf [0, 1, 2, 5, 6, 7, 10, 14] [3, 4, 8, 9, 11, 12, 13, 15])
    (.split 3 [3, 5, 6, 8, 9, 11, 13, 14, 15]
    (.leaf [0, 1, 2, 4, 7, 10, 12] [3, 5, 6, 8, 9, 11, 13, 14, 15])
    (.split 4 [3, 4, 8, 9, 11, 13, 15]
    (.leaf [0, 1, 2, 5, 6, 7, 10, 12, 14] [3, 4, 8, 9, 11, 13, 15])
    (.split 3 [3, 5, 7, 9, 10, 12, 13, 15]
    (.leaf [0, 1, 2, 4, 6, 8, 11, 14] [3, 5, 7, 9, 10, 12, 13, 15])
    (.split 5 [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 15]
    (.leaf [0, 6, 9, 13, 14] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 15])
    (.leaf [0, 1, 2, 5, 9, 10] [3, 4, 6, 7, 8, 11, 12, 13, 14, 15])))))))))))))))
    (.split 2 [1, 2, 3, 6, 7, 8, 12, 14, 15]
    (.leaf [0, 4, 5, 9, 10, 11, 13] [1, 2, 3, 6, 7, 8, 12, 14, 15])
    (.split 12 [0, 4, 7, 8, 9, 10, 12, 13, 14]
    (.leaf [0, 4, 7, 8, 9, 10, 12, 13, 14] [1, 2, 3, 5, 6, 11, 15])
    (.split 3 [1, 3, 6, 7, 8, 12, 14, 15]
    (.leaf [0, 2, 4, 5, 9, 10, 11, 13] [1, 3, 6, 7, 8, 12, 14, 15])
    (.split 4 [0, 4, 7, 8, 9, 10, 13, 14]
    (.leaf [0, 4, 7, 8, 9, 10, 13, 14] [1, 2, 3, 5, 6, 11, 12, 15])
    (.split 11 [1, 2, 3, 6, 7, 8, 10, 11, 12, 14, 15]
    (.leaf [0, 4, 5, 9, 13] [1, 2, 3, 6, 7, 8, 10, 11, 12, 14, 15])
    (.split 15 [3, 4, 5, 6, 7, 8, 10, 12, 14, 15]
    (.leaf [0, 1, 2, 9, 11, 13] [3, 4, 5, 6, 7, 8, 10, 12, 14, 15])
    (.split 6 [3, 4, 5, 6, 7, 8, 10, 12]
    (.leaf [0, 1, 2, 9, 11, 13, 14, 15] [3, 4, 5, 6, 7, 8, 10, 12])
    (.split 12 [2, 3, 4, 11, 12]
    (.split 1 [0, 1, 5, 6, 7, 8, 9, 10, 13, 14, 15]
    (.leaf [0, 1, 5, 6, 7, 8, 9, 10, 13, 14, 15] [2, 3, 4, 11, 12])
    (.split 12 [3, 4, 8, 9, 11, 12]
    (.leaf [0, 1, 2, 5, 6, 7, 10, 13, 14, 15] [3, 4, 8, 9, 11, 12])
    (.split 3 [1, 3, 5, 6, 7, 8, 11, 13, 14, 15]
    (.leaf [0, 2, 4, 9, 10, 12] [1, 3, 5, 6, 7, 8, 11, 13, 14, 15])
    (.split 13 [2, 3, 5, 8, 9, 10, 13, 15]
    (.leaf [0, 1, 4, 6, 7, 11, 12, 14] [2, 3, 5, 8, 9, 10, 13, 15])
    (.split 11 [0, 1, 2, 6, 9, 11, 14, 15]
    (.leaf [0, 1, 2, 6, 9, 11, 14, 15] [3, 4, 5, 7, 8, 10, 12, 13])
    (.leaf [0, 4, 5, 9, 12, 15] [1, 2, 3, 6, 7, 8, 10, 11, 13, 14]))))))
    (.split 12 [0, 4, 9, 12, 15]
    (.leaf [0, 4, 9, 12, 15] [1, 2, 3, 5, 6, 7, 8, 10, 11, 13, 14])
    (.split 1 [0, 1, 4, 7, 8, 9, 10, 12, 14]
    (.leaf [0, 1, 4, 7, 8, 9, 10, 12, 14] [2, 3, 5, 6, 11, 13, 15])
    (.split 5 [3, 4, 5, 7, 8, 10, 12]
    (.leaf [0, 1, 2, 6, 9, 11, 13, 14, 15] [3, 4, 5, 7, 8, 10, 12])
    (.split 4 [2, 3, 4, 8, 9, 10, 11]
    (.split 1 [0, 1, 5, 6, 7, 12, 13, 14, 15]
    (.leaf [0, 1, 5, 6, 7, 12, 13, 14, 15] [2, 3, 4, 8, 9, 10, 11])
    (.leaf [0, 1, 4, 7, 11, 12] [2, 3, 5, 6, 8, 9, 10, 13, 14, 15]))
    (.split 15 [3, 4, 6, 7, 8, 11, 12, 13, 14, 15]
    (.split 5 [0, 1, 2, 5, 9, 10]
    (.leaf [0, 1, 2, 5, 9, 10] [3, 4, 6, 7, 8, 11, 12, 13, 14, 15])
    (.leaf [0, 4, 6, 9, 12, 13, 14] [1, 2, 3, 5, 7, 8, 10, 11, 15]))
    (.split 1 [0, 1, 5, 7, 11, 13]
    (.leaf [0, 1, 5, 7, 11, 13] [2, 3, 4, 6, 8, 9, 10, 12, 14, 15])
    (.split 13 [2, 3, 4, 5, 8, 9, 10, 11, 12, 13]
    (.leaf [0, 1, 6, 7, 14, 15] [2, 3, 4, 5, 8, 9, 10, 11, 12, 13])
    (.leaf [0, 4, 6, 9, 12, 14] [1, 2, 3, 5, 7, 8, 10, 11, 13, 15]))))))))))))))))))))))

private theorem checked : valid certificate initial = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_29728_aux

open PEqualNP.Outside.L_lib_29728_aux in
theorem PEqualNP.Outside.L_lib_29728 : (
  let N : List (List ℕ) := [[7, 8, 9], [2, 3], [10, 11], [2, 4], [5, 12], [6, 13], [14, 15], [1, 3, 8, 9], [1, 3, 9], [1, 3], [4, 5, 11], [4, 5], [5, 6], [0, 6], [0, 1, 15], [0, 1]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ h
  refine sound (g := fun v => M.getD v []) ?_ certificate initial checked ?_
  · intro v w hw
    by_cases hv : v < 16
    · exact (h v hv).1 w hw
    · have hl : base.length ≤ v := by change 16 ≤ v; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl] at hw
  · intro v hv
    obtain ⟨_, bound, card⟩ := h v hv
    unfold initial
    split
    · rename_i large
      cases e : base.getD v [] with
      | nil => rw [e] at large; exact False.elim ((by decide : ¬ (2 < ([] : List ℕ).length)) large)
      | cons w ws =>
        have hw : w ∈ base.getD v [] := by rw [e]; exact List.mem_cons_self
        exact ⟨w, by simp, (h v hv).1 w hw⟩
    rename_i short
    suffices ex : ∃ w ∈ M.getD v [], w < 16 ∧ w ≠ v ∧ w ∉ base.getD v [] by
      obtain ⟨w, he, hw, hn, hx⟩ := ex
      exact ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hw, by simp only [decide_eq_true_eq]; exact ⟨hn, hx⟩⟩, he⟩
    by_contra! bad
    have sub : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset := by
      intro w hw
      have he := List.mem_toFinset.mp hw
      exact List.mem_toFinset.mpr (bad w he (bound w he).1 (bound w he).2)
    have small : (base.getD v []).toFinset.card ≤ 2 := by
      exact (List.toFinset_card_le _).trans (by omega)
    exact (by omega : ¬ 3 ≤ 2) (card.trans ((Finset.card_le_card sub).trans small))
