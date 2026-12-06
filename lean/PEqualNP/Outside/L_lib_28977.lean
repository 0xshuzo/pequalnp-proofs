import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28977_aux

private abbrev base : List (List ℕ) :=
  [[5, 6], [2, 3], [7, 8], [0, 4], [0, 9], [1, 2, 6], [1, 2], [3, 4, 8], [3, 4], [0, 1]]

private abbrev Graph := ℕ → List ℕ

private def Walks (g : Graph) :=
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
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
  | split (v w : ℕ) (yes no : Cert)
  | dead (v : ℕ)

private def add (g : Graph) (v w : ℕ) : Graph :=
  fun u => if u = v then w :: g u else g u

private def valid (t : Cert) (lo ban : Graph) : Bool :=
  match t with
  | .leaf a b => decide (3 ∈ a ∧ 5 ∈ b ∧ (∀ v ∈ a, v ∉ b) ∧
      (∀ v ∈ a, ∃ w ∈ a, w ∈ lo v) ∧ (∀ v ∈ b, ∃ w ∈ b, w ∈ lo v))
  | .split v w yes no => valid yes (add lo v w) ban && valid no lo (add ban v w)
  | .dead v => decide (v < 10 ∧ v ≠ 5 ∧ v ≠ 7 ∧
      ∀ w ∈ List.range 10, w ≠ v → w ∉ base.getD v [] → w ∈ ban v)

private theorem sound {g : Graph}
    (extra : ∀ v, v < 10 → v ≠ 5 → v ≠ 7 → ∃ w ∈ g v, w < 10 ∧ w ≠ v ∧ w ∉ base.getD v [])
    (t : Cert) (lo ban : Graph) (ok : valid t lo ban = true)
    (hl : ∀ v w, w ∈ lo v → w ∈ g v) (hb : ∀ v w, w ∈ ban v → w ∉ g v) :
    Walks g := by
  induction t generalizing lo ban with
  | leaf a b =>
    obtain ⟨ha, hb', hd, ca, cb⟩ := of_decide_eq_true ok
    obtain ⟨p, hp, ps, pe⟩ := walk (g := g) ha (fun v hv => by
      obtain ⟨w, hw, he⟩ := ca v hv
      exact ⟨w, hw, hl v w he⟩)
    obtain ⟨q, hq, qs, qe⟩ := walk (g := g) hb' (fun v hv => by
      obtain ⟨w, hw, he⟩ := cb v hv
      exact ⟨w, hw, hl v w he⟩)
    exact ⟨p,q,hp,hq,fun i => ⟨pe i, qe i⟩,fun i j h => hd _ (ps i) (h ▸ qs j)⟩
  | split v w yes no iy ino =>
    obtain ⟨hy, hn⟩ := Bool.and_eq_true_iff.mp ok
    by_cases e : w ∈ g v
    · apply iy _ _ hy _ hb
      intro u z hz
      by_cases h : u = v
      · subst u
        simp [add] at hz
        exact hz.elim (fun he => he.symm ▸ e) (hl v z)
      · exact hl u z (by simpa [add, h] using hz)
    · apply ino _ _ hn hl
      intro u z hz
      by_cases h : u = v
      · subst u
        simp [add] at hz
        exact hz.elim (fun he => he.symm ▸ e) (hb v z)
      · exact hb u z (by simpa [add, h] using hz)
  | dead v =>
    obtain ⟨hv, h5, h7, hall⟩ := of_decide_eq_true ok
    obtain ⟨w, he, hw, hn, hx⟩ := extra v hv h5 h7
    exact False.elim (hb v w (hall w (List.mem_range.mpr hw) hn hx) he)

private def certificate : Cert :=
  (.split 9 2 (.leaf [3, 0, 6, 1] [5, 2, 7, 4, 9])
    (.split 9 3 (.split 1 0 (.leaf [3, 4, 9] [5, 1, 0])
    (.split 1 4 (.leaf [3, 0, 6, 2, 7] [5, 1, 4, 9])
    (.split 1 5 (.leaf [3, 0, 6, 2, 7] [5, 1])
    (.split 1 6 (.leaf [3, 4, 9] [5, 1, 6])
    (.split 1 7 (.leaf [3, 0, 6, 2, 8] [5, 1, 7, 4, 9])
    (.split 1 8 (.leaf [3, 0, 6, 2, 7] [5, 1, 8, 4, 9])
    (.split 1 9 (.leaf [3, 0, 6, 2, 7] [5, 1, 9])
    (.dead 1))))))))
    (.split 9 4 (.leaf [3, 0, 6, 1] [5, 2, 7, 4, 9])
    (.split 9 5 (.leaf [3, 0, 6, 1] [5, 2, 7, 4, 9])
    (.split 9 6 (.split 1 0 (.leaf [3, 4, 9, 6, 2, 7] [5, 1, 0])
    (.split 1 4 (.leaf [3, 0, 6, 2, 7] [5, 1, 4, 9])
    (.split 1 5 (.leaf [3, 0, 6, 2, 7] [5, 1])
    (.split 1 6 (.split 0 1 (.leaf [3, 0, 1] [5, 2, 7, 4, 9, 6])
    (.split 0 2 (.leaf [3, 0, 2, 7] [5, 1, 6])
    (.split 0 3 (.leaf [3, 0] [5, 1, 2, 7, 4, 9])
    (.split 0 4 (.leaf [3, 0, 4] [5, 1, 6])
    (.split 0 7 (.leaf [3, 0, 7] [5, 1, 2, 8, 4, 9])
    (.split 0 8 (.leaf [3, 0, 8] [5, 1, 2, 7, 4, 9])
    (.split 0 9 (.leaf [3, 0, 9] [5, 1, 6])
    (.dead 0))))))))
    (.split 1 7 (.leaf [3, 0, 6, 2, 8] [5, 1, 7, 4, 9])
    (.split 1 8 (.leaf [3, 0, 6, 2, 7] [5, 1, 8, 4, 9])
    (.split 1 9 (.leaf [3, 0, 6, 2, 7] [5, 1, 9])
    (.dead 1))))))))
    (.split 9 7 (.leaf [3, 0, 6, 1] [5, 2, 7, 4, 9])
    (.split 9 8 (.leaf [3, 0, 6, 1] [5, 2, 7, 4, 9, 8])
    (.dead 9))))))))

private theorem checked : valid certificate (fun v => base.getD v []) (fun _ => []) = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28977_aux

open PEqualNP.Outside.L_lib_28977_aux in
theorem PEqualNP.Outside.L_lib_28977 : (
  let N : List (List ℕ) := [[5, 6], [2, 3], [7, 8], [0, 4], [0, 9], [1, 2, 6], [1, 2], [3, 4, 8], [3, 4], [0, 1]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ h
  refine sound (g := fun v => M.getD v []) ?_ certificate _ _ checked ?_ ?_
  · intro v hv h5 h7
    obtain ⟨_, bound, card⟩ := h v hv
    by_contra! bad
    have sub : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset := by
      intro w hw
      have he := List.mem_toFinset.mp hw
      exact List.mem_toFinset.mpr (bad w he (bound w he).1 (bound w he).2)
    have small : (base.getD v []).toFinset.card ≤ 2 := by
      interval_cases v <;> first | decide | exact (h5 rfl).elim | exact (h7 rfl).elim
    exact (by omega : ¬ 3 ≤ 2) (card.trans ((Finset.card_le_card sub).trans small))
  · intro v w hw
    by_cases hv : v < 10
    · exact (h v hv).1 w hw
    · have hl : base.length ≤ v := by change 10 ≤ v; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl] at hw
  · simp
