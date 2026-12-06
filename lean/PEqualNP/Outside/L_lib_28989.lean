import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28989_aux

private abbrev base : List (List ℕ) :=
  [[3, 4], [5, 7], [0, 8], [4, 6], [1, 9], [0, 2, 7], [1, 4], [0, 2], [0, 3], [1, 2]]

private abbrev Graph := ℕ → List ℕ

private def Walks (g : Graph) :=
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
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
  | .leaf a b => decide (0 ∈ a ∧ 6 ∈ b ∧ (∀ v ∈ a, v ∉ b) ∧
      (∀ v ∈ a, ∃ w ∈ a, w ∈ lo v) ∧ (∀ v ∈ b, ∃ w ∈ b, w ∈ lo v))
  | .split v w yes no => valid yes (add lo v w) ban && valid no lo (add ban v w)
  | .dead v => decide (v < 10 ∧ v ≠ 5 ∧
      ∀ w ∈ List.range 10, w ≠ v → w ∉ base.getD v [] → w ∈ ban v)

private theorem sound {g : Graph}
    (extra : ∀ v, v < 10 → v ≠ 5 → ∃ w ∈ g v, w < 10 ∧ w ≠ v ∧ w ∉ base.getD v [])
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
    obtain ⟨hv, h5, hall⟩ := of_decide_eq_true ok
    obtain ⟨w, he, hw, hn, hx⟩ := extra v hv h5
    exact False.elim (hb v w (hall w (List.mem_range.mpr hw) hn hx) he)

private def certificate : Cert :=
  (.split 6 0 (.split 7 1 (.leaf [0, 3, 4, 9, 2] [6, 1, 5, 7])
    (.split 7 3 (.leaf [0, 4, 9, 2] [6, 1, 5, 7, 3])
    (.split 7 4 (.split 0 1 (.leaf [0, 1, 5] [6, 4, 9, 2, 8, 3])
    (.split 0 2 (.leaf [0, 2] [6, 1, 5, 7, 4])
    (.split 0 5 (.leaf [0, 5] [6, 1, 7, 2, 8, 3, 4])
    (.split 0 6 (.split 3 0 (.leaf [0, 3] [6, 1, 5, 7, 4])
    (.split 3 1 (.split 8 1 (.split 9 0 (.leaf [0, 3, 4, 9] [6, 1, 5, 2, 8])
    (.split 9 3 (.leaf [0, 3, 4, 9] [6, 1, 5, 2, 8])
    (.split 9 4 (.leaf [0, 3, 4, 9] [6, 1, 5, 2, 8])
    (.split 9 5 (.leaf [0, 3, 4, 9, 5] [6, 1, 7, 2, 8])
    (.split 9 6 (.leaf [0, 3, 1, 5] [6, 4, 9])
    (.split 9 7 (.leaf [0, 3, 4, 9, 7] [6, 1, 5, 2, 8])
    (.split 9 8 (.split 2 1 (.leaf [0, 3, 4, 9, 8] [6, 1, 5, 2])
    (.split 2 3 (.leaf [0, 4, 9, 8] [6, 1, 5, 2, 3])
    (.split 2 4 (.leaf [0, 3, 1, 5] [6, 4, 9, 2])
    (.split 2 5 (.leaf [0, 3, 4, 9, 8] [6, 1, 5, 2])
    (.split 2 6 (.leaf [0, 3, 4, 9, 8] [6, 1, 5, 2])
    (.split 2 7 (.leaf [0, 3, 4, 9, 8] [6, 1, 5, 2, 7])
    (.split 2 9 (.leaf [0, 3, 1, 5] [6, 4, 9, 2])
    (.dead 2))))))))
    (.dead 9))))))))
    (.split 8 2 (.leaf [0, 3, 1, 5] [6, 4, 9, 2, 8])
    (.split 8 4 (.leaf [0, 3, 1, 5] [6, 4, 9, 2, 8])
    (.split 8 5 (.leaf [0, 3, 1, 7] [6, 4, 9, 2, 8, 5])
    (.split 8 6 (.leaf [0, 3, 1, 5] [6, 4, 9, 2, 8])
    (.split 8 7 (.leaf [0, 3, 1, 5] [6, 4, 9, 2, 8, 7])
    (.split 8 9 (.leaf [0, 3, 1, 5] [6, 4, 9, 2, 8])
    (.dead 8))))))))
    (.split 3 2 (.leaf [0, 3, 2] [6, 1, 5, 7, 4])
    (.split 3 5 (.leaf [0, 3, 5] [6, 1, 7, 4])
    (.split 3 7 (.split 8 1 (.leaf [0, 3, 7] [6, 1, 5, 2, 8])
    (.split 8 2 (.leaf [0, 3, 7] [6, 1, 5, 2, 8])
    (.split 8 4 (.leaf [0, 3, 7] [6, 1, 5, 2, 8, 4])
    (.split 8 5 (.leaf [0, 3, 7] [6, 1, 5, 2, 8])
    (.split 8 6 (.leaf [0, 3, 7] [6, 1, 5, 2, 8])
    (.split 8 7 (.split 9 0 (.leaf [0, 3, 4, 9] [6, 1, 5, 2, 8, 7])
    (.split 9 3 (.leaf [0, 3, 4, 9] [6, 1, 5, 2, 8, 7])
    (.split 9 4 (.leaf [0, 3, 4, 9] [6, 1, 5, 2, 8, 7])
    (.split 9 5 (.leaf [0, 3, 4, 9, 5] [6, 1, 7, 2, 8])
    (.split 9 6 (.leaf [0, 3, 7] [6, 4, 9])
    (.split 9 7 (.leaf [0, 4, 9, 7] [6, 1, 5, 2, 8, 3])
    (.split 9 8 (.split 2 1 (.leaf [0, 3, 4, 9, 8] [6, 1, 5, 2])
    (.split 2 3 (.leaf [0, 4, 9, 8] [6, 1, 5, 2, 3])
    (.split 2 4 (.leaf [0, 3, 7] [6, 1, 5, 2, 4])
    (.split 2 5 (.leaf [0, 3, 4, 9, 8] [6, 1, 5, 2])
    (.split 2 6 (.leaf [0, 3, 4, 9, 8] [6, 1, 5, 2])
    (.split 2 7 (.leaf [0, 3, 4, 9, 8] [6, 1, 5, 2, 7])
    (.split 2 9 (.leaf [0, 3, 7] [6, 1, 5, 2, 9])
    (.dead 2))))))))
    (.dead 9))))))))
    (.split 8 9 (.leaf [0, 3, 7] [6, 1, 5, 2, 8, 9])
    (.dead 8))))))))
    (.split 3 8 (.leaf [0, 3, 8] [6, 1, 5, 7, 4])
    (.split 3 9 (.leaf [0, 3, 9, 2] [6, 1, 5, 7, 4])
    (.dead 3))))))))
    (.split 0 7 (.leaf [0, 7] [6, 1, 5, 2, 8, 3, 4])
    (.split 0 8 (.leaf [0, 8] [6, 1, 5, 7, 4])
    (.split 0 9 (.leaf [0, 9, 2] [6, 1, 5, 7, 4])
    (.dead 0))))))))
    (.split 7 5 (.leaf [0, 3, 4, 9, 2] [6, 1, 5, 7])
    (.split 7 6 (.leaf [0, 3, 4, 9, 2] [6, 1, 5, 7])
    (.split 7 8 (.leaf [0, 4, 9, 2] [6, 1, 5, 7, 8, 3])
    (.split 7 9 (.split 4 0 (.leaf [0, 3, 4] [6, 1, 5, 7, 9])
    (.split 4 2 (.leaf [0, 3, 4, 2] [6, 1, 5, 7, 9])
    (.split 4 3 (.leaf [0, 3, 4] [6, 1, 5, 7, 9])
    (.split 4 5 (.leaf [0, 3, 4, 5] [6, 1, 7, 9])
    (.split 4 6 (.split 3 0 (.leaf [0, 3] [6, 1, 5, 7, 9])
    (.split 3 1 (.leaf [0, 3, 1, 5] [6, 4])
    (.split 3 2 (.leaf [0, 3, 2] [6, 1, 5, 7, 9])
    (.split 3 5 (.leaf [0, 3, 5] [6, 1, 7, 9])
    (.split 3 7 (.leaf [0, 3, 7] [6, 4])
    (.split 3 8 (.leaf [0, 3, 8] [6, 1, 5, 7, 9])
    (.split 3 9 (.leaf [0, 3, 9, 1, 5] [6, 4])
    (.dead 3))))))))
    (.split 4 7 (.leaf [0, 4, 7] [6, 1, 5, 2, 8, 3])
    (.split 4 8 (.leaf [0, 3, 4, 8] [6, 1, 5, 7, 9])
    (.dead 4))))))))
    (.dead 7))))))))
    (.split 6 2 (.leaf [0, 4, 1, 5] [6, 2, 8, 3])
    (.split 6 3 (.leaf [0, 4, 1, 5] [6, 3])
    (.split 6 5 (.leaf [0, 4, 1, 7] [6, 5, 2, 8, 3])
    (.split 6 7 (.leaf [0, 4, 1, 5] [6, 7, 2, 8, 3])
    (.split 6 8 (.leaf [0, 4, 1, 5] [6, 8, 3])
    (.split 6 9 (.leaf [0, 4, 1, 5] [6, 9, 2, 8, 3])
    (.dead 6))))))))

private theorem checked : valid certificate (fun v => base.getD v []) (fun _ => []) = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28989_aux

open PEqualNP.Outside.L_lib_28989_aux in
theorem PEqualNP.Outside.L_lib_28989 : (
  let N : List (List ℕ) := [[3, 4], [5, 7], [0, 8], [4, 6], [1, 9], [0, 2, 7], [1, 4], [0, 2], [0, 3], [1, 2]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ h
  refine sound (g := fun v => M.getD v []) ?_ certificate _ _ checked ?_ ?_
  · intro v hv h5
    obtain ⟨_, bound, card⟩ := h v hv
    by_contra! bad
    have sub : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset := by
      intro w hw
      have he := List.mem_toFinset.mp hw
      exact List.mem_toFinset.mpr (bad w he (bound w he).1 (bound w he).2)
    have small : (base.getD v []).toFinset.card ≤ 2 := by
      interval_cases v <;> first | decide | exact (h5 rfl).elim
    exact (by omega : ¬ 3 ≤ 2) (card.trans ((Finset.card_le_card sub).trans small))
  · intro v w hw
    by_cases hv : v < 10
    · exact (h v hv).1 w hw
    · have hl : base.length ≤ v := by change 10 ≤ v; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl] at hw
  · simp
