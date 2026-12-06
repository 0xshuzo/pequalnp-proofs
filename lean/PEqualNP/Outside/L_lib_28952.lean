import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28952

abbrev Graph := ℕ → List ℕ

def Apart (m : Graph) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧
    ∀ i j, p i ≠ q j

def vertices (mask : ℕ) := (List.range 10).filter mask.testBit

def closed (g : Graph) (s : List ℕ) :=
  s.all fun v => (g v).any fun w => s.contains w

theorem walk {g m : Graph} {s : List ℕ} {a : ℕ} (ha : a ∈ s)
    (hc : closed g s = true) (hu : ∀ v, ∀ w ∈ g v, w ∈ m v) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p (i+1) ∈ m (p i)) ∧ ∀ i, p i ∈ s := by
  classical
  simp only [closed, List.all_eq_true, List.any_eq_true, List.contains_iff_mem] at hc
  have step (v : {x // x ∈ s}) : ∃ w : {x // x ∈ s}, w.val ∈ m v.val := by
    obtain ⟨w, he, hw⟩ := hc v.val v.property
    exact ⟨⟨w, hw⟩, hu _ _ he⟩
  let p : ℕ → {x // x ∈ s} := fun i => Nat.rec ⟨a, ha⟩ (fun _ v => (step v).choose) i
  exact ⟨fun i => (p i).val, rfl, fun i => (step (p i)).choose_spec, fun i => (p i).property⟩

inductive Tree where
  | leaf (a b : ℕ)
  | node (v : ℕ) (kids : List Tree)

def choices (g : Graph) (v : ℕ) :=
  (List.range 10).filter fun w => w != v && !(g v).contains w

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g u else g u

def check : ℕ → Tree → Graph → Bool
  | 0, _, _ => false
  | _+1, .leaf a b, g =>
    let s := vertices a
    let t := vertices b
    s.contains 0 && t.contains 3 && s.all (fun v => !(t.contains v)) && closed g s && closed g t
  | n+1, .node v kids, g =>
    decide (v < 10) && decide ((g v).length < 3) && (choices g v).all fun w =>
      check n (kids.getD ((choices g v).idxOf w) (.leaf 0 0)) (extend g v w)

theorem sound {m : Graph}
    (hm : ∀ v, v < 10 → (∀ w ∈ m v, w < 10 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (n : ℕ) (tree : Tree) (g : Graph) (hu : ∀ v, ∀ w ∈ g v, w ∈ m v)
    (h : check n tree g = true) : Apart m := by
  induction n generalizing tree g with
  | zero => simp [check] at h
  | succ n ih =>
    cases tree with
    | leaf a b =>
      simp only [check, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
        Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, hs⟩, ht⟩ := h
      obtain ⟨p, hp, ep, sp⟩ := walk ha hs hu
      obtain ⟨q, hq, eq', sq⟩ := walk hb ht hu
      refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq' i⟩, ?_⟩
      intro i j hij
      have hd' := hd _ (sp i)
      rw [hij] at hd'
      simp [sq j] at hd'
    | node v kids =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨hv, hlen⟩, hk⟩ := h
      obtain ⟨hr, hcard⟩ := hm v hv
      have hex : ∃ w ∈ m v, w ∉ g v := by
        by_contra! hall
        have sub : (m v).toFinset ⊆ (g v).toFinset := by
          intro x hx
          exact List.mem_toFinset.mpr (hall x (List.mem_toFinset.mp hx))
        have := Finset.card_le_card sub
        have := (g v).toFinset_card_le
        omega
      obtain ⟨w, hw, hnew⟩ := hex
      have hc : w ∈ choices g v := by
        simp [choices, (hr w hw).1, (hr w hw).2, hnew]
      apply ih _ _ _ (hk w hc)
      intro u x hx
      by_cases he : u = v
      · subst u
        simp [extend] at hx
        exact hx.elim (fun e => e ▸ hw) (hu v x)
      · exact hu u x (by simpa [extend, he] using hx)

def cert : Tree :=
  .node 3 [
    .node 7 [.leaf 163 860, .leaf 163 860,
      .node 6 [.leaf 65 958, .leaf 85 682, .leaf 81 682, .leaf 97 926,
        .node 1 [.leaf 35 988, .leaf 209 554, .leaf 453 570, .leaf 35 988,
          .leaf 67 956, .leaf 291 732, .leaf 209 554], .leaf 321 702, .leaf 577 170],
      .leaf 163 860, .leaf 195 828, .leaf 419 604,
      .node 4 [
        .node 6 [.leaf 65 958, .leaf 85 682, .leaf 81 682, .leaf 97 926,
          .leaf 705 318, .leaf 321 702, .leaf 577 446],
        .leaf 675 348, .leaf 675 348, .leaf 707 316, .leaf 675 348,
        .node 6 [.leaf 65 958, .leaf 85 682, .leaf 81 682, .leaf 97 926,
          .node 1 [.leaf 35 988, .leaf 209 554, .leaf 453 570, .leaf 35 988,
            .leaf 67 956, .leaf 291 732, .leaf 209 554], .leaf 321 702, .leaf 577 446],
        .leaf 675 348]],
    .leaf 295 728, .leaf 87 552, .leaf 55 584, .leaf 295 728,
    .node 2 [.leaf 39 984, .leaf 39 984, .leaf 179 588, .leaf 39 984,
      .leaf 71 952, .leaf 167 856, .leaf 179 588], .leaf 55 584]

end PEqualNP.Outside.L_lib_28952

open PEqualNP.Outside.L_lib_28952 in
theorem PEqualNP.Outside.L_lib_28952 : (let N : List (List ℕ) := [[5, 6], [2, 7], [4, 8], [1, 2], [0, 9], [1, 3, 6], [1, 3], [2, 4], [0, 4], [0, 3]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  apply sound (m := fun v => M.getD v []) (fun v hv => (h v hv).2) 6 cert
    (fun v => N.getD v [])
  · intro v w hw
    by_cases hv : v < 10
    · exact (h v hv).1 w hw
    · have hn : N.length ≤ v := by change 10 ≤ v; omega
      change w ∈ N.getD v [] at hw
      rw [List.getD_eq_default _ _ hn] at hw
      contradiction
  · decide +kernel
