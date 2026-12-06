import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31224

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 4], [0, 24], [1, 2], [2, 5], [0, 6], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [2, 23], [0, 2], [0, 25], [1, 26], [0, 27], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 17 ∧ q 0 = 20 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 28).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 28) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 28, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 28) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 28 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 28 ∧ st.testBit v = true}
  have step (v : V) : ∃ w : V, w.val ∈ m v.val := by
    have h := List.all_eq_true.mp hc v.val (List.mem_range.mpr v.property.1)
    simp only [v.property.2, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, hb, ht⟩ := h
    exact ⟨⟨w, hb, ht⟩, sub _ v.property.1 _ hw⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ v => (step v).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

def good (g : Graph) (a b : Nat) : Bool :=
  a.testBit 17 && b.testBit 20 && closed g a && closed g b &&
    (List.range 28).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 28, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 17 < 28) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 20 < 28) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [5, 0, 0, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 5, 19, 20, 21, 22, 23, 24, 1, 2, 25, 26]), (2, [0, 27, 0, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 45, 45, 45, 0, 46, 47, 48]), (24, [0, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 50, 50, 50, 50, 0, 0, 3, 68]), (25, [69, 0, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 69, 85, 86, 70, 70, 70, 70, 70, 0, 0, 4]), (26, [0, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 88, 88, 88, 88, 88, 88, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(131081, 267517942), (131129, 267386886), (131113, 267386902), (131273, 267386902), (131209, 267386998), (131849, 267386998), (131593, 267387382), (134153, 267387382), (133129, 267388918), (143369, 267388918), (139273, 267395062), (180233, 267395062), (163849, 267419638), (196617, 267419638), (917513, 267517942), (655369, 267517942), (50724870, 15728649), (2228233, 252837878), (12713993, 252837878), (8519689, 259129334), (67239945, 66191350), (134348809, 66191350), (16908297, 15859702), (131123, 15728652), (16908297, 15859700), (16908297, 15859684), (131123, 15859652), (131123, 15859588), (131123, 15859460), (131123, 15859204), (131123, 15858692), (131123, 15857668)]
private def lf_1 : List (Nat × Nat) := [(131123, 15855620), (131123, 15851524), (131123, 15843332), (131123, 15826948), (131123, 15794180), (393220, 267452411), (131123, 16515076), (131123, 16252932), (131123, 15728644), (16908297, 250740726), (16908297, 217186294), (16908297, 150077430), (100794377, 32636918), (131123, 32505860), (131123, 32505868), (100794377, 32636916), (100794377, 32636900), (131123, 32636868), (131123, 32636804), (131123, 32636676), (131123, 32636420), (131123, 32635908), (131123, 32634884), (131123, 32632836), (131123, 32628740), (131123, 32620548), (131123, 32604164), (131123, 32571396), (17170436, 250675195), (131123, 33292292), (131123, 33030148), (100794377, 166854646)]
private def lf_2 : List (Nat × Nat) := [(33685513, 233963510), (131123, 66060292), (131123, 66060300), (33685561, 233832454), (33685545, 233832470), (131123, 66191300), (131123, 66191236), (131123, 66191108), (131123, 66190852), (131123, 66190340), (131123, 66189316), (131123, 66187268), (131123, 66183172), (131123, 66174980), (131123, 66158596), (131123, 66125828), (131123, 66846724), (131123, 66584580), (167903241, 99745782), (131123, 133169156), (131123, 133169164), (167903241, 99745780), (167903241, 99745764), (131123, 133300164), (131123, 133300100), (131123, 133299972), (131123, 133299716), (131123, 133299204), (131123, 133298180), (131123, 133296132), (131123, 133292036), (131123, 133283844)]
private def lf_3 : List (Nat × Nat) := [(131123, 133267460), (131123, 133234692), (84279300, 183566331), (131123, 133955588), (131123, 133693444)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 5 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (28, [])
      decide (v < 28 ∧ (g v).length < 3) && (List.range 28).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 5
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 28, (∀ w ∈ m v, w < 28 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 28) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 28, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 28, w ≠ v → w ∉ g v →
      (∀ u < 28, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
  have ex : ∃ w ∈ m v, w ∉ g v := by
    by_contra! h
    have hs : (m v).toFinset ⊆ (g v).toFinset := fun z hz =>
      List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
    have := Finset.card_le_card hs
    have := List.toFinset_card_le (l := g v)
    have := (deg v hv).2
    omega
  obtain ⟨w, hw, hn⟩ := ex
  obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
  refine h_all w hb hne hn ?_
  intro u hu z hz
  by_cases he : u = v
  · subst u
    rcases (show z = w ∨ z ∈ g v by simpa [extend] using hz) with rfl | hz
    · exact hw
    · exact sub _ hv _ hz
  · exact sub _ hu _ (by simpa [extend, he] using hz)

private theorem sound {m : Graph}
    (deg : ∀ v < 28, (∀ w ∈ m v, w < 28 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 28, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (28, []) = entry at hc
      obtain ⟨v, row⟩ := entry
      obtain ⟨hh, hall⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hv, hl⟩ := of_decide_eq_true hh
      refine step_branch deg v hv g hl sub ?_
      intro w hb hne hn sub'
      have h := List.all_eq_true.mp hall w (List.mem_range.mpr hb)
      simp only [hne, hn, or_self, decide_false, Bool.false_or] at h
      exact ih _ _ sub' h
    · exact good_sound sub hc

private def g_0 : Graph := fun v => base.getD v []

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 28, (∀ w ∈ m v, w < 28 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 28, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31224

theorem PEqualNP.Outside.L_lib_31224 : let N : List (List ℕ) := [[1, 3], [2, 4], [0, 24], [1, 2], [2, 5], [0, 6], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [2, 23], [0, 2], [0, 25], [1, 26], [0, 27], [0, 1]]
∀ M : List (List ℕ), M.length = 28 →
  (∀ v : ℕ, v < 28 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 28 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31224.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
