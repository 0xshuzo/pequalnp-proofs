import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30301

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 4], [4, 10], [5, 6], [6, 12], [0, 1], [1, 8], [1, 2], [2, 3], [4, 11], [4, 5], [6, 13], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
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
  a.testBit 4 && b.testBit 11 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [0, 12, 1, 13, 2, 14, 0, 10, 11, 15, 16, 14, 14, 0]), (8, [17, 0, 0, 18, 17, 19, 17, 17, 0, 20, 21, 19, 19, 19]), (8, [19, 0, 0, 18, 3, 19, 6, 19, 0, 20, 21, 19, 19, 19]), (11, [22, 23, 24, 25, 0, 0, 26, 27, 28, 29, 30, 0, 4, 5]), (5, [31, 32, 33, 34, 35, 0, 0, 36, 37, 38, 39, 40, 0, 41]), (12, [42, 43, 44, 45, 46, 46, 0, 47, 48, 49, 50, 51, 0, 0]), (4, [52, 53, 54, 55, 0, 0, 0, 56, 57, 58, 59, 7, 60, 61]), (11, [26, 23, 24, 25, 0, 0, 26, 26, 26, 29, 30, 0, 8, 9]), (5, [62, 63, 33, 64, 35, 0, 0, 65, 66, 67, 68, 40, 0, 41]), (12, [69, 70, 44, 71, 46, 46, 0, 72, 73, 74, 75, 51, 0, 0]), (0, [0, 0, 76, 77, 78, 79, 78, 0, 80, 81, 82, 79, 79, 79]), (7, [83, 0, 84, 85, 83, 86, 83, 0, 0, 87, 88, 86, 86, 86])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(469, 15914), (87, 15400), (87, 14368), (87, 15912), (87, 15392), (465, 15404), (86, 15785), (86, 14753), (86, 16297), (86, 15777), (12336, 3983), (497, 3598), (497, 3084), (119, 3080), (12336, 4047), (12336, 3982), (12336, 3854), (119, 3592), (119, 3072), (433, 15950), (465, 3630), (52, 16331), (87, 3112), (48, 16335), (432, 15951), (304, 16079), (87, 3624), (87, 3104), (87, 2080), (8240, 8143), (4529, 11854), (465, 7726)]
private def lf_1 : List (Nat × Nat) := [(4148, 12235), (87, 7208), (4144, 12239), (4528, 11855), (4400, 11983), (87, 7720), (87, 7200), (87, 6176), (405, 15978), (22, 14817), (20, 16363), (24, 14817), (404, 15979), (276, 16107), (532, 14817), (1040, 14817), (12304, 4079), (8208, 8175), (437, 15946), (54, 14785), (56, 14785), (436, 15947), (308, 16075), (564, 14785), (1072, 14785), (4533, 11850), (4150, 10689), (4152, 10689), (4532, 11851), (4404, 11979), (4660, 10689), (5168, 10689)]
private def lf_2 : List (Nat × Nat) := [(85, 16298), (86, 15401), (81, 16302), (86, 14369), (341, 16042), (86, 15913), (86, 15393), (209, 16174), (213, 16170), (86, 15529), (86, 14497), (86, 16041), (86, 15521)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30301

theorem PEqualNP.Outside.L_lib_30301 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 10], [5, 6], [6, 12], [0, 1], [1, 8], [1, 2], [2, 3], [4, 11], [4, 5], [6, 13], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30301.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
