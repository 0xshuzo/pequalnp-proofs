import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30346

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 10], [0, 7], [4, 11], [5, 6], [3, 5], [6, 13], [1, 14], [0, 8], [2, 9], [0, 2], [2, 4], [4, 12], [3, 4], [1, 6], [1, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 3 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [0, 0, 31, 32, 1, 2, 32, 33, 34, 35, 14, 36, 37, 15, 32, 0]), (10, [38, 38, 0, 39, 0, 40, 39, 41, 42, 43, 0, 44, 45, 46, 39, 39]), (10, [47, 47, 0, 39, 0, 3, 39, 48, 49, 50, 0, 44, 45, 51, 39, 39]), (0, [0, 52, 0, 53, 4, 9, 53, 54, 55, 56, 0, 57, 58, 59, 53, 53]), (4, [60, 60, 61, 0, 0, 0, 5, 62, 63, 64, 65, 66, 67, 68, 7, 8]), (13, [69, 0, 70, 71, 6, 71, 0, 72, 73, 74, 75, 76, 77, 0, 78, 79]), (12, [80, 80, 80, 0, 0, 81, 82, 83, 84, 85, 86, 80, 0, 87, 88, 89]), (6, [90, 0, 91, 92, 93, 92, 0, 94, 95, 96, 97, 98, 99, 92, 0, 100]), (14, [101, 0, 102, 103, 104, 103, 103, 105, 106, 107, 108, 109, 110, 103, 0, 0]), (4, [61, 61, 61, 0, 0, 0, 10, 62, 63, 64, 65, 66, 67, 68, 12, 13]), (13, [69, 0, 111, 71, 11, 71, 0, 112, 113, 114, 75, 76, 77, 0, 78, 79]), (12, [80, 80, 80, 0, 0, 81, 82, 83, 84, 85, 86, 80, 0, 87, 88, 89]), (6, [90, 0, 115, 92, 116, 92, 0, 117, 118, 119, 97, 98, 99, 92, 0, 100]), (14, [101, 0, 120, 103, 121, 103, 103, 122, 123, 124, 108, 109, 110, 103, 0, 0]), (0, [0, 125, 0, 53, 126, 127, 53, 128, 129, 130, 0, 57, 58, 131, 53, 53]), (10, [47, 47, 0, 39, 0, 16, 39, 48, 49, 50, 0, 44, 45, 28, 39, 39]), (0, [0, 52, 0, 53, 17, 21, 53, 54, 55, 56, 0, 57, 58, 25, 53, 53]), (4, [60, 60, 61, 0, 0, 0, 18, 62, 63, 64, 65, 66, 67, 132, 19, 20]), (5, [133, 133, 133, 134, 133, 0, 0, 135, 136, 137, 138, 139, 140, 0, 141, 142]), (6, [90, 0, 91, 92, 93, 92, 0, 94, 95, 96, 97, 98, 99, 92, 0, 100]), (14, [101, 0, 102, 103, 104, 103, 103, 105, 106, 107, 108, 109, 110, 103, 0, 0]), (4, [61, 61, 61, 0, 0, 0, 22, 62, 63, 64, 65, 66, 67, 132, 23, 24]), (5, [143, 143, 133, 134, 133, 0, 0, 135, 136, 137, 138, 139, 140, 0, 141, 142]), (6, [90, 0, 115, 92, 116, 92, 0, 117, 118, 119, 97, 98, 99, 92, 0, 100]), (14, [101, 0, 120, 103, 121, 103, 103, 122, 123, 124, 108, 109, 110, 103, 0, 0]), (5, [133, 133, 144, 145, 146, 0, 0, 147, 148, 149, 150, 151, 152, 0, 26, 27]), (6, [153, 0, 154, 155, 156, 155, 0, 157, 158, 159, 160, 161, 162, 163, 0, 164]), (14, [165, 0, 166, 167, 168, 167, 167, 169, 170, 171, 172, 173, 174, 175, 0, 0]), (5, [133, 133, 133, 176, 133, 0, 0, 135, 136, 137, 177, 178, 179, 0, 29, 30]), (6, [180, 0, 181, 182, 183, 184, 0, 185, 186, 187, 188, 189, 190, 163, 0, 164]), (14, [191, 0, 192, 193, 194, 195, 193, 196, 197, 198, 199, 200, 201, 175, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(9267, 55372), (8247, 49224), (9267, 56268), (9267, 56140), (9267, 55884), (8247, 55368), (8247, 53320), (1027, 57464), (8630, 50249), (9251, 49240), (1155, 57464), (1795, 57464), (1539, 57464), (8630, 56393), (8630, 54345), (9219, 49272), (1027, 57448), (1155, 57448), (1795, 57448), (1539, 57448), (9219, 49256), (3, 57448), (8630, 49225), (131, 57448), (771, 57448), (515, 57448), (8630, 55369), (8630, 53321), (8195, 49256), (19, 57448), (23, 57448), (151, 57448)]
private def lf_1 : List (Nat × Nat) := [(279, 57448), (535, 57448), (1047, 57448), (2071, 57448), (4119, 57448), (8215, 49256), (470, 9257), (83, 14380), (87, 8232), (83, 15276), (83, 15148), (83, 14892), (87, 9256), (87, 14376), (87, 12328), (87, 57384), (87, 41000), (6151, 57464), (14758, 50265), (6215, 8248), (6279, 57464), (6407, 57464), (6663, 57464), (7175, 57464), (14343, 49256), (22535, 8248), (38919, 8248), (16790, 9321), (16403, 14444), (16407, 8296), (9251, 88), (16403, 15340)]
private def lf_2 : List (Nat × Nat) := [(16403, 15212), (16403, 14956), (16407, 9320), (16407, 14440), (16407, 12392), (16407, 41064), (33174, 25705), (32787, 30828), (32791, 24680), (9251, 16472), (32787, 31724), (32787, 31596), (32787, 31340), (32791, 25704), (32791, 30824), (32791, 28776), (1107, 14380), (1107, 15276), (1107, 15148), (1107, 14892), (8227, 6236), (8227, 88), (8227, 7132), (8227, 7004), (8227, 6748), (8227, 22620), (8227, 16472), (8227, 23516), (8227, 23388), (8227, 23132), (3, 64636), (8243, 56396)]
private def lf_3 : List (Nat × Nat) := [(8227, 56412), (131, 64636), (771, 64636), (515, 64636), (8195, 56444), (8598, 50281), (55, 57416), (87, 40), (183, 57416), (311, 57416), (567, 57416), (87, 1064), (87, 6184), (87, 4136), (470, 50217), (470, 33833), (35, 57416), (8195, 6204), (8195, 40), (8195, 56), (8195, 7100), (8195, 6972), (8195, 6716), (8195, 7228), (8195, 6200), (8195, 4152), (16822, 8265), (8195, 6268), (8195, 104), (8195, 120), (8195, 7164), (8195, 7036)]
private def lf_4 : List (Nat × Nat) := [(8195, 6780), (8195, 7292), (8195, 6264), (8195, 4216), (16439, 8264), (16439, 41032), (33206, 24649), (8195, 22652), (8195, 16488), (8195, 16504), (8195, 23548), (8195, 23420), (8195, 23164), (8195, 23676), (8195, 22648), (8195, 20600), (32823, 24648), (9219, 40), (1079, 57416), (2103, 57416), (4151, 57416), (16822, 9289), (9219, 6268), (8247, 72), (9219, 120), (9219, 104), (9219, 7164), (9219, 7036), (9219, 6780), (16439, 9288), (8247, 6216), (8247, 4168)]
private def lf_5 : List (Nat × Nat) := [(33206, 25673), (9219, 22652), (8247, 16456), (9219, 16504), (9219, 16488), (9219, 23548), (9219, 23420), (9219, 23164), (32823, 25672), (8247, 22600), (8247, 20552)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 31 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 31
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 15 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 2 (extend g_0 15 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 14 (extend g_0 15 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 15 (extend g_0 15 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9267) (b := 55372) sub' (by decide)
  · exact good_sound (a := 8247) (b := 49224) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact sound deg 6 2 _ sub' cert_1
  · exact good_sound (a := 8247) (b := 49224) sub' (by decide)
  · exact good_sound (a := 9267) (b := 56268) sub' (by decide)
  · exact good_sound (a := 9267) (b := 56140) sub' (by decide)
  · exact good_sound (a := 9267) (b := 55884) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_2
  · exact good_sound (a := 8247) (b := 55368) sub' (by decide)
  · exact good_sound (a := 8247) (b := 53320) sub' (by decide)
  · exact sound deg 5 15 _ sub' cert_3
  · exact good_sound (a := 8247) (b := 49224) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30346

theorem PEqualNP.Outside.L_lib_30346 : let N : List (List ℕ) := [[2, 10], [0, 7], [4, 11], [5, 6], [3, 5], [6, 13], [1, 14], [0, 8], [2, 9], [0, 2], [2, 4], [4, 12], [3, 4], [1, 6], [1, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30346.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
