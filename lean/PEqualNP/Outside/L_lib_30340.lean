import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30340

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8, 9], [2, 10], [3, 11], [4, 5], [12, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6, 13], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 10 ∧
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
  a.testBit 1 && b.testBit 10 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 2, 24, 6, 25, 26, 27, 28, 0, 29, 30, 31, 9, 32]), (15, [0, 0, 33, 33, 33, 33, 33, 34, 35, 36, 33, 33, 33, 33, 33, 0]), (11, [37, 3, 38, 0, 0, 39, 4, 40, 41, 42, 38, 0, 43, 44, 45, 5]), (15, [0, 0, 46, 47, 47, 47, 47, 48, 49, 50, 47, 46, 47, 47, 47, 0]), (13, [51, 52, 53, 54, 54, 0, 0, 55, 56, 57, 54, 53, 54, 0, 58, 59]), (6, [0, 60, 61, 62, 62, 62, 0, 63, 64, 65, 62, 61, 62, 62, 62, 0]), (13, [66, 7, 67, 67, 67, 0, 0, 68, 69, 70, 67, 67, 67, 0, 71, 8]), (15, [0, 0, 72, 73, 72, 73, 73, 74, 75, 76, 73, 72, 77, 72, 73, 0]), (6, [0, 78, 79, 80, 79, 80, 0, 81, 82, 83, 80, 79, 84, 79, 80, 0]), (15, [0, 0, 85, 85, 85, 85, 85, 86, 87, 88, 85, 85, 85, 85, 10, 0]), (5, [89, 11, 90, 91, 90, 0, 0, 92, 93, 94, 91, 90, 95, 96, 0, 23]), (3, [97, 12, 98, 0, 0, 0, 99, 100, 101, 102, 103, 98, 104, 105, 99, 99]), (6, [0, 13, 106, 106, 106, 106, 0, 107, 108, 109, 106, 106, 106, 106, 18, 0]), (13, [110, 73, 73, 111, 73, 0, 0, 112, 113, 114, 111, 73, 115, 0, 14, 116]), (14, [0, 117, 15, 118, 119, 118, 0, 120, 121, 122, 118, 123, 124, 125, 0, 126]), (9, [127, 0, 0, 127, 16, 127, 128, 127, 127, 0, 127, 17, 129, 130, 127, 131]), (11, [132, 133, 133, 0, 0, 134, 135, 136, 137, 138, 139, 0, 140, 141, 142, 143]), (2, [144, 145, 0, 0, 146, 147, 148, 149, 150, 151, 152, 0, 153, 154, 155, 156]), (13, [110, 73, 73, 111, 73, 0, 0, 112, 113, 114, 111, 73, 115, 0, 19, 80]), (14, [0, 117, 20, 157, 119, 157, 0, 120, 121, 122, 157, 123, 158, 159, 0, 160]), (9, [161, 0, 0, 161, 21, 161, 128, 161, 161, 0, 161, 22, 162, 163, 161, 128]), (11, [132, 133, 133, 0, 0, 134, 164, 136, 137, 138, 139, 0, 140, 141, 142, 143]), (2, [144, 145, 0, 0, 165, 147, 166, 149, 150, 151, 152, 0, 153, 154, 155, 156]), (6, [0, 167, 106, 106, 106, 106, 0, 107, 108, 109, 106, 106, 106, 106, 167, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(36946, 20397), (32834, 32701), (130, 65405), (258, 65277), (514, 65021), (38994, 18349), (36930, 28605), (41026, 24509), (32770, 32765), (131, 64636), (259, 65276), (131, 65404), (131, 65148), (36986, 3973), (36986, 3076), (36954, 20389), (36986, 3972), (36986, 3844), (36986, 3588), (41050, 24485), (36954, 28581), (36986, 20357), (16555, 48212), (2054, 62584), (16683, 48852), (16555, 48980), (16555, 48724), (32874, 16277), (8218, 36805), (32874, 15380), (34886, 13336), (12442, 36677)]
private def lf_1 : List (Nat × Nat) := [(12570, 36549), (12826, 36293), (32874, 32661), (45082, 4037), (4186, 36741), (16555, 15444), (34822, 29816), (4346, 36613), (4474, 36485), (4730, 36229), (32866, 16285), (32866, 15388), (32866, 16284), (32866, 16156), (32866, 15900), (32866, 32669), (16547, 48220), (10262, 50280), (16675, 48860), (16547, 48988), (16547, 48732), (10262, 54376), (98, 49053), (16547, 15452), (47126, 17512), (226, 48925), (354, 48797), (610, 48541), (43030, 21608), (16515, 48252), (16643, 48892), (16515, 49020)]
private def lf_2 : List (Nat × Nat) := [(16515, 48764), (49218, 16317), (16515, 15420), (38998, 1064), (16643, 16060), (16515, 16188), (16515, 15932), (43094, 5160), (38998, 9256), (49218, 3981), (16515, 3084), (6198, 50248), (16643, 3724), (16515, 3852), (16515, 3596), (6198, 1032), (10294, 54344), (6198, 58440), (16515, 15484), (16643, 16124), (16515, 16252), (16515, 15996), (14487, 50280), (16450, 15388), (14486, 50280), (14614, 50280), (14870, 50280), (14358, 50280), (16450, 49053), (16386, 49149), (6230, 17448), (24594, 36845)]
private def lf_3 : List (Nat × Nat) := [(16514, 49021), (16642, 48893), (16898, 48637), (26642, 34797), (10326, 21544), (6230, 25640), (6230, 50216), (6230, 18345), (30742, 34793), (10326, 22441), (6230, 26537), (6230, 51113), (2183, 62584), (2054, 63481), (2086, 63449), (2118, 30649), (2182, 63353), (2310, 63225), (2566, 62584), (16450, 3076), (6182, 59353), (10278, 55257), (18438, 47097), (34822, 30713), (135, 62584), (6, 65529), (4182, 20393), (38, 65497), (70, 32697), (134, 65401), (262, 65273), (518, 62584)]
private def lf_4 : List (Nat × Nat) := [(16450, 1028), (4134, 61401), (8230, 57305), (16390, 49145), (32774, 32761), (38998, 17448), (43094, 21544), (38998, 25640), (6359, 50216), (38998, 18345), (26646, 38889), (38998, 26537), (34886, 30649), (36950, 20393), (32838, 32697), (16450, 49085)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 24 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 24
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
private theorem cert_0 : check 2 1 (extend g_0 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 2 (extend g_0 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 6 (extend g_0 1 5) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 1 14

private def g_s2 : Graph := extend g_s1 15 14

private def g_s3 : Graph := extend g_s2 5 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 12 (extend g_s3 3 1) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 49218) (b := 3981) sub' (by decide)
  · exact sound deg 6 12 _ sub' cert_3
  · exact good_sound (a := 16515) (b := 3084) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6198) (b := 50248) sub' (by decide)
  · exact good_sound (a := 16643) (b := 3724) sub' (by decide)
  · exact good_sound (a := 16515) (b := 3852) sub' (by decide)
  · exact good_sound (a := 16515) (b := 3596) sub' (by decide)
  · exact good_sound (a := 6198) (b := 1032) sub' (by decide)
  · exact good_sound (a := 16515) (b := 3084) sub' (by decide)
  · exact good_sound (a := 10294) (b := 54344) sub' (by decide)
  · exact good_sound (a := 6198) (b := 58440) sub' (by decide)
  · exact good_sound (a := 6198) (b := 50248) sub' (by decide)
  · exact good_sound (a := 6198) (b := 50248) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 23 (extend g_s2 5 15) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 49218) (b := 16317) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 16515) (b := 15420) sub' (by decide)
  · exact good_sound (a := 38998) (b := 1064) sub' (by decide)
  · exact good_sound (a := 16515) (b := 15420) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 16643) (b := 16060) sub' (by decide)
  · exact good_sound (a := 16515) (b := 16188) sub' (by decide)
  · exact good_sound (a := 16515) (b := 15932) sub' (by decide)
  · exact good_sound (a := 38998) (b := 1064) sub' (by decide)
  · exact good_sound (a := 16515) (b := 15420) sub' (by decide)
  · exact good_sound (a := 43094) (b := 5160) sub' (by decide)
  · exact good_sound (a := 38998) (b := 9256) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 23 _ sub' cert_4

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16515) (b := 48252) sub' (by decide)
  · exact good_sound (a := 16515) (b := 48252) sub' (by decide)
  · exact good_sound (a := 16515) (b := 48252) sub' (by decide)
  · exact good_sound (a := 16515) (b := 48252) sub' (by decide)
  · exact good_sound (a := 16515) (b := 48252) sub' (by decide)
  · exact good_sound (a := 16643) (b := 48892) sub' (by decide)
  · exact good_sound (a := 16515) (b := 49020) sub' (by decide)
  · exact good_sound (a := 16515) (b := 48764) sub' (by decide)
  · exact good_sound (a := 16515) (b := 48252) sub' (by decide)
  · exact good_sound (a := 16515) (b := 48252) sub' (by decide)
  · exact good_sound (a := 16515) (b := 48252) sub' (by decide)
  · exact good_sound (a := 16515) (b := 48252) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 2 _ sub' cert_1
  · exact good_sound (a := 36946) (b := 20397) sub' (by decide)
  · exact sound deg 3 6 _ sub' cert_2
  · exact good_sound (a := 32834) (b := 32701) sub' (by decide)
  · exact good_sound (a := 130) (b := 65405) sub' (by decide)
  · exact good_sound (a := 258) (b := 65277) sub' (by decide)
  · exact good_sound (a := 514) (b := 65021) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 38994) (b := 18349) sub' (by decide)
  · exact good_sound (a := 36930) (b := 28605) sub' (by decide)
  · exact good_sound (a := 41026) (b := 24509) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 32770) (b := 32765) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30340

theorem PEqualNP.Outside.L_lib_30340 : let N : List (List ℕ) := [[7, 8, 9], [2, 10], [3, 11], [4, 5], [12, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6, 13], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30340.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
