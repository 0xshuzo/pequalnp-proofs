import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30639

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 15], [5, 16], [17, 18], [7, 19], [8, 9], [20, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6], [6, 7, 18], [6, 7], [7, 8], [9, 10, 21], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 20 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 23).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 23) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 23) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 23 ∧ st.testBit v = true}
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
  a.testBit 4 && b.testBit 20 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 20 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [1, 13, 2, 13, 0, 0, 14, 4, 15, 5, 13, 16, 17, 13, 13, 0, 18, 19, 20, 21, 13, 22, 12]), (22, [0, 23, 24, 25, 26, 26, 26, 26, 26, 26, 0, 27, 28, 29, 30, 31, 32, 26, 33, 34, 35, 26, 0]), (12, [36, 0, 0, 37, 36, 36, 36, 36, 36, 36, 3, 38, 0, 39, 40, 41, 42, 36, 43, 44, 45, 36, 36]), (21, [46, 47, 48, 49, 50, 50, 50, 50, 50, 0, 0, 51, 52, 53, 54, 55, 56, 50, 57, 58, 59, 0, 60]), (18, [61, 62, 63, 62, 64, 64, 0, 0, 65, 66, 62, 67, 68, 69, 70, 62, 71, 72, 0, 73, 62, 74, 75]), (7, [76, 77, 78, 77, 79, 79, 80, 0, 0, 0, 77, 81, 82, 83, 84, 77, 85, 79, 86, 87, 77, 6, 88]), (18, [89, 62, 90, 62, 91, 91, 0, 0, 65, 7, 62, 92, 93, 94, 95, 62, 96, 97, 0, 73, 62, 98, 99]), (2, [100, 8, 0, 0, 0, 101, 102, 103, 104, 100, 10, 100, 100, 105, 106, 107, 108, 109, 110, 111, 100, 11, 100]), (12, [112, 0, 0, 113, 112, 112, 112, 112, 112, 112, 9, 114, 0, 115, 116, 117, 118, 112, 119, 120, 45, 112, 112]), (21, [121, 47, 122, 123, 124, 124, 124, 124, 50, 0, 0, 125, 126, 127, 128, 129, 56, 124, 57, 58, 59, 0, 130]), (21, [121, 131, 122, 123, 124, 124, 124, 124, 50, 0, 0, 125, 126, 127, 128, 129, 56, 124, 57, 58, 132, 0, 130]), (8, [133, 134, 135, 136, 137, 137, 137, 137, 0, 138, 139, 140, 141, 142, 143, 144, 145, 137, 146, 147, 0, 0, 148]), (9, [149, 150, 151, 152, 153, 153, 153, 153, 154, 0, 0, 155, 156, 157, 158, 159, 160, 153, 161, 162, 163, 154, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(6425589, 1106954), (4328117, 3728714), (4328181, 3204362), (6427637, 1109002), (6425589, 1111050), (4328117, 3794250), (4459189, 3859786), (4328117, 3990858), (4328181, 3728650), (4328181, 3204106), (2690389, 5694122), (6423540, 1113099), (2690389, 5669544), (6423536, 1113103), (6425588, 1111051), (6427636, 1109003), (6431732, 1104907), (6439924, 1096715), (2690389, 5669536), (6489072, 1113103), (6685680, 1113103), (6947824, 1113103), (2231797, 5243392), (6427633, 1106958), (2696534, 5675689), (6429681, 1106958), (2704726, 5421737), (2696534, 5429929), (2696534, 5675681), (6495217, 1106958), (6691825, 1106958), (6953969, 1106958)]
private def lf_1 : List (Nat × Nat) := [(2237942, 5249537), (2693461, 1222314), (2236918, 5250561), (2228724, 5250561), (2228728, 5250561), (2228720, 5307919), (2230772, 5248513), (2691412, 1224363), (2236916, 5250561), (2245108, 5250561), (2261488, 5250561), (2294256, 5307919), (2490864, 5307919), (2753008, 5307919), (136945, 3145728), (6887765, 1222314), (395317, 7399306), (6360021, 1500202), (393268, 7405451), (262192, 7405455), (4262613, 3597610), (4590133, 3204490), (395316, 7403403), (397364, 7401355), (401460, 7397259), (409652, 7389067), (458800, 7405455), (393264, 7405455), (4262613, 4121898), (6687285, 1107338), (4589621, 3205002), (133365, 7398922)]
private def lf_2 : List (Nat × Nat) := [(6884181, 1500330), (131316, 7405067), (131248, 7405071), (131312, 7405071), (133364, 7403019), (135412, 7400971), (139508, 7396875), (147700, 7388683), (196848, 7405071), (393456, 7405071), (655600, 7405071), (4327669, 3204618), (395317, 7398922), (393268, 7405067), (262192, 7405071), (395316, 7403019), (397364, 7400971), (401460, 7396875), (409652, 7388683), (458800, 7405071), (393264, 7405071), (4262613, 3597354), (4589621, 3204618), (2237946, 5249541), (2172378, 5642789), (2237626, 5774149), (2762106, 5249669), (2237690, 5249797), (2246138, 5257733), (2237946, 5265925), (2237946, 5282309), (2237626, 5839685)]
private def lf_3 : List (Nat × Nat) := [(2893178, 5380741), (2237946, 5511685), (2237690, 5774085), (6427633, 1074182), (6429689, 1074182), (6429681, 1074182), (6437881, 1065990), (6446073, 1057798), (6462449, 1074182), (6495217, 1074182), (6691825, 1074182), (6953969, 1074182), (2230773, 5301770), (2228724, 5307915), (2228728, 5275143), (2228464, 5307919), (2230772, 5305867), (2232820, 5303819), (2236916, 5299723), (2245108, 5291531), (2261488, 5275143), (6425077, 1107466), (2236922, 5250565), (134901, 3145728), (133621, 7398922), (139770, 7347717), (131572, 7405067), (131576, 7372295), (131568, 7405071), (4791125, 3318954), (140794, 7346693), (133620, 7403019)]
private def lf_4 : List (Nat × Nat) := [(135668, 7400971), (139764, 7396875), (147956, 7388683), (164336, 7372295), (197104, 7405071), (393712, 7405071), (655856, 7405071), (4327925, 3204618), (2231285, 5301258), (2690389, 1499818), (2229236, 5307403), (2690389, 1475240), (131824, 7404559), (2229232, 5307407), (2231284, 5305355), (2233332, 5303307), (2237428, 5299211), (2245620, 5291019), (2690389, 1475232), (2294768, 5307407), (2491376, 5307407), (2753520, 5307407), (2231797, 1049088)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 13
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 23) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 23, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 23, w ≠ v → w ∉ g v →
      (∀ u < 23, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (23, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 15 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 2 (extend g_0 15 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 4 (extend g_0 15 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 5 (extend g_0 15 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 12 (extend g_0 15 22) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 6425589) (b := 1106954) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_1
  · exact good_sound (a := 6425589) (b := 1106954) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4328117) (b := 3728714) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_2
  · exact good_sound (a := 4328181) (b := 3204362) sub' (by decide)
  · exact sound deg 6 5 _ sub' cert_3
  · exact good_sound (a := 6425589) (b := 1106954) sub' (by decide)
  · exact good_sound (a := 6427637) (b := 1109002) sub' (by decide)
  · exact good_sound (a := 6425589) (b := 1111050) sub' (by decide)
  · exact good_sound (a := 6425589) (b := 1106954) sub' (by decide)
  · exact good_sound (a := 6425589) (b := 1106954) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4328117) (b := 3794250) sub' (by decide)
  · exact good_sound (a := 4459189) (b := 3859786) sub' (by decide)
  · exact good_sound (a := 4328117) (b := 3990858) sub' (by decide)
  · exact good_sound (a := 4328181) (b := 3728650) sub' (by decide)
  · exact good_sound (a := 6425589) (b := 1106954) sub' (by decide)
  · exact good_sound (a := 4328181) (b := 3204106) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30639

theorem PEqualNP.Outside.L_lib_30639 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [5, 16], [17, 18], [7, 19], [8, 9], [20, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6], [6, 7, 18], [6, 7], [7, 8], [9, 10, 21], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30639.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
