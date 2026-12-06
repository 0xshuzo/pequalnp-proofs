import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30404

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 5], [5, 11], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [3, 4], [5, 6], [6, 13], [0, 6], [0, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 13 ∧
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
  a.testBit 10 && b.testBit 13 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [0, 0, 31, 1, 32, 2, 32, 33, 34, 35, 32, 32, 11, 21, 32, 0]), (1, [36, 0, 0, 0, 37, 38, 37, 36, 36, 36, 37, 37, 39, 36, 37, 37]), (1, [36, 0, 0, 0, 37, 3, 37, 36, 36, 36, 37, 37, 39, 36, 37, 37]), (3, [40, 41, 42, 0, 0, 0, 4, 43, 44, 45, 46, 6, 47, 48, 9, 10]), (12, [49, 50, 51, 5, 52, 52, 0, 53, 54, 55, 52, 56, 0, 0, 57, 58]), (2, [59, 59, 0, 0, 60, 61, 59, 59, 59, 59, 0, 62, 63, 59, 59, 59]), (11, [64, 65, 66, 67, 68, 0, 0, 69, 70, 71, 67, 0, 72, 73, 7, 8]), (6, [0, 74, 75, 76, 76, 77, 0, 78, 79, 80, 76, 76, 81, 82, 0, 83]), (14, [0, 84, 85, 86, 86, 87, 86, 88, 89, 90, 86, 86, 91, 92, 0, 0]), (6, [0, 93, 75, 76, 76, 94, 0, 78, 79, 80, 76, 76, 95, 96, 0, 97]), (14, [0, 98, 85, 86, 86, 99, 86, 88, 89, 90, 86, 86, 100, 101, 0, 0]), (1, [102, 0, 0, 0, 37, 12, 37, 102, 102, 102, 37, 37, 18, 102, 37, 37]), (5, [103, 104, 105, 106, 107, 0, 0, 108, 109, 110, 106, 111, 0, 112, 13, 16]), (2, [113, 114, 0, 0, 115, 61, 116, 113, 113, 113, 0, 117, 118, 113, 14, 15]), (6, [0, 119, 120, 121, 121, 121, 0, 122, 123, 124, 121, 125, 126, 127, 0, 128]), (6, [0, 129, 130, 131, 131, 131, 0, 132, 133, 134, 131, 135, 136, 127, 0, 137]), (2, [113, 114, 0, 0, 138, 61, 139, 113, 113, 113, 0, 140, 118, 113, 139, 17]), (14, [0, 141, 142, 143, 143, 143, 143, 144, 145, 146, 143, 147, 148, 149, 0, 0]), (5, [103, 104, 150, 151, 152, 0, 0, 108, 153, 110, 151, 154, 0, 155, 19, 20]), (6, [0, 156, 157, 158, 158, 158, 0, 159, 160, 161, 158, 162, 163, 127, 0, 137]), (14, [0, 164, 165, 166, 166, 166, 166, 167, 168, 169, 166, 170, 171, 149, 0, 0]), (12, [172, 173, 174, 175, 175, 175, 0, 176, 177, 178, 175, 179, 0, 0, 22, 27]), (2, [113, 23, 0, 0, 180, 61, 181, 113, 113, 113, 0, 182, 118, 113, 25, 26]), (6, [0, 24, 183, 184, 184, 184, 0, 185, 186, 187, 184, 188, 189, 190, 0, 191]), (9, [192, 0, 0, 193, 193, 193, 194, 192, 192, 0, 193, 195, 196, 192, 197, 198]), (6, [0, 199, 183, 200, 200, 200, 0, 185, 186, 201, 200, 202, 126, 190, 0, 128]), (6, [0, 203, 204, 205, 205, 205, 0, 206, 207, 208, 205, 209, 136, 190, 0, 191]), (2, [113, 28, 0, 0, 210, 61, 211, 113, 113, 113, 0, 212, 118, 113, 211, 30]), (14, [0, 29, 213, 214, 214, 214, 214, 215, 216, 217, 214, 218, 219, 220, 0, 0]), (9, [221, 0, 0, 222, 222, 222, 223, 221, 221, 0, 222, 224, 225, 221, 223, 226]), (14, [0, 227, 213, 228, 228, 228, 228, 215, 216, 229, 228, 230, 148, 220, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(52308, 13227), (52304, 13231), (52692, 12331), (52564, 12459), (52820, 12459), (50296, 9091), (52306, 13229), (52312, 13219), (50296, 13187), (1035, 61536), (1034, 61536), (1036, 62435), (1162, 61536), (1292, 61667), (1546, 61536), (1032, 62435), (50288, 13199), (50288, 9103), (5557, 57418), (5170, 58317), (5172, 58315), (5168, 58319), (5556, 57419), (5428, 57547), (5682, 57805), (7216, 58319), (54320, 9167), (37936, 25551), (5176, 58311), (5160, 60375), (52314, 13221), (5176, 60359)]
private def lf_1 : List (Nat × Nat) := [(50296, 13191), (3099, 61536), (3098, 61536), (3100, 62435), (3080, 62435), (3096, 62435), (3226, 61536), (3356, 61667), (3610, 61536), (50288, 15247), (50288, 11151), (19869, 12386), (3164, 13219), (3160, 13219), (19483, 12384), (3548, 12323), (3420, 12451), (3676, 12451), (19483, 12352), (19483, 8256), (19483, 45152), (36253, 28770), (19548, 13219), (19544, 13219), (35866, 28768), (19932, 12323), (19804, 12451), (20060, 12451), (35866, 28736), (35866, 24640), (17805, 12386), (17419, 12384)]
private def lf_2 : List (Nat × Nat) := [(17419, 12352), (17419, 8256), (17419, 45152), (34189, 28770), (33802, 28768), (33802, 28736), (33802, 24640), (54392, 9091), (1083, 61504), (1082, 61504), (1084, 61504), (1064, 61504), (1080, 61504), (1210, 61504), (1340, 61504), (1594, 61504), (3128, 61504), (56408, 9123), (50298, 9093), (54392, 9095), (50218, 11221), (50234, 9157), (50234, 11205), (50298, 13189), (1146, 62341), (3164, 62371), (1144, 62343), (3548, 61475), (3420, 61603), (1658, 61829), (3192, 62343), (5240, 58247)]
private def lf_3 : List (Nat × Nat) := [(17467, 8256), (33914, 25477), (1146, 45957), (17467, 45124), (1144, 45959), (17467, 46020), (17467, 45892), (1658, 45445), (3192, 45959), (5240, 41863), (17467, 45120), (33834, 27605), (33850, 25541), (33850, 27589), (17530, 45957), (19548, 45987), (17528, 45959), (19932, 45091), (19804, 45219), (18042, 45445), (19576, 45959), (21624, 41863), (33850, 24640), (1084, 62403), (1064, 62403), (1080, 62403), (1340, 61635), (3128, 62403), (56400, 9135), (17853, 12354), (1148, 13187), (1144, 13187)]
private def lf_4 : List (Nat × Nat) := [(1532, 12291), (1404, 12419), (1660, 12419), (3192, 13187), (17467, 12352), (34237, 28738), (17532, 13187), (17528, 13187), (17916, 12291), (17788, 12419), (18044, 12419), (19576, 13187), (33850, 28736), (5179, 57408), (5178, 57408), (5180, 57408), (5176, 57408), (5306, 57408), (5436, 57408), (5690, 57408), (7224, 57408), (54314, 11221), (54330, 9157), (54330, 11205), (3156, 62379), (1144, 9095), (3540, 61483), (3412, 61611), (3668, 61611), (3192, 9095), (5240, 9095), (21563, 8256)]
private def lf_5 : List (Nat × Nat) := [(21563, 41024), (1146, 9089), (22457, 8262), (54330, 9153), (24505, 8262), (1146, 62337), (1146, 58241), (1146, 41857), (1146, 58245), (1144, 58247), (1658, 57733), (3192, 58247), (1146, 41861), (21563, 41028), (1144, 41863), (21563, 41924), (21563, 41796), (1658, 41349), (3192, 41863), (37930, 27605), (37946, 25541), (37946, 27589), (19540, 45995), (17528, 9095), (19924, 45099), (19796, 45227), (20052, 45227), (19576, 9095), (21624, 9095), (37946, 24640), (17530, 9089), (38841, 24646)]
private def lf_6 : List (Nat × Nat) := [(37946, 25537), (37946, 27585), (17530, 45953), (17530, 41857), (17530, 41861), (17528, 41863), (18042, 41349), (19576, 41863)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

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
private theorem cert_0 : check 2 1 (extend g_0 15 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 2 (extend g_0 15 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 11 (extend g_0 15 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 21 (extend g_0 15 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 52308) (b := 13227) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 52304) (b := 13231) sub' (by decide)
  · exact sound deg 5 2 _ sub' cert_1
  · exact good_sound (a := 52304) (b := 13231) sub' (by decide)
  · exact good_sound (a := 52692) (b := 12331) sub' (by decide)
  · exact good_sound (a := 52564) (b := 12459) sub' (by decide)
  · exact good_sound (a := 52820) (b := 12459) sub' (by decide)
  · exact good_sound (a := 52304) (b := 13231) sub' (by decide)
  · exact good_sound (a := 52304) (b := 13231) sub' (by decide)
  · exact sound deg 5 11 _ sub' cert_2
  · exact sound deg 5 21 _ sub' cert_3
  · exact good_sound (a := 52304) (b := 13231) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30404

theorem PEqualNP.Outside.L_lib_30404 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 11], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [3, 4], [5, 6], [6, 13], [0, 6], [0, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30404.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
