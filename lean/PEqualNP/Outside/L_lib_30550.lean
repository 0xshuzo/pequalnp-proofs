import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30550

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [15, 16], [5, 17], [6, 18], [7, 19], [20, 21], [9, 10], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9, 21], [8, 9], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 24).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 24) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 24) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 24 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 24 ∧ st.testBit v = true}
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
  a.testBit 7 && b.testBit 12 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [18, 1, 19, 13, 19, 14, 19, 15, 0, 0, 0, 20, 19, 21, 22, 23, 24, 19, 16, 19, 25, 26, 27, 17]), (23, [0, 0, 28, 29, 28, 30, 28, 31, 28, 31, 31, 2, 28, 32, 33, 34, 35, 28, 36, 28, 31, 37, 38, 0]), (10, [0, 3, 39, 40, 39, 41, 39, 42, 39, 42, 0, 8, 39, 43, 44, 45, 46, 39, 47, 39, 42, 48, 49, 0]), (14, [50, 51, 0, 0, 52, 4, 53, 5, 54, 55, 56, 6, 51, 51, 0, 57, 58, 59, 7, 60, 61, 62, 63, 64]), (16, [65, 66, 67, 67, 0, 0, 68, 69, 70, 71, 72, 73, 67, 74, 66, 67, 0, 75, 76, 77, 69, 78, 79, 80]), (18, [81, 82, 83, 83, 83, 83, 0, 0, 84, 85, 86, 87, 83, 88, 82, 83, 83, 83, 0, 89, 90, 91, 92, 93]), (0, [0, 94, 95, 96, 97, 98, 99, 100, 100, 100, 100, 0, 0, 101, 102, 103, 104, 105, 106, 107, 100, 108, 109, 110]), (5, [111, 112, 113, 113, 113, 0, 0, 114, 115, 116, 117, 118, 113, 119, 112, 113, 113, 113, 0, 120, 114, 121, 122, 123]), (14, [124, 51, 0, 0, 52, 9, 53, 10, 54, 125, 56, 11, 51, 51, 0, 57, 58, 59, 12, 60, 126, 127, 128, 64]), (16, [65, 66, 67, 67, 0, 0, 68, 69, 70, 71, 72, 73, 67, 74, 66, 67, 0, 75, 76, 77, 69, 78, 79, 80]), (18, [81, 82, 83, 83, 83, 83, 0, 0, 84, 85, 86, 87, 83, 88, 82, 83, 83, 83, 0, 89, 90, 91, 92, 93]), (0, [0, 94, 95, 96, 97, 98, 99, 100, 100, 100, 100, 0, 0, 101, 102, 103, 104, 105, 106, 107, 100, 108, 109, 110]), (5, [111, 112, 113, 113, 113, 0, 0, 114, 115, 116, 117, 118, 113, 119, 112, 113, 113, 113, 0, 120, 114, 121, 122, 123]), (14, [129, 130, 0, 0, 131, 132, 133, 134, 135, 136, 137, 138, 130, 130, 0, 139, 140, 141, 142, 143, 134, 144, 145, 146]), (16, [147, 148, 148, 148, 0, 0, 149, 150, 151, 152, 153, 154, 148, 148, 148, 148, 0, 155, 156, 157, 150, 158, 159, 160]), (18, [161, 162, 162, 162, 162, 162, 0, 0, 163, 164, 165, 166, 162, 162, 162, 162, 162, 162, 0, 167, 168, 169, 170, 171]), (5, [172, 173, 173, 173, 173, 0, 0, 174, 175, 176, 177, 178, 173, 173, 173, 173, 173, 173, 0, 179, 174, 180, 181, 182]), (10, [0, 183, 39, 184, 39, 185, 39, 186, 39, 186, 0, 187, 39, 188, 189, 190, 191, 39, 192, 39, 186, 193, 194, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(9741994, 661845), (1355435, 659796), (9741994, 661844), (1363627, 667988), (1355435, 676180), (1388203, 692564), (1355435, 725332), (2404011, 1708372), (1355435, 2756948), (9741994, 4856149), (5548715, 9049428), (9733800, 684374), (9701024, 782686), (9438848, 1044862), (9741992, 676182), (9750184, 667990), (9733792, 749918), (9766560, 717150), (9700992, 782718), (11536000, 1044862), (13633152, 1044862), (5548715, 660820), (1345192, 684374), (1312416, 782686), (1050240, 1044862), (1353384, 676182), (1361576, 667990), (1345184, 749918), (1377952, 717150), (1312384, 782718), (3147392, 1044862), (5244544, 1044862)]
private def lf_1 : List (Nat × Nat) := [(9474044, 28675), (1085437, 28674), (1347245, 684370), (1347261, 553282), (1085181, 28930), (9473532, 4223491), (5278717, 8418306), (1380013, 717138), (1347245, 749906), (1347261, 684354), (1085181, 553218), (10522108, 5272067), (9473532, 6320643), (9474044, 4222979), (1085437, 8417282), (1073634, 104461), (1052661, 126986), (1073634, 102412), (1314485, 651594), (1117837, 815458), (1052405, 127242), (1073634, 12688909), (1073634, 8494093), (1073634, 104460), (1065442, 110604), (1314485, 782666), (1412749, 553314), (1052405, 651530), (1073634, 14786061), (1073634, 12688397), (1073634, 8493069), (1065346, 497725)]
private def lf_2 : List (Nat × Nat) := [(1183701, 389162), (1065346, 495676), (1183445, 389418), (1065346, 13082173), (1065346, 8887357), (1065346, 497724), (1065346, 503868), (1183445, 913706), (2113922, 14130749), (1065346, 15179325), (1065346, 13081661), (1065346, 8886333), (5546667, 9051476), (1083389, 30722), (1083385, 30722), (1050609, 30722), (1050593, 30722), (1050561, 30722), (1050497, 30722), (1091581, 22530), (1361577, 667990), (1083377, 30722), (1116145, 30722), (1181633, 30722), (1312641, 30722), (1574785, 30722), (3147649, 30722), (5244801, 30722), (9439105, 30722), (1335682, 235581), (1183701, 127018), (1335682, 233532)]
private def lf_3 : List (Nat × Nat) := [(1085101, 815426), (1183445, 127274), (1335682, 12820029), (1335682, 8625213), (1335682, 235580), (1327490, 241724), (1183445, 651562), (1335682, 14917181), (1335682, 12819517), (1335682, 8624189), (1085436, 28675), (1084924, 4223491), (2133500, 5272067), (1084924, 6320643), (1085436, 4222979), (1081848, 30723), (1081848, 28674), (5540525, 9074002), (1339043, 758108), (5540541, 8942914), (1068675, 1020284), (5278461, 8418562), (1081848, 12615171), (1081848, 8420355), (1081848, 30722), (1371811, 725340), (1404579, 692572), (5540541, 9073986), (1339011, 758140), (5278461, 8942850), (1081848, 14712323), (1081848, 12614659)]
private def lf_4 : List (Nat × Nat) := [(1081848, 8419331), (1049056, 129039), (1049056, 126990), (5507765, 9041226), (1126027, 921972), (5245685, 8516874), (1049056, 12713487), (1049056, 8518671), (1049056, 129038), (5507765, 9172298), (1420939, 659828), (5245685, 9041162), (1049056, 14810639), (1049056, 12712975), (1049056, 8517647), (1048960, 522303), (1048960, 520254), (5376725, 8779050), (1048960, 13106751), (1048960, 8911935), (1048960, 522302), (5376725, 9303338), (2097536, 14155327), (1048960, 15203903), (1048960, 13106239), (1048960, 8910911), (1311104, 260159), (1311104, 258110), (1093291, 921940), (5376725, 8516906), (1311104, 12844607), (1311104, 8649791)]
private def lf_5 : List (Nat × Nat) := [(1311104, 260158), (5376725, 9041194), (1311104, 14941759), (1311104, 12844095), (1311104, 8648767), (1353386, 9050453), (1345192, 9075031), (1312416, 9173343), (1050240, 9435519), (1355434, 9048405), (1353384, 9066839), (1361576, 9058647), (1345184, 9140575), (1377952, 9107807), (1312384, 9173375), (3147392, 9435519), (5244544, 9435519)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 18 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 18
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 24) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 24, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 24, w ≠ v → w ∉ g v →
      (∀ u < 24, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (24, []) = entry at hc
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30550

theorem PEqualNP.Outside.L_lib_30550 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [15, 16], [5, 17], [6, 18], [7, 19], [20, 21], [9, 10], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9, 21], [8, 9], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30550.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
