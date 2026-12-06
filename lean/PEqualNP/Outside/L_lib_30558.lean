import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30558

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [4, 5], [5, 16], [6, 17], [18, 19], [8, 9], [20, 21], [0, 10], [0, 22], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [5, 6], [6, 7], [7, 8, 19], [7, 8], [9, 10, 21], [9, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 14 ∧ q 0 = 19 ∧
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
  a.testBit 14 && b.testBit 19 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 14 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 19 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(16, [13, 1, 14, 2, 14, 0, 0, 15, 4, 16, 11, 17, 18, 19, 14, 14, 0, 20, 21, 22, 23, 24, 12]), (22, [0, 0, 25, 26, 27, 28, 29, 30, 31, 30, 31, 32, 33, 34, 25, 35, 36, 37, 38, 31, 31, 31, 0]), (15, [39, 40, 41, 0, 0, 42, 43, 44, 40, 45, 40, 46, 47, 40, 41, 0, 3, 48, 49, 40, 50, 51, 40]), (4, [52, 53, 54, 53, 0, 0, 55, 56, 53, 57, 53, 58, 59, 53, 54, 54, 0, 60, 61, 53, 62, 63, 53]), (19, [64, 65, 66, 67, 68, 69, 70, 0, 0, 71, 72, 73, 74, 75, 5, 76, 77, 78, 79, 0, 80, 81, 82]), (7, [6, 83, 7, 84, 8, 85, 86, 0, 0, 0, 87, 88, 89, 90, 91, 9, 10, 92, 93, 94, 95, 96, 97]), (9, [0, 98, 99, 100, 101, 102, 103, 104, 105, 0, 0, 106, 107, 108, 99, 109, 110, 111, 112, 105, 105, 105, 113]), (12, [114, 0, 0, 115, 116, 117, 118, 119, 114, 114, 114, 114, 0, 120, 121, 122, 123, 124, 125, 114, 114, 114, 114]), (15, [39, 126, 41, 0, 0, 42, 43, 44, 127, 45, 128, 46, 47, 129, 41, 0, 130, 48, 49, 131, 50, 51, 132]), (2, [133, 134, 0, 0, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 0, 146, 147, 148, 149, 150, 151, 152]), (4, [153, 154, 155, 155, 0, 0, 156, 56, 157, 158, 159, 160, 161, 162, 155, 163, 0, 60, 164, 165, 166, 167, 168]), (21, [169, 170, 171, 172, 173, 174, 175, 176, 177, 0, 0, 178, 179, 180, 171, 181, 182, 183, 184, 177, 177, 0, 185]), (10, [0, 186, 187, 188, 189, 190, 191, 192, 193, 192, 0, 194, 195, 196, 187, 197, 198, 199, 200, 193, 193, 193, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(116757, 8267754), (114708, 8273899), (117397, 8267114), (117269, 8267242), (116756, 8271851), (118804, 8269803), (5522794, 637589), (248469, 8136042), (379541, 8004970), (5522794, 629397), (1165845, 7218666), (2214421, 6170090), (5621076, 670379), (114710, 8259560), (150189, 8193360), (81950, 8259552), (150205, 8127808), (81950, 7866240), (281341, 7865600), (5623124, 668331), (5625172, 666283), (114710, 8267752), (150189, 8226128), (150205, 8193344), (81950, 8259520), (150205, 8127744), (51205, 8333306), (81944, 7913351), (49156, 8339451), (314085, 7939354), (314053, 7939354), (51845, 8332666)]
private def lf_1 : List (Nat × Nat) := [(51717, 8332794), (51204, 8337403), (53252, 8335355), (445125, 7939354), (313989, 8070522), (1100293, 7284218), (2148869, 6235642), (51221, 8267754), (379621, 7873818), (49172, 8273899), (248485, 8136026), (51861, 8267114), (51733, 8267242), (51220, 8271851), (53268, 8269803), (182933, 8136042), (314005, 8004970), (1100309, 7218666), (2148885, 6170090), (5392298, 890965), (1166101, 925802), (1199019, 884820), (1166101, 917608), (1199021, 852048), (1133341, 917600), (1199037, 786496), (5391786, 891477), (1166101, 5121130), (1168149, 927850), (1166101, 929898), (1166101, 925800), (1199021, 884816)]
private def lf_2 : List (Nat × Nat) := [(1199037, 852032), (1133341, 917568), (1199037, 786432), (2214677, 6169706), (1166101, 7218282), (1166101, 5120106), (1428309, 663722), (1428309, 655528), (1395549, 655520), (1133341, 786624), (1428309, 4859050), (1430357, 665770), (1428309, 667818), (1428309, 663720), (278760, 7978775), (1330045, 655488), (1133341, 786560), (1330045, 524416), (2476885, 5907626), (1428309, 6956202), (1428309, 4858026), (1428821, 664234), (1426260, 669867), (1428821, 656040), (280813, 3736336), (1396061, 656032), (149693, 3932992), (1330557, 524928), (280829, 3670784), (1428308, 667819), (1430356, 665771), (1428821, 664232)]
private def lf_3 : List (Nat × Nat) := [(280813, 3769104), (280829, 3736320), (1330557, 656000), (149693, 3932928), (1428821, 4858538), (278780, 7872257), (5621078, 662185), (278764, 7937809), (5588318, 662177), (147644, 8134465), (5522814, 531073), (5621078, 670377), (283369, 7972118), (278764, 7970577), (278780, 7937793), (5522814, 662145), (147644, 8134401), (49158, 983280), (1100549, 983280), (52229, 983280), (57348, 983280), (1428293, 655536), (278776, 7913223), (4243462, 983280), (18437, 8366074), (16390, 1016056), (1395541, 688296), (281317, 7939354), (281285, 7939354), (19077, 8332666), (1067781, 1016056), (18949, 8365562)]
private def lf_4 : List (Nat × Nat) := [(19461, 1016056), (18436, 8370171), (20484, 8368123), (24580, 1016056), (16388, 8372219), (1395525, 688312), (412357, 7939354), (281221, 8070522), (311544, 7880455), (1067525, 7316986), (2116101, 6268410), (4210694, 1016056), (18461, 983264), (16414, 983264), (16412, 983264), (1330013, 721056), (1067805, 983264), (18973, 983264), (19485, 983264), (18460, 983264), (20508, 983264), (24604, 983264), (49180, 983264), (1329949, 721120), (344296, 7913239), (1067549, 983264), (2116125, 983264), (4210718, 983264), (3524949, 4859562), (117781, 4071914), (2474324, 4865707), (117781, 4063720)]
private def lf_5 : List (Nat × Nat) := [(150189, 3998032), (85021, 4063712), (150205, 3932480), (85021, 3670400), (281341, 3670272), (3524948, 4863659), (3526996, 4861611), (117781, 4071912), (150189, 4030800), (150205, 3998016), (85021, 4063680), (150205, 3932416), (117781, 8266218), (4311061, 4073450), (1426772, 670379), (4309014, 4065256), (150189, 3999056), (4276254, 4065248), (150205, 3933504), (4276254, 3671936), (281341, 3671296), (1428820, 668331), (1430868, 666283), (4309014, 4073448), (150189, 4031824), (150205, 3999040), (4276254, 4065216), (150205, 3933440)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30558

theorem PEqualNP.Outside.L_lib_30558 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 5], [5, 16], [6, 17], [18, 19], [8, 9], [20, 21], [0, 10], [0, 22], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [5, 6], [6, 7], [7, 8, 19], [7, 8], [9, 10, 21], [9, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30558.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
