import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30543

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [11, 12], [3, 13], [4, 14], [5, 15], [6, 7], [7, 8], [8, 16], [0, 17], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [4, 5], [5, 6], [0, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 18).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 18) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 18) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 18 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 18 ∧ st.testBit v = true}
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
  a.testBit 5 && b.testBit 12 && closed g a && closed g b &&
    (List.range 18).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [1, 16, 0, 0, 17, 2, 18, 8, 19, 20, 21, 22, 0, 23, 12, 24, 13, 25]), (17, [0, 0, 26, 27, 28, 29, 29, 29, 29, 30, 31, 32, 33, 34, 35, 36, 37, 0]), (13, [38, 3, 39, 0, 0, 40, 4, 41, 5, 42, 43, 44, 39, 0, 45, 6, 46, 7]), (17, [0, 0, 33, 47, 48, 49, 49, 49, 49, 50, 51, 52, 53, 33, 54, 55, 56, 0]), (15, [57, 58, 59, 60, 60, 0, 0, 61, 62, 63, 64, 65, 60, 59, 60, 0, 66, 67]), (6, [68, 69, 70, 71, 72, 73, 0, 0, 0, 74, 75, 76, 77, 70, 78, 79, 80, 81]), (4, [82, 83, 84, 85, 0, 0, 86, 87, 88, 89, 90, 91, 85, 84, 85, 0, 92, 93]), (8, [0, 94, 95, 96, 97, 98, 98, 99, 0, 100, 101, 102, 103, 95, 104, 105, 106, 0]), (5, [107, 108, 109, 110, 111, 0, 0, 0, 112, 113, 114, 115, 9, 116, 117, 118, 119, 120]), (6, [121, 10, 122, 123, 124, 125, 0, 0, 0, 126, 127, 128, 70, 129, 130, 131, 132, 11]), (17, [0, 0, 133, 134, 135, 136, 136, 137, 137, 138, 139, 140, 137, 141, 142, 143, 137, 0]), (8, [0, 144, 145, 146, 147, 148, 148, 149, 0, 150, 151, 152, 149, 153, 154, 155, 149, 0]), (3, [156, 157, 156, 0, 0, 156, 158, 156, 159, 160, 161, 162, 163, 164, 0, 165, 156, 166]), (17, [0, 0, 167, 168, 169, 170, 170, 170, 170, 171, 172, 173, 33, 174, 175, 176, 14, 0]), (6, [177, 178, 179, 180, 181, 182, 0, 0, 0, 183, 184, 185, 70, 186, 187, 188, 80, 15]), (8, [0, 189, 190, 191, 192, 193, 193, 194, 0, 195, 196, 197, 198, 199, 200, 201, 198, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1021, 6146), (82605, 170322), (66237, 137538), (66301, 137474), (1533, 6658), (1021, 7170), (1021, 6144), (82605, 178514), (66237, 170306), (1021, 137218), (131580, 7683), (131576, 7683), (131568, 7683), (131552, 7683), (132092, 7171), (132604, 6659), (133628, 5635), (84651, 176468), (139760, 7683), (147936, 7683), (164320, 7683), (197088, 7683), (133626, 13829), (3067, 12292), (74405, 186714), (133498, 79493), (3579, 12804), (3067, 13316), (76453, 184666), (90789, 170330), (133626, 79365), (131576, 14342)]
private def lf_1 : List (Nat × Nat) := [(131568, 14342), (131552, 14342), (85163, 176980), (84651, 177492), (133624, 12294), (76455, 184664), (147936, 14342), (164320, 14342), (197088, 14342), (149994, 46613), (9189, 55322), (19435, 45076), (11239, 53272), (149866, 112277), (74469, 186650), (19947, 45588), (19435, 46100), (9189, 55320), (149994, 112149), (9189, 186394), (149930, 46677), (2170, 145157), (19371, 45140), (120, 147207), (112, 147207), (96, 147207), (2682, 144645), (3194, 144133), (2168, 145159), (11175, 53336), (16480, 147207), (32864, 147207)]
private def lf_2 : List (Nat × Nat) := [(149930, 112213), (133242, 14085), (149994, 13845), (41957, 22554), (19435, 12308), (44007, 20504), (107173, 153946), (149866, 79509), (107237, 153882), (19947, 12820), (19435, 13332), (41957, 22552), (149994, 79381), (41957, 153626), (2554, 144901), (84651, 45396), (504, 146951), (496, 146951), (352, 146951), (480, 146951), (3066, 144389), (3578, 143877), (2552, 144903), (207527, 53592), (16864, 146951), (33248, 146951), (66016, 146951), (573, 203138), (18474, 243669), (60, 204675), (56, 204675), (48, 204675)]
private def lf_3 : List (Nat × Nat) := [(149802, 112341), (18986, 243157), (19498, 242645), (2108, 202627), (8240, 204675), (16416, 245727), (32800, 204675), (66109, 137602), (149546, 112597), (637, 203138), (124, 204675), (120, 204675), (112, 204675), (96, 204675), (636, 204163), (1148, 203651), (2172, 202627), (8304, 204675), (16480, 204675), (32864, 204675), (66173, 137602), (131452, 73347), (131448, 73347), (131440, 73347), (131424, 73347), (2174, 201088), (131964, 72835), (132476, 72323), (133500, 71299), (139632, 73347), (147808, 73347), (164192, 73347)]
private def lf_4 : List (Nat × Nat) := [(131709, 72066), (380, 73347), (376, 73347), (368, 73347), (352, 73347), (133759, 70016), (892, 72835), (1404, 72323), (2428, 71299), (8560, 73347), (16736, 73347), (33120, 73347), (66221, 186706), (9205, 6154), (74421, 137546), (74485, 137482), (9717, 6666), (9205, 7178), (9205, 6152), (11255, 4104), (74413, 186706), (74421, 170314), (9205, 137226), (131580, 73219), (131576, 73219), (131568, 73219), (131552, 73219), (132092, 72707), (132604, 72195), (133628, 71171), (139760, 73219), (147936, 73219)]
private def lf_5 : List (Nat × Nat) := [(164320, 73219), (2687, 200960), (2174, 200960), (124, 204547), (120, 204547), (112, 204547), (96, 204547), (2686, 200960), (3198, 200960), (2172, 202499), (8304, 204547), (16480, 204547), (32864, 204547), (131709, 71938), (508, 73219), (504, 73219), (496, 73219), (352, 73219), (480, 73219), (1020, 72707), (1532, 72195), (2556, 71171), (133759, 69888), (8688, 73219), (16864, 73219), (33248, 73219)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 16 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (18, [])
      decide (v < 18 ∧ (g v).length < 3) && (List.range 18).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 16
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 18) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 18, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 18, w ≠ v → w ∉ g v →
      (∀ u < 18, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (18, []) = entry at hc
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30543

theorem PEqualNP.Outside.L_lib_30543 : let N : List (List ℕ) := [[9, 10], [11, 12], [3, 13], [4, 14], [5, 15], [6, 7], [7, 8], [8, 16], [0, 17], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [4, 5], [5, 6], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30543.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
