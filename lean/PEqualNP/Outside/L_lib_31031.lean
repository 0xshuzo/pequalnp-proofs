import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31031

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 13], [3, 14], [4, 5], [15, 16], [6, 7], [7, 17], [8, 18], [9, 19], [20, 21], [11, 22], [12, 23], [0, 24], [2, 3], [3, 4], [5, 6, 16], [5, 6], [7, 8], [8, 9], [9, 10], [10, 11, 21], [10, 11], [11, 12], [0, 12], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 25).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 25) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 25) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 25 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 25 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 16 && closed g a && closed g b &&
    (List.range 25).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 16 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [1, 9, 2, 10, 3, 0, 0, 0, 11, 4, 12, 5, 13, 14, 6, 15, 16, 17, 7, 18, 19, 20, 21, 8, 22]), (23, [0, 23, 24, 25, 26, 27, 28, 28, 28, 28, 28, 28, 0, 29, 30, 31, 28, 28, 28, 28, 28, 28, 28, 0, 32]), (0, [0, 0, 0, 33, 34, 35, 36, 36, 36, 36, 36, 36, 36, 37, 38, 39, 36, 36, 36, 36, 36, 36, 36, 36, 36]), (14, [40, 41, 41, 0, 0, 42, 43, 44, 45, 46, 47, 48, 49, 50, 0, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60]), (18, [61, 62, 63, 64, 65, 66, 67, 67, 0, 0, 68, 69, 70, 71, 72, 73, 67, 67, 0, 74, 75, 76, 77, 78, 79]), (21, [80, 81, 82, 83, 84, 85, 86, 86, 86, 86, 0, 0, 87, 88, 89, 90, 86, 86, 86, 86, 86, 0, 91, 92, 93]), (2, [94, 95, 0, 0, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 0, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115]), (7, [116, 117, 118, 119, 120, 121, 122, 0, 0, 123, 124, 125, 126, 127, 128, 129, 122, 122, 0, 130, 131, 132, 133, 134, 135]), (11, [136, 137, 138, 139, 140, 141, 142, 142, 142, 142, 142, 0, 0, 143, 144, 145, 142, 142, 142, 142, 142, 142, 142, 0, 146])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(8234, 33546197), (1105879, 65576), (21509418, 12045013), (20984874, 12569557), (16789546, 16764885), (1105879, 73768), (41002, 33513429), (1089503, 65568), (21640490, 11913941), (21509162, 12045269), (22033450, 11520981), (23082026, 10472405), (20983850, 12570581), (16785450, 16768981), (9710250, 21747029), (8235, 16764884), (4904279, 11864744), (47, 16748496), (4887903, 11864736), (32831, 16715712), (4904279, 11872936), (47, 16764880), (47, 16748480), (26487466, 4969813), (21681494, 11864745), (46, 33529809), (21665118, 11864737), (46, 33497025), (21681494, 11872937), (46, 33546193), (46, 33529793), (16391, 98352)]
private def lf_1 : List (Nat × Nat) := [(16390, 98352), (21673306, 11881125), (1073095, 98352), (1073031, 98352), (1072903, 98352), (1072647, 98352), (23559, 98352), (22535, 98352), (20487, 98352), (24582, 98352), (1105863, 65584), (41018, 33513413), (1204103, 98352), (1335047, 98352), (1596935, 98352), (1072135, 98352), (2120711, 98352), (4216839, 98352), (8404999, 98352), (16793606, 98352), (17841706, 508117), (270506, 33283925), (1064491, 508116), (1236823, 327848), (1056303, 491728), (1220447, 327840), (1089087, 458944), (21247146, 12307285), (22033962, 8898773), (17051818, 16502613), (1236823, 336040), (1056303, 508112)]
private def lf_2 : List (Nat × Nat) := [(1056303, 491712), (21771434, 11782997), (22295722, 11258709), (23344298, 10210133), (21246122, 12308309), (17841706, 8896725), (17047722, 16506709), (16791594, 4178901), (2368170, 30137685), (14379, 4178900), (712023, 3474088), (6191, 4162512), (695647, 3474080), (38975, 4129728), (20198058, 13356373), (712023, 3482280), (6191, 4178896), (6191, 4162496), (24392362, 9162069), (16791594, 12567509), (20193962, 13360469), (7, 114744), (6, 114744), (1089495, 81960), (21673306, 11864741), (1056711, 114744), (1056647, 114744), (1056519, 114744), (1056263, 114744), (7175, 114744), (6151, 114744), (4103, 114744)]
private def lf_3 : List (Nat × Nat) := [(8198, 114744), (1089479, 81976), (57402, 33497029), (1187719, 114744), (1318663, 114744), (1580551, 114744), (1055751, 114744), (2104327, 114744), (4200455, 114744), (8388615, 114744), (16777222, 114744), (18104106, 245973), (8362, 33283925), (1326891, 245972), (1236823, 65704), (1318703, 229584), (1220447, 65696), (1351487, 196800), (21771562, 11782869), (20985002, 12307285), (22296362, 8636629), (16789674, 16502613), (1236823, 73896), (1318703, 245968), (1318703, 229568), (21509290, 11782997), (22033578, 11258709), (23082154, 10210133), (20983978, 12308309), (18104106, 8634581), (16785578, 16506709), (25178154, 8376277)]
private def lf_4 : List (Nat × Nat) := [(1321642, 21747029), (8396843, 8376276), (4904279, 3476136), (8388655, 8359888), (4887903, 3476128), (8421439, 8327104), (4904279, 3484328), (8388655, 8376272), (8388655, 8359872), (18098858, 4969813)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (25, [])
      decide (v < 25 ∧ (g v).length < 3) && (List.range 25).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 25) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 25, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 25, w ≠ v → w ∉ g v →
      (∀ u < 25, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (25, []) = entry at hc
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
private theorem cert_0 : check 3 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 25, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31031

theorem PEqualNP.Outside.L_lib_31031 : let N : List (List ℕ) := [[1, 2], [2, 13], [3, 14], [4, 5], [15, 16], [6, 7], [7, 17], [8, 18], [9, 19], [20, 21], [11, 22], [12, 23], [0, 24], [2, 3], [3, 4], [5, 6, 16], [5, 6], [7, 8], [8, 9], [9, 10], [10, 11, 21], [10, 11], [11, 12], [0, 12], [0, 1]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31031.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
