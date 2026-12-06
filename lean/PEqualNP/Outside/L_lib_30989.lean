import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30989

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[13, 14], [2, 15], [3, 4], [4, 5], [5, 16], [6, 7], [17, 18], [8, 9], [9, 19], [20, 21], [11, 22], [0, 12], [0, 1], [1, 2, 14], [1, 2], [2, 3], [5, 6], [7, 8, 18], [7, 8], [9, 10], [10, 11, 21], [10, 11], [11, 12]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 20 ∧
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
  a.testBit 0 && b.testBit 20 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 20 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [1, 12, 2, 0, 0, 0, 13, 4, 14, 5, 12, 6, 12, 15, 16, 12, 17, 18, 19, 20, 12, 7, 12]), (11, [0, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 0, 0, 31, 32, 33, 34, 35, 36, 37, 30, 30, 30]), (11, [0, 21, 3, 23, 24, 25, 26, 27, 28, 29, 30, 0, 0, 38, 39, 33, 34, 35, 36, 37, 30, 30, 30]), (15, [40, 40, 0, 0, 41, 42, 43, 44, 45, 46, 47, 48, 49, 40, 50, 0, 51, 52, 53, 54, 48, 55, 56]), (5, [57, 58, 57, 58, 57, 0, 0, 0, 59, 60, 58, 61, 58, 57, 62, 58, 63, 64, 65, 66, 58, 67, 58]), (7, [68, 69, 68, 69, 68, 68, 70, 0, 0, 0, 69, 71, 69, 68, 72, 69, 73, 70, 74, 75, 69, 76, 69]), (21, [77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 0, 0, 87, 77, 88, 89, 90, 91, 92, 93, 94, 0, 95]), (7, [96, 69, 96, 69, 96, 96, 97, 0, 0, 0, 69, 98, 69, 96, 99, 69, 100, 97, 101, 75, 69, 8, 69]), (5, [102, 58, 102, 58, 102, 0, 0, 0, 59, 103, 58, 104, 58, 102, 105, 58, 106, 64, 65, 66, 58, 9, 58]), (11, [0, 107, 108, 109, 110, 111, 112, 113, 114, 115, 10, 0, 0, 116, 117, 118, 119, 120, 121, 122, 123, 124, 11]), (21, [125, 125, 125, 125, 126, 126, 127, 127, 128, 128, 0, 0, 129, 125, 130, 131, 132, 127, 133, 134, 135, 0, 136]), (10, [137, 137, 137, 137, 137, 137, 137, 137, 137, 137, 0, 0, 138, 137, 139, 140, 141, 137, 142, 143, 144, 137, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2239477, 5280778), (2108085, 6198602), (2239221, 5805322), (2247669, 5288970), (2239477, 5297162), (2108085, 6264138), (2370293, 5936394), (2239221, 6067466), (2239477, 5805066), (4928853, 3181226), (40971, 8327156), (4928855, 3148456), (8207, 8327152), (8207, 8261600), (8207, 8261568), (8207, 7868288), (8207, 7868160), (8207, 7343616), (8207, 7343104), (49163, 8335348), (40971, 8343540), (4928855, 3181224), (8207, 8327136), (8207, 8261504), (8207, 8130432), (8207, 7867904), (4937045, 3189418), (4928853, 3197610), (40963, 8327164), (6469619, 1050636), (6469603, 1050636), (6469571, 1050636)]
private def lf_1 : List (Nat × Nat) := [(6338435, 1050636), (6338307, 1050636), (6338051, 1050636), (4240387, 4131836), (8205, 7379970), (45059, 8327164), (57347, 8327164), (6535139, 1050636), (6469507, 1050636), (6600579, 1050636), (6862339, 1050636), (6337539, 2034684), (4239363, 4132860), (8245, 7905162), (2304981, 5280810), (2304725, 5805354), (2107957, 5805450), (10293, 7903114), (24629, 7905162), (73781, 7905162), (2435797, 5936426), (2304725, 6067498), (2304981, 5805098), (2107445, 5805962), (8373, 7380490), (2304853, 5280938), (139509, 7380490), (141557, 7378442), (155893, 7380490), (205045, 7380490), (401653, 7380490), (2304853, 5805226)]
private def lf_2 : List (Nat × Nat) := [(2238709, 5281290), (2237429, 5282826), (732501, 3179178), (43019, 4129780), (732503, 3146408), (10255, 4129776), (10255, 4064224), (10255, 4064192), (10255, 3670912), (10255, 3670784), (10255, 3146240), (732501, 3183274), (43019, 4146164), (732503, 3179176), (10255, 4129760), (10255, 4064128), (10255, 3933056), (10255, 3670528), (10255, 3145728), (732501, 7377578), (8373, 7379978), (139509, 7379978), (141557, 7377930), (155893, 7379978), (205045, 7379978), (401653, 7379978), (8245, 7379978), (2304213, 5281322), (10293, 7377930), (24629, 7379978), (73781, 7379978), (4863477, 3180554)]
private def lf_3 : List (Nat × Nat) := [(6337707, 2034516), (4863479, 3147784), (6304943, 2034512), (4928991, 3147808), (6304959, 1968960), (4863359, 3148416), (6436095, 1575680), (4863487, 3148288), (5199349, 3188746), (6337707, 2050900), (4863479, 3180552), (6304959, 2034496), (6567167, 1706752), (6436095, 1837824), (6436095, 1575424), (6436863, 1050624), (4863487, 3147776), (2105359, 5245952), (2105407, 5245952), (2236671, 5245952), (2237439, 5245952), (2241535, 5245952), (2253823, 5245952), (2270207, 5245952), (2302975, 5245952), (2499583, 5245952), (2761727, 5245952), (667135, 3145728), (6435839, 1051648), (2238463, 5244928), (2242559, 5244928), (2254847, 5244928)]
private def lf_4 : List (Nat × Nat) := [(2271231, 5244928), (2303999, 5244928), (2500607, 5244928), (2239487, 1573888), (2239487, 1049600)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30989

theorem PEqualNP.Outside.L_lib_30989 : let N : List (List ℕ) := [[13, 14], [2, 15], [3, 4], [4, 5], [5, 16], [6, 7], [17, 18], [8, 9], [9, 19], [20, 21], [11, 22], [0, 12], [0, 1], [1, 2, 14], [1, 2], [2, 3], [5, 6], [7, 8, 18], [7, 8], [9, 10], [10, 11, 21], [10, 11], [11, 12]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30989.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
