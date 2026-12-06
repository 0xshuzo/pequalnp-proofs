import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30650

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [4, 16], [5, 17], [18, 19], [7, 20], [8, 9], [9, 10], [0, 10], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7, 19], [6, 7], [7, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 21 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 22).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 22) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 22) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 22 ∧ st.testBit v = true}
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
  a.testBit 2 && b.testBit 21 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 21 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [1, 6, 0, 0, 7, 2, 8, 3, 9, 4, 10, 11, 12, 6, 0, 13, 5, 14, 15, 16, 17, 6]), (9, [0, 18, 19, 19, 19, 19, 19, 19, 20, 0, 0, 21, 22, 23, 24, 25, 26, 27, 19, 28, 29, 18]), (16, [30, 31, 32, 32, 0, 0, 33, 34, 35, 36, 37, 38, 39, 40, 31, 41, 0, 42, 43, 44, 45, 31]), (19, [46, 47, 48, 48, 48, 48, 0, 0, 49, 50, 51, 52, 53, 54, 47, 55, 56, 57, 58, 0, 59, 47]), (7, [60, 61, 62, 62, 62, 62, 63, 0, 0, 0, 64, 65, 66, 67, 61, 68, 69, 70, 62, 71, 72, 61]), (3, [73, 74, 75, 0, 0, 76, 77, 78, 79, 80, 81, 82, 83, 84, 74, 85, 0, 86, 87, 88, 89, 74])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(265213, 2121730), (330413, 3302738), (264893, 3171650), (264957, 2123010), (265213, 2122754), (267261, 2123778), (265213, 2125826), (330413, 3335506), (264893, 3302722), (527037, 3433794), (264893, 3695938), (264957, 3171586), (1219925, 2433706), (262908, 2127875), (263164, 2127875), (265212, 2125827), (267260, 2123779), (271356, 2119683), (1219925, 2450090), (295932, 2127875), (328700, 2127875), (394236, 2127875), (787452, 2127875), (1311740, 2127875), (67597, 3958754), (297973, 2187274), (65548, 3964899), (297653, 3237194), (68237, 3958114), (297717, 2188554), (68109, 3958242), (297973, 2188298)]
private def lf_1 : List (Nat × Nat) := [(67596, 3962851), (69644, 3960803), (73740, 3956707), (98316, 3964899), (297653, 3368266), (330381, 3695970), (592525, 3433826), (297717, 3237130), (788541, 2123650), (166869, 2973738), (524348, 2129795), (166613, 2975018), (789053, 2123138), (166869, 2974762), (788540, 2127747), (790588, 2125699), (794684, 2121603), (819260, 2129795), (852028, 2129795), (917564, 2129795), (786492, 2129795), (166613, 4023594), (264445, 2123266), (1215317, 2973866), (262332, 2129411), (262396, 2129411), (1219413, 2434218), (264444, 2127363), (266492, 2125315), (270588, 2121219), (295164, 2129411), (327932, 2129411)]
private def lf_2 : List (Nat × Nat) := [(393468, 2129411), (786684, 2129411), (1310972, 2129411), (2061, 4155378), (297973, 2121738), (12, 4161523), (264877, 3368274), (297653, 3171658), (2701, 4154738), (297717, 2123018), (2573, 4154866), (297973, 2122762), (2060, 4159475), (4108, 4157427), (8204, 4153331), (32780, 4161523), (297653, 3302730), (264845, 3892594), (526989, 3630450), (297717, 3171594)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 6 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 6
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 22) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 22, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 22, w ≠ v → w ∉ g v →
      (∀ u < 22, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (22, []) = entry at hc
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30650

theorem PEqualNP.Outside.L_lib_30650 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 16], [5, 17], [18, 19], [7, 20], [8, 9], [9, 10], [0, 10], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7, 19], [6, 7], [7, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30650.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
