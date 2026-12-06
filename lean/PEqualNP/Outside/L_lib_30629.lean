import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30629

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [15, 16], [5, 6], [17, 18], [7, 19], [8, 9], [9, 20], [21, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [6, 7, 18], [6, 7], [7, 8], [9, 10], [0, 10, 22], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 18 ∧ q 0 = 23 ∧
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
  a.testBit 18 && b.testBit 23 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 18 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 23 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [1, 17, 2, 17, 3, 17, 4, 0, 0, 0, 18, 19, 20, 17, 17, 17, 17, 17, 21, 16, 22, 23, 24, 17]), (22, [0, 25, 26, 25, 27, 25, 28, 25, 28, 28, 0, 29, 30, 31, 32, 33, 34, 25, 28, 28, 35, 36, 0, 25]), (12, [37, 0, 0, 38, 39, 40, 41, 42, 43, 44, 45, 37, 0, 46, 47, 48, 49, 50, 41, 51, 52, 53, 54, 37]), (2, [55, 55, 0, 0, 0, 56, 57, 58, 59, 60, 61, 55, 55, 55, 55, 62, 63, 64, 57, 65, 66, 67, 68, 55]), (2, [69, 69, 0, 0, 0, 56, 5, 58, 70, 71, 72, 69, 69, 69, 69, 62, 63, 73, 58, 74, 75, 76, 77, 69]), (4, [78, 78, 78, 78, 0, 0, 0, 79, 80, 81, 82, 78, 78, 78, 78, 78, 78, 6, 79, 83, 84, 85, 86, 78]), (5, [87, 87, 87, 87, 87, 0, 88, 7, 89, 90, 91, 87, 87, 87, 87, 87, 87, 0, 0, 92, 93, 94, 95, 87]), (12, [96, 0, 0, 97, 98, 99, 8, 42, 100, 101, 102, 96, 0, 103, 104, 105, 106, 107, 42, 108, 109, 110, 111, 96]), (18, [112, 113, 114, 115, 116, 117, 0, 0, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 0, 128, 129, 130, 131, 9]), (10, [0, 132, 133, 134, 135, 136, 137, 10, 137, 13, 0, 138, 139, 140, 141, 142, 143, 144, 137, 137, 137, 145, 146, 0]), (20, [147, 148, 149, 150, 151, 152, 153, 11, 153, 0, 0, 154, 155, 156, 157, 158, 159, 160, 153, 153, 0, 161, 162, 163]), (19, [164, 165, 166, 167, 168, 169, 170, 0, 0, 171, 172, 173, 174, 175, 176, 177, 178, 179, 170, 0, 12, 180, 181, 182]), (8, [183, 184, 185, 186, 187, 188, 189, 190, 0, 0, 191, 192, 193, 194, 195, 196, 197, 198, 189, 189, 0, 199, 200, 190]), (20, [147, 148, 149, 150, 151, 152, 153, 14, 153, 0, 0, 154, 155, 156, 157, 158, 159, 160, 153, 153, 0, 161, 162, 163]), (19, [164, 165, 166, 167, 168, 169, 170, 0, 0, 201, 172, 173, 174, 175, 176, 177, 178, 179, 170, 0, 15, 180, 181, 182]), (8, [183, 184, 185, 186, 187, 188, 189, 202, 0, 0, 191, 192, 193, 194, 195, 196, 197, 198, 189, 189, 0, 199, 200, 202]), (6, [203, 204, 205, 204, 206, 204, 0, 0, 207, 208, 209, 210, 211, 212, 213, 214, 215, 204, 216, 0, 217, 218, 219, 204])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2886485, 8642730), (2886485, 8643754), (2888533, 8644778), (2886485, 8646826), (262272, 16514943), (2886485, 9692330), (4983637, 10740906), (2886485, 12838058), (1838421, 14934698), (7078740, 8648875), (7078736, 8648879), (4981568, 8648895), (7080788, 8646827), (7082836, 8644779), (7086932, 8640683), (7095124, 8632491), (7111504, 8616111), (7144272, 8583343), (8127296, 8648895), (7078720, 8648895), (262356, 8394753), (2398889, 9987414), (2890577, 8642734), (2366113, 10085726), (2888513, 8642750), (2364033, 10216830), (262356, 15736577), (262356, 14687745), (262356, 8395777), (2407081, 9979222), (2415273, 9971030), (2923345, 8609966)]
private def lf_1 : List (Nat × Nat) := [(2956113, 8577198), (295084, 16392001), (262356, 16260865), (262356, 15736321), (262356, 14687233), (262356, 12590081), (262352, 8419335), (2362021, 10085722), (2886469, 8642746), (2361989, 10216826), (262352, 15761159), (262352, 14712327), (262352, 8420359), (2394789, 10052954), (2427557, 10020186), (262320, 16416583), (262352, 16285447), (262352, 15760903), (262352, 14711815), (262352, 12614663), (262336, 8419335), (262336, 15761159), (262336, 14712327), (262336, 8420359), (2493061, 10085722), (262336, 16285447), (262336, 15760903), (262336, 14711815), (262336, 12614663), (262336, 8517663), (2362005, 10216810), (262336, 15859487)]
private def lf_2 : List (Nat × Nat) := [(262336, 14810655), (262336, 8518687), (262336, 16383775), (262336, 15859231), (262336, 14810143), (262336, 12712991), (262336, 8517695), (2493077, 10085738), (262336, 15859519), (262336, 14810687), (262336, 8518719), (262336, 16383807), (262336, 15859263), (262336, 14810175), (262336, 12713023), (262336, 8394753), (2398889, 10118486), (2366129, 9987398), (2366113, 10216798), (262336, 15736577), (262336, 14687745), (262336, 8395777), (2407081, 10110294), (2415273, 10102102), (2398881, 10184030), (2431649, 10151262), (2497153, 10085726), (262336, 16260865), (262336, 15736321), (262336, 14687233), (262336, 12590081), (395285, 16377834)]
private def lf_3 : List (Nat × Nat) := [(303150, 16261057), (294956, 16261057), (294952, 16416727), (262192, 16285639), (262176, 16515039), (2493205, 9036010), (2492949, 10085866), (396309, 9036010), (305198, 16259009), (307242, 16388053), (303148, 16261057), (311340, 16261057), (294944, 16482271), (327712, 16449503), (393216, 16383999), (3017493, 8511722), (3541525, 9036010), (2492437, 14280682), (4589589, 12183530), (1877354, 14817941), (1836356, 14940859), (1869160, 14842519), (1836368, 14940847), (1836384, 14940831), (1836352, 14940863), (1838404, 14938811), (1840448, 14936767), (1844548, 14932667), (1852740, 14924475), (1869136, 14908079), (1901904, 14875311), (1967424, 14809791)]
private def lf_4 : List (Nat × Nat) := [(3933504, 12843711), (6030656, 10746559), (1839425, 14935742), (1876330, 14818965), (1835332, 14941883), (1868136, 14843543), (1835344, 14941871), (1835360, 14941855), (1835328, 14941887), (1837380, 14939835), (1839424, 14937791), (1843524, 14933691), (1851716, 14925499), (1868112, 14909103), (1900880, 14876335), (1966400, 14810815), (3936577, 12838590), (6033729, 10741438), (2360960, 10221951), (790593, 15984574), (827498, 15867797), (786500, 15990715), (819304, 15892375), (786512, 15990703), (786528, 15990687), (786496, 15990719), (2888257, 9692606), (791617, 9691582), (788548, 15988667), (790592, 15986623), (794692, 15982523), (802884, 15974331)]
private def lf_5 : List (Nat × Nat) := [(819280, 15957935), (852048, 15925167), (917568, 15859647), (2887745, 13887422), (4984897, 11790270), (1311104, 9173119), (790849, 14935742), (827754, 14818965), (786756, 14941883), (819560, 14843543), (786768, 14941871), (786784, 14941855), (786752, 14941887), (3936833, 8643006), (3936833, 8644030), (788804, 14939835), (790848, 14937791), (794948, 14933691), (803140, 14925499), (819536, 14909103), (852304, 14876335), (917824, 14810815), (2888001, 12838590), (4985153, 10741438), (2885184, 9697727), (3933760, 8649151), (264277, 16508842), (786560, 8648831), (262228, 16514987), (262224, 16514991), (2362197, 9167018), (2361941, 10216874)]
private def lf_6 : List (Nat × Nat) := [(265301, 9167018), (264276, 16512939), (266324, 16510891), (270420, 16506795), (278612, 16498603), (294992, 16482223), (327760, 16449455), (262208, 16515007), (3410517, 9167018), (2361429, 14411690), (4458581, 12314538)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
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
private theorem cert_0 : check 2 1 (extend g_0 7 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 3 (extend g_0 7 4) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 7 6

private def g_s2 : Graph := extend g_s1 2 6

private def g_s3 : Graph := extend g_s2 4 17

private def g_s4 : Graph := extend g_s3 5 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 8 (extend g_s4 12 6) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 262336) (b := 8394753) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2398889) (b := 10118486) sub' (by decide)
  · exact good_sound (a := 2366129) (b := 9987398) sub' (by decide)
  · exact good_sound (a := 2366113) (b := 10216798) sub' (by decide)
  · exact sound deg 6 8 _ sub' cert_3
  · exact good_sound (a := 2364033) (b := 10216830) sub' (by decide)
  · exact good_sound (a := 262336) (b := 15736577) sub' (by decide)
  · exact good_sound (a := 262336) (b := 14687745) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8395777) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8394753) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2407081) (b := 10110294) sub' (by decide)
  · exact good_sound (a := 2415273) (b := 10102102) sub' (by decide)
  · exact good_sound (a := 2398881) (b := 10184030) sub' (by decide)
  · exact good_sound (a := 2431649) (b := 10151262) sub' (by decide)
  · exact good_sound (a := 2497153) (b := 10085726) sub' (by decide)
  · exact good_sound (a := 2364033) (b := 10216830) sub' (by decide)
  · exact good_sound (a := 262336) (b := 16260865) sub' (by decide)
  · exact good_sound (a := 262336) (b := 15736321) sub' (by decide)
  · exact good_sound (a := 262336) (b := 14687233) sub' (by decide)
  · exact good_sound (a := 262336) (b := 12590081) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8394753) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 262336) (b := 8517695) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517695) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517695) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517695) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517695) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2493077) (b := 10085738) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 262336) (b := 15859519) sub' (by decide)
  · exact good_sound (a := 262336) (b := 14810687) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8518719) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517695) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517695) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517695) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517695) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517695) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517695) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 262336) (b := 16383807) sub' (by decide)
  · exact good_sound (a := 262336) (b := 15859263) sub' (by decide)
  · exact good_sound (a := 262336) (b := 14810175) sub' (by decide)
  · exact good_sound (a := 262336) (b := 12713023) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517695) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 262336) (b := 8517663) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517663) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517663) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517663) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2362005) (b := 10216810) sub' (by decide)
  · exact good_sound (a := 262336) (b := 15859487) sub' (by decide)
  · exact good_sound (a := 262336) (b := 14810655) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8518687) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517663) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517663) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517663) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517663) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517663) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517663) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 2362005) (b := 10216810) sub' (by decide)
  · exact good_sound (a := 262336) (b := 16383775) sub' (by decide)
  · exact good_sound (a := 262336) (b := 15859231) sub' (by decide)
  · exact good_sound (a := 262336) (b := 14810143) sub' (by decide)
  · exact good_sound (a := 262336) (b := 12712991) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8517663) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 262336) (b := 8419335) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8419335) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2362021) (b := 10085722) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2361989) (b := 10216826) sub' (by decide)
  · exact good_sound (a := 262336) (b := 15761159) sub' (by decide)
  · exact good_sound (a := 262336) (b := 14712327) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8420359) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8419335) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8419335) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8419335) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8419335) sub' (by decide)
  · exact good_sound (a := 2394789) (b := 10052954) sub' (by decide)
  · exact good_sound (a := 2427557) (b := 10020186) sub' (by decide)
  · exact good_sound (a := 2493061) (b := 10085722) sub' (by decide)
  · exact good_sound (a := 2361989) (b := 10216826) sub' (by decide)
  · exact good_sound (a := 262336) (b := 16285447) sub' (by decide)
  · exact good_sound (a := 262336) (b := 15760903) sub' (by decide)
  · exact good_sound (a := 262336) (b := 14711815) sub' (by decide)
  · exact good_sound (a := 262336) (b := 12614663) sub' (by decide)
  · exact good_sound (a := 262336) (b := 8419335) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 16 (extend g_0 7 19) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 2886485) (b := 8642730) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 2886485) (b := 8642730) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_2
  · exact good_sound (a := 2886485) (b := 8642730) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2886485) (b := 8643754) sub' (by decide)
  · exact good_sound (a := 2888533) (b := 8644778) sub' (by decide)
  · exact good_sound (a := 2886485) (b := 8646826) sub' (by decide)
  · exact good_sound (a := 2886485) (b := 8642730) sub' (by decide)
  · exact good_sound (a := 2886485) (b := 8642730) sub' (by decide)
  · exact good_sound (a := 2886485) (b := 8642730) sub' (by decide)
  · exact good_sound (a := 2886485) (b := 8642730) sub' (by decide)
  · exact good_sound (a := 2886485) (b := 8642730) sub' (by decide)
  · exact good_sound (a := 262272) (b := 16514943) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_4
  · exact good_sound (a := 2886485) (b := 9692330) sub' (by decide)
  · exact good_sound (a := 4983637) (b := 10740906) sub' (by decide)
  · exact good_sound (a := 2886485) (b := 12838058) sub' (by decide)
  · exact good_sound (a := 2886485) (b := 8642730) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30629

theorem PEqualNP.Outside.L_lib_30629 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [15, 16], [5, 6], [17, 18], [7, 19], [8, 9], [9, 20], [21, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [6, 7, 18], [6, 7], [7, 8], [9, 10], [0, 10, 22], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 18 ∧ q 0 = 23 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30629.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
