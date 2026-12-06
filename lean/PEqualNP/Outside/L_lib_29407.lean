import Mathlib

namespace PEqualNP.Outside.L_lib_29407

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [4, 5], [16, 17], [6, 7], [7, 8], [18, 19], [9, 20], [10, 21], [0, 22], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [5, 6, 17], [5, 6], [8, 9, 19], [8, 9], [9, 10], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 22 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 23).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 23) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 23) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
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
  a.testBit 4 && b.testBit 22 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 22 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(9, [201, 202, 203, 202, 204, 202, 204, 204, 204, 0, 0, 205, 206, 207, 202, 208, 204, 209, 204, 202, 210, 0, 202]), (2, [174, 175, 0, 0, 174, 2, 174, 174, 174, 174, 174, 174, 194, 195, 196, 0, 174, 197, 174, 198, 199, 200, 194]), (3, [176, 177, 178, 0, 0, 0, 179, 180, 181, 182, 183, 184, 185, 186, 177, 187, 188, 189, 190, 191, 192, 193, 177]), (19, [160, 161, 162, 161, 163, 161, 163, 161, 0, 0, 164, 165, 166, 167, 161, 168, 169, 170, 171, 0, 172, 173, 161]), (3, [145, 145, 145, 0, 0, 0, 146, 147, 148, 149, 150, 145, 151, 145, 152, 153, 154, 155, 156, 157, 158, 159, 145]), (3, [83, 83, 84, 0, 0, 0, 136, 137, 138, 139, 89, 83, 90, 83, 91, 92, 140, 141, 142, 143, 144, 98, 83]), (14, [67, 67, 0, 0, 124, 125, 126, 127, 128, 129, 74, 67, 75, 67, 0, 130, 131, 132, 133, 134, 135, 82, 67]), (15, [45, 119, 45, 0, 0, 47, 120, 49, 121, 51, 122, 53, 45, 54, 55, 0, 56, 57, 58, 59, 123, 61, 45]), (15, [45, 114, 45, 0, 0, 47, 115, 49, 116, 51, 117, 53, 45, 54, 55, 0, 56, 57, 58, 59, 118, 61, 45]), (12, [27, 0, 0, 99, 100, 101, 102, 103, 104, 105, 35, 27, 0, 106, 107, 108, 109, 110, 111, 112, 113, 44, 27]), (3, [83, 83, 84, 0, 0, 0, 85, 86, 87, 88, 89, 83, 90, 83, 91, 92, 93, 94, 95, 96, 97, 98, 83]), (14, [67, 67, 0, 0, 68, 69, 70, 71, 72, 73, 74, 67, 75, 67, 0, 76, 77, 78, 79, 80, 81, 82, 67]), (15, [45, 62, 45, 0, 0, 47, 63, 49, 64, 51, 65, 53, 45, 54, 55, 0, 56, 57, 58, 59, 66, 61, 45]), (15, [45, 46, 45, 0, 0, 47, 48, 49, 50, 51, 52, 53, 45, 54, 55, 0, 56, 57, 58, 59, 60, 61, 45]), (12, [27, 0, 0, 28, 29, 30, 31, 32, 33, 34, 35, 27, 0, 36, 37, 38, 39, 40, 41, 42, 43, 44, 27]), (21, [0, 16, 17, 16, 18, 16, 18, 16, 18, 16, 0, 19, 20, 21, 16, 22, 23, 24, 25, 16, 26, 0, 16])]]

def leaves : List (List (Nat × Nat)) := [
  [(1150293, 6832810), (2458580, 4214827), (2425808, 4214827), (2460628, 4214827), (1150293, 6836906), (2466772, 4214827), (2458576, 4214827), (1215829, 6898346), (1150293, 6963882), (1150293, 6570666), (3474384, 4214827), (65596, 4200449), (1156438, 4723369), (334801, 4202542), (1123678, 4723361), (65596, 4463553), (65596, 4463489), (65596, 4201217), (65596, 4200961), (65596, 4201473), (1164630, 4731561), (1156438, 4739753), (367569, 4202542), (131132, 4529089), (65596, 4594625), (65596, 4463361), (65596, 4725505), (65596, 5249537), (65596, 6297601), (329720, 4231173), (334841, 4243462), (329688, 4231205)],
  [(334521, 5293382), (67448, 4755589), (334585, 5293318), (1377784, 4231685), (334841, 4244486), (329720, 4229125), (329720, 4239365), (329720, 4247557), (395224, 4296741), (329688, 4362277), (67448, 5017605), (329720, 4755461), (334841, 5293062), (329720, 6328325), (343033, 4243462), (342713, 5293382), (342777, 5293318), (343033, 4244486), (343033, 5293062), (65596, 4220931), (351185, 4202542), (1115480, 4739745), (65596, 4484035), (65596, 4483971), (65596, 4221699), (65596, 4221443), (65596, 4221955), (65596, 4225027), (383953, 4202542), (131132, 4549571), (65596, 4615107), (65596, 4483843)],
  [(65596, 4745987), (65596, 5270019), (65596, 6318083), (98356, 4204555), (329712, 4204559), (98356, 4467659), (98356, 4467595), (98356, 4205323), (98356, 4205067), (98356, 4205579), (98356, 4208651), (98356, 4220939), (329712, 4237323), (163892, 4533195), (98356, 4598731), (98356, 4467467), (98356, 4729611), (98356, 5253643), (98356, 6301707), (1156438, 6820521), (335825, 4202542), (1123678, 6820513), (65596, 4464577), (65596, 4464513), (65596, 4202241), (65596, 4201985), (1164630, 6828713), (1156438, 6836905), (368593, 4202542), (131132, 4530113), (65596, 4595649), (65596, 4464385)],
  [(65596, 4726529), (65596, 5250561), (335865, 4243462), (2431673, 5293382), (2431737, 5293318), (2431993, 4244486), (2431993, 5293062), (344057, 4243462), (2439865, 5293382), (2439929, 5293318), (2440185, 4244486), (2440185, 5293062), (352209, 4202542), (1115480, 6836897), (65596, 4485059), (65596, 4484995), (65596, 4222723), (65596, 4222467), (384977, 4202542), (131132, 4550595), (65596, 4616131), (65596, 4484867), (65596, 4747011), (65596, 5271043), (98356, 4468683), (98356, 4468619), (98356, 4206347), (98356, 4206091), (163892, 4534219), (98356, 4599755), (98356, 4468491), (98356, 4730635)],
  [(98356, 5254667), (65584, 4204559), (65584, 4468687), (65584, 4468623), (65584, 4206351), (65584, 4206095), (65584, 4205583), (65584, 4208655), (65584, 4220943), (65584, 4237327), (131120, 4534223), (65584, 4599759), (65584, 4468495), (65584, 4730639), (65584, 5254671), (65584, 6301711), (886997, 4212266), (102229, 4735146), (884948, 4212266), (852176, 4212266), (2198357, 4736170), (886996, 4212266), (102229, 4739242), (893140, 4212266), (884944, 4212266), (167765, 4800682), (102229, 4866218), (102229, 4997290), (2198357, 5784746), (2984149, 4212266), (331733, 4243498), (98352, 4212743)],
  [(98352, 4214795), (331765, 4210698), (98352, 4204559), (2427573, 5260618), (98352, 5784970), (2427637, 5260554), (98352, 4212234), (2427893, 4211722), (333813, 4212746), (331765, 4214794), (331765, 4202506), (331765, 4243466), (2493109, 5326154), (2427573, 5391690), (2689781, 5522698), (2427637, 5784842), (2427893, 5260298), (98352, 6308874), (98352, 4198405), (339925, 4243498), (98352, 4214789), (98352, 4593605), (98352, 4724485), (98352, 5248517), (98352, 6295557), (363477, 6308906), (1150293, 4735658), (361428, 6301739), (328656, 6301743), (363476, 6308906), (1150293, 4739754), (369620, 6308906)],
  [(361424, 6308906), (1150293, 4866730), (1377232, 6308906)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 16 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 16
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
private theorem cert_0 : check 2 15 (extend g_0 5 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 5 2

private def g_s2 : Graph := extend g_s1 21 2

private def g_s3 : Graph := extend g_s2 9 0

private def g_s4 : Graph := extend g_s3 19 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 14 (extend g_s4 10 1) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 10 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 13 (extend g_s5 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 12 (extend g_s5 12 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 11 (extend g_s5 12 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 65596) (b := 4200449) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 13 _ sub' cert_2
  · exact good_sound (a := 334801) (b := 4202542) sub' (by decide)
  · exact good_sound (a := 1115480) (b := 4723361) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4463553) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4463489) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4201217) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4200961) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4201473) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4200449) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 12 _ sub' cert_3
  · exact sound deg 2 11 _ sub' cert_4
  · exact good_sound (a := 367569) (b := 4202542) sub' (by decide)
  · exact good_sound (a := 131132) (b := 4529089) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4594625) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4463361) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4725505) sub' (by decide)
  · exact good_sound (a := 65596) (b := 5249537) sub' (by decide)
  · exact good_sound (a := 65596) (b := 6297601) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4200449) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 10 (extend g_s4 10 5) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 14 _ sub' cert_1
  · exact good_sound (a := 1148244) (b := 4739755) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 1115472) (b := 4739755) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_5
  · exact good_sound (a := 1115472) (b := 4739755) sub' (by decide)
  · exact good_sound (a := 329680) (b := 4204591) sub' (by decide)
  · exact good_sound (a := 1115472) (b := 4739755) sub' (by decide)
  · exact good_sound (a := 329680) (b := 4204591) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1150292) (b := 4739755) sub' (by decide)
  · exact good_sound (a := 1152340) (b := 4737707) sub' (by decide)
  · exact good_sound (a := 1156436) (b := 4739755) sub' (by decide)
  · exact good_sound (a := 1164628) (b := 4731563) sub' (by decide)
  · exact good_sound (a := 1148240) (b := 4739755) sub' (by decide)
  · exact good_sound (a := 1115472) (b := 4739755) sub' (by decide)
  · exact good_sound (a := 1246544) (b := 4739755) sub' (by decide)
  · exact good_sound (a := 1377616) (b := 4739755) sub' (by decide)
  · exact good_sound (a := 1639760) (b := 4477611) sub' (by decide)
  · exact good_sound (a := 1115472) (b := 4739755) sub' (by decide)
  · exact good_sound (a := 3212624) (b := 4739755) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_3 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 19 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2196308) (b := 4739243) sub' (by decide)
  · exact good_sound (a := 101205) (b := 4735146) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 101205) (b := 4735146) sub' (by decide)
  · exact good_sound (a := 852176) (b := 4204591) sub' (by decide)
  · exact good_sound (a := 101205) (b := 4735146) sub' (by decide)
  · exact good_sound (a := 852176) (b := 4204591) sub' (by decide)
  · exact good_sound (a := 101205) (b := 4735146) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 101205) (b := 4736170) sub' (by decide)
  · exact good_sound (a := 103253) (b := 4737194) sub' (by decide)
  · exact good_sound (a := 101205) (b := 4739242) sub' (by decide)
  · exact good_sound (a := 101205) (b := 4726954) sub' (by decide)
  · exact good_sound (a := 101205) (b := 4735146) sub' (by decide)
  · exact good_sound (a := 884944) (b := 4204591) sub' (by decide)
  · exact good_sound (a := 166741) (b := 4800682) sub' (by decide)
  · exact good_sound (a := 101205) (b := 4866218) sub' (by decide)
  · exact good_sound (a := 101205) (b := 4997290) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 101205) (b := 5784746) sub' (by decide)
  · exact good_sound (a := 101205) (b := 6833322) sub' (by decide)
  · exact good_sound (a := 101205) (b := 4735146) sub' (by decide)

private def g_s6 : Graph := extend g_s2 9 2

private def g_s7 : Graph := extend g_s6 19 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 9 (extend g_s7 10 1) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 10 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 8 (extend g_s8 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 7 (extend g_s8 12 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 6 (extend g_s8 12 14) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 65596) (b := 4200449) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 8 _ sub' cert_7
  · exact good_sound (a := 335825) (b := 4202542) sub' (by decide)
  · exact good_sound (a := 1115480) (b := 6820513) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4464577) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4464513) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4202241) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4201985) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4201473) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4200449) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 7 _ sub' cert_8
  · exact sound deg 2 6 _ sub' cert_9
  · exact good_sound (a := 368593) (b := 4202542) sub' (by decide)
  · exact good_sound (a := 131132) (b := 4530113) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4595649) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4464385) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4726529) sub' (by decide)
  · exact good_sound (a := 65596) (b := 5250561) sub' (by decide)
  · exact good_sound (a := 65596) (b := 6297601) sub' (by decide)
  · exact good_sound (a := 65596) (b := 4200449) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 5 (extend g_s7 10 5) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 9 _ sub' cert_6
  · exact good_sound (a := 1148244) (b := 6836907) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 1115472) (b := 6826667) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_10
  · exact good_sound (a := 1115472) (b := 6826667) sub' (by decide)
  · exact good_sound (a := 329680) (b := 4204591) sub' (by decide)
  · exact good_sound (a := 1115472) (b := 6826667) sub' (by decide)
  · exact good_sound (a := 329680) (b := 4204591) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1150292) (b := 6836907) sub' (by decide)
  · exact good_sound (a := 1152340) (b := 6834859) sub' (by decide)
  · exact good_sound (a := 1156436) (b := 6836907) sub' (by decide)
  · exact good_sound (a := 1164628) (b := 6828715) sub' (by decide)
  · exact good_sound (a := 1148240) (b := 6836907) sub' (by decide)
  · exact good_sound (a := 1115472) (b := 6826667) sub' (by decide)
  · exact good_sound (a := 1246544) (b := 6836907) sub' (by decide)
  · exact good_sound (a := 1377616) (b := 6836907) sub' (by decide)
  · exact good_sound (a := 1639760) (b := 6574763) sub' (by decide)
  · exact good_sound (a := 1115472) (b := 6826667) sub' (by decide)
  · exact good_sound (a := 2426832) (b := 4204591) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_6 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 19 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 99156) (b := 4729003) sub' (by decide)
  · exact good_sound (a := 99156) (b := 4729003) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 99156) (b := 4729003) sub' (by decide)
  · exact good_sound (a := 852176) (b := 4204591) sub' (by decide)
  · exact good_sound (a := 99156) (b := 4729003) sub' (by decide)
  · exact good_sound (a := 852176) (b := 4204591) sub' (by decide)
  · exact good_sound (a := 99156) (b := 4729003) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 99156) (b := 4730027) sub' (by decide)
  · exact good_sound (a := 99156) (b := 4729003) sub' (by decide)
  · exact good_sound (a := 99156) (b := 4733099) sub' (by decide)
  · exact good_sound (a := 99156) (b := 4729003) sub' (by decide)
  · exact good_sound (a := 99156) (b := 4745387) sub' (by decide)
  · exact good_sound (a := 884944) (b := 4204591) sub' (by decide)
  · exact good_sound (a := 164692) (b := 4794539) sub' (by decide)
  · exact good_sound (a := 99156) (b := 4860075) sub' (by decide)
  · exact good_sound (a := 99156) (b := 4991147) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 99156) (b := 5778603) sub' (by decide)
  · exact good_sound (a := 99156) (b := 6826155) sub' (by decide)
  · exact good_sound (a := 99156) (b := 4729003) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_3 deg sub'
  · exact good_sound (a := 1150293) (b := 4735658) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 1150293) (b := 4735658) sub' (by decide)
  · exact good_sound (a := 328656) (b := 4204591) sub' (by decide)
  · exact good_sound (a := 1150293) (b := 4735658) sub' (by decide)
  · exact good_sound (a := 328656) (b := 4204591) sub' (by decide)
  · exact good_sound (a := 1150293) (b := 4735658) sub' (by decide)
  · exact good_sound (a := 328656) (b := 4204591) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1152341) (b := 4737706) sub' (by decide)
  · exact good_sound (a := 1150293) (b := 4739754) sub' (by decide)
  · exact good_sound (a := 1150293) (b := 4727466) sub' (by decide)
  · exact good_sound (a := 1150293) (b := 4735658) sub' (by decide)
  · exact good_sound (a := 361424) (b := 4204591) sub' (by decide)
  · exact good_sound (a := 1215829) (b := 4801194) sub' (by decide)
  · exact good_sound (a := 1150293) (b := 4866730) sub' (by decide)
  · exact good_sound (a := 1150293) (b := 4473514) sub' (by decide)
  · exact good_sound (a := 1150293) (b := 4735658) sub' (by decide)
  · exact good_sound (a := 1377232) (b := 4204591) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1150293) (b := 4735658) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 21 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1150293) (b := 6832810) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 1150293) (b := 6832810) sub' (by decide)
  · exact good_sound (a := 2425808) (b := 4204591) sub' (by decide)
  · exact good_sound (a := 1150293) (b := 6832810) sub' (by decide)
  · exact good_sound (a := 2425808) (b := 4204591) sub' (by decide)
  · exact good_sound (a := 1150293) (b := 6832810) sub' (by decide)
  · exact good_sound (a := 2425808) (b := 4204591) sub' (by decide)
  · exact good_sound (a := 1150293) (b := 6832810) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1152341) (b := 6834858) sub' (by decide)
  · exact good_sound (a := 1150293) (b := 6836906) sub' (by decide)
  · exact good_sound (a := 1150293) (b := 6824618) sub' (by decide)
  · exact good_sound (a := 1150293) (b := 6832810) sub' (by decide)
  · exact good_sound (a := 2458576) (b := 4204591) sub' (by decide)
  · exact good_sound (a := 1215829) (b := 6898346) sub' (by decide)
  · exact good_sound (a := 1150293) (b := 6963882) sub' (by decide)
  · exact good_sound (a := 1150293) (b := 6570666) sub' (by decide)
  · exact good_sound (a := 1150293) (b := 6832810) sub' (by decide)
  · exact good_sound (a := 3474384) (b := 4204591) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1150293) (b := 6832810) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 4 (extend g_0 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 3 (extend g_0 5 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 1 (extend g_0 5 15) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 0 (extend g_0 5 21) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 15 _ sub' cert_0
  · exact good_sound (a := 364501) (b := 4210730) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 364501) (b := 4210730) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_11
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2460373) (b := 5260586) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_12
  · exact good_sound (a := 2460629) (b := 4211754) sub' (by decide)
  · exact good_sound (a := 366549) (b := 4212778) sub' (by decide)
  · exact good_sound (a := 364501) (b := 4214826) sub' (by decide)
  · exact good_sound (a := 364501) (b := 4202538) sub' (by decide)
  · exact good_sound (a := 364501) (b := 4210730) sub' (by decide)
  · exact sound deg 3 1 _ sub' cert_13
  · exact good_sound (a := 430037) (b := 4276266) sub' (by decide)
  · exact good_sound (a := 364501) (b := 4341802) sub' (by decide)
  · exact good_sound (a := 2722517) (b := 5522730) sub' (by decide)
  · exact good_sound (a := 2460373) (b := 5784874) sub' (by decide)
  · exact good_sound (a := 2460629) (b := 5260330) sub' (by decide)
  · exact sound deg 2 0 _ sub' cert_14
  · exact good_sound (a := 364501) (b := 4210730) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29407

theorem PEqualNP.Outside.L_lib_29407 :
  let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 5], [16, 17], [6, 7], [7, 8], [18, 19], [9, 20], [10, 21], [0, 22], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [5, 6, 17], [5, 6], [8, 9, 19], [8, 9], [9, 10], [0, 10], [0, 1]]
  ∀ M : List (List ℕ), M.length = 23 →
    (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 22 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29407.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
