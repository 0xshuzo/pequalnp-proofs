import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31084

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27], [27, 28], [28, 29], [29, 30], [30, 31], [31, 32], [32, 33], [33, 34], [0, 34], [0, 1]]

def dom0 : List Nat := [34359738360, 34359738353, 34359738339, 34359738311, 34359738255, 34359738143, 34359737919, 34359737471, 34359736575, 34359734783, 34359731199, 34359724031, 34359709695, 34359681023, 34359623679, 34359508991, 34359279615, 34358820863, 34357903359, 34356068351, 34352398335, 34345058303, 34330378239, 34301018111, 34242297855, 34124857343, 33889976319, 33420214271, 32480690175, 30601641983, 26843545599, 19327352831, 4294967295, 8589934590, 17179869180]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 35, ∃ w < 35, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 35) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 35).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 2 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 35, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 35) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 35 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 35 ∧ s.testBit y = true}
  have step (y : V) : ∃ w : V, w.val ∈ m y.val := by
    have h := List.all_eq_true.mp hc y.val (List.mem_range.mpr y.property.1)
    simp only [y.property.2, Bool.not_true, Bool.false_or, gok, Bool.or_eq_true,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨w, hw, hb, ht⟩ | hdom
    · exact ⟨⟨w, hb, ht⟩, sub _ y.property.1 _ hw⟩
    · obtain ⟨w, hb, hdw, hwm⟩ := hI y.val y.property.1
      have hbit : ((d.getD y.val 0) &&& s).testBit w = true := by rw [hdom]; exact hdw
      rw [Nat.testBit_and, Bool.and_eq_true] at hbit
      exact ⟨⟨w, hb, hbit.2⟩, hwm⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ y => (step y).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

private theorem goodD_sound {m : Graph} {d : List Nat} {a b : Nat}
    (sub : ∀ x < 35, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 35) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 2 < 35) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 11453246123, 22906492244, 0, 0), (0, 11453246123, 5726623060, 0, 0), (0, 7158278827, 1431655764, 0, 0), (0, 27559373483, 357913940, 0, 0), (0, 27827808939, 89478484, 0, 0), (0, 27894917803, 22369620, 0, 0), (0, 27911695019, 5592404, 0, 0), (0, 27915889323, 1398100, 0, 0), (0, 27916937899, 349524, 0, 0), (0, 27917200043, 87380, 0, 0), (0, 27917265579, 21844, 0, 0), (0, 27917281963, 5460, 0, 0), (0, 27917286059, 1364, 0, 0), (0, 27917287083, 340, 0, 0), (0, 27917287339, 84, 0, 0), (0, 8589934593, 25769803774, 0, 0), (0, 17179869185, 17179869182, 0, 0), (0, 11453246121, 22906492246, 0, 0), (0, 14316557649, 20043180718, 0, 0), (0, 22906492241, 11453246126, 0, 0), (0, 20043180715, 14316557652, 0, 0), (0, 12884901889, 21474836478, 0, 0), (0, 17895697067, 16464041300, 0, 0), (0, 30780598955, 3579139412, 0, 0), (0, 11811160065, 22548578302, 0, 0), (0, 3579139409, 30780598958, 0, 0), (0, 5726623057, 28633115310, 0, 0), (0, 17358826155, 17000912212, 0, 0), (0, 30243728043, 4116010324, 0, 0), (0, 33464953515, 894784852, 0, 0), (0, 12616466433, 21743271934, 0, 0), (0, 894784849, 33464953518, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1431655761, 32928082606, 0, 0), (0, 10021590353, 24338148014, 0, 0), (0, 27201459537, 7158278830, 0, 0), (0, 17224608427, 17135129940, 0, 0), (0, 30109510315, 4250228052, 0, 0), (0, 34136042155, 223696212, 0, 0), (0, 12817793025, 21541945342, 0, 0), (0, 223696209, 34136042158, 0, 0), (0, 357913937, 34001824430, 0, 0), (0, 8947848529, 25411889838, 0, 0), (0, 26127717713, 8232020654, 0, 0), (0, 11095332177, 23264406190, 0, 0), (0, 15390299473, 18969438894, 0, 0), (0, 17191053995, 17168684372, 0, 0), (0, 30075955883, 4283782484, 0, 0), (0, 34303814315, 55924052, 0, 0), (0, 12868124673, 21491613694, 0, 0), (0, 55924049, 34303814318, 0, 0), (0, 89478481, 34270259886, 0, 0), (0, 8679413073, 25680325294, 0, 0), (0, 25859282257, 8500456110, 0, 0), (0, 12437509457, 21922228910, 0, 0), (0, 15121864017, 19237874350, 0, 0), (0, 13981009, 34342961158, 0, 0), (0, 17182665387, 17177072980, 0, 0), (0, 30067567275, 4292171092, 0, 0), (0, 34345757355, 13981012, 0, 0), (0, 12880707585, 21479030782, 0, 0), (0, 13981009, 34345757358, 0, 0), (0, 3495249, 34355544070, 0, 0), (0, 22369617, 34337368750, 0, 0), (0, 8612304209, 25747434158, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 25792173393, 8567564974, 0, 0), (0, 12773053777, 21586684590, 0, 0), (0, 15054755153, 19304983214, 0, 0), (0, 17180568235, 17179170132, 0, 0), (0, 30065470123, 4294268244, 0, 0), (0, 34356243115, 3495252, 0, 0), (0, 12883853313, 21475885054, 0, 0), (0, 3495249, 34356243118, 0, 0), (0, 873809, 34358689798, 0, 0), (0, 5592401, 34354145966, 0, 0), (0, 8595526993, 25764211374, 0, 0), (0, 25775396177, 8584342190, 0, 0), (0, 12856939857, 21502798510, 0, 0), (0, 15037977937, 19321760430, 0, 0), (0, 17180043947, 17179694420, 0, 0), (0, 30064945835, 4294792532, 0, 0), (0, 34358864555, 873812, 0, 0), (0, 12884639745, 21475098622, 0, 0), (0, 873809, 34358864558, 0, 0), (0, 218449, 34359476230, 0, 0), (0, 1398097, 34358340270, 0, 0), (0, 8591332689, 25768405678, 0, 0), (0, 25771201873, 8588536494, 0, 0), (0, 12877911377, 21481826990, 0, 0), (0, 15033783633, 19325954734, 0, 0), (0, 17179912875, 17179825492, 0, 0), (0, 30064814763, 4294923604, 0, 0), (0, 34359519915, 218452, 0, 0), (0, 12884836353, 21474902014, 0, 0), (0, 218449, 34359519918, 0, 0), (0, 54609, 34359672838, 0, 0), (0, 349521, 34359388846, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8590284113, 25769454254, 0, 0), (0, 25770153297, 8589585070, 0, 0), (0, 12883154257, 21476584110, 0, 0), (0, 15032735057, 19327003310, 0, 0), (0, 17179880107, 17179858260, 0, 0), (0, 30064781995, 4294956372, 0, 0), (0, 34359683755, 54612, 0, 0), (0, 12884885505, 21474852862, 0, 0), (0, 54609, 34359683758, 0, 0), (0, 13649, 34359721990, 0, 0), (0, 87377, 34359650990, 0, 0), (0, 8590021969, 25769716398, 0, 0), (0, 25769891153, 8589847214, 0, 0), (0, 12884464977, 21475273390, 0, 0), (0, 15032472913, 19327265454, 0, 0), (0, 17179871915, 17179866452, 0, 0), (0, 30064773803, 4294964564, 0, 0), (0, 34359724715, 13652, 0, 0), (0, 12884897793, 21474840574, 0, 0), (0, 13649, 34359724718, 0, 0), (0, 3409, 34359734278, 0, 0), (0, 21841, 34359716526, 0, 0), (0, 8589956433, 25769781934, 0, 0), (0, 25769825617, 8589912750, 0, 0), (0, 12884792657, 21474945710, 0, 0), (0, 15032407377, 19327330990, 0, 0), (0, 17179869867, 17179868500, 0, 0), (0, 30064771755, 4294966612, 0, 0), (0, 34359734955, 3412, 0, 0), (0, 12884900865, 21474837502, 0, 0), (0, 3409, 34359734958, 0, 0), (0, 849, 34359737518, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 17179869355, 17179869012, 0, 0), (0, 12884901633, 21474836734, 0, 0), (0, 209, 34359738158, 0, 0), (0, 17179869227, 17179869140, 0, 0), (0, 12884901825, 21474836542, 0, 0), (0, 49, 34359738318, 0, 0), (0, 11, 17179869172, 0, 0), (2, 3, 34359738318, 133, 134), (2, 0, 12884901825, 132, 135), (2, 5, 17179869227, 131, 136), (2, 5, 34359738158, 130, 137), (2, 0, 12884901633, 129, 138), (2, 7, 17179869355, 128, 139), (2, 7, 34359737518, 127, 140), (2, 9, 34359734958, 126, 141), (2, 0, 12884900865, 125, 142), (2, 9, 34359734955, 124, 143), (2, 9, 30064771755, 123, 144), (2, 9, 17179869867, 122, 145), (2, 14, 15032407377, 121, 146), (2, 14, 12884792657, 120, 147), (2, 14, 25769825617, 119, 148), (2, 14, 8589956433, 118, 149), (2, 14, 21841, 117, 150), (2, 2, 34359734278, 116, 151), (2, 11, 34359724718, 115, 152), (2, 0, 12884897793, 114, 153), (2, 11, 34359724715, 113, 154), (2, 11, 30064773803, 112, 155), (2, 11, 17179871915, 111, 156), (2, 16, 15032472913, 110, 157), (2, 16, 12884464977, 109, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 16, 25769891153, 108, 159), (2, 16, 8590021969, 107, 160), (2, 16, 87377, 106, 161), (2, 2, 34359721990, 105, 162), (2, 13, 34359683758, 104, 163), (2, 0, 12884885505, 103, 164), (2, 13, 34359683755, 102, 165), (2, 13, 30064781995, 101, 166), (2, 13, 17179880107, 100, 167), (2, 18, 15032735057, 99, 168), (2, 18, 12883154257, 98, 169), (2, 18, 25770153297, 97, 170), (2, 18, 8590284113, 96, 171), (2, 18, 349521, 95, 172), (2, 2, 34359672838, 94, 173), (2, 15, 34359519918, 93, 174), (2, 0, 12884836353, 92, 175), (2, 15, 34359519915, 91, 176), (2, 15, 30064814763, 90, 177), (2, 15, 17179912875, 89, 178), (2, 20, 15033783633, 88, 179), (2, 20, 12877911377, 87, 180), (2, 20, 25771201873, 86, 181), (2, 20, 8591332689, 85, 182), (2, 20, 1398097, 84, 183), (2, 2, 34359476230, 83, 184), (2, 17, 34358864558, 82, 185), (2, 0, 12884639745, 81, 186), (2, 17, 34358864555, 80, 187), (2, 17, 30064945835, 79, 188), (2, 17, 17180043947, 78, 189), (2, 22, 15037977937, 77, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 22, 12856939857, 76, 191), (2, 22, 25775396177, 75, 192), (2, 22, 8595526993, 74, 193), (2, 22, 5592401, 73, 194), (2, 2, 34358689798, 72, 195), (2, 19, 34356243118, 71, 196), (2, 0, 12883853313, 70, 197), (2, 19, 34356243115, 69, 198), (2, 19, 30065470123, 68, 199), (2, 19, 17180568235, 67, 200), (2, 24, 15054755153, 66, 201), (2, 24, 12773053777, 65, 202), (2, 24, 25792173393, 64, 203), (2, 24, 8612304209, 63, 204), (2, 24, 22369617, 62, 205), (2, 2, 34355544070, 61, 206), (2, 21, 34345757358, 60, 207), (2, 0, 12880707585, 59, 208), (2, 21, 34345757355, 58, 209), (2, 21, 30067567275, 57, 210), (2, 21, 17182665387, 56, 211), (2, 2, 34342961158, 55, 212), (2, 26, 15121864017, 54, 213), (2, 26, 12437509457, 53, 214), (2, 26, 25859282257, 52, 215), (2, 26, 8679413073, 51, 216), (2, 26, 89478481, 50, 217), (2, 23, 34303814318, 49, 218), (2, 0, 12868124673, 48, 219), (2, 23, 34303814315, 47, 220), (2, 23, 30075955883, 46, 221), (2, 23, 17191053995, 45, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 28, 15390299473, 44, 223), (2, 28, 11095332177, 43, 224), (2, 28, 26127717713, 42, 225), (2, 28, 8947848529, 41, 226), (2, 28, 357913937, 40, 227), (2, 25, 34136042158, 39, 228), (2, 0, 12817793025, 38, 229), (2, 25, 34136042155, 37, 230), (2, 25, 30109510315, 36, 231), (2, 25, 17224608427, 35, 232), (2, 30, 27201459537, 34, 233), (2, 30, 10021590353, 33, 234), (2, 30, 1431655761, 32, 235), (2, 27, 33464953518, 31, 236), (2, 0, 12616466433, 30, 237), (2, 27, 33464953515, 29, 238), (2, 27, 30243728043, 28, 239), (2, 27, 17358826155, 27, 240), (2, 32, 5726623057, 26, 241), (2, 29, 30780598958, 25, 242), (2, 0, 11811160065, 24, 243), (2, 29, 30780598955, 23, 244), (2, 29, 17895697067, 22, 245), (2, 0, 12884901889, 21, 246), (2, 31, 20043180715, 20, 247), (2, 33, 11453246126, 19, 248), (2, 31, 20043180718, 18, 249), (2, 0, 11453246121, 17, 250), (2, 0, 17179869185, 16, 251), (2, 0, 8589934593, 15, 252), (2, 6, 84, 14, 253), (2, 8, 340, 13, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 1364, 12, 255), (2, 12, 5460, 11, 256), (2, 14, 21844, 10, 257), (2, 16, 87380, 9, 258), (2, 18, 349524, 8, 259), (2, 20, 1398100, 7, 260), (2, 22, 5592404, 6, 261), (2, 24, 22369620, 5, 262), (2, 26, 89478484, 4, 263), (2, 28, 357913940, 3, 264), (2, 30, 1431655764, 2, 265), (2, 32, 5726623060, 1, 266), (2, 34, 22906492244, 0, 267)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 35) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 35) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 35
  · obtain ⟨w, hwn, hdw, hwm⟩ := hI x hx
    by_cases hmw : mask.testBit w = true
    · left
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
    · right
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_xor, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
  · left
    intro y hy
    have hyx : y ≠ x := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
    exact hI y hy

private theorem soundD {m : Graph}
    (sub : ∀ x < 35, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 35) (hI : Inv m d)
    (hc : checkD f idx d = true) : Apart m := by
  induction f generalizing idx d with
  | zero => contradiction
  | succ f ih =>
    unfold checkD at hc
    generalize (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0) = entry at hc
    obtain ⟨tag, a, b, c, e⟩ := entry
    by_cases h0 : (tag == 0) = true
    · simp only [h0, ↓reduceIte] at hc
      exact goodD_sound sub hI hc
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases h1 : (tag == 1) = true
      · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨w, _, hdw, _⟩ := hI a hc.1
        rw [hc.2] at hdw
        simp at hdw
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
        rcases inv_split hI hlen a b with hL | hR
        · exact ih c _ (by simp [hlen]) hL hc.1
        · exact ih e _ (by simp [hlen]) hR hc.2

private theorem dom0_extra_ok :
    (List.range 35).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 35).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 35).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 35) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 35, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 35, (∀ w ∈ m x, w < 35 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
  intro x hx
  by_cases hlt : (base.getD x []).dedup.length < 3
  · have ex : ∃ w ∈ m x, w ∉ base.getD x [] := by
      by_contra! h
      have hs : (m x).toFinset ⊆ (base.getD x []).toFinset := fun z hz =>
        List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
      have h1 := Finset.card_le_card hs
      have h2 : (base.getD x []).toFinset.card ≤ (base.getD x []).dedup.length := by
        rw [← List.toFinset_dedup]
        exact List.toFinset_card_le (l := (base.getD x []).dedup)
      have h3 := (deg x hx).2
      omega
    obtain ⟨w, hwm, hwn⟩ := ex
    obtain ⟨hwb, hwne⟩ := (deg x hx).1 w hwm
    have h1 := List.all_eq_true.mp dom0_extra_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 w (List.mem_range.mpr hwb)
    simp only [hwne, hwn, or_self, decide_false, Bool.false_or] at h2
    exact ⟨w, hwb, h2, hwm⟩
  · have h1 := List.all_eq_true.mp dom0_base_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h1
    obtain ⟨w, hw, hwb, hdw⟩ := h1
    exact ⟨w, hwb, hdw, sub x hx w hw⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_dom : checkD 136 268 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 35, (∀ w ∈ m v, w < 35 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 35, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 136 268 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31084

theorem PEqualNP.Outside.L_lib_31084 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27], [27, 28], [28, 29], [29, 30], [30, 31], [31, 32], [32, 33], [33, 34], [0, 34], [0, 1]]
∀ M : List (List ℕ), M.length = 35 →
  (∀ v : ℕ, v < 35 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 35 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31084.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
