import PEqualNP.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

namespace PEqualNP.Outside.L_lib_27753

def cl0 : List (List ℕ) :=
  [[1, 2, 5], [6, 9, 2], [10, 13, 14], [16, 18, 21], [6, 12, 23], [18, 15, 24], [11, 19, 6], [24, 27, 12], [29, 6, 20], [31, 11, 4], [11, 3, 32], [35, 36, 0], [38, 40, 6], [43, 21, 19], [31, 44, 34], [36, 15, 38], [29, 35, 42], [25, 27, 39], [36, 20, 39], [44, 37, 16], [23, 20, 24], [45, 19, 29], [46, 36, 24], [43, 21, 11], [28, 39, 10], [7, 28, 46], [41, 35, 38], [8, 44, 32]]

def V0 : ℕ := 24
def M0 : ℕ := 28

def minWits : List ℕ :=
  [14921773, 14921775, 15696556, 2620383, 15180140, 24088, 23832, 15180076, 13610988, 14921769, 14856255, 14921772, 14921735, 13738086, 14889001, 24216, 16097638, 15171884, 16490599, 13346151, 15182188, 15647372, 15186412, 13935300, 23864, 9988051, 16228711, 14921791]

def splitWits : List (List ℕ) :=
[
  [0, 31698988],
  [0, 18630544, 18698176, 18706384],
  [0, 31698985],
  [0, 18439478, 23832, 30387943, 19911062, 19911063, 23832, 18439479, 31698951, 31698951, 31957351, 31698983, 31698951, 31698951, 31957351, 31698983, 26765267, 28343571, 23832, 30518884, 32632839, 32632839, 23832, 27095012, 31698951, 31700999, 31957351, 31698983, 32632838, 32632838, 31957351, 31698983],
  [0, 18632640],
  [0, 32567308, 18632662, 32567308, 18696064, 32632844, 18696086, 32632844, 30778054, 32567308, 30712534, 32567308, 30778052, 32632844, 30778054, 32632844, 23864, 1146231, 23864, 1146227, 23864, 1146231, 23864, 1146227, 23864, 31633439, 23864, 31633439, 23864, 31698953, 23864, 32473740],
  [0, 19881363, 31957292, 30516743],
  [0, 31633951, 24216, 32473644],
  [0, 28263067],
  [0, 24088, 32567308, 32435660, 30777446, 24088, 32567308, 32424332, 26289523, 24088, 31633417, 28295583, 29470764, 24088, 31633417, 28295583],
  [0, 20017171, 30515303, 30515303, 33267815, 33267815, 2621407, 2621407, 31959404, 24410560, 31959404, 30515303, 33269863, 33269863, 2621407, 2621407, 30778054, 30778054, 30519302, 30515303, 27935257, 28000795, 2621406, 2621406, 31894220, 30778054, 30521446, 30517351, 30378732, 28000923, 2621406, 2621406],
  [0, 18437431],
  [0, 31957292, 31949100, 31883788, 31959404, 31959404, 31951212, 31883788, 18376659, 31629833, 31621641, 31621641, 29469292, 31631881, 31623689, 31623689],
  [0, 31949100],
  [0, 32874854, 26289527, 32874854, 23864, 23864, 27133843, 32608263, 23575276, 9433086, 27472169, 32616492, 32408204, 32408204, 17794967, 19796371],
  [0, 31666217],
  [0, 18630528],
  [0, 18730966, 32874854, 32874854, 25783935, 25816703, 31567916, 31567916],
  [0, 15630372, 33267815, 31634079, 30123367, 15630372, 33268071, 31634079, 18376659, 30518983, 286616, 28033695, 30115111, 30518631, 286360, 18368403],
  [0, 16875227, 31949100, 31621769, 30778726, 16875227, 31949100, 31883916, 32632876, 26312703, 32882988, 1032151, 30780774, 26312703, 32882988, 26308350, 33005927, 17923803, 9011199, 32932492, 18333655, 17923803, 9011199, 32932492, 33005927, 26312703, 622299, 1032151, 33005927, 26312703, 622299, 26570750],
  [0, 25784283],
  [0, 26177528, 30778054, 25937567],
  [0, 28197528, 27507071, 27506815, 18632640, 28197528, 27474281, 27474025],
  [0, 23509704]
]

def naeL (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))

def img (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

def litVal (A : ℕ → Bool) (l : ℕ) : Bool :=
  A (l / 2) != (l % 2 == 1)

def naeClauseB (cl : List ℕ) (valFn : ℕ → Bool) : Bool :=
  match cl with
  | [] => false
  | l0 :: rest => rest.any (fun l => valFn l != valFn l0)

lemma naeClauseB_true_iff (cl : List ℕ) (valFn : ℕ → Bool) :
    naeClauseB cl valFn = true →
    ∃ p : ℕ, p < cl.length ∧ ∃ q : ℕ, q < cl.length ∧ valFn (cl.getD p 0) ≠ valFn (cl.getD q 0) := by
  cases cl with
  | nil => simp [naeClauseB]
  | cons l0 rest =>
    simp only [naeClauseB, List.any_eq_true]
    rintro ⟨l, hl, hne⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hl
    refine ⟨idx + 1, by simp [hidx], 0, by simp, ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, List.getElem?_eq_getElem hidx]
    intro heq
    rw [heq] at hne
    simp at hne

def chkMinAll (F : List (List ℕ)) (wits : List ℕ) : Bool :=
  (List.range F.length).all fun d =>
    let w := wits.getD d 0
    (List.range F.length).all fun e =>
      (e == d) || naeClauseB (F.getD e []) (fun l => w.testBit (l / 2) != (l % 2 == 1))

def chkDistinct (F : List (List ℕ)) : Bool :=
  (List.range F.length).all fun d1 =>
    (List.range F.length).all fun d2 =>
      (d1 == d2) || (F.getD d1 [] != F.getD d2 [])

def chkVarsBound (F : List (List ℕ)) (V : ℕ) : Bool :=
  F.all fun cl => cl.all fun l => decide (l / 2 < V)

def occOfClause (cl : List ℕ) (d w : ℕ) : List (ℕ × ℕ) :=
  (List.range cl.length).filterMap fun p =>
    if cl.getD p 0 / 2 == w then some (d, p) else none

def occOf (F : List (List ℕ)) (w : ℕ) : List (ℕ × ℕ) :=
  ((List.range F.length).map fun d => occOfClause (F.getD d []) d w).flatten

def findIdxPair : List (ℕ × ℕ) → ℕ × ℕ → ℕ → ℕ
  | [], _, _ => 0
  | x :: xs, t, acc => if x == t then acc else findIdxPair xs t (acc + 1)

def occIdx (F : List (List ℕ)) (w d p : ℕ) : ℕ :=
  findIdxPair (occOf F w) (d, p) 0

def evalSplitLit (F : List (List ℕ)) (w mask wit d p l : ℕ) : Bool :=
  let v := l / 2
  let b :=
    if v == w then
      let idx := occIdx F w d p
      if idx == 0 then wit.testBit w
      else if mask.testBit (idx - 1) then wit.testBit V0
      else wit.testBit w
    else wit.testBit v
  b != (l % 2 == 1)

def naeSplitClauseB (F : List (List ℕ)) (w mask wit d : ℕ) : Bool :=
  let cl := F.getD d []
  match cl with
  | [] => false
  | l0 :: rest =>
    let v0 := evalSplitLit F w mask wit d 0 l0
    (List.range rest.length).any fun i =>
      evalSplitLit F w mask wit d (i + 1) (rest.getD i 0) != v0

def chkOneSplit (F : List (List ℕ)) (w mask wit : ℕ) : Bool :=
  (List.range F.length).all fun d => naeSplitClauseB F w mask wit d

def chkVarSplits (F : List (List ℕ)) (w : ℕ) (tbl : List ℕ) : Bool :=
  let k := (occOf F w).length
  if k < 2 then true
  else
    let lim := 1 <<< (k - 1)
    (List.range (lim - 1)).all fun m0 =>
      let mask := m0 + 1
      chkOneSplit F w mask (tbl.getD mask 0)

def chkAllSplits (F : List (List ℕ)) (V : ℕ) (tbls : List (List ℕ)) : Bool :=
  (List.range V).all fun w => chkVarSplits F w (tbls.getD w [])

lemma h_len : cl0.length = M0 := by decide
lemma h_V_lt_M : V0 < M0 := by decide
lemma h_chkMin : chkMinAll cl0 minWits = true := by decide
lemma h_chkDist : chkDistinct cl0 = true := by decide
lemma h_chkVars : chkVarsBound cl0 V0 = true := by decide
lemma h_chkSplits : chkAllSplits cl0 V0 splitWits = true := by decide

lemma bool_xor_assoc (a b c : Bool) : ((a != b) != c) = (a != (b != c)) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma mod2_xor (x y : ℕ) : (((x % 2 + y % 2) % 2) == 1) = ((x % 2 == 1) != (y % 2 == 1)) := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
  have hy : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy]

lemma img_div2 (f : ℕ → ℕ) (l : ℕ) : img f l / 2 = f (l / 2) / 2 := by
  unfold img
  have hm : (f (l / 2) % 2 + l % 2) % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

lemma img_mod2 (f : ℕ → ℕ) (l : ℕ) : (img f l % 2 == 1) = ((f (l / 2) % 2 == 1) != (l % 2 == 1)) := by
  unfold img
  have h1 : (2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2) % 2 = (f (l / 2) % 2 + l % 2) % 2 := by
    omega
  rw [h1]
  exact mod2_xor (f (l / 2)) l

lemma list_getD_map_img (cl : List ℕ) (f : ℕ → ℕ) (p : ℕ) (hp : p < cl.length) :
    (cl.map (img f)).getD p 0 = img f (cl.getD p 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp, Option.map_some, Option.getD_some]

lemma pullback_naeL (Cp F : List (List ℕ)) (f : ℕ → ℕ) (A : ℕ → Bool) (c d : ℕ)
    (hmap : (Cp.getD c []).map (img f) = F.getD d [])
    (hnae : naeL F A d) :
    naeL Cp (fun u => A (f u / 2) != (f u % 2 == 1)) c := by
  rcases hnae with ⟨p, hp, q, hq, hne⟩
  have hlen : (Cp.getD c []).length = (F.getD d []).length := by
    rw [← hmap, List.length_map]
  have hp' : p < (Cp.getD c []).length := by omega
  have hq' : q < (Cp.getD c []).length := by omega
  refine ⟨p, hp', q, hq', ?_⟩
  have hlp : (F.getD d []).getD p 0 = img f ((Cp.getD c []).getD p 0) := by
    rw [← hmap, list_getD_map_img _ _ _ hp']
  have hlq : (F.getD d []).getD q 0 = img f ((Cp.getD c []).getD q 0) := by
    rw [← hmap, list_getD_map_img _ _ _ hq']
  rw [hlp, hlq, img_div2, img_div2, img_mod2, img_mod2] at hne
  rwa [bool_xor_assoc, bool_xor_assoc]

lemma cl0_minl (d : ℕ) (hd : d < cl0.length) :
    ∀ e : ℕ, e < cl0.length → e ≠ d → naeL cl0 (fun v => (minWits.getD d 0).testBit v) e := by
  have h := h_chkMin
  unfold chkMinAll at h
  rw [List.all_eq_true] at h
  have hd_mem : d ∈ List.range cl0.length := List.mem_range.mpr hd
  have h2 := h d hd_mem
  rw [List.all_eq_true] at h2
  intro e he hed
  have he_mem : e ∈ List.range cl0.length := List.mem_range.mpr he
  have h3 := h2 e he_mem
  have hed_b : (e == d) = false := beq_false_of_ne hed
  rw [hed_b, Bool.false_or] at h3
  exact naeClauseB_true_iff _ _ h3

lemma cl0_distinct (d1 d2 : ℕ) (h1 : d1 < cl0.length) (h2 : d2 < cl0.length)
    (heq : cl0.getD d1 [] = cl0.getD d2 []) : d1 = d2 := by
  by_contra hne
  have h := h_chkDist
  unfold chkDistinct at h
  rw [List.all_eq_true] at h
  have h2' := h d1 (List.mem_range.mpr h1)
  rw [List.all_eq_true] at h2'
  have h3 := h2' d2 (List.mem_range.mpr h2)
  have hb : (d1 == d2) = false := beq_false_of_ne hne
  rw [hb, Bool.false_or, heq] at h3
  simp at h3

lemma cl0_var_lt (d p : ℕ) (hd : d < cl0.length) (hp : p < (cl0.getD d []).length) :
    (cl0.getD d []).getD p 0 / 2 < V0 := by
  have h := h_chkVars
  unfold chkVarsBound at h
  rw [List.all_eq_true] at h
  have hmem_c : cl0.getD d [] ∈ cl0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd, Option.getD_some]
    exact List.getElem_mem hd
  have h2 := h (cl0.getD d []) hmem_c
  rw [List.all_eq_true] at h2
  have hmem_l : (cl0.getD d []).getD p 0 ∈ cl0.getD d [] := by
    rw [List.getD_eq_getElem _ _ hp]
    exact List.getElem_mem hp
  exact of_decide_eq_true (h2 _ hmem_l)

lemma mem_occOf (F : List (List ℕ)) (w d p : ℕ) (hd : d < F.length)
    (hp : p < (F.getD d []).length) (hw : (F.getD d []).getD p 0 / 2 = w) :
    (d, p) ∈ occOf F w := by
  unfold occOf
  rw [List.mem_flatten]
  refine ⟨occOfClause (F.getD d []) d w, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩
  · unfold occOfClause
    rw [List.mem_filterMap]
    refine ⟨p, List.mem_range.mpr hp, ?_⟩
    have hbeq : ((F.getD d []).getD p 0 / 2 == w) = true := beq_iff_eq.mpr hw
    simp only [hbeq, ↓reduceIte]

lemma findIdxPair_lt_and_eq : ∀ (xs : List (ℕ × ℕ)) (t : ℕ × ℕ) (acc : ℕ),
    t ∈ xs →
    let idx := findIdxPair xs t acc
    acc ≤ idx ∧ idx < acc + xs.length ∧ xs.getD (idx - acc) (0, 0) = t := by
  intro xs
  induction xs with
  | nil => intro t acc ht; simp at ht
  | cons x rest ih =>
    intro t acc ht
    by_cases hxt : x = t
    · subst hxt
      simp [findIdxPair]
    · have hbeq : (x == t) = false := beq_false_of_ne hxt
      have ht' : t ∈ rest := by
        rcases List.mem_cons.mp ht with rfl | hmem
        · exact absurd rfl hxt
        · exact hmem
      have hrec := ih t (acc + 1) ht'
      simp only [findIdxPair, hbeq, Bool.false_eq_true, ↓reduceIte]
      rcases hrec with ⟨hge, hlt, hget⟩
      refine ⟨by omega, by simp; omega, ?_⟩
      have hpos : findIdxPair rest t (acc + 1) - acc = (findIdxPair rest t (acc + 1) - (acc + 1)) + 1 := by omega
      rw [hpos]
      simpa [List.getD_eq_getElem?_getD] using hget

lemma occOf_nodup_getD (F : List (List ℕ)) (w d p : ℕ) (hd : d < F.length)
    (hp : p < (F.getD d []).length) (hw : (F.getD d []).getD p 0 / 2 = w) :
    occIdx F w d p < (occOf F w).length ∧ (occOf F w).getD (occIdx F w d p) (0, 0) = (d, p) := by
  have hmem := mem_occOf F w d p hd hp hw
  have h := findIdxPair_lt_and_eq (occOf F w) (d, p) 0 hmem
  exact ⟨by simpa [occIdx] using h.2.1, by simpa [occIdx] using h.2.2⟩

lemma occOf_pair_valid (F : List (List ℕ)) (w : ℕ) (x : ℕ × ℕ) (hx : x ∈ occOf F w) :
    x.1 < F.length ∧ x.2 < (F.getD x.1 []).length ∧ (F.getD x.1 []).getD x.2 0 / 2 = w := by
  unfold occOf at hx
  rw [List.mem_flatten] at hx
  rcases hx with ⟨ys, hys, hxy⟩
  rcases List.mem_map.mp hys with ⟨d, hd, rfl⟩
  unfold occOfClause at hxy
  rw [List.mem_filterMap] at hxy
  rcases hxy with ⟨p, hp, hsome⟩
  split_ifs at hsome with hcond
  · simp only [Option.some.injEq] at hsome
    subst hsome
    exact ⟨List.mem_range.mp hd, List.mem_range.mp hp, eq_of_beq hcond⟩

lemma naeSplitClauseB_sound (F : List (List ℕ)) (w mask wit d : ℕ)
    (h : naeSplitClauseB F w mask wit d = true) :
    ∃ p : ℕ, p < (F.getD d []).length ∧ ∃ q : ℕ, q < (F.getD d []).length ∧
      evalSplitLit F w mask wit d p ((F.getD d []).getD p 0) ≠
      evalSplitLit F w mask wit d q ((F.getD d []).getD q 0) := by
  unfold naeSplitClauseB at h
  cases hcl : F.getD d [] with
  | nil => rw [hcl] at h; simp at h
  | cons l0 rest =>
    rw [hcl] at h
    simp only [List.any_eq_true, List.mem_range] at h
    rcases h with ⟨i, hi, hne⟩
    refine ⟨i + 1, by simp; omega, 0, by simp, ?_⟩
    have hgi : (l0 :: rest).getD (i + 1) 0 = rest.getD i 0 := rfl
    have hg0 : (l0 :: rest).getD 0 0 = l0 := rfl
    rw [hgi, hg0]
    intro heq
    rw [heq] at hne
    simp at hne

def buildMaskAux (cOf : ℕ → ℕ) (Cp : List (List ℕ)) (u1 : ℕ) (flip : Bool) : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (d, p) :: rest, bitIdx =>
    let hit : Bool := ((Cp.getD (cOf d) []).getD p 0 / 2 == u1) != flip
    let here := if hit then 1 <<< bitIdx else 0
    here + buildMaskAux cOf Cp u1 flip rest (bitIdx + 1)

lemma buildMaskAux_lt (cOf : ℕ → ℕ) (Cp : List (List ℕ)) (u1 : ℕ) (flip : Bool) :
    ∀ (xs : List (ℕ × ℕ)) (b : ℕ),
      buildMaskAux cOf Cp u1 flip xs b < (1 <<< (b + xs.length)) ∧
      buildMaskAux cOf Cp u1 flip xs b % (1 <<< b) = 0 := by
  intro xs
  induction xs with
  | nil =>
    intro b
    simp [buildMaskAux, Nat.shiftLeft_eq]
  | cons x rest ih =>
    intro b
    rcases x with ⟨d, p⟩
    have hrec := ih (b + 1)
    simp only [buildMaskAux, List.length_cons]
    have hpow : 1 <<< (b + 1) = 2 * (1 <<< b) := by
      simp [Nat.shiftLeft_eq, pow_succ]; ring
    have hpow2 : 1 <<< (b + (rest.length + 1)) = 1 <<< (b + 1 + rest.length) := by congr 1; omega
    rw [hpow2]
    have hdiv : (1 <<< (b + 1)) ∣ buildMaskAux cOf Cp u1 flip rest (b + 1) :=
      Nat.dvd_of_mod_eq_zero hrec.2
    rcases hdiv with ⟨q, hq⟩
    have hlt_q : q < 1 <<< rest.length := by
      have h1 : 1 <<< (b + 1 + rest.length) = (1 <<< (b + 1)) * (1 <<< rest.length) := by
        simp [Nat.shiftLeft_eq, pow_add]
      rw [hq, h1] at hrec
      have hpos : 0 < 1 <<< (b + 1) := by simp [Nat.shiftLeft_eq]
      exact Nat.lt_of_mul_lt_mul_left hrec.1
    split_ifs
    · constructor
      · rw [hq, hpow]
        have h1 : 1 <<< (b + 1 + rest.length) = 2 * (1 <<< b) * (1 <<< rest.length) := by
          simp [Nat.shiftLeft_eq, pow_add, pow_succ]; ring
        rw [h1]
        have hpos : 0 < 1 <<< b := by simp [Nat.shiftLeft_eq]
        nlinarith
      · rw [hq, hpow]
        have h2 : 1 <<< b + 2 * (1 <<< b) * q = (1 <<< b) * (1 + 2 * q) := by ring
        rw [h2, Nat.mul_mod_right]
    · constructor
      · omega
      · rw [hq, hpow]
        have h2 : 0 + 2 * (1 <<< b) * q = (1 <<< b) * (2 * q) := by ring
        rw [h2, Nat.mul_mod_right]

lemma buildMaskAux_testBit (cOf : ℕ → ℕ) (Cp : List (List ℕ)) (u1 : ℕ) (flip : Bool) :
    ∀ (xs : List (ℕ × ℕ)) (b j : ℕ), j < xs.length →
      (buildMaskAux cOf Cp u1 flip xs b).testBit (b + j) =
        (((Cp.getD (cOf (xs.getD j (0, 0)).1) []).getD (xs.getD j (0, 0)).2 0 / 2 == u1) != flip) := by
  intro xs
  induction xs with
  | nil => intro b j hj; simp at hj
  | cons x rest ih =>
    intro b j hj
    rcases x with ⟨d, p⟩
    have hrec_lt := buildMaskAux_lt cOf Cp u1 flip rest (b + 1)
    have hdiv : (1 <<< (b + 1)) ∣ buildMaskAux cOf Cp u1 flip rest (b + 1) :=
      Nat.dvd_of_mod_eq_zero hrec_lt.2
    rcases hdiv with ⟨q, hq⟩
    have hpow : 1 <<< (b + 1) = 2 * (1 <<< b) := by
      simp [Nat.shiftLeft_eq, pow_succ]; ring
    have hshift : 1 <<< b = 2 ^ b := by simp [Nat.shiftLeft_eq]
    cases j with
    | zero =>
      have hg0 : ((d, p) :: rest).getD 0 (0, 0) = (d, p) := rfl
      rw [Nat.add_zero, hg0]
      simp only [buildMaskAux]
      rw [hq, hpow, hshift]
      split_ifs with hhit
      · have h1 : (2 ^ b + 2 * 2 ^ b * q) / 2 ^ b = 2 * q + 1 := by
          have hpos : 0 < 2 ^ b := by positivity
          have heq : 2 ^ b + 2 * 2 ^ b * q = 2 ^ b * (2 * q + 1) := by ring
          rw [heq, Nat.mul_div_right _ hpos]
        rw [hhit, Nat.testBit, Nat.shiftRight_eq_div_pow, h1, Nat.one_and_eq_mod_two]
        simp
      · have h1 : (2 * 2 ^ b * q) / 2 ^ b = 2 * q := by
          have hpos : 0 < 2 ^ b := by positivity
          have heq : 2 * 2 ^ b * q = 2 ^ b * (2 * q) := by ring
          rw [heq, Nat.mul_div_right _ hpos]
        have hfalse : (((Cp.getD (cOf d) []).getD p 0 / 2 == u1) != flip) = false :=
          Bool.eq_false_iff.mpr hhit
        rw [hfalse, Nat.zero_add, Nat.testBit, Nat.shiftRight_eq_div_pow, h1, Nat.one_and_eq_mod_two]
        simp
    | succ j' =>
      have hj' : j' < rest.length := by simp at hj; omega
      have hsub := ih (b + 1) j' hj'
      have hidx : b + (j' + 1) = (b + 1) + j' := by omega
      have hgs : ((d, p) :: rest).getD (j' + 1) (0, 0) = rest.getD j' (0, 0) := rfl
      rw [hidx, hgs]
      simp only [buildMaskAux]
      rw [← hsub]
      rw [hq, hpow, hshift]
      have hge : b + 1 + j' = b + 1 + j' := rfl
      have hpow_split : 2 ^ (b + 1 + j') = 2 ^ b * (2 * 2 ^ j') := by
        rw [pow_add, pow_add, pow_one]; ring
      split_ifs
      · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv1 : (2 ^ b + 2 * 2 ^ b * q) / 2 ^ (b + 1 + j') = (2 * 2 ^ b * q) / 2 ^ (b + 1 + j') := by
          rw [hpow_split]
          have hpos : 0 < 2 ^ b := by positivity
          have h2 : (2 ^ b + 2 * 2 ^ b * q) = 2 ^ b * (2 * q + 1) := by ring
          have h3 : 2 * 2 ^ b * q = 2 ^ b * (2 * q) := by ring
          rw [h2, h3, Nat.mul_div_mul_left _ _ hpos, Nat.mul_div_mul_left _ _ hpos]
          have h4 : (2 * q + 1) / (2 * 2 ^ j') = (2 * q) / (2 * 2 ^ j') := by
            rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
            congr 1
            omega
          exact h4
        rw [hdiv1]
      · simp

lemma main_refute :
    ¬ (∀ (Cl : List (List ℕ)),
      Cl = cl0 →
      let naeL' : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
        ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
          (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
          (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
      let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL' F A c
      let minl : List (List ℕ) → Prop := fun F =>
        ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL' F A d
      let img' : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
      let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
        ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img' f) = F.getD d []
      let sq : List (List ℕ) → Prop := fun F =>
        (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
        (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
      let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
      ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ M0) := by
  intro hall
  rcases hall cl0 rfl with ⟨Cp, f, ⟨hsq, hbad, _hminl, honto⟩, hlen_le⟩
  change ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < cl0.length ∧ (Cp.getD c []).map (img f) = cl0.getD d [] at honto
  -- Step 1: Every clause d < M0 of cl0 is hit by some c < Cp.length
  have hhit : ∀ d : ℕ, d < cl0.length → ∃ c : ℕ, c < Cp.length ∧ (Cp.getD c []).map (img f) = cl0.getD d [] := by
    intro d hd
    by_contra hno
    push_neg at hno
    apply hbad
    refine ⟨fun u => (minWits.getD d 0).testBit (f u / 2) != (f u % 2 == 1), ?_⟩
    intro c hc
    rcases honto c hc with ⟨e, he, hmap⟩
    have hed : e ≠ d := by
      intro heq
      subst heq
      exact hno c hc hmap
    exact pullback_naeL Cp cl0 f (fun v => (minWits.getD d 0).testBit v) c e hmap (cl0_minl d hd e he hed)
  -- Step 2: cOf : Fin cl0.length -> Fin Cp.length is injective, so Cp.length = M0 and cOf is bijective
  let cOfFin : Fin cl0.length → Fin Cp.length := fun d =>
    ⟨Classical.choose (hhit d.1 d.2), (Classical.choose_spec (hhit d.1 d.2)).1⟩
  have hcOf_map : ∀ d : Fin cl0.length, (Cp.getD (cOfFin d).1 []).map (img f) = cl0.getD d.1 [] :=
    fun d => (Classical.choose_spec (hhit d.1 d.2)).2
  have hcOf_inj : Function.Injective cOfFin := by
    intro d1 d2 heq
    have h1 := hcOf_map d1
    have h2 := hcOf_map d2
    rw [heq] at h1
    have hcl_eq : cl0.getD d1.1 [] = cl0.getD d2.1 [] := h1.symm.trans h2
    exact Fin.ext (cl0_distinct d1.1 d2.1 d1.2 d2.2 hcl_eq)
  have hcard_le : cl0.length ≤ Cp.length := by
    have := Fintype.card_le_of_injective cOfFin hcOf_inj
    simpa using this
  have hCp_eq_cl0 : Cp.length = cl0.length := by
    have := h_len; omega
  have hcOf_surj : Function.Surjective cOfFin := by
    have hbij : Function.Bijective cOfFin :=
      (Fintype.bijective_iff_injective_and_card cOfFin).mpr ⟨hcOf_inj, by simp [hCp_eq_cl0]⟩
    exact hbij.2
  -- Step 3: For every u < Cp.length, f u / 2 < V0
  have hf_lt_V : ∀ u : ℕ, u < Cp.length → f u / 2 < V0 := by
    intro u hu
    rcases hsq.2 u hu with ⟨c, hc, p, hp, hvar⟩
    rcases honto c hc with ⟨d, hd, hmap⟩
    have hp_d : p < (cl0.getD d []).length := by
      rw [← hmap, List.length_map]; exact hp
    have hlit : (cl0.getD d []).getD p 0 = img f ((Cp.getD c []).getD p 0) := by
      rw [← hmap, list_getD_map_img _ _ _ hp]
    have hv := cl0_var_lt d p hd hp_d
    rw [hlit, img_div2, hvar] at hv
    exact hv
  -- Step 4: Pigeonhole on u |-> f u / 2 : Fin Cp.length -> Fin V0 gives u1 != u2 with same w < V0
  let varImg : Fin Cp.length → Fin V0 := fun u => ⟨f u.1 / 2, hf_lt_V u.1 u.2⟩
  have hcard_lt : Fintype.card (Fin V0) < Fintype.card (Fin Cp.length) := by
    simp only [Fintype.card_fin]
    have := h_len; have := h_V_lt_M; omega
  obtain ⟨u1, u2, hu_ne, hu_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt varImg hcard_lt
  let w : ℕ := f u1.1 / 2
  have hw_lt : w < V0 := hf_lt_V u1.1 u1.2
  have hu2_w : f u2.1 / 2 = w := (Fin.ext_iff.mp hu_eq).symm
  -- Helper function cOf : ℕ -> ℕ
  let cOf : ℕ → ℕ := fun d => if hd : d < cl0.length then (cOfFin ⟨d, hd⟩).1 else 0
  have hcOf_eq : ∀ d (hd : d < cl0.length), (Cp.getD (cOf d) []).map (img f) = cl0.getD d [] := by
    intro d hd; simp only [cOf, dif_pos hd]; exact hcOf_map ⟨d, hd⟩
  have hcOf_of_map : ∀ c (hc : c < Cp.length) d (hd : d < cl0.length),
      (Cp.getD c []).map (img f) = cl0.getD d [] → cOf d = c := by
    intro c hc d hd hmap
    obtain ⟨d', hd'⟩ := hcOf_surj ⟨c, hc⟩
    have h1 := hcOf_map d'
    have h2 : (cOfFin d').1 = c := congrArg Fin.val hd'
    rw [h2, hmap] at h1
    have hdd : d = d'.1 := cl0_distinct d d'.1 hd d'.2 h1
    have hfin : (⟨d, hd⟩ : Fin cl0.length) = d' := Fin.ext hdd
    simp only [cOf, dif_pos hd, hfin, h2]
  -- Step 5: Locate occurrences of u1 and u2 in occOf cl0 w
  have hu1_occ : ∃ d1 p1, d1 < cl0.length ∧ p1 < (cl0.getD d1 []).length ∧
      (cl0.getD d1 []).getD p1 0 / 2 = w ∧ (Cp.getD (cOf d1) []).getD p1 0 / 2 = u1.1 := by
    rcases hsq.2 u1.1 u1.2 with ⟨c1, hc1, p1, hp1, hv1⟩
    rcases honto c1 hc1 with ⟨d1, hd1, hmap1⟩
    have hc_eq := hcOf_of_map c1 hc1 d1 hd1 hmap1
    have hp1' : p1 < (cl0.getD d1 []).length := by rw [← hmap1, List.length_map]; exact hp1
    have hlit : (cl0.getD d1 []).getD p1 0 / 2 = w := by
      rw [← hmap1, list_getD_map_img _ _ _ hp1, img_div2, hv1]
    exact ⟨d1, p1, hd1, hp1', hlit, by rw [hc_eq]; exact hv1⟩
  have hu2_occ : ∃ d2 p2, d2 < cl0.length ∧ p2 < (cl0.getD d2 []).length ∧
      (cl0.getD d2 []).getD p2 0 / 2 = w ∧ (Cp.getD (cOf d2) []).getD p2 0 / 2 = u2.1 := by
    rcases hsq.2 u2.1 u2.2 with ⟨c2, hc2, p2, hp2, hv2⟩
    rcases honto c2 hc2 with ⟨d2, hd2, hmap2⟩
    have hc_eq := hcOf_of_map c2 hc2 d2 hd2 hmap2
    have hp2' : p2 < (cl0.getD d2 []).length := by rw [← hmap2, List.length_map]; exact hp2
    have hlit : (cl0.getD d2 []).getD p2 0 / 2 = w := by
      rw [← hmap2, list_getD_map_img _ _ _ hp2, img_div2, hv2, hu2_w]
    exact ⟨d2, p2, hd2, hp2', hlit, by rw [hc_eq]; exact hv2⟩
  rcases hu1_occ with ⟨d1, p1, hd1, hp1, hw1, hcu1⟩
  rcases hu2_occ with ⟨d2, p2, hd2, hp2, hw2, hcu2⟩
  have hi1 := occOf_nodup_getD cl0 w d1 p1 hd1 hp1 hw1
  have hi2 := occOf_nodup_getD cl0 w d2 p2 hd2 hp2 hw2
  have hi_ne : occIdx cl0 w d1 p1 ≠ occIdx cl0 w d2 p2 := by
    intro heq
    have hpair : (d1, p1) = (d2, p2) := by rw [← hi1.2, heq, hi2.2]
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    rw [hcu1] at hcu2
    exact hu_ne (Fin.ext hcu2)
  have hk_ge2 : 2 ≤ (occOf cl0 w).length := by omega
  -- Step 6: Build symmetry-broken split mask from tail of occOf cl0 w
  cases hocc : occOf cl0 w with
  | nil => rw [hocc] at hk_ge2; simp at hk_ge2
  | cons x0 rest =>
    have hrest_pos : 0 < rest.length := by rw [hocc] at hk_ge2; simp at hk_ge2; omega
    let flip : Bool := (Cp.getD (cOf x0.1) []).getD x0.2 0 / 2 == u1.1
    let mask : ℕ := buildMaskAux cOf Cp u1.1 flip rest 0
    have hmask_lt : mask < 1 <<< rest.length := by
      have h := (buildMaskAux_lt cOf Cp u1.1 flip rest 0).1
      simpa [mask] using h
    -- Show mask >= 1 by finding whichever of (d1, p1) or (d2, p2) differs from x0 in hit-value
    have hmask_pos : 1 ≤ mask := by
      by_cases h0 : flip = true
      · -- x0 hits u1, so (d2, p2) (which hits u2 != u1) has bit = true and idx != 0!
        have hi2_ne0 : occIdx cl0 w d2 p2 ≠ 0 := by
          intro hzero
          have hx0_eq : x0 = (d2, p2) := by
            have := hi2.2; rw [hocc, hzero] at this; simpa [List.getD_eq_getElem?_getD] using this
          have hfl : flip = true := h0
          dsimp only [flip] at hfl
          rw [hx0_eq, hcu2] at hfl
          exact hu_ne (Fin.ext (eq_of_beq hfl)).symm
        have hj_lt : occIdx cl0 w d2 p2 - 1 < rest.length := by
          have := hi2.1; rw [hocc] at this; simp at this; omega
        have hget_j : rest.getD (occIdx cl0 w d2 p2 - 1) (0, 0) = (d2, p2) := by
          have := hi2.2; rw [hocc] at this
          have hpos : occIdx cl0 w d2 p2 = (occIdx cl0 w d2 p2 - 1) + 1 := by omega
          rw [hpos] at this
          simpa [List.getD_eq_getElem?_getD] using this
        have htb := buildMaskAux_testBit cOf Cp u1.1 flip rest 0 (occIdx cl0 w d2 p2 - 1) hj_lt
        change mask.testBit (0 + (occIdx cl0 w d2 p2 - 1)) = _ at htb
        rw [Nat.zero_add, hget_j, hcu2, h0] at htb
        have hne_b : (u2.1 == u1.1) = false := beq_false_of_ne (fun h => hu_ne (Fin.ext h).symm)
        rw [hne_b] at htb
        simp only [Bool.false_bne] at htb
        by_contra hmz
        have hmz0 : mask = 0 := by omega
        rw [hmz0] at htb
        simp at htb
      · -- x0 does NOT hit u1 (flip = false), so (d1, p1) has bit = true and idx != 0!
        have hfl_f : flip = false := Bool.eq_false_iff.mpr h0
        have hi1_ne0 : occIdx cl0 w d1 p1 ≠ 0 := by
          intro hzero
          have hx0_eq : x0 = (d1, p1) := by
            have := hi1.2; rw [hocc, hzero] at this; simpa [List.getD_eq_getElem?_getD] using this
          have hfl : flip = false := hfl_f
          dsimp only [flip] at hfl
          rw [hx0_eq, hcu1] at hfl
          simp at hfl
        have hj_lt : occIdx cl0 w d1 p1 - 1 < rest.length := by
          have := hi1.1; rw [hocc] at this; simp at this; omega
        have hget_j : rest.getD (occIdx cl0 w d1 p1 - 1) (0, 0) = (d1, p1) := by
          have := hi1.2; rw [hocc] at this
          have hpos : occIdx cl0 w d1 p1 = (occIdx cl0 w d1 p1 - 1) + 1 := by omega
          rw [hpos] at this
          simpa [List.getD_eq_getElem?_getD] using this
        have htb := buildMaskAux_testBit cOf Cp u1.1 flip rest 0 (occIdx cl0 w d1 p1 - 1) hj_lt
        change mask.testBit (0 + (occIdx cl0 w d1 p1 - 1)) = _ at htb
        rw [Nat.zero_add, hget_j, hcu1, hfl_f] at htb
        simp only [beq_self_eq_true, Bool.bne_false] at htb
        by_contra hmz
        have hmz0 : mask = 0 := by omega
        rw [hmz0] at htb
        simp at htb
    -- Step 7: Extract witness for (w, mask) from h_chkSplits and build satisfying assignment B for Cp!
    let wit : ℕ := (splitWits.getD w []).getD mask 0
    have hsplit_ok : chkOneSplit cl0 w mask wit = true := by
      have h1 := h_chkSplits
      unfold chkAllSplits at h1
      rw [List.all_eq_true] at h1
      have h2 := h1 w (List.mem_range.mpr hw_lt)
      unfold chkVarSplits at h2
      have hnotlt : ¬ (occOf cl0 w).length < 2 := by omega
      rw [if_neg hnotlt] at h2
      rw [List.all_eq_true] at h2
      have hlen_occ : (occOf cl0 w).length - 1 = rest.length := by rw [hocc]; simp
      have hm0_lt : mask - 1 < (1 <<< ((occOf cl0 w).length - 1)) - 1 := by
        rw [hlen_occ]; omega
      have h3 := h2 (mask - 1) (List.mem_range.mpr hm0_lt)
      have hm_eq : mask - 1 + 1 = mask := by omega
      rw [hm_eq] at h3
      exact h3
    -- Build B : ℕ -> Bool on Cp's variables!
    let B : ℕ → Bool := fun u =>
      let base :=
        if f u / 2 == w then
          if (u == u1.1) != flip then wit.testBit V0 else wit.testBit w
        else wit.testBit (f u / 2)
      base != (f u % 2 == 1)
    apply hbad
    refine ⟨B, ?_⟩
    intro c hc
    rcases honto c hc with ⟨d, hd, hmap⟩
    have hc_eq : cOf d = c := hcOf_of_map c hc d hd hmap
    have hcl_ok : naeSplitClauseB cl0 w mask wit d = true := by
      unfold chkOneSplit at hsplit_ok
      rw [List.all_eq_true] at hsplit_ok
      exact hsplit_ok d (List.mem_range.mpr hd)
    rcases naeSplitClauseB_sound cl0 w mask wit d hcl_ok with ⟨p, hp, q, hq, hne⟩
    have hlen_c : (Cp.getD c []).length = (cl0.getD d []).length := by
      rw [← hmap, List.length_map]
    have hp_c : p < (Cp.getD c []).length := by omega
    have hq_c : q < (Cp.getD c []).length := by omega
    -- Show that for any pos r < (Cp.getD c []).length, B's lit value equals evalSplitLit!
    have hval_eq : ∀ r (hr : r < (Cp.getD c []).length),
        (B ((Cp.getD c []).getD r 0 / 2) != ((Cp.getD c []).getD r 0 % 2 == 1)) =
        evalSplitLit cl0 w mask wit d r ((cl0.getD d []).getD r 0) := by
      intro r hr
      have hr_d : r < (cl0.getD d []).length := by omega
      have hlit : (cl0.getD d []).getD r 0 = img f ((Cp.getD c []).getD r 0) := by
        rw [← hmap, list_getD_map_img _ _ _ hr]
      let l := (Cp.getD c []).getD r 0
      let u := l / 2
      have hdiv : (cl0.getD d []).getD r 0 / 2 = f u / 2 := by
        rw [hlit, img_div2]
      have hmod : ((cl0.getD d []).getD r 0 % 2 == 1) = ((f u % 2 == 1) != (l % 2 == 1)) := by
        rw [hlit, img_mod2]
      dsimp only [B, evalSplitLit]
      rw [bool_xor_assoc, ← hmod, hdiv]
      congr 1
      by_cases hvw : f u / 2 = w
      · have hvw_b : (f u / 2 == w) = true := beq_iff_eq.mpr hvw
        rw [hvw_b]
        simp only [↓reduceIte]
        have hidx_spec := occOf_nodup_getD cl0 w d r hd hr_d (by rw [hdiv]; exact hvw)
        cases hidx_val : occIdx cl0 w d r with
        | zero =>
          simp only [beq_self_eq_true, ↓reduceIte]
          have hx0_eq : x0 = (d, r) := by
            have := hidx_spec.2; rw [hocc, hidx_val] at this
            simpa [List.getD_eq_getElem?_getD] using this
          have hfl_eq : flip = (u == u1.1) := by
            dsimp only [flip]; rw [hx0_eq, hc_eq]
          rw [← hfl_eq]
          simp
        | succ j =>
          simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
          have hj_lt : j < rest.length := by
            have := hidx_spec.1; rw [hocc, hidx_val] at this; simp at this; omega
          have hget_j : rest.getD j (0, 0) = (d, r) := by
            have := hidx_spec.2; rw [hocc, hidx_val] at this
            simpa [List.getD_eq_getElem?_getD] using this
          have htb := buildMaskAux_testBit cOf Cp u1.1 flip rest 0 j hj_lt
          rw [Nat.zero_add, hget_j, hc_eq] at htb
          change mask.testBit j = ((u == u1.1) != flip) at htb
          rw [htb]
      · have hvw_b : (f u / 2 == w) = false := beq_false_of_ne hvw
        rw [hvw_b]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rfl
    refine ⟨p, hp_c, q, hq_c, ?_⟩
    rw [hval_eq p hp_c, hval_eq q hq_c]
    exact hne

end PEqualNP.Outside.L_lib_27753

theorem PEqualNP.Outside.L_lib_27753 :
  ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[1, 2, 5], [6, 9, 2], [10, 13, 14], [16, 18, 21], [6, 12, 23], [18, 15, 24], [11, 19, 6], [24, 27, 12], [29, 6, 20], [31, 11, 4], [11, 3, 32], [35, 36, 0], [38, 40, 6], [43, 21, 19], [31, 44, 34], [36, 15, 38], [29, 35, 42], [25, 27, 39], [36, 20, 39], [44, 37, 16], [23, 20, 24], [45, 19, 29], [46, 36, 24], [43, 21, 11], [28, 39, 10], [7, 28, 46], [41, 35, 38], [8, 44, 32]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 28) :=
  PEqualNP.Outside.L_lib_27753.main_refute
