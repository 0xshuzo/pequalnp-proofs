import PEqualNP.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

namespace PEqualNP.Outside.L_lib_27761

def M0 : ℕ := 37

def minWits : List ℕ :=
  [69559087, 103600963, 130685398, 133828822, 130352534, 80484726, 130094486, 75119323, 133829334, 126174614, 69559086, 126173990, 133383324, 133829846, 75117275, 114170283, 131143062, 113874642, 130947410, 81410795, 129635030, 91927764, 316726, 114170219, 133839561, 80615787, 75150043, 132715670, 116036306, 80623979, 71611766, 109398827, 107779666, 67941750, 133835465, 81410422, 130750870]

def naeL (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))

def badP (F : List (List ℕ)) : Prop :=
  ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c

def sqP (F : List (List ℕ)) : Prop :=
  (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
  (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)

def img (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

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

def evalSplitLit (F : List (List ℕ)) (V w mask wit d p l : ℕ) : Bool :=
  let v := l / 2
  let b :=
    if v == w then
      let idx := occIdx F w d p
      if idx == 0 then wit.testBit w
      else if mask.testBit (idx - 1) then wit.testBit V
      else wit.testBit w
    else wit.testBit v
  b != (l % 2 == 1)

def naeSplitClauseB (F : List (List ℕ)) (V w mask wit d : ℕ) : Bool :=
  let cl := F.getD d []
  match cl with
  | [] => false
  | l0 :: rest =>
    let v0 := evalSplitLit F V w mask wit d 0 l0
    (List.range rest.length).any fun i =>
      evalSplitLit F V w mask wit d (i + 1) (rest.getD i 0) != v0

def chkOneSplit (F : List (List ℕ)) (V w mask wit : ℕ) : Bool :=
  (List.range F.length).all fun d => naeSplitClauseB F V w mask wit d

def inExc (exc : List (ℕ × ℕ)) (w mask : ℕ) : Bool :=
  exc.any fun p => (p.1 == w) && (p.2 == mask)

def chkVarSplitsOrExc (F : List (List ℕ)) (V w : ℕ) (tbl : List ℕ) (exc : List (ℕ × ℕ)) : Bool :=
  let k := (occOf F w).length
  if k < 2 then true
  else
    let lim := 1 <<< (k - 1)
    (List.range (lim - 1)).all fun m0 =>
      let mask := m0 + 1
      inExc exc w mask || chkOneSplit F V w mask (tbl.getD mask 0)

def chkRangeOrExc (F : List (List ℕ)) (V start count : ℕ) (tbls : List (List ℕ)) (exc : List (ℕ × ℕ)) : Bool :=
  (List.range count).all fun i =>
    let w := start + i
    chkVarSplitsOrExc F V w (tbls.getD w []) exc

def chkAllOrExc (F : List (List ℕ)) (V : ℕ) (tbls : List (List ℕ)) (exc : List (ℕ × ℕ)) : Bool :=
  (List.range V).all fun w => chkVarSplitsOrExc F V w (tbls.getD w []) exc

lemma chkRangeOrExc_sound (F : List (List ℕ)) (V start count : ℕ) (tbls : List (List ℕ)) (exc : List (ℕ × ℕ))
    (h : chkRangeOrExc F V start count tbls exc = true) (w : ℕ) (h1 : start ≤ w) (h2 : w < start + count) :
    chkVarSplitsOrExc F V w (tbls.getD w []) exc = true := by
  unfold chkRangeOrExc at h
  rw [List.all_eq_true] at h
  have hi : w - start < count := by omega
  have hw := h (w - start) (List.mem_range.mpr hi)
  have heq : start + (w - start) = w := by omega
  simpa only [heq] using hw

def applySplitClause (F : List (List ℕ)) (V w mask d : ℕ) : List ℕ :=
  let cl := F.getD d []
  (List.range cl.length).map fun p =>
    let l := cl.getD p 0
    if l / 2 == w then
      let idx := occIdx F w d p
      if idx == 0 then l
      else if mask.testBit (idx - 1) then 2 * V + l % 2
      else l
    else l

def applySplit (F : List (List ℕ)) (V w mask : ℕ) : List (List ℕ) :=
  (List.range F.length).map fun d => applySplitClause F V w mask d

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

lemma vars_lt_of_chkVarsBound (F : List (List ℕ)) (V d p : ℕ)
    (hchk : chkVarsBound F V = true) (hd : d < F.length) (hp : p < (F.getD d []).length) :
    (F.getD d []).getD p 0 / 2 < V := by
  unfold chkVarsBound at hchk
  rw [List.all_eq_true] at hchk
  have hmem_c : F.getD d [] ∈ F := by
    rw [List.getD_eq_getElem _ _ hd]
    exact List.getElem_mem hd
  have h2 := hchk (F.getD d []) hmem_c
  rw [List.all_eq_true] at h2
  have hmem_l : (F.getD d []).getD p 0 ∈ F.getD d [] := by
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

lemma naeSplitClauseB_sound (F : List (List ℕ)) (V w mask wit d : ℕ)
    (h : naeSplitClauseB F V w mask wit d = true) :
    ∃ p : ℕ, p < (F.getD d []).length ∧ ∃ q : ℕ, q < (F.getD d []).length ∧
      evalSplitLit F V w mask wit d p ((F.getD d []).getD p 0) ≠
      evalSplitLit F V w mask wit d q ((F.getD d []).getD q 0) := by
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

lemma inExc_true_mem (exc : List (ℕ × ℕ)) (w mask : ℕ) (h : inExc exc w mask = true) :
    (w, mask) ∈ exc := by
  unfold inExc at h
  rw [List.any_eq_true] at h
  rcases h with ⟨⟨a, b⟩, hmem, heq⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at heq
  rcases heq with ⟨rfl, rfl⟩
  exact hmem

lemma applySplit_getD (F : List (List ℕ)) (V w mask d : ℕ) (hd : d < F.length) :
    (applySplit F V w mask).getD d [] = applySplitClause F V w mask d := by
  unfold applySplit
  have hd' : d < (List.range F.length).length := by simp [hd]
  rw [List.getD_eq_getElem _ _ (by simp [hd]), List.getElem_map, List.getElem_range]

lemma step_split_or_contra
    (F : List (List ℕ)) (V : ℕ) (tbls : List (List ℕ)) (exc : List (ℕ × ℕ))
    (hF_len : F.length = M0) (hV_lt : V < M0)
    (hF_vars : chkVarsBound F V = true)
    (hF_chk : ∀ w < V, chkVarSplitsOrExc F V w (tbls.getD w []) exc = true)
    (Cp : List (List ℕ)) (f : ℕ → ℕ) (cOf : ℕ → ℕ)
    (hsq : sqP Cp) (hbad : badP Cp) (hCp_len : Cp.length = M0)
    (hsurj : ∀ c < Cp.length, ∃ d < M0, cOf d = c)
    (hcOf_lt : ∀ d < M0, cOf d < Cp.length)
    (hmap : ∀ d < M0, (Cp.getD (cOf d) []).map (img f) = F.getD d []) :
    ∃ (w mask : ℕ), (w, mask) ∈ exc ∧
      ∃ (f1 : ℕ → ℕ), ∀ d < M0, (Cp.getD (cOf d) []).map (img f1) = (applySplit F V w mask).getD d [] := by
  -- Every u < Cp.length maps to f u / 2 < V
  have hf_lt_V : ∀ u : ℕ, u < Cp.length → f u / 2 < V := by
    intro u hu
    rcases hsq.2 u hu with ⟨c, hc, p, hp, hvar⟩
    rcases hsurj c hc with ⟨d, hd, hcd⟩
    have hm := hmap d hd
    rw [hcd] at hm
    have hp_d : p < (F.getD d []).length := by rw [← hm, List.length_map]; exact hp
    have hlit : (F.getD d []).getD p 0 = img f ((Cp.getD c []).getD p 0) := by
      rw [← hm, list_getD_map_img _ _ _ hp]
    have hv := vars_lt_of_chkVarsBound F V d p hF_vars (by omega) hp_d
    rw [hlit, img_div2, hvar] at hv
    exact hv
  -- Pigeonhole on Fin Cp.length -> Fin V
  let varImg : Fin Cp.length → Fin V := fun u => ⟨f u.1 / 2, hf_lt_V u.1 u.2⟩
  have hcard_lt : Fintype.card (Fin V) < Fintype.card (Fin Cp.length) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨u1, u2, hu_ne, hu_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt varImg hcard_lt
  let w : ℕ := f u1.1 / 2
  have hw_lt : w < V := hf_lt_V u1.1 u1.2
  have hu2_w : f u2.1 / 2 = w := (Fin.ext_iff.mp hu_eq).symm
  -- Locate occurrences of u1 and u2
  have hu1_occ : ∃ d1 p1, d1 < F.length ∧ p1 < (F.getD d1 []).length ∧
      (F.getD d1 []).getD p1 0 / 2 = w ∧ (Cp.getD (cOf d1) []).getD p1 0 / 2 = u1.1 := by
    rcases hsq.2 u1.1 u1.2 with ⟨c1, hc1, p1, hp1, hv1⟩
    rcases hsurj c1 hc1 with ⟨d1, hd1, hcd1⟩
    have hm1 := hmap d1 hd1
    rw [hcd1] at hm1
    have hp1' : p1 < (F.getD d1 []).length := by rw [← hm1, List.length_map]; exact hp1
    have hlit : (F.getD d1 []).getD p1 0 / 2 = w := by
      rw [← hm1, list_getD_map_img _ _ _ hp1, img_div2, hv1]
    exact ⟨d1, p1, by omega, hp1', hlit, by rw [hcd1]; exact hv1⟩
  have hu2_occ : ∃ d2 p2, d2 < F.length ∧ p2 < (F.getD d2 []).length ∧
      (F.getD d2 []).getD p2 0 / 2 = w ∧ (Cp.getD (cOf d2) []).getD p2 0 / 2 = u2.1 := by
    rcases hsq.2 u2.1 u2.2 with ⟨c2, hc2, p2, hp2, hv2⟩
    rcases hsurj c2 hc2 with ⟨d2, hd2, hcd2⟩
    have hm2 := hmap d2 hd2
    rw [hcd2] at hm2
    have hp2' : p2 < (F.getD d2 []).length := by rw [← hm2, List.length_map]; exact hp2
    have hlit : (F.getD d2 []).getD p2 0 / 2 = w := by
      rw [← hm2, list_getD_map_img _ _ _ hp2, img_div2, hv2, hu2_w]
    exact ⟨d2, p2, by omega, hp2', hlit, by rw [hcd2]; exact hv2⟩
  rcases hu1_occ with ⟨d1, p1, hd1, hp1, hw1, hcu1⟩
  rcases hu2_occ with ⟨d2, p2, hd2, hp2, hw2, hcu2⟩
  have hi1 := occOf_nodup_getD F w d1 p1 hd1 hp1 hw1
  have hi2 := occOf_nodup_getD F w d2 p2 hd2 hp2 hw2
  have hi_ne : occIdx F w d1 p1 ≠ occIdx F w d2 p2 := by
    intro heq
    have hpair : (d1, p1) = (d2, p2) := by rw [← hi1.2, heq, hi2.2]
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    rw [hcu1] at hcu2
    exact hu_ne (Fin.ext hcu2)
  have hk_ge2 : 2 ≤ (occOf F w).length := by omega
  cases hocc : occOf F w with
  | nil => rw [hocc] at hk_ge2; simp at hk_ge2
  | cons x0 rest =>
    let flip : Bool := (Cp.getD (cOf x0.1) []).getD x0.2 0 / 2 == u1.1
    let mask : ℕ := buildMaskAux cOf Cp u1.1 flip rest 0
    have hmask_lt : mask < 1 <<< rest.length := by
      have h := (buildMaskAux_lt cOf Cp u1.1 flip rest 0).1
      simpa [mask] using h
    have hmask_pos : 1 ≤ mask := by
      by_cases h0 : flip = true
      · have hi2_ne0 : occIdx F w d2 p2 ≠ 0 := by
          intro hzero
          have hx0_eq : x0 = (d2, p2) := by
            have := hi2.2; rw [hocc, hzero] at this; simpa [List.getD_eq_getElem?_getD] using this
          have hfl : flip = true := h0
          dsimp only [flip] at hfl
          rw [hx0_eq, hcu2] at hfl
          exact hu_ne (Fin.ext (eq_of_beq hfl)).symm
        have hj_lt : occIdx F w d2 p2 - 1 < rest.length := by
          have := hi2.1; rw [hocc] at this; simp at this; omega
        have hget_j : rest.getD (occIdx F w d2 p2 - 1) (0, 0) = (d2, p2) := by
          have := hi2.2; rw [hocc] at this
          have hpos : occIdx F w d2 p2 = (occIdx F w d2 p2 - 1) + 1 := by omega
          rw [hpos] at this
          simpa [List.getD_eq_getElem?_getD] using this
        have htb := buildMaskAux_testBit cOf Cp u1.1 flip rest 0 (occIdx F w d2 p2 - 1) hj_lt
        change mask.testBit (0 + (occIdx F w d2 p2 - 1)) = _ at htb
        rw [Nat.zero_add, hget_j, hcu2, h0] at htb
        have hne_b : (u2.1 == u1.1) = false := beq_false_of_ne (fun h => hu_ne (Fin.ext h).symm)
        rw [hne_b] at htb
        simp only [Bool.false_bne] at htb
        by_contra hmz
        have hmz0 : mask = 0 := by omega
        rw [hmz0] at htb
        simp at htb
      · have hfl_f : flip = false := Bool.eq_false_iff.mpr h0
        have hi1_ne0 : occIdx F w d1 p1 ≠ 0 := by
          intro hzero
          have hx0_eq : x0 = (d1, p1) := by
            have := hi1.2; rw [hocc, hzero] at this; simpa [List.getD_eq_getElem?_getD] using this
          have hfl : flip = false := hfl_f
          dsimp only [flip] at hfl
          rw [hx0_eq, hcu1] at hfl
          simp at hfl
        have hj_lt : occIdx F w d1 p1 - 1 < rest.length := by
          have := hi1.1; rw [hocc] at this; simp at this; omega
        have hget_j : rest.getD (occIdx F w d1 p1 - 1) (0, 0) = (d1, p1) := by
          have := hi1.2; rw [hocc] at this
          have hpos : occIdx F w d1 p1 = (occIdx F w d1 p1 - 1) + 1 := by omega
          rw [hpos] at this
          simpa [List.getD_eq_getElem?_getD] using this
        have htb := buildMaskAux_testBit cOf Cp u1.1 flip rest 0 (occIdx F w d1 p1 - 1) hj_lt
        change mask.testBit (0 + (occIdx F w d1 p1 - 1)) = _ at htb
        rw [Nat.zero_add, hget_j, hcu1, hfl_f] at htb
        simp only [beq_self_eq_true, Bool.bne_false] at htb
        by_contra hmz
        have hmz0 : mask = 0 := by omega
        rw [hmz0] at htb
        simp at htb
    -- Check hF_chk at (w, mask)
    have hdisj : inExc exc w mask = true ∨ chkOneSplit F V w mask ((tbls.getD w []).getD mask 0) = true := by
      have h2 := hF_chk w hw_lt
      unfold chkVarSplitsOrExc at h2
      have hnotlt : ¬ (occOf F w).length < 2 := by omega
      rw [ite_eq_right_iff.mpr (fun hlt => absurd hlt hnotlt)] at h2
      rw [List.all_eq_true] at h2
      have hlen_occ : (occOf F w).length - 1 = rest.length := by rw [hocc]; simp
      have hm0_lt : mask - 1 < (1 <<< ((occOf F w).length - 1)) - 1 := by rw [hlen_occ]; omega
      have h3 := h2 (mask - 1) (List.mem_range.mpr hm0_lt)
      have hm_eq : mask - 1 + 1 = mask := by omega
      rw [hm_eq] at h3
      exact Bool.or_eq_true_iff.mp h3
    rcases hdisj with hexc | hsplit_ok
    · -- Case 1: (w, mask) is in exc -> build f1 and return!
      refine ⟨w, mask, inExc_true_mem exc w mask hexc, ?_⟩
      let f1 : ℕ → ℕ := fun u =>
        if (f u / 2 == w) && ((u == u1.1) != flip) then 2 * V + f u % 2 else f u
      refine ⟨f1, ?_⟩
      intro d hd
      have hd_F : d < F.length := by omega
      rw [applySplit_getD F V w mask d hd_F]
      have hm := hmap d hd
      have hlen_eq : (Cp.getD (cOf d) []).length = (F.getD d []).length := by
        rw [← hm, List.length_map]
      apply List.ext_getElem
      · simp only [List.length_map, applySplitClause, List.length_range]
        exact hlen_eq
      · intro p hp1 hp2
        have hp_c : p < (Cp.getD (cOf d) []).length := by simp at hp1; exact hp1
        have hp_d : p < (F.getD d []).length := by omega
        simp only [List.getElem_map, applySplitClause, List.getElem_range]
        have hget_c : (Cp.getD (cOf d) [])[p] = (Cp.getD (cOf d) []).getD p 0 := by
          rw [List.getD_eq_getElem _ _ hp_c]
        have hlit : (F.getD d []).getD p 0 = img f ((Cp.getD (cOf d) []).getD p 0) := by
          rw [← hm, list_getD_map_img _ _ _ hp_c]
        rw [hget_c]
        let l := (Cp.getD (cOf d) []).getD p 0
        let u := l / 2
        have hdiv : (F.getD d []).getD p 0 / 2 = f u / 2 := by rw [hlit, img_div2]
        have hmod : (F.getD d []).getD p 0 % 2 = (f u % 2 + l % 2) % 2 := by
          rw [hlit]; unfold img; dsimp only [u, l]; omega
        by_cases hvw : f u / 2 = w
        · have hvw_b : (f u / 2 == w) = true := beq_iff_eq.mpr hvw
          rw [hdiv, hvw_b]
          simp only [↓reduceIte]
          have hidx_spec := occOf_nodup_getD F w d p hd_F hp_d (by rw [hdiv]; exact hvw)
          cases hidx_val : occIdx F w d p with
          | zero =>
            simp only [beq_self_eq_true, ↓reduceIte]
            have hx0_eq : x0 = (d, p) := by
              have := hidx_spec.2; rw [hocc, hidx_val] at this
              simpa [List.getD_eq_getElem?_getD] using this
            have hfl_eq : flip = (u == u1.1) := by dsimp only [flip]; rw [hx0_eq]
            have hxor_f : ((u == u1.1) != flip) = false := by rw [hfl_eq]; simp
            have hf1_eq : f1 u = f u := by dsimp only [f1]; rw [hvw_b, hxor_f]; simp
            rw [hlit]; unfold img; rw [hf1_eq]
          | succ j =>
            simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
            have hj_lt : j < rest.length := by
              have := hidx_spec.1; rw [hocc, hidx_val] at this; simp at this; omega
            have hget_j : rest.getD j (0, 0) = (d, p) := by
              have := hidx_spec.2; rw [hocc, hidx_val] at this
              simpa [List.getD_eq_getElem?_getD] using this
            have htb := buildMaskAux_testBit cOf Cp u1.1 flip rest 0 j hj_lt
            rw [Nat.zero_add, hget_j] at htb
            change mask.testBit j = ((u == u1.1) != flip) at htb
            rw [htb]
            by_cases hbit : ((u == u1.1) != flip) = true
            · rw [hbit]; simp only [↓reduceIte]
              have hf1_eq : f1 u = 2 * V + f u % 2 := by dsimp only [f1]; rw [hvw_b, hbit]; simp
              unfold img; rw [hf1_eq, hmod]
              have h1 : (2 * V + f u % 2) / 2 = V := by omega
              have h2 : (2 * V + f u % 2) % 2 = f u % 2 := by omega
              rw [h1, h2]
            · have hbit_f : ((u == u1.1) != flip) = false := Bool.eq_false_iff.mpr hbit
              rw [hbit_f]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hf1_eq : f1 u = f u := by dsimp only [f1]; rw [hvw_b, hbit_f]; simp
              rw [hlit]; unfold img; rw [hf1_eq]
        · have hvw_b : (f u / 2 == w) = false := beq_false_of_ne hvw
          rw [hdiv, hvw_b]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hf1_eq : f1 u = f u := by dsimp only [f1]; rw [hvw_b]; simp
          rw [hlit]; unfold img; rw [hf1_eq]
    · -- Case 2: witness exists -> contradict hbad!
      exfalso
      let wit : ℕ := (tbls.getD w []).getD mask 0
      let B : ℕ → Bool := fun u =>
        let base :=
          if f u / 2 == w then
            if (u == u1.1) != flip then wit.testBit V else wit.testBit w
          else wit.testBit (f u / 2)
        base != (f u % 2 == 1)
      apply hbad
      refine ⟨B, ?_⟩
      intro c hc
      rcases hsurj c hc with ⟨d, hd, hcd⟩
      have hd_F : d < F.length := by omega
      have hm := hmap d hd
      rw [hcd] at hm
      have hcl_ok : naeSplitClauseB F V w mask wit d = true := by
        unfold chkOneSplit at hsplit_ok
        rw [List.all_eq_true] at hsplit_ok
        exact hsplit_ok d (List.mem_range.mpr hd_F)
      rcases naeSplitClauseB_sound F V w mask wit d hcl_ok with ⟨p, hp, q, hq, hne⟩
      have hlen_c : (Cp.getD c []).length = (F.getD d []).length := by rw [← hm, List.length_map]
      have hp_c : p < (Cp.getD c []).length := by omega
      have hq_c : q < (Cp.getD c []).length := by omega
      have hval_eq : ∀ r (hr : r < (Cp.getD c []).length),
          (B ((Cp.getD c []).getD r 0 / 2) != ((Cp.getD c []).getD r 0 % 2 == 1)) =
          evalSplitLit F V w mask wit d r ((F.getD d []).getD r 0) := by
        intro r hr
        have hr_d : r < (F.getD d []).length := by omega
        have hlit : (F.getD d []).getD r 0 = img f ((Cp.getD c []).getD r 0) := by
          rw [← hm, list_getD_map_img _ _ _ hr]
        let l := (Cp.getD c []).getD r 0
        let u := l / 2
        have hdiv : (F.getD d []).getD r 0 / 2 = f u / 2 := by rw [hlit, img_div2]
        have hmod : ((F.getD d []).getD r 0 % 2 == 1) = ((f u % 2 == 1) != (l % 2 == 1)) := by
          rw [hlit, img_mod2]
        dsimp only [B, evalSplitLit]
        rw [bool_xor_assoc, ← hmod, hdiv]
        congr 1
        by_cases hvw : f u / 2 = w
        · have hvw_b : (f u / 2 == w) = true := beq_iff_eq.mpr hvw
          rw [hvw_b]; simp only [↓reduceIte]
          have hidx_spec := occOf_nodup_getD F w d r hd_F hr_d (by rw [hdiv]; exact hvw)
          cases hidx_val : occIdx F w d r with
          | zero =>
            simp only [beq_self_eq_true, ↓reduceIte]
            have hx0_eq : x0 = (d, r) := by
              have := hidx_spec.2; rw [hocc, hidx_val] at this
              simpa [List.getD_eq_getElem?_getD] using this
            have hfl_eq : flip = (u == u1.1) := by dsimp only [flip]; rw [hx0_eq, hcd]
            rw [← hfl_eq]; simp
          | succ j =>
            simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
            have hj_lt : j < rest.length := by
              have := hidx_spec.1; rw [hocc, hidx_val] at this; simp at this; omega
            have hget_j : rest.getD j (0, 0) = (d, r) := by
              have := hidx_spec.2; rw [hocc, hidx_val] at this
              simpa [List.getD_eq_getElem?_getD] using this
            have htb := buildMaskAux_testBit cOf Cp u1.1 flip rest 0 j hj_lt
            rw [Nat.zero_add, hget_j, hcd] at htb
            change mask.testBit j = ((u == u1.1) != flip) at htb
            rw [htb]
        · have hvw_b : (f u / 2 == w) = false := beq_false_of_ne hvw
          rw [hvw_b]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      refine ⟨p, hp_c, q, hq_c, ?_⟩
      rw [hval_eq p hp_c, hval_eq q hq_c]
      exact hne

def F_0 : List (List ℕ) :=
  [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [2, 42, 22], [4, 44, 18], [2, 14, 28], [0, 46, 8], [2, 48, 10], [4, 50, 6], [2, 20, 34], [4, 22, 30], [4, 28, 12], [2, 32, 40], [4, 34, 36], [42, 14, 10], [42, 20, 16], [44, 28, 36], [52, 30, 48], [6, 12, 32], [10, 50, 12], [6, 24, 48], [8, 26, 50], [6, 30, 2], [16, 34, 18], [46, 30, 42], [46, 36, 26], [48, 38, 28], [22, 28, 52], [18, 36, 8], [20, 38, 10], [24, 36, 32], [30, 36, 14], [32, 38, 16]]

def V_0 : ℕ := 27

def tbls_0 : List (List ℕ) :=
[
  [0, 202158950],
  [0, 75119323, 225847657, 75119323, 242922185, 91105499, 242891465, 91105499, 238342953, 75119323, 237364009, 75119323, 242891465, 91106523, 251280073, 91106523, 254683849, 75119323, 254683721, 75119323, 254683849, 243648297, 254683721, 248388809, 254683849, 75119323, 258877769, 75119323, 254683849, 237819465, 254683849, 244110121, 75150043, 75152091, 75150043, 75152091, 268115092, 322347, 268115092, 322347, 75151067, 75151067, 75151067, 75151067, 268114068, 265360788, 268114068, 265360788, 75150043, 75152091, 75150043, 75152091, 385835, 387883, 385835, 387883, 75151067, 75151067, 75151067, 75151067, 386859, 260392340, 386859, 203776813],
  [0, 154560809, 204256099, 214833522, 209335003, 262620297, 209335003, 214833522, 248388011, 248388011, 206353251, 214833522, 209335003, 262620297, 209335003, 214833522, 248092370, 194334089, 248092370, 204256099, 209335003, 262489737, 209335003, 204255843, 316790, 248125850, 248092370, 206354787, 209335003, 262489737, 209335003, 203776811],
  [0, 204386915, 264903062, 236246819, 245711654, 237364003, 248125846, 238347043, 75150043, 232467668, 75150043, 214833522, 75150043, 214833522, 75150043, 214833522],
  [0, 202158950, 214833515, 204255846, 214579630, 214579630, 214833515, 214833514],
  [0, 251280073, 265165138, 249075030, 114170219, 114170219, 260392214, 207273177, 200493705, 251280073, 265689426, 249207122, 114170219, 114170219, 260392214, 214579614],
  [0, 248388011, 264903062, 248388011, 114170219, 316790, 114170219, 264903062],
  [0, 209369705, 265165138, 265165138, 214579574, 209336937, 264902998, 264902998],
  [0, 215628523, 266933462, 265165010, 259402953, 215628523, 259402953, 265165010],
  [0, 152497513, 266933398, 237818962, 215628205, 177920425, 266933398, 185978145],
  [0, 238342953, 215628523, 215628521, 188172937, 237355817, 265165010, 195381897],
  [0, 75119323, 209335003, 267609737, 159036628, 75119323, 209335003, 193283881],
  [0, 243615030, 268053193, 205185641],
  [0, 214833515, 80623979, 209375849],
  [0, 209369705, 248388011, 248387883, 262804182, 205173364, 316790, 316790, 215004534, 209367657, 258419849, 258418985, 243898006, 205173353, 243898006, 205173353, 159036629, 209367657, 199961225, 209367657, 260642454, 203993686, 262739606, 205173353, 201635190, 206615926, 192359561, 209367657, 114186539, 114186667, 243898006, 205173353],
  [0, 209335003, 176507690, 209335003, 75150043, 268113044, 75150043, 17165613, 206453099, 209335003, 206453099, 209335003, 75150043, 255288969, 75150043, 187123337, 214579574, 209335003, 214579574, 209335003, 75150043, 268113044, 75150043, 251286098, 214579574, 209335003, 214579574, 209335003, 75150043, 255026825, 75150043, 192112265],
  [0, 254683849, 264903062, 264903062, 268053193, 382262, 264903062, 264903062, 259402953, 254683849, 248567094, 243586358, 268053193, 382262, 248567094, 187885193],
  [0, 238342953, 248026834, 242344745, 266933398, 154495277, 266933398, 192013961],
  [0, 248092370, 262804182, 260642518, 80623979, 80623979, 80623979, 80623979, 231942572, 231812524, 227749037, 211333990, 192113801, 190487761, 192583889, 190487761, 268053193, 382262, 268053193, 382262, 80623979, 80623979, 80623979, 80623979, 268053705, 381750, 268053705, 381750, 259664073, 259665097, 259665097, 259665097, 214579574, 0, 262804182, 260642518, 237687378, 237556562, 262804182, 260642454, 215628139, 215628139, 215628139, 215628139, 215619958, 200493353, 211425654, 0, 268053193, 382262, 268053193, 382262, 259664585, 259664585, 263852630, 255470281, 215628139, 215628139, 215628139, 215628139, 259665097, 259665097, 259665097, 259665097],
  [0, 210015606, 200501897, 0, 259402953, 259402953, 259402953, 255208137],
  [0, 254683849],
  [0, 265165138, 215628523, 264902870, 206449003, 206453083, 207239899, 207239899],
  [0, 263852758],
  [0, 206453099, 80623979, 192105625],
  [0, 176507691, 235258659, 245711654, 215004534, 176507690, 243615030, 245711654],
  [0, 114170219, 214833515, 210060590],
  [0, 159036628]
]

def exc_0 : List (ℕ × ℕ) := [(18, 33), (18, 47), (19, 3)]

lemma h_len_0 : F_0.length = M0 := by decide
lemma h_Vlt_0 : V_0 < M0 := by decide
lemma h_vars_0 : chkVarsBound F_0 V_0 = true := by decide
lemma h_chk_0_0 : chkRangeOrExc F_0 V_0 0 8 tbls_0 exc_0 = true := by decide
lemma h_chk_0_1 : chkRangeOrExc F_0 V_0 8 8 tbls_0 exc_0 = true := by decide
lemma h_chk_0_2 : chkRangeOrExc F_0 V_0 16 8 tbls_0 exc_0 = true := by decide
lemma h_chk_0_3 : chkRangeOrExc F_0 V_0 24 3 tbls_0 exc_0 = true := by decide
lemma h_chk_0 : ∀ w < V_0, chkVarSplitsOrExc F_0 V_0 w (tbls_0.getD w []) exc_0 = true := by
  intro w hw
  dsimp only [V_0] at hw
  if hlt_0 : w < 8 then exact chkRangeOrExc_sound _ _ 0 8 _ _ h_chk_0_0 w (by omega) hlt_0 else
  if hlt_1 : w < 16 then exact chkRangeOrExc_sound _ _ 8 8 _ _ h_chk_0_1 w (by omega) hlt_1 else
  if hlt_2 : w < 24 then exact chkRangeOrExc_sound _ _ 16 8 _ _ h_chk_0_2 w (by omega) hlt_2 else
  if hlt_3 : w < 27 then exact chkRangeOrExc_sound _ _ 24 3 _ _ h_chk_0_3 w (by omega) hlt_3 else
  omega
def F_1 : List (List ℕ) :=
  [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [2, 42, 22], [4, 44, 18], [2, 14, 28], [0, 46, 8], [2, 48, 10], [4, 50, 6], [2, 20, 34], [4, 22, 30], [4, 28, 12], [2, 32, 40], [4, 34, 54], [42, 14, 10], [42, 20, 16], [44, 28, 36], [52, 30, 48], [6, 12, 32], [10, 50, 12], [6, 24, 48], [8, 26, 50], [6, 30, 2], [16, 34, 18], [46, 30, 42], [46, 36, 26], [48, 38, 28], [22, 28, 52], [18, 36, 8], [20, 38, 10], [24, 36, 32], [30, 54, 14], [32, 38, 16]]

def V_1 : ℕ := 28

def tbls_1 : List (List ℕ) :=
[
  [0, 470594406],
  [0, 209337051, 477803113, 209337051, 511326921, 225323227, 511326921, 225323227, 506778409, 209337051, 506778409, 209337051, 511326921, 225324251, 519707337, 225324251, 523119305, 209337051, 523119305, 209337051, 527313097, 506259017, 527313225, 516824265, 523119305, 209337051, 527313225, 209337051, 523119305, 516477737, 527312969, 512082729, 533798292, 533796276, 533798292, 533796276, 533798292, 533796244, 533798292, 533796244, 75151067, 75151067, 75151067, 75151067, 533798292, 533796244, 533798292, 533796244, 523119305, 528828325, 527309905, 528828197, 523119305, 528827796, 523119177, 516824265, 75151067, 75151067, 75151067, 75151067, 523119305, 528827796, 523119177, 472691557],
  [0, 420932969, 484055410, 483448178, 477770459, 531055753, 477770459, 514414162, 516823467, 516823467, 476624466, 483268978, 477770459, 531055753, 477770459, 472789579, 322291337, 420801897, 476690002, 471127410, 343552731, 530925193, 343552731, 514414162, 382605739, 382605739, 476623715, 475576691, 343552731, 530925193, 343552731, 472212267],
  [0, 472822371, 512807718, 506254115, 512050486, 505799459, 512050486, 506782499, 533798292, 483268978, 533798292, 484063602, 531711636, 483268978, 531711636, 483268978],
  [0, 472212270, 483268971, 472683110, 484063595, 500247980, 484063595, 478496046],
  [0, 519715529, 533338450, 517609818, 248387947, 248387947, 528827670, 478496030, 468929161, 519715529, 533338450, 517609818, 248387947, 248387947, 528827670, 478496030],
  [0, 516823467, 506254115, 516823467, 248387947, 316790, 248387947, 533338514],
  [0, 477803113, 533338450, 533338450, 288778541, 486161001, 533338450, 533338450],
  [0, 484063979, 215628651, 533271766, 527838409, 484063979, 215628651, 533600466],
  [0, 462835081, 215628651, 215628651, 484063595, 484063595, 535368918, 533273810],
  [0, 510780201, 484063979, 533273298, 464734857, 506782505, 533600466, 533273298],
  [0, 209337051, 477770459, 536045193, 293254357, 209337051, 477770459, 533272274],
  [0, 514147110, 382262, 477815401],
  [0, 483268971, 214841707, 477811305],
  [0, 494283113, 516823467, 516823339, 529077974, 531173974, 316790, 316790, 475051382, 477803113, 526855305, 526854441, 512300758, 514397782, 517609882, 473608809, 293254356, 477803113, 460270217, 477803113, 529077974, 531174998, 529077910, 473608809, 483439990, 478451062, 460795017, 477803113, 248404267, 248404395, 512300694, 473608809],
  [0, 477770459, 444943146, 477770459, 533798292, 536482514, 464606868, 519721554, 474888555, 477770459, 474884459, 477770459, 75150043, 215530347, 75150043, 215530347, 348789110, 343552731, 444943147, 343552731, 209237723, 388525, 209237723, 519721554, 474888555, 343552731, 474888555, 343552731, 209237723, 215530347, 209237723, 215530347],
  [0, 523119305, 512529190, 506254115, 382262, 382262, 512808246, 512283446, 527838409, 523119305, 214514539, 215563115, 382262, 382262, 214514539, 215563115],
  [0, 506585897, 382244562, 510780201, 215628651, 215628651, 215628651, 215628651],
  [0, 529077974, 214841707, 214841707, 484063595, 484063595, 466832521, 324705489, 382262, 382262, 214841707, 214841707, 484063595, 484063595, 528100553, 528100553],
  [0, 475051382, 468937353, 0, 527838409, 527838409, 523643593, 523643593],
  [0, 527314121],
  [0, 533338450, 484063979, 484063851, 474888555, 474888539, 475675355, 475675355],
  [0, 529077974],
  [0, 486878637, 214841707, 441572657],
  [0, 444943147, 512050486, 512050486, 483431798, 444943146, 512050486, 512050486],
  [0, 248387947, 483268971, 480592686],
  [0, 293254356],
  [0, 288844077]
]

def exc_1 : List (ℕ × ℕ) := [(19, 3)]

lemma h_len_1 : F_1.length = M0 := by decide
lemma h_Vlt_1 : V_1 < M0 := by decide
lemma h_vars_1 : chkVarsBound F_1 V_1 = true := by decide
lemma h_chk_1_0 : chkRangeOrExc F_1 V_1 0 8 tbls_1 exc_1 = true := by decide
lemma h_chk_1_1 : chkRangeOrExc F_1 V_1 8 8 tbls_1 exc_1 = true := by decide
lemma h_chk_1_2 : chkRangeOrExc F_1 V_1 16 8 tbls_1 exc_1 = true := by decide
lemma h_chk_1_3 : chkRangeOrExc F_1 V_1 24 4 tbls_1 exc_1 = true := by decide
lemma h_chk_1 : ∀ w < V_1, chkVarSplitsOrExc F_1 V_1 w (tbls_1.getD w []) exc_1 = true := by
  intro w hw
  dsimp only [V_1] at hw
  if hlt_0 : w < 8 then exact chkRangeOrExc_sound _ _ 0 8 _ _ h_chk_1_0 w (by omega) hlt_0 else
  if hlt_1 : w < 16 then exact chkRangeOrExc_sound _ _ 8 8 _ _ h_chk_1_1 w (by omega) hlt_1 else
  if hlt_2 : w < 24 then exact chkRangeOrExc_sound _ _ 16 8 _ _ h_chk_1_2 w (by omega) hlt_2 else
  if hlt_3 : w < 28 then exact chkRangeOrExc_sound _ _ 24 4 _ _ h_chk_1_3 w (by omega) hlt_3 else
  omega
def F_2 : List (List ℕ) :=
  [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [2, 42, 22], [4, 44, 18], [2, 14, 28], [0, 46, 8], [2, 48, 10], [4, 50, 6], [2, 20, 34], [4, 22, 30], [4, 28, 12], [2, 32, 40], [4, 34, 54], [42, 14, 10], [42, 20, 16], [44, 28, 36], [52, 30, 48], [6, 12, 32], [10, 50, 12], [6, 24, 48], [8, 26, 50], [6, 30, 2], [16, 34, 18], [46, 30, 42], [46, 36, 26], [48, 56, 28], [22, 28, 52], [18, 36, 8], [20, 56, 10], [24, 36, 32], [30, 54, 14], [32, 38, 16]]

def V_2 : ℕ := 29

def tbls_2 : List (List ℕ) :=
[
  [0, 1009083182],
  [0, 477772507, 1064708425, 477772507, 1048197833, 493758683, 1064708425, 493758683, 1043649321, 477772507, 1064708425, 477772507, 1056578249, 493759707, 1064708425, 493759707, 1059990217, 477772507, 1059990217, 477772507, 1059990217, 494283099, 1059990217, 1043113545, 1059990217, 477772507, 1059990089, 477772507, 1059990217, 494283099, 1059990217, 1042584393, 1070669204, 1070667156, 1070669204, 1070667156, 1070669204, 1070667156, 1070669204, 1070667156, 343586523, 343586523, 343586523, 343586523, 1072765332, 1070667156, 1072765268, 1070667156, 1059990217, 860789969, 1063655761, 835398868, 1064185033, 1051285140, 1059990217, 1053695177, 343586523, 343586523, 343586523, 343586523, 1059990217, 1049187988, 1059990217, 1009066797],
  [0, 941025577, 1013625426, 1019877746, 1014641371, 1059988171, 1014641371, 1051284050, 316790, 1060055177, 1013494642, 1019885938, 1014641371, 1059988171, 1014641371, 1019615602, 919181010, 806807977, 1013560914, 1019787634, 880423643, 1051285074, 880423643, 1051285074, 918952331, 861253001, 1013559922, 1011399027, 880423643, 1060447881, 880423643, 1009562211],
  [0, 1015599986, 1049678646, 1043649315, 1042662179, 1042662179, 1040573219, 1043653411, 1070669204, 1020934514, 1070669204, 1020934514, 1048920870, 1019615602, 1048920870, 1019615602],
  [0, 1009562470, 1020139883, 1016370022, 1020934507, 1019885930, 1020934507, 1020410218],
  [0, 1056586441, 1070471506, 1054480730, 516823403, 516823403, 1020664154, 1020341660, 590826121, 1056586441, 1069947218, 1054480730, 516823403, 516823403, 1020664154, 1019885914],
  [0, 316790, 1049154358, 1053694379, 516823403, 316790, 1015599926, 1070209426],
  [0, 1064708425, 1070209362, 1070209362, 885660022, 1064708425, 1070209362, 1070209362],
  [0, 1020934891, 484064107, 1070143702, 1060514505, 1020934891, 484064107, 1070733522],
  [0, 974575913, 484064107, 484064107, 1020934507, 1020934507, 1072239830, 1070144722],
  [0, 1043649321, 1020934891, 1070144210, 737364617, 563178412, 1070471378, 1070144210],
  [0, 477772507, 1014641371, 1070143186, 830125269, 477772507, 1014641371, 1070143186],
  [0, 1042662179, 382262, 1010492009],
  [0, 1020139883, 483277163, 1014682217],
  [0, 1064708425, 316790, 316790, 1065948886, 1068044886, 316790, 316790, 751342966, 1014674025, 1053170074, 1056315689, 1049171606, 1051267670, 1053432218, 1010449001, 830125269, 1014674025, 997599625, 1014674025, 5695785, 5695913, 5695849, 1010479721, 617125238, 1014674025, 852924841, 1014674025, 1049171606, 1051267670, 1049171606, 1010479721],
  [0, 1014641371, 981814059, 1014641371, 1070669204, 1073353426, 1003560340, 1056592466, 1011231083, 1014641371, 1012279659, 1014641371, 343585499, 483965803, 343585499, 483965803, 886184310, 880423643, 981814058, 880423643, 477673179, 388525, 477673179, 1056592466, 1011231083, 880423643, 1011231083, 880423643, 477673179, 483965803, 477673179, 483965803],
  [0, 1059990217, 1049678646, 483474283, 382262, 382262, 1053872931, 483474283, 1060514505, 1059465929, 482949995, 483998571, 382262, 382262, 482949995, 483998571],
  [0, 1043649321, 919115474, 1047651113, 484064107, 484064107, 484064107, 484064107],
  [0, 1065948886, 483277163, 483277163, 1020934507, 1020934507, 980605225, 863672529, 382262, 382262, 483277163, 483277163, 1020934507, 1020934507, 1064970441, 1064970441],
  [0, 1060514505],
  [0, 1064185033],
  [0, 1070209362, 1020934891, 1020934763, 1011755371, 1011759451, 1012546267, 1012546267],
  [0, 1065948886],
  [0, 1011231083, 483277163, 861576401],
  [0, 981814059, 1048920870, 1048920870, 617649526, 713378603, 608544054, 679823670],
  [0, 516823403, 1020139883, 1017463598],
  [0, 830125269],
  [0, 882252150],
  [0, 590826121]
]

def exc_2 : List (ℕ × ℕ) := []

lemma h_len_2 : F_2.length = M0 := by decide
lemma h_Vlt_2 : V_2 < M0 := by decide
lemma h_vars_2 : chkVarsBound F_2 V_2 = true := by decide
lemma h_chk_2_0 : chkRangeOrExc F_2 V_2 0 8 tbls_2 exc_2 = true := by decide
lemma h_chk_2_1 : chkRangeOrExc F_2 V_2 8 8 tbls_2 exc_2 = true := by decide
lemma h_chk_2_2 : chkRangeOrExc F_2 V_2 16 8 tbls_2 exc_2 = true := by decide
lemma h_chk_2_3 : chkRangeOrExc F_2 V_2 24 5 tbls_2 exc_2 = true := by decide
lemma h_chk_2 : ∀ w < V_2, chkVarSplitsOrExc F_2 V_2 w (tbls_2.getD w []) exc_2 = true := by
  intro w hw
  dsimp only [V_2] at hw
  if hlt_0 : w < 8 then exact chkRangeOrExc_sound _ _ 0 8 _ _ h_chk_2_0 w (by omega) hlt_0 else
  if hlt_1 : w < 16 then exact chkRangeOrExc_sound _ _ 8 8 _ _ h_chk_2_1 w (by omega) hlt_1 else
  if hlt_2 : w < 24 then exact chkRangeOrExc_sound _ _ 16 8 _ _ h_chk_2_2 w (by omega) hlt_2 else
  if hlt_3 : w < 29 then exact chkRangeOrExc_sound _ _ 24 5 _ _ h_chk_2_3 w (by omega) hlt_3 else
  omega
def F_3 : List (List ℕ) :=
  [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [2, 42, 22], [4, 44, 18], [2, 14, 28], [0, 46, 8], [2, 48, 10], [4, 50, 6], [2, 20, 34], [4, 22, 30], [4, 28, 12], [2, 32, 40], [4, 34, 54], [42, 14, 10], [42, 20, 16], [44, 28, 54], [52, 30, 48], [6, 12, 32], [10, 50, 12], [6, 24, 48], [8, 26, 50], [6, 30, 2], [16, 34, 18], [46, 30, 42], [46, 54, 26], [48, 38, 28], [22, 28, 52], [18, 54, 8], [20, 38, 10], [24, 36, 32], [30, 54, 14], [32, 38, 16]]

def V_3 : ℕ := 28

def tbls_3 : List (List ℕ) :=
[
  [0, 472212270],
  [0, 74332891, 475707753, 74332891, 511327433, 91106011, 511326537, 91106011, 506581793, 74332891, 506581793, 74332891, 511326409, 91106011, 511326281, 91106011, 527313097, 75119323, 527313225, 75119323, 527314121, 516562121, 527313993, 516562121, 527313097, 75119323, 527313225, 75119323, 527313097, 503695145, 527312969, 510170697, 74363611, 74365659, 74363611, 74365659, 533798292, 24029915, 533798292, 24029915, 74364635, 74364635, 74364635, 74364635, 533798292, 533796244, 533798292, 533796244, 75150043, 75152091, 75150043, 75152091, 527113425, 528827796, 523119177, 516562121, 75151067, 75151067, 75151067, 75151067, 527112401, 528827796, 523119177, 472494693],
  [0, 456608921, 473477731, 473477731, 342766299, 531055753, 342766299, 473477987, 516823467, 516823467, 484055410, 479861106, 342766299, 531055753, 342766299, 473608803, 382310098, 461720969, 472494691, 472494691, 342766299, 531711625, 342766299, 472461923, 335227529, 461720969, 472494691, 472494691, 342766299, 531711625, 342766299, 472494691],
  [0, 483006834, 505991971, 507040547, 512050486, 505791267, 514147110, 506782499, 74363611, 528162001, 74363611, 528095441, 74363611, 484055410, 74363611, 483006834],
  [0, 472212270, 483268971, 472421222, 349055406, 298266028, 483268971, 483006826],
  [0, 511327433, 533338450, 509253971, 248387947, 248387947, 528827670, 478496030, 463948425, 511326921, 533076306, 509253971, 248387947, 248387947, 528827670, 478496030],
  [0, 516823467, 505991971, 516823467, 248387947, 523971209, 248387947, 533338514],
  [0, 473608809, 533338450, 533338450, 346383150, 477772393, 533338450, 533338450],
  [0, 349059819, 1501993, 533271766, 527838409, 349059819, 527838409, 533338322],
  [0, 422996329, 1501993, 3597101, 316332457, 406251881, 342471766, 404024681],
  [0, 506581793, 349059819, 512301734, 464997001, 506581797, 534386898, 462769033],
  [0, 74332891, 342766299, 528959113, 293254357, 74332891, 342766299, 456484489],
  [0, 512050486, 523905737, 473621097],
  [0, 483268971, 214841707, 473617001],
  [0, 475707753, 516823467, 516823339, 339391062, 473610857, 522922633, 523971209, 470070646, 477280617, 526855305, 527903881, 470070646, 473578089, 380180118, 473578089, 293254356, 473608809, 460269705, 473608809, 293254357, 473608809, 456862345, 473608809, 482645366, 473020005, 460795017, 477803113, 248404267, 248404395, 311006870, 473608809],
  [0, 342766299, 444943146, 342766299, 74363611, 531711625, 74363611, 455435913, 491072941, 342766299, 475674987, 342766299, 74363611, 525016273, 74363611, 457907409, 346383150, 342766299, 444943146, 342766299, 74363611, 384520786, 74363611, 317411922, 474626411, 342766299, 475674987, 342766299, 74363611, 359081173, 74363611, 326329993],
  [0, 527313097, 512267046, 503633206, 528099529, 527313097, 512267046, 505991971, 527838409, 527313097, 512022310, 503633206, 528099529, 526789833, 512808742, 325510793],
  [0, 506782505, 383293138, 506581793, 1501993, 422668589, 3597101, 326493833],
  [0, 528100553],
  [0, 474256758, 464734857, 0, 527838409, 527838409, 523643593, 527837385],
  [0, 527313097],
  [0, 533338450, 349059819, 533338450, 487927213, 474888539, 340671195, 340671195],
  [0, 337163126],
  [0, 474626411, 214841707, 324705489],
  [0, 444943147, 514147110, 514147110, 478451062, 444943147, 514147110, 514147110],
  [0, 248387947, 483268971, 490038925],
  [0, 293254357],
  [0, 346956494, 214841707, 214841707, 349059502, 345651630, 326331529, 324705489, 349059446, 338604630, 305844818, 305844818, 349059435, 349059435, 349837686, 344856950]
]

def exc_3 : List (ℕ × ℕ) := [(19, 3)]

lemma h_len_3 : F_3.length = M0 := by decide
lemma h_Vlt_3 : V_3 < M0 := by decide
lemma h_vars_3 : chkVarsBound F_3 V_3 = true := by decide
lemma h_chk_3_0 : chkRangeOrExc F_3 V_3 0 8 tbls_3 exc_3 = true := by decide
lemma h_chk_3_1 : chkRangeOrExc F_3 V_3 8 8 tbls_3 exc_3 = true := by decide
lemma h_chk_3_2 : chkRangeOrExc F_3 V_3 16 8 tbls_3 exc_3 = true := by decide
lemma h_chk_3_3 : chkRangeOrExc F_3 V_3 24 4 tbls_3 exc_3 = true := by decide
lemma h_chk_3 : ∀ w < V_3, chkVarSplitsOrExc F_3 V_3 w (tbls_3.getD w []) exc_3 = true := by
  intro w hw
  dsimp only [V_3] at hw
  if hlt_0 : w < 8 then exact chkRangeOrExc_sound _ _ 0 8 _ _ h_chk_3_0 w (by omega) hlt_0 else
  if hlt_1 : w < 16 then exact chkRangeOrExc_sound _ _ 8 8 _ _ h_chk_3_1 w (by omega) hlt_1 else
  if hlt_2 : w < 24 then exact chkRangeOrExc_sound _ _ 16 8 _ _ h_chk_3_2 w (by omega) hlt_2 else
  if hlt_3 : w < 28 then exact chkRangeOrExc_sound _ _ 24 4 _ _ h_chk_3_3 w (by omega) hlt_3 else
  omega
def F_4 : List (List ℕ) :=
  [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [2, 42, 22], [4, 44, 18], [2, 14, 28], [0, 46, 8], [2, 48, 10], [4, 50, 6], [2, 20, 34], [4, 22, 30], [4, 28, 12], [2, 32, 40], [4, 34, 54], [42, 14, 10], [42, 20, 16], [44, 28, 54], [52, 30, 48], [6, 12, 32], [10, 50, 12], [6, 24, 48], [8, 26, 50], [6, 30, 2], [16, 34, 18], [46, 30, 42], [46, 54, 26], [48, 56, 28], [22, 28, 52], [18, 54, 8], [20, 56, 10], [24, 36, 32], [30, 54, 14], [32, 38, 16]]

def V_4 : ℕ := 29

def tbls_4 : List (List ℕ) :=
[
  [0, 1009332838],
  [0, 342768347, 1064708425, 342768347, 1048197321, 359541467, 1064708425, 359541467, 1043911465, 342768347, 1064708425, 342768347, 1048197321, 359541467, 1064708425, 359541467, 1064184009, 343554779, 1063659849, 343554779, 1064184009, 494283099, 1063659849, 1053433033, 1064184009, 343554779, 1063659849, 343554779, 1064184009, 494283099, 1063659849, 1040503593, 342799067, 342801115, 342799067, 342801115, 1070669204, 292465371, 1070669204, 292465371, 342800091, 342800091, 342800091, 342800091, 1072765332, 1070667156, 24045275, 24045275, 343585499, 343587547, 343585499, 343587547, 1064179921, 1053433033, 1063655761, 1053433033, 343586523, 343586523, 343586523, 343586523, 1064179921, 1009083181, 1063655761, 1006941029],
  [0, 976410921, 1009365603, 1009365603, 879637211, 1059988171, 879637211, 1009332835, 1063725449, 1063725449, 1013559907, 1009365603, 879637211, 1063725449, 879637211, 1006941027, 919181010, 672460137, 1011915123, 1007720819, 879637211, 1042637611, 879637211, 1009083179, 919180946, 918952346, 1011915123, 1007720819, 879637211, 1059661451, 879637211, 1009066795],
  [0, 1019877746, 1042862883, 1043911459, 1048920870, 1042662179, 1048920870, 1043653411, 342799067, 1065032913, 342799067, 1064966353, 342799067, 1019615602, 342799067, 1019615602],
  [0, 1009038182, 1020139883, 1009029990, 811002217, 844556585, 1020139883, 1019615594],
  [0, 1048198345, 1069947218, 1054481609, 516823403, 516823403, 1007465814, 1016143260, 725305993, 1048197833, 2483885, 1054480730, 516823403, 516823403, 1020402010, 1019877722],
  [0, 1063725449, 1043911459, 1053694379, 516823403, 1063725449, 836118940, 1069947282],
  [0, 1064708425, 1069947218, 1069947218, 883254062, 1064708425, 1069947218, 1069947218],
  [0, 885930731, 1501993, 1070142678, 1064708297, 885930731, 1064708297, 1069947090],
  [0, 976677161, 1501993, 3597101, 813099369, 941025641, 885336494, 595291273],
  [0, 1043649321, 885930731, 1049170598, 561441113, 724880201, 1071257810, 725174921],
  [0, 342768347, 879637211, 1048920875, 830125269, 342768347, 879637211, 714200865],
  [0, 1040573219, 1064970441, 1010492009],
  [0, 1020139883, 483277163, 1010487913],
  [0, 1064708425, 1063725449, 1065036937, 881142702, 1010479721, 1059531401, 1060842121, 617133430, 1012578665, 1053169962, 17163990, 876131926, 1010479721, 881140654, 1010449001, 830125268, 1010479721, 996617353, 1014674025, 832083670, 1010479721, 993733257, 1010479721, 780736166, 1014674025, 780736166, 1014674025, 918164182, 1010479721, 917181078, 1010479721],
  [0, 879637211, 981814059, 879637211, 342799067, 1064506577, 342799067, 997857489, 1012021611, 879637211, 1011231083, 879637211, 342799067, 1061887185, 342799067, 997857489, 881156910, 879637211, 981814058, 879637211, 342799067, 921375314, 342799067, 921375314, 1011235179, 879637211, 1012279659, 879637211, 342799067, 896218324, 342799067, 595289737],
  [0, 1064184009, 1048892198, 1049137958, 1064970441, 1063921865, 1049154342, 1049154342, 1064708297, 1063659721, 1048892198, 1048875814, 1064446153, 1063921865, 1049678630, 589751945],
  [0, 1043649321, 920164050, 1043452705, 1501993, 691366189, 3597101, 595191433],
  [0, 1064970441],
  [0, 1064708297],
  [0, 1064184009],
  [0, 1069947218, 885930731, 1069947218, 1012545899, 1011759451, 877542107, 877542107],
  [0, 915969750],
  [0, 1011231083, 483277163, 861576401],
  [0, 981814059, 1048920870, 1048920870, 739816822, 713378602, 885336502, 885467574],
  [0, 516823403, 1020139883, 1015366446],
  [0, 830125268],
  [0, 900604622, 483277163, 483277163, 836118957, 900604622, 813099305, 863672529, 885406070, 874820470, 845861459, 892216030, 885930347, 885930347, 811002153, 881465718],
  [0, 595290761]
]

def exc_4 : List (ℕ × ℕ) := []

lemma h_len_4 : F_4.length = M0 := by decide
lemma h_Vlt_4 : V_4 < M0 := by decide
lemma h_vars_4 : chkVarsBound F_4 V_4 = true := by decide
lemma h_chk_4_0 : chkRangeOrExc F_4 V_4 0 8 tbls_4 exc_4 = true := by decide
lemma h_chk_4_1 : chkRangeOrExc F_4 V_4 8 8 tbls_4 exc_4 = true := by decide
lemma h_chk_4_2 : chkRangeOrExc F_4 V_4 16 8 tbls_4 exc_4 = true := by decide
lemma h_chk_4_3 : chkRangeOrExc F_4 V_4 24 5 tbls_4 exc_4 = true := by decide
lemma h_chk_4 : ∀ w < V_4, chkVarSplitsOrExc F_4 V_4 w (tbls_4.getD w []) exc_4 = true := by
  intro w hw
  dsimp only [V_4] at hw
  if hlt_0 : w < 8 then exact chkRangeOrExc_sound _ _ 0 8 _ _ h_chk_4_0 w (by omega) hlt_0 else
  if hlt_1 : w < 16 then exact chkRangeOrExc_sound _ _ 8 8 _ _ h_chk_4_1 w (by omega) hlt_1 else
  if hlt_2 : w < 24 then exact chkRangeOrExc_sound _ _ 16 8 _ _ h_chk_4_2 w (by omega) hlt_2 else
  if hlt_3 : w < 29 then exact chkRangeOrExc_sound _ _ 24 5 _ _ h_chk_4_3 w (by omega) hlt_3 else
  omega
def F_5 : List (List ℕ) :=
  [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [2, 42, 22], [4, 44, 18], [2, 14, 28], [0, 46, 8], [2, 48, 10], [4, 50, 6], [2, 20, 34], [4, 22, 30], [4, 28, 12], [2, 32, 40], [4, 34, 36], [42, 14, 10], [42, 20, 16], [44, 28, 36], [52, 30, 48], [6, 12, 32], [10, 50, 12], [6, 24, 48], [8, 26, 50], [6, 30, 2], [16, 34, 18], [46, 30, 42], [46, 36, 26], [48, 54, 28], [22, 28, 52], [18, 36, 8], [20, 54, 10], [24, 36, 32], [30, 36, 14], [32, 38, 16]]

def V_5 : ℕ := 28

def tbls_5 : List (List ℕ) :=
[
  [0, 472691302],
  [0, 209337051, 527837513, 209337051, 511326921, 225323227, 527837513, 225323227, 506778409, 209337051, 527837513, 209337051, 511326921, 225324251, 527837513, 225324251, 523119305, 209337051, 523119305, 209337051, 523119305, 225847643, 523119305, 506250825, 523119305, 209337051, 523119305, 209337051, 523119305, 225847643, 523119305, 505791241, 209367771, 209369819, 209367771, 209369819, 536550548, 322347, 536550548, 322347, 209368795, 209368795, 209368795, 209368795, 536549524, 533796244, 536549524, 533796244, 209367771, 209369819, 209367771, 209369819, 385835, 387883, 385835, 387883, 209368795, 209368795, 209368795, 209368795, 386859, 514413204, 386859, 472195885],
  [0, 404154665, 477016675, 479598962, 477770459, 523117259, 477770459, 483268978, 316790, 523643273, 476754642, 483268978, 477770459, 523117259, 477770459, 472789603, 517510866, 286584169, 516527826, 475707763, 477770459, 514147115, 477770459, 472212267, 316790, 516561306, 516462290, 484096370, 477770459, 522527627, 477770459, 472195883],
  [0, 475707763, 533338518, 506778403, 505791267, 505791267, 506782499, 506782499, 209367771, 483793266, 209367771, 483793266, 209367771, 483793266, 209367771, 483793266],
  [0, 472691302, 483268971, 483793258, 484063661, 483015086, 483268971, 482744682],
  [0, 519715529, 534124882, 517642578, 248387947, 248387947, 483531166, 475708633, 330779273, 519715529, 533076306, 516299090, 248387947, 248387947, 500378012, 483793242],
  [0, 316790, 533338518, 516823467, 248387947, 316790, 248387947, 533338518],
  [0, 527837513, 533600594, 533600594, 484063606, 527837513, 533338454, 533338454],
  [0, 484063979, 535368918, 533600466, 527837385, 484063979, 527837385, 534124754],
  [0, 446093609, 535368918, 506254418, 483539374, 404154729, 535368918, 268823849],
  [0, 506778409, 484063979, 484096745, 322390665, 288680777, 534387410, 269806441],
  [0, 209337051, 477770459, 512049962, 427472084, 209337051, 477770459, 312137385],
  [0, 512082726, 536488649, 477815401],
  [0, 483268971, 214841707, 473617001],
  [0, 527837513, 316790, 316790, 531239638, 473608820, 316790, 316790, 340833654, 477803113, 516561306, 519444777, 514527894, 473610857, 517085594, 477805161, 427472084, 477803113, 461056649, 477803113, 529077910, 472560214, 531305110, 473608809, 293254356, 477803113, 326577289, 477803113, 512300694, 472429430, 512300694, 473608809],
  [0, 477770459, 444943146, 477770459, 209367771, 536548500, 209367771, 17165613, 474884459, 477770459, 474364267, 477770459, 209367771, 494609621, 209367771, 322659977, 483006838, 477770459, 483006838, 477770459, 209367771, 536548500, 209367771, 519721554, 474364267, 477770459, 474360171, 477770459, 209367771, 494548181, 209367771, 322659977],
  [0, 523119305, 533338518, 533338518, 536488649, 382262, 533338518, 533338518, 523643593, 523119305, 533862806, 512021282, 536488649, 382262, 533862806, 326297225],
  [0, 506778409, 516527826, 506778409, 535368854, 288713005, 535368854, 326755977],
  [0, 516527826, 531239638, 529077974, 214841707, 214841707, 214841707, 214841707, 484063661, 450025769, 479245158, 478720870, 461019345, 458923217, 461019345, 458923217, 536488649, 382262, 536488649, 382262, 214841707, 214841707, 214841707, 214841707, 536489161, 381750, 536489161, 381750, 528099529, 528099529, 528099529, 528099529, 484063606, 0, 531239638, 529077974, 511365714, 510252626, 531305110, 529077974, 484063595, 484063595, 484063595, 484063595, 483006838, 443734313, 478812534, 0, 536488649, 382262, 536488649, 382262, 528100041, 528100041, 532288214, 528100041, 484063595, 484063595, 484063595, 484063595, 528099529, 528099529, 528099529, 528099529],
  [0, 523643593],
  [0, 523119305],
  [0, 533600594, 484063979, 533403798, 474364267, 474888539, 475675355, 475675355],
  [0, 531239638],
  [0, 474364267, 214841707, 458923217],
  [0, 444943146, 514147110, 514147110, 349214070, 310725418, 377833254, 310725926],
  [0, 248387947, 483268971, 489498253],
  [0, 427472085],
  [0, 330254985]
]

def exc_5 : List (ℕ × ℕ) := [(18, 33), (18, 47)]

lemma h_len_5 : F_5.length = M0 := by decide
lemma h_Vlt_5 : V_5 < M0 := by decide
lemma h_vars_5 : chkVarsBound F_5 V_5 = true := by decide
lemma h_chk_5_0 : chkRangeOrExc F_5 V_5 0 8 tbls_5 exc_5 = true := by decide
lemma h_chk_5_1 : chkRangeOrExc F_5 V_5 8 8 tbls_5 exc_5 = true := by decide
lemma h_chk_5_2 : chkRangeOrExc F_5 V_5 16 8 tbls_5 exc_5 = true := by decide
lemma h_chk_5_3 : chkRangeOrExc F_5 V_5 24 4 tbls_5 exc_5 = true := by decide
lemma h_chk_5 : ∀ w < V_5, chkVarSplitsOrExc F_5 V_5 w (tbls_5.getD w []) exc_5 = true := by
  intro w hw
  dsimp only [V_5] at hw
  if hlt_0 : w < 8 then exact chkRangeOrExc_sound _ _ 0 8 _ _ h_chk_5_0 w (by omega) hlt_0 else
  if hlt_1 : w < 16 then exact chkRangeOrExc_sound _ _ 8 8 _ _ h_chk_5_1 w (by omega) hlt_1 else
  if hlt_2 : w < 24 then exact chkRangeOrExc_sound _ _ 16 8 _ _ h_chk_5_2 w (by omega) hlt_2 else
  if hlt_3 : w < 28 then exact chkRangeOrExc_sound _ _ 24 4 _ _ h_chk_5_3 w (by omega) hlt_3 else
  omega
def F_6 : List (List ℕ) :=
  [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [2, 42, 22], [4, 44, 18], [2, 14, 28], [0, 46, 8], [2, 48, 10], [4, 50, 6], [2, 20, 34], [4, 22, 30], [4, 28, 12], [2, 32, 40], [4, 34, 56], [42, 14, 10], [42, 20, 16], [44, 28, 36], [52, 30, 48], [6, 12, 32], [10, 50, 12], [6, 24, 48], [8, 26, 50], [6, 30, 2], [16, 34, 18], [46, 30, 42], [46, 36, 26], [48, 54, 28], [22, 28, 52], [18, 36, 8], [20, 54, 10], [24, 36, 32], [30, 56, 14], [32, 38, 16]]

def V_6 : ℕ := 29

def tbls_6 : List (List ℕ) :=
[
  [0, 1009083182],
  [0, 477772507, 1064708425, 477772507, 1048197833, 493758683, 1064708425, 493758683, 1043649321, 477772507, 1064708425, 477772507, 1056578249, 493759707, 1064708425, 493759707, 1059990217, 477772507, 1059990217, 477772507, 1059990217, 494283099, 1059990217, 1043113545, 1059990217, 477772507, 1059990089, 477772507, 1059990217, 494283099, 1059990217, 1042584393, 1070669204, 1070667156, 1070669204, 1070667156, 1070669204, 1070667156, 1070669204, 1070667156, 209368795, 209368795, 209368795, 209368795, 1072765332, 1070667156, 1072765268, 1070667156, 1059990217, 822461749, 1063655761, 830819636, 1064185033, 1051285140, 1059990217, 1053695177, 209368795, 209368795, 209368795, 209368795, 1059990217, 1049187988, 1059990217, 1009066797],
  [0, 941025577, 1013625426, 1019877746, 1014641371, 1059988171, 1014641371, 1051284050, 316790, 1060055177, 1013494642, 1019885938, 1014641371, 1059988171, 1014641371, 1019615602, 590202505, 805694761, 1013560914, 1019787634, 746205915, 1051285074, 746205915, 1051285074, 784963218, 864374057, 1013559922, 1011399027, 746205915, 1060447881, 746205915, 1009562211],
  [0, 1015599986, 1049678646, 1043649315, 1042662179, 1042662179, 1040573219, 1043653411, 1070669204, 1020934514, 1070669204, 1020934514, 1048920870, 1019615602, 1048920870, 1019615602],
  [0, 1009562470, 1020139883, 1016370022, 1020934507, 1019885930, 1020934507, 1020410218],
  [0, 1056586441, 1070471506, 1054480730, 516823403, 516823403, 1020664154, 1020341660, 866601609, 1056586441, 1069947218, 1054480730, 516823403, 516823403, 1020664154, 1019885914],
  [0, 316790, 1049154358, 1053694379, 516823403, 316790, 1015599926, 1070209426],
  [0, 1064708425, 1070209362, 1070209362, 556230957, 1064708425, 1070209362, 1070209362],
  [0, 1020934891, 484064107, 1070143702, 1060514505, 1020934891, 484064107, 1070733522],
  [0, 974575913, 484064107, 484064107, 1020934507, 1020934507, 1072239830, 1070144722],
  [0, 1043649321, 1020934891, 1070144210, 859269769, 825353013, 1070471378, 1070144210],
  [0, 477772507, 1014641371, 1070143186, 695907540, 477772507, 1014641371, 1070143186],
  [0, 1042662179, 382262, 1010492009],
  [0, 1020139883, 483277163, 1014682217],
  [0, 1064708425, 316790, 316790, 1065948886, 1068044886, 316790, 316790, 872723830, 1014674025, 1053170074, 1056315689, 1049171606, 1051267670, 1053432218, 1010449001, 561689813, 1014674025, 997599625, 1014674025, 5695785, 5695913, 5695849, 1010479721, 813995382, 1014674025, 862399625, 1014674025, 1049171606, 1051267670, 1049171606, 1010479721],
  [0, 1014641371, 981814059, 1014641371, 1070669204, 1073353426, 1003560340, 1056592466, 1011231083, 1014641371, 1012279659, 1014641371, 209367771, 483965803, 209367771, 483965803, 751974774, 746205915, 981814058, 746205915, 477673179, 388525, 477673179, 1056592466, 1011231083, 746205915, 1011231083, 746205915, 477673179, 483965803, 477673179, 483965803],
  [0, 1059990217, 1049678646, 483474283, 382262, 382262, 1053872931, 483474283, 1060514505, 1059465929, 482949995, 483998571, 382262, 382262, 482949995, 483998571],
  [0, 1043649321, 785946322, 1047651113, 484064107, 484064107, 484064107, 484064107],
  [0, 1065948886, 483277163, 483277163, 1020934507, 1020934507, 980605225, 729455825, 382262, 382262, 483277163, 483277163, 1020934507, 1020934507, 1064970441, 1064970441],
  [0, 1060514505],
  [0, 1064185033],
  [0, 1070209362, 1020934891, 1020934763, 1011755371, 1011759451, 1012546267, 1012546267],
  [0, 1065948886],
  [0, 1011231083, 483277163, 844225841],
  [0, 981814059, 1048920870, 1048920870, 872723830, 847596330, 916800294, 841335587],
  [0, 516823403, 1020139883, 1017463598],
  [0, 695907540],
  [0, 858483337],
  [0, 557279533]
]

def exc_6 : List (ℕ × ℕ) := []

lemma h_len_6 : F_6.length = M0 := by decide
lemma h_Vlt_6 : V_6 < M0 := by decide
lemma h_vars_6 : chkVarsBound F_6 V_6 = true := by decide
lemma h_chk_6_0 : chkRangeOrExc F_6 V_6 0 8 tbls_6 exc_6 = true := by decide
lemma h_chk_6_1 : chkRangeOrExc F_6 V_6 8 8 tbls_6 exc_6 = true := by decide
lemma h_chk_6_2 : chkRangeOrExc F_6 V_6 16 8 tbls_6 exc_6 = true := by decide
lemma h_chk_6_3 : chkRangeOrExc F_6 V_6 24 5 tbls_6 exc_6 = true := by decide
lemma h_chk_6 : ∀ w < V_6, chkVarSplitsOrExc F_6 V_6 w (tbls_6.getD w []) exc_6 = true := by
  intro w hw
  dsimp only [V_6] at hw
  if hlt_0 : w < 8 then exact chkRangeOrExc_sound _ _ 0 8 _ _ h_chk_6_0 w (by omega) hlt_0 else
  if hlt_1 : w < 16 then exact chkRangeOrExc_sound _ _ 8 8 _ _ h_chk_6_1 w (by omega) hlt_1 else
  if hlt_2 : w < 24 then exact chkRangeOrExc_sound _ _ 16 8 _ _ h_chk_6_2 w (by omega) hlt_2 else
  if hlt_3 : w < 29 then exact chkRangeOrExc_sound _ _ 24 5 _ _ h_chk_6_3 w (by omega) hlt_3 else
  omega
def F_7 : List (List ℕ) :=
  [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [2, 42, 22], [4, 44, 18], [2, 14, 28], [0, 46, 8], [2, 48, 10], [4, 50, 6], [2, 20, 34], [4, 22, 30], [4, 28, 12], [2, 32, 40], [4, 34, 56], [42, 14, 10], [42, 20, 16], [44, 28, 56], [52, 30, 48], [6, 12, 32], [10, 50, 12], [6, 24, 48], [8, 26, 50], [6, 30, 2], [16, 34, 18], [46, 30, 42], [46, 56, 26], [48, 54, 28], [22, 28, 52], [18, 56, 8], [20, 54, 10], [24, 36, 32], [30, 56, 14], [32, 38, 16]]

def V_7 : ℕ := 29

def tbls_7 : List (List ℕ) :=
[
  [0, 1009332838],
  [0, 208550619, 1064708425, 208550619, 1048197321, 225323739, 1064708425, 225323739, 1043911465, 208550619, 1064708425, 208550619, 1048197321, 225323739, 1064708425, 225323739, 1064184009, 209337051, 1063659849, 209337051, 1064184009, 494283099, 1063659849, 1053433033, 1064184009, 209337051, 1063659849, 209337051, 1064184009, 494283099, 1063659849, 1040503593, 208581339, 208583387, 208581339, 208583387, 1070669204, 158247643, 1070669204, 158247643, 208582363, 208582363, 208582363, 208582363, 1072765332, 1070667156, 24045275, 24045275, 209367771, 209369819, 209367771, 209369819, 1064179921, 1053433033, 1063655761, 1053433033, 209368795, 209368795, 209368795, 209368795, 1064179921, 1009083181, 1063655761, 1006941029],
  [0, 976410921, 1009365603, 1009365603, 745419483, 1059988171, 745419483, 1009332835, 1063725449, 1063725449, 1013559907, 1009365603, 745419483, 1063725449, 745419483, 1006941027, 784963282, 864374153, 1011915123, 1007720819, 745419483, 1042637611, 745419483, 1009083179, 589686409, 864374153, 1011915123, 1007720819, 745419483, 1059661451, 745419483, 1009066795],
  [0, 1019877746, 1042862883, 1043911459, 1048920870, 1042662179, 1048920870, 1043653411, 208581339, 1065032913, 208581339, 1064966353, 208581339, 1019615602, 208581339, 1019615602],
  [0, 1009038182, 1020139883, 1009029990, 584244521, 542567721, 1020139883, 1019615594],
  [0, 1048198345, 1069947218, 1054481609, 516823403, 516823403, 1007465814, 1016143260, 859531913, 1048197833, 2483885, 1054480730, 516823403, 516823403, 1020402010, 1019877722],
  [0, 1063725449, 1043911459, 1053694379, 516823403, 1063725449, 806933814, 1069947282],
  [0, 1064708425, 1069947218, 1069947218, 752236918, 1064708425, 1069947218, 1069947218],
  [0, 751713003, 1501993, 1070142678, 1064708297, 751713003, 1064708297, 1069947090],
  [0, 976677161, 1501993, 3597101, 751118766, 941025641, 784962710, 840224041],
  [0, 1043649321, 751713003, 1049170598, 858745481, 808772457, 1071257810, 864373641],
  [0, 208550619, 745419483, 1048920875, 695907541, 208550619, 745419483, 840029985],
  [0, 1040573219, 1064970441, 1010492009],
  [0, 1020139883, 483277163, 1010487913],
  [0, 1064708425, 1063725449, 1065036937, 780703446, 1010479721, 1059531401, 1060842121, 914953894, 1012578665, 1053169962, 17163990, 874026358, 1010479721, 914953894, 1010449001, 561689813, 1010479721, 996617353, 1014674025, 596219542, 1010479721, 993733257, 1010479721, 805614966, 1014674025, 863710345, 1014674025, 914953894, 1010479721, 914953894, 1010479721],
  [0, 745419483, 981814059, 745419483, 208581339, 1064506577, 208581339, 997857489, 1012021611, 745419483, 1011231083, 745419483, 208581339, 1061887185, 208581339, 997857489, 751188342, 745419483, 981814058, 745419483, 208581339, 599475849, 208581339, 787157586, 1011235179, 745419483, 1012279659, 745419483, 208581339, 628827349, 208581339, 595289737],
  [0, 1064184009, 1048892198, 1049137958, 1064970441, 1063921865, 1049154342, 1049154342, 1064708297, 1063659721, 1048892198, 1048875814, 1064446153, 1063921865, 1049678630, 593946249],
  [0, 1043649321, 784963282, 1043452705, 1501993, 824535341, 3597101, 590997129],
  [0, 1064970441],
  [0, 1064708297],
  [0, 1064184009],
  [0, 1069947218, 751713003, 1069947218, 1012545899, 1011759451, 743324379, 743324379],
  [0, 663295702],
  [0, 1011231083, 483277163, 592661913],
  [0, 981814059, 1048920870, 1048920870, 914953894, 847596330, 881149238, 839248675],
  [0, 516823403, 1020139883, 1015366446],
  [0, 695907540],
  [0, 859531913],
  [0, 742044374, 483277163, 483277163, 601255305, 563506604, 584244649, 729455825, 749036334, 742044278, 591058513, 774148950, 751712619, 751712619, 584244521, 557213997]
]

def exc_7 : List (ℕ × ℕ) := []

lemma h_len_7 : F_7.length = M0 := by decide
lemma h_Vlt_7 : V_7 < M0 := by decide
lemma h_vars_7 : chkVarsBound F_7 V_7 = true := by decide
lemma h_chk_7_0 : chkRangeOrExc F_7 V_7 0 8 tbls_7 exc_7 = true := by decide
lemma h_chk_7_1 : chkRangeOrExc F_7 V_7 8 8 tbls_7 exc_7 = true := by decide
lemma h_chk_7_2 : chkRangeOrExc F_7 V_7 16 8 tbls_7 exc_7 = true := by decide
lemma h_chk_7_3 : chkRangeOrExc F_7 V_7 24 5 tbls_7 exc_7 = true := by decide
lemma h_chk_7 : ∀ w < V_7, chkVarSplitsOrExc F_7 V_7 w (tbls_7.getD w []) exc_7 = true := by
  intro w hw
  dsimp only [V_7] at hw
  if hlt_0 : w < 8 then exact chkRangeOrExc_sound _ _ 0 8 _ _ h_chk_7_0 w (by omega) hlt_0 else
  if hlt_1 : w < 16 then exact chkRangeOrExc_sound _ _ 8 8 _ _ h_chk_7_1 w (by omega) hlt_1 else
  if hlt_2 : w < 24 then exact chkRangeOrExc_sound _ _ 16 8 _ _ h_chk_7_2 w (by omega) hlt_2 else
  if hlt_3 : w < 29 then exact chkRangeOrExc_sound _ _ 24 5 _ _ h_chk_7_3 w (by omega) hlt_3 else
  omega

lemma h_chkMin : chkMinAll F_0 minWits = true := by decide
lemma h_chkDist : chkDistinct F_0 = true := by decide

lemma root_minl (d : ℕ) (hd : d < F_0.length) :
    ∀ e : ℕ, e < F_0.length → e ≠ d → naeL F_0 (fun v => (minWits.getD d 0).testBit v) e := by
  have h := h_chkMin
  unfold chkMinAll at h
  rw [List.all_eq_true] at h
  have h2 := h d (List.mem_range.mpr hd)
  rw [List.all_eq_true] at h2
  intro e he hed
  have h3 := h2 e (List.mem_range.mpr he)
  have hed_b : (e == d) = false := beq_false_of_ne hed
  rw [hed_b, Bool.false_or] at h3
  exact naeClauseB_true_iff _ _ h3

lemma root_distinct (d1 d2 : ℕ) (h1 : d1 < F_0.length) (h2 : d2 < F_0.length)
    (heq : F_0.getD d1 [] = F_0.getD d2 []) : d1 = d2 := by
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

lemma refute_node_7 (Cp : List (List ℕ)) (f : ℕ → ℕ) (cOf : ℕ → ℕ)
    (hsq : sqP Cp) (hbad : badP Cp) (hlen : Cp.length = M0)
    (hsurj : ∀ c < Cp.length, ∃ d < M0, cOf d = c)
    (hcOf_lt : ∀ d < M0, cOf d < Cp.length)
    (hmap : ∀ d < M0, (Cp.getD (cOf d) []).map (img f) = F_7.getD d []) : False := by
  rcases step_split_or_contra F_7 V_7 tbls_7 exc_7
    h_len_7 h_Vlt_7 h_vars_7 h_chk_7
    Cp f cOf hsq hbad hlen hsurj hcOf_lt hmap with ⟨w, mask, hmem, _⟩
  simp [exc_7] at hmem
lemma refute_node_6 (Cp : List (List ℕ)) (f : ℕ → ℕ) (cOf : ℕ → ℕ)
    (hsq : sqP Cp) (hbad : badP Cp) (hlen : Cp.length = M0)
    (hsurj : ∀ c < Cp.length, ∃ d < M0, cOf d = c)
    (hcOf_lt : ∀ d < M0, cOf d < Cp.length)
    (hmap : ∀ d < M0, (Cp.getD (cOf d) []).map (img f) = F_6.getD d []) : False := by
  rcases step_split_or_contra F_6 V_6 tbls_6 exc_6
    h_len_6 h_Vlt_6 h_vars_6 h_chk_6
    Cp f cOf hsq hbad hlen hsurj hcOf_lt hmap with ⟨w, mask, hmem, _⟩
  simp [exc_6] at hmem
lemma refute_node_5 (Cp : List (List ℕ)) (f : ℕ → ℕ) (cOf : ℕ → ℕ)
    (hsq : sqP Cp) (hbad : badP Cp) (hlen : Cp.length = M0)
    (hsurj : ∀ c < Cp.length, ∃ d < M0, cOf d = c)
    (hcOf_lt : ∀ d < M0, cOf d < Cp.length)
    (hmap : ∀ d < M0, (Cp.getD (cOf d) []).map (img f) = F_5.getD d []) : False := by
  rcases step_split_or_contra F_5 V_5 tbls_5 exc_5
    h_len_5 h_Vlt_5 h_vars_5 h_chk_5
    Cp f cOf hsq hbad hlen hsurj hcOf_lt hmap with ⟨w, mask, hmem, f1, hmap1⟩
  simp only [exc_5, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | hmem
  · have hFeq : applySplit F_5 V_5 18 33 = F_6 := by decide
    rw [hFeq] at hmap1
    exact refute_node_6 Cp f1 cOf hsq hbad hlen hsurj hcOf_lt hmap1
  · rcases hmem with ⟨rfl, rfl⟩
    have hFeq : applySplit F_5 V_5 18 47 = F_7 := by decide
    rw [hFeq] at hmap1
    exact refute_node_7 Cp f1 cOf hsq hbad hlen hsurj hcOf_lt hmap1
lemma refute_node_4 (Cp : List (List ℕ)) (f : ℕ → ℕ) (cOf : ℕ → ℕ)
    (hsq : sqP Cp) (hbad : badP Cp) (hlen : Cp.length = M0)
    (hsurj : ∀ c < Cp.length, ∃ d < M0, cOf d = c)
    (hcOf_lt : ∀ d < M0, cOf d < Cp.length)
    (hmap : ∀ d < M0, (Cp.getD (cOf d) []).map (img f) = F_4.getD d []) : False := by
  rcases step_split_or_contra F_4 V_4 tbls_4 exc_4
    h_len_4 h_Vlt_4 h_vars_4 h_chk_4
    Cp f cOf hsq hbad hlen hsurj hcOf_lt hmap with ⟨w, mask, hmem, _⟩
  simp [exc_4] at hmem
lemma refute_node_3 (Cp : List (List ℕ)) (f : ℕ → ℕ) (cOf : ℕ → ℕ)
    (hsq : sqP Cp) (hbad : badP Cp) (hlen : Cp.length = M0)
    (hsurj : ∀ c < Cp.length, ∃ d < M0, cOf d = c)
    (hcOf_lt : ∀ d < M0, cOf d < Cp.length)
    (hmap : ∀ d < M0, (Cp.getD (cOf d) []).map (img f) = F_3.getD d []) : False := by
  rcases step_split_or_contra F_3 V_3 tbls_3 exc_3
    h_len_3 h_Vlt_3 h_vars_3 h_chk_3
    Cp f cOf hsq hbad hlen hsurj hcOf_lt hmap with ⟨w, mask, hmem, f1, hmap1⟩
  simp only [exc_3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩
  have hFeq : applySplit F_3 V_3 19 3 = F_4 := by decide
  rw [hFeq] at hmap1
  exact refute_node_4 Cp f1 cOf hsq hbad hlen hsurj hcOf_lt hmap1
lemma refute_node_2 (Cp : List (List ℕ)) (f : ℕ → ℕ) (cOf : ℕ → ℕ)
    (hsq : sqP Cp) (hbad : badP Cp) (hlen : Cp.length = M0)
    (hsurj : ∀ c < Cp.length, ∃ d < M0, cOf d = c)
    (hcOf_lt : ∀ d < M0, cOf d < Cp.length)
    (hmap : ∀ d < M0, (Cp.getD (cOf d) []).map (img f) = F_2.getD d []) : False := by
  rcases step_split_or_contra F_2 V_2 tbls_2 exc_2
    h_len_2 h_Vlt_2 h_vars_2 h_chk_2
    Cp f cOf hsq hbad hlen hsurj hcOf_lt hmap with ⟨w, mask, hmem, _⟩
  simp [exc_2] at hmem
lemma refute_node_1 (Cp : List (List ℕ)) (f : ℕ → ℕ) (cOf : ℕ → ℕ)
    (hsq : sqP Cp) (hbad : badP Cp) (hlen : Cp.length = M0)
    (hsurj : ∀ c < Cp.length, ∃ d < M0, cOf d = c)
    (hcOf_lt : ∀ d < M0, cOf d < Cp.length)
    (hmap : ∀ d < M0, (Cp.getD (cOf d) []).map (img f) = F_1.getD d []) : False := by
  rcases step_split_or_contra F_1 V_1 tbls_1 exc_1
    h_len_1 h_Vlt_1 h_vars_1 h_chk_1
    Cp f cOf hsq hbad hlen hsurj hcOf_lt hmap with ⟨w, mask, hmem, f1, hmap1⟩
  simp only [exc_1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩
  have hFeq : applySplit F_1 V_1 19 3 = F_2 := by decide
  rw [hFeq] at hmap1
  exact refute_node_2 Cp f1 cOf hsq hbad hlen hsurj hcOf_lt hmap1
lemma refute_node_0 (Cp : List (List ℕ)) (f : ℕ → ℕ) (cOf : ℕ → ℕ)
    (hsq : sqP Cp) (hbad : badP Cp) (hlen : Cp.length = M0)
    (hsurj : ∀ c < Cp.length, ∃ d < M0, cOf d = c)
    (hcOf_lt : ∀ d < M0, cOf d < Cp.length)
    (hmap : ∀ d < M0, (Cp.getD (cOf d) []).map (img f) = F_0.getD d []) : False := by
  rcases step_split_or_contra F_0 V_0 tbls_0 exc_0
    h_len_0 h_Vlt_0 h_vars_0 h_chk_0
    Cp f cOf hsq hbad hlen hsurj hcOf_lt hmap with ⟨w, mask, hmem, f1, hmap1⟩
  simp only [exc_0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | hmem
  · have hFeq : applySplit F_0 V_0 18 33 = F_1 := by decide
    rw [hFeq] at hmap1
    exact refute_node_1 Cp f1 cOf hsq hbad hlen hsurj hcOf_lt hmap1
  rcases hmem with ⟨rfl, rfl⟩ | hmem
  · have hFeq : applySplit F_0 V_0 18 47 = F_3 := by decide
    rw [hFeq] at hmap1
    exact refute_node_3 Cp f1 cOf hsq hbad hlen hsurj hcOf_lt hmap1
  · rcases hmem with ⟨rfl, rfl⟩
    have hFeq : applySplit F_0 V_0 19 3 = F_5 := by decide
    rw [hFeq] at hmap1
    exact refute_node_5 Cp f1 cOf hsq hbad hlen hsurj hcOf_lt hmap1

lemma main_refute :
    ¬ (∀ (Cl : List (List ℕ)),
      Cl = F_0 →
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
  rcases hall F_0 rfl with ⟨Cp, f, ⟨hsq, hbad, _hminl, honto⟩, hlen_le⟩
  change ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F_0.length ∧ (Cp.getD c []).map (img f) = F_0.getD d [] at honto
  have hhit : ∀ d : ℕ, d < F_0.length → ∃ c : ℕ, c < Cp.length ∧ (Cp.getD c []).map (img f) = F_0.getD d [] := by
    intro d hd
    by_contra hno
    apply hbad
    refine ⟨fun u => (minWits.getD d 0).testBit (f u / 2) != (f u % 2 == 1), ?_⟩
    intro c hc
    rcases honto c hc with ⟨e, he, hmap⟩
    have hed : e ≠ d := by
      intro heq; subst heq; exact hno ⟨c, hc, hmap⟩
    exact pullback_naeL Cp F_0 f (fun v => (minWits.getD d 0).testBit v) c e hmap (root_minl d hd e he hed)
  let cOfFin : Fin F_0.length → Fin Cp.length := fun d =>
    ⟨Classical.choose (hhit d.1 d.2), (Classical.choose_spec (hhit d.1 d.2)).1⟩
  have hcOf_map : ∀ d : Fin F_0.length, (Cp.getD (cOfFin d).1 []).map (img f) = F_0.getD d.1 [] :=
    fun d => (Classical.choose_spec (hhit d.1 d.2)).2
  have hcOf_inj : Function.Injective cOfFin := by
    intro d1 d2 heq
    have h1 := hcOf_map d1
    have h2 := hcOf_map d2
    rw [heq] at h1
    exact Fin.ext (root_distinct d1.1 d2.1 d1.2 d2.2 (h1.symm.trans h2))
  have hcard_le : F_0.length ≤ Cp.length := by
    have := Fintype.card_le_of_injective cOfFin hcOf_inj
    simpa using this
  have hCp_eq : Cp.length = M0 := by have := h_len_0; omega
  have hcOf_surj : Function.Surjective cOfFin := by
    have hbij : Function.Bijective cOfFin :=
      (Fintype.bijective_iff_injective_and_card cOfFin).mpr ⟨hcOf_inj, by simp [hCp_eq, h_len_0]⟩
    exact hbij.2
  let cOf : ℕ → ℕ := fun d => if hd : d < F_0.length then (cOfFin ⟨d, hd⟩).1 else 0
  have hsurj2 : ∀ c < Cp.length, ∃ d < M0, cOf d = c := by
    intro c hc
    obtain ⟨d, hd⟩ := hcOf_surj ⟨c, hc⟩
    refine ⟨d.1, by have := h_len_0; omega, ?_⟩
    have hdv : d.1 < F_0.length := d.2
    simp only [cOf, hdv, ↓reduceDIte]
    exact congrArg Fin.val hd
  have hcOf_lt : ∀ d < M0, cOf d < Cp.length := by
    intro d hd
    have hdv : d < F_0.length := by have := h_len_0; omega
    simp only [cOf, hdv, ↓reduceDIte]
    exact (cOfFin ⟨d, hdv⟩).2
  have hmap0 : ∀ d < M0, (Cp.getD (cOf d) []).map (img f) = F_0.getD d [] := by
    intro d hd
    have hdv : d < F_0.length := by have := h_len_0; omega
    simp only [cOf, hdv, ↓reduceDIte]
    exact hcOf_map ⟨d, hdv⟩
  exact refute_node_0 Cp f cOf hsq hbad hCp_eq hsurj2 hcOf_lt hmap0

end PEqualNP.Outside.L_lib_27761

theorem PEqualNP.Outside.L_lib_27761 :
  ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [2, 42, 22], [4, 44, 18], [2, 14, 28], [0, 46, 8], [2, 48, 10], [4, 50, 6], [2, 20, 34], [4, 22, 30], [4, 28, 12], [2, 32, 40], [4, 34, 36], [42, 14, 10], [42, 20, 16], [44, 28, 36], [52, 30, 48], [6, 12, 32], [10, 50, 12], [6, 24, 48], [8, 26, 50], [6, 30, 2], [16, 34, 18], [46, 30, 42], [46, 36, 26], [48, 38, 28], [22, 28, 52], [18, 36, 8], [20, 38, 10], [24, 36, 32], [30, 36, 14], [32, 38, 16]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 37) :=
  PEqualNP.Outside.L_lib_27761.main_refute
