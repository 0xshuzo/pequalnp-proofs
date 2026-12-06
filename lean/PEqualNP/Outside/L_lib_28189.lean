import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_28189

def N0 : List (List ℕ) := [[2, 7, 12, 17], [2, 3, 4, 5, 6], [3, 7, 8], [4, 8, 9], [5, 9, 10], [6, 10, 11], [0, 11], [8, 12, 13], [9, 13, 14], [10, 14, 15], [11, 15, 16], [0, 16], [13, 17, 18], [14, 18, 19], [15, 19, 20], [16, 20, 21], [0, 21], [1, 18], [1, 19], [1, 20], [1, 21], [0, 1, 14, 17, 20]]

def clList : List (List (ℕ × Bool)) :=
  [[(0, true)], [(1, false)]] ++
  (List.range N0.length).map (fun w => (w, false) :: (N0.getD w []).map (fun y => (y, true))) ++
  (List.range N0.length).map (fun w => (w, true) :: (N0.getD w []).map (fun y => (y, false)))

def isFalsified (pm nm : ℕ) (p : ℕ × Bool) : Bool :=
  if p.2 then Nat.testBit nm p.1 else Nat.testBit pm p.1

def allFalsified (pm nm : ℕ) : List (ℕ × Bool) → Bool
  | [] => true
  | p :: ps => if isFalsified pm nm p then allFalsified pm nm ps else false

def unitForced (pm nm : ℕ) (v : ℕ) (b : Bool) : List (ℕ × Bool) → Bool
  | [] => true
  | p :: ps =>
    if (Nat.beq p.1 v && Bool.beq p.2 b) || isFalsified pm nm p then unitForced pm nm v b ps else false

def checkProg : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _ => none
  | fuel + 1, pm, nm, 0 :: cid :: rest =>
    if allFalsified pm nm (clList.getD cid []) && Nat.blt cid clList.length then some rest else none
  | fuel + 1, pm, nm, 1 :: cid :: v :: b :: rest =>
    let bv := Nat.beq b 1
    if unitForced pm nm v bv (clList.getD cid []) && Nat.blt cid clList.length then
      let pm' := if bv then pm ||| (1 <<< v) else pm
      let nm' := if bv then nm else nm ||| (1 <<< v)
      checkProg fuel pm' nm' rest
    else none
  | fuel + 1, pm, nm, 2 :: v :: rest =>
    match checkProg fuel pm (nm ||| (1 <<< v)) rest with
    | none => none
    | some rest2 => checkProg fuel (pm ||| (1 <<< v)) nm rest2
  | _, _, _, _ => none

def agrees (A : ℕ → Bool) (pm nm : ℕ) : Prop :=
  (∀ v : ℕ, Nat.testBit pm v = true → A v = true) ∧
  (∀ v : ℕ, Nat.testBit nm v = true → A v = false)

lemma agrees_set_true {A : ℕ → Bool} {pm nm v : ℕ} (ha : agrees A pm nm) (hv : A v = true) :
    agrees A (pm ||| (1 <<< v)) nm := by
  refine ⟨fun u hu => ?_, ha.2⟩
  rw [Nat.testBit_or, Nat.testBit_shiftLeft] at hu
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hu
  rcases hu with h1 | ⟨hle, hbit⟩
  · exact ha.1 u h1
  · have hsub : u - v = 0 := by
      by_contra hne
      have hpow : 1 < 2 ^ (u - v) := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (u - v) := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : (1 : ℕ).testBit (u - v) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow]; rfl
      rw [h1] at hbit; exact Bool.false_ne_true hbit
    have huv : u = v := by omega
    subst huv; exact hv

lemma agrees_set_false {A : ℕ → Bool} {pm nm v : ℕ} (ha : agrees A pm nm) (hv : A v = false) :
    agrees A pm (nm ||| (1 <<< v)) := by
  refine ⟨ha.1, fun u hu => ?_⟩
  rw [Nat.testBit_or, Nat.testBit_shiftLeft] at hu
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hu
  rcases hu with h1 | ⟨hle, hbit⟩
  · exact ha.2 u h1
  · have hsub : u - v = 0 := by
      by_contra hne
      have hpow : 1 < 2 ^ (u - v) := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (u - v) := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : (1 : ℕ).testBit (u - v) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow]; rfl
      rw [h1] at hbit; exact Bool.false_ne_true hbit
    have huv : u = v := by omega
    subst huv; exact hv

lemma isFalsified_sound {A : ℕ → Bool} {pm nm : ℕ} {p : ℕ × Bool}
    (ha : agrees A pm nm) (hf : isFalsified pm nm p = true) : A p.1 ≠ p.2 := by
  rcases p with ⟨u, b⟩; dsimp only; unfold isFalsified at hf; dsimp only at hf; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hf; rw [ha.1 u hf]; decide
  · simp only [↓reduceIte] at hf; rw [ha.2 u hf]; decide

lemma allFalsified_sound {A : ℕ → Bool} {pm nm : ℕ} {cl : List (ℕ × Bool)}
    (ha : agrees A pm nm) (hf : allFalsified pm nm cl = true) : ∀ p ∈ cl, A p.1 ≠ p.2 := by
  induction cl with
  | nil => intro _ h; cases h
  | cons p ps ih =>
    unfold allFalsified at hf; split_ifs at hf with h1
    intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
    · exact isFalsified_sound ha h1
    · exact ih hf q hq'

lemma unitForced_sound {A : ℕ → Bool} {pm nm v : ℕ} {b : Bool} {cl : List (ℕ × Bool)}
    (ha : agrees A pm nm) (hf : unitForced pm nm v b cl = true)
    (hsat : ∃ p ∈ cl, A p.1 = p.2) : A v = b := by
  rcases hsat with ⟨p, hp, hAp⟩
  induction cl with
  | nil => cases hp
  | cons q qs ih =>
    unfold unitForced at hf; split_ifs at hf with h1
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h1
      rcases h1 with ⟨h1v, h1b⟩ | hfal
      · have h1b' : p.2 = b := by cases hb1 : p.2 <;> cases hb2 : b <;> rw [hb1, hb2] at h1b <;> simp [Bool.beq] at h1b ⊢
        rw [← h1v, ← h1b']; exact hAp
      · exact absurd hAp (isFalsified_sound ha hfal)
    · exact ih hf hp'

lemma checkProg_sound (A : ℕ → Bool)
    (hsat : ∀ cl ∈ clList, ∃ p ∈ cl, A p.1 = p.2) :
    ∀ fuel pm nm prog rest, agrees A pm nm → checkProg fuel pm nm prog = some rest → False := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ h; simp [checkProg] at h
  | succ fuel ih =>
    intro pm nm prog rest ha hchk
    match prog with
    | 0 :: cid :: rest0 =>
      simp only [checkProg] at hchk; split_ifs at hchk with hc
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      have hmem : clList.getD cid [] ∈ clList := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc.2]
      rcases hsat _ hmem with ⟨p, hp, hAp⟩
      exact allFalsified_sound ha hc.1 p hp hAp
    | 1 :: cid :: v :: b :: rest0 =>
      simp only [checkProg] at hchk
      by_cases hc : (unitForced pm nm v (Nat.beq b 1) (clList.getD cid []) && Nat.blt cid clList.length) = true
      · rw [if_pos hc] at hchk
        simp only [Bool.and_eq_true, Nat.blt_eq] at hc
        have hmem : clList.getD cid [] ∈ clList := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc.2]
        have hAv : A v = Nat.beq b 1 := unitForced_sound ha hc.1 (hsat _ hmem)
        cases hb : Nat.beq b 1
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hchk; rw [hb] at hAv
          exact ih pm (nm ||| (1 <<< v)) rest0 rest (agrees_set_false ha hAv) hchk
        · simp only [hb, ↓reduceIte] at hchk; rw [hb] at hAv
          exact ih (pm ||| (1 <<< v)) nm rest0 rest (agrees_set_true ha hAv) hchk
      · rw [if_neg hc] at hchk; cases hchk
    | 2 :: v :: rest0 =>
      simp only [checkProg] at hchk
      cases h1 : checkProg fuel pm (nm ||| (1 <<< v)) rest0 with
      | none => rw [h1] at hchk; cases hchk
      | some rest2 =>
        rw [h1] at hchk
        cases hAv : A v
        · exact ih pm (nm ||| (1 <<< v)) rest0 rest2 (agrees_set_false ha hAv) h1
        · exact ih (pm ||| (1 <<< v)) nm rest2 rest (agrees_set_true ha hAv) hchk
    | [] => simp [checkProg] at hchk
    | [_] => simp [checkProg] at hchk
    | 1 :: [_] => simp [checkProg] at hchk
    | 1 :: [_, _] => simp [checkProg] at hchk
    | (k + 3) :: _ :: _ => simp [checkProg] at hchk

def proofProg : List ℕ := [1,0,0,1,1,1,1,0,2,11,1,35,16,0,1,40,21,0,1,22,20,0,1,17,15,0,1,12,10,0,1,21,19,0,1,16,14,0,1,11,9,0,1,20,18,0,1,15,13,0,1,10,8,0,1,19,17,0,1,14,12,0,1,9,7,0,1,2,2,1,1,4,3,1,1,5,4,1,1,6,5,1,1,7,6,1,0,25,1,30,6,1,2,18,1,19,17,0,2,20,1,21,19,0,2,13,1,14,12,0,2,7,1,2,2,1,2,10,2,15,1,16,14,0,1,11,9,0,1,10,8,0,1,4,3,1,1,5,4,1,1,6,5,1,0,25,1,34,16,0,1,17,21,1,0,40,1,29,5,1,2,3,1,4,8,1,2,9,1,10,14,1,1,16,15,1,0,33,1,27,4,0,0,28,1,25,4,0,1,28,9,0,1,5,8,1,1,10,14,1,1,16,15,1,0,33,1,9,8,1,2,14,1,10,9,1,2,10,1,11,15,1,1,34,16,0,1,17,21,1,0,40,1,29,5,1,1,28,4,1,1,27,3,1,1,25,2,0,0,26,1,16,15,1,2,10,1,34,16,0,1,17,21,1,0,40,1,29,5,1,1,33,9,1,1,28,4,1,1,27,3,1,1,25,2,0,0,26,1,15,14,1,1,16,15,1,2,10,1,34,16,0,1,17,21,1,0,40,1,29,5,1,1,33,9,1,1,28,4,1,1,32,8,1,1,27,3,1,1,25,2,0,1,26,7,0,1,2,12,1,0,31,1,22,21,1,1,40,16,1,1,39,15,1,1,34,10,1,1,29,5,1,2,9,1,33,14,0,1,38,19,0,1,15,13,0,1,10,8,0,1,14,12,0,1,9,7,0,1,2,2,1,1,4,3,1,1,5,4,1,0,25,1,28,4,1,2,3,1,27,8,0,2,13,1,14,12,0,1,9,7,0,1,2,2,1,0,4,1,32,14,0,1,15,19,1,0,38,1,25,2,0,2,7,1,2,12,1,1,14,13,1,1,31,8,0,1,32,14,0,1,15,19,1,0,38,1,26,8,0,2,13,1,9,12,1,0,14,1,32,14,0,1,15,19,1,0,38,1,20,19,1,1,21,20,1,1,22,21,1,1,40,16,1,1,39,15,1,1,34,10,1,1,29,5,1,1,38,14,1,1,33,9,1,1,28,4,1,1,37,13,1,1,32,8,1,1,27,3,1,1,25,2,0,1,26,7,0,1,31,12,0,1,2,17,1,0,36]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma proofProg_ok : checkProg 168 0 0 proofProg = some [] := rfl

lemma N0_nonempty : ∀ w : ℕ, w < N0.length → N0.getD w [] ≠ [] := by decide

theorem main_proof :
  let N : List (List ℕ) := [[2, 7, 12, 17], [2, 3, 4, 5, 6], [3, 7, 8], [4, 8, 9], [5, 9, 10], [6, 10, 11], [0, 11], [8, 12, 13], [9, 13, 14], [10, 14, 15], [11, 15, 16], [0, 16], [13, 17, 18], [14, 18, 19], [15, 19, 20], [16, 20, 21], [0, 21], [1, 18], [1, 19], [1, 20], [1, 21], [0, 1, 14, 17, 20]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  classical
  let A : ℕ → Bool := fun v =>
    decide (¬ ∃ r : ℕ → ℕ, r 0 = v ∧ (∀ i : ℕ, r (i + 1) ∈ N0.getD (r i) []) ∧ (∀ i j : ℕ, p i ≠ r j))
  have hsat : ∀ cl ∈ clList, ∃ l ∈ cl, A l.1 = l.2 := by
    intro cl hcl
    simp only [clList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hcl
    rcases hcl with ((rfl | rfl) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
    · refine ⟨(0, true), by simp, ?_⟩
      simp only [A, decide_eq_true_eq]
      rintro ⟨r, hr0, _, hrdisj⟩; exact hrdisj 0 0 (hp0.trans hr0.symm)
    · refine ⟨(1, false), by simp, ?_⟩
      simp only [A, decide_eq_false_iff_not, not_not]
      exact ⟨q, hq0, fun i => (hstep i).2, hdisj⟩
    · by_cases hAw : A w = false
      · exact ⟨(w, false), by simp, hAw⟩
      · have hAwT : A w = true := by cases h : A w <;> simp_all
        have hno : ¬ ∃ r : ℕ → ℕ, r 0 = w ∧ (∀ i, r (i + 1) ∈ N0.getD (r i) []) ∧ (∀ i j, p i ≠ r j) := by
          simpa [A] using hAwT
        by_cases honp : ∃ i, p i = w
        · rcases honp with ⟨i, rfl⟩
          refine ⟨(p (i + 1), true), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p (i + 1), (hstep i).1, rfl⟩), ?_⟩
          simp only [A, decide_eq_true_eq]; rintro ⟨r, hr0, _, hrdisj⟩
          exact hrdisj (i + 1) 0 hr0.symm
        · have hne := N0_nonempty w hw
          have hex : ∃ y ∈ N0.getD w [], A y = true := by
            by_contra hall; push_neg at hall
            rcases List.exists_mem_of_ne_nil (N0.getD w []) hne with ⟨y, hy⟩
            have hAyF : A y = false := by cases h : A y; rfl; exact absurd h (hall y hy)
            have ⟨r, hr0, hrst, hrdisj⟩ : ∃ r : ℕ → ℕ, r 0 = y ∧ (∀ i, r (i + 1) ∈ N0.getD (r i) []) ∧ (∀ i j, p i ≠ r j) := by
              simpa [A] using hAyF
            apply hno
            refine ⟨fun k => match k with | 0 => w | k + 1 => r k, rfl, ?_, ?_⟩
            · intro k; cases k with | zero => simpa [hr0] using hy | succ k => exact hrst k
            · intro i j; cases j with | zero => exact fun h => honp ⟨i, h⟩ | succ j => exact hrdisj i j
          rcases hex with ⟨y, hy, hAy⟩
          exact ⟨(y, true), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, hy, rfl⟩), hAy⟩
    · by_cases hAw : A w = true
      · exact ⟨(w, true), by simp, hAw⟩
      · have hAwF : A w = false := by cases h : A w <;> simp_all
        have ⟨r, hr0, hrst, hrdisj⟩ : ∃ r : ℕ → ℕ, r 0 = w ∧ (∀ i, r (i + 1) ∈ N0.getD (r i) []) ∧ (∀ i j, p i ≠ r j) := by
          simpa [A] using hAwF
        have hy : r 1 ∈ N0.getD w [] := by rw [← hr0]; exact hrst 0
        refine ⟨(r 1, false), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r 1, hy, rfl⟩), ?_⟩
        simp only [A, decide_eq_false_iff_not, not_not]
        exact ⟨fun k => r (k + 1), rfl, fun k => hrst (k + 1), fun i j => hrdisj i (j + 1)⟩
  exact checkProg_sound A hsat _ 0 0 proofProg [] ⟨by simp, by simp⟩ proofProg_ok

end PEqualNP.Outside.L_lib_28189

theorem PEqualNP.Outside.L_lib_28189 :
  let N : List (List ℕ) := [[2, 7, 12, 17], [2, 3, 4, 5, 6], [3, 7, 8], [4, 8, 9], [5, 9, 10], [6, 10, 11], [0, 11], [8, 12, 13], [9, 13, 14], [10, 14, 15], [11, 15, 16], [0, 16], [13, 17, 18], [14, 18, 19], [15, 19, 20], [16, 20, 21], [0, 21], [1, 18], [1, 19], [1, 20], [1, 21], [0, 1, 14, 17, 20]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)) := PEqualNP.Outside.L_lib_28189.main_proof
