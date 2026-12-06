import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26130_aux

def Cl : List (List ℕ) :=
  [[6, 10, 16], [9, 10, 18], [2, 15, 18], [0, 8, 13, 18], [0, 4, 9, 14], [3, 4, 15, 16], [0, 7, 12, 16], [6, 11, 14, 18], [0, 6, 15], [3, 12, 17, 18], [5, 9, 11, 16]]

def naeL (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))

def bad (F : List (List ℕ)) : Prop := ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c

def minl (F : List (List ℕ)) : Prop :=
  ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d

def varsL (F : List (List ℕ)) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun c => (Finset.range ((F.getD c []).length)).image (fun p => (F.getD c []).getD p 0 / 2))

def z0 (F : List (List ℕ)) : Prop :=
  ∃ X : Finset ℕ, X ⊆ Finset.range F.length ∧ (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c ∈ X → naeL F A c) ∧
    ∀ Y : Finset ℕ, Y ⊆ X → Y.card ≤ (varsL F Y).card

def mg (u v s : ℕ) (F : List (List ℕ)) : List (List ℕ) :=
  F.map (fun C => C.map (fun l => if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l))

def gt : ℕ → List (List ℕ) → Prop := fun T =>
  Nat.rec (motive := fun _ => List (List ℕ) → Prop) (fun F => z0 F)
    (fun _ ih F => z0 F ∨ ∃ u v : ℕ, u ≠ v ∧ ih (mg u v 0 F) ∧ ih (mg u v 1 F)) T

-- Signed variable permutation invariance of z0 and gt
def srenLit (σ : ℕ → ℕ) (fl : ℕ → Bool) (l : ℕ) : ℕ :=
  2 * σ (l / 2) + (l % 2 + if fl (l / 2) then 1 else 0) % 2

def sren (σ : ℕ → ℕ) (fl : ℕ → Bool) (F : List (List ℕ)) : List (List ℕ) :=
  F.map (fun C => C.map (srenLit σ fl))

theorem srenLit_div2 (σ : ℕ → ℕ) (fl : ℕ → Bool) (l : ℕ) :
    srenLit σ fl l / 2 = σ (l / 2) := by
  unfold srenLit; omega

theorem srenLit_mod2 (σ : ℕ → ℕ) (fl : ℕ → Bool) (l : ℕ) :
    srenLit σ fl l % 2 = (l % 2 + if fl (l / 2) then 1 else 0) % 2 := by
  unfold srenLit; omega

theorem sren_length (σ : ℕ → ℕ) (fl : ℕ → Bool) (F : List (List ℕ)) :
    (sren σ fl F).length = F.length := by
  simp [sren]

theorem sren_getD (σ : ℕ → ℕ) (fl : ℕ → Bool) (F : List (List ℕ)) (c : ℕ) :
    (sren σ fl F).getD c [] = (F.getD c []).map (srenLit σ fl) := by
  unfold sren
  by_cases hc : c < F.length
  · simp [hc]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hc)]

theorem lit_eval_sren (σ : ℕ → ℕ) (fl : ℕ → Bool) (A : ℕ → Bool) (l : ℕ) :
    (A (srenLit σ fl l / 2) != (srenLit σ fl l % 2 == 1)) =
    ((A (σ (l / 2)) != fl (l / 2)) != (l % 2 == 1)) := by
  rw [srenLit_div2, srenLit_mod2]
  cases A (σ (l / 2)) <;> cases fl (l / 2) <;>
    rcases (show l % 2 = 0 ∨ l % 2 = 1 by omega) with h | h <;> simp [h]

theorem getD_map_eq (f : ℕ → ℕ) (L : List ℕ) (p : ℕ) (hp : p < L.length) :
    (L.map f).getD p 0 = f (L.getD p 0) := by
  rw [List.getD_eq_getElem (L.map f) 0 (by rw [List.length_map]; exact hp),
    List.getD_eq_getElem L 0 hp, List.getElem_map]

theorem naeL_sren (σ : ℕ → ℕ) (fl : ℕ → Bool) (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) :
    naeL (sren σ fl F) A c ↔ naeL F (fun w => A (σ w) != fl w) c := by
  unfold naeL
  rw [sren_getD, List.length_map]
  constructor
  · rintro ⟨p, hp, q, hq, hne⟩
    refine ⟨p, hp, q, hq, ?_⟩
    rw [getD_map_eq _ _ p hp, getD_map_eq _ _ q hq, lit_eval_sren, lit_eval_sren] at hne
    exact hne
  · rintro ⟨p, hp, q, hq, hne⟩
    refine ⟨p, hp, q, hq, ?_⟩
    rw [getD_map_eq _ _ p hp, getD_map_eq _ _ q hq, lit_eval_sren, lit_eval_sren]
    exact hne

theorem varsL_sren (σ : ℕ → ℕ) (fl : ℕ → Bool) (F : List (List ℕ)) (S : Finset ℕ) :
    varsL (sren σ fl F) S = (varsL F S).image σ := by
  unfold varsL
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, sren_getD, List.length_map]
  constructor
  · rintro ⟨c, hc, p, hp, hpx⟩
    rw [getD_map_eq _ _ p hp, srenLit_div2] at hpx
    exact ⟨(F.getD c []).getD p 0 / 2, ⟨c, hc, p, hp, rfl⟩, hpx⟩
  · rintro ⟨y, ⟨c, hc, p, hp, rfl⟩, rfl⟩
    refine ⟨c, hc, p, hp, ?_⟩
    rw [getD_map_eq _ _ p hp, srenLit_div2]

theorem z0_sren (σ : Equiv.Perm ℕ) (fl : ℕ → Bool) (F : List (List ℕ)) :
    z0 (sren σ fl F) ↔ z0 F := by
  unfold z0
  rw [sren_length]
  constructor
  · rintro ⟨X, hXsub, hXunsat, hXhall⟩
    refine ⟨X, hXsub, ?_, ?_⟩
    · rintro ⟨B, hB⟩
      apply hXunsat
      refine ⟨fun w => B (σ.symm w) != fl (σ.symm w), fun c hc => ?_⟩
      rw [naeL_sren]
      have hfun : (fun w => (B (σ.symm (σ w)) != fl (σ.symm (σ w))) != fl w) = B := by
        funext w
        simp only [Equiv.symm_apply_apply]
        cases B w <;> cases fl w <;> rfl
      rw [hfun]
      exact hB c hc
    · intro Y hY
      have h := hXhall Y hY
      rwa [varsL_sren, Finset.card_image_of_injective _ σ.injective] at h
  · rintro ⟨X, hXsub, hXunsat, hXhall⟩
    refine ⟨X, hXsub, ?_, ?_⟩
    · rintro ⟨A, hA⟩
      apply hXunsat
      refine ⟨fun w => A (σ w) != fl w, fun c hc => ?_⟩
      exact (naeL_sren σ fl F A c).mp (hA c hc)
    · intro Y hY
      rw [varsL_sren, Finset.card_image_of_injective _ σ.injective]
      exact hXhall Y hY

theorem mg_sren (σ : Equiv.Perm ℕ) (fl : ℕ → Bool) (u v s : ℕ) (F : List (List ℕ)) :
    mg (σ u) (σ v) ((s + if fl u != fl v then 1 else 0) % 2) (sren σ fl F) =
    sren σ fl (mg u v s F) := by
  unfold mg sren
  simp only [List.map_map]
  apply List.map_congr_left
  intro C _
  simp only [Function.comp_apply, List.map_map]
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_apply, srenLit_div2, srenLit_mod2, σ.injective.eq_iff]
  by_cases h : l / 2 = v
  · simp only [h, ↓reduceIte]
    unfold srenLit
    have hdiv : (2 * u + (l % 2 + s) % 2) / 2 = u := by omega
    have hmod : (2 * u + (l % 2 + s) % 2) % 2 = (l % 2 + s) % 2 := by omega
    rw [hdiv, hmod]
    cases fl u <;> cases fl v <;> simp <;> omega
  · simp only [h, ↓reduceIte]

theorem gt_sren : ∀ (T : ℕ) (σ : Equiv.Perm ℕ) (fl : ℕ → Bool) (F : List (List ℕ)),
    gt T (sren σ fl F) ↔ gt T F
  | 0, σ, fl, F => z0_sren σ fl F
  | T + 1, σ, fl, F => by
    change (z0 (sren σ fl F) ∨ ∃ u v : ℕ, u ≠ v ∧ gt T (mg u v 0 (sren σ fl F)) ∧ gt T (mg u v 1 (sren σ fl F))) ↔
           (z0 F ∨ ∃ u v : ℕ, u ≠ v ∧ gt T (mg u v 0 F) ∧ gt T (mg u v 1 F))
    rw [z0_sren]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨u, v, huv, h0, h1⟩
      refine ⟨σ.symm u, σ.symm v, fun e => huv (σ.symm.injective e), ?_, ?_⟩
      · have h0' := h0
        have h1' := h1
        rw [← Equiv.apply_symm_apply σ u, ← Equiv.apply_symm_apply σ v] at h0' h1'
        by_cases hfl : fl (σ.symm u) = fl (σ.symm v)
        · have heq : (0 + if fl (σ.symm u) != fl (σ.symm v) then 1 else 0) % 2 = 0 := by simp [hfl]
          rw [← heq, mg_sren, gt_sren] at h0'; exact h0'
        · have heq : (0 + if fl (σ.symm u) != fl (σ.symm v) then 1 else 0) % 2 = 1 := by
            cases h1a : fl (σ.symm u) <;> cases h2a : fl (σ.symm v) <;> simp_all
          rw [← heq, mg_sren, gt_sren] at h1'; exact h1'
      · have h0' := h0
        have h1' := h1
        rw [← Equiv.apply_symm_apply σ u, ← Equiv.apply_symm_apply σ v] at h0' h1'
        by_cases hfl : fl (σ.symm u) = fl (σ.symm v)
        · have heq : (1 + if fl (σ.symm u) != fl (σ.symm v) then 1 else 0) % 2 = 1 := by simp [hfl]
          rw [← heq, mg_sren, gt_sren] at h1'; exact h1'
        · have heq : (1 + if fl (σ.symm u) != fl (σ.symm v) then 1 else 0) % 2 = 0 := by
            cases h1a : fl (σ.symm u) <;> cases h2a : fl (σ.symm v) <;> simp_all
          rw [← heq, mg_sren, gt_sren] at h0'; exact h0'
    · rintro ⟨u, v, huv, h0, h1⟩
      refine ⟨σ u, σ v, fun e => huv (σ.injective e), ?_, ?_⟩
      · by_cases hfl : fl u = fl v
        · have heq : (0 + if fl u != fl v then 1 else 0) % 2 = 0 := by simp [hfl]
          rw [← heq, mg_sren, gt_sren]; exact h0
        · have heq : (1 + if fl u != fl v then 1 else 0) % 2 = 0 := by
            cases h1a : fl u <;> cases h2a : fl v <;> simp_all
          rw [← heq, mg_sren, gt_sren]; exact h1
      · by_cases hfl : fl u = fl v
        · have heq : (1 + if fl u != fl v then 1 else 0) % 2 = 1 := by simp [hfl]
          rw [← heq, mg_sren, gt_sren]; exact h1
        · have heq : (0 + if fl u != fl v then 1 else 0) % 2 = 1 := by
            cases h1a : fl u <;> cases h2a : fl v <;> simp_all
          rw [← heq, mg_sren, gt_sren]; exact h0

theorem mg_unused_v (u v s : ℕ) (F : List (List ℕ))
    (hv : ∀ C ∈ F, ∀ l ∈ C, l / 2 ≠ v) : mg u v s F = F := by
  unfold mg
  conv_rhs => rw [← List.map_id F]
  apply List.map_congr_left
  intro C hC
  conv_rhs => rw [← List.map_id C]
  apply List.map_congr_left
  intro l hl
  simp [hv C hC l hl]

theorem mg_unused_u (u v : ℕ) (F : List (List ℕ))
    (hu : ∀ C ∈ F, ∀ l ∈ C, l / 2 ≠ u) :
    mg u v 0 F = sren (Equiv.swap u v) (fun _ => false) F := by
  unfold mg sren
  apply List.map_congr_left
  intro C hC
  apply List.map_congr_left
  intro l hl
  unfold srenLit
  have hlu := hu C hC l hl
  by_cases hlv : l / 2 = v
  · simp only [hlv, ↓reduceIte, Bool.false_eq_true, Equiv.swap_apply_right]
  · simp only [hlv, ↓reduceIte, Bool.false_eq_true, Equiv.swap_apply_of_ne_of_ne hlu hlv]; omega

theorem mg_swap_pair (u v s : ℕ) (huv : u ≠ v) (F : List (List ℕ)) :
    mg v u s F = sren (Equiv.swap u v) (fun w => decide (w = u && s % 2 == 1)) (mg u v s F) := by
  unfold mg sren
  simp only [List.map_map]
  apply List.map_congr_left
  intro C _
  simp only [Function.comp_apply, List.map_map]
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_apply]
  unfold srenLit
  by_cases hlu : l / 2 = u
  · have hvu : ¬ u = v := huv
    simp only [hlu, hvu, ↓reduceIte, Equiv.swap_apply_left]
    by_cases hs : s % 2 = 1
    · simp [hs]; omega
    · have hs0 : s % 2 = 0 := by omega
      simp [hs0]; omega
  · by_cases hlv : l / 2 = v
    · have hvu : ¬ v = u := huv.symm
      simp only [hlv, hvu, ↓reduceIte]
      have hdiv : (2 * u + (l % 2 + s) % 2) / 2 = u := by omega
      have hmod : (2 * u + (l % 2 + s) % 2) % 2 = (l % 2 + s) % 2 := by omega
      rw [hdiv, hmod, Equiv.swap_apply_left]
      by_cases hs : s % 2 = 1
      · simp [hs]; omega
      · have hs0 : s % 2 = 0 := by omega
        simp [hs0]; omega
    · simp only [hlu, hlv, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hlu hlv]
      simp; omega

-- Fast O(|F|) bitmask helpers for ultra-fast kernel decide
def naeClauseB (C : List ℕ) (mask : ℕ) : Bool :=
  (C.any (fun l => (mask.testBit (l / 2) != (l % 2 == 1)) == true)) &&
  (C.any (fun l => (mask.testBit (l / 2) != (l % 2 == 1)) == false))

theorem naeClauseB_sound (F : List (List ℕ)) (c mask : ℕ)
    (h : naeClauseB (F.getD c []) mask = true) : naeL F (fun v => mask.testBit v) c := by
  simp only [naeClauseB, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨l1, hl1, hv1⟩, ⟨l2, hl2, hv2⟩⟩ := h
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hl1
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hl2
  refine ⟨p, hp, q, hq, ?_⟩
  simp only [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq, hv1, hv2]
  decide

def toMask (k : ℕ) (A : ℕ → Bool) : ℕ :=
  (List.range k).foldl (fun acc v => if A v then acc ||| (1 <<< v) else acc) 0

theorem testBit_one_shift (a b : ℕ) : ((1 : ℕ) <<< a).testBit b = decide (a = b) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a = b
  · subst h; simp
  · by_cases hle : a ≤ b
    · have hpos : 0 < b - a := by omega
      cases hm : b - a with
      | zero => omega
      | succ k => simp [h, Nat.testBit_succ]
    · simp [h, hle]

theorem toMask_lt (k : ℕ) (A : ℕ → Bool) : toMask k A < 2 ^ k := by
  unfold toMask
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hpow : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    split_ifs
    · apply Nat.or_lt_two_pow
      · exact Nat.lt_trans ih hpow
      · rw [Nat.shiftLeft_eq, one_mul]; exact hpow
    · exact Nat.lt_trans ih hpow

theorem testBit_toMask (k : ℕ) (A : ℕ → Bool) (v : ℕ) (hv : v < k) :
    (toMask k A).testBit v = A v := by
  unfold toMask
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hvk : v < k
    · split_ifs
      · rw [Nat.testBit_or, ih v hvk, testBit_one_shift, decide_eq_false (by omega), Bool.or_false]
      · exact ih v hvk
    · have heq : v = k := by omega
      rw [heq]
      have hlt := toMask_lt k A
      have hzero : ((List.range k).foldl (fun acc v => if A v then acc ||| (1 <<< v) else acc) 0).testBit k = false :=
        Nat.testBit_lt_two_pow hlt
      split_ifs with hA
      · rw [Nat.testBit_or, hzero, testBit_one_shift, decide_eq_true rfl, Bool.false_or, hA]
      · rw [hzero]; cases hAk : A k <;> simp_all

theorem naeClauseB_of_naeL (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ)
    (hvar : ∀ l ∈ F.getD c [], l / 2 < 10) (h : naeL F A c) :
    naeClauseB (F.getD c []) (toMask 10 A) = true := by
  obtain ⟨p, hp, q, hq, hne⟩ := h
  simp only [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq] at hne
  have hpv : (F.getD c [])[p] / 2 < 10 := hvar _ (List.getElem_mem hp)
  have hqv : (F.getD c [])[q] / 2 < 10 := hvar _ (List.getElem_mem hq)
  rw [← testBit_toMask 10 A _ hpv, ← testBit_toMask 10 A _ hqv] at hne
  simp only [naeClauseB, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
  cases hbp : ((toMask 10 A).testBit ((F.getD c [])[p] / 2) != ((F.getD c [])[p] % 2 == 1))
  · cases hbq : ((toMask 10 A).testBit ((F.getD c [])[q] / 2) != ((F.getD c [])[q] % 2 == 1))
    · rw [hbp, hbq] at hne; exact absurd rfl hne
    · exact ⟨⟨_, List.getElem_mem hq, hbq⟩, ⟨_, List.getElem_mem hp, hbp⟩⟩
  · cases hbq : ((toMask 10 A).testBit ((F.getD c [])[q] / 2) != ((F.getD c [])[q] % 2 == 1))
    · exact ⟨⟨_, List.getElem_mem hp, hbp⟩, ⟨_, List.getElem_mem hq, hbq⟩⟩
    · rw [hbp, hbq] at hne; exact absurd rfl hne

-- Direct O(|F|) walk checkers (NO F.getD inside loops, NO List.range inside loops!)
def allSatWalk (outM A : ℕ) : List (List ℕ) → Bool
  | [] => true
  | C :: cs => (outM % 2 == 1 || naeClauseB C A) && allSatWalk (outM / 2) A cs

theorem allSatWalk_sound : ∀ (F : List (List ℕ)) (outM A c : ℕ),
    allSatWalk outM A F = true → c < F.length →
    outM.testBit c = true ∨ naeClauseB (F.getD c []) A = true
  | [], _, _, _, _, hc => by simp at hc
  | C :: cs, outM, A, 0, h, _ => by
    simp only [allSatWalk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h.1 with ho | hs
    · left; rw [Nat.testBit_zero]; simp [ho]
    · right; exact hs
  | C :: cs, outM, A, c + 1, h, hc => by
    simp only [allSatWalk, Bool.and_eq_true] at h
    have ih := allSatWalk_sound cs (outM / 2) A c h.2 (by simp at hc; omega)
    rcases ih with ho | hs
    · left; rw [Nat.testBit_succ]; exact ho
    · right; simpa using hs

def popBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => m % 2 + popBits k (m / 2)

theorem popBits_eq_card : ∀ (k m : ℕ),
    popBits k m = ((Finset.range k).filter (fun i => m.testBit i = true)).card
  | 0, _ => by simp [popBits]
  | k + 1, m => by
    unfold popBits
    rw [popBits_eq_card k (m / 2)]
    have hsplit : (Finset.range (k + 1)).filter (fun i => m.testBit i = true) =
        (if m.testBit 0 = true then {0} else ∅) ∪
        ((Finset.range k).filter (fun i => (m / 2).testBit i = true)).image Nat.succ := by
      ext x
      cases x with
      | zero =>
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image,
          Nat.succ_ne_zero, and_false, exists_false, or_false]
        split_ifs with h0 <;> simp [h0]
      | succ y =>
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image,
          Nat.succ_inj, exists_eq_right, Nat.testBit_succ]
        split_ifs with h0
        · simp
        · simp
    rw [hsplit]
    have hdisj : Disjoint (if m.testBit 0 = true then ({0} : Finset ℕ) else ∅)
        (((Finset.range k).filter (fun i => (m / 2).testBit i = true)).image Nat.succ) := by
      rw [Finset.disjoint_left]
      intro x hx
      split_ifs at hx
      · simp only [Finset.mem_singleton] at hx; subst hx; simp
      · simp at hx
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Nat.succ_injective]
    rw [Nat.testBit_zero]
    rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h | h <;> simp [h]

def subBits : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, a, b => (!(a % 2 == 1) || (b % 2 == 1)) && subBits k (a / 2) (b / 2)

theorem subBits_sound : ∀ (k a b i : ℕ), subBits k a b = true → i < k →
    a.testBit i = true → b.testBit i = true
  | 0, _, _, _, _, hi, _ => by omega
  | k + 1, a, b, 0, h, _, ha => by
    simp only [subBits, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
      beq_iff_eq] at h
    rw [Nat.testBit_zero] at ha ⊢
    have ha1 : a % 2 = 1 := by simpa using ha
    rcases h.1 with hne | hb1
    · exact absurd ha1 hne
    · simp [hb1]
  | k + 1, a, b, i + 1, h, hi, ha => by
    simp only [subBits, Bool.and_eq_true] at h
    rw [Nat.testBit_succ] at ha ⊢
    exact subBits_sound k (a / 2) (b / 2) i h.2 (by omega) ha

def clauseVarMask (C : List ℕ) : ℕ :=
  C.foldl (fun acc l => acc ||| (1 <<< (l / 2))) 0

theorem testBit_clauseVarMask_aux (C : List ℕ) (acc v : ℕ) :
    (C.foldl (fun a l => a ||| (1 <<< (l / 2))) acc).testBit v = true ↔
    acc.testBit v = true ∨ ∃ l ∈ C, l / 2 = v := by
  induction C generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, testBit_one_shift,
      decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨l, hl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, Or.inl rfl, h⟩
      · exact Or.inr ⟨l, Or.inr hl, rfl⟩
    · rintro (h | ⟨l, rfl | hl, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨l, hl, rfl⟩

theorem testBit_clauseVarMask (C : List ℕ) (v : ℕ) :
    (clauseVarMask C).testBit v = true ↔ ∃ l ∈ C, l / 2 = v := by
  unfold clauseVarMask; rw [testBit_clauseVarMask_aux]; simp

def varsMaskWalk (ym : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | C :: cs => (if ym % 2 == 1 then clauseVarMask C else 0) ||| varsMaskWalk (ym / 2) cs

theorem varsMaskWalk_sound : ∀ (F : List (List ℕ)) (ym c v : ℕ),
    c < F.length → ym.testBit c = true → (∃ l ∈ F.getD c [], l / 2 = v) →
    (varsMaskWalk ym F).testBit v = true
  | [], _, _, _, hc, _, _ => by simp at hc
  | C :: cs, ym, 0, v, _, hym, hl => by
    unfold varsMaskWalk
    rw [Nat.testBit_or, Bool.or_eq_true]
    left
    rw [Nat.testBit_zero] at hym
    have h1 : (ym % 2 == 1) = true := by simpa using hym
    simp only [h1, ↓reduceIte, testBit_clauseVarMask]
    exact hl
  | C :: cs, ym, c + 1, v, hc, hym, hl => by
    unfold varsMaskWalk
    rw [Nat.testBit_or, Bool.or_eq_true]
    right
    rw [Nat.testBit_succ] at hym
    exact varsMaskWalk_sound cs (ym / 2) c v (by simp at hc; omega) hym (by simpa using hl)

-- Pre-order refutation tree checker for ¬z0(F)
def evalTree (F : List (List ℕ)) : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => none
  | fuel + 1, inM, outM, code :: rest =>
    let tag := code % 3
    let val := code / 3
    if tag == 0 then
      if allSatWalk outM val F then some rest else none
    else if tag == 1 then
      if subBits 11 val inM && decide (popBits 10 (varsMaskWalk val F) < popBits 11 val) then some rest else none
    else
      if val < 11 then
        match evalTree F fuel (inM ||| (1 <<< val)) outM rest with
        | none => none
        | some rest2 => evalTree F fuel inM (outM ||| (1 <<< val)) rest2
      else none

theorem evalTree_sound (F : List (List ℕ)) (hFlen : F.length = 11)
    (hFvar : ∀ C ∈ F, ∀ l ∈ C, l / 2 < 10)
    (X : Finset ℕ) (hXsub : X ⊆ Finset.range 11)
    (hXunsat : ¬ ∃ A : ℕ → Bool, ∀ c ∈ X, naeL F A c)
    (hXhall : ∀ Y : Finset ℕ, Y ⊆ X → Y.card ≤ (varsL F Y).card) :
    ∀ (fuel inM outM : ℕ) (codes rest : List ℕ),
      (∀ c < 11, inM.testBit c = true → c ∈ X) →
      (∀ c < 11, outM.testBit c = true → c ∉ X) →
      evalTree F fuel inM outM codes = some rest → False
  | 0, _, _, _, _, _, _, h => by simp [evalTree] at h
  | _ + 1, _, _, [], _, _, _, h => by simp [evalTree] at h
  | fuel + 1, inM, outM, code :: rest, res, hin, hout, h => by
    simp only [evalTree] at h
    by_cases ht0 : (code % 3 == 0) = true
    · simp only [ht0, ↓reduceIte] at h
      split_ifs at h with hsat
      apply hXunsat
      refine ⟨fun v => (code / 3).testBit v, fun c hc => ?_⟩
      have hc11 : c < 11 := Finset.mem_range.mp (hXsub hc)
      rcases allSatWalk_sound F outM (code / 3) c hsat (by omega) with ho | hok
      · exact absurd hc (hout c hc11 ho)
      · exact naeClauseB_sound F c (code / 3) hok
    · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases ht1 : (code % 3 == 1) = true
      · simp only [ht1, ↓reduceIte] at h
        split_ifs at h with hhall
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hhall
        obtain ⟨hsub, hcard⟩ := hhall
        let Y : Finset ℕ := (Finset.range 11).filter (fun c => (code / 3).testBit c = true)
        have hYX : Y ⊆ X := by
          intro c hc
          simp only [Y, Finset.mem_filter, Finset.mem_range] at hc
          exact hin c hc.1 (subBits_sound 11 (code / 3) inM c hsub hc.1 hc.2)
        have hvars_sub : varsL F Y ⊆ (Finset.range 10).filter (fun v => (varsMaskWalk (code / 3) F).testBit v = true) := by
          intro v hv
          unfold varsL at hv
          simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hv
          obtain ⟨c, hcY, p, hp, rfl⟩ := hv
          simp only [Y, Finset.mem_filter, Finset.mem_range] at hcY
          have hcF : c < F.length := by omega
          have hCmem : F.getD c [] ∈ F := by
            rw [List.getD_eq_getElem _ _ hcF]; exact List.getElem_mem hcF
          have hlmem : (F.getD c []).getD p 0 ∈ F.getD c [] := by
            rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem hp
          simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨hFvar _ hCmem _ hlmem, ?_⟩
          exact varsMaskWalk_sound F (code / 3) c _ hcF hcY.2 ⟨_, hlmem, rfl⟩
        have hle1 : Y.card ≤ (varsL F Y).card := hXhall Y hYX
        have hle2 : (varsL F Y).card ≤ ((Finset.range 10).filter (fun v => (varsMaskWalk (code / 3) F).testBit v = true)).card :=
          Finset.card_le_card hvars_sub
        rw [popBits_eq_card, popBits_eq_card] at hcard
        have hYeq : Y.card = ((Finset.range 11).filter (fun c => (code / 3).testBit c = true)).card := rfl
        omega
      · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at h
        split_ifs at h with hlt
        cases hm : evalTree F fuel (inM ||| (1 <<< (code / 3))) outM rest with
        | none => rw [hm] at h; cases h
        | some rest2 =>
          rw [hm] at h
          by_cases hcX : code / 3 ∈ X
          · apply evalTree_sound F hFlen hFvar X hXsub hXunsat hXhall fuel (inM ||| (1 <<< (code / 3))) outM rest rest2 ?_ hout hm
            intro c hc11 htb
            rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shift, decide_eq_true_eq] at htb
            rcases htb with h1 | h2
            · exact hin c hc11 h1
            · subst h2; exact hcX
          · apply evalTree_sound F hFlen hFvar X hXsub hXunsat hXhall fuel inM (outM ||| (1 <<< (code / 3))) rest2 res hin ?_ h
            intro c hc11 htb
            rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shift, decide_eq_true_eq] at htb
            rcases htb with h1 | h2
            · exact hout c hc11 h1
            · subst h2; exact hcX

theorem not_z0_of_tree (F : List (List ℕ)) (hFlen : F.length = 11)
    (hFvar : ∀ C ∈ F, ∀ l ∈ C, l / 2 < 10) (codes : List ℕ)
    (h : (evalTree F 40 0 0 codes).isSome = true) : ¬ z0 F := by
  rintro ⟨X, hXsub, hXunsat, hXhall⟩
  rw [hFlen] at hXsub
  cases he : evalTree F 40 0 0 codes with
  | none => rw [he] at h; cases h
  | some rest =>
    exact evalTree_sound F hFlen hFvar X hXsub hXunsat hXhall 40 0 0 codes rest
      (fun _ _ ht => by simp at ht) (fun _ _ ht => by simp at ht) he

theorem mg_length (u v s : ℕ) (F : List (List ℕ)) : (mg u v s F).length = F.length := by
  simp [mg]

theorem mg_vars_lt10 (u v s : ℕ) (hu : u < 10) (F : List (List ℕ))
    (hF : ∀ C ∈ F, ∀ l ∈ C, l / 2 < 10) :
    ∀ C ∈ mg u v s F, ∀ l ∈ C, l / 2 < 10 := by
  intro C hC l hl
  unfold mg at hC
  obtain ⟨C0, hC0, rfl⟩ := List.mem_map.mp hC
  obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
  split_ifs
  · omega
  · exact hF C0 hC0 l0 hl0

theorem mg_no_v (u v s : ℕ) (huv : u ≠ v) (F : List (List ℕ)) :
    ∀ C ∈ mg u v s F, ∀ l ∈ C, l / 2 ≠ v := by
  intro C hC l hl
  unfold mg at hC
  obtain ⟨C0, _, rfl⟩ := List.mem_map.mp hC
  obtain ⟨l0, _, rfl⟩ := List.mem_map.mp hl
  split_ifs with h
  · omega
  · exact h

def checkL2Entry (F1 : List (List ℕ)) (e : ℕ × ℕ × ℕ × List ℕ) : Bool :=
  (evalTree (mg e.1 e.2.1 e.2.2.1 F1) 40 0 0 e.2.2.2).isSome

def checkL1Entry (e : ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List ℕ)) : Bool :=
  let u := e.1
  let v := e.2.1
  let s1 := e.2.2.1
  let tr1 := e.2.2.2.1
  let subs := e.2.2.2.2
  let F1 := mg u v s1 Cl
  decide (u < v ∧ v < 10 ∧ (s1 = 0 ∨ s1 = 1)) &&
  (evalTree F1 40 0 0 tr1).isSome &&
  subs.all (fun se => decide (se.1 < se.2.1 ∧ se.2.1 < 10 ∧ se.1 ≠ v ∧ se.2.1 ≠ v ∧ (se.2.2.1 = 0 ∨ se.2.2.1 = 1)) && checkL2Entry F1 se) &&
  (List.range 10).all (fun a => (List.range 10).all (fun b =>
    !(decide (a < b ∧ a ≠ v ∧ b ≠ v)) || subs.any (fun se => se.1 == a && se.2.1 == b)))

def checkChunk (ch : List (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List ℕ))) : Bool :=
  ch.all checkL1Entry

def rootTree : List ℕ := [2,20,26,23,11,5,14,32,8,17,29,6142,786,417,411,372,360,276,216,96,27,24,0]

def minlWits : List ℕ := [0,92,137,72,120,139,8,32,9,262,124]

def cert0 : List (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List ℕ)) :=
  [
    (0,1,0,[2,20,26,23,11,5,14,32,17,8,4606,744,411,372,360,276,216,96,27,24,0],[(0,2,0,[2,20,26,23,11,14,5,32,8,4510,744,531,459,360,216,96,27,24,0]),(0,3,1,[20,2,23,11,5,14,32,17,8,3838,720,483,348,336,252,192,99,3,0]),(0,4,0,[2,20,23,26,11,5,17,32,8,4558,1188,495,483,423,216,123,96,24,0]),(0,5,0,[2,23,20,26,11,5,17,14,32,4594,447,399,387,276,216,27,24,3,0]),(0,6,0,[2,20,26,23,17,14,5,32,8,4582,1188,543,471,423,411,96,27,24,0]),(0,7,0,[2,20,17,14,5,23,32,11,29,5362,867,216,159,96,87,39,27,24,0]),(0,8,0,[2,29,20,23,11,26,5,14,32,6034,372,360,276,231,216,96,24,15,0]),(0,9,0,[2,20,23,11,5,8,14,32,17,3838,723,372,360,339,276,216,96,24,0]),(2,3,0,[2,20,26,23,11,5,32,14,17,4594,483,399,348,252,204,96,15,12,0]),(2,4,0,[2,20,26,23,11,5,32,17,29,6082,1251,411,324,228,216,96,27,24,0]),(2,5,0,[2,23,20,26,11,32,14,17,29,6124,1215,411,399,276,216,27,24,12,0]),(2,6,0,[2,20,26,11,5,23,32,17,14,4594,423,411,180,96,84,36,27,24,0]),(2,7,0,[2,20,26,14,5,23,32,11,8,4510,804,216,159,96,87,39,27,24,0]),(2,8,0,[2,17,29,20,26,23,11,14,8,3064,420,360,216,96,27,24,15,12,0]),(2,9,0,[2,20,26,23,5,32,11,29,14,6034,360,228,216,156,108,96,27,24,0]),(3,4,0,[2,23,26,5,14,32,17,8,4390,696,483,324,312,228,123,96,0]),(3,5,0,[2,20,26,11,14,32,17,8,29,5752,783,648,411,276,264,216,27,24,0]),(3,6,0,[2,11,26,5,23,14,32,17,8,4414,552,411,180,168,96,84,27,24,0]),(3,7,0,[2,17,14,5,23,32,8,29,20,5350,975,783,360,183,96,87,39,27,0]),(3,8,0,[2,32,17,23,26,8,14,5,4390,651,495,420,231,96,36,24,0]),(3,9,1,[2,20,26,5,14,32,11,8,17,4222,411,339,216,156,144,96,27,24,0]),(4,5,0,[2,20,26,23,11,14,32,17,8,4600,648,411,276,264,216,51,27,24,0]),(4,6,0,[2,20,26,5,23,14,32,17,8,4582,552,411,180,168,96,84,27,24,0]),(4,7,0,[2,20,26,5,23,17,32,11,8,4558,360,216,159,147,96,87,27,24,0]),(4,8,0,[2,20,26,23,11,17,14,29,5,3058,651,531,423,411,216,96,27,24,0]),(4,9,0,[2,20,26,23,14,32,11,29,8,6040,339,276,216,156,144,96,27,24,0]),(5,6,0,[2,20,26,23,11,14,32,17,5,4594,471,411,180,168,120,99,27,24,0]),(5,7,0,[2,20,26,17,14,32,11,5,8,4222,360,276,216,159,111,99,27,24,0]),(5,8,0,[2,20,26,23,11,5,17,14,29,3058,483,423,411,276,216,96,27,24,0]),(5,9,0,[2,20,26,5,14,32,11,8,17,4222,411,339,216,156,144,96,27,24,0]),(6,7,0,[2,20,26,23,17,14,5,32,8,4582,360,351,279,231,219,96,27,24,0]),(6,8,0,[2,20,26,23,17,14,5,32,8,4582,11,4594,612,543,471,423,411,96,27,24,0]),(6,9,0,[2,20,26,23,29,8,17,14,5,3046,471,423,411,339,216,96,27,24,0]),(7,8,0,[2,20,26,23,11,5,14,32,8,4510,420,372,360,276,216,96,27,24,0]),(7,9,0,[2,20,26,23,11,5,14,32,17,4594,723,372,360,276,216,96,27,24,0]),(8,9,0,[2,20,26,23,11,5,14,32,17,4594,411,372,360,276,216,96,27,24,0])]),
    (0,2,0,[2,20,26,23,11,14,5,32,8,17,4606,750,744,537,465,360,216,96,27,24,0],[(0,1,0,[2,20,26,23,11,14,5,32,8,4510,744,531,459,360,216,96,27,24,0]),(0,3,1,[20,2,23,11,14,32,8,17,29,5368,777,726,720,537,336,192,99,3,0]),(0,4,0,[2,20,23,11,5,32,8,29,17,5326,26,5998,486,1257,1251,489,417,216,96,24,0]),(0,5,0,[2,23,20,26,11,14,32,8,29,6040,1209,1203,441,393,216,27,24,3,0]),(0,6,1,[2,11,26,23,14,5,32,8,17,4414,558,552,537,465,168,99,27,24,3]),(0,7,0,[2,20,14,5,23,32,11,8,29,5278,921,915,216,153,96,81,33,24,0]),(0,8,0,[2,17,29,20,23,11,26,14,8,3064,531,360,225,216,96,24,9,3,0]),(0,9,0,[2,20,26,23,5,11,14,32,4498,729,360,216,99,96,27,24,0]),(1,3,0,[2,20,26,23,11,14,5,32,17,4594,726,537,441,342,198,96,9,6,0]),(1,4,0,[2,20,26,23,11,14,5,32,17,4594,702,489,417,318,216,96,27,24,0]),(1,5,0,[2,23,20,26,11,14,32,17,29,6124,1209,654,441,270,216,27,24,6,0]),(1,6,0,[2,20,26,11,23,14,5,32,17,4594,558,537,465,174,96,30,27,24,0]),(1,7,0,[2,20,26,14,5,23,32,11,17,4594,366,216,153,96,81,33,27,24,0]),(1,8,0,[2,29,20,26,23,11,14,5,8,2974,744,654,360,216,96,27,24,9,0]),(1,9,0,[2,20,26,23,11,8,14,32,17,4600,750,729,360,222,216,96,27,24,0]),(3,4,0,[2,23,14,5,32,8,17,29,20,5350,969,777,702,696,513,417,312,96,0]),(3,5,0,[2,20,26,11,14,32,8,17,29,5752,777,654,648,465,264,216,27,24,0]),(3,6,0,[2,11,26,23,14,5,32,8,17,4414,558,552,537,465,168,96,27,24,0]),(3,7,0,[2,14,5,23,32,8,17,29,20,5350,969,777,366,360,177,96,81,33,0]),(3,8,1,[32,17,29,20,26,23,11,14,5,6127,465,360,216,96,27,24,9,3,0]),(3,9,0,[2,20,26,23,29,8,14,32,17,6112,750,537,489,222,216,96,27,24,0]),(4,5,0,[2,20,26,11,14,32,8,17,29,5752,777,654,648,441,264,216,27,24,0]),(4,6,0,[2,20,26,23,14,5,32,8,17,4582,558,552,537,465,168,96,27,24,0]),(4,7,0,[2,20,26,5,23,32,11,8,17,4558,366,360,216,153,96,81,27,24,0]),(4,8,0,[2,20,26,23,11,14,8,29,5,2974,654,537,531,417,216,96,27,24,0]),(4,9,0,[2,20,26,23,14,11,32,29,17,6124,750,744,729,216,144,96,27,24,0]),(5,6,0,[2,20,26,23,11,14,5,32,4498,537,465,168,120,99,27,24,0]),(5,7,0,[2,20,26,14,32,11,8,17,29,5752,777,366,360,216,153,105,27,24,0]),(5,8,0,[2,20,26,23,11,14,5,8,29,2974,537,531,465,417,216,96,27,24,0]),(5,9,0,[2,20,26,5,14,11,32,29,17,5746,750,744,729,216,144,96,27,24,0]),(6,7,0,[2,20,26,23,14,5,32,8,17,4582,366,360,345,273,225,96,27,24,0]),(6,8,1,[32,17,29,23,2,11,26,14,8,5944,531,360,219,216,120,96,9,3,0]),(6,9,0,[2,20,26,23,29,8,14,5,32,6022,537,465,417,222,216,96,27,24,0]),(7,8,0,[2,20,26,23,11,14,8,29,5,2974,654,537,531,360,216,96,27,24,0]),(7,9,0,[2,20,26,23,11,14,32,29,17,6124,750,744,729,360,216,96,27,24,0]),(8,9,0,[2,20,26,23,11,14,5,32,4498,537,465,360,216,96,27,24,0])]),
    (0,3,1,[20,2,23,11,5,14,32,8,17,29,5374,786,489,483,348,336,252,192,99,3,0],[(0,1,0,[20,2,23,11,5,14,32,17,8,3838,720,483,348,336,252,192,99,3,0]),(0,2,0,[20,2,23,11,14,32,8,17,29,5368,777,726,720,537,336,192,99,3,0]),(0,4,0,[20,23,11,8,17,32,5,29,2,5326,864,786,771,501,489,483,192,99,0]),(0,5,0,[20,23,11,5,8,17,14,32,29,5371,786,453,405,393,387,252,192,3,0]),(0,6,1,[11,2,5,23,14,32,8,17,29,5182,789,489,483,156,144,99,60,3,0]),(0,7,0,[20,8,17,14,32,11,5,29,2,4990,864,786,252,192,165,117,105,99,0]),(0,8,0,[20,32,17,29,5,23,11,14,8,5371,483,336,192,99,51,21,15,3,0]),(0,9,0,[20,2,5,11,14,29,8,32,17,4990,726,348,345,339,336,147,99,3,0]),(1,2,0,[20,2,23,11,5,14,32,8,29,5278,774,483,342,336,246,192,99,3,0]),(1,4,0,[20,2,23,11,5,14,32,8,17,3838,489,483,306,294,210,192,99,3,0]),(1,5,0,[20,2,23,11,14,5,32,17,29,5362,1161,393,258,252,246,192,9,3,0]),(1,6,0,[20,2,11,5,23,14,32,8,17,3838,489,483,162,150,99,66,6,3,0]),(1,7,0,[20,2,23,17,14,32,11,5,29,5362,786,252,192,165,117,105,99,3,0]),(1,8,0,[20,2,29,23,11,5,14,32,8,5278,483,348,336,252,192,99,18,3,0]),(1,9,0,[20,2,23,11,8,5,14,32,17,3838,726,348,336,252,198,192,99,3,0]),(2,4,0,[20,2,23,11,5,32,8,17,29,5326,1257,489,483,300,204,192,99,3,0]),(2,5,0,[20,2,23,11,32,14,5,8,29,5278,1221,1215,819,405,252,192,15,3,0]),(2,6,0,[20,2,11,5,23,32,8,17,14,3838,501,489,483,156,99,60,12,3,0]),(2,7,0,[20,2,23,14,32,11,5,8,29,5278,786,780,258,192,165,117,99,3,0]),(2,8,0,[20,2,17,29,23,11,5,14,8,2302,396,336,258,192,99,18,12,3,0]),(2,9,0,[20,2,23,5,11,29,8,14,17,2302,489,336,210,204,192,111,99,3,0]),(4,5,0,[20,2,23,11,14,32,8,17,29,5368,786,441,435,252,240,192,51,3,0]),(4,6,0,[20,2,5,23,14,32,8,17,29,5350,786,489,483,156,144,99,60,3,0]),(4,7,0,[20,2,23,8,17,32,11,5,29,5326,786,258,192,165,153,147,99,3,0]),(4,8,0,[20,2,5,23,11,8,17,14,29,2302,537,501,489,483,192,99,51,3,0]),(4,9,0,[20,2,23,11,29,8,17,14,32,5368,738,501,489,258,252,147,99,3,0]),(5,6,0,[20,2,11,23,14,32,8,17,29,5368,786,489,483,156,144,99,96,3,0]),(5,7,0,[20,2,8,17,14,32,11,5,29,4990,786,252,192,165,117,105,99,3,0]),(5,8,1,[32,17,29,5,20,23,11,14,8,5371,396,336,210,99,96,51,18,12,0]),(5,9,1,[20,2,23,29,8,11,14,32,17,5368,489,348,336,288,198,192,99,3,0]),(6,7,0,[20,2,23,11,5,8,17,14,32,3838,354,309,297,291,258,210,99,3,0]),(6,8,0,[20,2,23,11,5,8,17,14,32,3838,549,501,489,483,258,210,99,3,0]),(6,9,0,[20,2,23,29,8,17,14,32,5,5350,690,549,501,489,198,192,99,3,0]),(7,8,0,[20,2,23,11,5,14,32,8,29,5278,402,396,348,336,252,192,99,3,0]),(7,9,0,[20,2,23,11,5,14,32,29,17,5362,726,720,348,336,252,192,99,3,0]),(8,9,0,[20,2,23,11,5,14,32,8,17,3838,489,483,348,336,252,192,99,3,0])])
  ]
def cert1 : List (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List ℕ)) :=
  [
    (0,4,0,[2,20,23,26,11,5,8,17,32,29,6094,786,501,489,483,429,216,123,96,24,0],[(0,1,0,[2,20,23,26,11,5,17,32,8,4558,1188,495,483,423,216,123,96,24,0]),(0,2,0,[2,20,23,11,5,32,8,29,17,5326,26,5998,486,1257,1251,489,417,216,96,24,0]),(0,3,0,[2,23,26,5,8,17,32,29,11,5902,978,786,501,489,483,405,99,96,0]),(0,5,0,[2,23,20,26,11,8,17,32,29,6088,786,405,393,387,216,27,24,3,0]),(0,6,0,[2,20,23,26,5,8,17,32,29,6070,786,501,489,483,429,123,96,24,0]),(0,7,0,[2,20,5,23,8,17,32,11,29,5326,786,216,117,105,99,96,45,24,0]),(0,8,0,[2,5,20,23,11,8,29,26,2926,498,489,483,216,96,24,3,0]),(0,9,0,[2,20,23,11,29,8,26,17,32,6088,693,681,498,297,291,99,96,24,0]),(1,2,0,[2,20,23,26,11,5,8,32,29,5998,774,489,483,417,216,123,96,24,0]),(1,3,0,[2,20,23,26,11,5,8,17,32,4558,501,489,483,405,198,105,96,6,0]),(1,5,0,[2,23,20,26,11,17,32,5,29,6082,1161,771,405,393,216,33,24,6,0]),(1,6,0,[2,20,11,23,26,5,8,17,32,4558,501,489,483,429,123,96,30,24,0]),(1,7,0,[2,20,5,23,17,26,32,11,29,6082,810,216,117,114,105,96,45,24,0]),(1,8,0,[2,29,20,23,26,11,8,5,2926,609,483,210,123,96,24,18,0]),(1,9,0,[2,20,23,26,11,8,17,32,5,4558,714,693,681,222,216,123,96,24,0]),(2,3,0,[2,20,23,11,5,8,17,32,29,5326,786,501,489,483,405,204,96,12,0]),(2,5,0,[2,23,20,11,26,32,5,8,29,5998,1173,1167,771,405,402,216,24,12,0]),(2,6,0,[2,20,11,23,26,5,8,17,32,4558,501,489,483,429,123,96,36,24,0]),(2,7,0,[2,20,5,23,26,32,11,8,29,5998,810,804,216,117,114,96,45,24,0]),(2,8,0,[2,17,29,20,23,26,11,8,5,3022,621,420,210,123,96,24,18,12,0]),(2,9,0,[2,20,23,5,26,11,29,8,17,3022,489,234,228,216,123,108,96,24,0]),(3,5,0,[2,20,26,11,8,17,32,5,29,5710,786,771,429,417,411,216,27,24,0]),(3,6,0,[2,11,23,26,5,8,17,32,29,5902,786,501,489,483,429,123,96,24,0]),(3,7,0,[2,20,5,23,8,17,32,11,29,5326,786,234,141,129,123,96,45,42,0]),(3,8,0,[2,32,17,29,23,11,8,26,5,5902,609,498,420,234,96,42,36,24,0]),(3,9,0,[2,20,23,29,8,17,26,32,11,6088,507,501,498,489,222,216,96,24,0]),(5,6,0,[2,20,23,11,26,5,8,17,32,4558,501,489,483,429,123,120,99,24,0]),(5,7,0,[2,20,8,17,26,32,11,5,29,5710,786,771,216,117,114,105,99,24,0]),(5,8,1,[32,5,17,29,23,20,26,11,8,6091,420,210,123,120,96,18,12,3,0]),(5,9,1,[2,20,23,26,29,8,11,17,32,6088,501,489,312,222,216,123,96,24,0]),(6,7,0,[2,20,23,26,11,5,8,17,32,4558,309,297,291,237,234,123,96,24,0]),(6,8,0,[2,20,23,26,11,5,8,17,32,4558,501,489,483,429,210,123,96,24,0]),(6,9,0,[2,20,23,26,29,8,5,17,32,6070,501,489,429,222,216,123,96,24,0]),(7,8,0,[2,20,23,26,11,8,29,5,2926,609,426,420,216,123,96,24,0]),(7,9,0,[2,20,23,26,11,29,17,32,5,6082,714,693,681,675,216,123,96,24,0]),(8,9,0,[2,20,23,26,11,5,8,17,32,4558,501,489,483,429,216,123,96,24,0])]),
    (0,5,0,[2,23,20,26,11,5,8,17,14,32,4606,453,405,393,387,276,216,27,24,3,0],[(0,1,0,[2,23,20,26,11,5,17,14,32,4594,447,399,387,276,216,27,24,3,0]),(0,2,0,[2,23,20,26,11,14,32,8,29,6040,1209,1203,441,393,216,27,24,3,0]),(0,3,0,[2,26,8,17,14,32,29,11,5,5566,1026,978,786,453,405,393,387,3,0]),(0,4,0,[2,23,20,26,11,8,17,32,29,6088,786,405,393,387,216,27,24,3,0]),(0,6,0,[2,23,20,26,8,17,14,32,29,6112,786,453,405,393,387,27,24,3,0]),(0,7,0,[2,8,17,14,20,32,11,5,29,4990,777,276,216,69,24,21,9,3,0]),(0,8,1,[32,23,17,29,26,11,5,8,14,5947,405,387,258,210,27,18,12,3,0]),(0,9,1,[2,23,20,26,29,8,17,14,32,6112,453,405,393,222,216,27,24,3,0]),(1,2,0,[2,23,20,26,11,5,8,14,32,4510,441,393,387,270,216,27,24,3,0]),(1,3,0,[2,23,20,26,11,5,8,17,14,1534,405,393,387,258,198,9,6,3,0]),(1,4,0,[2,23,20,26,11,5,8,17,32,4558,405,393,387,234,216,27,24,3,0]),(1,6,0,[2,23,20,26,11,5,8,17,14,1534,405,393,387,90,30,27,24,3,0]),(1,7,0,[2,23,17,14,20,26,32,11,5,4594,276,216,69,27,24,21,9,3,0]),(1,8,0,[2,23,29,20,26,11,5,8,2926,387,258,210,27,24,18,3,0]),(1,9,0,[2,23,20,26,11,8,5,17,32,4558,645,633,276,222,216,27,24,3,0]),(2,3,0,[2,23,20,26,11,5,8,17,14,1534,405,393,387,252,204,15,12,3,0]),(2,4,0,[2,23,20,26,11,5,8,17,32,4558,405,393,387,228,216,27,24,3,0]),(2,6,0,[2,23,20,26,11,5,8,17,14,1534,405,393,387,84,36,27,24,3,0]),(2,7,0,[2,23,14,20,26,32,11,5,4498,282,216,69,27,24,21,3,0]),(2,8,0,[2,23,17,29,20,26,11,5,8,3022,387,258,210,27,24,18,12,3,0]),(2,9,0,[2,23,5,20,26,11,29,8,17,3022,393,234,228,216,27,24,15,3,0]),(3,4,0,[2,23,26,5,8,17,14,32,4390,429,405,393,387,228,27,3,0]),(3,6,0,[2,23,11,26,5,8,17,14,32,4414,453,405,393,387,84,27,24,3,0]),(3,7,0,[2,23,8,17,20,14,32,11,5,3838,282,234,93,45,42,33,27,3,0]),(3,8,0,[2,23,32,17,29,11,5,8,14,5182,405,387,282,234,42,36,24,3,0]),(3,9,0,[2,23,20,29,8,17,14,5,32,5350,453,411,405,393,222,216,24,3,0]),(4,6,0,[2,23,20,26,5,8,17,14,32,4582,453,405,393,387,84,27,24,3,0]),(4,7,0,[2,23,20,26,8,17,32,11,5,4558,282,216,69,57,51,27,24,3,0]),(4,8,0,[2,23,20,26,11,5,8,17,14,1534,405,393,387,258,216,27,24,3,0]),(4,9,0,[2,23,20,26,11,29,8,17,14,3064,405,393,249,243,51,27,24,3,0]),(6,7,0,[2,23,20,26,8,17,14,11,32,4600,261,234,213,201,195,27,24,3,0]),(6,8,0,[2,23,20,26,11,5,8,17,14,1534,405,393,387,258,210,27,24,3,0]),(6,9,0,[2,23,20,26,29,8,17,14,32,6112,453,405,393,222,216,27,24,3,0]),(7,8,0,[2,23,20,26,11,5,8,29,2926,393,387,276,216,27,24,3,0]),(7,9,0,[2,23,20,26,11,5,29,17,32,6082,645,633,627,276,216,27,24,3,0]),(8,9,0,[2,23,20,26,11,5,8,17,14,1534,405,393,387,276,216,27,24,3,0])]),
    (0,6,0,[2,20,26,23,8,17,14,5,32,29,6118,786,549,477,429,417,411,96,27,24,0],[(0,1,0,[2,20,26,23,17,14,5,32,8,4582,1188,543,471,423,411,96,27,24,0]),(0,2,1,[2,20,26,23,8,17,29,32,5,6070,1233,1185,774,417,411,96,27,24,0]),(0,3,0,[2,26,23,8,17,14,5,32,29,5926,786,549,453,405,393,387,96,3,0]),(0,4,0,[2,20,23,26,5,8,17,32,29,6070,786,501,489,483,429,123,96,24,0]),(0,5,0,[2,23,20,26,8,17,14,32,29,6112,786,453,405,393,387,27,24,3,0]),(0,7,0,[2,20,8,17,14,5,23,32,29,5350,786,165,96,93,45,33,27,24,0]),(0,8,1,[32,2,17,29,26,23,8,14,5,5926,477,429,411,96,27,18,12,3,0]),(0,9,0,[2,20,23,29,8,26,17,32,5,6070,14,6112,501,549,537,498,153,147,96,24,0]),(1,2,0,[2,20,26,23,8,14,5,32,29,6022,774,537,465,417,411,96,27,24,0]),(1,3,0,[2,20,26,23,17,14,5,8,32,4582,549,483,453,405,393,96,9,6,0]),(1,4,1,[2,20,26,23,17,14,8,29,32,6112,1185,786,483,429,417,99,33,30,6]),(1,5,1,[23,2,20,26,8,17,14,5,29,3046,786,477,429,417,387,27,24,6,0]),(1,7,0,[2,20,26,17,14,5,23,32,29,6106,810,165,96,93,45,33,27,24,0]),(1,8,0,[2,29,20,26,23,8,32,14,5,6022,465,429,417,411,96,27,21,18,0]),(1,9,1,[2,20,26,5,23,14,29,32,17,6106,417,156,147,144,102,96,33,24,0]),(2,3,0,[2,20,26,23,14,5,8,17,32,4582,549,489,483,453,405,96,15,12,0]),(2,4,1,[2,20,26,23,14,8,17,29,5,3046,1185,786,489,483,429,99,39,36,12]),(2,5,0,[2,23,20,26,14,8,17,32,5,4582,1233,453,417,411,405,27,24,12,0]),(2,7,0,[2,20,26,14,5,23,32,8,29,6022,810,804,165,96,93,45,27,24,0]),(2,8,0,[2,17,29,20,26,23,8,14,5,3046,477,429,411,96,27,21,18,12,0]),(2,9,1,[2,20,26,5,23,14,29,8,17,3046,537,153,147,144,108,96,39,24,0]),(3,4,0,[2,23,26,5,8,17,14,32,29,5926,786,525,501,489,483,429,123,96,0]),(3,5,1,[23,20,26,8,17,14,32,5,29,6115,810,477,453,405,393,387,27,24,0]),(3,7,0,[2,8,17,20,14,5,23,32,29,5350,786,189,96,93,45,42,33,27,0]),(3,8,0,[2,32,17,29,26,23,8,14,5,5926,465,429,420,96,45,42,36,24,0]),(3,9,0,[2,20,23,8,17,26,14,32,29,6112,555,549,501,498,489,483,96,24,0]),(4,5,0,[2,20,26,23,8,17,14,32,29,6112,786,453,429,417,411,51,27,24,0]),(4,7,0,[2,20,26,5,23,8,17,32,29,6070,786,165,153,147,96,93,27,24,0]),(4,8,1,[32,17,29,20,26,23,2,8,14,6112,429,420,120,96,45,21,18,12,0]),(4,9,0,[2,20,26,23,14,29,8,32,17,6112,417,156,153,147,144,96,27,24,0]),(5,7,1,[8,17,20,14,5,23,26,32,29,6115,810,801,123,96,93,45,42,33,27]),(5,8,1,[32,17,29,20,26,23,8,14,5,6115,465,429,420,96,45,21,18,12,0]),(5,9,0,[2,20,26,5,14,29,8,32,17,5734,417,156,153,147,144,96,27,24,0]),(7,8,0,[2,20,26,23,32,8,29,14,5,6022,465,429,426,420,417,96,27,24,0]),(7,9,1,[2,20,5,14,29,8,32,17,26,5734,498,417,156,153,147,144,96,24,0]),(8,9,0,[2,20,26,23,8,17,14,5,32,4582,549,477,429,417,411,96,27,24,0])])
  ]
def cert2 : List (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List ℕ)) :=
  [
    (0,7,0,[2,20,8,17,14,5,23,32,11,29,5374,786,216,165,96,93,45,33,27,24,0],[(0,1,0,[2,20,17,14,5,23,32,11,29,5362,867,216,159,96,87,39,27,24,0]),(0,2,0,[2,20,14,5,23,32,11,8,29,5278,921,915,216,153,96,81,33,24,0]),(0,3,0,[2,8,17,14,5,23,32,29,11,5182,978,786,165,96,69,21,9,3,0]),(0,4,0,[2,20,5,23,8,17,32,11,29,5326,786,216,117,105,99,96,45,24,0]),(0,5,0,[2,8,17,14,20,32,11,5,29,4990,777,276,216,69,24,21,9,3,0]),(0,6,0,[2,20,8,17,14,5,23,32,29,5350,786,165,96,93,45,33,27,24,0]),(0,8,0,[2,20,23,8,29,11,32,14,5,5278,273,237,225,216,105,99,96,24,0]),(0,9,0,[2,20,23,5,11,29,17,32,14,5362,360,357,345,339,147,99,27,24,0]),(1,2,0,[2,20,8,14,5,23,32,11,29,5278,774,216,153,96,81,33,27,24,0]),(1,3,0,[2,20,17,14,5,23,8,32,11,3838,198,165,99,96,69,21,9,6,0]),(1,4,0,[2,20,8,5,23,17,32,11,14,3838,318,216,117,105,96,45,27,24,0]),(1,5,0,[2,23,17,14,20,8,32,11,5,3838,276,216,69,27,24,21,9,6,0]),(1,6,0,[2,20,8,11,17,14,5,23,32,3838,165,96,90,45,33,30,27,24,0]),(1,8,0,[2,29,20,8,23,11,32,14,5,5278,258,237,225,210,96,27,24,18,0]),(1,9,0,[2,20,8,23,11,5,17,32,14,3838,360,357,345,276,216,96,27,24,0]),(2,3,0,[2,20,14,5,23,8,17,32,11,3838,204,165,105,99,96,69,21,12,0]),(2,4,0,[2,20,8,17,5,23,32,11,29,5326,873,216,117,96,45,33,27,24,0]),(2,5,0,[2,23,14,20,8,17,32,11,29,5368,837,216,69,33,27,24,21,12,0]),(2,6,0,[2,20,8,17,11,14,5,23,32,3838,165,96,84,45,36,33,27,24,0]),(2,8,0,[2,17,29,20,8,23,11,14,5,2302,258,237,210,96,27,24,18,12,0]),(2,9,0,[2,20,8,17,23,5,32,11,29,5326,228,216,156,108,96,33,27,24,0]),(3,4,0,[2,5,23,8,17,14,32,29,11,5182,978,786,141,117,105,99,96,45,0]),(3,5,0,[2,20,8,17,14,32,11,29,5,4990,1026,786,216,93,45,33,27,24,0]),(3,6,0,[2,11,8,17,14,5,23,32,29,5182,786,165,96,84,45,33,27,24,0]),(3,8,0,[2,32,17,29,23,8,14,11,5,5182,273,234,117,99,96,42,36,24,0]),(3,9,0,[2,20,23,8,17,14,5,32,11,3838,171,165,123,117,105,99,27,24,0]),(4,5,0,[2,20,8,17,14,32,11,29,23,5368,1026,786,216,69,45,33,27,24,0]),(4,6,0,[2,20,8,17,14,5,23,32,29,5350,786,165,96,84,45,33,27,24,0]),(4,8,0,[2,20,8,17,14,23,29,11,5,2302,258,216,153,96,45,33,27,24,0]),(4,9,0,[2,20,8,17,14,23,11,32,29,5368,276,156,147,96,45,33,27,24,0]),(5,6,0,[2,20,8,17,14,5,11,32,29,4990,786,165,120,93,45,33,27,24,0]),(5,8,0,[2,20,8,17,14,5,23,29,11,2302,216,105,96,93,45,33,27,24,0]),(5,9,0,[2,20,8,17,14,5,11,32,29,4990,339,156,147,93,45,33,27,24,0]),(6,8,0,[2,20,8,17,14,5,23,32,11,3838,210,165,96,93,45,33,27,24,0]),(6,9,0,[2,20,8,17,14,5,23,32,29,5350,216,165,96,93,45,33,27,24,0]),(8,9,0,[2,20,8,17,14,5,23,32,11,3838,216,165,96,93,45,33,27,24,0])]),
    (0,8,0,[2,32,17,29,20,5,23,11,26,14,6130,360,237,216,96,51,24,21,15,3,0],[(0,1,0,[2,29,20,23,11,26,5,14,32,6034,372,360,276,231,216,96,24,15,0]),(0,2,0,[2,17,29,20,23,11,26,14,8,3064,531,360,225,216,96,24,9,3,0]),(0,3,1,[20,32,17,29,5,23,11,14,8,5371,483,336,192,99,51,21,15,3,0]),(0,4,0,[2,5,20,23,11,8,29,26,2926,498,489,483,216,96,24,3,0]),(0,5,1,[23,32,17,29,20,5,11,26,14,6127,264,237,216,51,24,21,15,3,0]),(0,6,1,[32,17,29,11,5,23,14,8,2,5182,26,5947,123,483,168,99,51,24,21,15,3]),(0,7,0,[2,20,23,8,29,11,32,14,5,5278,273,237,225,216,105,99,96,24,0]),(0,9,0,[2,32,17,8,20,11,23,5,26,4558,267,99,96,51,24,21,15,3,0]),(1,2,0,[2,32,29,20,5,23,11,26,14,6034,360,225,216,96,51,24,9,3,0]),(1,3,0,[2,32,20,17,5,23,11,26,14,4594,342,213,198,96,51,15,6,3,0]),(1,4,0,[2,32,17,20,23,11,5,14,8,3838,483,318,234,216,96,24,15,3,0]),(1,5,0,[2,32,23,17,20,5,11,14,29,5362,393,270,216,51,24,15,6,3,0]),(1,6,0,[2,32,17,20,11,26,5,23,14,4594,174,96,51,45,30,21,15,3,0]),(1,7,0,[2,32,17,20,5,23,29,26,11,6082,216,114,105,96,51,24,15,3,0]),(1,9,0,[2,32,17,8,20,5,23,11,14,3838,360,216,96,51,24,21,15,3,0]),(2,3,0,[2,32,20,5,23,11,26,8,29,5998,489,483,213,204,96,51,12,3,0]),(2,4,0,[2,32,20,23,11,5,8,29,17,5326,26,5998,486,489,483,228,216,96,24,3,0]),(2,5,0,[2,32,23,20,5,11,26,8,29,5998,453,447,402,216,51,24,12,3,0]),(2,6,0,[2,32,20,11,26,5,23,14,4498,429,96,51,45,36,21,3,0]),(2,7,0,[2,32,20,5,23,26,8,29,11,5998,216,165,159,114,96,51,24,3,0]),(2,9,0,[2,32,17,8,20,5,23,11,29,5326,228,216,96,51,24,21,15,3,0]),(3,4,0,[2,32,17,29,23,20,5,14,8,5350,483,312,228,213,96,21,15,3,0]),(3,5,0,[2,32,17,29,20,5,11,14,8,4990,648,264,216,51,24,21,15,3,0]),(3,6,0,[2,32,17,29,11,26,5,23,14,5938,168,96,51,45,24,21,15,3,0]),(3,7,0,[2,32,17,29,20,5,23,11,14,5362,237,234,96,51,42,21,15,3,0]),(3,9,0,[2,32,17,29,20,5,23,8,26,6070,267,222,96,51,24,21,15,3,0]),(4,5,0,[2,32,17,29,20,23,11,26,14,6124,264,237,216,51,24,21,15,3,0]),(4,6,0,[2,32,17,29,20,5,23,14,8,5350,483,168,96,84,24,21,15,3,0]),(4,7,0,[2,32,17,29,20,23,8,11,26,6088,237,216,147,96,24,21,15,3,0]),(4,9,0,[2,32,17,29,20,11,23,14,26,6124,237,144,96,51,24,21,15,3,0]),(5,6,0,[2,32,17,29,20,5,11,14,8,4990,552,168,120,51,24,21,15,3,0]),(5,7,0,[2,32,17,29,20,5,8,26,11,5710,216,114,99,51,24,21,15,3,0]),(5,9,0,[2,32,17,29,20,5,14,11,26,5746,237,147,144,51,24,21,15,3,0]),(6,7,0,[2,32,17,29,20,5,23,11,14,5362,237,234,96,51,24,21,15,3,0]),(6,9,0,[2,32,17,29,20,5,23,8,26,6070,267,222,96,51,24,21,15,3,0]),(7,9,0,[2,32,17,29,20,5,23,11,26,6082,237,216,96,51,24,21,15,3,0])]),
    (0,9,0,[2,20,26,23,5,11,29,8,14,32,6046,372,360,345,339,147,99,96,27,24,0],[(0,1,0,[2,20,23,11,5,8,14,32,17,3838,723,372,360,339,276,216,96,24,0]),(0,2,0,[2,20,26,23,5,11,14,32,4498,729,360,216,99,96,27,24,0]),(0,3,1,[20,2,5,11,14,29,8,32,17,4990,726,348,345,339,336,147,99,3,0]),(0,4,0,[2,20,23,11,29,8,26,17,32,6088,693,681,498,297,291,99,96,24,0]),(0,5,1,[23,2,20,26,11,14,32,8,17,4600,654,648,276,264,216,27,24,3,0]),(0,6,0,[2,20,23,29,8,26,17,32,5,6070,14,6112,501,549,537,498,153,147,96,24,0]),(0,7,0,[2,20,23,5,11,29,17,32,14,5362,360,357,345,339,147,99,27,24,0]),(0,8,0,[2,32,17,8,20,11,23,5,26,4558,267,99,96,51,24,21,15,3,0]),(1,2,0,[2,20,26,23,5,11,29,14,32,6034,366,360,339,147,99,96,27,24,0]),(1,3,0,[2,20,23,5,11,29,14,32,17,5362,726,354,342,339,147,99,96,6,0]),(1,4,0,[2,20,26,23,5,11,8,14,32,4510,330,318,297,216,99,96,27,24,0]),(1,5,0,[2,23,20,26,11,8,14,5,32,4510,282,276,270,249,216,27,24,6,0]),(1,6,0,[2,20,26,11,5,23,8,14,32,4510,186,174,153,96,90,30,27,24,0]),(1,7,0,[2,20,26,23,5,11,29,17,32,6082,357,345,339,147,99,96,27,24,0]),(1,8,0,[2,29,8,20,26,23,5,11,2926,147,99,96,27,24,21,18,0]),(2,3,0,[2,20,26,23,5,11,29,8,32,5998,348,345,339,147,99,96,15,12,0]),(2,4,1,[2,20,26,11,23,5,29,8,14,2974,312,297,291,111,108,99,39,36,12]),(2,5,1,[23,5,2,20,26,11,29,8,14,2974,264,249,243,51,39,24,12,3,0]),(2,6,1,[2,11,20,26,23,5,29,8,14,2974,168,153,147,111,108,39,36,24,12]),(2,7,0,[2,20,26,23,5,11,29,8,32,5998,357,345,339,147,99,96,27,24,0]),(2,8,0,[2,17,29,8,20,26,23,5,11,3022,147,99,96,27,24,21,18,12,0]),(3,4,0,[2,23,5,14,32,26,11,8,29,5854,699,696,507,498,324,312,99,96,0]),(3,5,0,[2,20,11,14,32,5,8,29,17,4990,654,651,648,411,276,264,216,24,0]),(3,6,0,[2,11,5,23,14,32,26,8,29,5854,555,552,498,180,168,96,84,24,0]),(3,7,0,[2,23,20,5,11,29,8,17,32,5326,378,366,345,339,147,99,42,27,0]),(3,8,0,[2,32,17,29,23,5,11,26,8,5902,345,267,147,99,96,42,36,24,0]),(4,5,0,[2,20,26,11,29,8,14,32,23,6040,411,276,264,249,243,51,27,24,0]),(4,6,0,[2,20,26,5,23,29,8,14,32,6022,180,168,153,147,96,84,27,24,0]),(4,7,0,[2,20,26,23,5,11,29,17,32,6082,357,345,339,147,99,96,27,24,0]),(4,8,1,[32,17,29,8,23,5,2,11,14,5182,360,147,120,99,96,21,18,12,0]),(5,6,0,[2,20,26,11,29,8,14,32,23,6040,411,180,168,153,147,120,27,24,0]),(5,7,0,[2,20,26,5,11,29,17,32,8,5710,360,357,345,339,147,99,27,24,0]),(5,8,1,[32,17,29,8,11,23,5,20,26,6091,267,120,99,96,51,21,18,12,0]),(6,7,0,[2,20,26,23,5,11,29,17,32,6082,357,345,339,147,99,96,27,24,0]),(6,8,1,[32,17,29,8,11,23,5,2,14,5182,360,120,99,96,51,21,18,12,0]),(7,8,0,[2,20,26,23,5,11,29,8,2926,345,339,147,99,96,27,24,0])])
  ]
def cert3 : List (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List ℕ)) :=
  [
    (1,2,0,[2,20,26,23,11,5,14,32,8,29,6046,774,411,366,360,270,216,96,27,24,0],[(0,1,0,[2,20,26,23,11,14,5,32,8,4510,744,531,459,360,216,96,27,24,0]),(0,3,0,[2,26,23,8,14,5,32,29,11,5854,966,774,537,441,393,387,96,3,0]),(0,4,0,[2,20,23,26,11,5,8,32,29,5998,774,489,483,417,216,123,96,24,0]),(0,5,0,[2,23,20,26,11,5,8,14,32,4510,441,393,387,270,216,27,24,3,0]),(0,6,0,[2,20,26,23,8,14,5,32,29,6022,774,537,465,417,411,96,27,24,0]),(0,7,0,[2,20,8,14,5,23,32,11,29,5278,774,216,153,96,81,33,27,24,0]),(0,8,0,[2,32,29,20,5,23,11,26,14,6034,360,225,216,96,51,24,9,3,0]),(0,9,0,[2,20,26,23,5,11,29,14,32,6034,366,360,339,147,99,96,27,24,0]),(1,3,0,[2,20,26,23,11,5,32,14,8,4510,483,393,342,246,198,96,9,6,0]),(1,4,0,[2,20,26,23,11,5,32,8,29,5998,1257,411,318,222,216,96,27,24,0]),(1,5,0,[2,23,20,26,11,32,14,8,5,4510,819,411,393,270,216,27,24,6,0]),(1,6,0,[2,20,26,11,5,23,32,8,14,4510,417,411,174,96,78,30,27,24,0]),(1,7,0,[2,20,26,14,5,23,32,11,29,6034,798,216,153,96,81,33,27,24,0]),(1,8,0,[2,29,20,26,23,11,5,14,8,2974,411,360,246,198,96,27,24,6,0]),(1,9,0,[2,20,26,23,11,8,14,5,32,4510,729,702,360,222,216,96,27,24,0]),(3,4,0,[2,23,26,5,14,32,8,29,11,5854,966,774,483,318,312,222,123,96,0]),(3,5,0,[2,20,26,11,14,32,8,29,5,5662,819,774,411,270,264,216,27,24,0]),(3,6,0,[2,11,26,5,23,14,32,8,29,5854,774,411,174,168,96,78,27,24,0]),(3,7,0,[2,8,20,14,5,23,32,11,29,5278,774,222,177,96,81,33,30,27,0]),(3,8,0,[2,32,29,23,11,26,5,8,14,5854,489,483,270,225,222,96,30,24,0]),(3,9,0,[2,20,26,23,29,8,14,5,32,6022,537,507,489,222,216,96,27,24,0]),(4,5,0,[2,20,26,23,11,14,32,8,29,6040,774,411,270,264,216,51,27,24,0]),(4,6,0,[2,20,26,5,23,14,32,8,29,6022,774,411,174,168,96,78,27,24,0]),(4,7,0,[2,20,26,5,23,8,32,11,29,5998,774,216,153,147,96,81,27,24,0]),(4,8,0,[2,20,26,5,23,11,8,14,29,2974,537,417,411,216,96,51,27,24,0]),(4,9,0,[2,20,26,23,14,11,8,29,32,6040,729,339,270,147,144,96,27,24,0]),(5,6,0,[2,20,26,23,11,14,32,8,5,4510,465,411,174,168,120,99,27,24,0]),(5,7,0,[2,20,26,8,14,32,11,5,29,5662,774,270,216,153,105,99,27,24,0]),(5,8,0,[2,20,26,23,11,5,8,14,29,2974,537,417,411,270,216,96,27,24,0]),(5,9,0,[2,20,26,5,14,11,29,8,32,5662,729,411,339,147,144,96,27,24,0]),(6,7,0,[2,20,26,23,8,11,14,5,32,4510,345,270,225,222,219,96,27,24,0]),(6,8,0,[2,20,26,23,11,5,8,14,32,4510,537,417,411,246,198,96,27,24,0]),(6,9,0,[2,20,26,23,29,8,14,5,32,6022,537,465,417,222,216,96,27,24,0]),(7,8,0,[2,20,26,23,11,5,14,32,29,6034,414,366,360,270,216,96,27,24,0]),(7,9,0,[2,20,26,23,11,5,14,32,29,6034,723,366,360,270,216,96,27,24,0]),(8,9,0,[2,20,26,23,11,5,14,32,8,4510,411,366,360,270,216,96,27,24,0])]),
    (1,3,0,[2,20,26,23,11,5,14,32,17,8,4606,483,393,354,342,258,198,96,9,6,0],[(0,1,1,[20,2,23,11,5,14,32,8,17,3838,720,483,348,336,252,192,99,3,0]),(0,2,0,[2,20,26,23,11,14,5,32,17,4594,726,537,441,342,198,96,9,6,0]),(0,4,0,[2,20,23,26,11,5,8,17,32,4558,501,489,483,405,198,105,96,6,0]),(0,5,0,[2,23,20,26,11,5,8,17,14,1534,405,393,387,258,198,9,6,3,0]),(0,6,0,[2,20,26,23,17,14,5,8,32,4582,549,483,453,405,393,96,9,6,0]),(0,7,0,[2,20,17,14,5,23,8,32,11,3838,198,165,99,96,69,21,9,6,0]),(0,8,0,[2,32,20,17,5,23,11,26,14,4594,342,213,198,96,51,15,6,3,0]),(0,9,0,[2,20,23,5,11,29,14,32,17,5362,726,354,342,339,147,99,96,6,0]),(1,2,0,[2,20,26,23,11,5,32,14,8,4510,483,393,342,246,198,96,9,6,0]),(1,4,0,[2,23,26,5,14,32,8,17,4390,489,483,306,294,210,105,96,0]),(1,5,1,[23,20,26,11,5,8,17,14,29,3067,786,405,393,387,258,198,9,6,0]),(1,6,0,[2,11,26,5,23,14,32,17,8,4414,483,393,162,150,96,66,9,6,0]),(1,7,0,[2,17,20,14,5,23,32,11,29,5362,786,210,165,96,69,21,18,9,0]),(1,8,0,[2,29,23,11,26,5,8,32,14,5854,597,585,483,258,213,210,96,18,0]),(1,9,1,[2,20,26,5,14,11,32,29,17,5746,393,339,156,147,144,96,9,6,0]),(2,4,0,[2,20,26,23,11,5,32,17,8,4558,483,393,306,210,198,96,9,6,0]),(2,5,0,[2,20,26,23,11,32,17,14,5,4594,819,405,393,258,198,12,9,6,0]),(2,6,0,[2,20,26,11,5,23,32,17,14,4594,405,393,162,96,66,18,9,6,0]),(2,7,0,[2,20,26,14,5,23,32,11,29,6034,786,198,165,96,69,21,9,6,0]),(2,8,0,[2,20,26,17,29,23,11,5,14,3058,342,258,198,96,18,12,9,6,0]),(2,9,0,[2,20,26,23,5,32,11,8,14,4510,342,210,198,156,108,96,9,6,0]),(4,5,0,[2,20,26,23,11,14,32,17,8,4600,435,393,258,246,198,51,9,6,0]),(4,6,0,[2,20,26,5,23,14,32,17,8,4582,483,393,162,150,96,66,9,6,0]),(4,7,0,[2,20,26,5,23,8,17,32,11,4558,198,165,153,147,96,69,9,6,0]),(4,8,0,[2,20,26,5,23,11,17,14,8,1534,483,405,393,198,96,51,9,6,0]),(4,9,0,[2,20,26,23,14,11,32,8,29,6040,339,258,156,147,144,96,9,6,0]),(5,6,0,[2,20,26,23,11,14,32,17,5,4594,453,393,162,150,102,99,9,6,0]),(5,7,0,[2,20,26,8,17,14,32,11,5,4222,258,198,165,117,105,99,9,6,0]),(5,8,0,[2,20,26,23,11,5,17,14,8,1534,483,405,393,258,198,96,9,6,0]),(5,9,0,[2,20,26,5,14,11,32,29,17,5746,393,339,156,147,144,96,9,6,0]),(6,7,0,[2,20,26,23,17,11,14,5,8,1534,291,258,213,210,201,96,9,6,0]),(6,8,0,[2,20,26,23,11,5,17,14,8,1534,483,405,393,258,210,96,9,6,0]),(6,9,0,[2,20,26,23,8,29,17,14,5,3046,453,405,393,339,198,96,9,6,0]),(7,8,0,[2,20,26,23,11,5,14,32,29,6034,402,354,342,258,198,96,9,6,0]),(7,9,0,[2,20,26,23,11,5,14,32,29,6034,723,354,342,258,198,96,9,6,0]),(8,9,0,[2,20,26,23,11,5,14,32,17,4594,393,354,342,258,198,96,9,6,0])]),
    (1,4,0,[2,20,26,23,11,5,14,32,8,17,4606,489,411,330,318,234,216,96,27,24,0],[(0,1,0,[2,20,23,26,11,5,17,32,8,4558,1188,495,483,423,216,123,96,24,0]),(0,2,0,[2,20,26,23,11,14,5,32,17,4594,702,489,417,318,216,96,27,24,0]),(0,3,1,[20,2,23,11,5,14,32,8,17,3838,489,483,306,294,210,192,99,3,0]),(0,5,0,[2,23,20,26,11,5,8,17,32,4558,405,393,387,234,216,27,24,3,0]),(0,6,1,[2,11,26,5,23,14,32,8,17,4414,489,411,138,126,99,42,27,24,3]),(0,7,0,[2,20,8,5,23,17,32,11,14,3838,318,216,117,105,96,45,27,24,0]),(0,8,0,[2,32,17,20,23,11,5,14,8,3838,483,318,234,216,96,24,15,3,0]),(0,9,0,[2,20,26,23,5,11,8,14,32,4510,330,318,297,216,99,96,27,24,0]),(1,2,0,[2,20,26,23,11,5,32,8,29,5998,1257,411,318,222,216,96,27,24,0]),(1,3,0,[2,23,26,5,14,32,8,17,4390,489,483,306,294,210,105,96,0]),(1,5,0,[2,23,20,26,11,14,32,17,8,4600,411,393,234,222,216,27,24,9,0]),(1,6,0,[2,20,26,5,23,14,32,8,17,4582,489,411,138,126,96,42,27,24,0]),(1,7,0,[2,20,26,5,23,17,32,11,29,6082,873,216,117,105,96,45,27,24,0]),(1,8,0,[2,20,26,23,5,11,8,29,2926,489,411,216,210,96,27,24,0]),(1,9,1,[2,20,26,5,23,29,14,32,17,6106,489,330,318,216,105,96,27,24,0]),(2,3,0,[2,20,26,23,11,5,32,8,17,4558,489,483,306,210,204,96,15,12,0]),(2,5,0,[2,23,20,26,11,32,8,29,5,5998,1374,1173,411,234,216,27,24,12,0]),(2,6,0,[2,20,26,11,5,23,32,8,17,4558,489,411,138,96,42,36,27,24,0]),(2,7,0,[2,20,26,5,23,32,11,14,8,4510,804,318,216,117,96,45,27,24,0]),(2,8,0,[2,17,20,26,23,5,11,14,8,1534,411,318,216,210,96,27,24,12,0]),(2,9,0,[2,20,26,23,5,11,29,8,14,2974,318,234,228,216,108,96,27,24,0]),(3,5,0,[2,20,26,11,14,32,8,17,5,4222,978,417,411,234,222,216,27,24,0]),(3,6,0,[2,11,26,5,23,14,32,8,17,4414,489,411,138,126,96,42,27,24,0]),(3,7,1,[20,26,8,17,32,11,5,14,29,5755,873,318,234,216,117,105,99,27,24]),(3,8,1,[32,17,20,26,23,5,11,14,8,4603,411,318,216,210,96,27,24,12,0]),(3,9,0,[2,20,26,23,29,8,17,32,5,6070,507,501,489,234,216,96,27,24,0]),(5,6,0,[2,20,26,23,11,14,32,8,5,4510,429,411,138,126,120,99,27,24,0]),(5,7,0,[2,20,26,8,17,32,11,5,29,5710,873,234,216,117,105,99,27,24,0]),(5,8,0,[2,20,26,23,11,5,8,29,2926,489,411,234,216,96,27,24,0]),(5,9,1,[2,20,26,23,29,8,11,14,32,6040,330,318,312,234,216,96,27,24,0]),(6,7,1,[8,5,17,32,2,11,26,23,14,4414,318,291,219,216,195,117,105,45,27]),(6,8,1,[32,17,23,2,11,26,5,14,8,4414,420,318,234,219,216,120,96,12,0]),(6,9,0,[2,20,26,23,29,8,5,17,32,6070,501,489,429,234,216,96,27,24,0]),(7,8,0,[2,20,26,23,11,5,14,32,8,4510,420,330,318,234,216,96,27,24,0]),(7,9,0,[2,20,26,23,11,5,14,32,17,4594,681,330,318,234,216,96,27,24,0]),(8,9,0,[2,20,26,23,11,5,14,32,8,4510,411,330,318,234,216,96,27,24,0])])
  ]
def cert4 : List (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List ℕ)) :=
  [
    (1,5,0,[2,23,20,26,11,14,5,32,17,8,4606,411,393,282,276,270,216,27,24,6,0],[(0,1,0,[2,23,20,26,11,5,17,14,32,4594,447,399,387,276,216,27,24,3,0]),(0,2,0,[2,23,20,26,11,14,32,17,29,6124,1209,654,441,270,216,27,24,6,0]),(0,3,1,[20,2,23,11,14,5,32,17,29,5362,1161,393,258,252,246,192,9,3,0]),(0,4,0,[2,23,20,26,11,17,32,5,29,6082,1161,771,405,393,216,33,24,6,0]),(0,6,1,[2,23,11,26,14,5,32,17,8,4414,411,393,90,84,78,27,24,9,3]),(0,7,0,[2,23,17,14,20,8,32,11,5,3838,276,216,69,27,24,21,9,6,0]),(0,8,0,[2,32,23,17,20,5,11,14,29,5362,393,270,216,51,24,15,6,3,0]),(0,9,0,[2,23,20,26,11,8,14,5,32,4510,282,276,270,249,216,27,24,6,0]),(1,2,0,[2,23,20,26,11,32,14,8,5,4510,819,411,393,270,216,27,24,6,0]),(1,3,1,[20,26,23,11,5,8,17,14,32,4603,453,405,393,387,252,192,6,3,0]),(1,4,0,[2,23,20,26,11,14,32,17,8,4600,411,393,234,222,216,27,24,9,0]),(1,6,0,[2,23,20,26,11,14,32,17,8,4600,411,393,90,78,30,27,24,9,0]),(1,7,0,[2,17,26,14,20,32,11,5,29,5746,777,276,216,69,24,21,18,9,0]),(1,8,0,[2,20,26,11,23,5,29,8,2926,411,393,276,258,216,27,24,0]),(1,9,1,[2,23,20,26,29,11,14,32,17,6124,393,282,270,222,216,27,24,6,0]),(2,3,0,[2,23,20,26,11,5,32,17,14,4594,405,393,258,252,204,15,12,6,0]),(2,4,0,[2,23,20,26,11,5,32,17,8,4558,411,393,234,228,216,27,24,6,0]),(2,6,0,[2,23,20,26,11,5,32,17,14,4594,405,393,90,84,36,27,24,6,0]),(2,7,0,[2,23,26,14,20,32,11,8,5,4510,819,804,216,69,24,21,18,6,0]),(2,8,0,[2,23,17,20,26,11,14,8,29,3064,453,411,270,216,27,24,12,6,0]),(2,9,0,[2,23,20,26,11,29,14,17,8,3064,411,393,270,228,216,27,24,6,0]),(3,4,0,[2,23,26,14,5,32,17,29,20,6106,1353,1161,393,234,228,222,33,6,0]),(3,6,0,[2,23,11,26,14,5,32,17,8,4414,411,393,90,84,78,27,24,6,0]),(3,7,0,[2,23,8,17,20,14,32,11,5,3838,819,234,93,45,42,33,27,6,0]),(3,8,1,[32,17,20,26,5,11,23,14,29,6127,393,270,258,216,51,27,24,12,0]),(3,9,0,[2,23,20,26,29,17,14,32,5,6106,618,453,405,393,216,27,24,6,0]),(4,6,0,[2,23,20,26,14,5,32,17,8,4582,411,393,90,84,78,27,24,6,0]),(4,7,0,[2,23,20,26,17,32,11,29,5,6082,8,6088,75,825,216,69,57,27,24,6,0]),(4,8,0,[2,23,20,26,5,11,17,14,8,1534,411,405,393,216,51,27,24,6,0]),(4,9,0,[2,23,20,26,11,8,29,17,14,3064,405,393,276,249,216,27,24,6,0]),(6,7,0,[2,23,20,26,17,14,8,11,32,4600,261,234,219,213,201,27,24,6,0]),(6,8,1,[32,17,5,2,23,11,26,14,29,5938,393,270,219,216,201,195,51,12,0]),(6,9,0,[2,23,20,26,29,8,17,14,32,6112,453,405,393,249,216,27,24,6,0]),(7,8,0,[2,23,20,26,11,14,5,32,29,6034,393,282,276,270,216,27,24,6,0]),(7,9,0,[2,23,20,26,11,14,5,32,17,4594,633,282,276,270,216,27,24,6,0]),(8,9,0,[2,23,20,26,11,14,5,32,17,4594,393,282,276,270,216,27,24,6,0])]),
    (1,6,0,[2,20,26,11,5,23,14,32,8,17,4606,417,411,186,174,96,90,30,27,24,0],[(0,1,0,[2,20,26,23,17,14,5,32,8,4582,1188,543,471,423,411,96,27,24,0]),(0,2,0,[2,20,26,11,23,14,5,32,17,4594,558,537,465,174,96,30,27,24,0]),(0,3,0,[2,26,23,8,17,14,5,32,11,4414,786,549,453,405,393,387,96,3,0]),(0,4,0,[2,20,11,23,26,5,8,17,32,4558,501,489,483,429,123,96,30,24,0]),(0,5,0,[2,23,20,26,11,5,8,17,14,1534,405,393,387,90,30,27,24,3,0]),(0,7,0,[2,20,8,11,17,14,5,23,32,3838,165,96,90,45,33,30,27,24,0]),(0,8,0,[2,32,17,20,11,26,5,23,14,4594,174,96,51,45,30,21,15,3,0]),(0,9,0,[2,20,26,11,5,23,8,14,32,4510,186,174,153,96,90,30,27,24,0]),(1,2,0,[2,20,26,11,5,23,32,8,14,4510,417,411,174,96,78,30,27,24,0]),(1,3,0,[2,11,26,5,23,14,32,17,8,4414,483,393,162,150,96,66,9,6,0]),(1,4,0,[2,20,26,5,23,14,32,8,17,4582,489,411,138,126,96,42,27,24,0]),(1,5,0,[2,23,20,26,11,14,32,17,8,4600,411,393,90,78,30,27,24,9,0]),(1,7,0,[2,20,26,17,11,14,5,23,32,4594,165,96,90,45,42,33,27,24,0]),(1,8,0,[2,11,20,26,5,23,8,32,14,4510,429,417,411,96,66,27,21,18,0]),(1,9,1,[2,20,26,11,5,23,14,32,17,4594,417,156,144,105,90,30,27,24,0]),(2,3,0,[2,20,26,11,5,23,32,14,8,4510,483,405,162,96,66,18,15,12,0]),(2,4,0,[2,20,26,11,5,23,32,8,17,4558,417,411,138,96,42,30,27,24,0]),(2,5,0,[2,23,20,26,11,32,14,8,17,4600,417,411,405,90,30,27,24,12,0]),(2,7,0,[2,20,26,11,14,5,23,32,8,4510,804,165,96,90,45,30,27,24,0]),(2,8,0,[2,17,11,20,26,5,23,14,8,1534,411,174,96,66,27,21,18,12,0]),(2,9,0,[2,20,26,11,8,23,5,32,14,4510,174,156,108,96,42,30,27,24,0]),(3,4,0,[2,5,23,26,14,32,8,17,11,4414,786,489,483,138,126,123,96,42,0]),(3,5,0,[2,20,26,11,14,32,8,17,5,4222,819,417,411,90,78,30,27,24,0]),(3,7,0,[2,8,17,11,14,5,23,32,20,3838,789,186,96,90,45,42,33,27,0]),(3,8,0,[2,32,17,11,26,5,23,8,14,4414,429,420,96,90,45,42,36,24,0]),(3,9,0,[2,20,26,8,23,17,14,5,32,4582,549,507,501,489,96,30,27,24,0]),(4,5,0,[2,20,26,11,23,14,32,8,17,4600,417,411,90,78,51,30,27,24,0]),(4,7,0,[2,20,26,11,5,23,8,17,32,4558,165,153,147,96,90,30,27,24,0]),(4,8,0,[2,20,26,11,5,23,8,17,14,1534,429,417,411,96,51,30,27,24,0]),(4,9,0,[2,20,26,11,8,23,14,32,17,4600,417,156,144,96,90,30,27,24,0]),(5,7,0,[2,20,26,11,5,8,17,14,32,4222,165,117,105,99,90,30,27,24,0]),(5,8,0,[2,20,26,11,5,23,8,17,14,1534,429,417,411,96,90,30,27,24,0]),(5,9,0,[2,20,26,11,5,14,8,32,17,4222,417,156,153,144,90,30,27,24,0]),(7,8,0,[2,20,26,11,5,23,14,32,8,4510,420,186,174,96,90,30,27,24,0]),(7,9,0,[2,20,26,11,5,23,14,32,17,4594,537,186,174,96,90,30,27,24,0]),(8,9,0,[2,20,26,11,5,23,14,32,8,4510,411,186,174,96,90,30,27,24,0])]),
    (1,7,0,[2,20,26,17,14,5,23,32,11,29,6130,810,216,165,96,93,45,33,27,24,0],[(0,1,0,[2,20,17,14,5,23,32,11,29,5362,867,216,159,96,87,39,27,24,0]),(0,2,0,[2,20,26,14,5,23,32,11,17,4594,366,216,153,96,81,33,27,24,0]),(0,3,1,[20,2,23,17,14,32,11,5,29,5362,786,252,192,165,117,105,99,3,0]),(0,4,0,[2,20,5,23,17,26,32,11,29,6082,810,216,117,114,105,96,45,24,0]),(0,5,0,[2,23,17,14,20,26,32,11,5,4594,276,216,69,27,24,21,9,3,0]),(0,6,0,[2,20,26,17,14,5,23,32,29,6106,810,165,96,93,45,33,27,24,0]),(0,8,0,[2,32,17,20,5,23,29,26,11,6082,216,114,105,96,51,24,15,3,0]),(0,9,0,[2,20,26,23,5,11,29,17,32,6082,357,345,339,147,99,96,27,24,0]),(1,2,0,[2,20,26,14,5,23,32,11,29,6034,798,216,153,96,81,33,27,24,0]),(1,3,0,[2,17,20,14,5,23,32,11,29,5362,786,210,165,96,69,21,18,9,0]),(1,4,0,[2,20,26,5,23,17,32,11,29,6082,873,216,117,105,96,45,27,24,0]),(1,5,0,[2,17,26,14,20,32,11,5,29,5746,777,276,216,69,24,21,18,9,0]),(1,6,0,[2,20,26,17,11,14,5,23,32,4594,165,96,90,45,42,33,27,24,0]),(1,8,0,[2,20,26,29,23,11,32,14,5,6034,270,237,225,216,96,42,27,24,0]),(1,9,0,[2,20,26,23,11,5,17,32,14,4594,360,357,345,276,216,96,27,24,0]),(2,3,0,[2,20,26,14,5,23,17,32,11,4594,204,165,105,96,69,21,15,12,0]),(2,4,0,[2,20,26,17,5,23,32,11,29,6082,873,216,117,96,45,33,27,24,0]),(2,5,0,[2,23,26,14,20,17,32,11,5,4594,819,216,69,33,24,21,18,12,0]),(2,6,0,[2,20,26,17,11,14,5,23,32,4594,165,96,84,45,36,33,27,24,0]),(2,8,0,[2,17,20,26,29,23,11,14,5,3058,282,237,216,96,42,27,24,12,0]),(2,9,0,[2,20,26,17,23,5,32,11,29,6082,228,216,156,108,96,33,27,24,0]),(3,4,0,[2,5,23,17,26,14,32,29,20,6106,1065,873,141,117,114,105,96,45,0]),(3,5,1,[23,17,26,14,20,32,5,11,29,6127,777,216,93,69,24,21,18,9,0]),(3,6,0,[2,11,26,17,14,5,23,32,29,5938,873,165,96,84,45,33,27,24,0]),(3,8,0,[2,32,17,29,23,26,14,11,5,5938,270,234,117,114,96,42,36,24,0]),(3,9,0,[2,20,26,23,17,14,32,29,5,6106,330,216,165,117,105,96,27,24,0]),(4,5,0,[2,20,26,17,14,23,32,11,29,6124,810,216,69,51,45,33,27,24,0]),(4,6,0,[2,20,26,17,14,5,23,32,29,6106,810,165,96,84,45,33,27,24,0]),(4,8,0,[2,20,26,17,14,5,23,29,11,3058,216,153,96,51,45,33,27,24,0]),(4,9,0,[2,20,26,17,14,23,11,32,29,6124,276,156,147,96,45,33,27,24,0]),(5,6,0,[2,20,26,17,14,5,23,11,32,4594,165,120,99,93,45,33,27,24,0]),(5,8,0,[2,20,26,17,14,5,23,29,11,3058,216,105,96,93,45,33,27,24,0]),(5,9,0,[2,20,26,17,14,5,11,32,29,5746,339,156,147,93,45,33,27,24,0]),(6,8,0,[2,20,26,17,14,5,23,32,11,4594,234,165,96,93,45,33,27,24,0]),(6,9,0,[2,20,26,17,14,5,23,32,29,6106,216,165,96,93,45,33,27,24,0]),(8,9,0,[2,20,26,17,14,5,23,32,11,4594,216,165,96,93,45,33,27,24,0])])
  ]
def cert5 : List (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List ℕ)) :=
  [
    (1,8,0,[2,29,20,26,23,11,5,14,32,8,6046,411,372,360,258,210,96,27,24,18,0],[(0,1,0,[2,29,20,23,11,26,5,14,32,6034,372,360,276,231,216,96,24,15,0]),(0,2,0,[2,29,20,26,23,11,14,5,8,2974,744,654,360,216,96,27,24,9,0]),(0,3,0,[2,26,29,23,11,5,8,32,14,5854,597,585,387,258,210,96,18,3,0]),(0,4,0,[2,29,20,23,26,11,8,5,2926,609,483,210,123,96,24,18,0]),(0,5,0,[2,23,29,20,26,11,5,8,2926,387,258,210,27,24,18,3,0]),(0,6,0,[2,29,20,26,23,8,32,14,5,6022,465,429,417,411,96,27,21,18,0]),(0,7,0,[2,29,20,8,23,11,32,14,5,5278,258,237,225,210,96,27,24,18,0]),(0,9,0,[2,29,8,20,26,23,5,11,2926,147,99,96,27,24,21,18,0]),(1,2,0,[2,29,20,26,23,11,5,14,8,2974,411,360,246,198,96,27,24,6,0]),(1,3,0,[2,29,23,11,26,5,8,32,14,5854,597,585,483,258,213,210,96,18,0]),(1,4,0,[2,20,26,23,5,11,8,29,2926,489,411,216,210,96,27,24,0]),(1,5,0,[2,20,26,11,23,5,29,8,2926,411,393,276,258,216,27,24,0]),(1,6,0,[2,11,20,26,5,23,8,32,14,4510,429,417,411,96,66,27,21,18,0]),(1,7,0,[2,20,26,29,23,11,32,14,5,6034,270,237,225,216,96,42,27,24,0]),(1,9,0,[2,8,20,26,23,11,5,14,32,4510,372,360,276,216,96,27,24,18,0]),(2,3,0,[2,20,26,29,23,11,5,32,8,5998,483,348,252,204,96,18,15,12,0]),(2,4,0,[2,20,26,23,5,11,32,8,29,5998,489,411,324,216,210,96,27,24,0]),(2,5,0,[2,23,20,26,11,32,8,29,5,5998,654,453,411,276,216,27,24,12,0]),(2,6,0,[2,11,20,26,5,23,32,8,14,4510,429,411,180,96,66,27,21,18,0]),(2,7,0,[2,20,26,29,23,11,14,5,8,2974,32,6034,159,282,237,216,96,42,27,24,0]),(2,9,0,[2,8,20,26,23,5,32,11,29,5998,228,216,156,108,96,27,24,18,0]),(3,4,0,[2,29,23,26,11,20,5,14,32,6034,324,312,228,213,210,123,96,18,0]),(3,5,0,[2,29,20,26,11,5,14,32,8,5662,411,276,264,258,210,27,24,18,0]),(3,6,0,[2,29,11,26,5,23,14,32,8,5854,411,180,168,96,84,27,24,18,0]),(3,7,0,[2,29,8,23,11,20,32,14,5,5278,258,237,225,213,210,96,27,18,0]),(3,9,0,[2,29,20,26,8,23,11,5,2926,258,210,96,42,27,24,18,0]),(4,5,0,[2,29,20,26,23,11,14,32,8,6040,411,276,264,210,51,27,24,18,0]),(4,6,0,[2,29,20,26,5,23,14,32,8,6022,411,180,168,96,66,27,24,18,0]),(4,7,0,[2,29,20,26,23,8,11,5,2926,270,210,147,96,27,24,18,0]),(4,9,0,[2,29,20,26,8,23,14,11,32,6040,156,147,144,96,66,27,24,18,0]),(5,6,0,[2,29,20,26,23,11,14,32,8,6040,411,180,168,120,99,27,24,18,0]),(5,7,1,[8,29,23,20,26,32,11,14,5,6043,270,237,234,225,123,120,96,42,27]),(5,9,0,[2,29,20,26,5,14,11,32,8,5662,162,156,147,144,96,27,24,18,0]),(6,7,0,[2,29,20,26,23,8,32,11,14,6040,237,234,225,219,96,27,24,18,0]),(6,9,1,[2,8,20,26,5,14,11,32,23,4510,291,156,147,144,96,27,24,18,0]),(7,9,0,[2,29,20,26,23,11,5,14,32,6034,372,360,258,210,96,27,24,18,0])]),
    (1,9,1,[2,20,26,5,23,14,11,32,29,17,6130,417,216,156,147,144,102,96,27,24,0],[(0,1,0,[2,20,26,5,23,14,32,29,17,6106,411,216,156,144,99,96,27,24,0]),(0,2,0,[2,20,26,5,23,14,29,11,32,6034,537,222,216,144,102,96,27,24,0]),(0,3,0,[2,26,5,23,14,32,17,11,29,5938,723,531,393,156,144,102,96,3,0]),(0,4,0,[2,20,5,11,23,26,29,17,32,6082,501,489,216,129,102,99,96,24,0]),(0,5,0,[2,5,23,20,26,11,29,17,14,3058,405,393,216,51,33,24,9,3,0]),(0,6,0,[2,20,26,5,23,14,29,32,17,6106,417,156,147,144,102,96,33,24,0]),(0,7,0,[2,20,23,17,14,5,11,32,29,5362,216,156,147,93,45,33,27,24,0]),(0,8,0,[2,32,17,29,20,11,5,23,14,5362,144,102,96,51,24,21,15,3,0]),(1,2,0,[2,20,26,5,23,14,11,29,32,6034,366,216,147,144,102,96,27,24,0]),(1,3,0,[2,20,26,5,14,11,32,29,17,5746,393,339,156,147,144,96,9,6,0]),(1,4,0,[2,20,26,5,23,29,14,32,17,6106,489,330,318,216,105,96,27,24,0]),(1,5,0,[2,23,20,26,29,11,14,32,17,6124,393,282,270,222,216,27,24,6,0]),(1,6,0,[2,20,26,11,5,23,14,32,17,4594,417,156,144,105,90,30,27,24,0]),(1,7,0,[2,20,26,17,14,5,11,32,29,5746,216,156,147,93,45,33,27,24,0]),(1,8,0,[2,29,20,26,5,14,11,32,23,6034,354,156,147,144,96,27,24,18,0]),(2,3,0,[2,20,26,5,23,14,11,29,32,6034,354,204,147,144,102,96,15,12,0]),(2,4,0,[2,20,26,5,23,32,29,11,17,6082,417,222,216,108,102,96,27,24,0]),(2,5,0,[2,5,23,20,26,32,29,11,14,6034,405,222,216,60,27,24,18,12,0]),(2,6,0,[2,20,26,29,11,5,23,14,32,6034,186,144,102,90,42,36,27,24,0]),(2,7,0,[2,20,26,14,5,23,11,32,29,6034,216,165,147,102,93,45,27,24,0]),(2,8,0,[2,17,29,20,26,5,23,14,11,3058,147,144,102,96,27,24,18,12,0]),(3,4,0,[2,20,5,23,26,29,14,32,17,6106,489,330,318,228,129,102,96,36,0]),(3,5,0,[2,20,26,11,14,32,5,17,29,5746,648,417,411,282,270,222,33,30,0]),(3,6,0,[2,29,11,26,5,23,14,32,17,5938,417,156,144,102,90,33,30,24,0]),(3,7,0,[2,23,17,20,14,5,11,32,29,5362,339,156,147,93,45,42,33,27,0]),(3,8,0,[2,32,17,29,14,5,23,11,26,5938,237,147,102,96,72,42,36,24,0]),(4,5,0,[2,20,26,14,11,23,32,29,17,6124,417,216,60,57,51,48,27,24,0]),(4,6,0,[2,20,26,29,5,23,14,32,17,6106,417,186,174,102,90,84,27,24,0]),(4,7,0,[2,20,26,5,23,11,17,32,29,6082,216,165,153,147,102,93,27,24,0]),(4,8,0,[2,20,26,14,11,17,5,23,29,3058,216,102,96,60,51,48,27,24,0]),(5,6,0,[2,20,26,23,11,29,14,32,17,6124,417,186,174,147,126,105,27,24,0]),(5,7,0,[2,20,26,5,17,14,11,32,29,5746,216,165,147,117,105,99,27,24,0]),(5,8,0,[2,20,26,5,14,11,17,29,23,3058,354,216,156,147,144,96,27,24,0]),(6,7,0,[2,20,26,5,23,14,11,32,17,4594,225,156,147,144,102,96,27,24,0]),(6,8,0,[2,20,26,5,23,14,11,32,17,4594,204,156,147,144,102,96,27,24,0]),(7,8,0,[2,20,26,5,23,14,11,32,29,6034,216,156,147,144,102,96,27,24,0])]),
    (2,3,0,[2,20,26,23,11,5,32,14,8,17,4606,489,483,405,348,252,204,96,15,12,0],[(0,1,0,[2,20,26,23,11,5,32,14,17,4594,483,399,348,252,204,96,15,12,0]),(0,2,1,[20,2,23,11,5,32,8,17,29,5326,774,489,483,336,240,192,99,3,0]),(0,4,0,[2,20,23,11,5,8,17,32,29,5326,786,501,489,483,405,204,96,12,0]),(0,5,0,[2,23,20,26,11,5,8,17,14,1534,405,393,387,252,204,15,12,3,0]),(0,6,0,[2,20,26,23,14,5,8,17,32,4582,549,489,483,453,405,96,15,12,0]),(0,7,0,[2,20,14,5,23,8,17,32,11,3838,204,165,105,99,96,69,21,12,0]),(0,8,0,[2,32,20,5,23,11,26,8,29,5998,489,483,213,204,96,51,12,3,0]),(0,9,0,[2,20,26,23,5,11,29,8,32,5998,348,345,339,147,99,96,15,12,0]),(1,2,0,[2,20,26,23,11,5,32,14,8,4510,483,393,342,246,198,96,9,6,0]),(1,4,0,[2,20,26,23,11,5,32,8,17,4558,489,483,306,210,204,96,15,12,0]),(1,5,0,[2,23,20,26,11,5,32,17,14,4594,405,393,258,252,204,15,12,6,0]),(1,6,0,[2,20,26,11,5,23,32,14,8,4510,483,405,162,96,66,18,15,12,0]),(1,7,0,[2,20,26,14,5,23,17,32,11,4594,204,165,105,96,69,21,15,12,0]),(1,8,0,[2,20,26,29,23,11,5,32,8,5998,483,348,252,204,96,18,15,12,0]),(1,9,0,[2,20,26,23,11,8,5,32,17,4558,729,348,252,210,204,96,15,12,0]),(2,4,0,[2,23,5,32,8,17,29,20,11,5326,26,6070,1446,1449,1257,489,483,300,204,96,0]),(2,5,1,[23,20,26,11,5,8,17,14,29,3067,786,405,393,387,252,204,15,12,0]),(2,6,0,[2,11,26,5,23,32,14,8,17,4414,489,483,405,156,96,60,15,12,0]),(2,7,0,[2,20,14,5,23,32,11,8,29,5278,786,780,210,165,96,69,21,18,0]),(2,8,0,[2,17,29,23,11,26,5,8,14,2878,597,396,258,213,210,96,18,12,0]),(2,9,0,[2,20,26,23,29,8,17,5,32,6070,738,690,489,210,204,96,15,12,0]),(4,5,0,[2,20,26,23,11,32,14,8,17,4600,441,435,405,252,204,51,15,12,0]),(4,6,0,[2,20,26,5,23,32,14,8,17,4582,489,483,405,156,96,60,15,12,0]),(4,7,0,[2,20,26,5,23,8,17,32,11,4558,204,165,153,147,96,69,15,12,0]),(4,8,0,[2,20,26,5,23,11,14,8,17,1534,489,483,405,204,96,51,15,12,0]),(4,9,0,[2,20,26,23,14,11,29,8,17,3064,489,258,252,147,144,96,15,12,0]),(5,6,0,[2,20,26,23,11,32,14,5,4498,453,405,156,108,99,15,12,0]),(5,7,0,[2,20,26,8,17,14,32,11,5,4222,252,204,165,117,105,99,15,12,0]),(5,8,0,[2,20,26,23,11,5,14,8,29,2974,489,483,405,252,204,96,15,12,0]),(5,9,0,[2,20,26,5,14,11,29,8,17,2686,729,345,339,147,144,96,15,12,0]),(6,7,0,[2,20,26,23,11,14,5,8,17,1534,297,291,258,213,210,96,15,12,0]),(6,8,0,[2,20,26,23,11,5,14,8,17,1534,489,483,405,258,210,96,15,12,0]),(6,9,0,[2,20,26,23,29,8,14,5,17,3046,489,453,405,210,204,96,15,12,0]),(7,8,0,[2,20,26,23,11,5,32,8,29,5998,402,396,348,252,204,96,15,12,0]),(7,9,0,[2,20,26,23,11,5,32,29,17,6082,729,723,348,252,204,96,15,12,0]),(8,9,0,[2,20,26,23,11,5,32,14,4498,405,348,252,204,96,15,12,0])])
  ]
def cert6 : List (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List ℕ)) :=
  [
    (2,4,1,[2,20,26,23,11,14,8,17,5,29,3070,786,771,489,483,312,228,99,39,36,12],[(0,1,0,[2,20,26,23,11,14,17,8,29,3064,783,696,483,312,228,99,39,36,12]),(0,2,0,[2,26,23,14,8,17,29,20,5,3046,1374,969,777,702,696,312,99,27,3]),(0,3,0,[2,26,23,14,8,17,29,11,5,2878,1353,978,786,489,483,405,108,15,12]),(0,5,0,[23,2,26,20,11,8,17,14,29,3064,786,405,393,387,228,36,27,12,3]),(0,6,0,[2,20,26,23,14,8,17,29,5,3046,1185,786,489,483,429,99,39,36,12]),(0,7,0,[2,20,14,8,17,23,11,29,5,2302,993,786,228,108,105,99,45,36,12]),(0,8,0,[5,2,17,29,20,23,11,26,14,3058,312,237,228,99,36,21,15,12,3]),(0,9,0,[2,20,26,11,23,5,29,8,14,2974,312,297,291,111,108,99,39,36,12]),(1,2,0,[2,20,26,23,11,14,8,5,29,2974,774,771,483,312,222,99,33,30,6]),(1,3,0,[2,20,26,23,11,14,8,17,5,1534,771,489,483,294,210,99,21,18,12]),(1,5,0,[23,2,26,20,14,11,17,5,29,3058,1161,771,393,228,222,36,33,12,9]),(1,6,0,[2,20,26,11,23,14,8,17,5,1534,771,489,483,126,99,42,39,36,12]),(1,7,0,[2,20,26,14,23,17,11,5,29,3058,810,771,228,105,99,45,39,36,12]),(1,8,0,[2,29,20,26,23,11,14,8,5,2974,606,483,312,210,99,39,36,18,12]),(1,9,0,[2,20,26,23,11,8,14,17,5,1534,714,681,312,234,228,99,39,36,12]),(2,3,0,[20,26,23,11,14,8,17,5,29,3067,786,771,489,483,405,204,99,15,12]),(2,5,1,[23,2,26,20,14,11,8,17,29,3064,786,393,387,228,216,36,27,12,3]),(2,6,0,[2,11,26,23,14,8,17,5,20,1534,789,771,489,483,429,99,39,36,15]),(2,7,1,[2,20,26,8,17,23,11,29,5,3022,990,786,228,108,105,99,39,36,12]),(2,8,0,[17,29,23,26,11,20,14,8,2,3064,5,3067,3,420,312,213,210,123,99,18,12]),(2,9,0,[2,20,26,23,5,29,8,14,17,3046,489,312,234,228,108,99,39,36,12]),(3,5,0,[2,26,20,14,11,8,17,5,29,2686,786,771,417,411,228,216,36,27,12]),(3,6,0,[2,11,26,23,14,8,17,5,29,2878,786,771,489,483,120,99,39,36,12]),(3,7,0,[2,20,14,23,8,17,11,5,29,2302,786,771,234,129,123,99,45,42,12]),(3,8,0,[2,17,29,23,11,26,8,14,5,2878,606,501,420,237,234,99,42,36,12]),(3,9,0,[2,20,26,23,29,8,17,14,11,3064,507,501,489,234,228,99,39,36,12]),(5,6,0,[2,20,26,23,14,11,8,17,5,1534,771,489,483,132,120,99,39,36,12]),(5,7,0,[2,20,26,8,17,14,11,5,29,2686,786,771,228,117,105,99,39,36,12]),(5,8,0,[2,20,26,23,11,14,8,29,5,2974,17,3064,417,489,483,429,228,99,39,36,12]),(5,9,0,[2,20,26,14,11,5,29,8,17,2686,681,297,291,108,99,96,39,36,12]),(6,7,0,[2,20,26,23,11,14,8,17,5,1534,771,297,291,237,234,99,39,36,12]),(6,8,0,[2,20,26,23,11,14,8,17,5,1534,606,489,483,429,210,99,39,36,12]),(6,9,0,[2,20,26,23,29,8,14,17,5,3046,714,489,429,234,228,99,39,36,12]),(7,8,0,[2,20,26,23,11,14,8,29,5,2974,606,426,420,312,228,99,39,36,12]),(7,9,0,[2,20,26,23,11,14,29,17,5,3058,714,681,675,312,228,99,39,36,12]),(8,9,1,[2,20,26,14,11,5,29,8,23,2974,618,234,228,108,99,96,39,36,12])]),
    (2,5,0,[2,23,20,26,11,32,14,8,17,5,4606,819,417,411,405,276,216,27,24,12,0],[(0,1,0,[2,23,20,26,11,32,14,17,29,6124,1215,411,399,276,216,27,24,12,0]),(0,2,0,[2,23,20,26,11,14,32,8,29,6040,1209,1203,441,393,216,27,24,3,0]),(0,3,0,[2,26,23,8,17,14,32,5,4390,1401,453,405,393,387,12,3,0]),(0,4,0,[2,23,20,11,26,32,5,8,29,5998,1173,1167,771,405,402,216,24,12,0]),(0,6,0,[2,23,20,26,14,8,17,32,5,4582,1233,453,417,411,405,27,24,12,0]),(0,7,0,[2,23,14,20,8,17,32,11,29,5368,837,216,69,33,27,24,21,12,0]),(0,8,0,[2,32,23,20,5,11,26,8,29,5998,453,447,402,216,51,24,12,3,0]),(0,9,1,[2,5,23,20,26,32,29,8,14,6022,405,222,216,60,27,24,15,12,0]),(1,2,0,[2,23,20,26,11,32,14,8,5,4510,819,411,393,270,216,27,24,6,0]),(1,3,0,[2,20,26,23,11,32,17,14,5,4594,819,405,393,258,198,12,9,6,0]),(1,4,0,[2,23,20,26,11,32,8,29,5,5998,1374,1173,411,234,216,27,24,12,0]),(1,6,0,[2,23,20,26,11,32,14,8,17,4600,417,411,405,90,30,27,24,12,0]),(1,7,0,[2,23,26,14,20,17,32,11,5,4594,819,216,69,33,24,21,18,12,0]),(1,8,0,[2,23,20,26,11,32,8,29,5,5998,654,453,411,276,216,27,24,12,0]),(1,9,1,[2,5,23,20,26,32,29,11,14,6034,405,222,216,60,27,24,18,12,0]),(2,3,1,[20,26,23,11,8,17,14,32,29,6133,1221,453,405,393,387,192,12,3,0]),(2,4,0,[2,20,26,11,32,8,17,23,29,6088,1173,978,417,411,228,216,27,24,0]),(2,6,0,[2,23,20,26,11,32,14,8,17,4600,417,411,405,84,36,27,24,15,0]),(2,7,0,[2,26,14,20,32,11,5,8,29,5662,837,831,819,216,69,24,21,18,0]),(2,8,0,[2,20,26,11,23,8,17,29,5,3022,14,3064,264,453,417,411,258,216,27,24,0]),(2,9,1,[2,23,20,26,29,8,11,32,14,6040,405,276,228,222,216,27,24,12,0]),(3,4,1,[20,26,11,32,8,17,14,5,23,4603,978,771,429,417,411,405,216,27,24]),(3,6,0,[2,23,11,26,32,14,8,17,5,4414,819,417,411,405,84,27,24,12,0]),(3,7,0,[2,23,8,17,20,14,32,11,5,3838,819,234,93,45,42,33,27,12,0]),(3,8,1,[32,20,26,5,11,23,8,17,14,4603,429,417,411,258,216,51,27,24,0]),(3,9,0,[2,23,20,26,29,8,14,32,5,6022,618,453,405,222,216,27,24,12,0]),(4,6,0,[2,23,20,26,32,14,8,17,5,4582,1230,417,411,405,84,27,24,12,0]),(4,7,0,[2,23,20,26,32,11,8,29,5,5998,1038,837,831,216,69,27,24,12,0]),(4,8,0,[2,23,20,26,5,11,14,8,17,1534,417,411,405,216,51,27,24,12,0]),(4,9,0,[2,23,20,26,32,11,14,8,17,4600,417,411,405,216,60,27,24,12,0]),(6,7,0,[2,23,20,26,14,8,17,11,32,4600,261,234,225,219,213,27,24,12,0]),(6,8,0,[2,23,20,26,14,8,17,32,5,4582,654,453,417,411,405,27,24,12,0]),(6,9,0,[2,23,20,26,29,8,14,17,32,6112,453,417,405,222,216,27,24,12,0]),(7,8,0,[2,23,20,26,11,32,8,29,5,5998,654,453,447,276,216,27,24,12,0]),(7,9,1,[2,5,20,26,32,29,8,14,17,5734,417,405,222,216,60,27,24,12,0]),(8,9,0,[2,23,20,26,11,32,14,8,17,4600,417,411,405,276,216,27,24,12,0])]),
    (2,6,0,[2,20,26,11,5,23,32,8,17,14,4606,429,417,411,180,96,84,36,27,24,0],[(0,1,0,[2,20,26,11,5,23,32,17,14,4594,423,411,180,96,84,36,27,24,0]),(0,2,1,[2,11,26,5,23,32,8,17,29,5902,1257,417,411,168,99,72,27,24,3]),(0,3,0,[2,26,23,8,17,14,5,32,11,4414,786,549,453,405,393,387,96,3,0]),(0,4,0,[2,20,11,23,26,5,8,17,32,4558,501,489,483,429,123,96,36,24,0]),(0,5,0,[2,23,20,26,11,5,8,17,14,1534,405,393,387,84,36,27,24,3,0]),(0,7,0,[2,20,8,17,11,14,5,23,32,3838,165,96,84,45,36,33,27,24,0]),(0,8,0,[2,32,20,11,26,5,23,14,4498,429,96,51,45,36,21,3,0]),(0,9,1,[2,20,26,29,8,5,23,14,17,3046,417,144,99,96,42,36,27,24,0]),(1,2,0,[2,20,26,11,5,23,32,8,14,4510,417,411,174,96,78,30,27,24,0]),(1,3,0,[2,20,26,11,5,23,32,17,14,4594,405,393,162,96,66,18,9,6,0]),(1,4,0,[2,20,26,11,5,23,32,8,17,4558,489,411,138,96,42,36,27,24,0]),(1,5,0,[2,23,20,26,11,5,32,17,14,4594,405,393,90,84,36,27,24,6,0]),(1,7,0,[2,20,26,17,11,14,5,23,32,4594,165,96,84,45,36,33,27,24,0]),(1,8,0,[2,11,20,26,5,23,32,8,14,4510,429,411,180,96,66,27,21,18,0]),(1,9,1,[2,20,26,29,11,5,23,14,32,6034,186,144,102,90,42,36,27,24,0]),(2,3,0,[2,11,26,5,23,32,14,8,17,4414,489,483,405,156,96,60,15,12,0]),(2,4,0,[2,20,26,5,23,32,8,17,29,6070,1257,417,411,132,96,36,27,24,0]),(2,5,0,[2,23,20,26,11,32,14,8,17,4600,417,411,405,84,36,27,24,15,0]),(2,7,0,[2,20,26,11,14,5,23,32,4498,165,96,90,45,42,27,24,0]),(2,8,0,[2,11,20,26,5,23,8,17,14,1534,429,417,411,96,66,27,21,18,0]),(2,9,0,[2,20,26,29,8,23,17,5,32,6070,549,522,417,96,42,36,27,24,0]),(3,4,0,[2,5,23,26,32,8,17,14,11,4414,786,501,489,483,132,123,96,36,0]),(3,5,0,[2,20,26,11,32,8,17,14,5,4222,819,429,417,411,84,36,27,24,0]),(3,7,0,[2,8,17,11,14,5,23,32,20,3838,789,186,96,90,45,42,33,27,0]),(3,8,0,[2,32,11,26,5,23,14,8,17,4414,489,483,429,96,90,45,42,24,0]),(3,9,0,[2,20,26,29,8,23,17,14,5,3046,507,501,489,96,42,36,27,24,0]),(4,5,0,[2,20,26,11,23,32,8,17,14,4600,429,417,411,84,51,36,27,24,0]),(4,7,0,[2,20,26,11,5,23,8,17,32,4558,165,153,147,96,90,36,27,24,0]),(4,8,0,[2,20,26,11,5,23,8,17,14,1534,429,417,411,96,51,36,27,24,0]),(4,9,0,[2,20,26,11,29,8,23,14,17,3064,417,144,96,90,84,36,27,24,0]),(5,7,0,[2,20,26,11,5,8,17,14,32,4222,165,117,105,99,84,36,27,24,0]),(5,8,0,[2,20,26,11,5,23,8,17,14,1534,429,417,411,96,84,36,27,24,0]),(5,9,0,[2,20,26,11,5,14,8,17,32,4222,549,417,411,144,84,36,27,24,0]),(7,8,0,[2,20,26,11,5,23,32,14,4498,429,180,96,84,36,27,24,0]),(7,9,1,[2,20,26,29,8,5,14,11,17,2686,417,147,144,96,42,36,27,24,0]),(8,9,0,[2,20,26,11,5,23,32,8,17,4558,417,411,180,96,84,36,27,24,0])])
  ]
def cert7 : List (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List ℕ)) :=
  [
    (2,7,0,[2,20,26,14,5,23,32,11,8,29,6046,810,804,216,165,96,93,45,27,24,0],[(0,1,0,[2,20,26,14,5,23,32,11,8,4510,804,216,159,96,87,39,27,24,0]),(0,2,0,[2,20,14,5,23,32,11,8,29,5278,921,915,216,153,96,81,33,24,0]),(0,3,1,[20,2,23,14,32,11,5,8,29,5278,786,780,258,192,165,117,99,3,0]),(0,4,0,[2,20,5,23,26,32,11,8,29,5998,810,804,216,117,114,96,45,24,0]),(0,5,0,[2,23,14,20,26,32,11,5,4498,282,216,69,27,24,21,3,0]),(0,6,0,[2,20,26,14,5,23,32,8,29,6022,810,804,165,96,93,45,27,24,0]),(0,8,0,[2,32,20,5,23,26,8,29,11,5998,216,165,159,114,96,51,24,3,0]),(0,9,0,[2,20,26,23,5,11,29,8,32,5998,357,345,339,147,99,96,27,24,0]),(1,2,0,[2,20,26,14,5,23,32,11,29,6034,798,216,153,96,81,33,27,24,0]),(1,3,0,[2,20,26,14,5,23,32,11,29,6034,786,198,165,96,69,21,9,6,0]),(1,4,0,[2,20,26,5,23,32,11,14,8,4510,804,318,216,117,96,45,27,24,0]),(1,5,0,[2,23,26,14,20,32,11,8,5,4510,819,804,216,69,24,21,18,6,0]),(1,6,0,[2,20,26,11,14,5,23,32,8,4510,804,165,96,90,45,30,27,24,0]),(1,8,0,[2,20,26,29,23,11,14,5,8,2974,32,6034,159,282,237,216,96,42,27,24,0]),(1,9,0,[2,20,26,23,11,8,5,32,14,4510,360,357,330,222,216,96,27,24,0]),(2,3,0,[2,20,14,5,23,32,11,8,29,5278,786,780,210,165,96,69,21,18,0]),(2,4,0,[2,20,26,5,23,32,11,8,29,5998,885,879,216,117,96,45,27,24,0]),(2,5,0,[2,26,14,20,32,11,5,8,29,5662,837,831,819,216,69,24,21,18,0]),(2,6,0,[2,20,26,11,14,5,23,32,4498,165,96,90,45,42,27,24,0]),(2,8,0,[2,20,26,8,29,23,11,14,5,2974,282,237,216,96,42,36,27,24,0]),(2,9,0,[2,20,26,23,11,5,32,14,4498,360,357,330,216,96,27,24,0]),(3,4,1,[20,26,14,23,32,11,5,8,29,6043,810,804,771,216,117,99,45,27,24]),(3,5,1,[23,26,14,20,32,5,11,8,29,6043,810,804,216,93,69,24,21,18,0]),(3,6,0,[2,11,26,14,5,23,32,8,29,5854,933,927,165,96,90,45,27,24,0]),(3,8,0,[2,32,8,29,23,26,14,11,5,5854,282,234,117,114,96,42,36,24,0]),(3,9,0,[2,20,26,23,14,32,29,8,5,6022,330,222,216,165,117,96,27,24,0]),(4,5,0,[2,20,26,14,23,32,11,8,29,6040,810,804,216,69,51,45,27,24,0]),(4,6,0,[2,20,26,14,5,23,32,8,29,6022,810,804,165,96,90,45,27,24,0]),(4,8,0,[2,20,26,14,5,23,8,29,11,2974,216,165,159,96,51,45,27,24,0]),(4,9,0,[2,20,26,14,23,11,29,8,32,6040,357,345,339,147,96,45,27,24,0]),(5,6,0,[2,20,26,14,5,23,11,32,4498,165,120,99,93,45,27,24,0]),(5,8,0,[2,20,26,14,5,23,8,29,11,2974,216,165,159,96,93,45,27,24,0]),(5,9,0,[2,20,26,14,5,11,29,8,32,5662,357,345,339,147,93,45,27,24,0]),(6,8,0,[2,20,26,14,5,23,32,11,4498,234,165,96,93,45,27,24,0]),(6,9,0,[2,20,26,14,5,23,32,29,8,6022,222,216,165,96,93,45,27,24,0]),(8,9,0,[2,20,26,14,5,23,32,11,4498,216,165,96,93,45,27,24,0])]),
    (2,8,0,[2,17,29,20,26,23,11,5,14,8,3070,411,360,258,210,96,27,24,18,12,0],[(0,1,0,[2,17,29,20,26,23,11,14,8,3064,420,360,216,96,27,24,15,12,0]),(0,2,0,[2,17,29,20,23,11,26,14,8,3064,531,360,225,216,96,24,9,3,0]),(0,3,0,[2,26,17,29,23,11,5,8,14,2878,597,387,258,210,96,18,12,3,0]),(0,4,0,[2,17,29,20,23,26,11,8,5,3022,621,420,210,123,96,24,18,12,0]),(0,5,0,[2,23,17,29,20,26,11,5,8,3022,387,258,210,27,24,18,12,3,0]),(0,6,0,[2,17,29,20,26,23,8,14,5,3046,477,429,411,96,27,21,18,12,0]),(0,7,0,[2,17,29,20,8,23,11,14,5,2302,258,237,210,96,27,24,18,12,0]),(0,9,0,[2,17,29,8,20,26,23,5,11,3022,147,99,96,27,24,21,18,12,0]),(1,2,0,[2,29,20,26,23,11,5,14,8,2974,411,360,246,198,96,27,24,6,0]),(1,3,0,[2,20,26,17,29,23,11,5,14,3058,342,258,198,96,18,12,9,6,0]),(1,4,0,[2,17,20,26,23,5,11,14,8,1534,411,318,216,210,96,27,24,12,0]),(1,5,0,[2,23,17,20,26,11,14,8,29,3064,453,411,270,216,27,24,12,6,0]),(1,6,0,[2,17,11,20,26,5,23,14,8,1534,411,174,96,66,27,21,18,12,0]),(1,7,0,[2,17,20,26,29,23,11,14,5,3058,282,237,216,96,42,27,24,12,0]),(1,9,1,[2,17,29,20,26,5,23,14,11,3058,147,144,102,96,27,24,18,12,0]),(2,3,0,[2,17,29,23,11,26,5,8,14,2878,597,396,258,213,210,96,18,12,0]),(2,4,0,[2,20,26,23,5,11,8,17,29,3022,501,417,411,216,210,96,27,24,0]),(2,5,0,[2,20,26,11,23,8,17,29,5,3022,14,3064,264,453,417,411,258,216,27,24,0]),(2,6,0,[2,11,20,26,5,23,8,17,14,1534,429,417,411,96,66,27,21,18,0]),(2,7,0,[2,20,26,8,29,23,11,14,5,2974,282,237,216,96,42,36,27,24,0]),(2,9,1,[2,17,29,20,26,5,14,11,8,2686,222,147,144,96,27,24,18,12,0]),(3,4,0,[2,17,29,23,26,11,20,5,14,3058,312,234,213,210,123,96,18,12,0]),(3,5,0,[2,17,29,20,26,11,5,14,8,2686,411,264,258,210,27,24,18,12,0]),(3,6,0,[2,17,29,11,26,5,23,14,8,2878,411,168,96,90,27,24,18,12,0]),(3,7,0,[2,17,29,8,23,11,20,14,5,2302,258,237,213,210,96,27,18,12,0]),(3,9,0,[2,17,29,20,26,8,23,11,5,3022,258,210,96,42,27,24,18,12,0]),(4,5,0,[2,17,29,20,26,23,11,14,8,3064,411,264,210,51,27,24,18,12,0]),(4,6,0,[2,17,29,20,26,5,23,14,8,3046,411,168,96,66,27,24,18,12,0]),(4,7,0,[2,17,29,20,26,23,8,11,5,3022,282,210,147,96,27,24,18,12,0]),(4,9,0,[2,17,29,20,26,8,23,14,11,3064,147,144,96,66,27,24,18,12,0]),(5,6,0,[2,17,29,20,26,23,11,14,8,3064,411,168,120,99,27,24,18,12,0]),(5,7,1,[8,17,29,23,20,26,11,14,5,3067,282,237,234,123,120,96,42,33,27]),(5,9,0,[2,17,29,20,26,5,14,11,8,2686,162,147,144,96,27,24,18,12,0]),(6,7,0,[2,17,29,20,26,23,8,11,14,3064,237,234,219,96,27,24,18,12,0]),(6,9,1,[2,17,8,20,26,5,14,11,23,1534,291,147,144,96,27,24,18,12,0]),(7,9,0,[2,17,29,20,26,23,11,5,14,3058,360,258,210,96,27,24,18,12,0])]),
    (2,9,1,[2,20,26,5,23,14,11,29,8,32,6046,372,222,216,147,144,108,96,27,24,0],[(0,1,0,[2,20,26,5,23,14,29,11,8,2974,339,228,216,144,108,96,39,24,0]),(0,2,0,[2,20,26,5,23,14,29,8,32,6022,537,222,216,144,99,96,27,24,0]),(0,3,0,[2,26,5,23,14,11,32,29,17,5938,729,723,549,531,144,108,96,3,0]),(0,4,0,[2,20,5,11,23,29,8,26,32,5998,501,498,222,216,108,99,96,24,0]),(0,5,0,[2,5,23,20,26,11,29,8,14,2974,405,222,216,51,39,24,15,3,0]),(0,6,0,[2,20,26,5,23,14,29,8,17,3046,537,153,147,144,108,96,39,24,0]),(0,7,0,[2,20,23,14,5,11,32,29,8,5278,222,216,165,147,93,45,27,24,0]),(0,8,0,[2,32,17,29,20,11,5,23,14,5362,144,108,96,51,24,21,15,3,0]),(1,2,0,[2,20,26,5,23,14,11,29,32,6034,366,216,147,144,102,96,27,24,0]),(1,3,0,[2,20,26,5,23,14,11,8,29,2974,339,198,147,144,108,96,21,18,0]),(1,4,0,[2,20,26,5,23,29,11,8,32,5998,330,297,228,216,108,96,27,24,0]),(1,5,0,[2,23,20,26,29,11,8,5,32,5998,282,276,249,228,216,27,24,18,0]),(1,6,0,[2,20,26,8,11,5,23,14,32,4510,186,144,108,90,42,30,27,24,0]),(1,7,0,[2,20,26,14,5,23,11,32,29,6034,216,165,147,108,93,45,27,24,0]),(1,8,0,[2,29,20,26,5,23,14,11,32,6034,372,147,144,108,96,27,24,18,0]),(2,3,0,[2,20,26,5,14,11,29,8,32,5662,348,345,339,147,144,96,15,12,0]),(2,4,1,[2,20,26,14,11,23,29,8,17,3064,681,297,291,108,99,96,39,36,12]),(2,5,0,[2,23,20,26,29,8,11,32,14,6040,405,276,228,222,216,27,24,12,0]),(2,6,0,[2,20,26,11,5,23,14,32,4498,180,144,111,84,36,27,24,0]),(2,7,0,[2,20,26,14,5,11,32,29,8,5662,222,216,165,147,93,45,27,24,0]),(2,8,0,[2,17,29,20,26,5,14,11,8,2686,222,147,144,96,27,24,18,12,0]),(3,4,0,[2,5,23,32,26,14,20,11,4498,507,504,501,498,324,108,96,0]),(3,5,0,[2,20,26,11,32,5,14,29,17,5746,654,648,429,411,276,228,39,36,0]),(3,6,0,[2,29,8,11,26,5,23,14,32,5854,180,144,108,84,39,36,30,24,0]),(3,7,0,[2,23,20,14,5,11,32,29,8,5278,345,339,189,147,93,45,42,27,0]),(3,8,0,[2,32,17,29,14,5,23,11,26,5938,237,147,108,96,72,42,36,24,0]),(4,5,0,[2,20,26,14,11,29,8,32,23,6040,411,276,222,216,51,48,27,24,0]),(4,6,0,[2,20,26,5,23,29,8,32,14,6022,429,180,153,147,108,84,27,24,0]),(4,7,0,[2,20,26,5,23,11,32,29,8,5998,222,216,165,147,108,93,27,24,0]),(4,8,0,[2,20,26,14,11,5,23,29,8,2974,222,216,108,96,51,48,27,24,0]),(5,6,0,[2,20,26,23,11,29,8,32,14,6040,429,180,153,147,132,111,27,24,0]),(5,7,0,[2,20,26,5,14,11,32,29,8,5662,222,216,165,147,117,99,27,24,0]),(5,8,0,[2,20,26,5,14,11,29,8,23,2974,354,222,216,147,144,96,27,24,0]),(6,7,0,[2,20,26,5,23,14,11,29,17,3058,345,339,147,144,108,96,27,24,0]),(6,8,0,[2,20,26,5,23,14,11,32,4498,192,147,144,108,96,27,24,0]),(7,8,0,[2,20,26,5,23,14,11,29,8,2974,222,216,147,144,108,96,27,24,0])])
  ]
def cert8 : List (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List ℕ)) :=
  [
    (3,4,0,[2,23,26,5,14,32,8,17,29,11,5950,978,786,489,483,324,312,228,123,96,0],[(0,1,0,[2,23,26,5,14,32,17,8,4390,696,483,324,312,228,123,96,0]),(0,2,0,[2,23,14,5,32,8,17,29,20,5350,969,777,702,696,513,417,312,96,0]),(0,3,0,[2,23,26,5,8,17,32,29,11,5902,978,786,501,489,483,405,99,96,0]),(0,5,0,[2,23,26,5,8,17,14,32,4390,429,405,393,387,228,27,3,0]),(0,6,0,[2,23,26,5,8,17,14,32,29,5926,786,525,501,489,483,429,123,96,0]),(0,7,0,[2,5,23,8,17,14,32,29,11,5182,978,786,141,117,105,99,96,45,0]),(0,8,0,[2,32,17,29,23,20,5,14,8,5350,483,312,228,213,96,21,15,3,0]),(0,9,0,[2,23,5,14,32,26,11,8,29,5854,699,696,507,498,324,312,99,96,0]),(1,2,0,[2,23,26,5,14,32,8,29,11,5854,966,774,483,318,312,222,123,96,0]),(1,3,0,[2,23,26,5,14,32,8,17,4390,489,483,306,294,210,105,96,0]),(1,5,0,[2,23,26,14,5,32,17,29,20,6106,1353,1161,393,234,228,222,33,6,0]),(1,6,0,[2,5,23,26,14,32,8,17,11,4414,786,489,483,138,126,123,96,42,0]),(1,7,0,[2,5,23,17,26,14,32,29,20,6106,1065,873,141,117,114,105,96,45,0]),(1,8,0,[2,29,23,26,11,20,5,14,32,6034,324,312,228,213,210,123,96,18,0]),(1,9,0,[2,23,26,5,8,14,32,17,4390,702,324,312,234,228,123,96,0]),(2,3,0,[2,23,5,32,8,17,29,20,11,5326,26,6070,1446,1449,1257,489,483,300,204,96,0]),(2,5,1,[23,2,26,14,5,8,17,29,11,2878,978,786,393,387,228,216,27,12,0]),(2,6,0,[2,5,23,26,32,8,17,14,11,4414,786,501,489,483,132,123,96,36,0]),(2,7,1,[2,8,17,23,5,32,29,11,20,5326,981,978,786,324,228,108,105,99,12]),(2,8,0,[2,17,29,23,26,11,20,5,14,3058,312,234,213,210,123,96,18,12,0]),(2,9,0,[2,20,23,5,26,29,8,14,17,3046,489,312,234,228,123,108,96,36,0]),(3,5,0,[2,26,14,32,8,17,29,11,20,5752,981,978,786,417,411,228,216,27,0]),(3,6,0,[2,5,23,14,26,32,8,17,29,5926,786,489,483,132,123,120,96,36,0]),(3,7,0,[2,5,23,8,17,32,29,11,20,5326,981,978,786,141,129,123,96,45,0]),(3,8,1,[32,17,29,23,26,11,20,5,14,6127,312,228,213,210,123,96,18,12,0]),(3,9,0,[2,20,23,29,8,17,26,14,11,3064,507,501,498,489,234,228,96,36,0]),(5,6,0,[2,23,14,26,32,5,8,17,29,5926,786,489,483,429,132,123,120,99,0]),(5,7,0,[2,8,17,26,14,32,5,29,11,5566,978,786,228,141,117,114,105,99,0]),(5,8,1,[32,17,29,23,26,11,20,5,14,6127,312,234,213,210,123,96,18,12,0]),(5,9,1,[2,20,23,26,29,8,14,32,17,6112,489,324,312,234,228,123,96,36,0]),(6,7,0,[2,23,26,5,8,17,14,32,29,5926,786,330,309,297,291,234,123,96,0]),(6,8,0,[2,23,26,11,20,5,8,17,14,1534,501,489,483,234,213,210,123,96,0]),(6,9,0,[2,23,26,29,8,5,17,14,32,5926,525,501,489,429,234,228,123,96,0]),(7,8,0,[2,23,26,5,14,32,8,29,20,6022,681,489,483,324,312,228,123,96,0]),(7,9,0,[2,23,26,5,14,32,20,11,4498,507,504,324,312,228,123,96,0]),(8,9,0,[2,23,26,5,14,32,8,17,4390,489,483,324,312,228,123,96,0])]),
    (3,5,1,[23,20,26,11,5,8,17,14,32,29,6139,810,453,405,393,387,276,216,27,24,0],[(0,1,0,[23,20,26,11,5,17,14,32,29,6127,1155,447,399,387,276,216,27,24,0]),(0,2,0,[23,20,26,11,14,32,5,8,29,6043,1209,1203,465,441,393,216,27,24,0]),(0,3,1,[20,23,11,5,8,17,14,32,29,5371,786,453,405,393,387,252,192,3,0]),(0,4,0,[23,20,11,8,17,26,32,5,29,6091,810,429,405,402,393,387,216,24,0]),(0,6,0,[23,20,26,8,17,14,32,5,29,6115,810,477,453,405,393,387,27,24,0]),(0,7,0,[23,8,17,14,20,32,5,11,29,5371,777,216,93,69,24,21,9,3,0]),(0,8,0,[23,20,11,26,5,8,29,32,14,6043,621,609,393,387,276,237,216,24,0]),(0,9,0,[23,5,20,26,11,29,8,17,32,6091,645,633,249,243,51,27,24,3,0]),(1,2,0,[23,20,26,11,5,8,14,32,29,6043,798,441,393,387,270,216,27,24,0]),(1,3,0,[23,20,26,11,5,8,17,14,29,3067,786,405,393,387,258,198,9,6,0]),(1,4,0,[23,20,26,11,5,8,17,32,29,6091,1161,405,393,387,234,216,27,24,0]),(1,6,0,[23,20,26,11,5,8,17,14,32,4603,453,405,393,387,90,30,27,24,0]),(1,7,0,[23,17,26,14,20,32,5,11,29,6127,777,216,93,69,24,21,18,9,0]),(1,8,0,[23,20,26,29,11,5,8,32,14,6043,621,609,387,276,216,42,27,24,0]),(1,9,1,[5,23,20,26,14,11,32,29,17,6127,393,216,60,51,48,27,24,6,0]),(2,3,0,[23,20,26,11,5,8,17,14,29,3067,786,405,393,387,252,204,15,12,0]),(2,4,0,[23,20,26,11,5,8,17,32,29,6091,1161,405,393,387,228,216,27,24,0]),(2,6,0,[23,20,26,11,5,8,17,14,32,4603,453,405,393,387,84,36,27,24,0]),(2,7,0,[23,26,14,20,32,5,11,8,29,6043,810,804,216,93,69,24,21,18,0]),(2,8,0,[23,20,26,17,29,11,5,8,14,3067,621,387,282,216,42,36,27,24,0]),(2,9,0,[23,5,20,26,32,11,29,8,17,6091,393,234,228,216,60,27,24,12,0]),(3,4,1,[23,20,26,11,8,17,32,14,29,6133,810,429,405,393,387,216,27,24,3]),(3,6,0,[23,11,26,5,8,17,14,32,29,5947,1161,453,405,393,387,84,27,24,0]),(3,7,0,[23,8,17,20,14,5,11,29,32,5371,993,810,234,93,45,42,33,27,0]),(3,8,0,[23,32,17,29,11,26,5,8,14,5947,405,387,282,237,234,42,36,24,0]),(3,9,1,[5,20,26,14,11,32,29,8,17,5755,417,249,243,60,51,48,27,24,0]),(4,6,0,[23,20,26,5,8,17,14,32,29,6115,810,453,405,393,387,84,27,24,0]),(4,7,0,[23,20,26,8,17,32,5,11,29,6091,810,216,93,69,57,51,27,24,0]),(4,8,0,[23,20,26,11,5,8,17,14,29,3067,441,405,393,387,282,216,27,24,0]),(4,9,0,[23,20,26,14,11,32,29,8,17,6133,393,249,243,60,51,48,27,24,0]),(6,7,0,[23,20,26,8,17,14,11,32,5,4603,282,261,234,213,201,195,27,24,0]),(6,8,0,[23,20,26,11,5,8,17,14,32,4603,453,405,393,387,282,234,27,24,0]),(6,9,0,[23,20,26,29,8,17,14,32,5,6115,477,453,405,393,222,216,27,24,0]),(7,8,0,[23,20,26,11,5,8,29,32,14,6043,621,609,393,387,276,216,27,24,0]),(7,9,1,[5,20,26,14,11,32,29,8,17,5755,393,222,216,60,51,48,27,24,0]),(8,9,0,[23,20,26,11,5,8,17,14,32,4603,453,405,393,387,276,216,27,24,0])]),
    (3,6,0,[2,11,26,5,23,14,32,8,17,29,5950,786,417,411,180,168,96,84,27,24,0],[(0,1,0,[2,11,26,5,23,14,32,17,8,4414,552,411,180,168,96,84,27,24,0]),(0,2,0,[2,11,26,23,14,5,32,8,17,4414,558,552,537,465,168,96,27,24,0]),(0,3,0,[2,26,23,8,17,14,5,32,29,5926,786,549,453,405,393,387,96,3,0]),(0,4,0,[2,11,23,26,5,8,17,32,29,5902,786,501,489,483,429,123,96,24,0]),(0,5,0,[2,23,11,26,5,8,17,14,32,4414,453,405,393,387,84,27,24,3,0]),(0,7,0,[2,11,8,17,14,5,23,32,29,5182,786,165,96,84,45,33,27,24,0]),(0,8,0,[2,32,17,29,11,26,5,23,14,5938,168,96,51,45,24,21,15,3,0]),(0,9,0,[2,11,5,23,14,32,26,8,29,5854,555,552,498,180,168,96,84,24,0]),(1,2,0,[2,11,26,5,23,14,32,8,29,5854,774,411,174,168,96,78,27,24,0]),(1,3,0,[2,11,26,5,23,14,32,17,8,4414,483,393,162,150,96,66,9,6,0]),(1,4,0,[2,11,26,5,23,14,32,8,17,4414,489,411,138,126,96,42,27,24,0]),(1,5,0,[2,23,11,26,14,5,32,17,8,4414,411,393,90,84,78,27,24,6,0]),(1,7,0,[2,11,26,17,14,5,23,32,29,5938,873,165,96,84,45,33,27,24,0]),(1,8,0,[2,29,11,26,5,23,14,32,8,5854,411,180,168,96,84,27,24,18,0]),(1,9,0,[2,11,26,8,5,23,14,32,17,4414,558,180,168,96,84,30,27,24,0]),(2,3,0,[2,11,26,5,23,32,14,8,17,4414,489,483,405,156,96,60,15,12,0]),(2,4,0,[2,11,26,5,23,32,8,17,29,5902,1257,417,411,132,96,36,27,24,0]),(2,5,0,[2,23,11,26,32,14,8,17,5,4414,819,417,411,405,84,27,24,12,0]),(2,7,0,[2,11,26,14,5,23,32,8,29,5854,933,927,165,96,90,45,27,24,0]),(2,8,0,[2,17,29,11,26,5,23,14,8,2878,411,168,96,90,27,24,18,12,0]),(2,9,0,[2,11,26,29,8,23,5,32,14,5854,168,156,108,96,42,36,27,24,0]),(3,4,0,[2,5,23,14,26,32,8,17,29,5926,786,489,483,132,123,120,96,36,0]),(3,5,0,[2,11,26,14,32,8,17,29,5,5566,819,786,417,411,84,72,27,24,0]),(3,7,0,[2,8,17,11,14,5,23,32,29,5182,786,186,96,90,45,42,33,27,0]),(3,8,0,[2,11,26,5,23,32,14,8,17,4414,489,483,429,417,96,90,45,42,0]),(3,9,0,[2,29,8,23,17,26,14,5,32,5926,549,522,501,498,489,96,30,24,0]),(4,5,0,[2,11,26,23,14,32,8,17,29,5944,786,417,411,84,72,51,27,24,0]),(4,7,0,[2,11,26,5,23,8,17,32,29,5902,786,165,153,147,96,90,27,24,0]),(4,8,0,[2,11,26,5,23,8,17,14,29,2878,537,429,417,411,96,51,27,24,0]),(4,9,0,[2,11,26,29,8,23,14,32,17,5944,417,156,144,96,90,84,27,24,0]),(5,7,0,[2,11,26,5,8,17,14,32,29,5566,786,165,117,105,99,84,27,24,0]),(5,8,0,[2,11,26,5,23,8,17,14,29,2878,489,429,417,411,96,84,27,24,0]),(5,9,0,[2,11,26,5,14,32,8,17,29,5566,552,417,411,156,144,84,27,24,0]),(7,8,0,[2,11,26,5,23,14,32,8,29,5854,489,483,180,168,96,84,27,24,0]),(7,9,0,[2,11,26,5,23,14,32,29,17,5938,558,552,180,168,96,84,27,24,0]),(8,9,0,[2,11,26,5,23,14,32,8,17,4414,417,411,180,168,96,84,27,24,0])])
  ]
def cert9 : List (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List ℕ)) :=
  [
    (3,7,0,[2,8,17,20,14,5,23,32,11,29,5374,786,234,189,96,93,45,42,33,27,0],[(0,1,0,[2,17,14,5,23,32,8,29,20,5350,975,783,360,183,96,87,39,27,0]),(0,2,0,[2,14,5,23,32,8,17,29,20,5350,969,777,366,360,177,96,81,33,0]),(0,3,0,[2,8,17,14,5,23,32,29,11,5182,978,786,165,96,69,21,9,3,0]),(0,4,0,[2,20,5,23,8,17,32,11,29,5326,786,234,141,129,123,96,45,42,0]),(0,5,0,[2,23,8,17,20,14,32,11,5,3838,282,234,93,45,42,33,27,3,0]),(0,6,0,[2,8,17,20,14,5,23,32,29,5350,786,189,96,93,45,42,33,27,0]),(0,8,0,[2,32,17,29,20,5,23,11,14,5362,237,234,96,51,42,21,15,3,0]),(0,9,0,[2,23,20,5,11,29,8,17,32,5326,378,366,345,339,147,99,42,27,0]),(1,2,0,[2,8,20,14,5,23,32,11,29,5278,774,222,177,96,81,33,30,27,0]),(1,3,0,[2,17,20,14,5,23,32,11,29,5362,786,210,165,96,69,21,18,9,0]),(1,4,1,[2,17,20,14,23,8,11,5,29,2302,786,771,234,123,99,45,42,33,6]),(1,5,0,[2,23,8,17,20,14,32,11,5,3838,819,234,93,45,42,33,27,6,0]),(1,6,0,[2,8,17,11,14,5,23,32,20,3838,789,186,96,90,45,42,33,27,0]),(1,8,0,[2,29,8,23,11,20,32,14,5,5278,258,237,225,213,210,96,27,18,0]),(1,9,1,[2,23,17,20,14,5,11,32,29,5362,339,156,147,93,45,42,33,27,0]),(2,3,0,[2,20,14,5,23,32,11,8,29,5278,786,780,210,165,96,69,21,18,0]),(2,4,1,[2,20,14,23,8,17,11,5,29,2302,786,771,234,129,123,99,45,42,12]),(2,5,0,[2,23,8,17,20,14,32,11,5,3838,819,234,93,45,42,33,27,12,0]),(2,6,0,[2,8,17,11,14,5,23,32,20,3838,789,186,96,90,45,42,33,27,0]),(2,8,0,[2,17,29,8,23,11,20,14,5,2302,258,237,213,210,96,27,18,12,0]),(2,9,1,[2,23,20,14,5,11,32,29,8,5278,345,339,189,147,93,45,42,27,0]),(3,4,0,[2,5,23,8,17,32,29,11,20,5326,981,978,786,141,129,123,96,45,0]),(3,5,0,[2,8,17,20,14,32,11,29,5,4990,819,786,234,93,45,42,33,27,0]),(3,6,0,[2,8,17,11,14,5,23,32,29,5182,786,186,96,90,45,42,33,27,0]),(3,8,1,[32,17,29,8,20,14,5,23,11,5371,210,96,51,45,42,27,18,12,0]),(3,9,1,[2,8,17,20,14,5,11,32,29,4990,339,156,147,93,45,42,33,27,0]),(4,5,0,[2,8,17,20,14,23,32,11,29,5368,786,234,93,51,45,42,33,27,0]),(4,6,0,[2,8,17,20,14,5,23,32,29,5350,786,186,96,90,45,42,33,27,0]),(4,8,1,[32,17,29,8,5,23,11,20,14,5371,237,213,210,96,93,36,18,12,0]),(4,9,0,[2,8,17,20,14,23,11,32,29,5368,339,156,147,96,45,42,33,27,0]),(5,6,0,[2,8,17,20,14,5,23,11,32,3838,186,138,99,93,45,42,33,27,0]),(5,8,1,[32,17,29,8,5,23,20,14,11,5371,210,141,138,96,51,36,18,12,0]),(5,9,0,[2,8,17,20,14,5,11,32,29,4990,339,156,147,93,45,42,33,27,0]),(6,8,0,[2,8,17,20,14,5,23,32,11,3838,210,189,96,93,45,42,33,27,0]),(6,9,0,[2,8,17,20,14,5,23,32,29,5350,339,189,96,93,45,42,33,27,0]),(8,9,0,[2,8,17,20,14,5,23,32,11,3838,234,189,96,93,45,42,33,27,0])]),
    (3,8,0,[2,32,17,29,23,11,26,5,8,14,5950,501,420,282,237,234,96,42,36,24,0],[(0,1,0,[2,32,17,23,26,8,14,5,4390,651,495,420,231,96,36,24,0]),(0,2,1,[2,17,29,23,11,5,8,26,32,5902,609,486,408,270,222,96,30,24,0]),(0,3,1,[32,2,17,29,23,11,5,8,14,5182,501,396,258,210,99,18,12,3,0]),(0,4,0,[2,32,17,29,23,11,8,26,5,5902,609,498,420,234,96,42,36,24,0]),(0,5,0,[2,23,32,17,29,11,5,8,14,5182,405,387,282,234,42,36,24,3,0]),(0,6,0,[2,32,17,29,26,23,8,14,5,5926,465,429,420,96,45,42,36,24,0]),(0,7,0,[2,32,17,29,23,8,14,11,5,5182,273,234,117,99,96,42,36,24,0]),(0,9,0,[2,32,17,29,23,5,11,26,8,5902,345,267,147,99,96,42,36,24,0]),(1,2,0,[2,32,29,23,11,26,5,8,14,5854,489,483,270,225,222,96,30,24,0]),(1,3,0,[2,29,23,11,26,5,8,32,14,5854,597,585,483,258,213,210,96,18,0]),(1,4,1,[2,29,23,11,26,8,17,14,32,5944,609,501,489,483,237,234,99,42,6]),(1,5,1,[23,2,29,11,26,5,8,32,14,5854,621,609,387,282,237,234,42,6,0]),(1,6,0,[2,32,17,11,26,5,23,8,14,4414,429,420,96,90,45,42,36,24,0]),(1,7,0,[2,32,17,29,23,26,14,11,5,5938,270,234,117,114,96,42,36,24,0]),(1,9,1,[2,32,17,29,14,5,23,11,26,5938,237,147,102,96,72,42,36,24,0]),(2,3,0,[2,17,29,23,11,26,5,8,14,2878,597,396,258,213,210,96,18,12,0]),(2,4,1,[2,17,29,23,11,26,8,14,5,2878,606,501,420,237,234,99,42,36,12]),(2,5,1,[23,2,17,29,11,26,5,8,14,2878,621,387,282,237,234,42,36,12,0]),(2,6,0,[2,32,11,26,5,23,14,8,17,4414,489,483,429,96,90,45,42,24,0]),(2,7,0,[2,32,8,29,23,26,14,11,5,5854,282,234,117,114,96,42,36,24,0]),(2,9,1,[2,32,17,29,14,5,23,11,26,5938,237,147,108,96,72,42,36,24,0]),(3,4,1,[32,17,29,23,2,11,26,8,14,5944,621,420,237,234,120,99,42,36,24]),(3,5,1,[23,32,17,29,11,26,5,8,14,5947,405,387,282,237,234,42,36,24,0]),(3,6,0,[2,11,26,5,23,32,14,8,17,4414,489,483,429,417,96,90,45,42,0]),(3,7,1,[32,17,29,8,26,14,2,11,5,5566,282,234,120,117,114,99,42,36,24]),(3,9,1,[2,32,17,29,5,14,11,26,8,5566,345,237,147,144,96,42,36,24,0]),(4,5,0,[2,32,17,29,23,11,26,8,14,5944,621,420,237,234,51,42,36,24,0]),(4,6,0,[2,32,17,29,5,23,8,26,14,5926,501,498,420,96,90,42,36,24,0]),(4,7,0,[2,32,17,29,23,8,11,26,5,5902,270,237,234,147,96,42,36,24,0]),(4,9,0,[2,32,17,29,14,8,23,11,26,5944,237,147,96,90,72,42,36,24,0]),(5,6,1,[2,11,26,5,23,32,14,8,17,4414,489,483,429,417,96,90,45,42,3]),(5,7,0,[2,32,17,29,8,26,14,11,5,5566,282,234,117,114,99,42,36,24,0]),(5,9,0,[2,32,17,29,5,14,11,26,8,5566,345,237,147,144,96,42,36,24,0]),(6,7,0,[2,32,17,29,23,11,14,5,8,5182,291,270,237,234,96,42,36,24,0]),(6,9,1,[2,32,17,8,14,5,11,26,23,4414,291,237,147,96,72,42,36,24,0]),(7,9,1,[2,32,17,8,14,5,11,26,29,5566,339,267,147,96,72,42,36,24,0])]),
    (3,9,1,[2,20,26,5,14,11,32,29,8,17,5758,417,345,339,156,147,144,96,27,24,0],[(0,1,0,[2,20,26,5,14,32,11,8,17,4222,411,339,216,156,144,96,27,24,0]),(0,2,0,[2,20,26,5,14,11,32,8,17,4222,750,744,561,216,144,96,27,24,0]),(0,3,1,[20,2,5,11,14,29,8,32,17,4990,726,348,345,339,336,147,99,3,0]),(0,4,0,[2,20,5,11,26,29,8,17,32,5710,525,513,297,291,123,99,96,24,0]),(0,5,0,[2,5,20,26,11,29,8,17,14,2686,429,417,249,243,51,27,24,3,0]),(0,6,0,[2,20,26,5,14,29,8,32,17,5734,417,156,153,147,144,96,27,24,0]),(0,7,0,[2,20,8,17,14,5,11,32,29,4990,339,156,147,93,45,33,27,24,0]),(0,8,0,[2,32,17,8,20,11,5,14,26,4222,237,144,96,51,24,21,15,3,0]),(1,2,0,[2,20,26,5,14,11,29,32,8,5662,411,366,339,147,144,96,27,24,0]),(1,3,0,[2,20,26,5,14,11,32,29,17,5746,393,339,156,147,144,96,9,6,0]),(1,4,0,[2,20,26,5,11,8,14,32,17,4222,513,330,318,297,216,96,27,24,0]),(1,5,0,[2,20,26,11,8,14,5,32,17,4222,417,282,276,270,249,216,27,24,0]),(1,6,0,[2,20,26,11,5,14,8,32,17,4222,417,156,153,144,90,30,27,24,0]),(1,7,0,[2,20,26,17,14,5,11,32,29,5746,339,156,147,93,45,33,27,24,0]),(1,8,0,[2,8,20,26,29,5,14,11,32,5662,156,147,144,96,42,27,24,18,0]),(2,3,0,[2,20,26,5,14,11,29,8,32,5662,348,345,339,147,144,96,15,12,0]),(2,4,1,[2,20,26,14,11,5,29,8,17,2686,513,297,291,108,99,96,39,36,12]),(2,5,0,[2,5,20,26,32,11,8,17,14,4222,429,417,411,216,60,27,24,12,0]),(2,6,0,[2,20,26,11,5,14,32,8,17,4222,417,411,180,144,84,36,27,24,0]),(2,7,0,[2,20,26,14,5,11,32,29,8,5662,345,339,189,147,93,45,27,24,0]),(2,8,0,[2,17,8,20,26,29,5,14,11,2686,147,144,96,42,27,24,18,12,0]),(3,4,1,[2,20,26,14,11,32,29,8,17,5752,417,297,291,108,99,96,27,24,12]),(3,5,1,[5,20,26,14,11,32,29,8,17,5755,417,249,243,60,51,48,27,24,0]),(3,6,1,[20,26,29,8,17,14,2,5,32,5734,549,477,453,429,417,153,147,27,24]),(3,7,0,[2,8,17,20,14,5,11,32,29,4990,339,156,147,93,45,42,33,27,0]),(3,8,0,[2,32,17,29,5,14,11,26,8,5566,345,237,147,144,96,42,36,24,0]),(4,5,0,[2,20,26,14,11,32,29,8,17,5752,417,249,243,60,51,48,27,24,0]),(4,6,0,[2,20,26,5,29,8,14,32,17,5734,417,180,168,153,147,84,27,24,0]),(4,7,0,[2,20,26,5,11,8,17,32,29,5710,339,189,177,171,147,93,27,24,0]),(4,8,1,[32,17,8,29,2,5,14,11,26,5566,171,147,144,96,60,42,18,12,0]),(5,6,0,[2,20,26,11,29,8,14,32,17,5752,417,180,168,153,147,120,27,24,0]),(5,7,0,[2,20,26,5,8,17,14,11,32,4222,189,147,141,129,123,99,27,24,0]),(5,8,1,[32,17,8,29,14,11,5,20,26,5755,123,120,96,51,48,42,18,12,0]),(6,7,0,[2,20,26,5,14,11,32,8,17,4222,225,219,156,147,144,96,27,24,0]),(6,8,0,[2,20,26,5,14,11,32,17,8,4222,210,204,156,147,144,96,27,24,0]),(7,8,0,[2,20,26,5,14,11,32,29,8,5662,345,339,156,147,144,96,27,24,0])])
  ]
def cert10 : List (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List ℕ)) :=
  [
    (4,5,0,[2,20,26,23,11,14,32,8,17,29,6136,786,417,411,276,264,216,51,27,24,0],[(0,1,0,[2,20,26,23,11,14,32,17,8,4600,648,411,276,264,216,51,27,24,0]),(0,2,0,[2,20,26,11,14,32,8,17,29,5752,777,654,648,441,264,216,27,24,0]),(0,3,0,[2,26,8,17,14,32,29,11,23,5944,1026,978,786,453,405,393,387,3,0]),(0,4,0,[2,23,20,26,11,8,17,32,29,6088,786,405,393,387,216,27,24,3,0]),(0,6,0,[2,20,26,23,8,17,14,32,29,6112,786,453,429,417,411,51,27,24,0]),(0,7,0,[2,20,8,17,14,32,11,29,23,5368,1026,786,216,69,45,33,27,24,0]),(0,8,0,[2,32,17,29,20,23,11,26,14,6124,264,237,216,51,24,21,15,3,0]),(0,9,0,[2,20,26,11,29,8,14,32,23,6040,411,276,264,249,243,51,27,24,0]),(1,2,0,[2,20,26,23,11,14,32,8,29,6040,774,411,270,264,216,51,27,24,0]),(1,3,0,[2,20,26,23,11,14,32,17,8,4600,435,393,258,246,198,51,9,6,0]),(1,4,0,[2,23,20,26,11,14,32,17,8,4600,411,393,234,222,216,27,24,9,0]),(1,6,0,[2,20,26,11,23,14,32,8,17,4600,417,411,90,78,51,30,27,24,0]),(1,7,0,[2,20,26,17,14,23,32,11,29,6124,810,216,69,51,45,33,27,24,0]),(1,8,0,[2,29,20,26,23,11,14,32,8,6040,411,276,264,210,51,27,24,18,0]),(1,9,0,[2,20,26,23,11,8,14,32,17,4600,633,276,264,222,216,51,27,24,0]),(2,3,0,[2,20,26,23,11,32,14,8,17,4600,441,435,405,252,204,51,15,12,0]),(2,4,0,[2,20,26,11,32,8,17,23,29,6088,1173,978,417,411,228,216,27,24,0]),(2,6,0,[2,20,26,11,23,32,8,17,14,4600,429,417,411,84,51,36,27,24,0]),(2,7,0,[2,20,26,14,23,32,11,8,29,6040,810,804,216,69,51,45,27,24,0]),(2,8,0,[2,17,29,20,26,23,11,14,8,3064,411,264,210,51,27,24,18,12,0]),(2,9,0,[2,20,26,23,32,11,29,8,14,6040,264,234,228,216,60,51,27,24,0]),(3,4,0,[2,26,14,32,8,17,29,11,20,5752,981,978,786,417,411,228,216,27,0]),(3,6,0,[2,11,26,23,14,32,8,17,29,5944,786,417,411,84,72,51,27,24,0]),(3,7,0,[2,8,17,20,14,23,32,11,29,5368,786,234,93,51,45,42,33,27,0]),(3,8,0,[2,32,17,29,23,11,26,8,14,5944,621,420,237,234,51,42,36,24,0]),(3,9,0,[2,20,26,23,29,8,17,32,11,6088,459,453,441,222,216,51,27,24,0]),(4,6,0,[2,20,26,23,14,32,8,17,29,6112,786,417,411,84,72,51,27,24,0]),(4,7,1,[8,17,20,14,23,26,11,32,29,6133,810,276,234,75,51,45,42,33,27]),(4,8,0,[2,20,26,23,11,8,17,14,29,3064,441,429,417,411,216,51,27,24,0]),(4,9,0,[2,20,26,14,11,32,29,8,17,5752,417,249,243,60,51,48,27,24,0]),(6,7,0,[2,20,26,23,8,17,11,14,32,4600,261,237,234,225,219,51,27,24,0]),(6,8,0,[2,20,26,23,11,8,17,14,32,4600,453,429,417,411,210,51,27,24,0]),(6,9,0,[2,20,26,23,29,8,17,14,32,6112,453,429,417,222,216,51,27,24,0]),(7,8,0,[2,20,26,23,11,14,32,8,29,6040,426,420,276,264,216,51,27,24,0]),(7,9,0,[2,20,26,23,11,14,32,29,17,6124,633,627,276,264,216,51,27,24,0]),(8,9,0,[2,20,26,23,11,14,32,8,17,4600,417,411,276,264,216,51,27,24,0])]),
    (4,6,0,[2,20,26,5,23,14,32,8,17,29,6118,786,417,411,180,168,96,84,27,24,0],[(0,1,0,[2,20,26,5,23,14,32,17,8,4582,552,411,180,168,96,84,27,24,0]),(0,2,0,[2,20,26,23,14,5,32,8,17,4582,558,552,537,465,168,96,27,24,0]),(0,3,0,[2,26,23,8,17,14,5,32,29,5926,786,549,453,405,393,387,96,3,0]),(0,4,0,[2,20,23,26,5,8,17,32,29,6070,786,501,489,483,429,123,96,24,0]),(0,5,0,[2,23,20,26,5,8,17,14,32,4582,453,405,393,387,84,27,24,3,0]),(0,7,0,[2,20,8,17,14,5,23,32,29,5350,786,165,96,84,45,33,27,24,0]),(0,8,0,[2,32,17,29,20,5,23,14,8,5350,483,168,96,84,24,21,15,3,0]),(0,9,0,[2,20,26,5,23,29,8,14,32,6022,180,168,153,147,96,84,27,24,0]),(1,2,0,[2,20,26,5,23,14,32,8,29,6022,774,411,174,168,96,78,27,24,0]),(1,3,0,[2,20,26,5,23,14,32,17,8,4582,483,393,162,150,96,66,9,6,0]),(1,4,0,[2,20,26,5,23,14,32,8,17,4582,489,411,138,126,96,42,27,24,0]),(1,5,0,[2,23,20,26,14,5,32,17,8,4582,411,393,90,84,78,27,24,6,0]),(1,7,0,[2,20,26,17,14,5,23,32,29,6106,810,165,96,84,45,33,27,24,0]),(1,8,0,[2,29,20,26,5,23,14,32,8,6022,411,180,168,96,66,27,24,18,0]),(1,9,0,[2,20,26,5,8,23,14,32,17,4582,537,180,168,96,90,84,27,24,0]),(2,3,0,[2,20,26,5,23,32,14,8,17,4582,489,483,405,156,96,60,15,12,0]),(2,4,0,[2,20,26,5,23,32,8,17,29,6070,1257,417,411,132,96,36,27,24,0]),(2,5,0,[2,23,20,26,32,14,8,17,5,4582,1230,417,411,405,84,27,24,12,0]),(2,7,0,[2,20,26,14,5,23,32,8,29,6022,810,804,165,96,90,45,27,24,0]),(2,8,0,[2,17,29,20,26,5,23,14,8,3046,411,168,96,66,27,24,18,12,0]),(2,9,0,[2,20,26,29,8,23,5,14,17,3046,417,168,108,96,90,84,27,24,0]),(3,4,0,[2,5,23,14,26,32,8,17,29,5926,786,489,483,132,123,120,96,36,0]),(3,5,0,[2,20,26,14,32,8,17,29,5,5734,834,786,417,411,84,72,27,24,0]),(3,7,0,[2,8,17,20,14,5,23,32,29,5350,786,186,96,90,45,42,33,27,0]),(3,8,0,[2,32,17,29,5,23,8,26,14,5926,501,498,420,96,90,42,36,24,0]),(3,9,0,[2,20,26,29,8,23,17,14,5,3046,507,501,489,96,90,84,27,24,0]),(4,5,0,[2,20,26,23,14,32,8,17,29,6112,786,417,411,84,72,51,27,24,0]),(4,7,0,[2,20,26,5,23,8,17,32,29,6070,786,165,153,147,96,90,27,24,0]),(4,8,1,[32,17,29,5,23,2,14,26,8,5926,420,171,168,120,96,84,18,12,0]),(4,9,0,[2,20,26,29,8,23,17,14,32,6112,549,429,417,96,90,84,27,24,0]),(5,7,0,[2,20,26,5,8,17,14,32,29,5734,786,165,117,105,99,84,27,24,0]),(5,8,0,[2,20,26,5,23,8,17,14,29,3046,489,429,417,411,96,84,27,24,0]),(5,9,0,[2,20,26,5,29,8,17,14,32,5734,549,429,417,153,147,84,27,24,0]),(7,8,0,[2,20,26,5,23,14,32,8,29,6022,426,420,180,168,96,84,27,24,0]),(7,9,0,[2,20,26,5,23,14,32,29,17,6106,537,531,180,168,96,84,27,24,0]),(8,9,0,[2,20,26,5,23,14,32,8,17,4582,417,411,180,168,96,84,27,24,0])]),
    (4,7,1,[8,17,20,14,26,23,11,5,32,29,6139,810,372,276,234,147,114,45,42,33,27],[(0,1,0,[17,14,23,26,5,32,8,29,20,6115,1059,867,804,372,276,171,147,39,27]),(0,2,1,[8,20,17,26,23,11,5,32,29,6091,798,360,264,222,147,102,33,30,27]),(0,3,0,[8,17,14,26,32,5,2,23,4390,1122,1065,1026,969,114,21,9,3]),(0,4,1,[8,17,14,5,32,29,20,23,2,5350,1089,1074,1065,873,324,228,45,33,27]),(0,5,0,[8,17,14,20,23,26,11,5,29,3067,777,276,234,75,51,42,21,9,3]),(0,6,0,[8,17,20,14,26,23,32,29,2,6112,897,810,801,147,114,45,42,33,27]),(0,8,0,[20,5,8,29,26,23,32,11,14,6043,237,234,225,147,114,105,99,51,42]),(0,9,0,[2,23,20,5,26,11,29,8,2926,345,339,147,114,99,42,27,3]),(1,2,0,[8,20,14,26,23,11,5,32,29,6043,798,366,270,222,147,102,33,30,27]),(1,3,0,[17,20,14,8,23,26,11,5,32,4603,354,258,210,153,147,99,21,18,9]),(1,4,1,[17,20,14,23,26,5,11,32,29,6127,810,324,234,228,114,99,45,42,33]),(1,5,0,[17,26,14,8,20,23,11,5,32,4603,282,276,234,57,42,27,21,18,9]),(1,6,0,[8,17,11,14,5,23,26,32,20,4603,873,186,171,147,90,45,42,33,27]),(1,8,0,[8,29,23,26,32,11,14,5,20,6043,297,258,237,234,225,171,147,42,27]),(1,9,1,[2,23,17,20,14,5,26,11,32,4594,156,147,114,99,45,42,33,27,3]),(2,3,0,[20,14,8,17,23,11,5,32,29,5371,786,348,252,210,147,105,99,21,18]),(2,4,0,[8,17,5,32,29,20,23,2,11,5326,26,6070,1062,1089,1074,1065,873,324,228,33,27]),(2,5,0,[26,14,8,17,20,11,32,5,23,4603,1026,819,276,234,42,33,27,21,18]),(2,6,0,[8,17,11,14,5,23,26,32,29,5947,873,180,171,147,84,45,42,33,27]),(2,8,0,[8,17,29,23,26,11,14,5,2,2878,378,258,237,234,171,147,42,33,27]),(2,9,0,[8,17,2,20,23,32,26,29,5,6070,330,276,171,156,147,84,60,33,27]),(3,4,0,[8,17,26,14,5,32,29,20,2,5734,1098,1065,873,324,228,117,114,105,99]),(3,5,0,[8,17,20,14,26,11,32,5,2,4222,993,819,276,234,75,45,42,33,27]),(3,6,0,[8,17,11,14,5,26,23,32,29,5947,873,180,147,114,84,45,42,33,27]),(3,8,0,[8,29,17,26,14,23,32,11,5,5947,282,234,225,147,117,114,105,42,36]),(3,9,1,[2,8,17,20,14,5,11,32,26,4222,171,156,147,99,45,42,33,27,3]),(4,5,0,[8,17,20,14,23,26,11,32,29,6133,810,276,234,75,51,45,42,33,27]),(4,6,0,[8,17,20,14,5,26,23,32,29,6115,810,180,147,114,84,45,42,33,27]),(4,8,0,[8,17,20,14,5,26,23,11,2,1534,378,234,147,114,51,45,42,33,27]),(4,9,0,[8,17,20,14,2,26,11,32,29,5752,276,156,147,114,60,45,42,33,27]),(5,6,0,[8,17,20,14,11,23,26,32,29,6133,810,180,171,147,138,45,42,33,27]),(5,8,0,[8,17,20,14,29,23,11,5,2,2302,321,276,234,147,105,45,42,33,27]),(5,9,0,[8,17,20,14,5,11,32,29,2,4990,26,5755,18,339,156,147,99,45,42,33,27]),(6,8,0,[8,17,20,14,26,23,32,11,5,4603,258,234,225,147,114,45,42,33,27]),(6,9,1,[2,23,20,5,14,11,32,8,17,3838,225,219,156,147,144,99,84,27,3]),(8,9,0,[8,17,20,14,26,23,11,5,32,4603,372,276,234,147,114,45,42,33,27])])
  ]
def cert11 : List (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List ℕ)) :=
  [
    (4,8,1,[32,17,29,23,2,26,11,20,5,14,6130,360,276,213,210,171,120,96,18,12,0],[(0,1,0,[32,17,29,23,2,26,20,5,14,6106,360,276,207,171,120,96,15,12,0]),(0,2,0,[32,17,29,23,2,20,26,14,5,6106,465,360,225,201,120,96,9,3,0]),(0,3,0,[32,17,29,23,26,11,5,8,14,5947,597,531,453,210,147,96,18,12,0]),(0,4,0,[32,17,29,23,2,26,11,8,5,5902,429,420,210,123,120,96,18,12,0]),(0,5,0,[32,23,17,29,26,11,5,8,20,6091,585,387,276,210,75,18,12,3,0]),(0,6,0,[32,17,29,20,26,23,2,8,14,6112,429,420,120,96,45,21,18,12,0]),(0,7,0,[32,17,29,5,23,8,2,11,14,5182,237,210,120,99,96,93,18,12,0]),(0,9,0,[32,17,29,8,23,5,2,11,14,5182,360,147,120,99,96,21,18,12,0]),(1,2,0,[32,29,23,2,26,11,20,5,14,6034,360,270,201,198,171,120,96,6,0]),(1,3,0,[32,17,29,23,26,11,5,14,8,5947,483,342,258,210,153,96,18,12,0]),(1,4,0,[32,17,23,2,26,5,14,8,4390,420,318,234,129,120,96,12,0]),(1,5,0,[32,17,23,26,14,5,29,8,20,6115,585,420,393,276,270,81,57,12,0]),(1,6,0,[32,17,11,20,26,5,23,2,14,4594,174,120,96,90,45,21,18,12,0]),(1,7,0,[32,17,29,5,23,2,26,11,14,5938,237,234,171,120,96,93,42,12,0]),(1,9,0,[32,17,8,23,2,26,5,14,4390,360,276,171,120,96,18,12,0]),(2,3,0,[32,17,29,23,11,26,5,8,14,5947,597,396,252,213,210,96,18,12,0]),(2,4,1,[17,29,23,26,11,20,14,8,2,3064,5,3067,3,420,312,213,210,123,99,18,12]),(2,5,1,[23,17,29,2,26,11,20,14,5,3058,276,264,213,210,75,24,18,12,0]),(2,6,0,[32,11,20,26,5,23,2,14,4498,429,120,96,84,45,21,18,0]),(2,7,0,[32,8,29,5,23,2,26,11,14,5854,237,234,171,120,96,93,42,36,0]),(2,9,0,[32,17,8,2,20,23,26,29,14,6112,360,276,171,96,84,60,18,12,0]),(3,4,0,[32,17,29,23,26,11,20,5,14,6127,312,228,213,210,123,96,18,12,0]),(3,5,0,[32,17,29,2,26,11,20,14,8,5752,459,264,213,210,75,24,18,12,0]),(3,6,0,[32,17,29,11,26,5,23,14,8,5947,483,168,96,84,45,42,18,12,0]),(3,7,0,[32,17,29,8,5,23,11,20,14,5371,237,213,210,96,93,36,18,12,0]),(3,9,1,[32,17,8,29,2,5,14,11,26,5566,171,147,144,96,60,42,18,12,0]),(4,5,0,[32,17,29,23,26,11,20,14,8,6133,420,264,213,210,75,51,18,12,0]),(4,6,0,[32,17,29,5,23,2,14,26,8,5926,420,171,168,120,96,84,18,12,0]),(4,7,0,[32,17,29,5,23,2,8,11,20,5326,213,210,147,120,96,93,18,12,0]),(4,9,0,[32,17,29,2,20,23,14,11,26,6124,237,147,144,96,84,60,18,12,0]),(5,6,0,[32,17,29,23,14,26,8,5,20,6115,489,477,420,171,168,147,18,12,0]),(5,7,0,[32,17,29,8,11,20,26,5,2,5710,321,276,237,213,210,99,18,12,0]),(5,9,0,[32,17,29,5,14,11,20,26,8,5755,345,237,213,147,144,96,18,12,0]),(6,7,0,[32,17,29,23,2,26,11,14,5,5938,282,237,234,171,120,96,18,12,0]),(6,9,0,[32,17,29,23,2,26,8,5,14,5926,20,6070,168,288,210,171,120,96,18,12,0]),(7,9,0,[32,17,29,23,2,26,11,20,5,6082,276,213,210,171,120,96,18,12,0])]),
    (4,9,0,[2,20,26,23,14,11,32,29,8,17,6136,417,282,276,156,147,144,96,27,24,0],[(0,1,0,[2,20,26,23,14,32,11,29,8,6040,339,276,216,156,144,96,27,24,0]),(0,2,0,[2,20,26,23,14,11,32,29,17,6124,750,744,729,216,144,96,27,24,0]),(0,3,0,[2,26,23,14,32,8,17,11,29,5944,723,531,393,387,156,144,96,3,0]),(0,4,0,[2,20,23,11,29,8,26,17,32,6088,693,681,498,297,291,99,96,24,0]),(0,5,0,[2,23,20,26,11,29,8,17,14,3064,405,393,249,243,51,27,24,3,0]),(0,6,0,[2,20,26,23,14,29,8,32,17,6112,417,156,153,147,144,96,27,24,0]),(0,7,0,[2,20,8,17,14,23,11,32,29,5368,276,156,147,96,45,33,27,24,0]),(0,8,0,[2,32,17,29,20,11,23,14,26,6124,237,144,96,51,24,21,15,3,0]),(1,2,0,[2,20,26,23,14,11,8,29,32,6040,729,339,270,147,144,96,27,24,0]),(1,3,0,[2,20,26,23,14,11,32,8,29,6040,339,258,156,147,144,96,9,6,0]),(1,4,1,[2,20,26,14,11,23,32,29,17,6124,417,228,108,102,99,96,33,30,6]),(1,5,0,[2,23,20,26,11,8,29,17,14,3064,405,393,276,249,216,27,24,6,0]),(1,6,0,[2,20,26,11,8,23,14,32,17,4600,417,156,144,96,90,30,27,24,0]),(1,7,0,[2,20,26,17,14,23,11,32,29,6124,276,156,147,96,45,33,27,24,0]),(1,8,0,[2,29,20,26,8,23,14,11,32,6040,156,147,144,96,66,27,24,18,0]),(2,3,0,[2,20,26,23,14,11,29,8,17,3064,489,258,252,147,144,96,15,12,0]),(2,4,0,[2,20,26,23,32,11,29,8,17,6088,417,234,228,216,108,96,27,24,0]),(2,5,0,[2,23,20,26,32,11,14,8,17,4600,417,411,405,216,60,27,24,12,0]),(2,6,0,[2,20,26,11,29,8,23,14,17,3064,417,144,96,90,84,36,27,24,0]),(2,7,0,[2,20,26,14,23,11,29,8,32,6040,357,345,339,147,96,45,27,24,0]),(2,8,0,[2,17,29,20,26,8,23,14,11,3064,147,144,96,66,27,24,18,12,0]),(3,4,0,[2,20,23,29,8,17,26,14,11,3064,507,501,498,489,234,228,96,36,0]),(3,5,0,[2,20,26,11,8,17,14,29,32,5752,666,648,429,417,411,216,27,24,0]),(3,6,0,[2,11,26,29,8,23,14,32,17,5944,417,156,144,96,90,84,27,24,0]),(3,7,0,[2,8,17,20,14,23,11,32,29,5368,339,156,147,96,45,42,33,27,0]),(3,8,0,[2,32,17,29,14,8,23,11,26,5944,237,147,96,90,72,42,36,24,0]),(4,5,0,[2,20,26,14,11,32,29,8,17,5752,417,249,243,60,51,48,27,24,0]),(4,6,0,[2,20,26,29,8,23,17,14,32,6112,549,429,417,96,90,84,27,24,0]),(4,7,1,[8,17,20,14,2,26,11,32,29,5752,276,156,147,114,60,45,42,33,27]),(4,8,1,[32,17,29,2,20,23,14,11,26,6124,237,147,144,96,84,60,18,12,0]),(5,6,0,[2,20,26,23,11,29,8,17,14,3064,429,417,153,147,120,99,27,24,0]),(5,7,0,[2,20,26,8,17,14,11,29,32,5752,357,276,147,117,105,99,27,24,0]),(5,8,0,[2,20,26,23,14,11,17,8,29,3064,276,162,156,147,144,96,27,24,0]),(6,7,0,[2,20,26,23,14,11,32,8,17,4600,225,219,156,147,144,96,27,24,0]),(6,8,0,[2,20,26,23,14,11,32,17,8,4600,258,252,156,147,144,96,27,24,0]),(7,8,0,[2,20,26,23,14,11,32,29,8,6040,282,276,156,147,144,96,27,24,0])]),
    (5,6,0,[2,20,26,23,11,14,32,8,17,5,4606,477,417,411,180,168,120,99,27,24,0],[(0,1,0,[2,20,26,23,11,14,32,17,5,4594,471,411,180,168,120,99,27,24,0]),(0,2,0,[2,20,26,23,11,14,5,32,4498,537,465,168,120,99,27,24,0]),(0,3,0,[2,26,8,17,14,5,32,29,23,5926,930,786,549,453,405,393,387,3,0]),(0,4,0,[2,20,23,11,26,5,8,17,32,4558,501,489,483,429,123,120,99,24,0]),(0,5,0,[2,23,20,26,8,17,14,32,29,6112,786,453,405,393,387,27,24,3,0]),(0,7,0,[2,20,8,17,14,5,11,32,29,4990,786,165,120,93,45,33,27,24,0]),(0,8,0,[2,32,17,29,20,5,11,14,8,4990,552,168,120,51,24,21,15,3,0]),(0,9,0,[2,20,26,11,29,8,14,32,23,6040,411,180,168,153,147,120,27,24,0]),(1,2,0,[2,20,26,23,11,14,32,8,5,4510,465,411,174,168,120,99,27,24,0]),(1,3,0,[2,20,26,23,11,14,32,17,5,4594,453,393,162,150,102,99,9,6,0]),(1,4,0,[2,20,26,23,11,14,32,8,5,4510,429,411,138,126,120,99,27,24,0]),(1,5,0,[2,23,20,26,11,14,32,17,8,4600,411,393,90,78,30,27,24,9,0]),(1,7,0,[2,20,26,17,14,5,23,11,32,4594,165,120,99,93,45,33,27,24,0]),(1,8,0,[2,29,20,26,23,11,14,32,8,6040,411,180,168,120,99,27,24,18,0]),(1,9,0,[2,20,26,23,11,8,14,32,5,4510,522,180,168,153,120,99,27,24,0]),(2,3,0,[2,20,26,23,11,32,14,5,4498,453,405,156,108,99,15,12,0]),(2,4,0,[2,20,26,23,11,32,8,17,5,4558,429,417,411,132,120,99,27,24,0]),(2,5,0,[2,23,20,26,11,32,14,8,17,4600,417,411,405,84,36,27,24,15,0]),(2,7,0,[2,20,26,14,5,23,11,32,4498,165,120,99,93,45,27,24,0]),(2,8,0,[2,17,29,20,26,23,11,14,8,3064,411,168,120,99,27,24,18,12,0]),(2,9,0,[2,20,26,23,11,14,8,17,5,1534,522,417,411,168,120,99,27,24,0]),(3,4,0,[2,23,14,26,32,5,8,17,29,5926,786,489,483,429,132,123,120,99,0]),(3,5,0,[2,11,26,14,32,8,17,29,5,5566,819,786,417,411,84,72,27,24,0]),(3,7,0,[2,8,17,20,14,5,23,11,32,3838,186,138,99,93,45,42,33,27,0]),(3,8,1,[32,17,29,20,26,5,11,23,14,6127,168,162,120,51,27,24,18,12,0]),(3,9,0,[2,20,26,23,8,17,14,5,32,4582,549,522,501,489,483,99,27,24,0]),(4,5,0,[2,20,26,23,14,32,8,17,29,6112,786,417,411,84,72,51,27,24,0]),(4,7,0,[2,20,26,5,23,11,8,17,32,4558,165,153,147,120,99,93,27,24,0]),(4,8,0,[2,20,26,5,23,11,8,17,14,1534,429,417,411,120,99,51,27,24,0]),(4,9,0,[2,20,26,23,11,29,8,17,14,3064,429,417,153,147,120,99,27,24,0]),(5,7,0,[2,20,26,8,17,14,11,32,29,5752,786,165,138,117,105,99,27,24,0]),(5,8,1,[32,17,29,5,23,11,26,14,8,5947,420,168,123,120,99,51,18,12,0]),(5,9,0,[2,20,26,29,8,17,14,5,32,5734,549,477,429,417,153,147,27,24,0]),(7,8,0,[2,20,26,23,11,14,32,8,29,6040,426,420,180,168,120,99,27,24,0]),(7,9,0,[2,20,26,23,11,14,32,5,4498,522,180,168,120,99,27,24,0]),(8,9,0,[2,20,26,23,11,14,32,8,17,4600,417,411,180,168,120,99,27,24,0])])
  ]
def cert12 : List (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List ℕ)) :=
  [
    (5,7,0,[2,20,26,8,17,14,32,11,5,29,5758,786,276,216,165,117,105,99,27,24,0],[(0,1,0,[2,20,26,17,14,32,11,5,8,4222,360,276,216,159,111,99,27,24,0]),(0,2,0,[2,20,26,14,32,11,8,17,29,5752,777,366,360,216,153,105,27,24,0]),(0,3,0,[2,26,8,17,14,32,29,11,5,5566,1026,978,786,165,117,105,99,3,0]),(0,4,0,[2,20,8,17,26,32,11,5,29,5710,786,771,216,117,114,105,99,24,0]),(0,5,0,[2,8,17,14,20,32,11,5,29,4990,777,276,216,69,24,21,9,3,0]),(0,6,1,[2,11,26,5,8,17,14,32,29,5566,789,165,117,105,99,84,27,24,3]),(0,8,0,[2,32,17,29,20,5,8,26,11,5710,216,114,99,51,24,21,15,3,0]),(0,9,0,[2,20,26,5,11,29,17,32,8,5710,360,357,345,339,147,99,27,24,0]),(1,2,0,[2,20,26,8,14,32,11,5,29,5662,774,270,216,153,105,99,27,24,0]),(1,3,0,[2,20,26,8,17,14,32,11,5,4222,258,198,165,117,105,99,9,6,0]),(1,4,0,[2,20,26,8,17,32,11,5,29,5710,873,234,216,117,105,99,27,24,0]),(1,5,0,[2,17,26,14,20,32,11,5,29,5746,777,276,216,69,24,21,18,9,0]),(1,6,0,[2,20,26,11,5,8,17,14,32,4222,165,117,105,99,90,30,27,24,0]),(1,8,1,[32,2,17,20,26,5,8,14,11,4222,222,117,99,51,33,30,12,6,0]),(1,9,1,[2,20,26,5,17,14,11,32,29,5746,216,165,147,117,105,99,27,24,0]),(2,3,0,[2,20,26,8,17,14,32,11,5,4222,252,204,165,117,105,99,15,12,0]),(2,4,0,[2,20,26,8,17,32,11,5,29,5710,873,228,216,117,105,99,27,24,0]),(2,5,0,[2,26,14,20,32,11,5,8,29,5662,837,831,819,216,69,24,21,18,0]),(2,6,0,[2,20,26,11,5,8,17,14,32,4222,165,117,105,99,84,36,27,24,0]),(2,8,1,[32,2,20,26,5,8,29,14,11,5662,228,117,105,99,51,39,36,12,0]),(2,9,0,[2,20,26,8,17,11,29,5,32,5710,357,330,228,216,105,99,27,24,0]),(3,4,0,[2,8,17,26,14,32,5,29,11,5566,978,786,228,141,117,114,105,99,0]),(3,5,0,[2,8,17,20,14,32,11,29,5,4990,819,786,234,93,45,42,33,27,0]),(3,6,0,[2,11,26,5,8,17,14,32,29,5566,786,165,117,105,99,84,27,24,0]),(3,8,0,[2,32,17,29,8,26,14,11,5,5566,282,234,117,114,99,42,36,24,0]),(3,9,0,[2,20,26,8,17,14,5,32,11,4222,171,165,123,117,105,99,27,24,0]),(4,5,1,[8,17,26,14,20,11,5,29,2,2686,993,777,276,234,42,21,18,9,3]),(4,6,0,[2,20,26,5,8,17,14,32,29,5734,786,165,117,105,99,84,27,24,0]),(4,8,0,[2,20,26,5,8,17,14,29,11,2686,216,153,117,105,99,51,27,24,0]),(4,9,0,[2,20,26,8,17,14,11,29,32,5752,357,276,147,117,105,99,27,24,0]),(5,6,0,[2,20,26,8,17,14,11,32,29,5752,786,165,138,117,105,99,27,24,0]),(5,8,1,[32,17,29,5,8,26,14,20,11,5755,210,138,117,114,99,51,18,12,0]),(5,9,1,[2,20,26,8,17,14,32,29,11,5752,330,216,165,117,105,99,27,24,0]),(6,8,0,[2,20,26,8,17,14,32,11,5,4222,258,210,165,117,105,99,27,24,0]),(6,9,0,[2,20,26,8,17,14,32,29,5,5734,330,216,165,117,105,99,27,24,0]),(8,9,0,[2,20,26,8,17,14,32,11,5,4222,276,216,165,117,105,99,27,24,0])]),
    (5,8,1,[32,17,29,5,23,20,26,11,14,8,6139,420,360,210,123,120,96,51,18,12,0],[(0,1,0,[32,17,29,23,20,26,11,14,8,6133,420,360,312,123,120,96,15,12,0]),(0,2,0,[32,17,29,23,20,26,11,14,5,6127,654,360,312,123,120,96,9,3,0]),(0,3,0,[32,17,29,23,26,11,5,8,14,5947,501,483,258,210,99,96,18,12,0]),(0,4,0,[32,5,17,29,23,20,26,11,8,6091,420,210,123,120,96,18,12,3,0]),(0,5,0,[32,23,17,29,26,11,5,8,14,5947,405,387,258,210,27,18,12,3,0]),(0,6,0,[32,17,29,20,26,23,8,14,5,6115,465,429,420,96,45,21,18,12,0]),(0,7,0,[32,17,29,23,8,14,20,11,5,5371,258,210,120,117,99,96,18,12,0]),(0,9,0,[32,17,29,8,11,23,5,20,26,6091,267,120,99,96,51,21,18,12,0]),(1,2,0,[32,29,5,23,20,26,11,14,8,6043,483,360,198,123,120,96,51,6,0]),(1,3,0,[32,17,29,5,23,20,26,11,14,6127,342,210,105,102,96,51,18,12,0]),(1,4,0,[32,17,23,20,26,5,11,14,8,4603,420,318,312,210,123,120,96,12,0]),(1,5,0,[32,23,17,20,26,5,11,14,8,4603,420,270,222,51,33,30,12,6,0]),(1,6,0,[32,17,11,20,26,5,23,14,8,4603,420,174,96,51,45,21,18,12,0]),(1,7,0,[32,17,29,5,23,26,14,20,11,6127,234,120,117,114,96,51,42,12,0]),(1,9,0,[32,17,8,5,23,20,26,11,14,4603,360,312,123,120,96,51,18,12,0]),(2,3,0,[32,17,29,5,23,20,26,11,8,6091,396,210,111,108,96,51,18,12,0]),(2,4,1,[5,17,29,23,26,20,11,14,8,3067,420,312,210,132,123,99,18,12,3]),(2,5,1,[23,17,29,20,26,11,5,14,8,3067,387,264,258,210,27,24,18,12,0]),(2,6,0,[32,11,20,26,5,23,14,8,17,4603,489,483,429,96,51,45,21,18,0]),(2,7,0,[32,8,29,5,23,26,14,20,11,6043,234,120,117,114,96,51,42,36,0]),(2,9,0,[32,17,8,5,23,20,26,11,14,4603,360,312,123,120,96,51,18,12,0]),(3,4,0,[32,17,29,23,26,11,20,5,14,6127,312,234,213,210,123,96,18,12,0]),(3,5,0,[32,17,29,20,26,5,11,14,8,5755,411,264,210,51,27,24,18,12,0]),(3,6,0,[32,17,29,11,26,5,23,14,8,5947,483,168,96,51,45,42,18,12,0]),(3,7,0,[32,17,29,8,5,23,20,14,11,5371,210,141,138,96,51,36,18,12,0]),(3,9,0,[32,17,29,8,5,14,23,11,20,5371,213,210,96,72,51,42,18,12,0]),(4,5,0,[32,17,29,23,26,11,20,14,8,6133,420,264,213,210,75,51,18,12,0]),(4,6,0,[32,17,29,5,23,20,26,14,8,6115,420,168,123,120,96,66,18,12,0]),(4,7,0,[32,17,29,23,20,26,8,11,5,6091,270,210,147,123,120,96,18,12,0]),(4,9,0,[32,17,29,14,11,8,23,20,26,6133,123,120,96,66,51,48,18,12,0]),(5,6,0,[32,17,29,5,23,11,26,14,8,5947,420,168,123,120,99,51,18,12,0]),(5,7,0,[32,17,29,5,8,26,14,20,11,5755,210,138,117,114,99,51,18,12,0]),(5,9,0,[32,17,29,5,14,11,20,26,8,5755,345,237,213,147,144,51,18,12,0]),(6,7,0,[32,17,29,5,23,20,26,11,14,6127,237,234,123,120,96,51,18,12,0]),(6,9,0,[32,17,29,5,23,20,26,8,14,6115,240,210,123,120,96,51,18,12,0]),(7,9,0,[32,17,29,5,23,20,26,11,14,6127,360,210,123,120,96,51,18,12,0])]),
    (5,9,0,[2,20,26,5,14,11,32,29,8,17,5758,417,345,339,156,147,144,96,27,24,0],[(0,1,0,[2,20,26,5,14,32,11,8,17,4222,411,339,216,156,144,96,27,24,0]),(0,2,0,[2,20,26,5,14,11,32,29,17,5746,750,744,729,216,144,96,27,24,0]),(0,3,0,[2,26,5,14,32,8,17,11,29,5566,723,531,393,387,156,144,96,3,0]),(0,4,1,[2,26,14,5,32,8,17,20,29,5734,696,504,417,411,108,99,96,27,3]),(0,5,1,[5,2,26,14,32,8,17,20,29,5734,648,456,417,411,60,48,27,3,0]),(0,6,0,[2,20,26,5,14,29,8,32,17,5734,417,156,153,147,144,96,27,24,0]),(0,7,0,[2,20,8,17,14,5,11,32,29,4990,339,156,147,93,45,33,27,24,0]),(0,8,0,[2,32,17,29,20,5,14,11,26,5746,237,147,144,51,24,21,15,3,0]),(1,2,0,[2,20,26,5,14,11,29,8,32,5662,729,411,339,147,144,96,27,24,0]),(1,3,0,[2,20,26,5,14,11,32,29,17,5746,393,339,156,147,144,96,9,6,0]),(1,4,1,[2,20,26,14,11,32,5,29,17,5746,417,291,228,108,99,96,33,30,6]),(1,5,1,[5,2,20,26,14,11,32,29,17,5746,417,243,60,51,48,33,30,6,0]),(1,6,0,[2,20,26,11,5,14,8,32,17,4222,417,156,153,144,90,30,27,24,0]),(1,7,0,[2,20,26,17,14,5,11,32,29,5746,339,156,147,93,45,33,27,24,0]),(1,8,0,[2,29,20,26,5,14,11,32,8,5662,162,156,147,144,96,27,24,18,0]),(2,3,0,[2,20,26,5,14,11,29,8,17,2686,729,345,339,147,144,96,15,12,0]),(2,4,1,[2,20,26,14,11,5,29,8,17,2686,681,297,291,108,99,96,39,36,12]),(2,5,1,[5,2,20,26,14,11,29,8,17,2686,633,249,243,51,48,39,36,12,0]),(2,6,0,[2,20,26,11,5,14,8,17,32,4222,549,417,411,144,84,36,27,24,0]),(2,7,0,[2,20,26,14,5,11,29,8,32,5662,357,345,339,147,93,45,27,24,0]),(2,8,0,[2,17,29,20,26,5,14,11,8,2686,162,147,144,96,27,24,18,12,0]),(3,4,1,[20,26,14,11,32,29,8,17,5,5755,507,417,297,291,108,99,96,27,24]),(3,5,1,[5,20,26,14,11,32,29,8,17,5755,417,249,243,60,51,48,27,24,0]),(3,6,0,[2,11,26,5,14,32,8,17,29,5566,552,417,411,156,144,84,27,24,0]),(3,7,0,[2,8,17,20,14,5,11,32,29,4990,339,156,147,93,45,42,33,27,0]),(3,8,0,[2,32,17,29,5,14,11,26,8,5566,345,237,147,144,96,42,36,24,0]),(4,5,0,[2,20,26,14,11,32,29,8,17,5752,417,249,243,60,51,48,27,24,0]),(4,6,0,[2,20,26,5,29,8,17,14,32,5734,549,429,417,153,147,84,27,24,0]),(4,7,1,[8,17,20,14,5,11,32,29,2,4990,26,5755,18,339,156,147,99,45,42,33,27]),(4,8,1,[32,17,29,5,14,11,20,26,8,5755,345,237,213,147,144,96,18,12,0]),(5,6,0,[2,20,26,29,8,17,14,5,32,5734,549,477,429,417,153,147,27,24,0]),(5,7,1,[8,17,20,14,5,11,32,29,2,4990,26,5755,18,339,156,147,93,45,42,33,27]),(5,8,1,[32,17,29,5,14,11,20,26,8,5755,345,237,213,147,144,51,18,12,0]),(6,7,0,[2,20,26,5,14,11,32,8,17,4222,225,219,156,147,144,96,27,24,0]),(6,8,0,[2,20,26,5,14,11,32,17,8,4222,354,348,156,147,144,96,27,24,0]),(7,8,0,[2,20,26,5,14,11,32,29,8,5662,345,339,156,147,144,96,27,24,0])])
  ]
def cert13 : List (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List ℕ)) :=
  [
    (6,7,0,[2,20,26,23,8,17,11,14,5,32,4606,357,282,237,234,225,219,96,27,24,0],[(0,1,0,[2,20,26,23,17,14,5,32,8,4582,360,351,279,231,219,96,27,24,0]),(0,2,0,[2,20,26,23,14,5,32,8,17,4582,366,360,345,273,225,96,27,24,0]),(0,3,0,[2,26,23,8,17,14,5,32,29,5926,786,357,261,213,201,195,96,3,0]),(0,4,0,[2,20,23,26,11,5,8,17,32,4558,309,297,291,237,234,123,96,24,0]),(0,5,0,[2,23,20,26,8,17,14,11,32,4600,261,234,213,201,195,27,24,3,0]),(0,6,0,[2,20,8,17,14,5,23,32,29,5350,786,165,96,93,45,33,27,24,0]),(0,8,0,[2,32,17,29,20,5,23,11,14,5362,237,234,96,51,24,21,15,3,0]),(0,9,0,[2,20,26,23,5,11,29,17,32,6082,357,345,339,147,99,96,27,24,0]),(1,2,0,[2,20,26,23,8,11,14,5,32,4510,345,270,225,222,219,96,27,24,0]),(1,3,0,[2,20,26,23,17,11,14,5,8,1534,291,258,213,210,201,96,9,6,0]),(1,4,1,[2,20,26,23,17,11,14,8,5,1534,771,291,237,234,225,99,33,30,6]),(1,5,0,[2,23,20,26,17,14,8,11,32,4600,261,234,219,213,201,27,24,6,0]),(1,6,0,[2,20,26,17,11,14,5,23,32,4594,165,96,90,45,42,33,27,24,0]),(1,8,0,[2,29,20,26,23,8,32,11,14,6040,237,234,225,219,96,27,24,18,0]),(1,9,1,[2,20,26,5,23,14,11,32,17,4594,225,156,147,144,102,96,27,24,0]),(2,3,0,[2,20,26,23,11,14,5,8,17,1534,297,291,258,213,210,96,15,12,0]),(2,4,1,[2,20,26,23,11,14,8,17,5,1534,771,297,291,237,234,99,39,36,12]),(2,5,0,[2,23,20,26,14,8,17,11,32,4600,261,234,225,219,213,27,24,12,0]),(2,6,0,[2,20,26,11,14,5,23,32,4498,165,96,90,45,42,27,24,0]),(2,8,0,[2,17,29,20,26,23,8,11,14,3064,237,234,219,96,27,24,18,12,0]),(2,9,1,[2,20,26,5,23,14,11,29,17,3058,345,339,147,144,108,96,27,24,0]),(3,4,0,[2,23,26,5,8,17,14,32,29,5926,786,330,309,297,291,234,123,96,0]),(3,5,0,[2,20,26,8,17,11,14,32,29,5752,786,282,237,234,225,219,27,24,0]),(3,6,0,[2,8,17,11,14,5,23,32,29,5182,786,186,96,90,45,42,33,27,0]),(3,8,0,[2,32,17,29,23,11,14,5,8,5182,291,270,237,234,96,42,36,24,0]),(3,9,0,[2,20,26,23,8,17,14,5,32,4582,357,330,309,297,291,96,27,24,0]),(4,5,0,[2,20,26,23,8,17,11,14,32,4600,261,237,234,225,219,51,27,24,0]),(4,6,0,[2,20,26,5,23,8,17,32,29,6070,786,165,153,147,96,90,27,24,0]),(4,8,0,[2,20,26,5,23,8,17,11,14,1534,237,234,225,219,96,51,27,24,0]),(4,9,0,[2,20,26,23,14,11,32,8,17,4600,225,219,156,147,144,96,27,24,0]),(5,6,0,[2,20,26,8,17,14,11,32,29,5752,786,165,138,117,105,99,27,24,0]),(5,8,0,[2,20,26,23,8,17,11,14,5,1534,282,237,234,225,219,96,27,24,0]),(5,9,0,[2,20,26,5,14,11,32,8,17,4222,225,219,156,147,144,96,27,24,0]),(6,8,0,[2,20,26,23,32,11,14,5,4498,270,237,234,225,96,27,24,0]),(6,9,1,[2,20,26,5,14,11,32,8,17,4222,225,219,156,147,144,96,27,24,0]),(8,9,0,[2,20,26,23,8,17,11,14,5,1534,282,237,234,225,219,96,27,24,0])]),
    (6,8,0,[2,20,26,23,11,5,8,17,14,32,4606,549,429,417,411,258,210,96,27,24,0],[(0,1,0,[2,20,26,23,17,14,5,32,8,4582,11,4594,612,543,471,423,411,96,27,24,0]),(0,2,1,[2,20,26,23,11,5,8,17,32,4558,609,417,411,246,198,96,27,24,0]),(0,3,0,[2,26,23,11,5,8,17,14,32,4414,549,405,393,387,258,210,96,3,0]),(0,4,0,[2,20,23,26,11,5,8,17,32,4558,501,489,483,429,210,123,96,24,0]),(0,5,0,[2,23,20,26,11,5,8,17,14,1534,405,393,387,258,210,27,24,3,0]),(0,6,1,[2,11,26,5,23,8,17,14,32,4414,549,429,417,411,99,66,27,18,3]),(0,7,0,[2,20,8,17,14,5,23,32,11,3838,210,165,96,93,45,33,27,24,0]),(0,9,1,[2,20,26,5,23,14,32,17,8,4582,210,204,156,144,99,96,27,24,0]),(1,2,0,[2,20,26,23,11,5,8,14,32,4510,537,417,411,246,198,96,27,24,0]),(1,3,0,[2,20,26,23,11,5,17,14,8,1534,483,405,393,258,210,96,9,6,0]),(1,4,1,[2,20,26,23,11,17,14,8,32,4600,609,483,429,417,210,99,33,30,6]),(1,5,1,[23,2,20,26,11,5,8,17,14,1534,429,417,387,258,210,27,24,6,0]),(1,6,0,[2,11,20,26,5,23,8,32,14,4510,429,417,411,96,66,27,21,18,0]),(1,7,0,[2,20,26,17,14,5,23,32,11,4594,234,165,96,93,45,33,27,24,0]),(1,9,1,[2,20,26,5,23,14,11,32,17,4594,204,156,147,144,102,96,27,24,0]),(2,3,0,[2,20,26,23,11,5,14,8,17,1534,489,483,405,258,210,96,15,12,0]),(2,4,1,[2,20,26,23,11,14,8,17,5,1534,606,489,483,429,210,99,39,36,12]),(2,5,0,[2,23,20,26,14,8,17,32,5,4582,654,453,417,411,405,27,24,12,0]),(2,6,0,[2,11,20,26,5,23,8,17,14,1534,429,417,411,96,66,27,21,18,0]),(2,7,0,[2,20,26,14,5,23,32,11,4498,234,165,96,93,45,27,24,0]),(2,9,1,[2,20,26,5,23,14,11,32,4498,192,147,144,108,96,27,24,0]),(3,4,0,[2,23,26,11,20,5,8,17,14,1534,501,489,483,234,213,210,123,96,0]),(3,5,0,[2,20,26,11,5,8,17,14,32,4222,477,429,417,411,258,210,27,24,0]),(3,6,0,[2,11,26,5,23,32,14,8,17,4414,489,483,429,417,96,90,45,42,0]),(3,7,0,[2,8,17,20,14,5,23,32,11,3838,210,189,96,93,45,42,33,27,0]),(3,9,0,[2,20,26,23,11,32,17,8,5,4558,258,234,228,216,210,96,27,24,0]),(4,5,0,[2,20,26,23,11,8,17,14,32,4600,453,429,417,411,210,51,27,24,0]),(4,6,1,[11,20,26,23,32,14,5,2,4498,513,477,429,417,147,45,21,18]),(4,7,0,[2,20,26,5,23,8,17,32,11,4558,210,165,153,147,96,93,27,24,0]),(4,9,0,[2,20,26,23,14,11,32,17,8,4600,258,252,156,147,144,96,27,24,0]),(5,6,1,[11,20,26,5,23,32,14,8,17,4603,489,483,429,417,96,66,45,21,18]),(5,7,0,[2,20,26,8,17,14,32,11,5,4222,258,210,165,117,105,99,27,24,0]),(5,9,0,[2,20,26,5,14,11,32,17,8,4222,354,348,156,147,144,96,27,24,0]),(6,7,0,[2,20,26,23,32,11,14,5,4498,270,237,234,225,96,27,24,0]),(6,9,0,[2,20,26,23,32,17,8,14,5,4582,288,240,210,204,192,96,27,24,0]),(7,9,1,[2,20,26,5,14,11,32,17,8,4222,210,204,156,147,144,96,27,24,0])]),
    (6,9,1,[2,20,26,5,14,11,32,23,8,17,4606,609,603,291,156,147,144,96,27,24,0],[(0,1,0,[2,20,5,14,32,11,26,23,17,4594,603,291,219,216,156,144,96,24,0]),(0,2,0,[2,20,26,5,14,11,23,32,4498,729,291,216,144,96,27,24,0]),(0,3,0,[2,26,5,14,32,23,11,8,17,4414,585,579,531,387,156,144,96,3,0]),(0,4,0,[2,20,5,11,23,26,8,17,32,4558,693,681,675,315,291,99,96,24,0]),(0,5,0,[2,5,20,11,23,26,8,17,14,1534,597,585,579,219,195,51,24,3,0]),(0,6,0,[2,20,26,5,23,14,32,8,17,4582,417,411,156,144,99,96,27,24,0]),(0,7,0,[2,20,23,5,14,11,32,8,17,3838,225,219,156,147,144,96,27,24,0]),(0,8,0,[2,32,17,8,20,11,5,14,26,4222,237,144,96,51,24,21,15,3,0]),(1,2,0,[2,20,26,5,14,11,23,32,8,4510,603,366,291,147,144,96,27,24,0]),(1,3,0,[2,5,14,11,32,26,23,17,8,4414,675,585,291,201,156,147,144,96,0]),(1,4,0,[2,20,26,5,11,23,14,32,8,4510,603,330,318,291,216,96,27,24,0]),(1,5,0,[2,20,26,23,11,14,5,32,17,4594,585,282,276,270,216,201,27,24,0]),(1,6,0,[2,20,26,11,5,23,14,32,17,4594,417,156,144,105,90,30,27,24,0]),(1,7,0,[2,20,26,5,14,11,32,17,23,4594,291,225,156,147,144,96,27,24,0]),(1,8,0,[2,8,20,26,5,14,11,32,23,4510,291,156,147,144,96,27,24,18,0]),(2,3,0,[2,20,26,5,14,11,23,32,4498,348,291,147,144,96,15,12,0]),(2,4,0,[2,20,26,5,32,11,23,8,17,4558,609,603,291,216,108,96,27,24,0]),(2,5,0,[2,5,20,26,32,23,11,14,4498,597,216,207,60,27,24,12,0]),(2,6,0,[2,20,26,11,5,23,14,32,4498,180,144,111,84,36,27,24,0]),(2,7,0,[2,20,26,5,14,11,23,32,4498,357,291,147,144,96,27,24,0]),(2,8,0,[2,17,8,20,26,5,14,11,23,1534,291,147,144,96,27,24,18,12,0]),(3,4,0,[2,20,5,23,14,26,32,11,4498,507,324,315,312,291,96,36,0]),(3,5,0,[2,11,26,14,32,5,20,8,17,4222,609,603,456,411,276,264,219,216,0]),(3,6,1,[2,20,26,23,8,17,14,5,32,4582,549,507,501,489,483,99,27,24,3]),(3,7,0,[2,23,5,14,11,32,20,8,17,3838,225,219,168,156,147,144,96,27,0]),(3,8,0,[2,32,17,8,14,5,11,26,23,4414,291,237,147,96,72,42,36,24,0]),(4,5,0,[2,20,26,14,11,32,23,8,17,4600,609,603,243,60,51,48,27,24,0]),(4,6,0,[2,20,26,5,23,14,32,8,17,4582,537,531,180,168,147,84,27,24,0]),(4,7,0,[2,20,26,5,11,23,8,17,32,4558,357,345,339,291,147,96,27,24,0]),(4,8,0,[2,20,26,14,11,17,8,5,23,1534,291,96,66,60,51,48,27,24,0]),(5,6,0,[2,20,26,23,11,14,32,8,17,4600,489,483,180,168,120,99,27,24,0]),(5,7,0,[2,20,26,5,11,8,17,14,32,4222,357,309,297,291,147,99,27,24,0]),(5,8,0,[2,20,26,5,14,11,17,8,23,1534,354,162,156,147,144,96,27,24,0]),(6,7,0,[2,20,26,5,14,11,32,8,17,4222,225,219,156,147,144,96,27,24,0]),(6,8,0,[2,20,26,5,14,11,32,23,4498,354,156,147,144,96,27,24,0]),(7,8,0,[2,20,26,5,14,11,32,23,4498,291,156,147,144,96,27,24,0])])
  ]
def cert14 : List (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List ℕ)) :=
  [
    (7,8,1,[32,17,29,5,23,2,11,20,26,8,6094,411,237,213,210,120,96,51,18,12,0],[(0,1,0,[32,17,29,23,2,20,26,14,5,6106,471,423,231,207,120,96,15,12,0]),(0,2,0,[32,17,29,23,2,20,26,14,5,6106,465,417,225,201,120,96,9,3,0]),(0,3,0,[32,17,29,23,11,26,5,8,14,5947,405,387,258,213,210,96,18,12,0]),(0,4,0,[32,5,17,29,23,2,11,20,8,5326,483,426,210,120,96,18,12,3,0]),(0,5,0,[32,23,17,29,11,5,8,14,20,5371,426,405,387,258,210,18,12,3,0]),(0,6,0,[32,17,29,20,26,23,2,8,14,6112,429,411,120,96,45,21,18,12,0]),(0,7,0,[32,17,29,8,14,5,23,2,11,5182,210,120,96,93,45,27,18,12,0]),(0,9,0,[32,17,29,8,11,23,5,2,20,5326,243,120,99,96,51,21,18,12,0]),(1,2,0,[32,29,5,23,2,11,20,26,8,5998,411,225,201,198,120,96,51,6,0]),(1,3,0,[32,17,29,5,23,11,26,2,20,6082,402,354,213,210,96,51,18,12,0]),(1,4,1,[5,29,23,11,20,26,17,14,8,3067,483,429,417,237,213,210,99,18,3]),(1,5,0,[32,17,5,23,2,26,14,8,4390,411,405,402,282,258,51,12,0]),(1,6,0,[32,17,11,20,26,5,23,2,8,4558,411,120,96,51,45,21,18,12,0]),(1,7,0,[32,17,20,14,5,23,26,2,11,4594,234,120,114,96,51,45,42,12,0]),(1,9,1,[32,17,29,14,11,5,20,26,23,6127,354,237,213,96,51,48,18,12,0]),(2,3,0,[32,17,29,5,23,11,26,2,20,6082,402,354,213,210,96,51,18,12,0]),(2,4,1,[5,17,29,23,11,20,26,14,8,3067,483,429,237,213,210,99,18,12,3]),(2,5,0,[32,5,23,2,26,14,8,17,4390,417,411,405,402,282,258,51,0]),(2,6,0,[32,11,20,26,5,23,2,8,17,4558,417,411,120,96,51,45,21,18,0]),(2,7,0,[32,20,14,5,23,26,2,11,4498,234,120,114,96,51,45,42,0]),(2,9,1,[32,17,29,14,11,5,20,26,23,6127,354,237,213,96,51,48,18,12,0]),(3,4,0,[32,17,29,23,11,20,5,2,8,5326,483,330,234,213,210,96,18,12,0]),(3,5,0,[32,17,29,2,5,11,20,8,14,4990,429,411,213,210,51,24,18,12,0]),(3,6,0,[32,17,29,11,26,5,23,2,8,5902,411,186,96,51,45,42,18,12,0]),(3,7,0,[32,17,29,8,20,14,5,23,11,5371,210,96,51,45,42,27,18,12,0]),(3,9,0,[32,17,29,8,5,14,23,11,20,5371,213,210,96,72,51,42,18,12,0]),(4,5,0,[32,17,29,23,11,20,26,2,8,6088,411,282,237,213,210,51,18,12,0]),(4,6,0,[32,17,29,5,23,2,8,20,14,5350,429,426,411,120,96,66,18,12,0]),(4,7,0,[32,17,29,5,23,2,8,11,20,5326,213,210,147,120,96,93,18,12,0]),(4,9,0,[32,17,29,14,11,8,23,2,20,5368,213,120,96,66,51,48,18,12,0]),(5,6,0,[32,17,29,5,23,2,8,20,14,5350,429,426,411,186,162,51,18,12,0]),(5,7,0,[32,17,29,5,8,26,14,20,11,5755,210,138,117,114,99,51,18,12,0]),(5,9,0,[32,17,29,5,14,11,8,20,26,5755,237,213,162,147,144,51,18,12,0]),(6,7,0,[32,17,29,5,23,2,8,11,14,5182,237,234,219,120,96,51,18,12,0]),(6,9,0,[32,17,29,5,23,2,8,14,20,5350,243,240,210,120,96,51,18,12,0]),(7,9,0,[32,17,29,5,23,2,11,20,26,6082,237,213,210,120,96,51,18,12,0])]),
    (7,9,1,[2,20,26,5,14,11,32,29,8,17,5758,417,222,216,156,147,144,96,27,24,0],[(0,1,1,[2,26,5,11,8,29,20,17,32,5710,756,744,420,339,216,147,99,27,3]),(0,2,0,[2,20,26,5,14,29,8,32,17,5734,750,537,222,216,144,96,27,24,0]),(0,3,1,[20,2,5,11,29,8,17,14,32,4990,549,501,489,198,192,147,99,3,0]),(0,4,0,[2,20,5,11,29,8,17,26,32,5710,501,498,489,222,216,99,96,24,0]),(0,5,0,[2,5,20,11,29,8,17,14,32,4990,453,405,393,222,216,51,24,3,0]),(0,6,0,[2,20,5,14,29,8,32,17,26,5734,498,417,156,153,147,144,96,24,0]),(0,7,1,[2,26,20,5,11,29,8,17,32,5710,378,366,345,339,147,99,42,27,3]),(0,8,0,[2,32,17,8,20,11,5,14,29,4990,216,144,96,51,24,21,15,3,0]),(1,2,0,[2,20,26,5,14,11,29,8,32,5662,537,222,216,147,144,96,27,24,0]),(1,3,0,[2,5,14,11,32,8,29,17,20,4990,402,393,339,198,156,147,144,96,0]),(1,4,1,[2,20,14,11,32,8,29,17,26,5752,498,417,228,222,108,99,96,36,12]),(1,5,0,[2,20,26,29,8,17,14,32,11,5752,618,453,405,393,249,216,27,24,0]),(1,6,0,[2,20,26,8,5,14,11,32,17,4222,417,156,147,144,96,30,27,24,0]),(1,7,0,[2,20,26,17,14,5,11,32,29,5746,216,156,147,93,45,33,27,24,0]),(1,8,0,[2,8,20,26,5,14,11,32,29,5662,216,156,147,144,96,27,24,18,0]),(2,3,0,[2,20,26,5,14,11,29,8,17,2686,489,210,204,147,144,96,15,12,0]),(2,4,1,[2,20,26,14,11,5,29,8,17,2686,489,234,228,108,99,96,39,36,12]),(2,5,0,[2,5,20,26,32,29,8,14,17,5734,417,405,222,216,60,27,24,12,0]),(2,6,0,[2,20,26,29,8,5,14,11,17,2686,417,147,144,96,42,36,27,24,0]),(2,7,0,[2,20,26,14,5,11,32,29,8,5662,222,216,165,147,93,45,27,24,0]),(2,8,0,[2,17,8,20,26,5,14,11,29,2686,216,147,144,96,27,24,18,12,0]),(3,4,0,[2,20,5,29,8,17,26,14,32,5734,525,501,498,489,234,228,96,36,0]),(3,5,0,[2,8,17,20,14,32,11,5,26,4222,29,4990,267,26,29,5752,216,27,618,477,429,426,417,411,0]),(3,6,0,[2,29,8,5,14,11,32,17,26,5566,498,417,156,147,144,96,30,24,0]),(3,7,0,[2,8,17,20,14,5,11,32,29,4990,339,156,147,93,45,42,33,27,0]),(3,8,0,[2,32,17,8,14,5,11,26,29,5566,339,267,147,96,72,42,36,24,0]),(4,5,0,[2,20,26,14,11,32,29,8,17,5752,417,222,216,60,51,48,27,24,0]),(4,6,0,[2,20,26,29,8,5,17,14,32,5734,549,429,417,96,90,84,27,24,0]),(4,7,1,[8,17,20,14,2,26,11,32,29,5752,276,156,147,114,60,45,42,33,27]),(4,8,0,[2,20,26,14,11,17,8,5,29,2686,216,96,66,60,51,48,27,24,0]),(5,6,0,[2,20,26,29,8,17,14,5,11,2686,522,477,429,417,153,147,27,24,0]),(5,7,0,[2,20,26,8,17,14,32,29,11,5752,330,216,165,117,105,99,27,24,0]),(5,8,0,[2,20,26,5,14,11,17,8,29,2686,216,162,156,147,144,96,27,24,0]),(6,7,0,[2,20,26,5,14,11,32,8,17,4222,225,219,156,147,144,96,27,24,0]),(6,8,0,[2,20,26,5,14,11,32,17,8,4222,210,204,156,147,144,96,27,24,0]),(7,8,0,[2,20,26,5,14,11,32,29,8,5662,222,216,156,147,144,96,27,24,0])]),
    (8,9,1,[2,20,26,5,14,11,32,29,8,23,6046,411,222,216,156,147,144,96,27,24,0],[(0,1,0,[2,20,5,14,32,29,8,26,23,6022,663,528,339,216,156,144,96,24,0]),(0,2,0,[2,20,26,5,14,29,8,23,32,6022,729,657,222,216,144,96,27,24,0]),(0,3,0,[2,26,5,14,32,23,11,29,17,5938,729,723,531,387,156,144,96,3,0]),(0,4,0,[2,20,5,11,29,8,23,17,32,5326,693,681,618,222,216,99,96,24,0]),(0,5,0,[2,5,20,11,29,8,23,17,32,5326,645,633,618,222,216,51,24,3,0]),(0,6,0,[2,20,5,14,29,8,32,23,26,6022,528,477,156,153,147,144,96,24,0]),(0,7,0,[2,20,23,5,14,11,32,29,8,5278,222,216,156,147,144,96,27,24,0]),(0,8,0,[2,32,17,29,20,5,23,14,8,5350,222,144,99,51,24,21,15,3,0]),(1,2,0,[2,20,26,5,14,11,29,8,23,2974,411,222,216,147,144,96,27,24,0]),(1,3,0,[2,5,14,11,32,8,29,26,23,5854,594,528,339,198,156,147,144,96,0]),(1,4,0,[2,20,26,5,29,8,23,17,32,6070,693,681,411,234,216,96,27,24,0]),(1,5,0,[2,20,26,29,8,23,5,17,32,6070,645,633,618,411,249,216,27,24,0]),(1,6,0,[2,20,26,8,5,14,11,32,23,4510,411,156,147,144,96,30,27,24,0]),(1,7,0,[2,20,26,5,14,11,32,29,23,6034,234,216,156,147,144,96,27,24,0]),(1,8,0,[2,29,20,26,5,14,11,32,23,6034,354,156,147,144,96,27,24,18,0]),(2,3,0,[2,20,26,5,14,11,29,8,23,2974,594,210,204,147,144,96,15,12,0]),(2,4,1,[2,20,26,14,11,5,29,8,23,2974,618,234,228,108,99,96,39,36,12]),(2,5,1,[5,2,20,26,14,11,29,8,23,2974,618,234,228,51,48,39,36,12,0]),(2,6,0,[2,20,26,29,8,5,14,11,23,2974,411,147,144,96,42,36,27,24,0]),(2,7,0,[2,20,26,5,14,11,29,8,23,2974,234,222,216,147,144,96,27,24,0]),(2,8,0,[2,17,29,20,26,5,14,11,8,2686,222,147,144,96,27,24,18,12,0]),(3,4,0,[2,20,5,29,8,11,23,17,32,5326,714,702,618,507,234,228,96,36,0]),(3,5,1,[5,20,26,14,11,32,29,8,23,6043,411,222,216,60,51,48,27,24,0]),(3,6,0,[2,29,8,5,14,11,32,23,26,5854,528,426,156,147,144,96,30,24,0]),(3,7,0,[2,23,5,14,11,32,20,29,8,5278,345,339,168,156,147,144,96,27,0]),(3,8,0,[2,32,17,29,5,14,11,26,8,5566,345,237,147,144,96,42,36,24,0]),(4,5,0,[2,20,26,14,11,32,29,8,23,6040,411,222,216,60,51,48,27,24,0]),(4,6,0,[2,20,26,29,8,5,23,17,32,6070,549,537,411,96,90,84,27,24,0]),(4,7,0,[2,20,26,5,11,29,8,23,2926,282,222,216,147,96,27,24,0]),(4,8,1,[32,17,29,2,20,23,14,11,26,6124,237,147,144,96,84,60,18,12,0]),(5,6,0,[2,20,26,29,8,23,5,17,32,6070,549,537,522,411,153,147,27,24,0]),(5,7,0,[2,20,26,5,11,29,8,17,32,5710,357,345,222,216,147,99,27,24,0]),(5,8,1,[32,17,29,5,14,11,20,26,8,5755,345,237,213,147,144,51,18,12,0]),(6,7,0,[2,20,26,5,14,11,32,23,4498,234,156,147,144,96,27,24,0]),(6,8,0,[2,20,26,5,14,11,32,23,4498,354,156,147,144,96,27,24,0]),(7,8,0,[2,20,26,5,14,11,32,29,8,5662,222,216,156,147,144,96,27,24,0])])
  ]

def allCert : List (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List ℕ)) :=
  cert0 ++ cert1 ++ cert2 ++ cert3 ++ cert4 ++ cert5 ++ cert6 ++ cert7 ++ cert8 ++ cert9 ++ cert10 ++ cert11 ++ cert12 ++ cert13 ++ cert14

theorem hCl_len : Cl.length = 11 := by decide
theorem hCl_vars : ∀ C ∈ Cl, ∀ l ∈ C, l / 2 < 10 := by decide
theorem hCl_syn :
    (∀ c : ℕ, c < Cl.length → (2 ≤ (Cl.getD c []).length ∧
      (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < 10 ∧
        (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) ∧
    (∀ v : ℕ, v < 10 → ∃ c : ℕ, c < Cl.length ∧ ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v) := by
  decide

theorem hbad_check : (List.range 1024).all (fun m => Cl.any (fun C => !naeClauseB C m)) = true := by
  decide +kernel

theorem hCl_bad : bad Cl := by
  rintro ⟨A, hA⟩
  have hlt : toMask 10 A < 1024 := toMask_lt 10 A
  have hc := List.all_eq_true.mp hbad_check (toMask 10 A) (List.mem_range.mpr hlt)
  simp only [List.any_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨C, hCmem, hCfalse⟩ := hc
  obtain ⟨c, hc11, rfl⟩ := List.getElem_of_mem hCmem
  have h1 := naeClauseB_of_naeL Cl A c (fun l hl => hCl_vars _ (by rw [List.getD_eq_getElem _ _ hc11]; exact List.getElem_mem hc11) l hl) (hA c hc11)
  rw [List.getD_eq_getElem _ _ hc11] at h1
  rw [h1] at hCfalse
  cases hCfalse

theorem hminl_check :
    (List.range 11).all (fun c => (List.range 11).all (fun d =>
      d == c || naeClauseB (Cl.getD d []) (minlWits.getD c 0))) = true := by
  decide +kernel

theorem hCl_minl : minl Cl := by
  intro c hc
  rw [hCl_len] at hc
  refine ⟨fun v => (minlWits.getD c 0).testBit v, fun d hd hdc => ?_⟩
  rw [hCl_len] at hd
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hminl_check c (List.mem_range.mpr hc)) d (List.mem_range.mpr hd)
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with rfl | hsat
  · exact absurd rfl hdc
  · exact naeClauseB_sound Cl d _ hsat

theorem hroot_ok : (evalTree Cl 40 0 0 rootTree).isSome = true := by decide +kernel
theorem hch0 : checkChunk cert0 = true := by decide +kernel
theorem hch1 : checkChunk cert1 = true := by decide +kernel
theorem hch2 : checkChunk cert2 = true := by decide +kernel
theorem hch3 : checkChunk cert3 = true := by decide +kernel
theorem hch4 : checkChunk cert4 = true := by decide +kernel
theorem hch5 : checkChunk cert5 = true := by decide +kernel
theorem hch6 : checkChunk cert6 = true := by decide +kernel
theorem hch7 : checkChunk cert7 = true := by decide +kernel
theorem hch8 : checkChunk cert8 = true := by decide +kernel
theorem hch9 : checkChunk cert9 = true := by decide +kernel
theorem hch10 : checkChunk cert10 = true := by decide +kernel
theorem hch11 : checkChunk cert11 = true := by decide +kernel
theorem hch12 : checkChunk cert12 = true := by decide +kernel
theorem hch13 : checkChunk cert13 = true := by decide +kernel
theorem hch14 : checkChunk cert14 = true := by decide +kernel

theorem hall_cover :
    (List.range 10).all (fun u => (List.range 10).all (fun v =>
      !(decide (u < v)) || allCert.any (fun e => e.1 == u && e.2.1 == v))) = true := by
  decide +kernel

theorem hall_ok : checkChunk allCert = true := by
  unfold checkChunk allCert
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hch0, hch1⟩, hch2⟩, hch3⟩, hch4⟩, hch5⟩, hch6⟩, hch7⟩, hch8⟩, hch9⟩, hch10⟩, hch11⟩, hch12⟩, hch13⟩, hch14⟩

theorem not_z0_Cl : ¬ z0 Cl := not_z0_of_tree Cl hCl_len hCl_vars rootTree hroot_ok

theorem entry_of_lt (u v : ℕ) (huv : u < v) (hv : v < 10) :
    ∃ e ∈ allCert, e.1 = u ∧ e.2.1 = v ∧ checkL1Entry e = true := by
  have hu : u < 10 := by omega
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall_cover u (List.mem_range.mpr hu)) v (List.mem_range.mpr hv)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with hge | ⟨e, he, he1, he2⟩
  · omega
  · exact ⟨e, he, he1, he2, List.all_eq_true.mp hall_ok e he⟩

theorem not_gt1_of_entry (u v : ℕ) (huv : u < v) (hv : v < 10) :
    ∃ s1 : ℕ, (s1 = 0 ∨ s1 = 1) ∧ ¬ z0 (mg u v s1 Cl) ∧ ¬ gt 1 (mg u v s1 Cl) := by
  obtain ⟨e, _, he1, he2, hok⟩ := entry_of_lt u v huv hv
  unfold checkL1Entry at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨_, _, hs1⟩, htr1⟩, hsubs_ok⟩, hsubs_cov⟩ := hok
  rw [he1, he2] at htr1 hsubs_ok
  rw [he2] at hsubs_cov
  let s1 := e.2.2.1
  let F1 := mg u v s1 Cl
  have hF1len : F1.length = 11 := by rw [mg_length, hCl_len]
  have hF1vars : ∀ C ∈ F1, ∀ l ∈ C, l / 2 < 10 := mg_vars_lt10 u v s1 (by omega) Cl hCl_vars
  have hF1nov : ∀ C ∈ F1, ∀ l ∈ C, l / 2 ≠ v := mg_no_v u v s1 (by omega) Cl
  have hnz1 : ¬ z0 F1 := not_z0_of_tree F1 hF1len hF1vars e.2.2.2.1 htr1
  refine ⟨s1, hs1, hnz1, ?_⟩
  rintro (hz | ⟨a, b, hab, hz0, hz1⟩)
  · exact hnz1 hz
  · change z0 (mg a b 0 F1) at hz0
    change z0 (mg a b 1 F1) at hz1
    by_cases hb10 : 10 ≤ b
    · have hbu : ∀ C ∈ F1, ∀ l ∈ C, l / 2 ≠ b := fun C hC l hl => by have := hF1vars C hC l hl; omega
      rw [mg_unused_v a b 0 F1 hbu] at hz0
      exact hnz1 hz0
    · by_cases hbv : b = v
      · subst hbv
        rw [mg_unused_v a b 0 F1 hF1nov] at hz0
        exact hnz1 hz0
      · by_cases ha10 : 10 ≤ a
        · have hau : ∀ C ∈ F1, ∀ l ∈ C, l / 2 ≠ a := fun C hC l hl => by have := hF1vars C hC l hl; omega
          rw [mg_unused_u a b F1 hau, z0_sren] at hz0
          exact hnz1 hz0
        · by_cases hav : a = v
          · subst hav
            rw [mg_unused_u a b F1 hF1nov, z0_sren] at hz0
            exact hnz1 hz0
          · have hlt_or : (a < b ∧ (z0 (mg a b 0 F1) ∧ z0 (mg a b 1 F1))) ∨
                          (b < a ∧ (z0 (mg b a 0 F1) ∧ z0 (mg b a 1 F1))) := by
              by_cases hlt : a < b
              · exact Or.inl ⟨hlt, hz0, hz1⟩
              · refine Or.inr ⟨by omega, ?_, ?_⟩
                · rw [mg_swap_pair a b 0 (by omega) F1, z0_sren]; exact hz0
                · rw [mg_swap_pair a b 1 (by omega) F1, z0_sren]; exact hz1
            have finish : ∀ x y : ℕ, x < y → y < 10 → x ≠ v → y ≠ v →
                z0 (mg x y 0 F1) → z0 (mg x y 1 F1) → False := by
              intro x y hxy hy10 hxv hyv hzx0 hzx1
              have hc := hsubs_cov x (List.mem_range.mpr (by omega))
              have hc2 := hc y (List.mem_range.mpr hy10)
              simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
                Bool.and_eq_true, beq_iff_eq] at hc2
              rcases hc2 with hbad | ⟨se, hsem, hse1, hse2⟩
              · exact hbad ⟨hxy, hxv, hyv⟩
              · have hseok := hsubs_ok se hsem
                obtain ⟨⟨_, _, _, _, hs2⟩, htr2⟩ := hseok
                unfold checkL2Entry at htr2
                rw [hse1, hse2] at htr2
                have hF2len : (mg x y se.2.2.1 F1).length = 11 := by rw [mg_length, hF1len]
                have hF2vars : ∀ C ∈ mg x y se.2.2.1 F1, ∀ l ∈ C, l / 2 < 10 :=
                  mg_vars_lt10 x y se.2.2.1 (by omega) F1 hF1vars
                have hnz2 : ¬ z0 (mg x y se.2.2.1 F1) := not_z0_of_tree _ hF2len hF2vars se.2.2.2 htr2
                rcases hs2 with hs20 | hs21
                · rw [hs20] at hnz2; exact hnz2 hzx0
                · rw [hs21] at hnz2; exact hnz2 hzx1
            rcases hlt_or with ⟨hlt, h0, h1⟩ | ⟨hlt, h0, h1⟩
            · exact finish a b hlt (by omega) hav hbv h0 h1
            · exact finish b a hlt (by omega) hbv hav h0 h1

theorem not_gt1_Cl : ¬ gt 1 Cl := by
  rintro (hz | ⟨u, v, huv, hz0, hz1⟩)
  · exact not_z0_Cl hz
  · change z0 (mg u v 0 Cl) at hz0
    change z0 (mg u v 1 Cl) at hz1
    by_cases hv10 : 10 ≤ v
    · have hvu : ∀ C ∈ Cl, ∀ l ∈ C, l / 2 ≠ v := fun C hC l hl => by have := hCl_vars C hC l hl; omega
      rw [mg_unused_v u v 0 Cl hvu] at hz0
      exact not_z0_Cl hz0
    · by_cases hu10 : 10 ≤ u
      · have huu : ∀ C ∈ Cl, ∀ l ∈ C, l / 2 ≠ u := fun C hC l hl => by have := hCl_vars C hC l hl; omega
        rw [mg_unused_u u v Cl huu, z0_sren] at hz0
        exact not_z0_Cl hz0
      · by_cases hlt : u < v
        · obtain ⟨s1, hs1, hnz1, _⟩ := not_gt1_of_entry u v hlt (by omega)
          rcases hs1 with rfl | rfl
          · exact hnz1 hz0
          · exact hnz1 hz1
        · obtain ⟨s1, hs1, hnz1, _⟩ := not_gt1_of_entry v u (by omega) (by omega)
          rcases hs1 with rfl | rfl
          · rw [mg_swap_pair v u 0 (by omega) Cl, z0_sren] at hz0; exact hnz1 hz0
          · rw [mg_swap_pair v u 1 (by omega) Cl, z0_sren] at hz1; exact hnz1 hz1

theorem not_gt2_Cl : ¬ gt 2 Cl := by
  rintro (hz | ⟨u, v, huv, h0, h1⟩)
  · exact not_z0_Cl hz
  · change gt 1 (mg u v 0 Cl) at h0
    change gt 1 (mg u v 1 Cl) at h1
    by_cases hv10 : 10 ≤ v
    · have hvu : ∀ C ∈ Cl, ∀ l ∈ C, l / 2 ≠ v := fun C hC l hl => by have := hCl_vars C hC l hl; omega
      rw [mg_unused_v u v 0 Cl hvu] at h0
      exact not_gt1_Cl h0
    · by_cases hu10 : 10 ≤ u
      · have huu : ∀ C ∈ Cl, ∀ l ∈ C, l / 2 ≠ u := fun C hC l hl => by have := hCl_vars C hC l hl; omega
        rw [mg_unused_u u v Cl huu, gt_sren] at h0
        exact not_gt1_Cl h0
      · by_cases hlt : u < v
        · obtain ⟨s1, hs1, _, hngt1⟩ := not_gt1_of_entry u v hlt (by omega)
          rcases hs1 with rfl | rfl
          · exact hngt1 h0
          · exact hngt1 h1
        · obtain ⟨s1, hs1, _, hngt1⟩ := not_gt1_of_entry v u (by omega) (by omega)
          rcases hs1 with rfl | rfl
          · rw [mg_swap_pair v u 0 (by omega) Cl, gt_sren] at h0; exact hngt1 h0
          · rw [mg_swap_pair v u 1 (by omega) Cl, gt_sren] at h1; exact hngt1 h1

end PEqualNP.Outside.L_lib_26130_aux

theorem PEqualNP.Outside.L_lib_26130 :
∃ (Cl : List (List ℕ)) (n : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let varsL : List (List ℕ) → Finset ℕ → Finset ℕ := fun F S =>
    S.biUnion (fun c => (Finset.range ((F.getD c []).length)).image (fun p => (F.getD c []).getD p 0 / 2))
  let z0 : List (List ℕ) → Prop := fun F =>
    ∃ X : Finset ℕ, X ⊆ Finset.range F.length ∧ (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c ∈ X → naeL F A c) ∧
      ∀ Y : Finset ℕ, Y ⊆ X → Y.card ≤ (varsL F Y).card
  let mg : ℕ → ℕ → ℕ → List (List ℕ) → List (List ℕ) := fun u v s F =>
    F.map (fun C => C.map (fun l => if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l))
  let gt : ℕ → List (List ℕ) → Prop := fun T =>
    Nat.rec (motive := fun _ => List (List ℕ) → Prop) (fun F => z0 F)
      (fun _ ih F => z0 F ∨ ∃ u v : ℕ, u ≠ v ∧ ih (mg u v 0 F) ∧ ih (mg u v 1 F)) T
  n ≤ 10 ∧
  (∀ c : ℕ, c < Cl.length → (2 ≤ (Cl.getD c []).length ∧
     (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
        (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) ∧
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < Cl.length ∧ ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v) ∧
  bad Cl ∧ minl Cl ∧ Cl.length = n + 1 ∧
  ¬ gt 2 Cl := by
  refine ⟨PEqualNP.Outside.L_lib_26130_aux.Cl, 10, by omega,
    PEqualNP.Outside.L_lib_26130_aux.hCl_syn.1,
    PEqualNP.Outside.L_lib_26130_aux.hCl_syn.2,
    PEqualNP.Outside.L_lib_26130_aux.hCl_bad,
    PEqualNP.Outside.L_lib_26130_aux.hCl_minl,
    PEqualNP.Outside.L_lib_26130_aux.hCl_len,
    PEqualNP.Outside.L_lib_26130_aux.not_gt2_Cl⟩
