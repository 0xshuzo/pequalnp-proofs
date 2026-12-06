import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30653_aux
def base : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [15, 16], [5, 6], [17, 18], [7, 8], [8, 9], [9, 19], [10, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5, 16], [4, 5], [6, 7, 18], [6, 7], [9, 10], [0, 10]]
def n : ℕ := 21
def s : ℕ := 15
def t : ℕ := 17

theorem completionFalse {b : Bool} (h : b ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true => exact (h rfl).elim


abbrev Cnf := List (List ℕ)

def litval (a : ℕ → Bool) (l : ℕ) : Bool := a (l / 2) != (l % 2 == 1)

def negLit (l : ℕ) : ℕ := if l % 2 = 0 then l + 1 else l - 1

theorem negates (a : ℕ → Bool) (l : ℕ) : litval a (negLit l) = !(litval a l) := by
  unfold negLit litval
  have hp := Nat.mod_lt l (by decide : 0 < 2)
  by_cases h : l % 2 = 0
  · have hd : (l+1)/2 = l/2 := by omega
    have hm : (l+1)%2 = 1 := by omega
    rw [ite_eq_left h, hd, hm, h]
    cases a (l/2) <;> rfl
  · have hd : (l-1)/2 = l/2 := by omega
    have hm : (l-1)%2 = 0 := by omega
    have hm' : l%2 = 1 := by omega
    rw [ite_eq_right h, hd, hm, hm']
    cases a (l/2) <;> rfl

def Sat (a : ℕ → Bool) (C : List ℕ) : Prop := ∃ p∈C, litval a p = true

def falseKnown (a : ℕ → Bool) (m : ℕ) : Prop :=
  ∀ p : ℕ, m.testBit p = true → litval a p = false

def mark (m p : ℕ) : ℕ := m ||| (1 <<< p)

theorem mark_spec (m p q : ℕ) : (mark m p).testBit q = true ↔ m.testBit q = true ∨ q = p := by
  have hs : (1 : ℕ) <<< p = 2 ^ p := by simp [Nat.shiftLeft_eq]
  simp only [mark, hs, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  constructor <;> rintro (h | h)
  · exact Or.inl h
  · exact Or.inr h.symm
  · exact Or.inl h
  · exact Or.inr h.symm

theorem mark_known {a : ℕ → Bool} {m p : ℕ} (hm : falseKnown a m)
    (hp : litval a p = false) : falseKnown a (mark m p) := by
  intro q hq
  rcases (mark_spec m p q).mp hq with hh | rfl
  · exact hm q hh
  · exact hp

theorem start_false {a : ℕ → Bool} (C : List ℕ) (h : ¬ Sat a C) :
    falseKnown a (C.foldl mark 0) := by
  have start : falseKnown a 0 := by simp [falseKnown]
  suffices H : ∀ (L : List ℕ) (m : ℕ), falseKnown a m →
      (∀ p∈L, litval a p = false) → falseKnown a (L.foldl mark m) by
    apply H C 0 start
    intro p hp
    exact completionFalse (fun htrue => h ⟨p,hp,htrue⟩)
  intro L
  induction L with
  | nil => simp
  | cons p L ih =>
    intro m hm hL
    apply ih (mark m p) (mark_known hm (hL p (by simp)))
    exact fun u hu => hL u (List.mem_cons_of_mem _ hu)

abbrev Tape := ℕ → List ℕ

def clause (F : Tape) (i : ℕ) : List ℕ := F i

def steps (F : Tape) (cut : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => false
  | [(i,_)], m => decide (i < cut) && (clause F i).all (m.testBit)
  | (i,p) :: t, m =>
    decide (i < cut) && (clause F i).all (fun l => (l == p) || m.testBit l) &&
      steps F cut t (mark m (negLit p))

theorem steps_sound (F : Tape) (cut : ℕ) (a : ℕ → Bool)
    (hF : ∀ i < cut, Sat a (clause F i)) (hints : List (ℕ × ℕ)) (m : ℕ)
    (hm : falseKnown a m) (h : steps F cut hints m = true) : False := by
  induction hints generalizing m with
  | nil => simp [steps] at h
  | cons e rest ih =>
    rcases e with ⟨i,p⟩
    cases rest with
    | nil =>
      simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨l,hl,ht⟩ := hF i h.1
      have hf := hm _ (List.all_eq_true.mp h.2 l hl)
      exact Bool.false_ne_true (hf.symm.trans ht)
    | cons e t =>
      simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨l,hl,ht⟩ := hF i h.1.1
      have ch := List.all_eq_true.mp h.1.2 l hl
      simp only [Bool.or_eq_true, beq_iff_eq] at ch
      rcases ch with rfl | hf
      · have hn : litval a (negLit l) = false := by rw [negates, ht]; rfl
        exact ih _ (mark_known hm hn) h.2
      · exact Bool.false_ne_true ((hm _ hf).symm.trans ht)

theorem rup (F : Tape) (a : ℕ → Bool) (cut : ℕ) (hints : List (ℕ × ℕ))
    (hF : ∀ i < cut, Sat a (clause F i)) (h : steps F cut hints ((clause F cut).foldl mark 0) = true) :
    Sat a (clause F cut) := by
  classical
  by_contra hn
  exact steps_sound F cut a hF hints _ (start_false _ hn) h


abbrev Extends (M : List (List ℕ)) :=
  ∀ v : ℕ, v < n → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

abbrev Win (M : List (List ℕ)) :=
  ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
    (∀ i : ℕ, (p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

def options (v : ℕ) : List ℕ :=
  (List.range n).filter (fun w => decide (w ≠ v ∧ w ∉ base.getD v []))

def deficient (v : ℕ) : Bool := decide (v < n ∧ (base.getD v []).toFinset.card < 3)

def assignment (pick : ℕ → ℕ) (x : ℕ) : Bool := pick (x / n) == x % n

def arcLit (v w : ℕ) : ℕ := 2 * (n * v + w)

theorem evalPos (pick : ℕ → ℕ) {v w : ℕ} (hw : w < n) :
    litval (assignment pick) (arcLit v w) = (pick v == w) := by
  have a : (n * v + w) / n = v := by unfold n at *; omega
  have b : (n * v + w) % n = w := by unfold n at *; omega
  unfold litval arcLit assignment
  have c : 2 * (n * v + w) / 2 = n * v + w := by omega
  have d : 2 * (n * v + w) % 2 = 0 := by omega
  simp [a, b, c, d]

theorem evalNeg (pick : ℕ → ℕ) {v w : ℕ} (hw : w < n) :
    litval (assignment pick) (arcLit v w + 1) = !(pick v == w) := by
  have e : negLit (arcLit v w) = arcLit v w + 1 := by
    have h : arcLit v w % 2 = 0 := by unfold arcLit; omega
    simp [negLit, h]
  rw [← e, negates, evalPos pick hw]

theorem optionBound {v w : ℕ} (hw : w ∈ options v) : w < n :=
  List.mem_range.mp (List.mem_filter.mp hw).1

theorem existsExtra (M : List (List ℕ)) (hM : Extends M) {v : ℕ}
    (h : deficient v = true) : ∃ w ∈ options v, w ∈ M.getD v [] := by
  classical
  obtain ⟨hv, low⟩ : v < n ∧ (base.getD v []).toFinset.card < 3 := of_decide_eq_true h
  have legal := hM v hv
  by_contra missing
  have inc : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    by_contra noBase
    obtain ⟨lt, neq⟩ := legal.2.1 w hw
    have allowed : w ∈ options v := List.mem_filter.mpr
      ⟨List.mem_range.mpr lt, decide_eq_true ⟨neq, noBase⟩⟩
    exact missing ⟨w, allowed, hw⟩
  have big := legal.2.2
  have le := Finset.card_le_card inc
  omega

def SoundPick (M : List (List ℕ)) (pick : ℕ → ℕ) : Prop :=
  ∀ v, deficient v = true → pick v ∈ options v ∧ pick v ∈ M.getD v []

theorem chooseExtra (M : List (List ℕ)) (hM : Extends M) :
    ∃ pick : ℕ → ℕ, SoundPick M pick := by
  classical
  have all (v : ℕ) : ∃ w, deficient v = true → w ∈ options v ∧ w ∈ M.getD v [] := by
    by_cases h : deficient v = true
    · obtain ⟨w, hw, hm⟩ := existsExtra M hM h
      exact ⟨w, fun _ => ⟨hw,hm⟩⟩
    · exact ⟨0, fun e => (h e).elim⟩
  exact ⟨fun v => Classical.choose (all v), fun v => Classical.choose_spec (all v)⟩

theorem chain (M : List (List ℕ)) (P : List ℕ) (a : ℕ) (ha : a ∈ P)
    (next : ∀ v ∈ P, ∃ w ∈ P, w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p i ∈ P) ∧ (∀ i, p (i+1) ∈ M.getD (p i) []) := by
  let f (x : {v : ℕ // v ∈ P}) : {v : ℕ // v ∈ P} :=
    ⟨Classical.choose (next x.val x.prop), (Classical.choose_spec (next x.val x.prop)).1⟩
  let p : ℕ → {v : ℕ // v ∈ P} := fun i => Nat.rec ⟨a,ha⟩ (fun _ x => f x) i
  refine ⟨fun i => (p i).val, rfl, fun i => (p i).prop, ?_⟩
  intro i
  exact (Classical.choose_spec (next (p i).val (p i).prop)).2

def baseHits (c v : ℕ) : Bool :=
  (base.getD v []).any (fun w => c.testBit w == c.testBit v)

def colorOK (c : ℕ) : Bool :=
  (c.testBit s && !c.testBit t) &&
    (List.range n).all (fun v => baseHits c v || deficient v)

def blocker (c : ℕ) : List ℕ :=
  (List.range n).flatMap (fun v => if baseHits c v then [] else
    ((options v).filter (fun w => c.testBit w != c.testBit v)).map (arcLit v))

theorem covering (M : List (List ℕ)) (hM : Extends M) (pick : ℕ → ℕ) (selected : SoundPick M pick)
    {c : ℕ} (ok : colorOK c = true) (outside : ¬ Sat (assignment pick) (blocker c)) : Win M := by
  classical
  obtain ⟨starts, all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hS, hT⟩ := Bool.and_eq_true_iff.mp starts
  have step (v : ℕ) (hv : v < n) :
      ∃ w, w < n ∧ c.testBit w = c.testBit v ∧ w ∈ M.getD v [] := by
    by_cases baseYes : baseHits c v = true
    · obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp baseYes
      have edge := (hM v hv).1 w hw
      exact ⟨w, ((hM v hv).2.1 w edge).1, beq_iff_eq.mp hc, edge⟩
    · have hb : baseHits c v = false := completionFalse baseYes
      have axes := List.all_eq_true.mp all v (List.mem_range.mpr hv)
      have hd : deficient v = true := by simpa only [hb, Bool.false_or] using axes
      obtain ⟨possible, edge⟩ := selected v hd
      have lt := optionBound possible
      refine ⟨pick v, lt, ?_, edge⟩
      by_contra different
      apply outside
      refine ⟨arcLit v (pick v), ?_, ?_⟩
      · unfold blocker
        apply List.mem_flatMap.mpr
        refine ⟨v, List.mem_range.mpr hv, ?_⟩
        simp only [hb, Bool.false_eq_true, ite_false]
        exact List.mem_map.mpr ⟨pick v,
          List.mem_filter.mpr ⟨possible, bne_iff_ne.mpr different⟩, rfl⟩
      · rw [evalPos pick lt]
        exact beq_iff_eq.mpr rfl
  let P := (List.range n).filter c.testBit
  let Q := (List.range n).filter (fun v => !c.testBit v)
  have sMem : s ∈ P := List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hS⟩
  have tMem : t ∈ Q := List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hT⟩
  obtain ⟨p, hP, pin, pe⟩ := chain M P s sMem (by
    intro v hv
    obtain ⟨hvn, color⟩ := List.mem_filter.mp hv
    obtain ⟨w, hw, eq, e⟩ := step v (List.mem_range.mp hvn)
    exact ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hw, eq.trans color⟩, e⟩)
  obtain ⟨q, hQ, qin, qe⟩ := chain M Q t tMem (by
    intro v hv
    obtain ⟨hvn, color⟩ := List.mem_filter.mp hv
    obtain ⟨w, hw, eq, e⟩ := step v (List.mem_range.mp hvn)
    exact ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hw, by rw [eq]; exact color⟩, e⟩)
  refine ⟨p,q,hP,hQ,fun i => ⟨pe i, qe i⟩, ?_⟩
  intro i j eq
  have h1 : c.testBit (p i) = true := (List.mem_filter.mp (pin i)).2
  have h2 : (!c.testBit (q j)) = true := (List.mem_filter.mp (qin j)).2
  rw [← eq, h1] at h2
  contradiction

abbrev Key := ℕ × ℕ × ℕ × ℕ

def keyEntry : Key → List ℕ
  | (0,v,_,_) => (options v).map (arcLit v)
  | (1,v,a,b) => [arcLit v a+1, arcLit v b+1]
  | (2,c,_,_) => blocker c
  | _ => []

def keyOK : Key → Bool
  | (0,v,_,_) => deficient v
  | (1,_,a,b) => decide (a < n ∧ b < n ∧ a ≠ b)
  | (2,c,_,_) => colorOK c
  | _ => false

theorem inputSound (M : List (List ℕ)) (hM : Extends M) (pick : ℕ → ℕ)
    (selected : SoundPick M pick) (noWin : ¬ Win M) (k : Key)
    (ok : keyOK k = true) : Sat (assignment pick) (keyEntry k) := by
  classical
  rcases k with ⟨tag,v,a,b⟩
  cases tag with
  | zero =>
    obtain ⟨p, _⟩ := selected v ok
    refine ⟨arcLit v (pick v), List.mem_map.mpr ⟨pick v,p,rfl⟩, ?_⟩
    rw [evalPos pick (optionBound p)]
    exact beq_iff_eq.mpr rfl
  | succ tag =>
    cases tag with
    | zero =>
      obtain ⟨ha,hb,diff⟩ : a < n ∧ b < n ∧ a ≠ b := of_decide_eq_true ok
      by_cases h : pick v = a
      · refine ⟨arcLit v b+1, by simp [keyEntry], ?_⟩
        rw [evalNeg pick hb, beq_eq_false_iff_ne.mpr (fun e => diff (h.symm.trans e))]
        rfl
      · refine ⟨arcLit v a+1, by simp [keyEntry], ?_⟩
        rw [evalNeg pick ha, beq_eq_false_iff_ne.mpr h]
        rfl
    | succ tag =>
      cases tag with
      | zero =>
        change Sat (assignment pick) (blocker v)
        by_contra hn
        exact noWin (covering M hM pick selected ok hn)
      | succ tag => simp [keyOK] at ok

def seedCheck (k : Key) (C : List ℕ) : Bool := keyOK k && decide (keyEntry k = C)

def replayCheck (F : Tape) (H : ℕ → List (ℕ × ℕ)) (j : ℕ) : Bool :=
  steps F j (H j) ((F j).foldl mark 0)

theorem replayChecked (M : List (List ℕ)) (hM : Extends M)
    (F : Tape) (K : ℕ → Key) (H : ℕ → List (ℕ × ℕ)) (initial root : ℕ)
    (inputs : ∀ j < initial, seedCheck (K j) (F j) = true)
    (derived : ∀ j, initial ≤ j → j ≤ root → replayCheck F H j = true)
    (last : F root = []) : Win M := by
  classical
  by_contra noWin
  obtain ⟨pick, selected⟩ := chooseExtra M hM
  have all (j : ℕ) (bound : j ≤ root) : Sat (assignment pick) (F j) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases first : j < initial
      · obtain ⟨legal, same⟩ := Bool.and_eq_true_iff.mp (inputs j first)
        rw [← of_decide_eq_true same]
        exact inputSound M hM pick selected noWin _ legal
      · exact rup F (assignment pick) j (H j) (fun i hi => ih i hi (hi.le.trans bound))
          (derived j (Nat.le_of_not_lt first) bound)
  have h := all root le_rfl
  rw [last] at h
  simp [Sat] at h


def rowsAtPart0 : Array (List ℕ) := #[
  [43, 51],
  [43, 65],
  [43, 71],
  [43, 73],
  [49, 51],
  [49, 65],
  [49, 71],
  [49, 73],
  [51, 53],
  [51, 57],
  [51, 61],
  [51, 67],
  [51, 75],
  [51, 77],
  [51, 79],
  [51, 83],
  [53, 65],
  [53, 71],
  [53, 73],
  [57, 65]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [57, 71],
  [57, 73],
  [61, 65],
  [61, 71],
  [61, 73],
  [65, 67],
  [65, 73],
  [65, 79],
  [65, 83],
  [67, 71],
  [67, 73],
  [71, 73],
  [71, 79],
  [71, 83],
  [73, 75],
  [73, 77],
  [73, 79],
  [73, 83],
  [169, 175],
  [169, 195]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [171, 175],
  [171, 185],
  [171, 189],
  [171, 191],
  [171, 195],
  [171, 201],
  [171, 203],
  [171, 205],
  [171, 207],
  [175, 183],
  [175, 185],
  [175, 187],
  [175, 189],
  [175, 191],
  [175, 193],
  [175, 195],
  [175, 201],
  [175, 203],
  [175, 205],
  [175, 207]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [175, 209],
  [183, 195],
  [185, 191],
  [185, 195],
  [185, 201],
  [185, 203],
  [185, 205],
  [187, 195],
  [189, 191],
  [189, 195],
  [189, 201],
  [189, 203],
  [189, 205],
  [191, 193],
  [191, 195],
  [191, 207],
  [193, 195],
  [193, 201],
  [193, 203],
  [193, 205]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [195, 201],
  [195, 203],
  [195, 205],
  [195, 207],
  [195, 209],
  [199, 201],
  [199, 203],
  [201, 205],
  [201, 207],
  [203, 205],
  [203, 207],
  [205, 207],
  [253, 255],
  [253, 259],
  [253, 263],
  [253, 279],
  [255, 257],
  [255, 259],
  [255, 261],
  [255, 263]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [255, 271],
  [255, 273],
  [255, 275],
  [255, 277],
  [255, 279],
  [255, 281],
  [255, 283],
  [255, 285],
  [255, 287],
  [255, 289],
  [255, 291],
  [255, 293],
  [257, 259],
  [257, 263],
  [257, 279],
  [259, 261],
  [259, 263],
  [259, 271],
  [259, 273],
  [259, 275]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [259, 277],
  [259, 279],
  [259, 281],
  [259, 283],
  [259, 285],
  [259, 287],
  [259, 289],
  [259, 291],
  [259, 293],
  [261, 263],
  [261, 279],
  [263, 271],
  [263, 273],
  [263, 275],
  [263, 277],
  [263, 281],
  [263, 283],
  [263, 289],
  [263, 291],
  [263, 293]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [271, 277],
  [271, 279],
  [271, 283],
  [271, 289],
  [273, 277],
  [273, 279],
  [273, 283],
  [273, 289],
  [273, 291],
  [275, 277],
  [275, 279],
  [275, 283],
  [275, 289],
  [275, 291],
  [277, 279],
  [277, 293],
  [279, 281],
  [279, 283],
  [279, 289],
  [279, 291]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [279, 293],
  [283, 285],
  [283, 287],
  [283, 291],
  [285, 289],
  [287, 289],
  [289, 291],
  [337, 339],
  [337, 343],
  [337, 347],
  [337, 351],
  [337, 357],
  [337, 363],
  [337, 371],
  [339, 341],
  [339, 345],
  [339, 349],
  [339, 361],
  [339, 365],
  [339, 369]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [339, 371],
  [339, 377],
  [341, 343],
  [341, 347],
  [341, 351],
  [341, 357],
  [341, 363],
  [341, 371],
  [343, 345],
  [343, 349],
  [343, 361],
  [343, 365],
  [343, 369],
  [343, 371],
  [343, 377],
  [345, 347],
  [345, 351],
  [345, 357],
  [345, 363],
  [347, 349]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [347, 361],
  [347, 365],
  [347, 369],
  [347, 371],
  [347, 377],
  [349, 351],
  [349, 357],
  [349, 363],
  [351, 361],
  [351, 365],
  [351, 369],
  [351, 371],
  [351, 377],
  [357, 361],
  [357, 365],
  [357, 369],
  [357, 371],
  [357, 377],
  [359, 369],
  [359, 371]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [361, 363],
  [363, 365],
  [363, 369],
  [363, 371],
  [363, 377],
  [367, 369],
  [367, 371],
  [369, 373],
  [369, 377],
  [371, 373],
  [371, 377],
  [425, 427],
  [425, 431],
  [425, 435],
  [425, 439],
  [425, 445],
  [425, 447],
  [425, 453],
  [425, 455],
  [425, 461]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [427, 429],
  [427, 433],
  [427, 443],
  [427, 445],
  [427, 449],
  [427, 455],
  [429, 431],
  [429, 435],
  [429, 439],
  [429, 445],
  [429, 447],
  [429, 453],
  [429, 461],
  [431, 433],
  [431, 443],
  [431, 445],
  [431, 447],
  [431, 449],
  [431, 453],
  [431, 455]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [433, 435],
  [433, 439],
  [433, 445],
  [433, 447],
  [433, 453],
  [433, 461],
  [435, 443],
  [435, 445],
  [435, 447],
  [435, 449],
  [435, 453],
  [435, 455],
  [439, 443],
  [439, 445],
  [439, 447],
  [439, 449],
  [439, 453],
  [439, 455],
  [443, 445],
  [443, 447]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [443, 453],
  [443, 455],
  [443, 461],
  [445, 447],
  [445, 451],
  [445, 453],
  [445, 457],
  [445, 461],
  [447, 449],
  [447, 451],
  [447, 457],
  [447, 461],
  [449, 453],
  [449, 461],
  [451, 453],
  [451, 455],
  [453, 457],
  [453, 461],
  [455, 457],
  [455, 461]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [547, 555],
  [547, 569],
  [547, 575],
  [547, 577],
  [555, 557],
  [555, 561],
  [555, 565],
  [555, 571],
  [555, 579],
  [555, 581],
  [555, 583],
  [555, 587],
  [557, 569],
  [557, 575],
  [557, 577],
  [561, 569],
  [561, 575],
  [561, 577],
  [565, 569],
  [565, 575]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [565, 577],
  [569, 571],
  [569, 579],
  [569, 581],
  [569, 583],
  [569, 587],
  [571, 575],
  [571, 577],
  [575, 579],
  [575, 581],
  [575, 583],
  [575, 587],
  [577, 579],
  [577, 581],
  [577, 583],
  [577, 587],
  [799, 801],
  [799, 805],
  [799, 809],
  [799, 813]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [799, 825],
  [799, 829],
  [799, 831],
  [799, 835],
  [801, 803],
  [801, 807],
  [801, 811],
  [801, 821],
  [801, 827],
  [801, 829],
  [801, 831],
  [801, 833],
  [801, 839],
  [803, 805],
  [803, 809],
  [803, 813],
  [803, 825],
  [803, 829],
  [803, 835],
  [805, 807]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [805, 811],
  [805, 821],
  [805, 827],
  [805, 831],
  [805, 833],
  [805, 839],
  [807, 809],
  [807, 813],
  [807, 825],
  [807, 829],
  [807, 831],
  [809, 811],
  [809, 821],
  [809, 827],
  [809, 831],
  [809, 833],
  [809, 839],
  [811, 813],
  [811, 825],
  [811, 829]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [813, 821],
  [813, 827],
  [813, 831],
  [813, 833],
  [813, 839],
  [821, 825],
  [821, 829],
  [821, 831],
  [821, 835],
  [823, 829],
  [823, 835],
  [825, 827],
  [825, 831],
  [825, 833],
  [825, 839],
  [827, 829],
  [827, 831],
  [827, 835],
  [829, 831],
  [829, 833]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [829, 839],
  [831, 835],
  [831, 839],
  [833, 835],
  [835, 839],
  [170, 174, 184, 188, 192, 194, 200, 202, 206],
  [254, 258, 262, 270, 272, 274, 278, 284, 286, 290],
  [338, 342, 346, 350, 356, 358, 362, 366, 372, 376],
  [426, 430, 434, 438, 442, 444, 446, 450, 452, 456, 460],
  [800, 804, 808, 812, 824, 828, 830, 834],
  [174, 184, 188, 194, 200, 202, 206, 424, 428, 434, 438, 442, 444, 448, 450, 456, 460],
  [168, 170, 182, 184, 186, 188, 192, 194, 200, 202, 204, 206, 208, 554, 568, 574, 576],
  [170, 174, 190, 194, 200, 202, 204, 252, 256, 260, 270, 272, 276, 280, 282, 290, 292],
  [254, 258, 262, 272, 274, 278, 282, 288, 336, 340, 344, 348, 360, 364, 368, 370, 376],
  [338, 342, 346, 350, 356, 362, 368, 370],
  [546, 556, 560, 564, 570, 578, 580, 582, 586],
  [170, 174, 184, 188, 192, 194, 198, 204, 206],
  [50, 64, 70, 72, 168, 170, 174, 182, 184, 186, 188, 192, 200, 202, 204, 206, 208],
  [42, 48, 52, 56, 60, 64, 66, 70, 74, 76, 78, 82],
  [42, 48, 52, 56, 60, 66, 72, 78, 82]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [798, 800, 802, 804, 808, 812, 820, 822, 824, 830, 832, 838],
  [426, 430, 434, 438, 444, 446, 452, 454, 460],
  [254, 258, 262, 276, 278, 282, 288, 290, 798, 802, 806, 810, 820, 826, 830, 832, 838],
  [426, 430, 434, 438, 442, 446, 450, 452, 456, 460],
  [174, 194, 200, 202, 252, 254, 256, 260, 270, 272, 274, 276, 280, 282, 288, 290, 292],
  [258, 262, 270, 272, 282, 288, 290, 292, 424, 428, 432, 442, 444, 446, 448, 452, 454],
  [798, 800, 804, 808, 812, 820, 824, 828, 834, 838],
  [257, 262, 270, 272, 274, 278, 284, 286, 290],
  [262, 170, 272, 274, 278, 284, 286, 290, 190, 194, 200, 202, 204, 252, 270, 174, 276, 280, 282, 292],
  [185, 190, 202, 252, 194, 270, 272, 274, 276, 280, 282, 288, 290, 292, 278, 284, 286, 200, 204],
  [201],
  [202, 50, 72, 70, 170, 174, 64, 184, 188, 192, 204, 206],
  [203, 188, 174, 192, 170, 184, 204, 206],
  [64, 70, 60, 72, 170, 174, 184, 188, 192, 204, 206],
  [65],
  [60, 188, 170, 174, 184, 72, 192, 204, 206],
  [188, 206, 174, 184, 192, 204, 170, 72],
  [253, 290, 272, 274, 278, 284, 286, 270],
  [254, 262, 194, 174, 270, 272, 274, 290, 202, 278, 284, 286],
  [262, 290, 194, 202, 204, 174, 170, 270, 272, 190, 274, 278, 284, 286]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [827],
  [824, 800, 804, 808, 812, 830, 828],
  [807],
  [368, 370, 356, 342, 254, 272, 274, 278, 282, 288, 258, 262, 344, 348, 360, 336, 340, 364],
  [369],
  [342, 376, 350, 356, 346, 362, 338],
  [259, 262, 174, 194, 272, 274, 254, 202, 278],
  [262, 278, 174, 272, 274, 254, 202, 194, 376, 282, 344, 348, 360, 336, 340, 364, 370],
  [263, 272, 194, 174, 202, 274, 282, 254],
  [272, 194, 202, 174, 274, 282, 254, 376, 344, 348, 360, 336, 340, 364, 370],
  [799],
  [830, 812, 262, 278, 282, 288, 258, 276, 290, 824, 804, 808, 254, 828],
  [812, 808, 804, 824, 828, 262, 278, 282, 288, 258, 276, 290, 254],
  [813, 262, 254, 278, 282, 288, 258, 276, 290],
  [809, 820, 262, 278, 282, 288, 258, 276, 290, 830, 254, 838],
  [811, 808, 262, 278, 282, 288, 258, 276, 290, 254],
  [805, 820, 262, 278, 282, 288, 258, 276, 290, 830, 254, 838],
  [833, 808, 804, 262, 278, 282, 288, 258, 276, 290, 254],
  [821, 262, 278, 282, 288, 258, 276, 290, 254],
  [825, 832, 262, 278, 282, 288, 258, 276, 290, 254, 810]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [808, 804, 262, 278, 282, 288, 258, 276, 290, 254],
  [809, 262, 278, 282, 288, 258, 276, 290, 254],
  [273],
  [258, 276, 278, 282, 288, 262, 290, 254],
  [73],
  [555],
  [203],
  [259, 194, 174],
  [283, 274, 254, 262, 278, 258, 290],
  [191],
  [279, 194, 174],
  [289],
  [569],
  [565, 175],
  [577],
  [175],
  [263, 194],
  [337],
  [343, 370, 262, 194, 274, 282, 254],
  [341]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [339, 356, 274, 254, 282, 258, 262, 342, 278, 370],
  [356, 346, 274, 254, 282, 258, 262, 342, 278, 350, 370],
  [357, 194, 262, 274, 282, 254, 370],
  [345, 258, 254, 282, 274, 262, 342, 278, 356, 370],
  [347, 258, 274, 254, 282, 370, 262, 342, 278, 356],
  [194, 262, 274, 254, 282, 370, 342],
  [195],
  [282, 254, 274, 370],
  [254, 274, 370],
  [425],
  [430, 426, 446, 434, 444, 438, 452, 460],
  [431, 282, 270, 292, 290],
  [427, 442, 270, 292, 290, 446, 454, 444, 282, 452],
  [433],
  [270, 290, 282, 428, 446, 454, 444, 442, 452, 448],
  [290, 428, 282, 446, 454, 444, 442, 452, 448],
  [371],
  [291],
  [254],
  [429]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [435],
  [442, 454, 446, 452, 444],
  [443],
  [452, 446, 444],
  [204, 438, 444, 448, 450, 456, 460],
  [205],
  [453],
  [444],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])))) else (if i < 380 then (if i < 320 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []))) else (if i < 440 then (if i < 400 then rowsAtPart19[i-380]?.getD [] else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 0, 11),
  (1, 1, 0, 14),
  (1, 1, 0, 15),
  (1, 1, 3, 4),
  (1, 1, 3, 11),
  (1, 1, 3, 14),
  (1, 1, 3, 15),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 9),
  (1, 1, 4, 12),
  (1, 1, 4, 16),
  (1, 1, 4, 17),
  (1, 1, 4, 18),
  (1, 1, 4, 20),
  (1, 1, 5, 11),
  (1, 1, 5, 14),
  (1, 1, 5, 15),
  (1, 1, 7, 11)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 7, 14),
  (1, 1, 7, 15),
  (1, 1, 9, 11),
  (1, 1, 9, 14),
  (1, 1, 9, 15),
  (1, 1, 11, 12),
  (1, 1, 11, 15),
  (1, 1, 11, 18),
  (1, 1, 11, 20),
  (1, 1, 12, 14),
  (1, 1, 12, 15),
  (1, 1, 14, 15),
  (1, 1, 14, 18),
  (1, 1, 14, 20),
  (1, 1, 15, 16),
  (1, 1, 15, 17),
  (1, 1, 15, 18),
  (1, 1, 15, 20),
  (1, 4, 0, 3),
  (1, 4, 0, 13)
]

def keysAtPart2 : Array (Key) := #[
  (1, 4, 1, 3),
  (1, 4, 1, 8),
  (1, 4, 1, 10),
  (1, 4, 1, 11),
  (1, 4, 1, 13),
  (1, 4, 1, 16),
  (1, 4, 1, 17),
  (1, 4, 1, 18),
  (1, 4, 1, 19),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 3, 16),
  (1, 4, 3, 17),
  (1, 4, 3, 18),
  (1, 4, 3, 19)
]

def keysAtPart3 : Array (Key) := #[
  (1, 4, 3, 20),
  (1, 4, 7, 13),
  (1, 4, 8, 11),
  (1, 4, 8, 13),
  (1, 4, 8, 16),
  (1, 4, 8, 17),
  (1, 4, 8, 18),
  (1, 4, 9, 13),
  (1, 4, 10, 11),
  (1, 4, 10, 13),
  (1, 4, 10, 16),
  (1, 4, 10, 17),
  (1, 4, 10, 18),
  (1, 4, 11, 12),
  (1, 4, 11, 13),
  (1, 4, 11, 19),
  (1, 4, 12, 13),
  (1, 4, 12, 16),
  (1, 4, 12, 17),
  (1, 4, 12, 18)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 13, 16),
  (1, 4, 13, 17),
  (1, 4, 13, 18),
  (1, 4, 13, 19),
  (1, 4, 13, 20),
  (1, 4, 15, 16),
  (1, 4, 15, 17),
  (1, 4, 16, 18),
  (1, 4, 16, 19),
  (1, 4, 17, 18),
  (1, 4, 17, 19),
  (1, 4, 18, 19),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 13),
  (1, 6, 1, 2),
  (1, 6, 1, 3),
  (1, 6, 1, 4),
  (1, 6, 1, 5)
]

def keysAtPart5 : Array (Key) := #[
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 1, 13),
  (1, 6, 1, 14),
  (1, 6, 1, 15),
  (1, 6, 1, 16),
  (1, 6, 1, 17),
  (1, 6, 1, 18),
  (1, 6, 1, 19),
  (1, 6, 1, 20),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 13),
  (1, 6, 3, 4),
  (1, 6, 3, 5),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 11)
]

def keysAtPart6 : Array (Key) := #[
  (1, 6, 3, 12),
  (1, 6, 3, 13),
  (1, 6, 3, 14),
  (1, 6, 3, 15),
  (1, 6, 3, 16),
  (1, 6, 3, 17),
  (1, 6, 3, 18),
  (1, 6, 3, 19),
  (1, 6, 3, 20),
  (1, 6, 4, 5),
  (1, 6, 4, 13),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 14),
  (1, 6, 5, 15),
  (1, 6, 5, 18),
  (1, 6, 5, 19),
  (1, 6, 5, 20)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 9, 12),
  (1, 6, 9, 13),
  (1, 6, 9, 15),
  (1, 6, 9, 18),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 10, 15),
  (1, 6, 10, 18),
  (1, 6, 10, 19),
  (1, 6, 11, 12),
  (1, 6, 11, 13),
  (1, 6, 11, 15),
  (1, 6, 11, 18),
  (1, 6, 11, 19),
  (1, 6, 12, 13),
  (1, 6, 12, 20),
  (1, 6, 13, 14),
  (1, 6, 13, 15),
  (1, 6, 13, 18),
  (1, 6, 13, 19)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 13, 20),
  (1, 6, 15, 16),
  (1, 6, 15, 17),
  (1, 6, 15, 19),
  (1, 6, 16, 18),
  (1, 6, 17, 18),
  (1, 6, 18, 19),
  (1, 8, 0, 1),
  (1, 8, 0, 3),
  (1, 8, 0, 5),
  (1, 8, 0, 7),
  (1, 8, 0, 10),
  (1, 8, 0, 13),
  (1, 8, 0, 17),
  (1, 8, 1, 2),
  (1, 8, 1, 4),
  (1, 8, 1, 6),
  (1, 8, 1, 12),
  (1, 8, 1, 14),
  (1, 8, 1, 16)
]

def keysAtPart9 : Array (Key) := #[
  (1, 8, 1, 17),
  (1, 8, 1, 20),
  (1, 8, 2, 3),
  (1, 8, 2, 5),
  (1, 8, 2, 7),
  (1, 8, 2, 10),
  (1, 8, 2, 13),
  (1, 8, 2, 17),
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 12),
  (1, 8, 3, 14),
  (1, 8, 3, 16),
  (1, 8, 3, 17),
  (1, 8, 3, 20),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 10),
  (1, 8, 4, 13),
  (1, 8, 5, 6)
]

def keysAtPart10 : Array (Key) := #[
  (1, 8, 5, 12),
  (1, 8, 5, 14),
  (1, 8, 5, 16),
  (1, 8, 5, 17),
  (1, 8, 5, 20),
  (1, 8, 6, 7),
  (1, 8, 6, 10),
  (1, 8, 6, 13),
  (1, 8, 7, 12),
  (1, 8, 7, 14),
  (1, 8, 7, 16),
  (1, 8, 7, 17),
  (1, 8, 7, 20),
  (1, 8, 10, 12),
  (1, 8, 10, 14),
  (1, 8, 10, 16),
  (1, 8, 10, 17),
  (1, 8, 10, 20),
  (1, 8, 11, 16),
  (1, 8, 11, 17)
]

def keysAtPart11 : Array (Key) := #[
  (1, 8, 12, 13),
  (1, 8, 13, 14),
  (1, 8, 13, 16),
  (1, 8, 13, 17),
  (1, 8, 13, 20),
  (1, 8, 15, 16),
  (1, 8, 15, 17),
  (1, 8, 16, 18),
  (1, 8, 16, 20),
  (1, 8, 17, 18),
  (1, 8, 17, 20),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 2, 12),
  (1, 10, 2, 13),
  (1, 10, 2, 16),
  (1, 10, 2, 17),
  (1, 10, 2, 20)
]

def keysAtPart12 : Array (Key) := #[
  (1, 10, 3, 4),
  (1, 10, 3, 6),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 3, 14),
  (1, 10, 3, 17),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 9),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 4, 16),
  (1, 10, 4, 20),
  (1, 10, 5, 6),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 5, 16),
  (1, 10, 5, 17)
]

def keysAtPart13 : Array (Key) := #[
  (1, 10, 6, 7),
  (1, 10, 6, 9),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 6, 16),
  (1, 10, 6, 20),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 7, 16),
  (1, 10, 7, 17),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 14),
  (1, 10, 9, 16),
  (1, 10, 9, 17),
  (1, 10, 11, 12),
  (1, 10, 11, 13)
]

def keysAtPart14 : Array (Key) := #[
  (1, 10, 11, 16),
  (1, 10, 11, 17),
  (1, 10, 11, 20),
  (1, 10, 12, 13),
  (1, 10, 12, 15),
  (1, 10, 12, 16),
  (1, 10, 12, 18),
  (1, 10, 12, 20),
  (1, 10, 13, 14),
  (1, 10, 13, 15),
  (1, 10, 13, 18),
  (1, 10, 13, 20),
  (1, 10, 14, 16),
  (1, 10, 14, 20),
  (1, 10, 15, 16),
  (1, 10, 15, 17),
  (1, 10, 16, 18),
  (1, 10, 16, 20),
  (1, 10, 17, 18),
  (1, 10, 17, 20)
]

def keysAtPart15 : Array (Key) := #[
  (1, 13, 0, 4),
  (1, 13, 0, 11),
  (1, 13, 0, 14),
  (1, 13, 0, 15),
  (1, 13, 4, 5),
  (1, 13, 4, 7),
  (1, 13, 4, 9),
  (1, 13, 4, 12),
  (1, 13, 4, 16),
  (1, 13, 4, 17),
  (1, 13, 4, 18),
  (1, 13, 4, 20),
  (1, 13, 5, 11),
  (1, 13, 5, 14),
  (1, 13, 5, 15),
  (1, 13, 7, 11),
  (1, 13, 7, 14),
  (1, 13, 7, 15),
  (1, 13, 9, 11),
  (1, 13, 9, 14)
]

def keysAtPart16 : Array (Key) := #[
  (1, 13, 9, 15),
  (1, 13, 11, 12),
  (1, 13, 11, 16),
  (1, 13, 11, 17),
  (1, 13, 11, 18),
  (1, 13, 11, 20),
  (1, 13, 12, 14),
  (1, 13, 12, 15),
  (1, 13, 14, 16),
  (1, 13, 14, 17),
  (1, 13, 14, 18),
  (1, 13, 14, 20),
  (1, 13, 15, 16),
  (1, 13, 15, 17),
  (1, 13, 15, 18),
  (1, 13, 15, 20),
  (1, 19, 0, 1),
  (1, 19, 0, 3),
  (1, 19, 0, 5),
  (1, 19, 0, 7)
]

def keysAtPart17 : Array (Key) := #[
  (1, 19, 0, 13),
  (1, 19, 0, 15),
  (1, 19, 0, 16),
  (1, 19, 0, 18),
  (1, 19, 1, 2),
  (1, 19, 1, 4),
  (1, 19, 1, 6),
  (1, 19, 1, 11),
  (1, 19, 1, 14),
  (1, 19, 1, 15),
  (1, 19, 1, 16),
  (1, 19, 1, 17),
  (1, 19, 1, 20),
  (1, 19, 2, 3),
  (1, 19, 2, 5),
  (1, 19, 2, 7),
  (1, 19, 2, 13),
  (1, 19, 2, 15),
  (1, 19, 2, 18),
  (1, 19, 3, 4)
]

def keysAtPart18 : Array (Key) := #[
  (1, 19, 3, 6),
  (1, 19, 3, 11),
  (1, 19, 3, 14),
  (1, 19, 3, 16),
  (1, 19, 3, 17),
  (1, 19, 3, 20),
  (1, 19, 4, 5),
  (1, 19, 4, 7),
  (1, 19, 4, 13),
  (1, 19, 4, 15),
  (1, 19, 4, 16),
  (1, 19, 5, 6),
  (1, 19, 5, 11),
  (1, 19, 5, 14),
  (1, 19, 5, 16),
  (1, 19, 5, 17),
  (1, 19, 5, 20),
  (1, 19, 6, 7),
  (1, 19, 6, 13),
  (1, 19, 6, 15)
]

def keysAtPart19 : Array (Key) := #[
  (1, 19, 7, 11),
  (1, 19, 7, 14),
  (1, 19, 7, 16),
  (1, 19, 7, 17),
  (1, 19, 7, 20),
  (1, 19, 11, 13),
  (1, 19, 11, 15),
  (1, 19, 11, 16),
  (1, 19, 11, 18),
  (1, 19, 12, 15),
  (1, 19, 12, 18),
  (1, 19, 13, 14),
  (1, 19, 13, 16),
  (1, 19, 13, 17),
  (1, 19, 13, 20),
  (1, 19, 14, 15),
  (1, 19, 14, 16),
  (1, 19, 14, 18),
  (1, 19, 15, 16),
  (1, 19, 15, 17)
]

def keysAtPart20 : Array (Key) := #[
  (1, 19, 15, 20),
  (1, 19, 16, 18),
  (1, 19, 16, 20),
  (1, 19, 17, 18),
  (1, 19, 18, 20),
  (2, 1362581, 0, 0),
  (2, 1364053, 0, 0),
  (2, 1879722, 0, 0),
  (2, 1424043, 0, 0),
  (2, 370346, 0, 0),
  (2, 1366679, 0, 0),
  (2, 51228, 0, 0),
  (2, 1628053, 0, 0),
  (2, 306602, 0, 0),
  (2, 1366357, 0, 0),
  (2, 585042, 0, 0),
  (2, 832874, 0, 0),
  (2, 59412, 0, 0),
  (2, 558418, 0, 0),
  (2, 1356461, 0, 0)
]

def keysAtPart21 : Array (Key) := #[
  (2, 835920, 0, 0),
  (2, 838996, 0, 0),
  (2, 831914, 0, 0),
  (2, 1419947, 0, 0),
  (2, 1892247, 0, 0),
  (2, 1869736, 0, 0),
  (2, 1355435, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 160 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))))) else (if i < 320 then (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)))) else (if i < 380 then (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0))) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(96, 255), (112, 259), (406, 0)],
  [(427, 257), (412, 260), (98, 255), (115, 259), (406, 0)],
  [(41, 171), (50, 175), (428, 262), (113, 257), (129, 261), (412, 0)],
  [(45, 171), (56, 175), (64, 185), (70, 189), (77, 193), (80, 195), (85, 199), (87, 205), (88, 207), (416, 0)],
  [(430, 201), (405, 194), (39, 169), (61, 183), (67, 187), (84, 209), (417, 0)],
  [(81, 195), (86, 199), (416, 0)],
  [(432, 203), (431, 50), (0, 43), (4, 49), (8, 53), (9, 57), (11, 67), (12, 75), (13, 77), (14, 79), (15, 83), (418, 0)],
  [(1, 43), (5, 49), (16, 53), (19, 57), (22, 61), (25, 67), (26, 73), (27, 79), (28, 83), (419, 0)],
  [(434, 65), (433, 70), (2, 43), (6, 49), (17, 53), (20, 57), (29, 67), (32, 79), (33, 83), (419, 0)],
  [(434, 65), (432, 203), (435, 60), (10, 51), (23, 71), (431, 0)],
  [(92, 255), (93, 259), (94, 263), (406, 0)],
  [(430, 201), (406, 258), (427, 257), (437, 253), (115, 261), (120, 277), (122, 281), (123, 283), (126, 289), (128, 293), (424, 0)],
  [(430, 201), (427, 257), (437, 253), (438, 254), (98, 261), (103, 277), (105, 281), (106, 283), (111, 293), (412, 0)],
  [(348, 801), (362, 805), (373, 809), (381, 813), (391, 825), (395, 829), (396, 831), (397, 835), (409, 0)],
  [(409, 834), (343, 799), (358, 803), (388, 821), (390, 823), (403, 833), (404, 839), (420, 0)],
  [(345, 801), (359, 805), (366, 809), (367, 813), (368, 825), (369, 829), (370, 831), (441, 0)],
  [(413, 376), (181, 339), (204, 347), (212, 351), (224, 363), (414, 0)],
  [(179, 339), (192, 343), (202, 347), (210, 351), (215, 357), (218, 359), (222, 363), (225, 367), (227, 373), (228, 377), (407, 0)],
  [(444, 369), (414, 370), (219, 359), (226, 367), (229, 373), (407, 0)],
  [(117, 271), (124, 285), (125, 287), (127, 291), (438, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(444, 369), (446, 259), (413, 288), (143, 271), (164, 285), (165, 287), (166, 291), (406, 0)],
  [(430, 201), (94, 253), (113, 257), (129, 261), (131, 271), (134, 277), (135, 281), (137, 289), (138, 291), (139, 293), (424, 0)],
  [(430, 201), (448, 263), (447, 278), (95, 253), (114, 257), (130, 261), (141, 271), (154, 277), (156, 281), (158, 289), (159, 291), (160, 293), (424, 0)],
  [(336, 801), (337, 805), (338, 809), (339, 813), (340, 825), (341, 829), (342, 831), (441, 0)],
  [(440, 827), (442, 807), (450, 799), (441, 800), (344, 803), (346, 811), (347, 821), (351, 833), (352, 839), (422, 0)],
  [(450, 799), (451, 830), (350, 801), (387, 821), (401, 835), (402, 839), (426, 0)],
  [(440, 827), (442, 807), (450, 799), (355, 803), (377, 811), (380, 821), (382, 831), (383, 833), (384, 839), (422, 0)],
  [(440, 827), (442, 807), (450, 799), (354, 803), (371, 811), (375, 833), (422, 0)],
  [(360, 805), (377, 813), (378, 825), (379, 829), (452, 0)],
  [(440, 827), (442, 807), (450, 799), (353, 803), (360, 811), (364, 833), (422, 0)],
  [(383, 813), (393, 825), (399, 829), (452, 0)],
  [(361, 805), (372, 809), (380, 813), (385, 825), (386, 829), (452, 0)],
  [(440, 827), (442, 807), (450, 799), (356, 803), (385, 821), (392, 831), (394, 839), (422, 0)],
  [(450, 799), (453, 813), (455, 811), (457, 833), (458, 821), (459, 825), (452, 828), (349, 801), (357, 803), (389, 823), (398, 831), (400, 839), (420, 0)],
  [(372, 821), (374, 831), (376, 839), (454, 0)],
  [(101, 255), (118, 259), (132, 263), (144, 277), (145, 279), (146, 283), (147, 289), (148, 291), (458, 821), (461, 809), (460, 804), (363, 831), (365, 839), (456, 0)],
  [(458, 821), (461, 809), (460, 804), (363, 831), (365, 839), (456, 0)],
  [(434, 65), (3, 43), (7, 49), (18, 53), (21, 57), (24, 61), (30, 67), (31, 71), (34, 75), (35, 77), (36, 79), (37, 83), (418, 0)],
  [(300, 547), (304, 557), (305, 561), (306, 565), (307, 571), (308, 579), (309, 581), (310, 583), (311, 587), (415, 0)],
  [(46, 171), (57, 175), (65, 185), (71, 189), (78, 193), (81, 195), (86, 199), (89, 205), (90, 207), (416, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(462, 273), (466, 203), (97, 255), (116, 263), (119, 275), (121, 279), (446, 0)],
  [(462, 273), (142, 271), (161, 285), (162, 287), (406, 0)],
  [(430, 201), (466, 203), (43, 171), (53, 175), (62, 185), (68, 189), (73, 193), (74, 195), (75, 207), (405, 0)],
  [(430, 201), (462, 273), (466, 203), (95, 253), (104, 255), (114, 257), (130, 261), (141, 271), (150, 275), (154, 277), (156, 281), (157, 283), (158, 289), (159, 291), (160, 293), (424, 0)],
  [(462, 273), (109, 255), (126, 259), (137, 263), (143, 271), (152, 275), (158, 279), (164, 285), (165, 287), (166, 291), (406, 0)],
  [(301, 547), (312, 557), (315, 561), (318, 565), (321, 571), (322, 579), (323, 581), (324, 583), (325, 587), (415, 0)],
  [(430, 201), (465, 555), (466, 203), (472, 569), (319, 575), (320, 577), (38, 169), (40, 171), (49, 183), (50, 185), (51, 187), (52, 189), (54, 193), (55, 195), (58, 205), (59, 207), (60, 209), (411, 0)],
  [(303, 547), (314, 557), (317, 561), (320, 565), (327, 571), (332, 579), (333, 581), (334, 583), (335, 587), (415, 0)],
  [(430, 201), (465, 555), (466, 203), (472, 569), (474, 577), (38, 169), (40, 171), (49, 183), (50, 185), (51, 187), (52, 189), (54, 193), (55, 195), (58, 205), (59, 207), (60, 209), (473, 565), (411, 574), (302, 547), (313, 557), (316, 561), (326, 571), (328, 579), (329, 581), (330, 583), (331, 587), (415, 0)],
  [(462, 273), (466, 203), (475, 175), (99, 255), (133, 275), (136, 283), (448, 0)],
  [(444, 369), (167, 339), (168, 343), (169, 347), (170, 351), (171, 357), (172, 363), (173, 371), (414, 0)],
  [(462, 273), (466, 203), (475, 175), (477, 337), (182, 341), (188, 345), (189, 349), (190, 361), (191, 365), (194, 377), (449, 0)],
  [(444, 369), (174, 339), (182, 343), (183, 347), (184, 351), (185, 357), (186, 363), (187, 371), (414, 0)],
  [(444, 369), (462, 273), (471, 289), (477, 337), (479, 341), (175, 345), (176, 349), (177, 361), (178, 365), (443, 0)],
  [(444, 369), (462, 273), (471, 289), (477, 337), (479, 341), (480, 339), (414, 362), (198, 345), (207, 349), (220, 361), (221, 365), (443, 0)],
  [(462, 273), (466, 203), (475, 175), (477, 337), (479, 341), (197, 345), (206, 349), (213, 361), (214, 365), (217, 377), (449, 0)],
  [(195, 347), (196, 351), (481, 0)],
  [(444, 369), (462, 273), (471, 289), (477, 337), (479, 341), (195, 345), (199, 349), (200, 361), (201, 365), (443, 0)],
  [(444, 369), (462, 273), (471, 289), (475, 175), (477, 337), (479, 341), (482, 357), (467, 259), (470, 279), (483, 345), (484, 347), (481, 350), (205, 349), (208, 361), (209, 365), (443, 0)],
  [(464, 73), (475, 175), (44, 171), (63, 185), (69, 189), (76, 193), (82, 205), (83, 207), (436, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(462, 273), (466, 203), (475, 175), (486, 195), (448, 263), (478, 343), (485, 0)],
  [(475, 175), (486, 195), (487, 282), (467, 259), (470, 279), (476, 263), (163, 291), (468, 0)],
  [(231, 427), (232, 431), (233, 435), (234, 439), (235, 445), (236, 447), (237, 453), (238, 455), (239, 461), (421, 0)],
  [(421, 454), (281, 443), (295, 451), (298, 457), (408, 0)],
  [(462, 273), (471, 289), (475, 175), (486, 195), (489, 425), (246, 429), (253, 433), (254, 443), (255, 445), (256, 447), (257, 449), (258, 453), (259, 455), (467, 259), (476, 263), (425, 0)],
  [(462, 273), (471, 289), (475, 175), (486, 195), (489, 425), (240, 429), (241, 433), (244, 449), (467, 259), (476, 263), (425, 0)],
  [(241, 427), (253, 431), (260, 435), (261, 439), (262, 445), (263, 447), (264, 453), (265, 461), (490, 0)],
  [(462, 273), (471, 289), (475, 175), (486, 195), (489, 425), (493, 433), (467, 259), (470, 279), (476, 263), (425, 292), (111, 255), (155, 277), (463, 0)],
  [(471, 289), (475, 175), (486, 195), (494, 270), (467, 259), (470, 279), (476, 263), (100, 255), (140, 277), (463, 0)],
  [(180, 339), (193, 343), (203, 347), (211, 351), (216, 357), (223, 363), (230, 377), (445, 0)],
  [(496, 371), (110, 255), (153, 275), (488, 0)],
  [(471, 289), (475, 175), (486, 195), (496, 371), (497, 291), (467, 259), (470, 279), (476, 263), (488, 274), (149, 277), (151, 283), (463, 0)],
  [(240, 427), (246, 431), (247, 435), (248, 439), (249, 445), (250, 447), (251, 453), (252, 461), (490, 0)],
  [(497, 291), (498, 254), (499, 429), (266, 443), (267, 445), (268, 447), (269, 449), (270, 453), (271, 455), (106, 283), (495, 0)],
  [(497, 291), (498, 254), (499, 429), (500, 435), (100, 271), (106, 283), (111, 293), (494, 448), (491, 431), (492, 427), (275, 439), (293, 461), (421, 0)],
  [(500, 435), (242, 427), (254, 431), (272, 439), (278, 445), (279, 447), (280, 453), (282, 461), (490, 0)],
  [(497, 291), (498, 254), (500, 435), (502, 443), (100, 271), (106, 283), (111, 293), (501, 454), (491, 431), (245, 427), (277, 439), (299, 461), (490, 0)],
  [(430, 201), (462, 273), (466, 203), (469, 191), (471, 289), (475, 175), (486, 195), (489, 425), (497, 291), (498, 254), (499, 429), (500, 435), (502, 443), (470, 279), (476, 263), (92, 253), (100, 271), (102, 275), (103, 277), (105, 281), (106, 283), (107, 285), (108, 287), (111, 293), (439, 170), (429, 185), (42, 189), (48, 207), (410, 0)],
  [(430, 201), (466, 203), (475, 175), (486, 195), (47, 171), (66, 185), (72, 189), (79, 193), (91, 207), (405, 0)],
  [(505, 205), (276, 439), (285, 445), (292, 449), (294, 451), (296, 457), (297, 461), (504, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(505, 205), (506, 453), (503, 446), (274, 439), (288, 449), (289, 451), (290, 457), (291, 461), (504, 0)],
  [(500, 435), (502, 443), (506, 453), (507, 444), (243, 427), (255, 431), (273, 439), (283, 447), (284, 451), (286, 457), (287, 461), (423, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 467 then (if i < 447 then hintsAtPart0[i-427]?.getD [] else hintsAtPart1[i-447]?.getD []) else (if i < 487 then hintsAtPart2[i-467]?.getD [] else (if i < 507 then hintsAtPart3[i-487]?.getD [] else hintsAtPart4[i-507]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (427+i)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk0 : (List.range' 0 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk16 : (List.range' 16 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk32 : (List.range' 32 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk48 : (List.range' 48 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk64 : (List.range' 64 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk80 : (List.range' 80 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk96 : (List.range' 96 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk112 : (List.range' 112 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk128 : (List.range' 128 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk144 : (List.range' 144 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk160 : (List.range' 160 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk176 : (List.range' 176 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk192 : (List.range' 192 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk208 : (List.range' 208 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk224 : (List.range' 224 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk240 : (List.range' 240 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk256 : (List.range' 256 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk272 : (List.range' 272 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk288 : (List.range' 288 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk304 : (List.range' 304 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk320 : (List.range' 320 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk336 : (List.range' 336 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk352 : (List.range' 352 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk368 : (List.range' 368 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk384 : (List.range' 384 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk400 : (List.range' 400 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk416 : (List.range' 416 11).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 427) : testSeed i = true := by
  have partition : List.range 427 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 11) := by decide +kernel
  have all : (List.range 427).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk12 : (List.range' 12 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk24 : (List.range' 24 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk36 : (List.range' 36 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk48 : (List.range' 48 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk60 : (List.range' 60 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk72 : (List.range' 72 10).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 82) : testRup i = true := by
  have partition : List.range 82 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 10) := by decide +kernel
  have all : (List.range 82).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 427 508 allSeeds
  · intro j lo hi
    have check := allRup (j-427) (by omega)
    have e : 427+(j-427) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30653_aux

theorem PEqualNP.Outside.L_lib_30653 :
    let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [15, 16], [5, 6], [17, 18], [7, 8], [8, 9], [9, 19], [10, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5, 16], [4, 5], [6, 7, 18], [6, 7], [9, 10], [0, 10]]
    ∀ M : List (List ℕ), M.length = 21 →
      (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 15 ∧ q 0 = 17 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30653_aux.verified M hM
