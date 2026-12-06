import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29704_aux
def base : List (List ℕ) := [[1, 9], [4, 5], [3, 7], [0, 1], [5, 11], [6, 7], [2, 13], [8, 9], [3, 9], [10, 11], [1, 11], [12, 13], [5, 13], [3, 7]]
def n : ℕ := 14
def s : ℕ := 2
def t : ℕ := 3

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
  [5, 7],
  [5, 9],
  [5, 13],
  [5, 17],
  [5, 21],
  [5, 23],
  [5, 27],
  [7, 9],
  [7, 11],
  [7, 13],
  [7, 15],
  [7, 21],
  [9, 11],
  [9, 13],
  [9, 15],
  [9, 17],
  [9, 21],
  [9, 25],
  [9, 27],
  [11, 13]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [11, 17],
  [11, 21],
  [11, 23],
  [11, 27],
  [13, 15],
  [13, 17],
  [13, 21],
  [13, 25],
  [13, 27],
  [15, 17],
  [15, 21],
  [15, 23],
  [15, 27],
  [17, 21],
  [21, 23],
  [21, 25],
  [21, 27],
  [29, 33],
  [29, 43],
  [33, 35]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [33, 41],
  [33, 47],
  [33, 49],
  [33, 51],
  [33, 53],
  [33, 55],
  [35, 43],
  [41, 43],
  [41, 47],
  [41, 49],
  [41, 51],
  [41, 53],
  [43, 47],
  [43, 49],
  [43, 51],
  [43, 53],
  [43, 55],
  [45, 47],
  [45, 49],
  [47, 51]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [47, 53],
  [49, 51],
  [49, 53],
  [57, 59],
  [57, 65],
  [57, 67],
  [57, 73],
  [57, 83],
  [59, 73],
  [59, 75],
  [59, 79],
  [59, 83],
  [65, 75],
  [65, 77],
  [65, 79],
  [65, 83],
  [67, 73],
  [67, 75],
  [67, 77],
  [67, 79]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [67, 83],
  [69, 83],
  [73, 75],
  [73, 77],
  [73, 83],
  [75, 83],
  [77, 83],
  [79, 83],
  [81, 83],
  [113, 117],
  [113, 127],
  [113, 129],
  [113, 131],
  [113, 137],
  [115, 117],
  [115, 127],
  [115, 129],
  [115, 131],
  [115, 137],
  [117, 119]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [117, 125],
  [117, 129],
  [117, 137],
  [117, 139],
  [119, 127],
  [119, 131],
  [125, 127],
  [125, 131],
  [125, 137],
  [127, 129],
  [127, 137],
  [127, 139],
  [129, 131],
  [129, 133],
  [129, 137],
  [131, 137],
  [131, 139],
  [133, 137],
  [137, 139],
  [141, 145]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [145, 147],
  [145, 157],
  [145, 159],
  [145, 163],
  [145, 165],
  [145, 167],
  [157, 159],
  [157, 161],
  [157, 163],
  [159, 167],
  [161, 167],
  [163, 167],
  [165, 167],
  [171, 183],
  [171, 185],
  [171, 187],
  [171, 191],
  [177, 183],
  [177, 185],
  [177, 187]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [177, 191],
  [179, 183],
  [179, 185],
  [179, 187],
  [179, 191],
  [183, 189],
  [185, 189],
  [187, 189],
  [189, 191],
  [197, 199],
  [197, 201],
  [197, 205],
  [197, 209],
  [197, 217],
  [197, 219],
  [197, 221],
  [197, 223],
  [199, 201],
  [199, 223],
  [201, 203]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [201, 205],
  [201, 219],
  [201, 223],
  [203, 205],
  [203, 209],
  [203, 217],
  [203, 219],
  [203, 221],
  [203, 223],
  [205, 223],
  [209, 219],
  [209, 223],
  [217, 219],
  [217, 223],
  [219, 223],
  [221, 223],
  [225, 227],
  [225, 233],
  [225, 237],
  [225, 245]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [225, 247],
  [225, 249],
  [225, 251],
  [227, 233],
  [227, 247],
  [227, 249],
  [227, 251],
  [233, 247],
  [233, 249],
  [233, 251],
  [235, 247],
  [235, 251],
  [237, 247],
  [237, 249],
  [239, 247],
  [239, 251],
  [245, 247],
  [245, 249],
  [245, 251],
  [247, 249]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [247, 251],
  [249, 251],
  [253, 255],
  [253, 261],
  [253, 265],
  [255, 259],
  [255, 277],
  [255, 279],
  [257, 259],
  [257, 279],
  [259, 261],
  [259, 263],
  [259, 265],
  [259, 267],
  [259, 277],
  [259, 279],
  [261, 265],
  [261, 277],
  [261, 279],
  [263, 279]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [265, 277],
  [265, 279],
  [267, 279],
  [277, 279],
  [281, 289],
  [281, 305],
  [281, 307],
  [285, 287],
  [285, 289],
  [285, 307],
  [287, 289],
  [287, 291],
  [287, 293],
  [287, 295],
  [287, 297],
  [287, 299],
  [287, 305],
  [287, 307],
  [289, 291],
  [289, 293]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [289, 295],
  [289, 297],
  [289, 305],
  [289, 307],
  [291, 307],
  [293, 307],
  [295, 307],
  [297, 307],
  [299, 307],
  [305, 307],
  [309, 311],
  [309, 313],
  [309, 319],
  [309, 321],
  [309, 329],
  [311, 313],
  [311, 315],
  [311, 317],
  [311, 319],
  [311, 321]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [311, 323],
  [311, 325],
  [311, 327],
  [311, 329],
  [313, 315],
  [315, 317],
  [315, 319],
  [315, 321],
  [315, 323],
  [315, 325],
  [315, 329],
  [317, 319],
  [317, 321],
  [317, 329],
  [319, 323],
  [321, 323],
  [323, 329],
  [337, 339],
  [337, 343],
  [337, 349]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [337, 357],
  [339, 341],
  [339, 349],
  [339, 351],
  [339, 353],
  [339, 355],
  [339, 357],
  [339, 359],
  [341, 343],
  [341, 349],
  [343, 349],
  [343, 351],
  [343, 353],
  [343, 355],
  [343, 357],
  [343, 359],
  [345, 349],
  [345, 357],
  [349, 351],
  [349, 353]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [349, 355],
  [349, 357],
  [351, 357],
  [353, 357],
  [365, 367],
  [365, 375],
  [365, 381],
  [367, 375],
  [367, 377],
  [367, 381],
  [367, 383],
  [367, 387],
  [367, 389],
  [373, 375],
  [373, 381],
  [375, 377],
  [375, 381],
  [375, 383],
  [375, 385],
  [375, 387]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [375, 389],
  [381, 383],
  [381, 385],
  [381, 387],
  [381, 389],
  [32, 42, 46, 48, 50, 52],
  [286, 288, 290, 292, 304, 306],
  [116, 126, 128, 130, 136],
  [338, 342, 348, 356],
  [310, 314, 318, 320, 328],
  [56, 72, 74, 78, 82],
  [4, 8, 10, 14, 20, 24],
  [6, 8, 12, 20, 22, 26, 226, 232, 236, 244, 246, 250],
  [224, 232, 244, 246, 248, 250],
  [224, 246, 248, 250],
  [6, 8, 16, 20, 22, 26, 198, 202, 204, 216, 218, 222],
  [196, 202, 218, 222],
  [196, 198, 202, 204, 216, 218, 312, 318, 320, 322],
  [196, 198, 202, 204, 216, 218, 220, 340, 348, 350],
  [280, 286, 288, 292, 296, 306]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [112, 114, 118, 124, 128, 136, 138, 280, 286, 290, 292, 296, 304, 306],
  [116, 126, 130, 132, 136],
  [58, 66, 72, 366, 374, 380],
  [224, 226, 232, 244, 246, 312, 318, 320, 322, 324],
  [32, 40, 42, 46, 48, 280, 286, 296, 304, 306],
  [224, 244, 250, 284, 288, 290, 292, 294, 296, 304],
  [4, 8, 10, 12, 14, 22, 24, 284, 288, 290, 292, 294, 298, 304],
  [4, 10, 12, 14, 16, 252, 258, 260, 276, 278],
  [58, 64, 66, 72, 82, 338, 342, 344, 350, 352],
  [116, 124, 126, 128, 130, 138, 340, 348, 350, 352, 354, 358],
  [286, 288, 306],
  [4, 8, 10, 12, 14, 20],
  [4, 10, 12, 14, 20, 24],
  [280, 286, 288, 296, 304, 340, 348, 350, 354, 356],
  [336, 338, 342, 344, 348, 352],
  [56, 58, 64, 66, 74, 76, 78, 80, 224, 226, 232, 234, 238, 244, 246, 248, 364, 366, 372, 374, 382, 384, 386, 388],
  [224, 244, 284, 288, 290, 292, 294, 296, 304, 306],
  [116, 124, 126, 128, 130, 132, 308, 310, 314, 316],
  [196, 202, 208, 216, 222, 284, 288, 290, 294, 304],
  [56, 58, 66, 82, 200, 204, 208, 216, 218, 220, 336, 338, 342, 350]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [182, 184, 186, 190],
  [28, 34, 40, 46, 48, 52, 54, 224, 232, 234, 236, 244, 248, 250, 284, 294, 296, 308, 314, 316, 318, 320, 326, 328],
  [254, 258, 260, 264, 278],
  [56, 66, 72, 74, 80, 254, 256, 260, 264, 278, 364, 374, 380, 382, 388],
  [56, 58, 64, 72, 74, 76, 78, 312, 318, 320, 364, 366, 372, 380, 382, 384, 386],
  [196, 202, 222, 254, 256, 260, 262, 264, 266, 276],
  [56, 58, 66, 74, 76, 80, 224, 226, 234, 238, 244, 248, 364, 366, 374, 382, 384, 388],
  [254, 258, 260, 308, 312, 318, 320, 322, 324, 326],
  [4, 8, 10, 14, 16, 24, 252, 258, 264, 278],
  [144, 158, 160, 162, 166],
  [144, 158, 160, 162, 164, 336, 338, 342, 344, 352],
  [56, 68, 72, 74, 78, 80, 140, 146, 156, 158, 162, 164, 170, 176, 178, 188, 338, 340, 344, 356, 364, 376, 380, 382, 386, 388],
  [144, 156, 166, 224, 226, 232, 234, 244, 246, 248],
  [56, 72, 74, 78, 310, 312, 316, 318, 320, 328, 364, 380, 382, 386],
  [32, 40, 42, 44, 50, 52, 224, 226, 244, 250],
  [56, 58, 66, 200, 204, 208, 216, 218, 220, 222, 364, 366, 374],
  [56, 58, 66, 74, 76, 82, 224, 226, 234, 238, 244, 250, 336, 338, 342, 350, 354, 356],
  [27],
  [12, 4, 10, 14, 20],
  [4, 14, 10, 20]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [297],
  [225, 12, 20, 6, 8, 22],
  [246, 250, 12, 6, 8, 22, 20, 244],
  [287, 304, 244, 288, 290, 292, 224],
  [304, 288, 244, 250, 290, 292, 224],
  [288, 292, 244, 250, 290, 224],
  [115],
  [127, 286, 306, 304, 290, 292, 280],
  [113],
  [117, 306, 286, 128, 290, 292, 304, 136],
  [306, 286, 136, 128, 290, 292, 304, 126],
  [73, 216, 342, 82, 204, 208, 200, 218, 220, 338, 56, 336, 350],
  [59],
  [217],
  [338, 342, 82, 204, 208, 200, 218, 220, 56, 336, 350],
  [339, 196, 202, 218],
  [337, 196, 202, 218],
  [350, 196, 202, 218, 82, 56],
  [196, 202, 218, 82, 56],
  [351]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [348, 342, 336, 338],
  [17],
  [7],
  [245],
  [15, 246, 250],
  [246, 250, 20, 4],
  [288, 290, 250, 224],
  [77, 344, 352, 338, 342],
  [202, 218, 8, 22, 20, 56, 82],
  [128, 126, 340, 348, 352, 354, 358, 306, 290, 292, 304, 286],
  [291],
  [129],
  [357],
  [343, 304, 286, 280, 288],
  [348, 304, 286, 280, 288],
  [20, 225, 250],
  [250, 284, 288, 292, 294, 298, 304],
  [21, 304, 284, 288, 292, 294, 298],
  [202, 56, 288, 294, 304, 8, 22, 20, 284, 82],
  [56, 82, 342, 338, 336, 288, 294, 304, 8, 22, 20, 284]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [82, 344, 352, 338, 342, 336, 288, 294, 304, 8, 22, 20, 284],
  [374, 366, 222, 204, 208, 200, 220, 56, 66, 218, 72],
  [145, 170, 72, 74, 80, 68, 78, 388, 386, 56, 176, 178, 188, 338, 340, 344, 364, 376, 380, 382],
  [167, 352, 344, 336, 338, 342],
  [144, 162, 166, 158, 224, 226, 232, 234, 246, 248],
  [179],
  [171],
  [387, 66, 72],
  [342, 200, 56, 208, 218, 220, 204, 338, 82],
  [293, 343],
  [286, 304, 354, 348, 288, 340],
  [304, 288, 292, 354, 348, 340],
  [288, 292, 354, 348, 340],
  [343],
  [348, 340, 126, 286, 292, 304, 306],
  [82, 66, 72, 344, 352, 338, 56],
  [177],
  [144, 224, 338, 344, 352, 336, 226, 232, 234, 246, 248],
  [375, 380, 188, 386, 78, 56, 68, 80, 74, 338, 340, 344, 145, 72],
  [380, 145, 188, 78, 56, 68, 80, 74, 338, 340, 344, 72, 66]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [251, 66, 56, 188, 338, 340, 344, 72, 352, 336],
  [260, 258, 276, 278, 14, 10, 12, 4],
  [258, 278, 8, 24, 10, 4, 14, 276, 12],
  [53, 306, 286, 304],
  [311, 318, 226, 246, 224, 312, 232],
  [318, 316, 116, 132, 124, 126, 314, 130, 328, 226, 246, 224, 312, 232],
  [316, 312, 116, 132, 124, 126, 314, 328, 226, 246, 224, 130, 232],
  [317],
  [130, 124, 116, 310, 126, 314, 308],
  [307, 21],
  [287, 224],
  [189],
  [83, 251, 338, 340, 344, 352, 336],
  [72, 56, 82, 344, 352, 338],
  [15, 288, 338, 336, 352, 294, 304, 344, 82, 284],
  [288, 304, 20, 10, 224],
  [314, 226, 116, 126, 132, 130, 246, 224, 124, 232, 310],
  [251, 116, 310, 126, 132, 130, 124],
  [56, 338, 82, 234, 224, 238, 250, 226],
  [339, 126, 286, 292, 304, 306]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [381, 248, 66, 250, 224, 226, 234, 56, 80, 238, 338, 74],
  [315, 364, 72, 74, 78, 56, 386, 380, 382],
  [367, 72, 310, 74, 78, 56, 132, 130, 116, 124, 126],
  [380, 72, 310, 74, 78, 56, 116, 124, 126, 130, 132, 66],
  [314, 116, 310, 124, 126, 130, 132],
  [249, 320, 322, 324, 318, 312],
  [305],
  [21, 288],
  [287],
  [288],
  [251],
  [82, 238, 224, 234, 226],
  [51],
  [32, 226, 40, 224, 42],
  [247, 48, 46, 54, 40, 28, 34],
  [311, 226, 246, 224],
  [226, 42, 40, 224],
  [227],
  [224, 246],
  [223, 320, 322, 318, 312]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [57],
  [201, 322, 320, 318, 312],
  [197, 82],
  [218, 82],
  [259, 196, 202, 222],
  [254, 264, 202, 222, 260, 196, 276],
  [246, 278, 276, 258],
  [247, 82],
  [276, 202, 222, 196, 246],
  [82],
  [277],
  [42, 224],
  [247],
  [323],
  [203, 366, 374],
  [310],
  [278, 374, 364, 380, 382, 388],
  [279],
  [367],
  [374]
]

def rowsAtPart25 : Array (List ℕ) := #[
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])))) else (if i < 380 then (if i < 320 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []))) else (if i < 440 then (if i < 400 then rowsAtPart19[i-380]?.getD [] else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 4),
  (1, 0, 2, 6),
  (1, 0, 2, 8),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 13),
  (1, 0, 3, 4),
  (1, 0, 3, 5),
  (1, 0, 3, 6),
  (1, 0, 3, 7),
  (1, 0, 3, 10),
  (1, 0, 4, 5),
  (1, 0, 4, 6),
  (1, 0, 4, 7),
  (1, 0, 4, 8),
  (1, 0, 4, 10),
  (1, 0, 4, 12),
  (1, 0, 4, 13),
  (1, 0, 5, 6)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 5, 8),
  (1, 0, 5, 10),
  (1, 0, 5, 11),
  (1, 0, 5, 13),
  (1, 0, 6, 7),
  (1, 0, 6, 8),
  (1, 0, 6, 10),
  (1, 0, 6, 12),
  (1, 0, 6, 13),
  (1, 0, 7, 8),
  (1, 0, 7, 10),
  (1, 0, 7, 11),
  (1, 0, 7, 13),
  (1, 0, 8, 10),
  (1, 0, 10, 11),
  (1, 0, 10, 12),
  (1, 0, 10, 13),
  (1, 1, 0, 2),
  (1, 1, 0, 7),
  (1, 1, 2, 3)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 2, 6),
  (1, 1, 2, 9),
  (1, 1, 2, 10),
  (1, 1, 2, 11),
  (1, 1, 2, 12),
  (1, 1, 2, 13),
  (1, 1, 3, 7),
  (1, 1, 6, 7),
  (1, 1, 6, 9),
  (1, 1, 6, 10),
  (1, 1, 6, 11),
  (1, 1, 6, 12),
  (1, 1, 7, 9),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 8, 9),
  (1, 1, 8, 10),
  (1, 1, 9, 11)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 9, 12),
  (1, 1, 10, 11),
  (1, 1, 10, 12),
  (1, 2, 0, 1),
  (1, 2, 0, 4),
  (1, 2, 0, 5),
  (1, 2, 0, 8),
  (1, 2, 0, 13),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 11),
  (1, 2, 1, 13),
  (1, 2, 4, 9),
  (1, 2, 4, 10),
  (1, 2, 4, 11),
  (1, 2, 4, 13),
  (1, 2, 5, 8),
  (1, 2, 5, 9),
  (1, 2, 5, 10),
  (1, 2, 5, 11)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 5, 13),
  (1, 2, 6, 13),
  (1, 2, 8, 9),
  (1, 2, 8, 10),
  (1, 2, 8, 13),
  (1, 2, 9, 13),
  (1, 2, 10, 13),
  (1, 2, 11, 13),
  (1, 2, 12, 13),
  (1, 4, 0, 2),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 9),
  (1, 4, 0, 12),
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 12),
  (1, 4, 2, 3)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 2, 6),
  (1, 4, 2, 8),
  (1, 4, 2, 12),
  (1, 4, 2, 13),
  (1, 4, 3, 7),
  (1, 4, 3, 9),
  (1, 4, 6, 7),
  (1, 4, 6, 9),
  (1, 4, 6, 12),
  (1, 4, 7, 8),
  (1, 4, 7, 12),
  (1, 4, 7, 13),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 12),
  (1, 4, 9, 12),
  (1, 4, 9, 13),
  (1, 4, 10, 12),
  (1, 4, 12, 13),
  (1, 5, 0, 2)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 2, 3),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 8, 9),
  (1, 5, 8, 10),
  (1, 5, 8, 11),
  (1, 5, 9, 13),
  (1, 5, 10, 13),
  (1, 5, 11, 13),
  (1, 5, 12, 13),
  (1, 6, 1, 7),
  (1, 6, 1, 8),
  (1, 6, 1, 9),
  (1, 6, 1, 11),
  (1, 6, 4, 7),
  (1, 6, 4, 8),
  (1, 6, 4, 9)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 4, 11),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 11),
  (1, 6, 7, 10),
  (1, 6, 8, 10),
  (1, 6, 9, 10),
  (1, 6, 10, 11),
  (1, 7, 0, 1),
  (1, 7, 0, 2),
  (1, 7, 0, 4),
  (1, 7, 0, 6),
  (1, 7, 0, 10),
  (1, 7, 0, 11),
  (1, 7, 0, 12),
  (1, 7, 0, 13),
  (1, 7, 1, 2),
  (1, 7, 1, 13),
  (1, 7, 2, 3)
]

def keysAtPart8 : Array (Key) := #[
  (1, 7, 2, 4),
  (1, 7, 2, 11),
  (1, 7, 2, 13),
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 3, 10),
  (1, 7, 3, 11),
  (1, 7, 3, 12),
  (1, 7, 3, 13),
  (1, 7, 4, 13),
  (1, 7, 6, 11),
  (1, 7, 6, 13),
  (1, 7, 10, 11),
  (1, 7, 10, 13),
  (1, 7, 11, 13),
  (1, 7, 12, 13),
  (1, 8, 0, 1),
  (1, 8, 0, 4),
  (1, 8, 0, 6),
  (1, 8, 0, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 8, 0, 11),
  (1, 8, 0, 12),
  (1, 8, 0, 13),
  (1, 8, 1, 4),
  (1, 8, 1, 11),
  (1, 8, 1, 12),
  (1, 8, 1, 13),
  (1, 8, 4, 11),
  (1, 8, 4, 12),
  (1, 8, 4, 13),
  (1, 8, 5, 11),
  (1, 8, 5, 13),
  (1, 8, 6, 11),
  (1, 8, 6, 12),
  (1, 8, 7, 11),
  (1, 8, 7, 13),
  (1, 8, 10, 11),
  (1, 8, 10, 12),
  (1, 8, 10, 13),
  (1, 8, 11, 12)
]

def keysAtPart10 : Array (Key) := #[
  (1, 8, 11, 13),
  (1, 8, 12, 13),
  (1, 9, 0, 1),
  (1, 9, 0, 4),
  (1, 9, 0, 6),
  (1, 9, 1, 3),
  (1, 9, 1, 12),
  (1, 9, 1, 13),
  (1, 9, 2, 3),
  (1, 9, 2, 13),
  (1, 9, 3, 4),
  (1, 9, 3, 5),
  (1, 9, 3, 6),
  (1, 9, 3, 7),
  (1, 9, 3, 12),
  (1, 9, 3, 13),
  (1, 9, 4, 6),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 5, 13)
]

def keysAtPart11 : Array (Key) := #[
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 7, 13),
  (1, 9, 12, 13),
  (1, 10, 0, 4),
  (1, 10, 0, 12),
  (1, 10, 0, 13),
  (1, 10, 2, 3),
  (1, 10, 2, 4),
  (1, 10, 2, 13),
  (1, 10, 3, 4),
  (1, 10, 3, 5),
  (1, 10, 3, 6),
  (1, 10, 3, 7),
  (1, 10, 3, 8),
  (1, 10, 3, 9),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 4, 5),
  (1, 10, 4, 6)
]

def keysAtPart12 : Array (Key) := #[
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 5, 13),
  (1, 10, 6, 13),
  (1, 10, 7, 13),
  (1, 10, 8, 13),
  (1, 10, 9, 13),
  (1, 10, 12, 13),
  (1, 11, 0, 1),
  (1, 11, 0, 2),
  (1, 11, 0, 5),
  (1, 11, 0, 6),
  (1, 11, 0, 10),
  (1, 11, 1, 2),
  (1, 11, 1, 3),
  (1, 11, 1, 4),
  (1, 11, 1, 5),
  (1, 11, 1, 6)
]

def keysAtPart13 : Array (Key) := #[
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 1, 9),
  (1, 11, 1, 10),
  (1, 11, 2, 3),
  (1, 11, 3, 4),
  (1, 11, 3, 5),
  (1, 11, 3, 6),
  (1, 11, 3, 7),
  (1, 11, 3, 8),
  (1, 11, 3, 10),
  (1, 11, 4, 5),
  (1, 11, 4, 6),
  (1, 11, 4, 10),
  (1, 11, 5, 7),
  (1, 11, 6, 7),
  (1, 11, 7, 10),
  (1, 12, 0, 1),
  (1, 12, 0, 3),
  (1, 12, 0, 6)
]

def keysAtPart14 : Array (Key) := #[
  (1, 12, 0, 10),
  (1, 12, 1, 2),
  (1, 12, 1, 6),
  (1, 12, 1, 7),
  (1, 12, 1, 8),
  (1, 12, 1, 9),
  (1, 12, 1, 10),
  (1, 12, 1, 11),
  (1, 12, 2, 3),
  (1, 12, 2, 6),
  (1, 12, 3, 6),
  (1, 12, 3, 7),
  (1, 12, 3, 8),
  (1, 12, 3, 9),
  (1, 12, 3, 10),
  (1, 12, 3, 11),
  (1, 12, 4, 6),
  (1, 12, 4, 10),
  (1, 12, 6, 7),
  (1, 12, 6, 8)
]

def keysAtPart15 : Array (Key) := #[
  (1, 12, 6, 9),
  (1, 12, 6, 10),
  (1, 12, 7, 10),
  (1, 12, 8, 10),
  (1, 13, 0, 1),
  (1, 13, 0, 5),
  (1, 13, 0, 8),
  (1, 13, 1, 5),
  (1, 13, 1, 6),
  (1, 13, 1, 8),
  (1, 13, 1, 9),
  (1, 13, 1, 11),
  (1, 13, 1, 12),
  (1, 13, 4, 5),
  (1, 13, 4, 8),
  (1, 13, 5, 6),
  (1, 13, 5, 8),
  (1, 13, 5, 9),
  (1, 13, 5, 10),
  (1, 13, 5, 11)
]

def keysAtPart16 : Array (Key) := #[
  (1, 13, 5, 12),
  (1, 13, 8, 9),
  (1, 13, 8, 10),
  (1, 13, 8, 11),
  (1, 13, 8, 12),
  (2, 7860, 0, 0),
  (2, 1925, 0, 0),
  (2, 7076, 0, 0),
  (2, 7061, 0, 0),
  (2, 2965, 0, 0),
  (2, 5238, 0, 0),
  (2, 5814, 0, 0),
  (2, 4517, 0, 0),
  (2, 486, 0, 0),
  (2, 1526, 0, 0),
  (2, 4325, 0, 0),
  (2, 5366, 0, 0),
  (2, 12516, 0, 0),
  (2, 8420, 0, 0),
  (2, 5796, 0, 0)
]

def keysAtPart17 : Array (Key) := #[
  (2, 1684, 0, 0),
  (2, 7844, 0, 0),
  (2, 15957, 0, 0),
  (2, 12772, 0, 0),
  (2, 1780, 0, 0),
  (2, 6646, 0, 0),
  (2, 6902, 0, 0),
  (2, 998, 0, 0),
  (2, 7749, 0, 0),
  (2, 11236, 0, 0),
  (2, 6117, 0, 0),
  (2, 1782, 0, 0),
  (2, 5862, 0, 0),
  (2, 9956, 0, 0),
  (2, 7812, 0, 0),
  (2, 8516, 0, 0),
  (2, 14838, 0, 0),
  (2, 4068, 0, 0),
  (2, 6326, 0, 0),
  (2, 8020, 0, 0)
]

def keysAtPart18 : Array (Key) := #[
  (2, 11140, 0, 0),
  (2, 2438, 0, 0),
  (2, 5029, 0, 0),
  (2, 11350, 0, 0),
  (2, 12388, 0, 0),
  (2, 7414, 0, 0),
  (2, 10580, 0, 0),
  (2, 13285, 0, 0),
  (2, 5046, 0, 0),
  (2, 11972, 0, 0),
  (2, 7876, 0, 0),
  (2, 9270, 0, 0),
  (2, 8644, 0, 0),
  (2, 13430, 0, 0),
  (2, 6644, 0, 0),
  (2, 16212, 0, 0),
  (2, 6484, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 280 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)))) else (if i < 320 then (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(6, 5), (18, 9), (23, 11), (28, 13), (32, 15), (36, 21), (351, 0)],
  [(351, 8), (352, 24), (17, 0)],
  [(378, 12), (13, 9), (27, 25), (331, 0)],
  [(234, 287), (241, 289), (247, 307), (350, 0)],
  [(377, 27), (176, 227), (177, 233), (178, 237), (179, 245), (180, 247), (182, 251), (332, 0)],
  [(377, 27), (381, 225), (334, 248), (185, 227), (188, 233), (193, 237), (332, 0)],
  [(380, 297), (227, 285), (233, 295), (237, 307), (356, 0)],
  [(380, 297), (383, 287), (326, 306), (229, 285), (246, 295), (345, 0)],
  [(380, 297), (384, 304), (225, 281), (236, 287), (249, 307), (339, 0)],
  [(94, 117), (95, 127), (96, 129), (97, 131), (98, 137), (327, 0)],
  [(380, 297), (386, 115), (90, 113), (104, 119), (106, 125), (109, 129), (110, 137), (111, 139), (340, 0)],
  [(89, 117), (90, 127), (91, 129), (92, 131), (93, 137), (327, 0)],
  [(380, 297), (386, 115), (388, 113), (99, 119), (100, 125), (103, 139), (350, 288), (340, 280), (224, 0)],
  [(380, 297), (386, 115), (388, 113), (350, 288), (389, 117), (224, 281), (327, 130), (105, 119), (107, 125), (116, 139), (340, 0)],
  [(68, 59), (76, 67), (359, 0)],
  [(63, 57), (68, 73), (69, 75), (70, 79), (71, 83), (330, 0)],
  [(153, 197), (165, 203), (172, 219), (173, 223), (336, 0)],
  [(392, 59), (393, 217), (359, 66), (391, 73), (77, 75), (79, 79), (330, 0)],
  [(393, 217), (281, 341), (282, 349), (283, 351), (336, 222), (158, 199), (169, 205), (175, 221), (338, 0)],
  [(277, 339), (278, 343), (279, 349), (280, 357), (328, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(393, 217), (336, 222), (395, 339), (396, 337), (158, 199), (162, 201), (169, 205), (171, 209), (175, 221), (394, 342), (288, 341), (290, 349), (338, 0)],
  [(395, 339), (397, 350), (291, 343), (298, 349), (302, 357), (328, 0)],
  [(283, 339), (291, 343), (298, 349), (302, 357), (328, 0)],
  [(328, 356), (297, 345), (303, 353), (354, 0)],
  [(3, 5), (15, 9), (20, 11), (25, 13), (29, 15), (33, 21), (351, 0)],
  [(0, 5), (7, 9), (8, 11), (9, 13), (10, 15), (11, 21), (351, 0)],
  [(179, 225), (196, 247), (197, 249), (198, 251), (334, 0)],
  [(402, 7), (403, 245), (14, 9), (24, 13), (30, 21), (31, 23), (382, 0)],
  [(402, 7), (403, 245), (404, 15), (379, 10), (12, 9), (19, 13), (22, 23), (382, 0)],
  [(403, 245), (385, 292), (232, 287), (245, 307), (350, 0)],
  [(392, 59), (399, 351), (73, 65), (78, 67), (83, 73), (86, 83), (348, 0)],
  [(377, 27), (393, 217), (401, 17), (402, 7), (398, 196), (149, 199), (151, 205), (156, 223), (335, 0)],
  [(399, 351), (390, 136), (102, 117), (108, 125), (115, 131), (118, 139), (349, 0)],
  [(231, 287), (238, 289), (244, 307), (350, 0)],
  [(101, 117), (109, 127), (112, 131), (113, 133), (114, 137), (341, 0)],
  [(280, 337), (286, 339), (294, 343), (301, 349), (400, 0)],
  [(380, 297), (399, 351), (412, 357), (288, 341), (290, 349), (293, 355), (353, 0)],
  [(380, 297), (399, 351), (412, 357), (413, 343), (328, 338), (281, 341), (285, 355), (353, 0)],
  [(377, 27), (402, 7), (403, 245), (176, 227), (177, 233), (178, 237), (180, 247), (405, 4), (1, 9), (2, 13), (5, 23), (332, 0)],
  [(380, 297), (403, 245), (410, 291), (345, 224), (180, 247), (415, 20), (404, 15), (4, 5), (16, 9), (21, 11), (26, 13), (34, 23), (35, 25), (346, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(410, 291), (4, 5), (16, 9), (21, 11), (26, 13), (30, 15), (34, 23), (35, 25), (346, 0)],
  [(393, 217), (410, 291), (408, 218), (154, 197), (170, 209), (174, 223), (358, 0)],
  [(399, 351), (418, 202), (159, 201), (163, 205), (164, 209), (166, 219), (167, 221), (394, 0)],
  [(392, 59), (399, 351), (419, 56), (64, 65), (65, 67), (66, 73), (348, 0)],
  [(392, 59), (393, 217), (342, 380), (375, 364), (306, 0)],
  [(412, 357), (119, 141), (120, 147), (121, 157), (122, 159), (123, 163), (124, 165), (371, 0)],
  [(125, 145), (129, 159), (130, 161), (131, 163), (132, 165), (370, 0)],
  [(403, 245), (369, 160), (372, 156), (127, 0)],
  [(141, 183), (142, 185), (143, 187), (144, 191), (360, 0)],
  [(133, 183), (134, 185), (135, 187), (136, 191), (360, 0)],
  [(392, 59), (311, 367), (319, 375), (323, 381), (342, 0)],
  [(399, 351), (412, 357), (394, 336), (328, 348), (279, 0)],
  [(232, 287), (239, 289), (245, 307), (350, 0)],
  [(350, 306), (414, 280), (226, 0)],
  [(403, 245), (410, 291), (430, 286), (227, 285), (233, 295), (235, 299), (383, 224), (416, 250), (182, 0)],
  [(380, 297), (431, 304), (225, 281), (236, 287), (249, 307), (339, 0)],
  [(410, 291), (411, 129), (288, 341), (290, 349), (292, 353), (293, 355), (295, 359), (429, 293), (432, 288), (224, 281), (230, 287), (242, 305), (243, 307), (387, 127), (409, 0)],
  [(399, 351), (410, 291), (411, 129), (412, 357), (433, 343), (390, 136), (328, 338), (102, 117), (108, 125), (115, 131), (118, 139), (284, 353), (285, 355), (287, 359), (349, 0)],
  [(392, 59), (399, 351), (433, 343), (348, 64), (72, 75), (74, 79), (330, 0)],
  [(137, 183), (138, 185), (139, 187), (140, 191), (360, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(403, 245), (433, 343), (423, 167), (372, 156), (126, 159), (128, 163), (424, 0)],
  [(425, 179), (426, 171), (436, 177), (305, 365), (315, 377), (317, 383), (320, 389), (422, 0)],
  [(392, 59), (412, 357), (425, 179), (426, 171), (436, 177), (119, 141), (120, 147), (121, 157), (122, 159), (123, 163), (124, 165), (427, 387), (438, 375), (342, 366), (304, 365), (308, 377), (310, 383), (312, 389), (371, 0)],
  [(392, 59), (403, 245), (433, 343), (182, 225), (186, 227), (189, 233), (191, 235), (195, 239), (200, 247), (201, 249), (427, 387), (435, 82), (407, 77), (437, 144), (75, 65), (81, 69), (85, 75), (87, 79), (88, 81), (439, 380), (306, 365), (309, 367), (314, 373), (316, 375), (321, 383), (322, 385), (324, 389), (355, 0)],
  [(401, 17), (347, 252), (202, 255), (204, 265), (362, 0)],
  [(401, 17), (441, 260), (203, 253), (216, 265), (368, 0)],
  [(380, 297), (44, 33), (51, 41), (55, 43), (60, 47), (62, 49), (350, 288), (344, 280), (224, 0)],
  [(403, 245), (259, 321), (260, 323), (261, 325), (343, 0)],
  [(411, 129), (444, 311), (329, 320), (357, 308), (253, 0)],
  [(411, 129), (445, 318), (252, 309), (258, 311), (357, 0)],
  [(257, 311), (265, 315), (271, 319), (272, 321), (273, 329), (329, 0)],
  [(411, 129), (447, 317), (327, 136), (357, 132), (117, 0)],
  [(229, 285), (243, 289), (245, 293), (246, 295), (248, 299), (249, 305), (417, 0)],
  [(403, 245), (410, 291), (230, 289), (232, 293), (236, 305), (383, 0)],
  [(145, 183), (146, 185), (147, 187), (148, 191), (360, 0)],
  [(451, 189), (67, 57), (80, 67), (84, 73), (440, 0)],
  [(435, 66), (77, 75), (79, 79), (330, 0)],
  [(433, 343), (14, 9), (30, 21), (31, 23), (420, 0)],
  [(410, 291), (433, 343), (450, 287), (406, 250), (350, 306), (226, 281), (229, 285), (246, 295), (414, 348), (279, 337), (282, 339), (289, 341), (296, 345), (299, 353), (452, 83), (454, 15), (379, 4), (1, 9), (5, 23), (420, 0)],
  [(447, 317), (448, 308), (251, 313), (254, 329), (446, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(403, 245), (182, 225), (186, 227), (189, 233), (200, 247), (456, 314), (264, 313), (266, 319), (267, 321), (268, 323), (269, 325), (343, 0)],
  [(392, 59), (399, 351), (403, 245), (412, 357), (433, 343), (328, 348), (279, 337), (296, 345), (299, 353), (300, 355), (407, 77), (453, 72), (76, 67), (82, 75), (376, 0)],
  [(281, 341), (282, 349), (434, 0)],
  [(392, 59), (403, 245), (306, 365), (309, 367), (316, 375), (321, 383), (322, 385), (324, 389), (458, 82), (366, 76), (86, 0)],
  [(447, 317), (256, 311), (264, 313), (266, 319), (267, 321), (270, 329), (373, 0)],
  [(411, 129), (447, 317), (304, 365), (309, 381), (310, 383), (311, 387), (461, 315), (357, 308), (252, 319), (253, 321), (254, 329), (329, 0)],
  [(392, 59), (411, 129), (447, 317), (330, 82), (462, 367), (427, 387), (75, 65), (86, 77), (342, 374), (305, 365), (313, 373), (317, 383), (318, 385), (461, 315), (357, 308), (251, 313), (252, 319), (253, 321), (364, 0)],
  [(448, 308), (252, 319), (253, 321), (254, 329), (329, 0)],
  [(403, 245), (181, 225), (185, 227), (188, 233), (199, 247), (343, 0)],
  [(236, 287), (242, 289), (249, 307), (350, 0)],
  [(410, 291), (466, 305), (4, 5), (16, 9), (21, 11), (26, 13), (30, 15), (34, 23), (35, 25), (449, 307), (350, 286), (227, 285), (232, 293), (233, 295), (235, 299), (346, 0)],
  [(466, 305), (227, 285), (230, 289), (232, 293), (233, 295), (235, 299), (450, 224), (416, 250), (182, 0)],
  [(433, 343), (466, 305), (468, 287), (467, 21), (350, 306), (226, 281), (229, 285), (245, 293), (246, 295), (248, 299), (414, 348), (416, 250), (279, 337), (282, 339), (289, 341), (296, 345), (299, 353), (182, 225), (452, 83), (455, 10), (12, 9), (22, 23), (420, 0)],
  [(410, 291), (411, 129), (466, 305), (468, 287), (469, 288), (182, 225), (186, 227), (189, 233), (200, 247), (224, 281), (239, 293), (243, 307), (387, 127), (390, 136), (102, 117), (108, 125), (115, 131), (117, 133), (457, 310), (255, 313), (258, 319), (444, 0)],
  [(392, 59), (399, 351), (410, 291), (412, 357), (433, 343), (466, 305), (468, 287), (469, 288), (470, 251), (224, 281), (239, 293), (243, 307), (387, 127), (459, 339), (328, 348), (458, 56), (296, 345), (299, 353), (64, 65), (65, 67), (66, 73), (348, 0)],
  [(380, 297), (466, 305), (468, 287), (469, 288), (43, 33), (50, 41), (54, 43), (59, 47), (61, 49), (224, 281), (243, 307), (344, 0)],
  [(403, 245), (466, 305), (468, 287), (469, 288), (470, 251), (472, 51), (243, 307), (443, 53), (374, 44), (57, 47), (58, 49), (325, 0)],
  [(380, 297), (403, 245), (410, 291), (411, 129), (447, 317), (466, 305), (468, 287), (469, 288), (470, 251), (180, 225), (184, 227), (187, 233), (190, 235), (192, 237), (194, 239), (199, 249), (224, 281), (228, 285), (239, 293), (240, 295), (243, 307), (471, 82), (387, 127), (443, 53), (67, 57), (80, 67), (84, 73), (85, 75), (87, 79), (88, 81), (390, 136), (459, 339), (102, 117), (108, 125), (115, 131), (117, 133), (460, 381), (463, 310), (250, 309), (256, 315), (258, 319), (259, 321), (262, 327), (263, 329), (361, 0)],
  [(470, 251), (255, 313), (258, 319), (259, 321), (260, 323), (261, 325), (334, 248), (465, 0)],
  [(403, 245), (410, 291), (411, 129), (466, 305), (468, 287), (469, 288), (470, 251), (473, 32), (224, 281), (239, 293), (243, 307), (37, 29), (39, 35), (41, 47), (42, 49), (45, 55), (387, 127), (474, 247), (390, 136), (334, 248), (475, 311), (102, 117), (108, 125), (115, 131), (117, 133), (188, 233), (464, 314), (264, 313), (266, 319), (267, 321), (268, 323), (269, 325), (343, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(403, 245), (470, 251), (176, 225), (183, 233), (184, 247), (185, 249), (333, 0)],
  [(403, 245), (410, 291), (411, 129), (466, 305), (468, 287), (469, 288), (470, 251), (477, 227), (224, 281), (239, 293), (243, 307), (334, 248), (475, 311), (387, 127), (188, 233), (390, 136), (102, 117), (108, 125), (115, 131), (117, 133), (456, 314), (264, 313), (266, 319), (267, 321), (268, 323), (269, 325), (343, 0)],
  [(393, 217), (156, 197), (158, 199), (168, 203), (169, 205), (174, 219), (337, 0)],
  [(392, 59), (399, 351), (410, 291), (412, 357), (433, 343), (466, 305), (468, 287), (469, 288), (64, 65), (65, 67), (66, 73), (67, 83), (224, 281), (239, 293), (243, 307), (387, 127), (459, 339), (328, 348), (296, 345), (299, 353), (348, 0)],
  [(393, 217), (150, 197), (157, 199), (159, 203), (160, 205), (161, 219), (337, 0)],
  [(410, 291), (433, 343), (466, 305), (468, 287), (469, 288), (480, 57), (150, 201), (151, 205), (152, 209), (154, 219), (155, 221), (224, 281), (239, 293), (243, 307), (428, 338), (387, 127), (459, 0)],
  [(399, 351), (410, 291), (433, 343), (466, 305), (468, 287), (469, 288), (480, 57), (482, 197), (224, 281), (239, 293), (243, 307), (397, 202), (387, 127), (159, 201), (163, 205), (164, 209), (167, 221), (459, 339), (428, 0)],
  [(205, 255), (208, 257), (210, 261), (211, 263), (212, 265), (213, 267), (214, 277), (365, 0)],
  [(484, 259), (362, 278), (209, 257), (219, 263), (222, 267), (365, 0)],
  [(470, 251), (478, 224), (404, 15), (415, 20), (4, 5), (16, 9), (21, 11), (26, 13), (35, 25), (442, 0)],
  [(477, 227), (180, 225), (190, 235), (194, 239), (471, 0)],
  [(484, 259), (486, 278), (207, 255), (218, 261), (221, 265), (485, 0)],
  [(482, 197), (483, 218), (487, 247), (166, 203), (174, 223), (484, 259), (488, 276), (206, 255), (217, 261), (220, 265), (223, 279), (362, 0)],
  [(206, 255), (214, 259), (217, 261), (220, 265), (223, 279), (362, 0)],
  [(466, 305), (468, 287), (469, 288), (472, 51), (477, 227), (243, 307), (476, 40), (443, 53), (40, 33), (48, 47), (49, 49), (325, 0)],
  [(180, 225), (491, 42), (38, 29), (46, 35), (47, 41), (52, 47), (53, 49), (56, 55), (474, 0)],
  [(260, 311), (268, 315), (274, 319), (275, 321), (276, 329), (329, 0)],
  [(480, 57), (489, 82), (159, 201), (163, 205), (164, 209), (166, 219), (167, 221), (168, 223), (80, 67), (84, 73), (421, 0)],
  [(392, 59), (393, 217), (410, 291), (411, 129), (466, 305), (468, 287), (469, 288), (480, 57), (489, 82), (490, 277), (492, 247), (493, 323), (224, 281), (239, 293), (243, 307), (80, 67), (84, 73), (85, 75), (87, 79), (387, 127), (390, 136), (102, 117), (108, 125), (115, 131), (117, 133), (462, 367), (463, 380), (464, 314), (306, 365), (316, 375), (264, 313), (266, 319), (267, 321), (494, 203), (479, 223), (481, 201), (488, 196), (151, 205), (152, 209), (154, 219), (155, 221), (375, 0)],
  [(480, 57), (489, 82), (490, 277), (492, 247), (80, 67), (84, 73), (85, 75), (88, 81), (486, 258), (205, 255), (208, 257), (210, 261), (212, 265), (363, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(493, 323), (495, 310), (207, 255), (215, 259), (218, 261), (250, 309), (255, 313), (258, 319), (259, 321), (261, 325), (262, 327), (367, 0)],
  [(497, 279), (304, 365), (307, 375), (309, 381), (310, 383), (312, 389), (496, 0)],
  [(392, 59), (393, 217), (480, 57), (489, 82), (490, 277), (492, 247), (493, 323), (495, 310), (497, 279), (498, 367), (80, 67), (84, 73), (255, 313), (258, 319), (259, 321), (486, 258), (494, 203), (342, 380), (479, 223), (481, 201), (306, 365), (484, 196), (151, 205), (152, 209), (154, 219), (155, 221), (375, 0)],
  [(392, 59), (480, 57), (489, 82), (495, 310), (498, 367), (499, 374), (75, 65), (84, 73), (85, 75), (86, 77), (87, 79), (255, 313), (258, 319), (259, 321), (305, 365), (313, 373), (316, 381), (317, 383), (318, 385), (319, 387), (364, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 437 then (if i < 397 then hintsAtPart0[i-377]?.getD [] else (if i < 417 then hintsAtPart1[i-397]?.getD [] else hintsAtPart2[i-417]?.getD [])) else (if i < 477 then (if i < 457 then hintsAtPart3[i-437]?.getD [] else hintsAtPart4[i-457]?.getD []) else (if i < 497 then hintsAtPart5[i-477]?.getD [] else hintsAtPart6[i-497]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (377+i)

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
theorem allSeedsChunk368 : (List.range' 368 9).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 377) : testSeed i = true := by
  have partition : List.range 377 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 9) := by decide +kernel
  have all : (List.range 377).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368]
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
theorem allRupChunk72 : (List.range' 72 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk84 : (List.range' 84 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk96 : (List.range' 96 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk108 : (List.range' 108 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk120 : (List.range' 120 4).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 124) : testRup i = true := by
  have partition : List.range 124 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 4) := by decide +kernel
  have all : (List.range 124).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 377 500 allSeeds
  · intro j lo hi
    have check := allRup (j-377) (by omega)
    have e : 377+(j-377) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29704_aux

theorem PEqualNP.Outside.L_lib_29704 :
    let N : List (List ℕ) := [[1, 9], [4, 5], [3, 7], [0, 1], [5, 11], [6, 7], [2, 13], [8, 9], [3, 9], [10, 11], [1, 11], [12, 13], [5, 13], [3, 7]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 3 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29704_aux.verified M hM
