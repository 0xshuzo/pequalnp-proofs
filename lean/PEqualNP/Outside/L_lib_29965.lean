import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29965_aux
def base : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [0, 6], [0, 12], [1, 8], [2, 9], [1, 2], [2, 3], [5, 6], [0, 13], [0, 1]]
def n : ℕ := 14
def s : ℕ := 3
def t : ℕ := 13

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
  [5, 25],
  [5, 27],
  [7, 9],
  [7, 13],
  [7, 17],
  [7, 19],
  [7, 23],
  [7, 25],
  [7, 27],
  [9, 13],
  [9, 17],
  [9, 19],
  [9, 21],
  [9, 23]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [9, 25],
  [9, 27],
  [11, 17],
  [11, 25],
  [11, 27],
  [13, 17],
  [13, 19],
  [13, 21],
  [13, 23],
  [13, 25],
  [13, 27],
  [17, 19],
  [17, 21],
  [17, 23],
  [17, 25],
  [17, 27],
  [19, 21],
  [19, 23],
  [19, 25],
  [19, 27]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [21, 23],
  [21, 25],
  [21, 27],
  [23, 25],
  [23, 27],
  [25, 27],
  [57, 59],
  [57, 69],
  [57, 71],
  [57, 75],
  [57, 77],
  [57, 79],
  [57, 81],
  [59, 67],
  [59, 71],
  [59, 73],
  [59, 75],
  [59, 79],
  [67, 69],
  [67, 71]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [67, 75],
  [67, 77],
  [67, 79],
  [67, 81],
  [69, 71],
  [69, 73],
  [69, 75],
  [69, 77],
  [69, 79],
  [69, 81],
  [71, 73],
  [71, 75],
  [71, 77],
  [71, 79],
  [71, 81],
  [73, 77],
  [73, 79],
  [73, 81],
  [75, 77],
  [75, 79]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [75, 81],
  [77, 79],
  [79, 81],
  [113, 115],
  [113, 119],
  [113, 125],
  [113, 127],
  [113, 129],
  [113, 131],
  [113, 133],
  [113, 137],
  [115, 125],
  [115, 127],
  [115, 129],
  [115, 131],
  [115, 137],
  [115, 139],
  [117, 119],
  [117, 127],
  [117, 131]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [119, 125],
  [119, 127],
  [119, 129],
  [119, 131],
  [119, 133],
  [119, 137],
  [119, 139],
  [125, 127],
  [125, 129],
  [125, 131],
  [127, 129],
  [127, 131],
  [127, 133],
  [127, 137],
  [127, 139],
  [129, 133],
  [129, 137],
  [129, 139],
  [131, 133],
  [131, 137]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [131, 139],
  [171, 173],
  [171, 175],
  [171, 177],
  [171, 179],
  [171, 183],
  [171, 185],
  [171, 187],
  [171, 191],
  [171, 195],
  [173, 179],
  [173, 183],
  [173, 185],
  [173, 187],
  [173, 189],
  [173, 195],
  [175, 177],
  [175, 179],
  [175, 189],
  [175, 195]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [177, 179],
  [177, 183],
  [177, 185],
  [177, 187],
  [177, 189],
  [177, 195],
  [179, 183],
  [179, 185],
  [179, 187],
  [179, 189],
  [179, 191],
  [179, 195],
  [183, 185],
  [183, 187],
  [183, 189],
  [183, 191],
  [183, 195],
  [185, 189],
  [185, 195],
  [187, 189]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [187, 195],
  [189, 191],
  [191, 195],
  [201, 217],
  [201, 223],
  [203, 223],
  [205, 215],
  [205, 217],
  [205, 223],
  [209, 215],
  [209, 217],
  [209, 223],
  [215, 217],
  [215, 219],
  [215, 221],
  [215, 223],
  [217, 219],
  [217, 221],
  [217, 223],
  [219, 223]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [221, 223],
  [225, 227],
  [225, 233],
  [225, 237],
  [225, 247],
  [225, 249],
  [225, 251],
  [227, 231],
  [227, 235],
  [227, 239],
  [231, 233],
  [231, 237],
  [231, 247],
  [231, 249],
  [231, 251],
  [233, 235],
  [233, 239],
  [235, 237],
  [235, 247],
  [235, 249]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [235, 251],
  [237, 239],
  [239, 247],
  [239, 249],
  [239, 251],
  [253, 275],
  [259, 265],
  [259, 267],
  [259, 275],
  [259, 277],
  [259, 279],
  [261, 265],
  [261, 267],
  [261, 273],
  [261, 275],
  [261, 277],
  [261, 279],
  [263, 279],
  [265, 267],
  [265, 273]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [265, 275],
  [265, 277],
  [265, 279],
  [267, 275],
  [267, 277],
  [267, 279],
  [273, 275],
  [273, 277],
  [273, 279],
  [275, 277],
  [275, 279],
  [277, 279],
  [281, 289],
  [281, 291],
  [281, 293],
  [281, 295],
  [281, 297],
  [281, 299],
  [281, 303],
  [281, 305]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [289, 291],
  [289, 295],
  [289, 297],
  [289, 299],
  [291, 293],
  [291, 295],
  [291, 297],
  [291, 299],
  [291, 303],
  [291, 305],
  [293, 295],
  [293, 297],
  [295, 297],
  [295, 299],
  [295, 303],
  [295, 305],
  [297, 299],
  [297, 303],
  [297, 305],
  [299, 303]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [309, 311],
  [309, 315],
  [309, 323],
  [309, 329],
  [309, 333],
  [311, 313],
  [311, 315],
  [311, 323],
  [311, 325],
  [311, 327],
  [311, 329],
  [311, 333],
  [311, 335],
  [313, 315],
  [313, 329],
  [315, 323],
  [315, 325],
  [315, 327],
  [315, 329],
  [315, 333]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [315, 335],
  [323, 325],
  [323, 327],
  [323, 329],
  [323, 333],
  [325, 329],
  [325, 333],
  [327, 329],
  [327, 333],
  [327, 335],
  [329, 333],
  [329, 335],
  [333, 335],
  [339, 341],
  [339, 345],
  [339, 347],
  [339, 351],
  [339, 353],
  [339, 355],
  [339, 359]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [341, 347],
  [341, 351],
  [341, 357],
  [345, 347],
  [345, 351],
  [345, 357],
  [347, 351],
  [347, 353],
  [347, 355],
  [347, 357],
  [347, 359],
  [351, 353],
  [351, 355],
  [351, 357],
  [351, 359],
  [353, 357],
  [355, 357],
  [357, 359],
  [200, 204, 208, 214, 218, 220, 222],
  [226, 232, 236, 246, 248, 250]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [260, 264, 274, 276, 278],
  [172, 176, 182, 184, 186, 190, 194, 310, 314, 328],
  [4, 8, 12, 16, 18, 22, 24, 26],
  [4, 6, 8, 16, 18, 20, 112, 124, 136, 138],
  [58, 74, 76, 112, 116, 124, 126, 128, 136, 138],
  [4, 12, 16, 18, 20, 22, 24, 26, 56, 66],
  [112, 124, 126, 128, 130, 136, 138, 258, 260, 272],
  [310, 314, 328, 332, 340, 344, 350, 352, 354, 358],
  [56, 66, 70, 72, 74, 264, 272, 274, 276, 278],
  [260, 274, 276, 278, 308, 314, 322, 324, 326, 328],
  [56, 66, 68, 70, 72, 74, 76, 78, 276, 278],
  [310, 314, 326, 328, 332, 340, 344, 350, 352, 358],
  [170, 182, 184, 186, 188, 194, 288, 290, 292, 302],
  [178, 182, 194, 200, 202, 204, 208, 214, 216, 218],
  [170, 178, 182, 188, 194, 288, 292, 296, 298, 302],
  [58, 74, 76, 78, 308, 312, 322, 324, 332, 334],
  [280, 288, 290, 294, 296, 298],
  [280, 290, 294, 296, 298],
  [170, 172, 176, 182, 184, 186, 190, 194, 314, 328],
  [288, 292, 296, 298, 302, 304, 338, 346, 350, 356]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [200, 202, 204, 214, 216, 218, 308, 322, 332, 334],
  [114, 118, 124, 132, 136, 340, 344, 350, 352, 354],
  [118, 124, 132, 170, 172, 176, 182, 184, 186, 194],
  [280, 288, 290, 294, 296, 302],
  [76, 78, 308, 310, 312, 322, 324, 326, 332, 334],
  [258, 260, 272, 274, 308, 322, 324, 326, 332, 334],
  [56, 66, 68, 70, 72, 74, 78, 272, 276, 278],
  [288, 290, 292, 294, 296, 302, 304, 338, 354, 356],
  [12, 20, 22, 24, 26, 280, 288, 290, 296, 298],
  [4, 8, 12, 16, 18, 20, 22, 26, 174, 178],
  [4, 6, 8, 12, 16, 18, 20, 22, 178, 194],
  [314, 328, 332, 338, 340, 344, 350, 352, 354, 358],
  [170, 188, 194, 288, 290, 292, 294, 296, 298, 302],
  [112, 118, 126, 128, 130, 260, 264, 272, 276, 278],
  [58, 76, 78, 308, 312, 322, 324, 326, 332, 334],
  [4, 6, 8, 10, 12, 16, 18, 20, 22, 24],
  [170, 178, 188, 194, 288, 292, 294, 296, 298, 302],
  [6, 10, 12, 20, 24, 310, 314, 322, 328, 332, 340, 344, 352, 354, 358],
  [66, 68, 76, 78, 80, 338, 340, 350, 352, 354],
  [6, 10, 12, 20, 172, 176, 184, 186, 190, 194, 310, 314, 322, 328]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [174, 178, 182, 184, 186, 260, 264, 272, 274, 278],
  [4, 8, 16, 18, 22, 24, 26, 308, 314, 328],
  [16, 18, 20, 26, 280, 288, 290, 292, 302, 304],
  [56, 66, 70, 72, 74, 78, 264, 272, 276, 278],
  [200, 202, 204, 208, 214, 216, 218, 220, 346, 350],
  [280, 288, 294, 296, 302, 310, 326, 328, 332, 334],
  [288, 292, 294, 296, 298, 302, 304, 338, 346, 356],
  [68, 76, 78, 80, 338, 340, 346, 350, 352, 354],
  [172, 174, 176, 182, 184, 186, 190, 280, 288, 294, 296, 298, 302, 304, 310, 328, 334],
  [214, 216, 222, 280, 288, 290, 292, 294, 302, 304],
  [6, 8, 20, 58, 70, 76, 112, 116, 124, 128, 130, 136, 138],
  [4, 24, 26, 56, 66, 68, 72, 74, 76, 78, 266, 276, 278],
  [4, 8, 20, 22, 26, 260, 266, 272, 274, 278, 308, 314, 324, 326, 332],
  [118, 124, 126, 128, 130, 136, 252, 260, 272, 278, 338, 340, 344, 356],
  [112, 124, 126, 136, 138, 200, 202, 204, 214, 216],
  [172, 176, 182, 184, 190, 194, 310, 314, 326, 328],
  [204, 208, 216, 218, 220, 222, 224, 230, 234, 238, 280, 290, 294, 298],
  [8, 12, 16, 20, 22, 24, 26, 224, 230, 234, 280, 290, 298],
  [4, 6, 8, 12, 20, 22, 24, 258, 260, 264, 266, 272, 274, 276, 346, 352, 354],
  [6, 8, 12, 20, 22, 24, 58, 68, 70, 76, 78, 80, 340, 346, 352, 354]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [4, 8, 12, 16, 18, 20, 24, 26, 112, 118],
  [58, 68, 74, 76, 78, 80, 340, 346, 350, 352],
  [288, 290, 292, 302, 304, 338, 350, 352, 354, 356],
  [258, 260, 262, 264, 272, 274, 276, 350, 352, 354],
  [59, 264, 278, 272, 274, 276],
  [21],
  [24, 22, 8, 12, 16, 18, 4, 56, 66],
  [125, 260, 278, 264, 272, 276],
  [137, 128, 112, 260, 118, 264, 272, 276, 278],
  [130, 128, 70, 76, 112, 6, 8, 58, 260, 118, 264, 272, 276, 278],
  [128, 8, 74, 76, 112, 70, 6, 58, 260, 118, 264, 272, 276, 278],
  [239],
  [231],
  [299],
  [225],
  [350, 204, 302, 304, 290, 292, 288, 208, 200, 216, 218, 220, 202, 214],
  [309, 176, 6, 10, 12, 186, 190, 194, 172, 184],
  [311, 58, 76, 78],
  [177, 260, 274, 278, 272, 264],
  [13, 292, 280, 288, 290, 302, 304]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [16, 18, 6, 280, 292, 288, 290, 302, 304],
  [335, 194, 176, 6, 10, 186, 190, 12, 172, 184, 322],
  [71, 266, 276, 4, 26, 278, 24],
  [279, 346, 12, 8, 22, 6, 24, 4, 352, 354],
  [77, 272, 278, 276],
  [328, 314, 278, 260, 276, 322, 274, 324, 308, 12, 10, 6, 24, 340, 344, 310, 352, 354, 358],
  [329, 324, 58, 76, 322, 78, 308],
  [325, 314, 10, 6, 24, 322, 340, 344, 12, 328, 352, 354, 358],
  [314, 328, 278, 260, 276, 322, 274, 308, 12, 10, 6, 24, 340, 344, 352, 354, 358],
  [315, 258, 260, 274, 272],
  [274, 276, 322, 308, 278, 260, 12, 10, 6, 24, 340, 344, 352, 354, 358],
  [129, 202, 214, 216, 200, 204],
  [79, 276, 264, 278, 274, 272],
  [73, 354, 6, 8, 22, 12, 352, 346, 24, 340],
  [81, 264, 278, 272, 276],
  [261, 340, 8, 22, 12, 24, 6, 346, 352, 354, 26, 4],
  [69, 264, 278, 272, 276],
  [273],
  [112, 18, 16, 6, 8, 4, 12, 24, 26],
  [297, 16, 6, 18]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [280, 288, 16, 18, 6, 290],
  [289],
  [17, 296, 280, 290],
  [235],
  [19, 290, 280],
  [16, 290, 280],
  [217],
  [68, 80, 26, 266, 78, 24, 4, 22, 346, 352, 6, 12, 276, 8, 340, 354],
  [323, 274, 8, 26, 260, 4, 22, 278, 266],
  [309, 352, 10, 6, 24, 12, 340, 344, 358, 354],
  [113, 252, 356, 338, 260, 344, 278, 340],
  [275, 128, 6, 8, 356, 338, 344, 340, 26, 24, 4, 22, 346, 352, 12, 354],
  [119, 258, 260],
  [185, 208, 214, 204, 202, 200, 218],
  [265, 340, 4, 26, 12, 10, 6, 24, 22, 344, 352, 354, 358, 8],
  [182, 178, 274, 278, 264, 260, 208, 214, 204, 202, 200, 218],
  [183, 308, 12, 6, 10, 214, 322, 314, 204, 200, 218, 202],
  [214, 280, 290],
  [280, 290],
  [179, 290]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [115, 258, 260],
  [359, 290],
  [25, 194, 178],
  [323, 182, 184, 186, 176, 194, 172, 190],
  [351, 290],
  [279, 352, 350, 354],
  [133, 276, 278, 260, 264],
  [276, 260, 264, 350, 344, 354, 340, 352],
  [195, 274, 278, 264, 260],
  [189, 274, 278, 264, 260],
  [260, 264, 178, 296, 292, 294, 302, 350, 344, 354, 340, 352],
  [264, 338, 350, 352, 340, 346, 354, 178, 296, 292, 294, 302, 344],
  [329, 260, 274, 258],
  [338, 354, 290],
  [327, 340, 344, 352, 350, 358, 354],
  [332, 260, 258, 274, 340, 344, 352, 350, 328, 354, 358],
  [260, 328, 340, 344, 352, 350, 354, 358, 178, 296, 292, 294, 302],
  [173, 290],
  [171, 310, 328, 326, 314],
  [194, 326, 328, 314, 310, 290]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [22, 24, 66, 56, 12, 78, 346, 352, 58, 80, 76, 6, 68, 70, 340, 354],
  [25, 174, 178],
  [12, 22, 24, 56, 66, 78, 346, 352, 58, 80, 76, 68, 70, 340, 354],
  [22, 24, 308, 314, 328, 56, 66, 78, 346, 352, 58, 80, 76, 68, 70, 340, 354],
  [354, 328, 314, 290],
  [355, 296, 302, 304, 292, 294],
  [113, 350, 344, 354, 340, 352],
  [23, 112],
  [329, 78, 76, 58],
  [264, 24, 290],
  [265, 340, 344, 352, 350, 354, 358, 178, 296, 292, 294, 302],
  [290],
  [178, 25],
  [261, 79],
  [274, 260, 8, 4, 308, 278, 26, 22, 329],
  [328, 172, 186, 194, 170, 184, 176, 182, 190, 174, 334],
  [260, 170, 184, 186, 194, 182, 172, 176, 278, 264, 8, 4, 308, 26, 22, 329],
  [25, 278, 264],
  [261, 329],
  [274, 329, 264, 278]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [345],
  [187],
  [357, 264, 260, 276],
  [351],
  [339, 276, 264, 260],
  [276, 264, 260, 356],
  [264, 260, 195, 356],
  [347, 265, 178],
  [359],
  [335, 78, 340, 24, 346, 352, 58, 80, 76, 68],
  [261, 346, 352, 340],
  [264, 260, 352, 340, 356],
  [346, 356],
  [265, 328, 347],
  [179, 314, 328, 310],
  [194, 314, 328, 310, 170],
  [314, 310, 328, 340, 352],
  [328, 356],
  [356],
  [265, 329]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [329],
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
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 3, 4),
  (1, 0, 3, 6),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 11),
  (1, 0, 3, 12),
  (1, 0, 3, 13),
  (1, 0, 4, 6),
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 11)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 4, 12),
  (1, 0, 4, 13),
  (1, 0, 5, 8),
  (1, 0, 5, 12),
  (1, 0, 5, 13),
  (1, 0, 6, 8),
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 0, 6, 11),
  (1, 0, 6, 12),
  (1, 0, 6, 13),
  (1, 0, 8, 9),
  (1, 0, 8, 10),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 9, 13)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 10, 11),
  (1, 0, 10, 12),
  (1, 0, 10, 13),
  (1, 0, 11, 12),
  (1, 0, 11, 13),
  (1, 0, 12, 13),
  (1, 2, 0, 1),
  (1, 2, 0, 6),
  (1, 2, 0, 7),
  (1, 2, 0, 9),
  (1, 2, 0, 10),
  (1, 2, 0, 11),
  (1, 2, 0, 12),
  (1, 2, 1, 5),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 11),
  (1, 2, 5, 6),
  (1, 2, 5, 7)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 5, 9),
  (1, 2, 5, 10),
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 7, 8),
  (1, 2, 7, 9),
  (1, 2, 7, 10),
  (1, 2, 7, 11),
  (1, 2, 7, 12),
  (1, 2, 8, 10),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 9, 10),
  (1, 2, 9, 11)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 9, 12),
  (1, 2, 10, 11),
  (1, 2, 11, 12),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 9),
  (1, 4, 0, 10),
  (1, 4, 0, 12),
  (1, 4, 1, 6),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 2, 3),
  (1, 4, 2, 7),
  (1, 4, 2, 9)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 7, 8),
  (1, 4, 7, 9),
  (1, 4, 7, 10),
  (1, 4, 7, 12),
  (1, 4, 7, 13),
  (1, 4, 8, 10),
  (1, 4, 8, 12),
  (1, 4, 8, 13),
  (1, 4, 9, 10),
  (1, 4, 9, 12)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 9, 13),
  (1, 6, 1, 2),
  (1, 6, 1, 3),
  (1, 6, 1, 4),
  (1, 6, 1, 5),
  (1, 6, 1, 7),
  (1, 6, 1, 8),
  (1, 6, 1, 9),
  (1, 6, 1, 11),
  (1, 6, 1, 13),
  (1, 6, 2, 5),
  (1, 6, 2, 7),
  (1, 6, 2, 8),
  (1, 6, 2, 9),
  (1, 6, 2, 10),
  (1, 6, 2, 13),
  (1, 6, 3, 4),
  (1, 6, 3, 5),
  (1, 6, 3, 10),
  (1, 6, 3, 13)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 4, 5),
  (1, 6, 4, 7),
  (1, 6, 4, 8),
  (1, 6, 4, 9),
  (1, 6, 4, 10),
  (1, 6, 4, 13),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 13),
  (1, 6, 7, 8),
  (1, 6, 7, 9),
  (1, 6, 7, 10),
  (1, 6, 7, 11),
  (1, 6, 7, 13),
  (1, 6, 8, 10),
  (1, 6, 8, 13),
  (1, 6, 9, 10)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 9, 13),
  (1, 6, 10, 11),
  (1, 6, 11, 13),
  (1, 7, 2, 10),
  (1, 7, 2, 13),
  (1, 7, 3, 13),
  (1, 7, 4, 9),
  (1, 7, 4, 10),
  (1, 7, 4, 13),
  (1, 7, 6, 9),
  (1, 7, 6, 10),
  (1, 7, 6, 13),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 7, 10, 11),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 7, 11, 13)
]

def keysAtPart9 : Array (Key) := #[
  (1, 7, 12, 13),
  (1, 8, 0, 1),
  (1, 8, 0, 4),
  (1, 8, 0, 6),
  (1, 8, 0, 11),
  (1, 8, 0, 12),
  (1, 8, 0, 13),
  (1, 8, 1, 3),
  (1, 8, 1, 5),
  (1, 8, 1, 7),
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 13),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 5, 6),
  (1, 8, 5, 11),
  (1, 8, 5, 12)
]

def keysAtPart10 : Array (Key) := #[
  (1, 8, 5, 13),
  (1, 8, 6, 7),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 13),
  (1, 9, 0, 11),
  (1, 9, 3, 6),
  (1, 9, 3, 7),
  (1, 9, 3, 11),
  (1, 9, 3, 12),
  (1, 9, 3, 13),
  (1, 9, 4, 6),
  (1, 9, 4, 7),
  (1, 9, 4, 10),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 5, 13),
  (1, 9, 6, 7),
  (1, 9, 6, 10)
]

def keysAtPart11 : Array (Key) := #[
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 7, 11),
  (1, 9, 7, 12),
  (1, 9, 7, 13),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 10, 13),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 12, 13),
  (1, 10, 0, 4),
  (1, 10, 0, 5),
  (1, 10, 0, 6),
  (1, 10, 0, 7),
  (1, 10, 0, 8),
  (1, 10, 0, 9),
  (1, 10, 0, 11),
  (1, 10, 0, 12)
]

def keysAtPart12 : Array (Key) := #[
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 9),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 7, 8),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 8, 9),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 9, 11)
]

def keysAtPart13 : Array (Key) := #[
  (1, 11, 0, 1),
  (1, 11, 0, 3),
  (1, 11, 0, 7),
  (1, 11, 0, 10),
  (1, 11, 0, 12),
  (1, 11, 1, 2),
  (1, 11, 1, 3),
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 1, 9),
  (1, 11, 1, 10),
  (1, 11, 1, 12),
  (1, 11, 1, 13),
  (1, 11, 2, 3),
  (1, 11, 2, 10),
  (1, 11, 3, 7),
  (1, 11, 3, 8),
  (1, 11, 3, 9),
  (1, 11, 3, 10),
  (1, 11, 3, 12)
]

def keysAtPart14 : Array (Key) := #[
  (1, 11, 3, 13),
  (1, 11, 7, 8),
  (1, 11, 7, 9),
  (1, 11, 7, 10),
  (1, 11, 7, 12),
  (1, 11, 8, 10),
  (1, 11, 8, 12),
  (1, 11, 9, 10),
  (1, 11, 9, 12),
  (1, 11, 9, 13),
  (1, 11, 10, 12),
  (1, 11, 10, 13),
  (1, 11, 12, 13),
  (1, 12, 1, 2),
  (1, 12, 1, 4),
  (1, 12, 1, 5),
  (1, 12, 1, 7),
  (1, 12, 1, 8),
  (1, 12, 1, 9),
  (1, 12, 1, 11)
]

def keysAtPart15 : Array (Key) := #[
  (1, 12, 2, 5),
  (1, 12, 2, 7),
  (1, 12, 2, 10),
  (1, 12, 4, 5),
  (1, 12, 4, 7),
  (1, 12, 4, 10),
  (1, 12, 5, 7),
  (1, 12, 5, 8),
  (1, 12, 5, 9),
  (1, 12, 5, 10),
  (1, 12, 5, 11),
  (1, 12, 7, 8),
  (1, 12, 7, 9),
  (1, 12, 7, 10),
  (1, 12, 7, 11),
  (1, 12, 8, 10),
  (1, 12, 9, 10),
  (1, 12, 10, 11),
  (2, 1193, 0, 0),
  (2, 1449, 0, 0)
]

def keysAtPart16 : Array (Key) := #[
  (2, 1961, 0, 0),
  (2, 1130, 0, 0),
  (2, 1065, 0, 0),
  (2, 1950, 0, 0),
  (2, 1562, 0, 0),
  (2, 57, 0, 0),
  (2, 1054, 0, 0),
  (2, 5226, 0, 0),
  (2, 953, 0, 0),
  (2, 2025, 0, 0),
  (2, 4089, 0, 0),
  (2, 5738, 0, 0),
  (2, 2172, 0, 0),
  (2, 3934, 0, 0),
  (2, 2908, 0, 0),
  (2, 3610, 0, 0),
  (2, 957, 0, 0),
  (2, 941, 0, 0),
  (2, 1128, 0, 0),
  (2, 7004, 0, 0)
]

def keysAtPart17 : Array (Key) := #[
  (2, 3870, 0, 0),
  (2, 7274, 0, 0),
  (2, 3176, 0, 0),
  (2, 2493, 0, 0),
  (2, 3096, 0, 0),
  (2, 3102, 0, 0),
  (2, 3065, 0, 0),
  (2, 6652, 0, 0),
  (2, 829, 0, 0),
  (2, 4137, 0, 0),
  (2, 4062, 0, 0),
  (2, 5224, 0, 0),
  (2, 3068, 0, 0),
  (2, 2985, 0, 0),
  (2, 3098, 0, 0),
  (2, 8190, 0, 0),
  (2, 3036, 0, 0),
  (2, 5354, 0, 0),
  (2, 7288, 0, 0),
  (2, 1258, 0, 0)
]

def keysAtPart18 : Array (Key) := #[
  (2, 5033, 0, 0),
  (2, 1129, 0, 0),
  (2, 6269, 0, 0),
  (2, 3001, 0, 0),
  (2, 8030, 0, 0),
  (2, 2461, 0, 0),
  (2, 7132, 0, 0),
  (2, 7256, 0, 0),
  (2, 7069, 0, 0),
  (2, 6397, 0, 0),
  (2, 1178, 0, 0),
  (2, 3961, 0, 0),
  (2, 4969, 0, 0),
  (2, 7144, 0, 0),
  (2, 1822, 0, 0),
  (2, 1642, 0, 0),
  (2, 685, 0, 0),
  (2, 557, 0, 0),
  (2, 7390, 0, 0),
  (2, 7386, 0, 0)
]

def keysAtPart19 : Array (Key) := #[
  (2, 2089, 0, 0),
  (2, 7770, 0, 0),
  (2, 6268, 0, 0),
  (2, 7294, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 340 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(46, 57), (53, 67), (54, 71), (55, 73), (56, 75), (328, 0)],
  [(4, 5), (18, 9), (27, 13), (32, 17), (36, 19), (40, 23), (41, 25), (42, 27), (322, 0)],
  [(385, 21), (322, 26), (14, 7), (24, 11), (355, 0)],
  [(85, 113), (100, 119), (107, 127), (108, 129), (109, 131), (353, 0)],
  [(113, 127), (119, 131), (353, 0)],
  [(385, 21), (353, 126), (387, 125), (388, 137), (98, 117), (114, 139), (370, 0)],
  [(387, 125), (388, 137), (389, 130), (99, 117), (111, 127), (120, 139), (324, 0)],
  [(189, 227), (196, 233), (201, 237), (202, 247), (203, 249), (204, 251), (319, 0)],
  [(187, 227), (190, 233), (191, 237), (192, 247), (193, 249), (194, 251), (319, 0)],
  [(237, 281), (243, 289), (247, 291), (253, 295), (256, 297), (259, 303), (343, 0)],
  [(181, 227), (182, 233), (183, 237), (184, 247), (185, 249), (186, 251), (319, 0)],
  [(364, 346), (295, 339), (307, 353), (308, 355), (309, 357), (382, 0)],
  [(385, 21), (260, 311), (261, 315), (262, 323), (263, 329), (359, 0)],
  [(260, 309), (265, 313), (267, 323), (268, 325), (269, 327), (271, 333), (272, 335), (354, 0)],
  [(136, 175), (140, 179), (141, 183), (142, 185), (143, 187), (360, 0)],
  [(385, 21), (25, 17), (26, 19), (30, 27), (362, 0)],
  [(385, 21), (399, 13), (362, 26), (7, 5), (21, 9), (24, 11), (44, 23), (45, 25), (355, 0)],
  [(385, 21), (272, 311), (280, 315), (291, 329), (359, 0)],
  [(48, 57), (59, 67), (64, 69), (70, 73), (71, 75), (72, 77), (73, 79), (371, 0)],
  [(385, 21), (210, 259), (216, 261), (222, 265), (225, 267), (228, 273), (230, 275), (231, 277), (378, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(50, 57), (61, 67), (67, 69), (72, 71), (75, 73), (78, 75), (81, 79), (346, 0)],
  [(385, 21), (329, 326), (357, 332), (288, 0)],
  [(270, 311), (274, 313), (287, 327), (290, 333), (291, 335), (344, 0)],
  [(385, 21), (268, 311), (286, 333), (357, 0)],
  [(407, 325), (329, 326), (405, 310), (269, 0)],
  [(261, 309), (275, 323), (276, 325), (277, 327), (279, 333), (280, 335), (345, 0)],
  [(320, 264), (206, 259), (219, 273), (409, 315), (408, 328), (285, 325), (287, 327), (290, 333), (291, 335), (345, 0)],
  [(87, 113), (108, 125), (110, 127), (116, 137), (117, 139), (374, 0)],
  [(51, 57), (62, 67), (73, 71), (76, 73), (79, 75), (328, 0)],
  [(385, 21), (55, 59), (65, 69), (70, 71), (75, 77), (76, 79), (77, 81), (379, 0)],
  [(52, 57), (63, 67), (69, 69), (74, 71), (77, 73), (80, 75), (82, 79), (346, 0)],
  [(385, 21), (211, 265), (212, 267), (213, 273), (214, 275), (215, 277), (216, 279), (413, 73), (384, 59), (402, 71), (404, 77), (412, 79), (414, 81), (379, 68), (47, 57), (58, 67), (66, 75), (328, 0)],
  [(47, 57), (58, 67), (64, 71), (65, 73), (66, 75), (68, 79), (363, 0)],
  [(213, 261), (219, 265), (226, 275), (227, 277), (228, 279), (320, 0)],
  [(385, 21), (380, 118), (100, 125), (105, 137), (106, 139), (323, 0)],
  [(236, 281), (242, 289), (246, 291), (251, 293), (257, 303), (258, 305), (400, 0)],
  [(393, 299), (419, 297), (336, 294), (250, 293), (254, 303), (255, 305), (400, 0)],
  [(393, 299), (232, 281), (240, 291), (241, 295), (242, 297), (337, 0)],
  [(385, 21), (393, 299), (421, 289), (25, 13), (33, 23), (34, 25), (35, 27), (348, 0)],
  [(188, 227), (195, 233), (197, 237), (198, 247), (199, 249), (200, 251), (319, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(385, 21), (392, 231), (393, 299), (394, 225), (423, 235), (17, 9), (26, 13), (31, 17), (37, 23), (38, 25), (39, 27), (377, 0)],
  [(421, 289), (424, 19), (420, 6), (0, 5), (8, 9), (9, 13), (12, 23), (13, 25), (14, 27), (322, 0)],
  [(163, 201), (167, 205), (170, 209), (172, 215), (176, 219), (177, 221), (178, 223), (318, 0)],
  [(385, 21), (417, 273), (403, 279), (413, 73), (402, 71), (404, 77), (379, 58), (46, 57), (53, 67), (56, 75), (330, 0)],
  [(385, 21), (417, 273), (262, 309), (275, 315), (281, 325), (282, 327), (284, 333), (372, 0)],
  [(385, 21), (260, 311), (261, 315), (262, 323), (263, 329), (264, 333), (357, 0)],
  [(417, 273), (84, 119), (85, 125), (86, 127), (87, 129), (88, 131), (90, 137), (373, 0)],
  [(417, 273), (205, 253), (214, 261), (220, 265), (223, 267), (229, 277), (230, 279), (387, 125), (402, 71), (404, 77), (414, 81), (416, 69), (430, 113), (427, 78), (57, 59), (79, 75), (390, 118), (97, 117), (101, 127), (105, 137), (106, 139), (324, 0)],
  [(417, 273), (84, 113), (100, 125), (101, 127), (102, 129), (103, 131), (105, 137), (106, 139), (326, 0)],
  [(426, 217), (147, 179), (152, 183), (158, 195), (333, 0)],
  [(211, 261), (218, 267), (220, 275), (221, 277), (222, 279), (429, 309), (428, 323), (410, 0)],
  [(417, 273), (426, 217), (433, 185), (333, 194), (139, 175), (160, 187), (360, 0)],
  [(385, 21), (426, 217), (131, 173), (141, 177), (152, 185), (153, 187), (155, 191), (156, 195), (401, 335), (340, 332), (271, 311), (290, 329), (359, 0)],
  [(417, 273), (421, 289), (426, 217), (425, 16), (3, 5), (10, 7), (16, 9), (22, 11), (25, 13), (33, 23), (34, 25), (35, 27), (422, 296), (251, 293), (252, 295), (257, 303), (258, 305), (369, 222), (164, 201), (165, 203), (168, 205), (171, 209), (179, 219), (180, 221), (411, 129), (433, 185), (395, 350), (296, 339), (301, 341), (304, 345), (306, 347), (311, 353), (312, 355), (313, 357), (314, 359), (403, 279), (415, 261), (431, 275), (429, 309), (434, 265), (320, 276), (209, 259), (224, 267), (409, 315), (428, 323), (436, 183), (435, 178), (124, 171), (148, 187), (149, 189), (151, 195), (332, 0)],
  [(391, 239), (392, 231), (393, 299), (394, 225), (423, 235), (426, 217), (425, 16), (437, 214), (422, 296), (166, 205), (169, 209), (173, 219), (174, 221), (175, 223), (252, 295), (376, 0)],
  [(421, 289), (124, 171), (146, 183), (147, 185), (148, 187), (149, 189), (151, 195), (438, 280), (234, 293), (238, 303), (332, 0)],
  [(417, 273), (83, 113), (91, 125), (92, 127), (93, 129), (94, 131), (95, 137), (96, 139), (326, 0)],
  [(393, 299), (421, 289), (299, 339), (310, 347), (314, 351), (317, 357), (438, 280), (234, 293), (236, 297), (238, 303), (239, 305), (339, 0)],
  [(385, 21), (6, 5), (13, 7), (20, 9), (29, 13), (34, 17), (38, 19), (43, 23), (350, 0)],
  [(267, 311), (275, 315), (283, 329), (321, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(421, 289), (296, 339), (312, 355), (313, 357), (438, 280), (234, 293), (235, 295), (236, 297), (238, 303), (239, 305), (347, 0)],
  [(417, 273), (210, 259), (216, 261), (217, 263), (222, 265), (230, 275), (231, 277), (383, 0)],
  [(417, 273), (89, 113), (104, 119), (112, 127), (115, 129), (118, 131), (353, 0)],
  [(417, 273), (445, 279), (320, 274), (387, 125), (446, 133), (208, 259), (432, 119), (440, 115), (341, 136), (90, 113), (116, 129), (388, 0)],
  [(417, 273), (139, 175), (151, 179), (156, 183), (158, 185), (160, 187), (360, 0)],
  [(417, 273), (138, 175), (149, 179), (154, 183), (157, 185), (159, 187), (360, 0)],
  [(393, 299), (417, 273), (421, 289), (445, 279), (447, 276), (229, 275), (448, 195), (449, 189), (356, 170), (122, 175), (125, 183), (126, 185), (127, 187), (360, 0)],
  [(417, 273), (445, 279), (450, 260), (214, 275), (215, 277), (404, 77), (412, 79), (414, 81), (416, 69), (367, 0)],
  [(417, 273), (263, 309), (283, 323), (285, 325), (287, 327), (290, 333), (291, 335), (345, 0)],
  [(417, 273), (421, 289), (438, 280), (439, 179), (441, 359), (444, 351), (234, 293), (235, 295), (236, 297), (238, 303), (239, 305), (347, 356), (302, 341), (305, 345), (309, 347), (315, 353), (445, 279), (451, 264), (206, 259), (211, 261), (220, 275), (221, 277), (409, 315), (452, 329), (351, 332), (264, 309), (284, 323), (286, 325), (288, 327), (329, 0)],
  [(269, 311), (277, 315), (287, 329), (288, 333), (327, 0)],
  [(417, 273), (454, 327), (409, 315), (327, 310), (260, 309), (267, 323), (268, 325), (272, 335), (345, 0)],
  [(417, 273), (445, 279), (454, 327), (450, 264), (206, 259), (220, 275), (221, 277), (409, 315), (455, 332), (264, 309), (284, 323), (286, 325), (329, 0)],
  [(421, 289), (121, 171), (131, 183), (132, 185), (133, 187), (134, 189), (135, 195), (438, 280), (234, 293), (238, 303), (332, 0)],
  [(121, 173), (123, 177), (125, 183), (126, 185), (127, 187), (128, 191), (129, 195), (321, 0)],
  [(393, 299), (421, 289), (458, 171), (438, 280), (457, 173), (234, 293), (235, 295), (236, 297), (238, 303), (352, 188), (144, 177), (154, 183), (157, 185), (161, 191), (375, 0)],
  [(385, 21), (379, 8), (1, 5), (16, 17), (17, 19), (21, 27), (325, 0)],
  [(385, 21), (6, 5), (20, 9), (29, 13), (34, 17), (38, 19), (43, 23), (45, 27), (349, 0)],
  [(460, 6), (0, 5), (8, 9), (10, 17), (11, 19), (386, 0)],
  [(462, 12), (2, 5), (15, 9), (25, 17), (26, 19), (30, 27), (361, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(417, 273), (438, 280), (439, 179), (441, 359), (444, 351), (453, 338), (234, 293), (235, 295), (236, 297), (238, 303), (293, 341), (294, 345), (295, 347), (297, 353), (445, 279), (454, 327), (456, 260), (211, 265), (214, 275), (215, 277), (384, 59), (404, 77), (412, 79), (414, 81), (416, 69), (397, 311), (381, 74), (327, 332), (459, 194), (49, 57), (60, 67), (71, 71), (264, 309), (139, 175), (461, 25), (463, 22), (5, 5), (12, 7), (19, 9), (28, 13), (33, 17), (37, 19), (44, 27), (418, 112), (83, 115), (84, 119), (85, 125), (89, 133), (90, 137), (341, 0)],
  [(393, 299), (421, 289), (298, 339), (308, 347), (316, 357), (366, 0)],
  [(83, 115), (84, 119), (85, 125), (89, 133), (90, 137), (341, 0)],
  [(5, 5), (12, 7), (19, 9), (28, 13), (33, 17), (37, 19), (43, 25), (44, 27), (418, 0)],
  [(263, 309), (283, 323), (285, 325), (406, 0)],
  [(417, 273), (438, 280), (439, 179), (441, 359), (444, 351), (234, 293), (235, 295), (236, 297), (238, 303), (239, 305), (465, 355), (453, 338), (293, 341), (294, 345), (297, 353), (445, 279), (450, 260), (454, 327), (214, 275), (215, 277), (384, 59), (404, 77), (412, 79), (397, 311), (468, 329), (464, 314), (261, 309), (273, 313), (275, 323), (276, 325), (279, 333), (280, 335), (344, 0)],
  [(206, 259), (211, 261), (220, 275), (456, 328), (452, 0)],
  [(438, 280), (439, 179), (441, 359), (444, 351), (234, 293), (235, 295), (236, 297), (238, 303), (239, 305), (465, 355), (453, 338), (293, 341), (294, 345), (297, 353), (470, 265), (469, 24), (442, 194), (461, 174), (139, 0)],
  [(442, 194), (461, 174), (139, 0)],
  [(417, 273), (211, 265), (214, 275), (215, 277), (216, 279), (412, 0)],
  [(385, 21), (417, 273), (278, 315), (285, 325), (287, 327), (290, 333), (452, 258), (372, 266), (207, 0)],
  [(393, 299), (421, 289), (471, 290), (338, 314), (233, 281), (245, 295), (246, 297), (248, 303), (249, 305), (266, 311), (368, 0)],
  [(417, 273), (474, 274), (208, 259), (229, 277), (432, 119), (387, 125), (446, 133), (342, 0)],
  [(417, 273), (6, 5), (13, 7), (20, 9), (23, 11), (29, 13), (43, 23), (45, 27), (472, 178), (124, 171), (130, 173), (137, 175), (140, 177), (146, 183), (147, 185), (148, 187), (150, 191), (151, 195), (396, 309), (443, 323), (401, 335), (475, 328), (270, 311), (274, 313), (285, 325), (287, 327), (290, 333), (476, 260), (215, 277), (473, 79), (404, 77), (344, 0)],
  [(417, 273), (215, 277), (216, 279), (473, 79), (263, 309), (270, 311), (274, 313), (283, 323), (285, 325), (287, 327), (290, 333), (291, 335), (404, 77), (344, 0)],
  [(417, 273), (263, 309), (283, 323), (285, 325), (287, 327), (290, 333), (291, 335), (478, 261), (320, 276), (345, 258), (209, 0)],
  [(393, 299), (421, 289), (471, 290), (294, 339), (303, 347), (304, 351), (305, 357), (244, 293), (246, 297), (248, 303), (249, 305), (339, 0)],
  [(393, 299), (421, 289), (471, 290), (127, 171), (148, 179), (153, 183), (159, 189), (160, 195), (244, 293), (246, 297), (248, 303), (334, 0)],
  [(480, 345), (302, 341), (313, 351), (315, 353), (316, 355), (447, 0)],
  [(393, 299), (421, 289), (471, 290), (296, 339), (306, 347), (313, 357), (244, 293), (245, 295), (246, 297), (248, 303), (249, 305), (366, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(480, 345), (483, 351), (293, 341), (297, 353), (298, 355), (447, 0)],
  [(393, 299), (421, 289), (471, 290), (480, 345), (483, 351), (484, 339), (244, 293), (245, 295), (246, 297), (248, 303), (249, 305), (339, 346), (465, 355), (300, 341), (307, 353), (447, 0)],
  [(417, 273), (481, 187), (139, 175), (151, 179), (156, 183), (158, 185), (485, 276), (229, 275), (231, 279), (360, 0)],
  [(471, 290), (480, 345), (483, 351), (300, 341), (307, 353), (308, 355), (310, 359), (244, 293), (245, 295), (246, 297), (248, 303), (470, 0)],
  [(393, 299), (421, 289), (471, 290), (483, 351), (299, 339), (310, 347), (317, 357), (244, 293), (246, 297), (248, 303), (249, 305), (339, 0)],
  [(480, 345), (483, 351), (488, 359), (272, 311), (280, 315), (289, 327), (291, 329), (292, 333), (331, 0)],
  [(417, 273), (421, 289), (471, 290), (480, 345), (483, 351), (488, 359), (211, 265), (214, 275), (215, 277), (216, 279), (473, 79), (478, 329), (233, 281), (244, 293), (245, 295), (246, 297), (248, 303), (249, 305), (384, 59), (404, 77), (414, 81), (416, 69), (477, 25), (465, 355), (397, 311), (381, 74), (489, 335), (454, 327), (466, 113), (49, 57), (60, 67), (71, 71), (365, 332), (467, 23), (264, 309), (279, 315), (463, 0)],
  [(417, 273), (471, 290), (480, 345), (481, 187), (483, 351), (485, 276), (486, 195), (244, 293), (245, 295), (246, 297), (248, 303), (249, 305), (209, 259), (229, 275), (231, 279), (465, 355), (409, 315), (452, 329), (398, 177), (450, 178), (124, 171), (130, 173), (146, 183), (147, 185), (150, 191), (338, 0)],
  [(393, 299), (417, 273), (421, 289), (471, 290), (480, 345), (481, 187), (483, 351), (488, 359), (244, 293), (245, 295), (246, 297), (248, 303), (249, 305), (339, 338), (465, 355), (293, 341), (297, 353), (490, 261), (491, 264), (206, 259), (220, 275), (470, 178), (409, 315), (452, 329), (124, 171), (130, 173), (140, 177), (146, 183), (147, 185), (150, 191), (151, 195), (338, 0)],
  [(417, 273), (481, 187), (206, 259), (211, 261), (220, 275), (487, 178), (409, 315), (124, 171), (130, 173), (140, 177), (146, 183), (147, 185), (150, 191), (151, 195), (338, 0)],
  [(481, 187), (130, 173), (140, 177), (146, 183), (147, 185), (150, 191), (151, 195), (321, 0)],
  [(393, 299), (421, 289), (471, 290), (481, 187), (494, 179), (244, 293), (245, 295), (246, 297), (248, 303), (356, 188), (134, 173), (144, 177), (154, 183), (157, 185), (161, 191), (321, 0)],
  [(393, 299), (421, 289), (471, 290), (480, 345), (481, 187), (483, 351), (488, 359), (233, 281), (244, 293), (245, 295), (246, 297), (248, 303), (249, 305), (465, 355), (327, 332), (454, 327), (292, 335), (458, 171), (495, 194), (135, 173), (139, 175), (145, 177), (156, 183), (158, 185), (162, 191), (368, 0)],
  [(417, 273), (483, 351), (492, 346), (295, 339), (300, 341), (307, 353), (308, 355), (493, 265), (445, 279), (491, 260), (214, 275), (215, 277), (473, 79), (384, 59), (404, 77), (414, 81), (416, 69), (397, 311), (358, 66), (496, 314), (60, 75), (261, 309), (273, 313), (275, 323), (276, 325), (279, 333), (280, 335), (335, 0)],
  [(417, 273), (492, 346), (497, 328), (300, 341), (307, 353), (263, 309), (283, 323), (285, 325), (287, 327), (290, 333), (291, 335), (478, 261), (491, 264), (206, 259), (220, 275), (345, 0)],
  [(206, 259), (211, 261), (220, 275), (452, 0)],
  [(483, 351), (498, 356), (478, 261), (499, 265), (315, 353), (316, 355), (482, 276), (445, 279), (229, 275), (479, 0)],
  [(471, 290), (480, 345), (481, 187), (483, 351), (488, 359), (498, 356), (500, 329), (244, 293), (245, 295), (246, 297), (248, 303), (302, 341), (309, 347), (315, 353), (316, 355), (490, 261), (456, 178), (124, 171), (130, 173), (137, 175), (140, 177), (146, 183), (147, 185), (150, 191), (151, 195), (338, 314), (475, 334), (280, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 444 then (if i < 404 then hintsAtPart0[i-384]?.getD [] else (if i < 424 then hintsAtPart1[i-404]?.getD [] else hintsAtPart2[i-424]?.getD [])) else (if i < 464 then hintsAtPart3[i-444]?.getD [] else (if i < 484 then hintsAtPart4[i-464]?.getD [] else hintsAtPart5[i-484]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (384+i)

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
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 384) : testSeed i = true := by
  have partition : List.range 384 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) := by decide +kernel
  have all : (List.range 384).all testSeed = true := by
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
theorem allRupChunk108 : (List.range' 108 10).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 118) : testRup i = true := by
  have partition : List.range 118 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 10) := by decide +kernel
  have all : (List.range 118).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 384 501 allSeeds
  · intro j lo hi
    have check := allRup (j-384) (by omega)
    have e : 384+(j-384) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29965_aux

theorem PEqualNP.Outside.L_lib_29965 :
    let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [0, 6], [0, 12], [1, 8], [2, 9], [1, 2], [2, 3], [5, 6], [0, 13], [0, 1]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 13 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29965_aux.verified M hM
