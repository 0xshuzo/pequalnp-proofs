import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29175_aux
def base : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [5, 6], [3, 11], [6, 12], [0, 1], [1, 8], [2, 9], [1, 2], [2, 4], [3, 5], [6, 13], [0, 6]]
def n : ℕ := 14
def s : ℕ := 1
def t : ℕ := 4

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
  [5, 11],
  [5, 17],
  [5, 19],
  [5, 21],
  [5, 23],
  [5, 25],
  [5, 27],
  [7, 11],
  [7, 21],
  [7, 23],
  [7, 25],
  [7, 27],
  [11, 13],
  [11, 17],
  [11, 19],
  [13, 21],
  [13, 23],
  [13, 25],
  [13, 27],
  [17, 21]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [17, 23],
  [17, 25],
  [17, 27],
  [19, 21],
  [19, 23],
  [19, 25],
  [19, 27],
  [57, 67],
  [57, 69],
  [57, 77],
  [57, 79],
  [57, 81],
  [57, 83],
  [67, 69],
  [67, 71],
  [67, 73],
  [67, 75],
  [67, 77],
  [67, 79],
  [69, 71]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [69, 73],
  [69, 75],
  [69, 79],
  [69, 81],
  [69, 83],
  [71, 77],
  [71, 79],
  [71, 81],
  [71, 83],
  [73, 77],
  [73, 79],
  [73, 81],
  [73, 83],
  [75, 77],
  [75, 79],
  [75, 81],
  [75, 83],
  [77, 79],
  [77, 81],
  [77, 83]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [79, 81],
  [79, 83],
  [85, 93],
  [85, 105],
  [85, 107],
  [85, 109],
  [85, 111],
  [87, 93],
  [87, 107],
  [87, 109],
  [87, 111],
  [89, 93],
  [89, 107],
  [89, 109],
  [89, 111],
  [93, 99],
  [93, 101],
  [93, 103],
  [93, 105],
  [93, 107]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [93, 109],
  [93, 111],
  [99, 105],
  [99, 107],
  [99, 109],
  [99, 111],
  [101, 105],
  [101, 107],
  [101, 109],
  [101, 111],
  [103, 105],
  [103, 107],
  [103, 109],
  [103, 111],
  [105, 107],
  [105, 109],
  [105, 111],
  [107, 109],
  [107, 111],
  [141, 143]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [141, 147],
  [141, 149],
  [141, 159],
  [141, 161],
  [141, 163],
  [143, 145],
  [143, 147],
  [143, 149],
  [143, 155],
  [143, 157],
  [143, 163],
  [143, 167],
  [145, 147],
  [145, 149],
  [145, 159],
  [145, 161],
  [145, 163],
  [145, 167],
  [147, 149],
  [147, 155]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [147, 157],
  [147, 159],
  [147, 161],
  [147, 163],
  [147, 167],
  [149, 155],
  [149, 157],
  [149, 159],
  [149, 167],
  [155, 159],
  [155, 161],
  [155, 163],
  [157, 159],
  [157, 161],
  [157, 163],
  [159, 163],
  [159, 167],
  [161, 167],
  [163, 167],
  [173, 179]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [173, 185],
  [173, 187],
  [173, 189],
  [173, 191],
  [173, 193],
  [173, 195],
  [175, 179],
  [175, 189],
  [175, 191],
  [175, 193],
  [175, 195],
  [179, 183],
  [179, 185],
  [179, 187],
  [179, 189],
  [179, 191],
  [179, 193],
  [179, 195],
  [183, 187],
  [183, 189]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [183, 191],
  [183, 193],
  [183, 195],
  [185, 189],
  [185, 191],
  [185, 193],
  [185, 195],
  [187, 189],
  [187, 191],
  [187, 193],
  [187, 195],
  [189, 191],
  [189, 193],
  [189, 195],
  [191, 193],
  [193, 195],
  [201, 207],
  [201, 215],
  [201, 217],
  [201, 219]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [201, 221],
  [201, 223],
  [203, 207],
  [203, 215],
  [203, 217],
  [203, 219],
  [203, 221],
  [203, 223],
  [207, 209],
  [207, 215],
  [209, 215],
  [209, 217],
  [209, 219],
  [209, 221],
  [209, 223],
  [215, 217],
  [215, 219],
  [215, 221],
  [215, 223],
  [225, 227]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [225, 231],
  [225, 237],
  [227, 233],
  [227, 235],
  [227, 239],
  [227, 247],
  [227, 249],
  [227, 251],
  [231, 233],
  [231, 235],
  [231, 239],
  [231, 245],
  [231, 247],
  [231, 249],
  [231, 251],
  [233, 237],
  [235, 237],
  [237, 239],
  [237, 245],
  [237, 247]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [237, 249],
  [237, 251],
  [253, 259],
  [259, 263],
  [259, 265],
  [259, 267],
  [259, 269],
  [259, 273],
  [259, 275],
  [259, 277],
  [259, 279],
  [263, 265],
  [265, 269],
  [265, 273],
  [265, 275],
  [265, 277],
  [265, 279],
  [281, 287],
  [281, 291],
  [281, 293]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [281, 295],
  [281, 297],
  [281, 299],
  [281, 303],
  [281, 305],
  [281, 307],
  [287, 291],
  [287, 295],
  [287, 297],
  [287, 303],
  [287, 305],
  [287, 307],
  [291, 293],
  [291, 295],
  [291, 297],
  [291, 299],
  [291, 303],
  [291, 305],
  [291, 307],
  [293, 295]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [293, 297],
  [293, 303],
  [293, 305],
  [293, 307],
  [295, 297],
  [295, 299],
  [295, 303],
  [295, 305],
  [295, 307],
  [297, 299],
  [297, 303],
  [297, 305],
  [297, 307],
  [299, 303],
  [299, 305],
  [299, 307],
  [303, 305],
  [303, 307],
  [305, 307],
  [309, 317]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [309, 333],
  [309, 335],
  [311, 317],
  [311, 335],
  [313, 317],
  [313, 333],
  [313, 335],
  [317, 321],
  [317, 323],
  [317, 325],
  [317, 327],
  [317, 333],
  [317, 335],
  [321, 335],
  [323, 333],
  [323, 335],
  [325, 333],
  [325, 335],
  [327, 335],
  [329, 335]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [333, 335],
  [337, 345],
  [337, 359],
  [339, 345],
  [339, 359],
  [341, 345],
  [341, 359],
  [343, 345],
  [343, 359],
  [345, 351],
  [345, 353],
  [345, 355],
  [351, 359],
  [353, 359],
  [355, 359],
  [367, 369],
  [367, 371],
  [367, 373],
  [367, 375],
  [369, 371]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [369, 373],
  [369, 375],
  [369, 379],
  [369, 381],
  [369, 383],
  [369, 385],
  [369, 387],
  [371, 373],
  [371, 375],
  [371, 379],
  [371, 381],
  [371, 383],
  [371, 385],
  [371, 387],
  [371, 389],
  [373, 379],
  [373, 381],
  [373, 383],
  [375, 379],
  [375, 381]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [375, 383],
  [379, 381],
  [379, 383],
  [379, 387],
  [381, 383],
  [381, 387],
  [200, 202, 208, 214, 216],
  [226, 230, 236, 244],
  [258, 264, 272],
  [182, 184, 186, 188, 192, 194, 286, 290, 292, 302],
  [68, 76, 172, 178, 182, 184, 186, 190, 192, 194],
  [78, 84, 86, 88, 98, 100, 102, 104, 108, 110],
  [92, 104, 106, 172, 174, 182, 184, 186, 192, 194],
  [280, 290, 294, 296, 302, 304, 306],
  [56, 66, 70, 72, 74, 78, 80, 82, 264, 272],
  [140, 142, 144, 146, 154, 156, 158, 166],
  [20, 24, 26, 280, 286, 290, 292, 296, 298, 302, 368, 370, 372, 374, 380, 382, 386],
  [214, 216, 220, 222, 280, 286, 290, 292, 294, 302, 368, 370, 372, 374, 378, 386],
  [4, 6, 12, 16, 18, 20],
  [366, 368, 370, 378, 380, 382]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [84, 92, 98, 100, 102, 106, 108, 110, 258, 272],
  [258, 264],
  [92, 106, 108, 110, 172, 174, 182, 184, 186, 188],
  [66, 68, 78, 80, 82, 172, 182, 184, 186, 188],
  [182, 184, 186, 188, 286, 290, 292, 302, 304, 306],
  [4, 6, 12, 16, 18],
  [178, 188, 190, 192, 194, 286, 292, 294, 296, 298],
  [84, 86, 88, 98, 100, 102, 104, 106, 108, 110],
  [200, 202, 208, 214],
  [84, 86, 98, 100, 102, 104, 108, 110, 286, 302],
  [214, 216, 280, 286, 290, 292, 294, 302, 304, 306],
  [286, 290, 302, 304, 306, 366, 378, 380, 382, 384],
  [86, 102, 104, 108, 280, 286, 294, 296, 302, 306],
  [336, 338, 340, 342, 350, 352, 354],
  [84, 92, 98, 100, 102, 106, 258, 272, 276, 278, 372, 374, 378, 380, 382, 386],
  [140, 144, 146, 148, 154, 156, 166, 280, 286, 292, 294, 296, 304, 306],
  [148, 162, 166, 172, 174, 178, 182, 184, 186, 188, 308, 310, 312, 322, 324, 326, 328],
  [20, 280, 286, 290, 292, 296, 298, 302, 304, 306],
  [86, 102, 104, 106, 280, 286, 294, 296, 304, 306],
  [226, 230, 236]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [308, 310, 312, 320, 322, 324, 326, 332, 334],
  [84, 88, 92, 98, 100, 106, 108, 280, 290, 292, 294, 296, 302, 304, 368, 372, 374, 378, 380, 386, 388],
  [84, 88, 92, 98, 100, 102, 106, 280, 290, 292, 294, 296, 298, 302, 368, 372, 374, 378, 380, 382, 386],
  [172, 174, 178, 182, 184, 186, 188, 192, 308, 310, 312, 322, 324, 326, 328, 332, 344, 358],
  [66, 68, 72, 74, 78, 80, 172, 182, 188, 194, 252, 266, 272, 278],
  [84, 92, 98, 102, 106, 200, 202, 216, 220, 222, 258, 268, 272, 276, 278, 372, 374, 378, 382, 386],
  [68, 80, 146, 148, 172, 178, 182, 184, 186, 188, 190, 194],
  [202, 208, 216, 224, 232, 234, 238, 246, 248, 250, 280, 290, 294, 298, 302, 304, 306],
  [66, 140, 142, 144, 154, 156, 158, 160, 162, 166, 316],
  [66, 80, 82, 316, 332, 334, 366, 368, 378, 380, 382, 384, 386],
  [280, 286, 292, 294, 296, 368, 370, 372, 378, 380],
  [56, 68, 70, 72, 74, 262, 272, 274, 276, 278, 370, 372, 378, 380, 382],
  [10, 16, 18, 20, 22, 24, 26, 280, 286, 292, 368, 370, 372],
  [56, 68, 70, 74, 200, 206, 216, 218, 220, 222, 262, 268, 272, 274, 276, 278, 370, 372, 378, 382],
  [10, 20, 22, 24, 26, 280, 286, 292, 296, 298, 368, 370, 372, 380, 382],
  [186, 188, 190, 192, 194, 286, 290, 292, 294, 296, 312, 316, 320, 322, 324],
  [142, 158, 160, 162, 280, 286, 290, 294, 296, 306, 308, 312, 316, 322, 324, 334],
  [206, 214, 216, 218, 220, 222, 280, 286, 292, 294, 368, 370, 372, 378],
  [79, 262, 272, 274, 276, 278, 370, 372, 378, 380, 382],
  [183, 286, 298, 292, 294, 296]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [273],
  [105, 258],
  [107, 78],
  [77, 172, 174, 182, 184, 186, 192, 194],
  [189],
  [69, 264],
  [291, 192, 194, 178, 190],
  [286, 292, 194, 178, 190, 192, 184, 182, 186],
  [287],
  [299],
  [293],
  [383, 280, 296, 294],
  [57, 184, 182, 186, 172],
  [378, 372, 106, 276, 100, 84, 98, 278, 102, 92, 258, 380, 296, 280, 294, 370],
  [21],
  [18, 16, 280, 368, 370, 372, 12, 4],
  [19, 368, 296, 280, 370, 372, 380, 382],
  [27],
  [258, 92, 378, 100, 84, 98, 106, 102, 372, 380, 296, 280, 294, 370],
  [83, 276, 370, 378, 372, 382, 278, 262, 274, 380]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [186, 184, 182, 78, 68, 82, 66, 80],
  [187, 74, 78, 278, 68, 72, 66, 80, 252, 266],
  [74, 72, 182, 68, 252, 266, 278, 382, 370, 56, 276, 262, 274, 380, 372, 378],
  [185, 294, 296],
  [263],
  [379, 380, 296, 382, 372, 370, 280, 302, 290],
  [75, 182, 184, 186],
  [73, 182, 184, 186],
  [173, 296, 294],
  [93, 78],
  [175, 296, 294],
  [217],
  [373],
  [186, 278, 370, 182, 380, 68, 266, 382, 276, 274, 252, 378, 184, 172],
  [187, 294, 296],
  [85, 174, 172, 186, 182, 184],
  [259, 182, 370, 380, 186, 382, 378, 184, 172],
  [111, 280, 380, 258, 106, 92, 296, 378, 294, 370],
  [280, 258, 380, 378, 106, 92, 296, 294, 370],
  [294, 92, 378, 380, 296, 370, 382]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [295],
  [370, 380, 106, 280, 378, 296, 258],
  [99, 174, 172, 186, 182, 184],
  [201, 302, 368, 290, 280, 370, 374, 378, 386],
  [303, 102, 106, 86, 104],
  [203, 368, 280, 290, 302, 370, 374, 378, 386],
  [221],
  [296, 380, 370, 382, 378, 106, 280],
  [369, 370, 290, 378, 302, 106, 280],
  [370, 374, 202, 290, 302, 280, 214, 378, 386, 106],
  [93, 306, 280, 302, 296],
  [109, 92, 378, 290, 368, 380, 106, 374, 296, 280, 102, 302, 382, 386],
  [306, 296, 280, 302, 102, 106, 378, 290, 368, 380, 374, 382, 386],
  [92, 368, 378, 290, 302, 380, 106, 374, 296, 280, 102, 382, 386],
  [375],
  [93],
  [281, 182, 186, 184],
  [108, 306, 302, 296, 102, 106],
  [259, 370, 184, 186, 378, 56, 182, 200, 222, 218, 206, 382],
  [370, 368, 102, 378, 302, 290, 106, 296]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [368, 102, 106, 378, 296, 290, 302],
  [369, 106, 280, 302, 290],
  [103, 172, 174, 182, 184, 186],
  [291, 106],
  [302, 106, 296],
  [109, 303],
  [106, 296],
  [17, 380, 296, 368, 370],
  [11, 368, 280, 370],
  [5, 380, 296, 368, 370],
  [379, 296],
  [207],
  [209, 378, 280, 368, 370],
  [219],
  [297, 214],
  [370, 214],
  [359],
  [163],
  [317],
  [147, 312, 296, 308, 322, 324, 334]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [334, 312, 160, 158, 142, 296, 366, 368, 380, 382, 384, 386],
  [312, 148, 296, 166, 160, 158, 142, 366, 368, 380, 382, 384, 386],
  [313, 66, 366, 82, 80, 368, 378, 380, 382, 384, 386],
  [142, 158, 334, 296, 366, 368, 380, 382, 384, 386],
  [143, 296],
  [159, 296],
  [144, 140, 154, 166, 214, 146],
  [145, 296, 386, 366, 368, 380, 382, 384],
  [161, 214],
  [166, 214],
  [345, 296, 324, 332, 326, 322, 308, 312],
  [192, 194, 332, 312, 324, 326, 328, 310, 308, 296, 322, 320],
  [194, 146, 148, 332, 312, 324, 326, 328, 310, 308, 296, 322, 320],
  [214],
  [195, 326, 322, 172, 174, 184, 186, 332, 312, 324, 182, 328, 310, 344, 308],
  [149, 66],
  [147, 66],
  [380, 368, 334, 296],
  [371, 334, 296],
  [370, 56, 70, 378, 382, 68, 184, 186, 182]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [296],
  [227],
  [245],
  [225],
  [235],
  [231],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])))) else (if i < 380 then (if i < 320 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []))) else (if i < 440 then (if i < 400 then rowsAtPart19[i-380]?.getD [] else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 5),
  (1, 0, 2, 8),
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 3, 5),
  (1, 0, 3, 10),
  (1, 0, 3, 11),
  (1, 0, 3, 12),
  (1, 0, 3, 13),
  (1, 0, 5, 6),
  (1, 0, 5, 8),
  (1, 0, 5, 9),
  (1, 0, 6, 10),
  (1, 0, 6, 11),
  (1, 0, 6, 12),
  (1, 0, 6, 13),
  (1, 0, 8, 10)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 9, 13),
  (1, 2, 0, 5),
  (1, 2, 0, 6),
  (1, 2, 0, 10),
  (1, 2, 0, 11),
  (1, 2, 0, 12),
  (1, 2, 0, 13),
  (1, 2, 5, 6),
  (1, 2, 5, 7),
  (1, 2, 5, 8),
  (1, 2, 5, 9),
  (1, 2, 5, 10),
  (1, 2, 5, 11),
  (1, 2, 6, 7)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 7, 10),
  (1, 2, 7, 11),
  (1, 2, 7, 12),
  (1, 2, 7, 13),
  (1, 2, 8, 10),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 9, 10),
  (1, 2, 9, 11),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 10, 13)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 11, 12),
  (1, 2, 11, 13),
  (1, 3, 0, 4),
  (1, 3, 0, 10),
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 1, 4),
  (1, 3, 1, 11),
  (1, 3, 1, 12),
  (1, 3, 1, 13),
  (1, 3, 2, 4),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 4, 7),
  (1, 3, 4, 8),
  (1, 3, 4, 9),
  (1, 3, 4, 10),
  (1, 3, 4, 11)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 4, 12),
  (1, 3, 4, 13),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 8, 10),
  (1, 3, 8, 11),
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 9, 10),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 10, 11),
  (1, 3, 10, 12),
  (1, 3, 10, 13),
  (1, 3, 11, 12),
  (1, 3, 11, 13),
  (1, 5, 0, 1)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 0, 3),
  (1, 5, 0, 4),
  (1, 5, 0, 9),
  (1, 5, 0, 10),
  (1, 5, 0, 11),
  (1, 5, 1, 2),
  (1, 5, 1, 3),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 8),
  (1, 5, 1, 11),
  (1, 5, 1, 13),
  (1, 5, 2, 3),
  (1, 5, 2, 4),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 13),
  (1, 5, 3, 4),
  (1, 5, 3, 7)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 3, 8),
  (1, 5, 3, 9),
  (1, 5, 3, 10),
  (1, 5, 3, 11),
  (1, 5, 3, 13),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 13),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 8, 9),
  (1, 5, 8, 10),
  (1, 5, 8, 11),
  (1, 5, 9, 11),
  (1, 5, 9, 13),
  (1, 5, 10, 13),
  (1, 5, 11, 13),
  (1, 6, 2, 5)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 2, 8),
  (1, 6, 2, 9),
  (1, 6, 2, 10),
  (1, 6, 2, 11),
  (1, 6, 2, 12),
  (1, 6, 2, 13),
  (1, 6, 3, 5),
  (1, 6, 3, 10),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 13),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 7, 9),
  (1, 6, 7, 10)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 7, 11),
  (1, 6, 7, 12),
  (1, 6, 7, 13),
  (1, 6, 8, 10),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 12),
  (1, 6, 9, 13),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 11, 12),
  (1, 6, 12, 13),
  (1, 7, 2, 5),
  (1, 7, 2, 9),
  (1, 7, 2, 10),
  (1, 7, 2, 11)
]

def keysAtPart9 : Array (Key) := #[
  (1, 7, 2, 12),
  (1, 7, 2, 13),
  (1, 7, 3, 5),
  (1, 7, 3, 9),
  (1, 7, 3, 10),
  (1, 7, 3, 11),
  (1, 7, 3, 12),
  (1, 7, 3, 13),
  (1, 7, 5, 6),
  (1, 7, 5, 9),
  (1, 7, 6, 9),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 12),
  (1, 7, 6, 13),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 8, 0, 1)
]

def keysAtPart10 : Array (Key) := #[
  (1, 8, 0, 3),
  (1, 8, 0, 6),
  (1, 8, 1, 4),
  (1, 8, 1, 5),
  (1, 8, 1, 7),
  (1, 8, 1, 11),
  (1, 8, 1, 12),
  (1, 8, 1, 13),
  (1, 8, 3, 4),
  (1, 8, 3, 5),
  (1, 8, 3, 7),
  (1, 8, 3, 10),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 13),
  (1, 8, 4, 6),
  (1, 8, 5, 6),
  (1, 8, 6, 7),
  (1, 8, 6, 10),
  (1, 8, 6, 11)
]

def keysAtPart11 : Array (Key) := #[
  (1, 8, 6, 12),
  (1, 8, 6, 13),
  (1, 9, 0, 3),
  (1, 9, 3, 5),
  (1, 9, 3, 6),
  (1, 9, 3, 7),
  (1, 9, 3, 8),
  (1, 9, 3, 10),
  (1, 9, 3, 11),
  (1, 9, 3, 12),
  (1, 9, 3, 13),
  (1, 9, 5, 6),
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 10, 0, 3),
  (1, 10, 0, 5),
  (1, 10, 0, 6)
]

def keysAtPart12 : Array (Key) := #[
  (1, 10, 0, 7),
  (1, 10, 0, 8),
  (1, 10, 0, 9),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 0, 13),
  (1, 10, 3, 5),
  (1, 10, 3, 7),
  (1, 10, 3, 8),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 6, 7)
]

def keysAtPart13 : Array (Key) := #[
  (1, 10, 6, 8),
  (1, 10, 6, 11),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 7, 8),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 8, 9),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 12, 13),
  (1, 11, 0, 4)
]

def keysAtPart14 : Array (Key) := #[
  (1, 11, 0, 12),
  (1, 11, 0, 13),
  (1, 11, 1, 4),
  (1, 11, 1, 13),
  (1, 11, 2, 4),
  (1, 11, 2, 12),
  (1, 11, 2, 13),
  (1, 11, 4, 6),
  (1, 11, 4, 7),
  (1, 11, 4, 8),
  (1, 11, 4, 9),
  (1, 11, 4, 12),
  (1, 11, 4, 13),
  (1, 11, 6, 13),
  (1, 11, 7, 12),
  (1, 11, 7, 13),
  (1, 11, 8, 12),
  (1, 11, 8, 13),
  (1, 11, 9, 13),
  (1, 11, 10, 13)
]

def keysAtPart15 : Array (Key) := #[
  (1, 11, 12, 13),
  (1, 12, 0, 4),
  (1, 12, 0, 11),
  (1, 12, 1, 4),
  (1, 12, 1, 11),
  (1, 12, 2, 4),
  (1, 12, 2, 11),
  (1, 12, 3, 4),
  (1, 12, 3, 11),
  (1, 12, 4, 7),
  (1, 12, 4, 8),
  (1, 12, 4, 9),
  (1, 12, 7, 11),
  (1, 12, 8, 11),
  (1, 12, 9, 11),
  (1, 13, 1, 2),
  (1, 13, 1, 3),
  (1, 13, 1, 4),
  (1, 13, 1, 5),
  (1, 13, 2, 3)
]

def keysAtPart16 : Array (Key) := #[
  (1, 13, 2, 4),
  (1, 13, 2, 5),
  (1, 13, 2, 7),
  (1, 13, 2, 8),
  (1, 13, 2, 9),
  (1, 13, 2, 10),
  (1, 13, 2, 11),
  (1, 13, 3, 4),
  (1, 13, 3, 5),
  (1, 13, 3, 7),
  (1, 13, 3, 8),
  (1, 13, 3, 9),
  (1, 13, 3, 10),
  (1, 13, 3, 11),
  (1, 13, 3, 12),
  (1, 13, 4, 7),
  (1, 13, 4, 8),
  (1, 13, 4, 9),
  (1, 13, 5, 7),
  (1, 13, 5, 8)
]

def keysAtPart17 : Array (Key) := #[
  (1, 13, 5, 9),
  (1, 13, 7, 8),
  (1, 13, 7, 9),
  (1, 13, 7, 11),
  (1, 13, 8, 9),
  (1, 13, 8, 11),
  (2, 1870, 0, 0),
  (2, 1614, 0, 0),
  (2, 1102, 0, 0),
  (2, 14211, 0, 0),
  (2, 15271, 0, 0),
  (2, 14311, 0, 0),
  (2, 13199, 0, 0),
  (2, 1610, 0, 0),
  (2, 1094, 0, 0),
  (2, 13263, 0, 0),
  (2, 13442, 0, 0),
  (2, 14082, 0, 0),
  (2, 1998, 0, 0),
  (2, 975, 0, 0)
]

def keysAtPart18 : Array (Key) := #[
  (2, 1038, 0, 0),
  (2, 78, 0, 0),
  (2, 1935, 0, 0),
  (2, 1927, 0, 0),
  (2, 1923, 0, 0),
  (2, 974, 0, 0),
  (2, 15395, 0, 0),
  (2, 16359, 0, 0),
  (2, 846, 0, 0),
  (2, 14307, 0, 0),
  (2, 1794, 0, 0),
  (2, 1987, 0, 0),
  (2, 5730, 0, 0),
  (2, 9167, 0, 0),
  (2, 13326, 0, 0),
  (2, 3618, 0, 0),
  (2, 1967, 0, 0),
  (2, 1154, 0, 0),
  (2, 3682, 0, 0),
  (2, 590, 0, 0)
]

def keysAtPart19 : Array (Key) := #[
  (2, 13295, 0, 0),
  (2, 9738, 0, 0),
  (2, 13322, 0, 0),
  (2, 6063, 0, 0),
  (2, 9351, 0, 0),
  (2, 13582, 0, 0),
  (2, 12199, 0, 0),
  (2, 1354, 0, 0),
  (2, 16327, 0, 0),
  (2, 4039, 0, 0),
  (2, 15906, 0, 0),
  (2, 15398, 0, 0),
  (2, 16290, 0, 0),
  (2, 15654, 0, 0),
  (2, 15522, 0, 0),
  (2, 15875, 0, 0),
  (2, 7746, 0, 0),
  (2, 16162, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 340 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(30, 57), (42, 69), (46, 71), (50, 73), (54, 75), (391, 0)],
  [(151, 179), (159, 189), (160, 191), (161, 193), (162, 195), (366, 0)],
  [(227, 259), (233, 265), (361, 0)],
  [(400, 273), (63, 85), (78, 93), (82, 99), (86, 101), (90, 103), (94, 107), (95, 109), (96, 111), (360, 0)],
  [(64, 85), (68, 87), (72, 89), (83, 99), (87, 101), (91, 103), (94, 105), (97, 109), (98, 111), (351, 0)],
  [(400, 273), (29, 57), (37, 67), (45, 71), (49, 73), (53, 75), (57, 79), (58, 81), (59, 83), (402, 107), (354, 264), (224, 259), (401, 105), (352, 92), (62, 85), (67, 87), (71, 89), (75, 99), (76, 101), (77, 103), (80, 109), (81, 111), (351, 0)],
  [(400, 273), (142, 173), (147, 175), (154, 179), (159, 183), (163, 185), (167, 187), (171, 191), (172, 193), (173, 195), (403, 77), (350, 68), (28, 57), (33, 67), (39, 71), (40, 73), (41, 75), (42, 79), (43, 81), (44, 83), (402, 107), (354, 264), (224, 259), (401, 105), (352, 92), (62, 85), (67, 87), (71, 89), (75, 99), (76, 101), (77, 103), (80, 109), (81, 111), (351, 0)],
  [(400, 273), (28, 57), (33, 67), (39, 71), (40, 73), (41, 75), (42, 79), (43, 81), (44, 83), (354, 0)],
  [(404, 189), (246, 287), (252, 293), (253, 295), (254, 297), (255, 299), (366, 0)],
  [(404, 189), (406, 291), (349, 302), (266, 295), (270, 297), (273, 299), (366, 0)],
  [(237, 281), (246, 291), (247, 295), (248, 297), (249, 303), (250, 305), (251, 307), (353, 0)],
  [(242, 281), (255, 291), (265, 295), (269, 297), (273, 303), (274, 305), (275, 307), (353, 0)],
  [(239, 281), (252, 291), (259, 295), (260, 297), (261, 303), (262, 305), (263, 307), (353, 0)],
  [(408, 287), (410, 293), (324, 369), (331, 371), (337, 373), (342, 379), (344, 381), (390, 0)],
  [(404, 189), (27, 67), (28, 69), (30, 79), (31, 81), (32, 83), (363, 0)],
  [(400, 273), (408, 287), (410, 293), (411, 383), (390, 368), (321, 375), (326, 387), (374, 0)],
  [(3, 5), (8, 7), (15, 13), (19, 17), (23, 19), (365, 0)],
  [(408, 287), (410, 293), (414, 21), (365, 6), (7, 11), (9, 23), (10, 25), (11, 27), (392, 0)],
  [(408, 287), (409, 299), (410, 293), (414, 21), (14, 11), (24, 23), (25, 25), (26, 27), (394, 0)],
  [(414, 21), (6, 5), (11, 7), (18, 13), (22, 17), (26, 19), (358, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(361, 264), (235, 277), (236, 279), (413, 0)],
  [(400, 273), (32, 57), (44, 69), (48, 71), (52, 73), (56, 75), (391, 0)],
  [(404, 189), (408, 287), (410, 293), (363, 172), (139, 179), (143, 191), (144, 193), (145, 195), (407, 0)],
  [(400, 273), (404, 189), (141, 173), (158, 183), (170, 195), (384, 0)],
  [(400, 273), (404, 189), (419, 83), (391, 70), (398, 79), (34, 67), (47, 81), (421, 187), (420, 184), (140, 173), (166, 195), (384, 0)],
  [(404, 189), (408, 287), (409, 299), (410, 293), (152, 179), (164, 191), (165, 193), (166, 195), (366, 0)],
  [(400, 273), (223, 259), (231, 265), (348, 0)],
  [(408, 287), (409, 299), (410, 293), (414, 21), (417, 27), (322, 369), (338, 375), (343, 387), (416, 19), (356, 24), (5, 5), (10, 7), (17, 13), (21, 17), (358, 0)],
  [(36, 67), (41, 69), (54, 79), (55, 81), (56, 83), (420, 0)],
  [(35, 67), (40, 69), (50, 79), (51, 81), (52, 83), (420, 0)],
  [(404, 189), (408, 287), (409, 299), (410, 293), (139, 179), (143, 191), (144, 193), (145, 195), (366, 0)],
  [(62, 85), (67, 87), (71, 89), (75, 99), (76, 101), (77, 103), (78, 105), (80, 109), (81, 111), (351, 0)],
  [(404, 189), (408, 287), (409, 299), (410, 293), (146, 179), (148, 191), (149, 193), (150, 195), (366, 0)],
  [(178, 201), (184, 203), (191, 209), (195, 215), (368, 0)],
  [(317, 367), (320, 369), (327, 371), (335, 379), (336, 381), (337, 383), (359, 0)],
  [(424, 263), (432, 373), (426, 75), (427, 73), (412, 57), (422, 0)],
  [(404, 189), (408, 287), (409, 299), (410, 293), (153, 179), (168, 191), (169, 193), (170, 195), (366, 0)],
  [(404, 189), (62, 93), (64, 107), (65, 109), (66, 111), (362, 0)],
  [(222, 253), (224, 265), (225, 267), (228, 275), (229, 277), (230, 279), (405, 69), (433, 0)],
  [(432, 373), (66, 85), (85, 99), (89, 101), (93, 103), (418, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(400, 273), (404, 189), (408, 287), (409, 299), (410, 293), (432, 373), (361, 264), (411, 383), (423, 185), (428, 173), (430, 175), (434, 187), (437, 111), (399, 183), (390, 368), (235, 277), (236, 279), (362, 108), (435, 85), (321, 375), (326, 387), (84, 99), (88, 101), (92, 103), (374, 0)],
  [(400, 273), (404, 189), (408, 287), (409, 299), (410, 293), (424, 263), (432, 373), (423, 185), (428, 173), (434, 187), (399, 183), (436, 259), (348, 264), (234, 275), (235, 277), (236, 279), (398, 79), (402, 107), (438, 280), (238, 291), (243, 303), (244, 305), (245, 307), (364, 0)],
  [(408, 287), (409, 299), (410, 293), (414, 21), (240, 281), (253, 291), (264, 297), (266, 303), (267, 305), (268, 307), (377, 0)],
  [(400, 273), (424, 263), (432, 373), (440, 295), (361, 264), (411, 383), (438, 92), (234, 275), (235, 277), (236, 279), (429, 78), (398, 0)],
  [(404, 189), (75, 93), (83, 107), (84, 109), (85, 111), (362, 0)],
  [(408, 287), (410, 293), (431, 217), (432, 373), (440, 295), (177, 215), (180, 221), (181, 223), (357, 0)],
  [(408, 287), (440, 295), (243, 281), (270, 297), (276, 305), (277, 307), (378, 0)],
  [(408, 287), (410, 293), (431, 217), (432, 373), (440, 295), (183, 215), (186, 221), (187, 223), (357, 0)],
  [(431, 217), (180, 201), (186, 203), (193, 209), (197, 215), (346, 0)],
  [(408, 287), (409, 299), (410, 293), (440, 295), (441, 258), (399, 183), (423, 185), (428, 173), (434, 187), (436, 0)],
  [(408, 287), (315, 367), (323, 381), (324, 383), (325, 385), (447, 296), (271, 305), (272, 307), (371, 0)],
  [(408, 287), (410, 293), (431, 217), (432, 373), (440, 295), (446, 221), (448, 369), (357, 222), (443, 201), (194, 209), (346, 0)],
  [(408, 287), (440, 295), (67, 87), (77, 103), (78, 105), (80, 109), (372, 0)],
  [(409, 299), (410, 293), (432, 373), (440, 295), (65, 85), (73, 89), (84, 99), (88, 101), (382, 0)],
  [(404, 189), (408, 287), (409, 299), (410, 293), (440, 295), (450, 93), (399, 183), (423, 185), (428, 173), (430, 175), (434, 187), (451, 109), (362, 110), (70, 87), (96, 105), (372, 0)],
  [(404, 189), (408, 287), (409, 299), (410, 293), (432, 373), (440, 295), (447, 370), (451, 109), (452, 306), (399, 183), (423, 185), (428, 173), (430, 175), (434, 187), (334, 389), (278, 305), (362, 110), (435, 85), (442, 99), (74, 89), (89, 101), (381, 0)],
  [(318, 367), (321, 369), (328, 371), (338, 379), (339, 381), (340, 383), (359, 0)],
  [(62, 85), (67, 87), (71, 89), (75, 99), (76, 101), (77, 103), (78, 105), (79, 107), (80, 109), (81, 111), (367, 0)],
  [(404, 189), (408, 287), (410, 293), (238, 291), (243, 303), (244, 305), (245, 307), (364, 0)],
  [(404, 189), (408, 287), (409, 299), (410, 293), (440, 295), (455, 93), (399, 183), (423, 185), (428, 173), (430, 175), (434, 187), (362, 110), (456, 281), (70, 87), (96, 105), (372, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(400, 273), (424, 263), (431, 217), (432, 373), (446, 221), (224, 265), (226, 269), (228, 275), (229, 277), (230, 279), (426, 75), (405, 69), (393, 70), (34, 67), (46, 79), (47, 81), (48, 83), (420, 0)],
  [(400, 273), (408, 287), (409, 299), (410, 293), (431, 217), (432, 373), (440, 295), (446, 221), (454, 375), (455, 93), (399, 183), (423, 185), (428, 173), (430, 175), (434, 187), (412, 57), (435, 85), (442, 99), (456, 281), (390, 380), (411, 383), (345, 387), (443, 201), (445, 203), (449, 214), (189, 207), (196, 219), (198, 223), (458, 259), (348, 264), (232, 269), (235, 277), (236, 279), (385, 0)],
  [(408, 287), (409, 299), (410, 293), (440, 295), (454, 375), (455, 93), (459, 370), (399, 183), (423, 185), (434, 187), (330, 381), (331, 383), (333, 387), (456, 281), (453, 0)],
  [(319, 371), (322, 379), (448, 0)],
  [(404, 189), (455, 93), (91, 107), (92, 109), (93, 111), (362, 0)],
  [(408, 287), (409, 299), (410, 293), (440, 295), (238, 281), (254, 297), (256, 303), (257, 305), (258, 307), (399, 183), (423, 185), (428, 173), (430, 175), (434, 187), (462, 103), (457, 108), (69, 87), (95, 105), (378, 0)],
  [(408, 287), (409, 299), (410, 293), (432, 373), (440, 295), (463, 291), (399, 183), (423, 185), (428, 173), (430, 175), (434, 187), (456, 281), (462, 103), (411, 383), (461, 369), (460, 378), (329, 371), (341, 381), (425, 0)],
  [(69, 87), (92, 103), (95, 105), (97, 107), (444, 0)],
  [(404, 189), (408, 287), (409, 299), (410, 293), (440, 295), (455, 93), (464, 302), (399, 183), (423, 185), (428, 173), (430, 175), (434, 187), (243, 281), (276, 305), (277, 307), (465, 109), (462, 103), (362, 110), (70, 87), (96, 105), (378, 0)],
  [(408, 287), (409, 299), (410, 293), (414, 21), (417, 27), (432, 373), (440, 295), (13, 11), (20, 23), (21, 25), (399, 183), (423, 185), (434, 187), (456, 281), (394, 382), (411, 0)],
  [(414, 21), (0, 5), (7, 7), (12, 13), (13, 17), (14, 19), (358, 0)],
  [(408, 287), (409, 299), (410, 293), (414, 21), (417, 27), (432, 373), (440, 295), (0, 11), (1, 17), (2, 19), (4, 23), (5, 25), (399, 183), (423, 185), (434, 187), (392, 280), (456, 0)],
  [(408, 287), (409, 299), (410, 293), (414, 21), (417, 27), (432, 373), (440, 295), (322, 369), (329, 371), (341, 381), (342, 383), (399, 183), (423, 185), (434, 187), (467, 17), (469, 5), (456, 281), (416, 19), (468, 11), (415, 12), (16, 23), (17, 25), (392, 0)],
  [(431, 217), (176, 201), (182, 203), (188, 209), (189, 215), (346, 0)],
  [(408, 287), (410, 293), (431, 217), (432, 373), (440, 295), (446, 221), (471, 207), (190, 215), (192, 219), (194, 223), (397, 0)],
  [(431, 217), (179, 201), (185, 203), (192, 209), (196, 215), (346, 0)],
  [(408, 287), (410, 293), (431, 217), (440, 295), (241, 281), (254, 291), (270, 303), (271, 305), (272, 307), (370, 0)],
  [(408, 287), (409, 299), (410, 293), (431, 217), (432, 373), (440, 295), (446, 221), (455, 93), (471, 207), (473, 219), (474, 297), (399, 183), (423, 185), (434, 187), (470, 379), (456, 281), (411, 383), (439, 380), (323, 369), (397, 222), (472, 209), (181, 201), (187, 203), (346, 0)],
  [(302, 337), (304, 339), (306, 341), (308, 343), (312, 351), (313, 353), (314, 355), (373, 0)],
  [(104, 141), (110, 143), (116, 145), (123, 147), (131, 155), (134, 157), (135, 159), (138, 167), (355, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(279, 309), (282, 311), (284, 313), (287, 321), (288, 323), (289, 325), (290, 327), (291, 333), (292, 335), (380, 0)],
  [(477, 163), (478, 317), (100, 141), (106, 143), (112, 145), (119, 155), (120, 157), (121, 159), (122, 161), (124, 167), (466, 106), (388, 66), (402, 78), (38, 0)],
  [(408, 287), (409, 299), (410, 293), (440, 295), (477, 163), (478, 317), (466, 106), (470, 379), (399, 183), (423, 185), (434, 187), (64, 85), (68, 87), (83, 99), (87, 101), (91, 103), (94, 105), (97, 109), (98, 111), (402, 78), (456, 281), (369, 302), (38, 67), (60, 81), (61, 83), (256, 291), (277, 307), (389, 332), (280, 309), (294, 323), (296, 325), (396, 0)],
  [(404, 189), (408, 287), (409, 299), (410, 293), (440, 295), (477, 163), (478, 317), (466, 106), (480, 334), (399, 183), (423, 185), (428, 173), (430, 175), (434, 187), (64, 85), (68, 87), (83, 99), (87, 101), (91, 103), (94, 105), (97, 109), (98, 111), (281, 309), (283, 311), (293, 321), (295, 323), (297, 325), (298, 327), (299, 329), (369, 302), (376, 178), (256, 291), (155, 191), (156, 193), (157, 195), (395, 0)],
  [(478, 317), (285, 333), (286, 335), (389, 0)],
  [(478, 317), (466, 106), (470, 379), (402, 78), (38, 67), (60, 81), (61, 83), (389, 332), (482, 313), (280, 309), (294, 323), (296, 325), (480, 160), (479, 147), (103, 141), (115, 145), (130, 155), (133, 157), (137, 167), (355, 0)],
  [(408, 287), (409, 299), (410, 293), (440, 295), (99, 141), (105, 145), (106, 147), (107, 149), (108, 155), (109, 157), (111, 167), (466, 106), (399, 183), (423, 185), (434, 187), (64, 85), (68, 87), (83, 99), (87, 101), (91, 103), (94, 105), (97, 109), (98, 111), (456, 281), (369, 302), (276, 305), (277, 307), (375, 0)],
  [(408, 287), (409, 299), (410, 293), (440, 295), (102, 141), (114, 145), (121, 147), (127, 149), (129, 155), (132, 157), (136, 167), (466, 106), (399, 183), (423, 185), (434, 187), (64, 85), (68, 87), (83, 99), (87, 101), (91, 103), (94, 105), (97, 109), (98, 111), (456, 281), (369, 302), (276, 305), (277, 307), (375, 0)],
  [(474, 297), (475, 370), (484, 143), (485, 159), (316, 367), (319, 369), (330, 381), (331, 383), (332, 385), (333, 387), (355, 156), (483, 334), (126, 149), (133, 161), (286, 313), (481, 0)],
  [(105, 143), (113, 149), (114, 159), (115, 161), (117, 167), (483, 334), (481, 312), (286, 0)],
  [(103, 141), (115, 145), (122, 147), (130, 155), (137, 167), (486, 0)],
  [(474, 297), (475, 370), (488, 161), (484, 143), (485, 159), (316, 367), (319, 369), (330, 381), (331, 383), (332, 385), (333, 387), (483, 334), (487, 145), (286, 313), (481, 148), (101, 141), (118, 147), (125, 155), (486, 0)],
  [(301, 337), (303, 339), (305, 341), (307, 343), (309, 351), (310, 353), (311, 355), (373, 0)],
  [(404, 189), (408, 287), (409, 299), (410, 293), (440, 295), (476, 359), (478, 317), (466, 106), (490, 345), (399, 183), (423, 185), (428, 173), (430, 175), (434, 187), (64, 85), (68, 87), (83, 99), (87, 101), (91, 103), (94, 105), (97, 109), (98, 111), (383, 178), (369, 302), (155, 191), (256, 291), (395, 0)],
  [(404, 189), (408, 287), (409, 299), (410, 293), (440, 295), (466, 106), (491, 192), (399, 183), (423, 185), (428, 173), (434, 187), (402, 78), (156, 179), (174, 191), (42, 69), (60, 81), (386, 0)],
  [(404, 189), (408, 287), (409, 299), (410, 293), (440, 295), (476, 359), (474, 297), (475, 370), (489, 166), (399, 183), (423, 185), (428, 173), (430, 175), (434, 187), (484, 143), (485, 159), (316, 367), (319, 369), (330, 381), (331, 383), (332, 385), (333, 387), (124, 147), (128, 149), (483, 334), (281, 309), (283, 311), (286, 313), (293, 321), (295, 323), (297, 325), (298, 327), (299, 329), (300, 333), (490, 345), (492, 194), (157, 179), (175, 193), (383, 0)],
  [(404, 189), (476, 359), (157, 179), (175, 193), (383, 0)],
  [(101, 141), (107, 143), (113, 145), (118, 147), (125, 155), (126, 157), (127, 159), (128, 167), (355, 0)],
  [(477, 163), (478, 317), (100, 141), (106, 143), (112, 145), (119, 155), (120, 157), (121, 159), (122, 161), (124, 167), (388, 0)],
  [(408, 287), (409, 299), (410, 293), (432, 373), (440, 295), (470, 379), (484, 143), (485, 159), (399, 183), (423, 185), (434, 187), (456, 281), (390, 370), (411, 383), (316, 367), (332, 385), (333, 387), (483, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(319, 369), (330, 381), (497, 0)],
  [(400, 273), (424, 263), (431, 217), (432, 373), (446, 221), (471, 207), (473, 219), (493, 214), (426, 75), (177, 201), (198, 223), (458, 259), (348, 264), (232, 269), (234, 275), (235, 277), (236, 279), (393, 0)],
  [(408, 287), (409, 299), (410, 293), (440, 295), (466, 106), (470, 379), (399, 183), (423, 185), (428, 173), (430, 175), (434, 187), (402, 78), (412, 57), (456, 281), (38, 67), (42, 69), (46, 71), (60, 81), (61, 83), (411, 383), (495, 149), (496, 147), (499, 370), (316, 367), (319, 369), (330, 381), (332, 385), (333, 387), (498, 334), (482, 313), (281, 309), (283, 311), (293, 321), (295, 323), (297, 325), (298, 327), (299, 329), (300, 333), (490, 345), (492, 194), (494, 0)],
  [(409, 299), (431, 217), (440, 295), (493, 214), (500, 296), (199, 225), (202, 233), (203, 235), (204, 239), (205, 247), (206, 249), (207, 251), (183, 203), (190, 209), (241, 281), (254, 291), (270, 303), (271, 305), (272, 307), (387, 0)],
  [(501, 227), (211, 231), (218, 237), (379, 0)],
  [(501, 227), (502, 245), (200, 231), (201, 237), (347, 0)],
  [(501, 227), (502, 245), (209, 231), (216, 237), (347, 0)],
  [(409, 299), (431, 217), (440, 295), (493, 214), (500, 296), (503, 225), (504, 235), (208, 233), (210, 239), (212, 247), (213, 249), (214, 251), (183, 203), (190, 209), (241, 281), (254, 291), (270, 303), (271, 305), (272, 307), (387, 0)],
  [(409, 299), (431, 217), (440, 295), (493, 214), (500, 296), (501, 227), (502, 245), (503, 225), (504, 235), (505, 231), (183, 203), (190, 209), (241, 281), (254, 291), (270, 303), (271, 305), (272, 307), (347, 236), (215, 233), (217, 239), (219, 247), (220, 249), (221, 251), (387, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 458 then (if i < 418 then hintsAtPart0[i-398]?.getD [] else (if i < 438 then hintsAtPart1[i-418]?.getD [] else hintsAtPart2[i-438]?.getD [])) else (if i < 478 then hintsAtPart3[i-458]?.getD [] else (if i < 498 then hintsAtPart4[i-478]?.getD [] else hintsAtPart5[i-498]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (398+i)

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
theorem allSeedsChunk384 : (List.range' 384 14).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 398) : testSeed i = true := by
  have partition : List.range 398 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 14) := by decide +kernel
  have all : (List.range 398).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384]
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
theorem allRupChunk108 : (List.range' 108 1).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 109) : testRup i = true := by
  have partition : List.range 109 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 1) := by decide +kernel
  have all : (List.range 109).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 398 506 allSeeds
  · intro j lo hi
    have check := allRup (j-398) (by omega)
    have e : 398+(j-398) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29175_aux

theorem PEqualNP.Outside.L_lib_29175 :
    let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [5, 6], [3, 11], [6, 12], [0, 1], [1, 8], [2, 9], [1, 2], [2, 4], [3, 5], [6, 13], [0, 6]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29175_aux.verified M hM
