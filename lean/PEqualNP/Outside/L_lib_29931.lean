import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29931_aux
def base : List (List ℕ) := [[1, 6], [2, 10], [3, 11], [4, 12], [5, 7], [0, 1], [1, 8], [5, 13], [2, 9], [1, 2], [2, 3], [3, 4], [4, 7], [5, 14], [0, 5]]
def n : ℕ := 15
def s : ℕ := 3
def t : ℕ := 7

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
  [5, 19],
  [5, 21],
  [5, 25],
  [5, 27],
  [5, 29],
  [7, 9],
  [7, 11],
  [7, 15],
  [7, 17],
  [7, 19],
  [7, 23],
  [9, 11],
  [9, 15],
  [9, 17],
  [9, 19],
  [9, 21],
  [9, 23],
  [9, 25]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [9, 29],
  [11, 21],
  [11, 25],
  [11, 27],
  [11, 29],
  [15, 21],
  [15, 23],
  [15, 25],
  [17, 21],
  [17, 25],
  [17, 27],
  [17, 29],
  [19, 21],
  [19, 23],
  [19, 25],
  [19, 27],
  [19, 29],
  [21, 23],
  [23, 25],
  [23, 29]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [31, 37],
  [31, 39],
  [31, 41],
  [31, 45],
  [31, 53],
  [31, 57],
  [31, 59],
  [37, 39],
  [37, 41],
  [37, 43],
  [37, 45],
  [37, 47],
  [37, 53],
  [37, 55],
  [37, 57],
  [37, 59],
  [39, 43],
  [39, 45],
  [39, 47],
  [39, 53]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [39, 55],
  [39, 57],
  [39, 59],
  [41, 43],
  [41, 47],
  [41, 55],
  [41, 57],
  [41, 59],
  [43, 45],
  [43, 53],
  [43, 57],
  [43, 59],
  [45, 47],
  [45, 55],
  [45, 59],
  [47, 53],
  [47, 57],
  [47, 59],
  [49, 59],
  [53, 55]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [53, 57],
  [53, 59],
  [55, 57],
  [55, 59],
  [57, 59],
  [61, 63],
  [61, 69],
  [61, 71],
  [61, 81],
  [63, 73],
  [63, 77],
  [63, 79],
  [63, 85],
  [63, 87],
  [63, 89],
  [69, 73],
  [69, 77],
  [69, 79],
  [69, 81],
  [69, 85]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [69, 87],
  [69, 89],
  [71, 73],
  [71, 77],
  [71, 79],
  [71, 81],
  [71, 85],
  [71, 87],
  [71, 89],
  [73, 81],
  [77, 81],
  [79, 81],
  [79, 85],
  [81, 85],
  [81, 87],
  [81, 89],
  [121, 123],
  [121, 125],
  [121, 139],
  [121, 141]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [121, 143],
  [121, 145],
  [121, 147],
  [121, 149],
  [123, 125],
  [123, 133],
  [123, 137],
  [123, 139],
  [123, 143],
  [123, 145],
  [123, 147],
  [123, 149],
  [125, 133],
  [125, 137],
  [125, 139],
  [125, 141],
  [125, 145],
  [125, 147],
  [125, 149],
  [133, 139]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [133, 141],
  [133, 143],
  [133, 145],
  [133, 147],
  [133, 149],
  [137, 139],
  [137, 141],
  [137, 143],
  [137, 145],
  [137, 147],
  [137, 149],
  [139, 141],
  [139, 143],
  [139, 145],
  [139, 147],
  [139, 149],
  [141, 143],
  [141, 145],
  [141, 147],
  [141, 149]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [143, 145],
  [143, 147],
  [143, 149],
  [145, 147],
  [145, 149],
  [147, 149],
  [155, 157],
  [155, 163],
  [155, 165],
  [155, 167],
  [155, 169],
  [155, 171],
  [155, 175],
  [155, 177],
  [155, 179],
  [157, 163],
  [157, 165],
  [157, 167],
  [157, 169],
  [157, 171]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [157, 173],
  [157, 175],
  [157, 177],
  [157, 179],
  [159, 163],
  [159, 165],
  [159, 167],
  [159, 169],
  [159, 175],
  [159, 177],
  [159, 179],
  [163, 165],
  [163, 169],
  [163, 171],
  [163, 173],
  [163, 175],
  [163, 177],
  [163, 179],
  [165, 167],
  [165, 169]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [165, 171],
  [165, 173],
  [165, 177],
  [165, 179],
  [167, 171],
  [167, 173],
  [167, 175],
  [167, 177],
  [167, 179],
  [169, 171],
  [169, 173],
  [169, 175],
  [169, 177],
  [169, 179],
  [171, 173],
  [171, 175],
  [171, 177],
  [171, 179],
  [173, 175],
  [173, 177]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [173, 179],
  [175, 177],
  [175, 179],
  [177, 179],
  [185, 187],
  [185, 189],
  [185, 191],
  [185, 195],
  [185, 199],
  [185, 201],
  [185, 205],
  [185, 207],
  [185, 209],
  [187, 189],
  [187, 191],
  [187, 195],
  [187, 199],
  [187, 203],
  [187, 205],
  [187, 207]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [187, 209],
  [189, 199],
  [189, 201],
  [189, 203],
  [189, 205],
  [189, 207],
  [189, 209],
  [191, 199],
  [191, 201],
  [191, 203],
  [191, 205],
  [191, 207],
  [191, 209],
  [195, 201],
  [199, 201],
  [199, 203],
  [199, 205],
  [199, 207],
  [199, 209],
  [201, 203]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [201, 205],
  [201, 207],
  [201, 209],
  [203, 205],
  [203, 207],
  [203, 209],
  [271, 277],
  [271, 279],
  [271, 281],
  [271, 291],
  [271, 293],
  [277, 279],
  [277, 281],
  [277, 285],
  [277, 293],
  [277, 297],
  [277, 299],
  [279, 281],
  [279, 283],
  [279, 285]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [279, 291],
  [279, 293],
  [279, 295],
  [279, 297],
  [279, 299],
  [281, 283],
  [281, 285],
  [281, 287],
  [281, 291],
  [281, 293],
  [281, 295],
  [281, 297],
  [281, 299],
  [283, 293],
  [285, 291],
  [285, 293],
  [291, 293],
  [291, 297],
  [291, 299],
  [293, 297]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [293, 299],
  [301, 309],
  [301, 311],
  [301, 323],
  [301, 325],
  [309, 313],
  [309, 317],
  [309, 325],
  [309, 327],
  [309, 329],
  [311, 313],
  [311, 317],
  [311, 325],
  [311, 327],
  [311, 329],
  [313, 323],
  [313, 325],
  [317, 323],
  [317, 325],
  [319, 323]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [319, 325],
  [323, 325],
  [323, 327],
  [323, 329],
  [325, 327],
  [325, 329],
  [331, 333],
  [331, 341],
  [331, 351],
  [333, 341],
  [333, 343],
  [333, 347],
  [333, 349],
  [333, 351],
  [333, 355],
  [333, 357],
  [333, 359],
  [341, 343],
  [341, 347],
  [341, 349]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [341, 351],
  [341, 355],
  [341, 357],
  [341, 359],
  [343, 351],
  [347, 351],
  [349, 351],
  [349, 355],
  [351, 355],
  [351, 357],
  [351, 359],
  [361, 363],
  [361, 365],
  [361, 371],
  [361, 373],
  [361, 377],
  [361, 379],
  [361, 381],
  [361, 383],
  [361, 387]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [361, 389],
  [363, 365],
  [363, 373],
  [363, 377],
  [363, 383],
  [363, 387],
  [363, 389],
  [365, 371],
  [365, 373],
  [365, 377],
  [365, 379],
  [365, 381],
  [365, 383],
  [365, 387],
  [365, 389],
  [371, 373],
  [371, 377],
  [371, 383],
  [371, 387],
  [371, 389]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [373, 379],
  [373, 381],
  [373, 383],
  [373, 387],
  [373, 389],
  [377, 379],
  [377, 381],
  [377, 383],
  [377, 387],
  [377, 389],
  [379, 383],
  [379, 387],
  [379, 389],
  [381, 383],
  [381, 387],
  [381, 389],
  [383, 387],
  [383, 389],
  [387, 389],
  [391, 405]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [393, 405],
  [395, 405],
  [397, 405],
  [399, 405],
  [403, 405],
  [405, 407],
  [405, 409],
  [405, 411],
  [405, 413],
  [423, 429],
  [423, 435],
  [425, 429],
  [425, 433],
  [425, 435],
  [425, 437],
  [425, 439],
  [425, 447],
  [427, 435],
  [429, 433],
  [429, 435]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [429, 437],
  [429, 439],
  [429, 441],
  [429, 443],
  [433, 435],
  [433, 437],
  [433, 439],
  [433, 443],
  [433, 447],
  [435, 437],
  [435, 439],
  [435, 441],
  [435, 443],
  [437, 439],
  [437, 443],
  [437, 447],
  [439, 443],
  [62, 68, 70, 78, 80, 84],
  [184, 186, 188, 190, 198, 200, 202, 204],
  [278, 280, 284, 292, 296, 298, 362, 364, 370, 382, 386, 388]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [156, 162, 170, 174, 364, 370, 376, 378, 382, 386, 388],
  [164, 170, 174, 176, 178, 308, 310, 312, 316, 318, 322],
  [154, 162, 164, 166, 168, 172, 176, 178, 340, 350, 354],
  [4, 6, 8, 10, 16, 18, 20, 22],
  [312, 316, 318, 324, 360, 362, 370, 380, 382, 386, 388],
  [122, 138, 140, 144, 146, 300, 308, 312, 316, 322, 328],
  [120, 122, 124, 132, 136, 138, 142, 144, 146, 148, 350],
  [30, 42, 44, 46, 52, 54, 56, 58, 332, 340, 348],
  [36, 38, 52, 120, 122, 132, 136, 138, 144, 146, 148],
  [36, 38, 40, 52, 162, 164, 166, 168, 174, 176, 178],
  [144, 146, 148, 154, 156, 158, 162, 166, 168, 170, 172],
  [144, 146, 154, 156, 158, 162, 166, 168, 170, 172, 178],
  [36, 46, 52, 54, 360, 362, 370, 372, 378, 386, 388],
  [276, 280, 290, 294, 360, 372, 376, 378, 382, 386, 388],
  [360, 364, 372, 376, 382, 386, 388],
  [62, 68, 70, 78, 80],
  [322, 324, 360, 362, 370, 372, 376, 378, 380, 386, 388],
  [162, 164, 166, 168, 170, 174, 176, 178, 308, 310, 322],
  [38, 40, 44, 52, 56, 58, 156, 162, 166, 168, 174, 364, 370, 380, 382, 386, 388],
  [276, 278, 280, 290, 292]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [156, 162, 168, 170, 174, 176, 178, 364, 370, 376, 382],
  [184, 186, 188, 190, 198, 200, 202],
  [332, 340, 348, 350],
  [332, 340, 350, 354],
  [156, 162, 170, 174, 176, 178, 364, 370, 376, 378, 382],
  [300, 312, 316, 324, 362, 370, 378, 380, 382, 386, 388],
  [154, 156, 158, 162, 166, 168, 170, 172, 174, 176, 178],
  [122, 138, 140, 144, 300, 308, 312, 316, 322, 326, 328],
  [154, 162, 164, 166, 168, 170, 172, 176, 178, 340, 354],
  [120, 132, 136, 138, 146, 148, 276, 278, 290, 292, 294],
  [120, 122, 124, 132, 136, 138, 140, 142, 146, 148, 354],
  [184, 188, 190, 194, 198, 202, 362, 364, 370, 376, 378, 382],
  [278, 280, 284, 292, 362, 364, 370, 382],
  [300, 312, 316, 324, 326, 328, 362, 370, 378, 380, 382],
  [120, 122, 132, 136, 138, 140, 146, 148, 308, 322, 324],
  [30, 36, 42, 46, 48, 54, 362, 370, 382, 386, 388],
  [60, 72, 76, 78, 84, 278, 280, 284, 290, 296, 298, 362, 364, 370, 380, 386, 388],
  [84, 360, 362, 364, 370, 372, 376, 378, 380, 386, 388],
  [68, 70, 76, 78, 84, 154, 162, 164, 170, 176, 178, 270, 282, 284, 290, 296, 298],
  [154, 158, 164, 172, 176, 178, 270, 278, 284, 292, 296, 298, 360, 362, 364, 382, 386, 388]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [62, 68, 70, 80, 84],
  [156, 168, 170, 174, 178, 364, 370, 372, 376, 382, 386],
  [154, 164, 172, 176, 178, 270, 284, 292, 296, 298, 340, 342, 346, 348, 350, 354],
  [154, 164, 170, 172, 176, 178, 270, 284, 290, 292, 296, 298, 340, 342, 346, 348, 354],
  [144, 154, 156, 158, 162, 166, 168, 170, 172, 176, 178],
  [124, 132, 136, 142, 156, 158, 168, 170, 174, 176, 178, 330, 332, 348, 350, 354, 356, 358],
  [120, 124, 132, 136, 142, 146, 148, 332, 348, 350, 354],
  [30, 36, 38, 42, 46, 48, 52, 54, 122, 146, 148],
  [30, 36, 42, 46, 54, 58, 362, 370, 378, 382, 386],
  [122, 124, 142, 280, 284, 292, 330, 342, 346, 348, 350, 354, 356, 358],
  [300, 312, 316, 324, 328, 362, 370, 378, 380, 382, 386],
  [30, 36, 42, 46, 54, 56, 58, 362, 370, 378, 382],
  [156, 170, 174, 176, 178, 364, 370, 372, 376, 378, 382],
  [422, 424, 426, 428, 432, 436, 438, 440, 442],
  [38, 40, 44, 52, 156, 162, 166, 168, 174, 176, 178, 364, 370, 380, 382],
  [4, 10, 14, 16, 18, 20, 22, 122, 124, 132, 136, 138, 140, 142, 330, 354, 356, 358],
  [360, 364, 370, 372, 376, 382, 424, 428, 432, 434, 436, 442],
  [184, 186, 198, 200, 202, 204, 208, 360, 370, 372, 386, 428, 432, 434, 446],
  [390, 392, 394, 396, 398, 402, 406, 408, 410, 412],
  [60, 72, 76, 78, 84, 88, 278, 280, 284, 290, 296, 362, 364, 370, 380, 386]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [6, 16, 18, 20, 24, 28, 360, 364, 370, 382, 386, 424, 428, 434, 442, 446],
  [6, 20, 24, 28, 360, 364, 370, 376, 378, 382, 386, 424, 428, 434, 436, 438, 442, 446],
  [4, 8, 10, 14, 16, 18, 60, 80, 84, 86, 88, 362, 364, 370, 372, 376, 378],
  [4, 10, 14, 16, 18, 20, 60, 68, 84, 86, 88, 122, 124, 132, 136, 138, 140],
  [4, 8, 10, 14, 16, 18, 22, 362, 364, 370, 372, 376, 378, 382],
  [148, 154, 156, 158, 162, 166, 168, 170, 172, 174, 176, 404],
  [60, 68, 72, 76, 78, 84, 86, 88, 122, 124, 140, 280, 284, 290],
  [60, 72, 76, 78, 80, 84, 86, 88, 278, 280, 284, 362, 364, 370],
  [122, 124, 140, 142, 146, 280, 284, 290, 292, 296, 330, 342, 346, 348, 354, 358],
  [122, 124, 140, 142, 280, 284, 290, 292, 330, 342, 346, 348, 354, 356, 358],
  [276, 290, 292, 294, 298, 360, 370, 372, 376, 378, 386, 428, 432, 434, 436, 438, 446],
  [276, 290, 292, 294, 296, 298, 360, 370, 372, 376, 378, 428, 432, 434, 436, 438],
  [186, 198, 200, 204, 208, 360, 364, 370, 372, 382, 386, 424, 428, 432, 434, 442, 446],
  [6, 20, 24, 26, 28, 360, 364, 370, 376, 378, 382, 424, 428, 434, 436, 438, 442],
  [186, 198, 200, 204, 206, 208, 360, 364, 370, 372, 382, 424, 428, 432, 434, 442],
  [120, 132, 138, 146, 184, 186, 188, 200, 202, 204, 208, 276, 278, 286, 290, 292, 294, 298, 432, 434, 438, 446],
  [4, 6, 8, 16, 20, 22, 24, 26, 28, 120, 138, 276, 278, 282, 286, 290, 292, 294, 296, 298, 434, 438],
  [120, 132, 138, 184, 186, 188, 200, 202, 204, 206, 208, 276, 278, 286, 290, 292, 294, 296, 298, 432, 434, 438],
  [120, 122, 124, 132, 136, 138, 140, 142, 354, 356, 358, 422, 424, 432, 434, 436, 438, 440, 442],
  [171, 340, 350, 354]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [163, 168, 170, 178, 364, 370, 372, 376, 382, 386],
  [157, 168, 154, 164, 162, 176, 178, 340, 350, 354],
  [163, 170, 168, 364, 370, 372, 376, 382, 386],
  [323, 362, 370, 378, 380, 382, 386, 388],
  [325, 164, 168, 170, 162, 176, 178, 174, 166],
  [309, 324, 362, 370, 378, 380, 382, 386, 388],
  [174, 178, 370, 378, 380, 382, 386, 388, 168, 170, 162, 362, 364, 376],
  [355],
  [145],
  [175],
  [376, 388, 378, 382, 386, 370, 324, 170, 162, 156],
  [311, 362, 324, 370, 378, 380, 382, 386, 388],
  [165, 156, 162, 166, 168, 170, 176, 178],
  [388, 378, 170, 162, 176, 178, 166, 324, 370, 168, 382, 386, 156],
  [378, 156, 162, 178, 176, 370, 170, 382, 166, 324, 168, 386],
  [379],
  [361, 370, 382, 386, 376, 168, 170, 162, 388, 364, 178],
  [370, 364, 382, 386, 376, 168, 170, 162, 388, 178],
  [364, 168, 388, 382, 386, 376, 170, 162, 178],
  [157, 388, 382, 386, 376, 170, 162]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [176, 178, 156, 168, 170, 162, 308, 312, 310, 316, 318, 322],
  [147, 300, 308, 312, 316, 322, 326, 328],
  [178, 168, 146, 162, 156, 170, 308, 312, 310, 316, 318, 322],
  [149, 328, 300, 308, 312, 316, 322],
  [168, 146, 156, 148, 162, 170, 308, 312, 310, 316, 318, 322],
  [365, 388, 162, 170, 382, 386, 376],
  [388, 162, 382, 386, 170, 376],
  [169, 370, 376, 382, 364],
  [277, 362, 382, 364, 370],
  [436, 428, 376, 360, 382, 372, 370, 434, 424, 432, 364, 276, 290, 298, 296, 294, 292],
  [23, 18, 16, 24, 20, 360, 364, 370, 382, 386, 424, 428, 434, 442, 446],
  [5, 16, 20, 24, 360, 364, 370, 382, 386, 424, 428, 434, 442, 446],
  [201, 362, 364, 370, 376, 382],
  [203, 198, 200, 360, 364, 370, 372, 382, 386, 424, 428, 432, 434, 442, 446],
  [187, 362, 376, 382, 364, 370],
  [17, 24, 438, 360, 364, 370, 376, 382, 386, 424, 428, 434, 436, 442, 446],
  [25, 4, 22, 18, 362, 364, 370, 372, 376, 382, 386],
  [10, 8, 4, 16, 18, 22, 362, 364, 370, 372, 376, 382],
  [11, 16, 24, 18, 360, 364, 370, 382, 386, 424, 428, 434, 442, 446],
  [16, 4, 360, 364, 370, 382, 386, 424, 428, 434, 442, 446, 18, 22, 362, 372, 376]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [191, 432, 200, 198, 202, 186, 360, 370, 372, 386, 428, 434, 446],
  [189, 432, 200, 186, 198, 364, 370, 372, 382, 386, 424, 428, 360, 434, 442, 446],
  [432, 194, 198, 364, 370, 372, 382, 386, 424, 428, 434, 442, 446, 202, 360, 362, 376],
  [17, 436, 360, 364, 370, 376, 382, 386, 424, 428, 434, 438, 442, 446],
  [20, 24, 364, 370, 382, 386, 424, 428, 434, 442, 446, 18, 16, 362, 372, 376, 360],
  [25, 362, 386, 364, 370, 372, 376, 382],
  [198, 190, 188, 432, 364, 370, 372, 382, 386, 424, 428, 434, 442, 446, 360, 362, 376],
  [308, 322, 138, 122, 140, 146, 176, 178, 170, 162, 168, 164, 166],
  [309, 380, 362, 386, 370, 382],
  [341, 356, 122, 124, 284, 292, 280, 330, 350, 142, 358],
  [356, 358, 122, 124, 284, 292, 280, 330, 350, 142],
  [357],
  [285],
  [377, 324, 312, 316, 318],
  [163, 270, 340, 292, 296, 298, 350],
  [376, 164, 162, 178, 176, 350, 340, 370, 382, 386],
  [154, 168, 176, 164, 178, 370, 382, 386, 340, 350, 270, 292, 296, 298],
  [168, 164, 176, 178, 370, 382, 386, 340, 350, 270, 292, 296, 298],
  [164, 176, 270, 178, 340, 292, 296, 298, 350, 370, 382, 386],
  [147, 358, 292, 280, 330, 350]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [177, 146],
  [271],
  [297],
  [299],
  [85],
  [371],
  [364, 376, 388, 382, 386, 292, 278, 280],
  [123, 348, 350, 332],
  [376, 278, 140, 122, 388, 386, 382, 292, 138, 280],
  [278, 388, 292, 280, 140, 122, 382, 386, 138],
  [322, 308, 140, 122, 138, 132, 136, 146, 148, 120],
  [381, 276, 294, 280, 290],
  [363, 276, 294, 280, 290],
  [388, 140, 122, 138, 132, 136, 146, 148, 120, 382, 386, 280, 292],
  [143, 280, 386, 292, 382],
  [280, 122, 386, 382, 292, 346, 342, 330, 348, 350, 358],
  [381],
  [382, 386, 376, 324, 316, 328, 312, 300],
  [386, 376, 324, 316, 328, 312, 300],
  [323]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [21, 382, 376, 372, 362, 364],
  [59, 148, 146, 122],
  [47, 148, 120, 122, 132, 136, 138, 146],
  [39, 348, 340, 332],
  [52, 332, 340, 348, 148, 120, 122, 132, 136, 138, 146],
  [53, 362, 382],
  [405],
  [363],
  [69, 10, 18, 8, 16, 4, 14, 364, 372, 376],
  [61],
  [10, 88, 4, 18, 16, 68, 86, 122, 124, 132, 136, 138, 140, 8, 364, 372, 376, 382],
  [87],
  [89],
  [122, 138, 146, 52, 312, 328, 308, 316, 300],
  [54, 46, 332, 52, 340, 386, 388, 360, 372],
  [170, 178, 365],
  [178, 36, 40, 38, 365],
  [179, 148],
  [41, 386, 382],
  [36, 365]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [351, 46, 52, 54, 386, 388, 360, 372],
  [365],
  [143, 308],
  [332, 350, 308, 136, 132, 148, 138, 170, 178, 168, 176, 156, 158],
  [69, 280, 278],
  [76, 78, 176, 178, 162, 164, 154, 170, 282, 290, 278, 280, 386, 388],
  [77],
  [165],
  [383],
  [166, 156, 386, 388, 176, 162, 168, 170, 178],
  [278, 78, 158, 388, 178, 176, 172, 360, 154, 386, 80, 72],
  [80, 70, 178, 176, 154, 162, 68, 170, 158, 388, 172, 386],
  [279, 70, 178, 176, 154, 162, 68, 170, 78],
  [70, 68, 388, 158, 178, 176, 172, 154, 162, 386, 170],
  [140, 136, 308, 122, 138, 132, 68, 290, 72, 78, 280],
  [136, 132, 122, 138, 308, 68, 290, 72, 78, 280],
  [137, 68, 290, 72, 78, 280],
  [125, 280, 308, 68, 290, 72, 78],
  [122, 68, 308, 290, 72, 78, 280],
  [351, 292, 178, 176, 172, 170, 154, 290]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [68, 156, 168, 170, 178, 176, 386, 388, 162],
  [156, 168, 176, 178, 170, 388, 386, 162],
  [168, 388, 386, 170, 178, 176, 162],
  [278, 290, 178, 176, 162, 386, 170, 388],
  [290, 122, 386, 176, 178, 170, 162, 388],
  [291, 158, 386, 388, 178, 176, 172, 360, 154],
  [388, 162, 176, 178, 170, 386],
  [162, 176, 170, 178, 386],
  [389, 163, 170],
  [279, 176, 386, 178, 170],
  [79],
  [73],
  [361, 163],
  [163, 278, 386],
  [38, 162, 176, 178, 40, 168, 166, 156],
  [39, 386],
  [162, 176, 178, 386],
  [176, 178, 386],
  [57, 386],
  [389, 178, 170]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [45, 386],
  [179, 58, 388, 386],
  [58, 388, 386],
  [388, 386],
  [178, 386],
  [435],
  [290, 278, 425, 386],
  [278, 425, 386],
  [425, 386],
  [359],
  [350, 292, 124, 142, 122, 280],
  [279, 142, 122, 124, 140, 146],
  [439, 292, 372, 360, 376, 290, 294],
  [16, 446, 386, 292, 442, 428],
  [191, 432, 386, 428, 446],
  [198, 432, 386, 428, 442, 446],
  [432, 428, 386, 292],
  [428, 292, 386],
  [292, 386],
  [386]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [309],
  [341, 123],
  [350, 178, 340, 176],
  [41],
  [156, 176, 38, 178],
  [176, 340, 178, 38],
  [280, 278, 290, 122],
  [429, 120, 122, 140, 136, 138, 124, 132],
  [291],
  [124, 140, 280, 122],
  [140, 122, 280],
  [122, 280],
  [123],
  [199, 432, 132, 120, 138],
  [205],
  [17, 436, 428, 424, 442],
  [5, 436, 428, 424, 442],
  [331],
  [125],
  [141]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [9, 136, 132, 138],
  [436, 26, 24, 28, 428, 6],
  [207],
  [209],
  [10, 18, 4, 16, 132, 136, 138],
  [11, 436, 428],
  [19, 436, 428],
  [437, 198],
  [428, 132, 136, 138, 436],
  [157, 146, 138],
  [121],
  [132, 136, 138],
  [148, 156, 146],
  [149],
  [146, 138],
  [138],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 360 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 260 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])) else (if i < 300 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []) else (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []))))) else (if i < 540 then (if i < 440 then (if i < 400 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])))) else (if i < 620 then (if i < 580 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD []) else (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD [])) else (if i < 660 then (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD []) else (if i < 680 then rowsAtPart33[i-660]?.getD [] else (if i < 700 then rowsAtPart34[i-680]?.getD [] else rowsAtPart35[i-700]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 4),
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 2, 14),
  (1, 0, 3, 4),
  (1, 0, 3, 5),
  (1, 0, 3, 7),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 11),
  (1, 0, 4, 5),
  (1, 0, 4, 7),
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 4, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 4, 14),
  (1, 0, 5, 10),
  (1, 0, 5, 12),
  (1, 0, 5, 13),
  (1, 0, 5, 14),
  (1, 0, 7, 10),
  (1, 0, 7, 11),
  (1, 0, 7, 12),
  (1, 0, 8, 10),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 8, 14),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 9, 13),
  (1, 0, 9, 14),
  (1, 0, 10, 11),
  (1, 0, 11, 12),
  (1, 0, 11, 14)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 0, 3),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 7),
  (1, 1, 0, 11),
  (1, 1, 0, 13),
  (1, 1, 0, 14),
  (1, 1, 3, 4),
  (1, 1, 3, 5),
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 11),
  (1, 1, 3, 12),
  (1, 1, 3, 13),
  (1, 1, 3, 14),
  (1, 1, 4, 6),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 11)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 4, 12),
  (1, 1, 4, 13),
  (1, 1, 4, 14),
  (1, 1, 5, 6),
  (1, 1, 5, 8),
  (1, 1, 5, 12),
  (1, 1, 5, 13),
  (1, 1, 5, 14),
  (1, 1, 6, 7),
  (1, 1, 6, 11),
  (1, 1, 6, 13),
  (1, 1, 6, 14),
  (1, 1, 7, 8),
  (1, 1, 7, 12),
  (1, 1, 7, 14),
  (1, 1, 8, 11),
  (1, 1, 8, 13),
  (1, 1, 8, 14),
  (1, 1, 9, 14),
  (1, 1, 11, 12)
]

def keysAtPart4 : Array (Key) := #[
  (1, 1, 11, 13),
  (1, 1, 11, 14),
  (1, 1, 12, 13),
  (1, 1, 12, 14),
  (1, 1, 13, 14),
  (1, 2, 0, 1),
  (1, 2, 0, 4),
  (1, 2, 0, 5),
  (1, 2, 0, 10),
  (1, 2, 1, 6),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 4, 6),
  (1, 2, 4, 8),
  (1, 2, 4, 9),
  (1, 2, 4, 10),
  (1, 2, 4, 12)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 4, 13),
  (1, 2, 4, 14),
  (1, 2, 5, 6),
  (1, 2, 5, 8),
  (1, 2, 5, 9),
  (1, 2, 5, 10),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 6, 10),
  (1, 2, 8, 10),
  (1, 2, 9, 10),
  (1, 2, 9, 12),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 10, 14),
  (1, 4, 0, 1),
  (1, 4, 0, 2),
  (1, 4, 0, 9),
  (1, 4, 0, 10)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 0, 11),
  (1, 4, 0, 12),
  (1, 4, 0, 13),
  (1, 4, 0, 14),
  (1, 4, 1, 2),
  (1, 4, 1, 6),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 1, 14),
  (1, 4, 2, 6),
  (1, 4, 2, 8),
  (1, 4, 2, 9),
  (1, 4, 2, 10),
  (1, 4, 2, 12),
  (1, 4, 2, 13),
  (1, 4, 2, 14),
  (1, 4, 6, 9)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 6, 10),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 6, 14),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 13),
  (1, 4, 8, 14),
  (1, 4, 9, 10),
  (1, 4, 9, 11),
  (1, 4, 9, 12),
  (1, 4, 9, 13),
  (1, 4, 9, 14),
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 10, 13),
  (1, 4, 10, 14)
]

def keysAtPart8 : Array (Key) := #[
  (1, 4, 11, 12),
  (1, 4, 11, 13),
  (1, 4, 11, 14),
  (1, 4, 12, 13),
  (1, 4, 12, 14),
  (1, 4, 13, 14),
  (1, 5, 2, 3),
  (1, 5, 2, 6),
  (1, 5, 2, 7),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 2, 14),
  (1, 5, 3, 6),
  (1, 5, 3, 7),
  (1, 5, 3, 8),
  (1, 5, 3, 9),
  (1, 5, 3, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 3, 11),
  (1, 5, 3, 12),
  (1, 5, 3, 13),
  (1, 5, 3, 14),
  (1, 5, 4, 6),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 6, 7),
  (1, 5, 6, 9),
  (1, 5, 6, 10),
  (1, 5, 6, 11),
  (1, 5, 6, 12),
  (1, 5, 6, 13),
  (1, 5, 6, 14),
  (1, 5, 7, 8),
  (1, 5, 7, 9)
]

def keysAtPart10 : Array (Key) := #[
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 7, 13),
  (1, 5, 7, 14),
  (1, 5, 8, 10),
  (1, 5, 8, 11),
  (1, 5, 8, 12),
  (1, 5, 8, 13),
  (1, 5, 8, 14),
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 10, 11),
  (1, 5, 10, 12),
  (1, 5, 10, 13),
  (1, 5, 10, 14),
  (1, 5, 11, 12),
  (1, 5, 11, 13)
]

def keysAtPart11 : Array (Key) := #[
  (1, 5, 11, 14),
  (1, 5, 12, 13),
  (1, 5, 12, 14),
  (1, 5, 13, 14),
  (1, 6, 2, 3),
  (1, 6, 2, 4),
  (1, 6, 2, 5),
  (1, 6, 2, 7),
  (1, 6, 2, 9),
  (1, 6, 2, 10),
  (1, 6, 2, 12),
  (1, 6, 2, 13),
  (1, 6, 2, 14),
  (1, 6, 3, 4),
  (1, 6, 3, 5),
  (1, 6, 3, 7),
  (1, 6, 3, 9),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 13)
]

def keysAtPart12 : Array (Key) := #[
  (1, 6, 3, 14),
  (1, 6, 4, 9),
  (1, 6, 4, 10),
  (1, 6, 4, 11),
  (1, 6, 4, 12),
  (1, 6, 4, 13),
  (1, 6, 4, 14),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 7, 10),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 12),
  (1, 6, 9, 13),
  (1, 6, 9, 14),
  (1, 6, 10, 11)
]

def keysAtPart13 : Array (Key) := #[
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 10, 14),
  (1, 6, 11, 12),
  (1, 6, 11, 13),
  (1, 6, 11, 14),
  (1, 9, 0, 3),
  (1, 9, 0, 4),
  (1, 9, 0, 5),
  (1, 9, 0, 10),
  (1, 9, 0, 11),
  (1, 9, 3, 4),
  (1, 9, 3, 5),
  (1, 9, 3, 7),
  (1, 9, 3, 11),
  (1, 9, 3, 13),
  (1, 9, 3, 14),
  (1, 9, 4, 5),
  (1, 9, 4, 6),
  (1, 9, 4, 7)
]

def keysAtPart14 : Array (Key) := #[
  (1, 9, 4, 10),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 5, 6),
  (1, 9, 5, 7),
  (1, 9, 5, 8),
  (1, 9, 5, 10),
  (1, 9, 5, 11),
  (1, 9, 5, 12),
  (1, 9, 5, 13),
  (1, 9, 5, 14),
  (1, 9, 6, 11),
  (1, 9, 7, 10),
  (1, 9, 7, 11),
  (1, 9, 10, 11),
  (1, 9, 10, 13),
  (1, 9, 10, 14),
  (1, 9, 11, 13)
]

def keysAtPart15 : Array (Key) := #[
  (1, 9, 11, 14),
  (1, 10, 0, 4),
  (1, 10, 0, 5),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 4, 6),
  (1, 10, 4, 8),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 4, 14),
  (1, 10, 5, 6),
  (1, 10, 5, 8),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 6, 11),
  (1, 10, 6, 12),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 9, 11)
]

def keysAtPart16 : Array (Key) := #[
  (1, 10, 9, 12),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 11, 14),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 11, 0, 1),
  (1, 11, 0, 5),
  (1, 11, 0, 10),
  (1, 11, 1, 5),
  (1, 11, 1, 6),
  (1, 11, 1, 8),
  (1, 11, 1, 9),
  (1, 11, 1, 10),
  (1, 11, 1, 12),
  (1, 11, 1, 13),
  (1, 11, 1, 14),
  (1, 11, 5, 6),
  (1, 11, 5, 8),
  (1, 11, 5, 9)
]

def keysAtPart17 : Array (Key) := #[
  (1, 11, 5, 10),
  (1, 11, 5, 12),
  (1, 11, 5, 13),
  (1, 11, 5, 14),
  (1, 11, 6, 10),
  (1, 11, 8, 10),
  (1, 11, 9, 10),
  (1, 11, 9, 12),
  (1, 11, 10, 12),
  (1, 11, 10, 13),
  (1, 11, 10, 14),
  (1, 12, 0, 1),
  (1, 12, 0, 2),
  (1, 12, 0, 5),
  (1, 12, 0, 6),
  (1, 12, 0, 8),
  (1, 12, 0, 9),
  (1, 12, 0, 10),
  (1, 12, 0, 11),
  (1, 12, 0, 13)
]

def keysAtPart18 : Array (Key) := #[
  (1, 12, 0, 14),
  (1, 12, 1, 2),
  (1, 12, 1, 6),
  (1, 12, 1, 8),
  (1, 12, 1, 11),
  (1, 12, 1, 13),
  (1, 12, 1, 14),
  (1, 12, 2, 5),
  (1, 12, 2, 6),
  (1, 12, 2, 8),
  (1, 12, 2, 9),
  (1, 12, 2, 10),
  (1, 12, 2, 11),
  (1, 12, 2, 13),
  (1, 12, 2, 14),
  (1, 12, 5, 6),
  (1, 12, 5, 8),
  (1, 12, 5, 11),
  (1, 12, 5, 13),
  (1, 12, 5, 14)
]

def keysAtPart19 : Array (Key) := #[
  (1, 12, 6, 9),
  (1, 12, 6, 10),
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 8, 9),
  (1, 12, 8, 10),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 9, 11),
  (1, 12, 9, 13),
  (1, 12, 9, 14),
  (1, 12, 10, 11),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 11, 13),
  (1, 12, 11, 14),
  (1, 12, 13, 14),
  (1, 13, 0, 7)
]

def keysAtPart20 : Array (Key) := #[
  (1, 13, 1, 7),
  (1, 13, 2, 7),
  (1, 13, 3, 7),
  (1, 13, 4, 7),
  (1, 13, 6, 7),
  (1, 13, 7, 8),
  (1, 13, 7, 9),
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 14, 1, 4),
  (1, 14, 1, 7),
  (1, 14, 2, 4),
  (1, 14, 2, 6),
  (1, 14, 2, 7),
  (1, 14, 2, 8),
  (1, 14, 2, 9),
  (1, 14, 2, 13),
  (1, 14, 3, 7),
  (1, 14, 4, 6),
  (1, 14, 4, 7)
]

def keysAtPart21 : Array (Key) := #[
  (1, 14, 4, 8),
  (1, 14, 4, 9),
  (1, 14, 4, 10),
  (1, 14, 4, 11),
  (1, 14, 6, 7),
  (1, 14, 6, 8),
  (1, 14, 6, 9),
  (1, 14, 6, 11),
  (1, 14, 6, 13),
  (1, 14, 7, 8),
  (1, 14, 7, 9),
  (1, 14, 7, 10),
  (1, 14, 7, 11),
  (1, 14, 8, 9),
  (1, 14, 8, 11),
  (1, 14, 8, 13),
  (1, 14, 9, 11),
  (2, 7738, 0, 0),
  (2, 7998, 0, 0),
  (2, 5961, 0, 0)
]

def keysAtPart22 : Array (Key) := #[
  (2, 5195, 0, 0),
  (2, 2940, 0, 0),
  (2, 5176, 0, 0),
  (2, 3966, 0, 0),
  (2, 4940, 0, 0),
  (2, 18781, 0, 0),
  (2, 1048, 0, 0),
  (2, 570, 0, 0),
  (2, 3100, 0, 0),
  (2, 3132, 0, 0),
  (2, 3935, 0, 0),
  (2, 20319, 0, 0),
  (2, 7436, 0, 0),
  (2, 5166, 0, 0),
  (2, 5674, 0, 0),
  (2, 3642, 0, 0),
  (2, 6156, 0, 0),
  (2, 2108, 0, 0),
  (2, 4939, 0, 0),
  (2, 3134, 0, 0)
]

def keysAtPart23 : Array (Key) := #[
  (2, 30283, 0, 0),
  (2, 3902, 0, 0),
  (2, 1594, 0, 0),
  (2, 5178, 0, 0),
  (2, 29771, 0, 0),
  (2, 4429, 0, 0),
  (2, 32607, 0, 0),
  (2, 26973, 0, 0),
  (2, 4152, 0, 0),
  (2, 7198, 0, 0),
  (2, 4120, 0, 0),
  (2, 29769, 0, 0),
  (2, 30537, 0, 0),
  (2, 29005, 0, 0),
  (2, 6172, 0, 0),
  (2, 5965, 0, 0),
  (2, 6985, 0, 0),
  (2, 6152, 0, 0),
  (2, 6968, 0, 0),
  (2, 5992, 0, 0)
]

def keysAtPart24 : Array (Key) := #[
  (2, 7226, 0, 0),
  (2, 22027, 0, 0),
  (2, 6008, 0, 0),
  (2, 4984, 0, 0),
  (2, 28511, 0, 0),
  (2, 30235, 0, 0),
  (2, 5658, 0, 0),
  (2, 8029, 0, 0),
  (2, 21837, 0, 0),
  (2, 30553, 0, 0),
  (2, 20813, 0, 0),
  (2, 30029, 0, 0),
  (2, 29707, 0, 0),
  (2, 3967, 0, 0),
  (2, 29515, 0, 0),
  (2, 28697, 0, 0),
  (2, 30218, 0, 0),
  (2, 24334, 0, 0),
  (2, 20351, 0, 0),
  (2, 23369, 0, 0)
]

def keysAtPart25 : Array (Key) := #[
  (2, 22346, 0, 0),
  (2, 21578, 0, 0),
  (2, 31753, 0, 0),
  (2, 30745, 0, 0),
  (2, 29705, 0, 0),
  (2, 16223, 0, 0),
  (2, 31577, 0, 0),
  (2, 32585, 0, 0),
  (2, 21337, 0, 0),
  (2, 29529, 0, 0),
  (2, 23566, 0, 0),
  (2, 31758, 0, 0),
  (2, 22282, 0, 0),
  (2, 29770, 0, 0),
  (2, 30474, 0, 0),
  (2, 23838, 0, 0),
  (2, 32094, 0, 0),
  (2, 32030, 0, 0),
  (2, 28696, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))))) else (if i < 380 then (if i < 320 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0))) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)))) else (if i < 440 then (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))) else (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(171, 155), (193, 163), (200, 165), (204, 167), (209, 169), (214, 173), (216, 177), (217, 179), (442, 0)],
  [(175, 157), (195, 175), (481, 0)],
  [(177, 167), (180, 173), (442, 0)],
  [(197, 179), (520, 0)],
  [(303, 301), (315, 313), (317, 317), (321, 325), (465, 0)],
  [(307, 309), (312, 311), (321, 323), (457, 0)],
  [(301, 301), (305, 313), (306, 317), (465, 0)],
  [(523, 323), (440, 156), (176, 165), (177, 167), (182, 177), (524, 325), (525, 309), (457, 310), (302, 301), (310, 313), (311, 317), (465, 0)],
  [(334, 333), (341, 341), (347, 349), (348, 351), (462, 0)],
  [(527, 355), (121, 121), (129, 123), (136, 125), (142, 133), (148, 137), (153, 139), (157, 141), (160, 143), (163, 147), (164, 149), (470, 0)],
  [(528, 145), (172, 155), (181, 157), (188, 159), (195, 163), (206, 167), (211, 169), (215, 171), (218, 173), (221, 177), (222, 179), (484, 0)],
  [(529, 175), (440, 364), (352, 361), (361, 363), (368, 373), (371, 381), (456, 322), (523, 0)],
  [(302, 301), (310, 313), (311, 317), (465, 0)],
  [(529, 175), (168, 155), (185, 159), (201, 173), (466, 0)],
  [(529, 175), (530, 376), (532, 165), (363, 363), (386, 381), (523, 323), (525, 309), (531, 311), (457, 0)],
  [(529, 175), (533, 388), (374, 365), (389, 377), (460, 0)],
  [(356, 361), (370, 365), (380, 373), (385, 377), (390, 383), (391, 387), (392, 389), (454, 0)],
  [(529, 175), (535, 379), (351, 363), (357, 381), (526, 0)],
  [(529, 175), (535, 379), (536, 361), (454, 372), (362, 363), (381, 381), (526, 0)],
  [(537, 370), (353, 361), (375, 373), (454, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(529, 175), (535, 379), (176, 165), (177, 167), (178, 169), (182, 177), (183, 179), (524, 325), (538, 364), (352, 361), (361, 363), (367, 371), (368, 373), (371, 381), (456, 322), (523, 0)],
  [(529, 175), (441, 164), (198, 167), (532, 0)],
  [(528, 145), (130, 123), (154, 139), (158, 141), (467, 0)],
  [(528, 145), (540, 176), (173, 155), (189, 159), (207, 167), (219, 173), (451, 0)],
  [(528, 145), (131, 123), (155, 139), (159, 141), (165, 147), (445, 0)],
  [(528, 145), (542, 178), (174, 155), (190, 159), (208, 167), (220, 173), (450, 0)],
  [(529, 175), (535, 379), (361, 363), (367, 371), (371, 381), (539, 157), (523, 323), (530, 324), (304, 301), (307, 309), (312, 311), (316, 313), (318, 317), (320, 319), (324, 327), (325, 329), (541, 147), (543, 149), (544, 168), (199, 165), (212, 177), (213, 179), (441, 0)],
  [(529, 175), (535, 379), (539, 157), (545, 365), (440, 370), (353, 361), (375, 373), (454, 0)],
  [(529, 175), (535, 379), (178, 157), (192, 163), (209, 171), (212, 177), (213, 179), (464, 0)],
  [(271, 279), (272, 281), (273, 285), (274, 293), (472, 0)],
  [(535, 379), (496, 442), (511, 438), (436, 0)],
  [(12, 7), (39, 29), (500, 0)],
  [(0, 7), (2, 19), (6, 29), (500, 0)],
  [(535, 379), (229, 185), (242, 189), (248, 191), (253, 195), (254, 199), (259, 203), (471, 0)],
  [(237, 187), (263, 205), (265, 209), (512, 0)],
  [(535, 379), (224, 185), (233, 189), (234, 191), (235, 195), (236, 199), (237, 203), (471, 0)],
  [(535, 379), (10, 7), (28, 21), (31, 29), (501, 0)],
  [(535, 379), (19, 9), (22, 11), (27, 15), (29, 17), (504, 0)],
  [(535, 379), (504, 14), (9, 7), (25, 21), (443, 0)],
  [(8, 7), (21, 21), (24, 29), (500, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(556, 25), (558, 11), (557, 8), (7, 7), (17, 21), (20, 29), (500, 0)],
  [(226, 185), (250, 205), (252, 209), (497, 0)],
  [(225, 185), (243, 203), (244, 205), (246, 209), (497, 0)],
  [(552, 201), (554, 187), (560, 191), (561, 189), (461, 184), (230, 205), (232, 209), (512, 0)],
  [(29, 25), (555, 0)],
  [(550, 23), (551, 5), (559, 0)],
  [(535, 379), (4, 5), (19, 9), (22, 11), (27, 15), (29, 17), (34, 19), (38, 23), (504, 0)],
  [(552, 201), (554, 187), (553, 203), (461, 184), (562, 194), (227, 0)],
  [(528, 145), (529, 175), (457, 310), (302, 301), (310, 313), (311, 317), (314, 329), (445, 0)],
  [(535, 379), (301, 301), (305, 313), (306, 317), (307, 325), (309, 329), (490, 0)],
  [(527, 355), (337, 343), (338, 347), (339, 349), (489, 0)],
  [(527, 355), (569, 341), (463, 332), (330, 343), (331, 347), (332, 349), (489, 0)],
  [(527, 355), (335, 333), (342, 341), (349, 351), (463, 0)],
  [(273, 277), (279, 279), (286, 281), (294, 291), (295, 293), (459, 0)],
  [(355, 361), (363, 363), (376, 371), (386, 381), (387, 383), (388, 387), (389, 389), (444, 0)],
  [(527, 355), (572, 285), (167, 155), (191, 165), (194, 173), (196, 177), (197, 179), (463, 332), (330, 343), (331, 347), (332, 349), (482, 0)],
  [(527, 355), (529, 175), (535, 379), (519, 171), (546, 388), (374, 365), (464, 156), (547, 169), (166, 155), (521, 0)],
  [(527, 355), (529, 175), (535, 379), (572, 285), (574, 163), (463, 332), (519, 171), (521, 157), (575, 376), (330, 343), (331, 347), (332, 349), (389, 389), (482, 172), (205, 167), (524, 325), (533, 0)],
  [(527, 355), (529, 175), (535, 379), (574, 163), (576, 154), (519, 171), (166, 157), (169, 167), (524, 325), (534, 0)],
  [(527, 355), (572, 285), (577, 168), (463, 332), (170, 155), (210, 173), (330, 343), (331, 347), (332, 349), (482, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(571, 357), (572, 285), (130, 123), (137, 125), (161, 143), (570, 0)],
  [(528, 145), (173, 155), (182, 157), (189, 159), (196, 163), (207, 167), (212, 169), (216, 171), (219, 173), (223, 179), (451, 0)],
  [(266, 277), (267, 279), (268, 281), (269, 291), (270, 293), (459, 0)],
  [(275, 277), (283, 279), (291, 281), (297, 291), (299, 293), (459, 0)],
  [(276, 277), (284, 279), (292, 281), (298, 291), (300, 293), (459, 0)],
  [(92, 63), (99, 69), (106, 71), (112, 79), (113, 81), (455, 0)],
  [(353, 361), (367, 365), (375, 373), (376, 377), (377, 383), (378, 387), (379, 389), (454, 0)],
  [(572, 285), (582, 297), (583, 299), (585, 371), (439, 362), (351, 361), (362, 373), (454, 0)],
  [(527, 355), (116, 121), (124, 125), (125, 133), (126, 137), (128, 143), (130, 147), (131, 149), (486, 0)],
  [(528, 145), (535, 379), (585, 371), (586, 364), (352, 361), (361, 363), (368, 373), (371, 381), (523, 323), (568, 309), (456, 324), (304, 301), (316, 313), (318, 317), (324, 327), (325, 329), (467, 0)],
  [(572, 285), (582, 297), (583, 299), (585, 371), (588, 376), (363, 363), (369, 365), (439, 0)],
  [(528, 145), (474, 324), (304, 301), (316, 313), (318, 317), (325, 329), (445, 0)],
  [(535, 379), (357, 361), (381, 373), (386, 377), (393, 383), (394, 387), (395, 389), (453, 0)],
  [(535, 379), (351, 361), (362, 373), (363, 377), (364, 383), (365, 387), (366, 389), (453, 0)],
  [(535, 379), (585, 371), (589, 278), (271, 277), (280, 291), (282, 295), (591, 381), (592, 363), (523, 323), (568, 309), (590, 0)],
  [(535, 379), (585, 371), (120, 121), (128, 123), (141, 133), (147, 137), (152, 139), (156, 141), (161, 147), (162, 149), (593, 388), (366, 363), (395, 381), (568, 309), (590, 322), (303, 301), (315, 313), (317, 317), (321, 325), (323, 329), (490, 0)],
  [(527, 355), (535, 379), (571, 357), (572, 285), (585, 371), (594, 143), (579, 147), (489, 124), (117, 121), (132, 133), (133, 137), (134, 139), (135, 141), (138, 149), (593, 388), (366, 363), (395, 381), (568, 309), (590, 322), (303, 301), (315, 313), (317, 317), (321, 325), (323, 329), (490, 0)],
  [(357, 361), (371, 365), (381, 373), (386, 377), (393, 383), (394, 387), (395, 389), (454, 0)],
  [(535, 379), (585, 371), (596, 381), (490, 362), (351, 361), (361, 365), (362, 373), (366, 389), (454, 0)],
  [(535, 379), (584, 85), (585, 371), (596, 381), (597, 382), (358, 361), (364, 363), (372, 365), (382, 373), (397, 389), (477, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(535, 379), (585, 371), (596, 381), (303, 301), (315, 313), (317, 317), (319, 319), (321, 325), (322, 327), (323, 329), (573, 377), (598, 386), (365, 363), (396, 383), (473, 0)],
  [(535, 379), (585, 371), (3, 5), (17, 9), (21, 11), (25, 15), (28, 17), (32, 19), (37, 23), (504, 0)],
  [(46, 31), (55, 37), (62, 39), (71, 43), (77, 47), (78, 49), (81, 53), (83, 55), (487, 0)],
  [(528, 145), (51, 37), (58, 39), (75, 53), (448, 0)],
  [(41, 31), (56, 43), (57, 45), (58, 47), (59, 53), (60, 55), (61, 57), (62, 59), (447, 0)],
  [(528, 145), (603, 39), (601, 59), (602, 47), (448, 36), (40, 31), (49, 43), (50, 45), (53, 55), (54, 57), (447, 0)],
  [(535, 379), (585, 371), (44, 31), (52, 37), (69, 43), (75, 47), (79, 55), (80, 57), (81, 59), (491, 0)],
  [(399, 391), (400, 393), (401, 395), (402, 397), (403, 399), (404, 403), (405, 407), (406, 409), (407, 411), (408, 413), (498, 0)],
  [(351, 361), (361, 365), (362, 373), (363, 377), (364, 383), (365, 387), (366, 389), (454, 0)],
  [(535, 379), (584, 85), (585, 371), (607, 363), (86, 61), (98, 81), (100, 87), (101, 89), (502, 0)],
  [(584, 85), (85, 63), (86, 69), (87, 71), (88, 81), (480, 0)],
  [(584, 85), (585, 371), (607, 363), (609, 61), (557, 22), (600, 21), (26, 15), (503, 0)],
  [(584, 85), (93, 63), (100, 69), (107, 71), (114, 81), (480, 0)],
  [(584, 85), (94, 63), (101, 69), (108, 71), (115, 81), (480, 0)],
  [(528, 145), (599, 323), (445, 140), (543, 149), (119, 121), (135, 125), (140, 133), (146, 137), (156, 143), (446, 350), (333, 333), (340, 341), (346, 349), (604, 0)],
  [(527, 355), (535, 379), (585, 371), (607, 363), (463, 350), (452, 36), (346, 349), (40, 31), (49, 43), (50, 45), (54, 57), (55, 59), (447, 0)],
  [(529, 175), (535, 379), (585, 371), (596, 381), (599, 323), (607, 363), (352, 361), (368, 373), (369, 377), (372, 383), (373, 387), (374, 389), (568, 309), (456, 324), (545, 162), (312, 311), (316, 313), (318, 317), (320, 319), (191, 165), (196, 177), (441, 0)],
  [(529, 175), (607, 363), (372, 383), (615, 170), (605, 53), (193, 163), (200, 165), (204, 167), (209, 169), (216, 177), (449, 0)],
  [(529, 175), (606, 405), (174, 155), (183, 157), (190, 159), (197, 163), (208, 167), (213, 169), (217, 171), (220, 173), (223, 177), (505, 0)],
  [(535, 379), (585, 371), (607, 363), (42, 31), (48, 37), (63, 43), (64, 47), (65, 55), (67, 59), (488, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(535, 379), (585, 371), (596, 381), (599, 323), (607, 363), (352, 361), (368, 373), (369, 377), (372, 383), (373, 387), (374, 389), (605, 53), (568, 309), (618, 41), (456, 324), (304, 301), (316, 313), (318, 317), (325, 329), (543, 149), (617, 179), (616, 38), (58, 47), (60, 55), (452, 0)],
  [(333, 333), (340, 341), (614, 0)],
  [(527, 355), (535, 379), (585, 371), (596, 381), (599, 323), (607, 363), (352, 361), (368, 373), (369, 377), (372, 383), (373, 387), (374, 389), (619, 36), (605, 53), (568, 309), (456, 324), (51, 47), (53, 55), (304, 301), (316, 313), (318, 317), (324, 327), (325, 329), (620, 351), (541, 147), (543, 149), (617, 179), (615, 170), (519, 340), (329, 333), (339, 349), (587, 123), (613, 138), (118, 121), (134, 125), (139, 133), (145, 137), (152, 143), (486, 0)],
  [(599, 323), (120, 121), (128, 123), (141, 133), (147, 137), (152, 139), (156, 141), (161, 147), (162, 149), (590, 0)],
  [(527, 355), (529, 175), (571, 357), (599, 323), (622, 143), (463, 340), (327, 331), (339, 349), (343, 359), (587, 123), (485, 124), (117, 121), (135, 141), (137, 147), (590, 0)],
  [(572, 285), (584, 85), (585, 371), (607, 363), (609, 61), (611, 87), (612, 89), (621, 365), (95, 73), (96, 77), (97, 79), (98, 81), (507, 0)],
  [(572, 285), (581, 271), (582, 297), (583, 299), (584, 85), (585, 371), (596, 381), (607, 363), (609, 61), (621, 365), (624, 69), (476, 72), (478, 70), (102, 0)],
  [(584, 85), (90, 63), (96, 69), (103, 71), (110, 81), (480, 0)],
  [(529, 175), (168, 155), (176, 157), (185, 159), (191, 163), (198, 167), (199, 169), (200, 171), (201, 173), (202, 177), (203, 179), (466, 0)],
  [(535, 379), (584, 85), (585, 371), (596, 381), (607, 363), (621, 365), (358, 361), (382, 373), (387, 377), (396, 387), (397, 389), (477, 0)],
  [(529, 175), (535, 379), (585, 371), (627, 165), (628, 383), (524, 325), (533, 0)],
  [(572, 285), (581, 271), (582, 297), (583, 299), (584, 85), (585, 371), (607, 363), (609, 61), (611, 87), (612, 89), (621, 365), (626, 77), (627, 165), (628, 383), (507, 280), (479, 292), (289, 0)],
  [(572, 285), (581, 271), (582, 297), (583, 299), (584, 85), (626, 77), (627, 165), (628, 383), (480, 62), (546, 376), (89, 73), (91, 79), (355, 361), (630, 278), (278, 283), (280, 291), (478, 0)],
  [(572, 285), (581, 271), (582, 297), (583, 299), (584, 85), (626, 77), (627, 165), (278, 283), (280, 291), (478, 0)],
  [(572, 285), (581, 271), (582, 297), (583, 299), (584, 85), (585, 371), (596, 381), (607, 363), (609, 61), (621, 365), (626, 77), (627, 165), (628, 383), (631, 80), (546, 376), (109, 73), (111, 79), (355, 361), (632, 279), (479, 292), (289, 281), (296, 291), (476, 0)],
  [(572, 285), (584, 85), (599, 323), (609, 61), (611, 87), (612, 89), (626, 77), (506, 124), (117, 121), (137, 147), (138, 149), (590, 0)],
  [(528, 145), (607, 363), (628, 383), (622, 143), (634, 140), (605, 53), (119, 121), (135, 125), (158, 147), (159, 149), (446, 350), (333, 333), (340, 341), (346, 349), (604, 0)],
  [(572, 285), (584, 85), (609, 61), (611, 87), (612, 89), (626, 77), (126, 123), (133, 125), (146, 141), (506, 0)],
  [(124, 123), (132, 133), (133, 137), (134, 139), (635, 0)],
  [(572, 285), (584, 85), (609, 61), (611, 87), (612, 89), (626, 77), (636, 137), (637, 125), (506, 140), (140, 133), (151, 139), (635, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(527, 355), (572, 285), (581, 271), (582, 297), (583, 299), (627, 165), (340, 341), (344, 343), (345, 347), (346, 349), (483, 0)],
  [(529, 175), (535, 379), (581, 271), (582, 297), (583, 299), (585, 371), (596, 381), (607, 363), (621, 365), (627, 165), (628, 383), (629, 166), (440, 376), (568, 309), (169, 155), (186, 159), (205, 173), (355, 361), (633, 70), (102, 73), (104, 79), (105, 81), (630, 278), (277, 281), (280, 291), (281, 293), (636, 137), (638, 122), (639, 351), (125, 133), (127, 139), (131, 149), (576, 340), (623, 332), (329, 0)],
  [(529, 175), (535, 379), (581, 271), (582, 297), (583, 299), (585, 371), (621, 365), (627, 165), (628, 383), (629, 166), (640, 68), (440, 376), (169, 155), (186, 159), (205, 173), (95, 73), (97, 79), (98, 81), (355, 361), (630, 278), (277, 281), (280, 291), (281, 293), (639, 351), (576, 340), (327, 331), (329, 333), (337, 343), (338, 347), (339, 349), (343, 359), (587, 123), (595, 0)],
  [(529, 175), (535, 379), (585, 371), (596, 381), (599, 323), (607, 363), (627, 165), (628, 383), (641, 156), (568, 309), (177, 167), (457, 310), (524, 325), (531, 0)],
  [(572, 285), (581, 271), (582, 297), (583, 299), (607, 363), (621, 365), (626, 77), (627, 165), (628, 383), (642, 168), (546, 376), (170, 155), (187, 159), (210, 173), (355, 361), (479, 292), (289, 281), (293, 283), (624, 69), (625, 78), (633, 70), (104, 0)],
  [(581, 271), (582, 297), (583, 299), (585, 371), (627, 165), (628, 383), (642, 168), (643, 278), (170, 155), (210, 173), (277, 281), (281, 293), (639, 351), (578, 340), (327, 331), (337, 343), (338, 347), (339, 349), (343, 359), (595, 0)],
  [(572, 285), (581, 271), (582, 297), (583, 299), (607, 363), (621, 365), (627, 165), (628, 383), (280, 279), (296, 293), (479, 0)],
  [(527, 355), (581, 271), (582, 297), (583, 299), (585, 371), (596, 381), (607, 363), (627, 165), (628, 383), (642, 168), (546, 376), (568, 309), (170, 155), (187, 159), (210, 173), (355, 361), (622, 143), (645, 291), (643, 278), (644, 122), (281, 293), (116, 121), (124, 125), (125, 133), (126, 137), (130, 147), (131, 149), (639, 351), (578, 340), (329, 333), (339, 349), (486, 0)],
  [(529, 175), (535, 379), (585, 371), (596, 381), (599, 323), (607, 363), (621, 365), (627, 165), (628, 383), (646, 388), (568, 309), (389, 377), (464, 156), (547, 169), (177, 167), (457, 310), (524, 325), (302, 301), (310, 313), (311, 317), (314, 329), (490, 0)],
  [(585, 371), (621, 365), (628, 383), (384, 373), (389, 377), (398, 387), (192, 169), (522, 0)],
  [(581, 271), (582, 297), (583, 299), (628, 383), (277, 281), (280, 291), (281, 293), (647, 162), (167, 155), (194, 173), (639, 351), (574, 340), (327, 331), (329, 333), (337, 343), (338, 347), (339, 349), (343, 359), (587, 123), (595, 0)],
  [(584, 85), (91, 63), (97, 69), (104, 71), (111, 81), (480, 0)],
  [(584, 85), (650, 79), (89, 63), (95, 69), (102, 71), (109, 81), (437, 0)],
  [(585, 371), (621, 365), (628, 383), (354, 373), (355, 377), (359, 387), (192, 169), (193, 171), (522, 0)],
  [(572, 285), (581, 271), (582, 297), (583, 299), (584, 85), (585, 371), (596, 381), (607, 363), (609, 61), (621, 365), (626, 77), (627, 165), (628, 383), (650, 79), (651, 73), (167, 155), (184, 159), (193, 171), (194, 173), (196, 177), (197, 179), (652, 361), (648, 389), (479, 292), (645, 291), (289, 281), (476, 0)],
  [(529, 175), (585, 371), (596, 381), (607, 363), (621, 365), (627, 165), (628, 383), (605, 53), (449, 36), (494, 44), (50, 0)],
  [(535, 379), (585, 371), (607, 363), (628, 383), (41, 31), (47, 37), (56, 43), (58, 47), (60, 55), (62, 59), (488, 0)],
  [(628, 383), (647, 170), (655, 39), (618, 41), (179, 157), (204, 167), (209, 169), (654, 0)],
  [(656, 162), (193, 171), (653, 278), (649, 0)],
  [(535, 379), (585, 371), (607, 363), (628, 383), (45, 31), (54, 37), (70, 43), (76, 47), (82, 55), (84, 59), (488, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(529, 175), (585, 371), (621, 365), (628, 383), (384, 373), (389, 377), (398, 387), (547, 169), (657, 176), (481, 156), (182, 0)],
  [(535, 379), (585, 371), (607, 363), (628, 383), (43, 31), (50, 37), (68, 43), (72, 47), (73, 55), (74, 59), (488, 0)],
  [(529, 175), (585, 371), (596, 381), (607, 363), (621, 365), (628, 383), (183, 157), (197, 163), (208, 167), (213, 169), (655, 39), (658, 57), (660, 45), (605, 53), (618, 41), (458, 0)],
  [(529, 175), (585, 371), (596, 381), (607, 363), (621, 365), (628, 383), (655, 39), (658, 57), (660, 45), (661, 179), (605, 53), (618, 41), (657, 176), (182, 157), (196, 163), (207, 167), (212, 169), (458, 0)],
  [(585, 371), (607, 363), (628, 383), (662, 58), (46, 31), (55, 37), (71, 43), (77, 47), (78, 49), (83, 55), (475, 0)],
  [(657, 176), (663, 388), (216, 171), (659, 0)],
  [(410, 423), (413, 425), (417, 427), (419, 429), (424, 433), (429, 437), (430, 439), (431, 441), (432, 443), (493, 0)],
  [(535, 379), (572, 285), (582, 297), (583, 299), (584, 85), (585, 371), (596, 381), (607, 363), (609, 61), (612, 89), (621, 365), (626, 77), (628, 383), (650, 79), (651, 73), (665, 435), (411, 429), (412, 433), (414, 437), (415, 439), (416, 447), (663, 388), (548, 277), (499, 280), (360, 361), (384, 373), (389, 377), (289, 293), (290, 295), (510, 0)],
  [(572, 285), (585, 371), (607, 363), (621, 365), (628, 383), (666, 290), (288, 281), (296, 293), (472, 0)],
  [(535, 379), (583, 299), (585, 371), (607, 363), (621, 365), (628, 383), (665, 435), (411, 429), (412, 433), (414, 437), (415, 439), (416, 447), (663, 388), (667, 278), (548, 277), (360, 361), (384, 373), (389, 377), (280, 291), (281, 293), (282, 295), (510, 0)],
  [(527, 355), (336, 333), (343, 341), (350, 351), (463, 0)],
  [(527, 355), (571, 357), (572, 285), (669, 359), (570, 330), (326, 333), (327, 341), (463, 0)],
  [(527, 355), (572, 285), (582, 297), (669, 359), (277, 281), (280, 291), (281, 293), (670, 350), (328, 331), (344, 343), (345, 347), (346, 349), (508, 0)],
  [(585, 371), (621, 365), (628, 383), (665, 435), (415, 425), (421, 429), (426, 433), (433, 437), (436, 443), (496, 0)],
  [(572, 285), (582, 297), (583, 299), (585, 371), (596, 381), (607, 363), (621, 365), (628, 383), (665, 435), (663, 388), (664, 178), (668, 425), (548, 277), (568, 309), (360, 361), (384, 373), (389, 377), (617, 148), (622, 143), (565, 25), (600, 21), (123, 121), (131, 123), (138, 125), (155, 139), (159, 141), (165, 147), (551, 5), (564, 18), (671, 279), (11, 7), (16, 9), (33, 23), (35, 27), (36, 29), (472, 280), (285, 283), (287, 287), (288, 291), (290, 295), (516, 438), (672, 0)],
  [(585, 371), (665, 435), (226, 185), (234, 187), (247, 199), (248, 201), (249, 203), (250, 205), (252, 209), (663, 388), (360, 361), (384, 373), (497, 0)],
  [(585, 371), (607, 363), (621, 365), (628, 383), (665, 435), (663, 388), (668, 425), (674, 191), (360, 361), (384, 373), (389, 377), (552, 201), (554, 187), (566, 188), (561, 0)],
  [(572, 285), (582, 297), (583, 299), (585, 371), (596, 381), (607, 363), (621, 365), (628, 383), (665, 435), (663, 388), (664, 178), (668, 425), (548, 277), (568, 309), (360, 361), (384, 373), (389, 377), (617, 148), (622, 143), (552, 201), (554, 187), (123, 121), (131, 123), (138, 125), (144, 133), (155, 139), (159, 141), (165, 147), (671, 279), (472, 280), (287, 287), (288, 291), (290, 295), (549, 436), (672, 439), (434, 443), (435, 447), (675, 198), (228, 185), (241, 189), (255, 203), (256, 205), (258, 209), (515, 0)],
  [(585, 371), (621, 365), (628, 383), (665, 435), (663, 388), (668, 425), (676, 432), (360, 361), (389, 377), (425, 437), (426, 439), (427, 443), (428, 447), (563, 17), (673, 0)],
  [(527, 355), (571, 357), (585, 371), (596, 381), (607, 363), (628, 383), (665, 435), (669, 359), (664, 178), (668, 425), (677, 428), (568, 309), (617, 148), (409, 423), (418, 433), (420, 437), (421, 439), (422, 441), (423, 443), (622, 143), (123, 121), (131, 123), (138, 125), (144, 133), (150, 137), (155, 139), (159, 141), (518, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(572, 285), (582, 297), (584, 85), (585, 371), (596, 381), (607, 363), (609, 61), (612, 89), (621, 365), (626, 77), (650, 79), (651, 73), (678, 292), (281, 279), (289, 281), (296, 291), (499, 0)],
  [(535, 379), (585, 371), (596, 381), (607, 363), (628, 383), (301, 301), (305, 313), (306, 317), (307, 325), (308, 327), (309, 329), (473, 0)],
  [(329, 333), (339, 349), (340, 351), (587, 0)],
  [(527, 355), (529, 175), (535, 379), (585, 371), (621, 365), (627, 165), (628, 383), (679, 386), (519, 171), (383, 373), (388, 377), (492, 156), (547, 169), (166, 155), (175, 163), (521, 0)],
  [(535, 379), (585, 371), (607, 363), (628, 383), (42, 31), (48, 37), (63, 43), (64, 47), (65, 55), (66, 57), (67, 59), (491, 0)],
  [(529, 175), (535, 379), (585, 371), (621, 365), (628, 383), (679, 386), (683, 41), (383, 373), (388, 377), (492, 170), (547, 169), (193, 163), (204, 167), (654, 0)],
  [(527, 355), (627, 165), (684, 156), (166, 155), (175, 163), (177, 167), (178, 169), (179, 171), (180, 173), (468, 0)],
  [(650, 79), (651, 73), (680, 309), (624, 69), (638, 0)],
  [(527, 355), (571, 357), (665, 435), (669, 359), (680, 309), (409, 423), (411, 425), (418, 433), (420, 437), (421, 439), (422, 441), (423, 443), (622, 143), (518, 0)],
  [(572, 285), (585, 371), (607, 363), (621, 365), (628, 383), (280, 279), (288, 281), (296, 293), (472, 0)],
  [(527, 355), (571, 357), (572, 285), (669, 359), (680, 309), (688, 291), (622, 143), (686, 278), (281, 293), (670, 350), (328, 331), (344, 343), (345, 347), (346, 349), (509, 0)],
  [(599, 323), (680, 309), (689, 124), (117, 121), (132, 133), (133, 137), (134, 139), (137, 147), (138, 149), (590, 0)],
  [(528, 145), (607, 363), (628, 383), (680, 309), (690, 140), (605, 53), (622, 143), (119, 121), (135, 125), (140, 133), (146, 137), (151, 139), (158, 147), (159, 149), (446, 350), (333, 333), (340, 341), (346, 349), (604, 0)],
  [(130, 147), (131, 149), (681, 341), (580, 177), (617, 179), (682, 350), (685, 38), (333, 333), (346, 349), (603, 0)],
  [(582, 297), (583, 299), (585, 371), (607, 363), (621, 365), (628, 383), (665, 435), (679, 386), (688, 291), (692, 123), (228, 185), (236, 187), (241, 189), (254, 201), (255, 203), (256, 205), (257, 207), (258, 209), (548, 277), (359, 361), (383, 373), (388, 377), (691, 280), (277, 279), (287, 287), (289, 293), (290, 295), (517, 438), (672, 0)],
  [(230, 185), (238, 187), (244, 189), (250, 191), (256, 199), (260, 201), (263, 203), (461, 0)],
  [(535, 379), (585, 371), (621, 365), (628, 383), (665, 435), (679, 386), (10, 7), (28, 21), (29, 25), (30, 27), (31, 29), (359, 361), (383, 373), (388, 377), (496, 432), (513, 438), (426, 0)],
  [(535, 379), (585, 371), (621, 365), (628, 383), (665, 435), (679, 386), (0, 7), (3, 21), (4, 25), (5, 27), (6, 29), (359, 361), (383, 373), (388, 377), (496, 432), (513, 438), (426, 0)],
  [(527, 355), (326, 333), (327, 341), (328, 351), (463, 0)],
  [(599, 323), (680, 309), (692, 123), (117, 121), (132, 133), (133, 137), (134, 139), (135, 141), (137, 147), (138, 149), (590, 0)]
]

def hintsAtPart9 : Array (List (ℕ × ℕ)) := #[
  [(585, 371), (607, 363), (621, 365), (628, 383), (688, 291), (692, 123), (119, 121), (140, 133), (146, 137), (151, 139), (158, 147), (159, 149), (548, 277), (691, 280), (277, 279), (289, 293), (290, 295), (469, 0)],
  [(527, 355), (571, 357), (669, 359), (680, 309), (692, 123), (697, 331), (698, 125), (699, 141), (1, 5), (13, 11), (14, 15), (15, 17), (16, 19), (17, 21), (18, 23), (622, 143), (495, 0)],
  [(535, 379), (582, 297), (583, 299), (585, 371), (607, 363), (621, 365), (628, 383), (665, 435), (679, 386), (688, 291), (692, 123), (548, 277), (359, 361), (383, 373), (388, 377), (691, 280), (600, 21), (289, 293), (290, 295), (672, 439), (511, 432), (412, 425), (427, 443), (513, 0)],
  [(694, 205), (231, 185), (239, 187), (245, 189), (251, 191), (257, 199), (261, 201), (264, 203), (438, 0)],
  [(694, 205), (232, 185), (240, 187), (246, 189), (252, 191), (258, 199), (262, 201), (265, 203), (438, 0)],
  [(585, 371), (607, 363), (611, 87), (612, 89), (621, 365), (628, 383), (679, 386), (692, 123), (698, 125), (699, 141), (700, 9), (383, 373), (388, 377), (557, 22), (610, 68), (26, 15), (608, 0)],
  [(8, 7), (22, 25), (23, 27), (24, 29), (701, 0)],
  [(11, 7), (34, 25), (35, 27), (36, 29), (701, 0)],
  [(585, 371), (607, 363), (621, 365), (628, 383), (665, 435), (679, 386), (694, 205), (702, 207), (703, 209), (414, 425), (420, 429), (425, 433), (434, 443), (359, 361), (383, 373), (388, 377), (552, 201), (554, 187), (514, 0)],
  [(535, 379), (582, 297), (583, 299), (585, 371), (607, 363), (621, 365), (628, 383), (665, 435), (679, 386), (688, 291), (692, 123), (705, 11), (706, 19), (548, 277), (359, 361), (383, 373), (388, 377), (691, 280), (289, 293), (290, 295), (672, 439), (511, 432), (412, 425), (427, 443), (695, 17), (696, 5), (704, 0)],
  [(599, 323), (627, 165), (680, 309), (692, 123), (699, 141), (175, 163), (177, 167), (178, 169), (179, 171), (182, 177), (183, 179), (567, 0)],
  [(535, 379), (585, 371), (607, 363), (628, 383), (692, 123), (118, 139), (122, 147), (123, 149), (580, 177), (709, 157), (601, 59), (617, 179), (684, 38), (41, 31), (47, 37), (56, 43), (58, 47), (60, 55), (61, 57), (491, 0)],
  [(692, 123), (698, 125), (699, 141), (710, 121), (687, 429), (708, 436), (425, 433), (707, 198), (693, 0)],
  [(535, 379), (585, 371), (607, 363), (628, 383), (692, 123), (617, 179), (580, 177), (601, 59), (684, 38), (41, 31), (47, 37), (56, 43), (58, 47), (60, 55), (61, 57), (491, 0)],
  [(144, 133), (150, 137), (155, 139), (711, 0)],
  [(713, 149), (709, 157), (712, 0)],
  [(714, 146), (143, 133), (149, 137), (711, 0)],
  [(529, 175), (535, 379), (585, 371), (596, 381), (599, 323), (607, 363), (621, 365), (627, 165), (628, 383), (679, 386), (680, 309), (713, 149), (715, 138), (388, 377), (617, 179), (154, 147), (547, 169), (580, 177), (712, 156), (175, 163), (177, 167), (179, 171), (457, 310), (524, 325), (302, 301), (310, 313), (311, 317), (313, 327), (314, 329), (473, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 619 then (if i < 559 then (if i < 539 then hintsAtPart0[i-519]?.getD [] else hintsAtPart1[i-539]?.getD []) else (if i < 579 then hintsAtPart2[i-559]?.getD [] else (if i < 599 then hintsAtPart3[i-579]?.getD [] else hintsAtPart4[i-599]?.getD []))) else (if i < 659 then (if i < 639 then hintsAtPart5[i-619]?.getD [] else hintsAtPart6[i-639]?.getD []) else (if i < 679 then hintsAtPart7[i-659]?.getD [] else (if i < 699 then hintsAtPart8[i-679]?.getD [] else hintsAtPart9[i-699]?.getD []))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (519+i)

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
theorem allSeedsChunk416 : (List.range' 416 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk432 : (List.range' 432 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk448 : (List.range' 448 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk464 : (List.range' 464 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk480 : (List.range' 480 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk496 : (List.range' 496 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk512 : (List.range' 512 7).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 519) : testSeed i = true := by
  have partition : List.range 519 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 7) := by decide +kernel
  have all : (List.range 519).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512]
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
theorem allRupChunk120 : (List.range' 120 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk132 : (List.range' 132 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk144 : (List.range' 144 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk156 : (List.range' 156 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk168 : (List.range' 168 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk180 : (List.range' 180 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk192 : (List.range' 192 6).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 198) : testRup i = true := by
  have partition : List.range 198 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 12) ++ (List.range' 180 12) ++ (List.range' 192 6) := by decide +kernel
  have all : (List.range 198).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168, allRupChunk180, allRupChunk192]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 519 716 allSeeds
  · intro j lo hi
    have check := allRup (j-519) (by omega)
    have e : 519+(j-519) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29931_aux

theorem PEqualNP.Outside.L_lib_29931 :
    let N : List (List ℕ) := [[1, 6], [2, 10], [3, 11], [4, 12], [5, 7], [0, 1], [1, 8], [5, 13], [2, 9], [1, 2], [2, 3], [3, 4], [4, 7], [5, 14], [0, 5]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29931_aux.verified M hM
