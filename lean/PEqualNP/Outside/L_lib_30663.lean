import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30663_aux
def base : List (List ℕ) := [[1, 9], [2, 11], [3, 13], [4, 5], [5, 6], [6, 14], [7, 16], [8, 17], [0, 1], [1, 10], [1, 2], [2, 12], [2, 3], [3, 4], [6, 15], [6, 7], [7, 8], [8, 18], [0, 8]]
def n : ℕ := 19
def s : ℕ := 3
def t : ℕ := 9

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
  [5, 9],
  [5, 13],
  [5, 17],
  [5, 21],
  [5, 23],
  [5, 25],
  [5, 27],
  [5, 33],
  [9, 13],
  [9, 17],
  [9, 21],
  [9, 23],
  [9, 25],
  [9, 27],
  [9, 33],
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
  [21, 23],
  [21, 25],
  [21, 27],
  [21, 33],
  [23, 25],
  [23, 27],
  [23, 33],
  [25, 27],
  [25, 33],
  [27, 33],
  [39, 45],
  [39, 47],
  [39, 49],
  [39, 51],
  [39, 53],
  [39, 55],
  [39, 63]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [39, 65],
  [39, 67],
  [39, 69],
  [39, 71],
  [39, 73],
  [39, 75],
  [45, 47],
  [45, 57],
  [45, 59],
  [45, 65],
  [47, 49],
  [47, 53],
  [47, 57],
  [47, 59],
  [47, 63],
  [47, 67],
  [47, 69],
  [47, 73],
  [47, 75],
  [49, 51]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [49, 55],
  [49, 65],
  [49, 71],
  [51, 63],
  [51, 75],
  [53, 65],
  [55, 63],
  [55, 75],
  [57, 63],
  [57, 65],
  [57, 75],
  [59, 63],
  [59, 65],
  [59, 75],
  [63, 65],
  [63, 71],
  [65, 67],
  [65, 69],
  [65, 73],
  [65, 75]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [71, 75],
  [77, 85],
  [77, 99],
  [77, 101],
  [79, 85],
  [79, 87],
  [79, 89],
  [79, 91],
  [79, 93],
  [79, 99],
  [79, 101],
  [79, 105],
  [79, 107],
  [79, 109],
  [79, 111],
  [79, 113],
  [85, 87],
  [85, 91],
  [85, 99],
  [85, 101]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [85, 105],
  [85, 107],
  [85, 111],
  [85, 113],
  [87, 99],
  [87, 101],
  [89, 99],
  [89, 101],
  [89, 105],
  [89, 111],
  [91, 99],
  [91, 101],
  [93, 99],
  [93, 101],
  [93, 105],
  [93, 111],
  [99, 105],
  [99, 107],
  [99, 109],
  [99, 111]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [99, 113],
  [101, 105],
  [101, 107],
  [101, 109],
  [101, 111],
  [101, 113],
  [105, 109],
  [109, 111],
  [153, 155],
  [153, 159],
  [153, 169],
  [153, 175],
  [153, 177],
  [153, 185],
  [155, 157],
  [155, 159],
  [155, 167],
  [155, 169],
  [155, 171],
  [155, 173]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [155, 175],
  [155, 177],
  [155, 181],
  [155, 183],
  [155, 185],
  [155, 187],
  [155, 189],
  [157, 159],
  [157, 175],
  [157, 177],
  [159, 167],
  [159, 169],
  [159, 171],
  [159, 173],
  [159, 175],
  [159, 177],
  [159, 179],
  [159, 181],
  [159, 183],
  [159, 185]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [159, 187],
  [159, 189],
  [167, 169],
  [167, 175],
  [167, 177],
  [167, 185],
  [169, 175],
  [169, 177],
  [169, 181],
  [169, 183],
  [169, 185],
  [169, 187],
  [169, 189],
  [171, 175],
  [171, 177],
  [173, 175],
  [173, 177],
  [175, 177],
  [175, 179],
  [175, 181]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [175, 183],
  [175, 185],
  [175, 187],
  [175, 189],
  [177, 179],
  [177, 181],
  [177, 183],
  [177, 185],
  [177, 187],
  [177, 189],
  [181, 185],
  [183, 185],
  [185, 187],
  [185, 189],
  [229, 231],
  [229, 235],
  [229, 239],
  [229, 245],
  [229, 251],
  [229, 253]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [229, 257],
  [229, 259],
  [231, 235],
  [231, 239],
  [231, 253],
  [231, 257],
  [231, 259],
  [231, 263],
  [231, 265],
  [233, 235],
  [233, 239],
  [233, 245],
  [233, 251],
  [233, 253],
  [233, 257],
  [233, 259],
  [235, 237],
  [235, 247],
  [235, 249],
  [235, 251]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [235, 255],
  [235, 263],
  [235, 265],
  [237, 239],
  [237, 245],
  [237, 251],
  [237, 253],
  [237, 257],
  [237, 259],
  [239, 247],
  [239, 249],
  [239, 251],
  [239, 255],
  [239, 263],
  [239, 265],
  [245, 247],
  [245, 249],
  [245, 253],
  [245, 255],
  [245, 257]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [245, 259],
  [245, 263],
  [245, 265],
  [247, 251],
  [247, 253],
  [247, 257],
  [247, 259],
  [249, 251],
  [249, 253],
  [249, 257],
  [249, 259],
  [251, 253],
  [251, 255],
  [251, 257],
  [251, 259],
  [251, 263],
  [251, 265],
  [253, 255],
  [253, 257],
  [253, 263]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [253, 265],
  [255, 257],
  [255, 259],
  [257, 263],
  [257, 265],
  [259, 263],
  [259, 265],
  [309, 311],
  [309, 315],
  [309, 319],
  [309, 327],
  [309, 329],
  [309, 333],
  [309, 335],
  [309, 339],
  [309, 341],
  [311, 313],
  [311, 317],
  [311, 323],
  [311, 325]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [311, 327],
  [311, 331],
  [311, 337],
  [313, 315],
  [313, 319],
  [313, 327],
  [313, 329],
  [313, 333],
  [313, 335],
  [313, 339],
  [313, 341],
  [315, 317],
  [315, 323],
  [315, 325],
  [315, 327],
  [315, 331],
  [315, 337],
  [317, 319],
  [317, 327],
  [317, 329]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [317, 333],
  [317, 335],
  [317, 339],
  [317, 341],
  [319, 323],
  [319, 325],
  [319, 327],
  [319, 331],
  [319, 337],
  [323, 327],
  [323, 329],
  [323, 333],
  [323, 335],
  [323, 339],
  [323, 341],
  [325, 327],
  [325, 329],
  [325, 333],
  [325, 335],
  [325, 339]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [325, 341],
  [327, 329],
  [327, 331],
  [327, 333],
  [327, 335],
  [327, 337],
  [327, 339],
  [327, 341],
  [329, 331],
  [329, 337],
  [331, 333],
  [331, 335],
  [331, 339],
  [331, 341],
  [333, 337],
  [335, 337],
  [337, 339],
  [337, 341],
  [419, 425],
  [419, 427]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [419, 445],
  [425, 429],
  [425, 433],
  [425, 437],
  [425, 439],
  [425, 445],
  [425, 447],
  [425, 449],
  [425, 453],
  [425, 455],
  [427, 429],
  [427, 433],
  [427, 437],
  [427, 439],
  [427, 445],
  [427, 447],
  [427, 449],
  [427, 453],
  [427, 455],
  [429, 445]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [433, 445],
  [439, 445],
  [445, 447],
  [445, 449],
  [445, 453],
  [445, 455],
  [495, 497],
  [495, 517],
  [495, 519],
  [497, 505],
  [497, 507],
  [497, 511],
  [497, 517],
  [497, 519],
  [497, 523],
  [497, 525],
  [497, 527],
  [497, 529],
  [505, 507],
  [505, 511]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [505, 517],
  [505, 519],
  [505, 527],
  [507, 517],
  [507, 519],
  [507, 523],
  [507, 525],
  [509, 517],
  [509, 519],
  [511, 517],
  [511, 519],
  [511, 523],
  [511, 525],
  [517, 519],
  [517, 523],
  [517, 525],
  [517, 527],
  [517, 529],
  [517, 531],
  [519, 523]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [519, 525],
  [519, 527],
  [519, 529],
  [519, 531],
  [523, 527],
  [525, 527],
  [609, 611],
  [609, 615],
  [609, 619],
  [609, 631],
  [609, 633],
  [609, 637],
  [609, 639],
  [611, 613],
  [611, 617],
  [611, 629],
  [611, 635],
  [611, 637],
  [611, 639],
  [611, 643]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [611, 645],
  [613, 615],
  [613, 619],
  [613, 631],
  [613, 633],
  [613, 637],
  [613, 639],
  [615, 617],
  [615, 627],
  [615, 629],
  [615, 635],
  [615, 637],
  [615, 639],
  [615, 643],
  [615, 645],
  [617, 619],
  [617, 631],
  [617, 633],
  [617, 637],
  [617, 639]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [619, 627],
  [619, 629],
  [619, 635],
  [619, 643],
  [619, 645],
  [627, 631],
  [627, 633],
  [627, 637],
  [627, 639],
  [629, 631],
  [629, 633],
  [629, 637],
  [629, 639],
  [631, 635],
  [631, 637],
  [631, 639],
  [631, 643],
  [631, 645],
  [633, 635],
  [633, 643]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [633, 645],
  [635, 637],
  [635, 639],
  [637, 643],
  [637, 645],
  [639, 643],
  [639, 645],
  [78, 84, 88, 92, 98, 100, 108],
  [154, 158, 168, 174, 176, 184],
  [230, 234, 238, 244, 250, 252, 256, 258, 262, 264],
  [310, 314, 318, 326, 328, 332, 334, 338, 340],
  [496, 504, 506, 510, 516, 518, 522, 526],
  [610, 614, 618, 630, 632, 636, 638],
  [234, 238, 244, 250, 252, 256, 258, 262, 308, 312, 316, 322, 324, 330, 340],
  [44, 46, 62, 64, 152, 154, 166, 168, 170, 172, 180, 182, 184, 186, 188],
  [84, 86, 88, 90, 92, 98, 100, 104, 106, 108, 110, 112, 308, 322, 324],
  [56, 58, 76, 78, 84, 86, 88, 90, 92, 100, 104, 106, 108, 110, 112],
  [78, 84, 98, 100, 152, 156, 166, 168, 170, 172, 180, 182, 184, 186, 188],
  [230, 234, 238, 244, 250, 252, 256, 258, 262],
  [46, 56, 58, 62, 64, 152, 154, 158, 166, 168, 180, 182, 184, 186, 188]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [4, 8, 20, 22, 24, 26, 152, 158, 166, 168, 180, 182, 184, 186, 188],
  [4, 8, 12, 16, 20, 22, 26, 32],
  [234, 238, 244, 252, 256, 258, 262, 264, 308, 312, 316, 322, 324, 326, 330],
  [4, 8, 12, 16, 20, 32, 76, 86, 90, 98, 100, 104, 106, 110, 112],
  [4, 8, 12, 16, 20, 22, 24, 32, 76, 86, 90, 104, 106, 110, 112],
  [8, 12, 16, 20, 32, 38, 44, 48, 52, 62, 64, 66, 68, 72, 74],
  [38, 56, 58, 62, 78, 84, 86, 88, 90, 92, 104, 106, 108, 110, 112],
  [308, 314, 318, 322, 324, 330, 332, 334, 338, 340, 506, 510, 516, 518, 526],
  [152, 156, 166, 168, 170, 172, 178, 180, 182, 184, 186, 188, 496, 516, 518],
  [152, 154, 156, 166, 168, 170, 172, 174, 178, 180, 182, 184, 186, 188, 518],
  [158, 168, 176, 180, 184, 308, 312, 318, 322, 324, 326, 330, 334, 338, 340],
  [46, 50, 54, 56, 58, 64, 70, 310, 314, 318, 328, 332, 334, 338, 340],
  [158, 168, 174, 176, 180, 184, 308, 312, 318, 322, 324, 330, 334, 338, 340],
  [8, 12, 16, 26, 32, 38, 44, 48, 52, 58, 62, 66, 68, 72, 74],
  [44, 46, 48, 50, 52, 54, 62, 64, 66, 68, 70, 72, 74, 322, 324],
  [158, 166, 168, 174, 176, 180, 182, 184, 186, 308, 312, 322, 324, 330, 340],
  [158, 166, 168, 174, 176, 180, 182, 184, 186, 188, 308, 312, 322, 324, 330],
  [418, 428, 432, 436, 438, 444, 446, 448, 452, 454, 496, 506, 510, 516, 526],
  [154, 158, 174, 176, 184, 608, 612, 616, 626, 628, 634, 636, 638, 642, 644],
  [496, 506, 510, 516, 518, 526]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [154, 158, 168, 174, 176, 228, 232, 236, 246, 248, 254, 256, 258, 262, 264],
  [158, 166, 168, 176, 180, 182, 184, 186, 188, 308, 312, 322, 324, 326, 330],
  [158, 176, 180, 182, 228, 230, 232, 236, 244, 246, 248, 250, 254, 262, 264],
  [158, 180, 182, 228, 230, 232, 236, 244, 246, 248, 250, 252, 254, 262, 264],
  [152, 154, 166, 168, 170, 172, 174, 180, 182, 184, 186, 188, 424, 426, 444],
  [308, 312, 316, 322, 324, 330, 336, 614, 618, 630, 632, 636, 638, 642, 644],
  [8, 12, 16, 20, 22, 26, 32, 418, 424, 428, 432, 446, 448, 452, 454],
  [4, 8, 12, 16, 20, 26, 32],
  [4, 12, 16, 20, 22, 24, 26, 32, 494, 504, 508, 522, 524, 528, 530],
  [8, 12, 16, 22, 26, 32, 418, 424, 428, 432, 438, 446, 448, 452, 454],
  [38, 56, 58, 62, 64, 496, 504, 506, 508, 510, 522, 524, 526, 528, 530],
  [230, 234, 238, 244, 250, 252, 256, 258],
  [158, 174, 176, 180, 182, 184, 608, 610, 612, 616, 626, 628, 634, 642, 644],
  [152, 154, 156, 166, 168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 188],
  [317],
  [325],
  [323],
  [263],
  [158, 168, 230, 232, 228, 246, 248, 250, 252, 254, 236, 264, 256, 154, 244, 174, 258],
  [168, 154, 174, 230, 232, 228, 246, 248, 250, 252, 254, 236, 264, 256, 244, 258]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [313],
  [527, 156, 168, 170, 172, 178, 180, 182, 152, 186, 188, 166, 184],
  [32, 20, 4, 12, 24, 26, 16, 494, 504, 508, 522, 524, 528, 530, 38, 44, 48, 52, 58, 62, 66, 68, 72, 74],
  [20, 12, 24, 26, 152, 158, 166, 168, 180, 182, 184, 186, 188, 4, 16, 494, 504, 508, 522, 524, 528, 530, 38, 44, 48, 52, 58, 62, 66, 68, 72, 74],
  [12, 24, 26, 38, 44, 48, 52, 58, 62, 66, 68, 72, 74, 16, 152, 158, 166, 168, 180, 182, 184, 186, 188, 4, 494, 504, 508, 522, 524, 528, 530],
  [24, 44, 26, 152, 158, 166, 168, 180, 182, 184, 186, 188, 38, 4, 48, 52, 58, 62, 66, 68, 72, 74, 16, 494, 504, 508, 522, 524, 528, 530],
  [58, 62, 26, 38, 16, 68, 152, 158, 166, 168, 180, 182, 184, 186, 188, 4, 494, 504, 508, 522, 524, 528, 530, 56, 496, 506, 510, 526],
  [75, 340, 338, 334, 310, 314, 318, 328, 332],
  [25],
  [311, 334, 180, 168, 158, 176, 318, 184, 338, 340],
  [329, 334, 180, 168, 158, 176, 318, 184, 338, 340],
  [331, 310, 56, 58, 46, 70, 50, 54, 318, 64, 328, 334, 338, 340],
  [334, 338, 318, 340, 184, 168, 158, 180, 182, 166, 186, 174, 176, 56, 58, 46, 70, 50, 54, 64],
  [335, 340, 168, 158, 180, 182, 166, 186, 174, 176, 184],
  [340, 318, 168, 158, 180, 182, 166, 186, 174, 176, 184, 56, 58, 46, 70, 50, 54, 64],
  [341, 174, 168, 158, 180, 182, 166, 186, 188, 184, 176],
  [49, 56, 168, 158, 180, 182, 166, 186, 188, 184, 58, 64, 62, 152],
  [309],
  [495, 156, 168, 170, 172, 178, 180, 182, 152, 186, 188, 166, 184],
  [105]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [79],
  [153],
  [155, 166, 84, 98, 100, 168, 180, 182, 184, 186],
  [166, 186, 84, 98, 168, 180, 182, 184, 100, 158, 174],
  [167],
  [65, 56, 58, 26, 496, 168, 180, 182, 184, 186, 188, 506, 494, 504, 508, 522, 524, 528, 530, 4, 158, 16, 510, 526],
  [609],
  [505],
  [523],
  [613],
  [525],
  [337],
  [64, 56, 62, 58, 496, 506, 508, 510, 526, 528, 530, 154, 158, 168, 180, 182, 184, 186, 188],
  [27, 100, 112, 110, 86, 90, 98, 76, 106],
  [56, 58, 26, 496, 168, 180, 182, 184, 186, 188, 506, 494, 508, 528, 530, 4, 158, 16, 510, 526, 62, 154],
  [59, 170, 154, 62, 168, 172, 180, 182, 184, 186, 188],
  [64, 170, 154, 62, 168, 172, 180, 182, 184, 186, 188, 496, 506, 508, 510, 526, 528, 530, 158],
  [85, 20, 32, 16, 12, 8, 4],
  [111],
  [39]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [187],
  [331],
  [87, 180, 168, 182, 184, 174, 158],
  [101, 58, 62, 56],
  [84, 56, 100, 58, 168, 180, 182, 184, 158, 174],
  [4, 26, 158, 168, 180, 182, 184, 188, 58, 496, 506, 494, 508, 528, 530, 56, 510, 526, 62, 154],
  [174, 62, 158, 168, 184, 154],
  [65, 32, 8, 26, 16, 12],
  [5, 56, 168, 184, 158, 62, 154, 26],
  [33, 8, 4, 26, 158, 168, 180, 182, 184, 188],
  [529, 156, 170, 168, 172, 178, 180, 182, 188, 184],
  [517, 496, 184, 16, 4, 168, 56, 158, 26, 62, 154],
  [496, 56, 184, 16, 4, 168, 158, 26, 62, 154],
  [57, 170, 188, 168, 154, 172, 180, 182, 184],
  [26, 496, 168, 184, 158, 62, 154],
  [27, 156, 170, 100, 168, 172, 180, 182, 184, 188],
  [62, 158, 184, 168, 154],
  [8, 20, 4, 16, 26, 158, 168, 180, 182, 184, 188],
  [20, 16, 26, 508, 530, 528, 494, 4, 158, 168, 180, 182, 184, 188],
  [327, 46, 64, 58, 56, 70, 50, 54]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [235, 256, 174, 168, 252, 264, 154, 244, 258],
  [256, 258, 174, 168, 252, 264, 244, 154, 326],
  [257, 252, 244, 180, 158, 182, 264],
  [252, 264, 244, 180, 158, 182, 174, 168, 154, 326],
  [419, 444, 168, 170, 172, 184, 180, 182, 188, 154, 174],
  [447, 174, 168, 170, 172, 184, 180, 182, 188, 154],
  [427, 506, 496, 526, 516, 510],
  [444, 496, 506, 510, 516, 526, 174, 168, 170, 172, 184, 180, 182, 188, 154],
  [13, 16, 508, 530, 528, 494, 26, 158, 168, 180, 182, 184, 188],
  [21, 12, 26, 16, 496, 506, 510, 516, 526, 174, 168, 170, 172, 184, 180, 182, 188, 154],
  [16, 26, 168, 184, 180, 182, 188, 154, 158],
  [26, 188, 168, 180, 182, 184, 158, 154],
  [188, 182, 180, 168, 184, 158, 154],
  [189],
  [182, 180, 154, 168, 174, 184],
  [183],
  [174, 154, 184, 168],
  [154, 184, 168],
  [184, 168],
  [257, 180, 158]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [259, 176, 158, 180],
  [250, 230, 244, 228, 180, 158, 252, 264, 234, 258],
  [251, 168],
  [252, 234, 244, 228, 264, 168],
  [253, 176, 158, 180],
  [244, 228, 264, 168],
  [228, 264, 168],
  [264, 168],
  [168],
  [631],
  [617],
  [615],
  [629],
  [637],
  [635],
  [638, 632, 642, 644],
  [639],
  [644, 642],
  [645],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 300 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 220 then (if i < 180 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD []) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])) else (if i < 260 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []) else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD [])))) else (if i < 460 then (if i < 380 then (if i < 340 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []) else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD [])) else (if i < 420 then (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []) else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []))) else (if i < 540 then (if i < 500 then (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []) else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])) else (if i < 580 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD []) else (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 4),
  (1, 0, 2, 6),
  (1, 0, 2, 8),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 2, 16),
  (1, 0, 4, 6),
  (1, 0, 4, 8),
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 4, 12),
  (1, 0, 4, 13),
  (1, 0, 4, 16),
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
  (1, 0, 10, 11),
  (1, 0, 10, 12),
  (1, 0, 10, 13),
  (1, 0, 10, 16),
  (1, 0, 11, 12),
  (1, 0, 11, 13),
  (1, 0, 11, 16),
  (1, 0, 12, 13),
  (1, 0, 12, 16),
  (1, 0, 13, 16),
  (1, 1, 0, 3),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 12)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 0, 13),
  (1, 1, 0, 14),
  (1, 1, 0, 15),
  (1, 1, 0, 16),
  (1, 1, 0, 17),
  (1, 1, 0, 18),
  (1, 1, 3, 4),
  (1, 1, 3, 9),
  (1, 1, 3, 10),
  (1, 1, 3, 13),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 9),
  (1, 1, 4, 10),
  (1, 1, 4, 12),
  (1, 1, 4, 14),
  (1, 1, 4, 15),
  (1, 1, 4, 17),
  (1, 1, 4, 18),
  (1, 1, 5, 6)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 5, 8),
  (1, 1, 5, 13),
  (1, 1, 5, 16),
  (1, 1, 6, 12),
  (1, 1, 6, 18),
  (1, 1, 7, 13),
  (1, 1, 8, 12),
  (1, 1, 8, 18),
  (1, 1, 9, 12),
  (1, 1, 9, 13),
  (1, 1, 9, 18),
  (1, 1, 10, 12),
  (1, 1, 10, 13),
  (1, 1, 10, 18),
  (1, 1, 12, 13),
  (1, 1, 12, 16),
  (1, 1, 13, 14),
  (1, 1, 13, 15),
  (1, 1, 13, 17),
  (1, 1, 13, 18)
]

def keysAtPart4 : Array (Key) := #[
  (1, 1, 16, 18),
  (1, 2, 0, 4),
  (1, 2, 0, 11),
  (1, 2, 0, 12),
  (1, 2, 1, 4),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 14),
  (1, 2, 1, 15),
  (1, 2, 1, 16),
  (1, 2, 1, 17),
  (1, 2, 1, 18),
  (1, 2, 4, 5),
  (1, 2, 4, 7),
  (1, 2, 4, 11),
  (1, 2, 4, 12)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 4, 14),
  (1, 2, 4, 15),
  (1, 2, 4, 17),
  (1, 2, 4, 18),
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 6, 14),
  (1, 2, 6, 17),
  (1, 2, 7, 11),
  (1, 2, 7, 12),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 8, 14),
  (1, 2, 8, 17),
  (1, 2, 11, 14),
  (1, 2, 11, 15),
  (1, 2, 11, 16),
  (1, 2, 11, 17)
]

def keysAtPart6 : Array (Key) := #[
  (1, 2, 11, 18),
  (1, 2, 12, 14),
  (1, 2, 12, 15),
  (1, 2, 12, 16),
  (1, 2, 12, 17),
  (1, 2, 12, 18),
  (1, 2, 14, 16),
  (1, 2, 16, 17),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 8),
  (1, 4, 0, 11),
  (1, 4, 0, 12),
  (1, 4, 0, 16),
  (1, 4, 1, 2),
  (1, 4, 1, 3),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 10)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 1, 14),
  (1, 4, 1, 15),
  (1, 4, 1, 16),
  (1, 4, 1, 17),
  (1, 4, 1, 18),
  (1, 4, 2, 3),
  (1, 4, 2, 11),
  (1, 4, 2, 12),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 4, 3, 15),
  (1, 4, 3, 16)
]

def keysAtPart8 : Array (Key) := #[
  (1, 4, 3, 17),
  (1, 4, 3, 18),
  (1, 4, 7, 8),
  (1, 4, 7, 11),
  (1, 4, 7, 12),
  (1, 4, 7, 16),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 14),
  (1, 4, 8, 15),
  (1, 4, 8, 16),
  (1, 4, 8, 17),
  (1, 4, 8, 18),
  (1, 4, 9, 11),
  (1, 4, 9, 12),
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 11, 12),
  (1, 4, 11, 13),
  (1, 4, 11, 14)
]

def keysAtPart9 : Array (Key) := #[
  (1, 4, 11, 15),
  (1, 4, 11, 16),
  (1, 4, 11, 17),
  (1, 4, 11, 18),
  (1, 4, 12, 13),
  (1, 4, 12, 14),
  (1, 4, 12, 15),
  (1, 4, 12, 16),
  (1, 4, 12, 17),
  (1, 4, 12, 18),
  (1, 4, 14, 16),
  (1, 4, 15, 16),
  (1, 4, 16, 17),
  (1, 4, 16, 18),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 8),
  (1, 6, 0, 11),
  (1, 6, 0, 12)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 0, 14),
  (1, 6, 0, 15),
  (1, 6, 1, 3),
  (1, 6, 1, 5),
  (1, 6, 1, 12),
  (1, 6, 1, 14),
  (1, 6, 1, 15),
  (1, 6, 1, 17),
  (1, 6, 1, 18),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 8),
  (1, 6, 2, 11),
  (1, 6, 2, 12),
  (1, 6, 2, 14),
  (1, 6, 2, 15),
  (1, 6, 3, 4),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 11)
]

def keysAtPart11 : Array (Key) := #[
  (1, 6, 3, 13),
  (1, 6, 3, 17),
  (1, 6, 3, 18),
  (1, 6, 4, 5),
  (1, 6, 4, 8),
  (1, 6, 4, 11),
  (1, 6, 4, 12),
  (1, 6, 4, 14),
  (1, 6, 4, 15),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 13),
  (1, 6, 5, 17),
  (1, 6, 5, 18),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 8, 14)
]

def keysAtPart12 : Array (Key) := #[
  (1, 6, 8, 15),
  (1, 6, 8, 17),
  (1, 6, 8, 18),
  (1, 6, 9, 11),
  (1, 6, 9, 12),
  (1, 6, 9, 14),
  (1, 6, 9, 15),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 10, 14),
  (1, 6, 10, 15),
  (1, 6, 11, 12),
  (1, 6, 11, 13),
  (1, 6, 11, 14),
  (1, 6, 11, 15),
  (1, 6, 11, 17),
  (1, 6, 11, 18),
  (1, 6, 12, 13),
  (1, 6, 12, 14),
  (1, 6, 12, 17)
]

def keysAtPart13 : Array (Key) := #[
  (1, 6, 12, 18),
  (1, 6, 13, 14),
  (1, 6, 13, 15),
  (1, 6, 14, 17),
  (1, 6, 14, 18),
  (1, 6, 15, 17),
  (1, 6, 15, 18),
  (1, 8, 2, 3),
  (1, 8, 2, 5),
  (1, 8, 2, 7),
  (1, 8, 2, 11),
  (1, 8, 2, 12),
  (1, 8, 2, 14),
  (1, 8, 2, 15),
  (1, 8, 2, 17),
  (1, 8, 2, 18),
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 9),
  (1, 8, 3, 10)
]

def keysAtPart14 : Array (Key) := #[
  (1, 8, 3, 11),
  (1, 8, 3, 13),
  (1, 8, 3, 16),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 11),
  (1, 8, 4, 12),
  (1, 8, 4, 14),
  (1, 8, 4, 15),
  (1, 8, 4, 17),
  (1, 8, 4, 18),
  (1, 8, 5, 6),
  (1, 8, 5, 9),
  (1, 8, 5, 10),
  (1, 8, 5, 11),
  (1, 8, 5, 13),
  (1, 8, 5, 16),
  (1, 8, 6, 7),
  (1, 8, 6, 11),
  (1, 8, 6, 12)
]

def keysAtPart15 : Array (Key) := #[
  (1, 8, 6, 14),
  (1, 8, 6, 15),
  (1, 8, 6, 17),
  (1, 8, 6, 18),
  (1, 8, 7, 9),
  (1, 8, 7, 10),
  (1, 8, 7, 11),
  (1, 8, 7, 13),
  (1, 8, 7, 16),
  (1, 8, 9, 11),
  (1, 8, 9, 12),
  (1, 8, 9, 14),
  (1, 8, 9, 15),
  (1, 8, 9, 17),
  (1, 8, 9, 18),
  (1, 8, 10, 11),
  (1, 8, 10, 12),
  (1, 8, 10, 14),
  (1, 8, 10, 15),
  (1, 8, 10, 17)
]

def keysAtPart16 : Array (Key) := #[
  (1, 8, 10, 18),
  (1, 8, 11, 12),
  (1, 8, 11, 13),
  (1, 8, 11, 14),
  (1, 8, 11, 15),
  (1, 8, 11, 16),
  (1, 8, 11, 17),
  (1, 8, 11, 18),
  (1, 8, 12, 13),
  (1, 8, 12, 16),
  (1, 8, 13, 14),
  (1, 8, 13, 15),
  (1, 8, 13, 17),
  (1, 8, 13, 18),
  (1, 8, 14, 16),
  (1, 8, 15, 16),
  (1, 8, 16, 17),
  (1, 8, 16, 18),
  (1, 11, 0, 3),
  (1, 11, 0, 4)
]

def keysAtPart17 : Array (Key) := #[
  (1, 11, 0, 13),
  (1, 11, 3, 5),
  (1, 11, 3, 7),
  (1, 11, 3, 9),
  (1, 11, 3, 10),
  (1, 11, 3, 13),
  (1, 11, 3, 14),
  (1, 11, 3, 15),
  (1, 11, 3, 17),
  (1, 11, 3, 18),
  (1, 11, 4, 5),
  (1, 11, 4, 7),
  (1, 11, 4, 9),
  (1, 11, 4, 10),
  (1, 11, 4, 13),
  (1, 11, 4, 14),
  (1, 11, 4, 15),
  (1, 11, 4, 17),
  (1, 11, 4, 18),
  (1, 11, 5, 13)
]

def keysAtPart18 : Array (Key) := #[
  (1, 11, 7, 13),
  (1, 11, 10, 13),
  (1, 11, 13, 14),
  (1, 11, 13, 15),
  (1, 11, 13, 17),
  (1, 11, 13, 18),
  (1, 13, 0, 1),
  (1, 13, 0, 11),
  (1, 13, 0, 12),
  (1, 13, 1, 5),
  (1, 13, 1, 6),
  (1, 13, 1, 8),
  (1, 13, 1, 11),
  (1, 13, 1, 12),
  (1, 13, 1, 14),
  (1, 13, 1, 15),
  (1, 13, 1, 16),
  (1, 13, 1, 17),
  (1, 13, 5, 6),
  (1, 13, 5, 8)
]

def keysAtPart19 : Array (Key) := #[
  (1, 13, 5, 11),
  (1, 13, 5, 12),
  (1, 13, 5, 16),
  (1, 13, 6, 11),
  (1, 13, 6, 12),
  (1, 13, 6, 14),
  (1, 13, 6, 15),
  (1, 13, 7, 11),
  (1, 13, 7, 12),
  (1, 13, 8, 11),
  (1, 13, 8, 12),
  (1, 13, 8, 14),
  (1, 13, 8, 15),
  (1, 13, 11, 12),
  (1, 13, 11, 14),
  (1, 13, 11, 15),
  (1, 13, 11, 16),
  (1, 13, 11, 17),
  (1, 13, 11, 18),
  (1, 13, 12, 14)
]

def keysAtPart20 : Array (Key) := #[
  (1, 13, 12, 15),
  (1, 13, 12, 16),
  (1, 13, 12, 17),
  (1, 13, 12, 18),
  (1, 13, 14, 16),
  (1, 13, 15, 16),
  (1, 16, 0, 1),
  (1, 16, 0, 3),
  (1, 16, 0, 5),
  (1, 16, 0, 11),
  (1, 16, 0, 12),
  (1, 16, 0, 14),
  (1, 16, 0, 15),
  (1, 16, 1, 2),
  (1, 16, 1, 4),
  (1, 16, 1, 10),
  (1, 16, 1, 13),
  (1, 16, 1, 14),
  (1, 16, 1, 15),
  (1, 16, 1, 17)
]

def keysAtPart21 : Array (Key) := #[
  (1, 16, 1, 18),
  (1, 16, 2, 3),
  (1, 16, 2, 5),
  (1, 16, 2, 11),
  (1, 16, 2, 12),
  (1, 16, 2, 14),
  (1, 16, 2, 15),
  (1, 16, 3, 4),
  (1, 16, 3, 9),
  (1, 16, 3, 10),
  (1, 16, 3, 13),
  (1, 16, 3, 14),
  (1, 16, 3, 15),
  (1, 16, 3, 17),
  (1, 16, 3, 18),
  (1, 16, 4, 5),
  (1, 16, 4, 11),
  (1, 16, 4, 12),
  (1, 16, 4, 14),
  (1, 16, 4, 15)
]

def keysAtPart22 : Array (Key) := #[
  (1, 16, 5, 9),
  (1, 16, 5, 10),
  (1, 16, 5, 13),
  (1, 16, 5, 17),
  (1, 16, 5, 18),
  (1, 16, 9, 11),
  (1, 16, 9, 12),
  (1, 16, 9, 14),
  (1, 16, 9, 15),
  (1, 16, 10, 11),
  (1, 16, 10, 12),
  (1, 16, 10, 14),
  (1, 16, 10, 15),
  (1, 16, 11, 13),
  (1, 16, 11, 14),
  (1, 16, 11, 15),
  (1, 16, 11, 17),
  (1, 16, 11, 18),
  (1, 16, 12, 13),
  (1, 16, 12, 17)
]

def keysAtPart23 : Array (Key) := #[
  (1, 16, 12, 18),
  (1, 16, 13, 14),
  (1, 16, 13, 15),
  (1, 16, 14, 17),
  (1, 16, 14, 18),
  (1, 16, 15, 17),
  (1, 16, 15, 18),
  (2, 80218, 0, 0),
  (2, 72042, 0, 0),
  (2, 514474, 0, 0),
  (2, 448683, 0, 0),
  (2, 88442, 0, 0),
  (2, 55722, 0, 0),
  (2, 252328, 0, 0),
  (2, 14364, 0, 0),
  (2, 522744, 0, 0),
  (2, 520699, 0, 0),
  (2, 14362, 0, 0),
  (2, 252330, 0, 0),
  (2, 508395, 0, 0)
]

def keysAtPart24 : Array (Key) := #[
  (2, 508393, 0, 0),
  (2, 446633, 0, 0),
  (2, 512424, 0, 0),
  (2, 456873, 0, 0),
  (2, 450729, 0, 0),
  (2, 456877, 0, 0),
  (2, 516602, 0, 0),
  (2, 72024, 0, 0),
  (2, 6170, 0, 0),
  (2, 4120, 0, 0),
  (2, 86376, 0, 0),
  (2, 446635, 0, 0),
  (2, 88424, 0, 0),
  (2, 449709, 0, 0),
  (2, 522748, 0, 0),
  (2, 252392, 0, 0),
  (2, 514536, 0, 0),
  (2, 67930, 0, 0),
  (2, 71786, 0, 0),
  (2, 72026, 0, 0)
]

def keysAtPart25 : Array (Key) := #[
  (2, 6506, 0, 0),
  (2, 512488, 0, 0),
  (2, 53352, 0, 0),
  (2, 49256, 0, 0),
  (2, 12316, 0, 0),
  (2, 448936, 0, 0),
  (2, 446637, 0, 0),
  (2, 448681, 0, 0),
  (2, 442553, 0, 0),
  (2, 447661, 0, 0),
  (2, 508410, 0, 0),
  (2, 121258, 0, 0),
  (2, 120936, 0, 0),
  (2, 24, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))))) else (if i < 380 then (if i < 320 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0))) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)))) else (if i < 440 then (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))) else (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(277, 311), (291, 315), (297, 319), (298, 327), (299, 329), (300, 333), (301, 335), (302, 339), (303, 341), (470, 0)],
  [(279, 311), (293, 315), (305, 319), (315, 327), (316, 329), (317, 333), (318, 335), (319, 339), (320, 341), (470, 0)],
  [(278, 311), (292, 315), (304, 319), (309, 327), (310, 329), (311, 333), (312, 335), (313, 339), (314, 341), (470, 0)],
  [(207, 231), (221, 235), (233, 239), (241, 245), (255, 251), (259, 253), (263, 257), (265, 259), (511, 0)],
  [(517, 263), (500, 176), (185, 181), (186, 183), (503, 0)],
  [(518, 158), (129, 153), (147, 157), (150, 167), (152, 171), (153, 173), (155, 177), (156, 179), (157, 181), (158, 183), (159, 185), (160, 187), (161, 189), (513, 0)],
  [(276, 311), (283, 315), (284, 319), (285, 327), (286, 329), (287, 333), (288, 335), (289, 339), (290, 341), (470, 0)],
  [(376, 497), (396, 517), (401, 519), (488, 0)],
  [(507, 8), (508, 22), (11, 0)],
  [(522, 32), (14, 9), (29, 23), (480, 0)],
  [(523, 20), (10, 9), (26, 33), (493, 0)],
  [(524, 12), (8, 9), (15, 21), (16, 23), (480, 0)],
  [(510, 64), (49, 45), (61, 49), (65, 53), (76, 67), (78, 73), (79, 75), (525, 24), (12, 9), (17, 13), (31, 33), (493, 0)],
  [(58, 47), (64, 51), (67, 55), (70, 57), (73, 59), (79, 65), (80, 71), (491, 0)],
  [(5, 5), (12, 9), (17, 13), (21, 17), (24, 21), (27, 23), (30, 27), (31, 33), (481, 0)],
  [(515, 325), (516, 323), (520, 313), (267, 309), (280, 327), (281, 331), (490, 0)],
  [(515, 325), (516, 323), (520, 313), (271, 309), (321, 327), (328, 331), (490, 0)],
  [(295, 315), (330, 333), (491, 0)],
  [(515, 325), (516, 323), (520, 313), (529, 311), (530, 329), (531, 331), (492, 308), (268, 315), (272, 333), (491, 0)],
  [(515, 325), (516, 323), (520, 313), (273, 309), (331, 331), (495, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(515, 325), (516, 323), (520, 313), (533, 335), (532, 338), (274, 309), (332, 331), (495, 0)],
  [(515, 325), (516, 323), (520, 313), (275, 309), (333, 331), (496, 0)],
  [(515, 325), (516, 323), (520, 313), (50, 47), (59, 51), (60, 55), (62, 71), (479, 154), (140, 175), (141, 177), (535, 341), (534, 318), (269, 309), (307, 331), (495, 0)],
  [(267, 311), (268, 315), (269, 319), (270, 327), (271, 329), (272, 333), (273, 335), (274, 339), (275, 341), (470, 0)],
  [(366, 497), (367, 517), (368, 519), (488, 0)],
  [(91, 79), (100, 85), (108, 89), (114, 93), (116, 99), (121, 101), (126, 109), (467, 0)],
  [(515, 325), (516, 323), (537, 309), (539, 105), (84, 85), (85, 87), (86, 89), (87, 91), (88, 93), (89, 99), (90, 101), (92, 107), (93, 109), (94, 111), (95, 113), (475, 0)],
  [(128, 155), (129, 159), (130, 169), (131, 175), (132, 177), (133, 185), (468, 0)],
  [(540, 79), (541, 153), (134, 157), (138, 171), (139, 173), (146, 189), (477, 0)],
  [(540, 79), (541, 153), (542, 155), (468, 176), (149, 157), (174, 171), (176, 173), (189, 189), (477, 0)],
  [(136, 155), (150, 159), (162, 169), (163, 175), (164, 177), (165, 185), (468, 0)],
  [(541, 153), (544, 167), (40, 39), (74, 63), (77, 69), (526, 0)],
  [(406, 611), (407, 615), (408, 619), (409, 631), (410, 633), (411, 637), (412, 639), (472, 0)],
  [(369, 497), (378, 507), (379, 511), (380, 517), (381, 519), (382, 527), (499, 0)],
  [(374, 497), (385, 507), (391, 511), (394, 517), (399, 519), (404, 527), (499, 0)],
  [(413, 611), (421, 615), (422, 619), (423, 631), (424, 633), (425, 637), (426, 639), (472, 0)],
  [(547, 505), (548, 523), (375, 497), (386, 507), (392, 511), (395, 517), (400, 519), (405, 527), (471, 0)],
  [(282, 311), (296, 315), (308, 319), (325, 327), (329, 329), (334, 333), (335, 335), (336, 339), (337, 341), (470, 0)],
  [(541, 153), (544, 167), (547, 505), (548, 523), (550, 525), (479, 46), (510, 38), (34, 0)],
  [(539, 105), (6, 5), (13, 9), (18, 13), (22, 17), (25, 21), (32, 33), (483, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(547, 505), (548, 523), (550, 525), (552, 64), (545, 0)],
  [(541, 153), (544, 167), (48, 45), (53, 47), (72, 65), (474, 0)],
  [(541, 153), (544, 167), (555, 59), (552, 56), (47, 45), (52, 47), (474, 0)],
  [(539, 105), (81, 77), (96, 87), (97, 91), (98, 99), (99, 101), (101, 107), (102, 111), (103, 113), (483, 0)],
  [(540, 79), (102, 85), (109, 89), (115, 93), (119, 99), (124, 101), (127, 109), (467, 0)],
  [(515, 325), (516, 323), (33, 45), (34, 47), (35, 49), (36, 51), (37, 53), (38, 55), (39, 63), (40, 65), (41, 67), (42, 69), (43, 71), (44, 73), (45, 75), (494, 0)],
  [(145, 155), (160, 159), (171, 169), (182, 175), (188, 177), (192, 185), (468, 0)],
  [(281, 311), (295, 315), (307, 319), (322, 327), (328, 329), (330, 333), (331, 335), (332, 339), (333, 341), (470, 0)],
  [(544, 167), (560, 187), (96, 85), (104, 99), (105, 101), (543, 0)],
  [(539, 105), (540, 79), (558, 111), (559, 39), (99, 85), (105, 87), (107, 89), (111, 91), (113, 93), (122, 107), (123, 109), (125, 113), (486, 0)],
  [(539, 105), (540, 79), (544, 167), (558, 111), (560, 187), (562, 87), (543, 98), (82, 77), (106, 89), (110, 91), (112, 93), (117, 107), (118, 109), (120, 113), (476, 0)],
  [(528, 25), (541, 153), (544, 167), (560, 187), (554, 16), (9, 9), (19, 21), (20, 23), (480, 0)],
  [(541, 153), (544, 167), (558, 111), (559, 39), (560, 187), (468, 176), (149, 157), (174, 171), (176, 173), (184, 179), (185, 181), (186, 183), (189, 189), (562, 87), (489, 518), (521, 527), (538, 495), (555, 59), (373, 497), (384, 507), (388, 509), (390, 511), (402, 529), (403, 531), (556, 64), (49, 45), (61, 49), (65, 53), (69, 57), (76, 67), (77, 69), (78, 73), (79, 75), (563, 101), (564, 84), (81, 77), (97, 91), (98, 99), (101, 107), (103, 113), (553, 27), (565, 4), (0, 9), (1, 13), (2, 17), (7, 33), (493, 0)],
  [(559, 39), (49, 45), (61, 49), (65, 53), (72, 59), (74, 63), (76, 67), (77, 69), (78, 73), (79, 75), (493, 0)],
  [(515, 325), (516, 323), (520, 313), (537, 309), (541, 153), (544, 167), (559, 39), (560, 187), (561, 331), (0, 9), (1, 13), (2, 17), (3, 21), (7, 33), (566, 174), (567, 65), (173, 171), (175, 173), (177, 177), (179, 181), (180, 183), (183, 189), (501, 326), (555, 59), (280, 311), (294, 315), (306, 319), (321, 329), (323, 333), (324, 335), (326, 339), (327, 341), (479, 46), (536, 49), (527, 75), (46, 45), (51, 53), (55, 67), (56, 69), (57, 73), (485, 0)],
  [(528, 25), (541, 153), (544, 167), (560, 187), (26, 21), (29, 23), (480, 0)],
  [(541, 153), (544, 167), (560, 187), (377, 497), (397, 517), (402, 519), (488, 0)],
  [(560, 187), (367, 495), (383, 507), (387, 509), (389, 511), (396, 527), (397, 529), (398, 531), (566, 174), (173, 171), (175, 173), (179, 181), (180, 183), (183, 189), (554, 58), (555, 0)],
  [(541, 153), (544, 167), (560, 187), (566, 174), (571, 517), (148, 157), (173, 171), (175, 173), (178, 179), (179, 181), (180, 183), (183, 189), (488, 518), (521, 527), (538, 495), (555, 59), (570, 529), (384, 507), (388, 509), (390, 511), (403, 531), (554, 0)],
  [(541, 153), (544, 167), (560, 187), (47, 45), (52, 47), (68, 63), (69, 65), (474, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(528, 25), (541, 153), (544, 167), (560, 187), (566, 174), (173, 171), (175, 173), (179, 181), (180, 183), (183, 189), (573, 57), (568, 5), (572, 16), (9, 9), (19, 21), (20, 23), (480, 0)],
  [(528, 25), (539, 105), (540, 79), (541, 153), (544, 167), (558, 111), (560, 187), (6, 5), (13, 9), (18, 13), (22, 17), (25, 21), (28, 23), (32, 33), (557, 85), (477, 98), (82, 77), (104, 87), (110, 91), (117, 107), (120, 113), (484, 0)],
  [(515, 325), (516, 323), (520, 313), (537, 309), (541, 153), (544, 167), (560, 187), (561, 331), (566, 174), (148, 157), (173, 171), (175, 173), (177, 177), (178, 179), (179, 181), (180, 183), (183, 189), (501, 326), (521, 527), (555, 59), (573, 57), (294, 315), (306, 319), (323, 333), (324, 335), (326, 339), (327, 341), (563, 101), (575, 27), (574, 496), (370, 507), (371, 511), (372, 517), (373, 519), (487, 0)],
  [(528, 25), (541, 153), (544, 167), (560, 187), (569, 33), (480, 22), (507, 12), (16, 0)],
  [(528, 25), (547, 505), (548, 523), (550, 525), (577, 8), (8, 13), (11, 23), (14, 33), (508, 0)],
  [(280, 311), (294, 315), (306, 319), (321, 329), (323, 333), (324, 335), (326, 339), (327, 341), (491, 0)],
  [(195, 229), (202, 231), (209, 233), (216, 237), (217, 247), (218, 249), (219, 251), (220, 255), (519, 0)],
  [(514, 317), (515, 325), (516, 323), (517, 263), (520, 313), (537, 309), (561, 331), (580, 235), (482, 238), (196, 229), (203, 231), (210, 233), (223, 237), (229, 247), (230, 249), (231, 251), (232, 255), (519, 0)],
  [(517, 263), (200, 229), (205, 231), (214, 233), (227, 237), (245, 247), (249, 249), (253, 251), (261, 255), (503, 0)],
  [(517, 263), (582, 257), (581, 258), (201, 229), (206, 231), (215, 233), (228, 237), (246, 247), (250, 249), (254, 251), (262, 255), (503, 0)],
  [(541, 153), (544, 167), (560, 187), (338, 425), (339, 427), (504, 0)],
  [(541, 153), (544, 167), (560, 187), (346, 425), (355, 427), (362, 445), (504, 0)],
  [(339, 419), (350, 429), (351, 433), (352, 437), (353, 439), (354, 445), (355, 447), (356, 449), (357, 453), (358, 455), (497, 0)],
  [(541, 153), (544, 167), (560, 187), (586, 427), (584, 419), (585, 447), (504, 424), (341, 429), (342, 433), (343, 437), (344, 439), (347, 449), (348, 453), (349, 455), (497, 0)],
  [(1, 5), (15, 21), (578, 0)],
  [(10, 9), (23, 23), (26, 33), (585, 447), (587, 444), (340, 419), (345, 425), (359, 429), (360, 433), (361, 439), (363, 449), (364, 453), (365, 455), (509, 0)],
  [(515, 325), (516, 323), (520, 313), (537, 309), (541, 153), (544, 167), (560, 187), (561, 331), (576, 62), (54, 47), (63, 51), (66, 55), (68, 57), (71, 59), (74, 65), (75, 71), (579, 327), (501, 176), (149, 157), (174, 171), (176, 173), (177, 175), (184, 179), (585, 447), (489, 518), (521, 527), (538, 495), (570, 529), (373, 497), (384, 507), (388, 509), (390, 511), (393, 517), (403, 531), (587, 444), (588, 13), (340, 419), (345, 425), (359, 429), (360, 433), (363, 449), (364, 453), (365, 455), (589, 21), (578, 4), (0, 9), (4, 23), (7, 33), (506, 0)],
  [(528, 25), (541, 153), (544, 167), (560, 187), (590, 16), (2, 5), (9, 9), (19, 21), (20, 23), (480, 0)],
  [(515, 325), (516, 323), (520, 313), (528, 25), (537, 309), (539, 105), (544, 167), (558, 111), (560, 187), (561, 331), (576, 62), (591, 26), (54, 47), (63, 51), (66, 55), (68, 57), (71, 59), (74, 65), (75, 71), (6, 5), (13, 9), (18, 13), (22, 17), (25, 21), (28, 23), (32, 33), (579, 327), (501, 176), (149, 157), (174, 171), (176, 173), (177, 175), (575, 100), (562, 87), (83, 77), (111, 91), (122, 107), (125, 113), (484, 0)],
  [(146, 155), (161, 159), (172, 169), (183, 175), (189, 177), (193, 185), (468, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(541, 153), (544, 167), (560, 187), (593, 189), (592, 158), (147, 157), (152, 171), (153, 173), (155, 177), (156, 179), (513, 0)],
  [(143, 155), (158, 159), (169, 169), (180, 175), (186, 177), (191, 185), (468, 0)],
  [(595, 183), (594, 180), (157, 159), (185, 177), (468, 0)],
  [(593, 189), (595, 183), (596, 174), (154, 159), (179, 181), (592, 0)],
  [(515, 325), (516, 323), (520, 313), (537, 309), (544, 167), (560, 187), (561, 331), (593, 189), (595, 183), (597, 154), (135, 159), (140, 175), (141, 177), (142, 181), (496, 0)],
  [(595, 183), (239, 245), (258, 253), (264, 265), (582, 0)],
  [(517, 263), (595, 183), (201, 229), (206, 231), (215, 233), (228, 237), (240, 245), (246, 247), (250, 249), (254, 251), (262, 255), (266, 265), (502, 0)],
  [(517, 263), (595, 183), (599, 257), (469, 238), (210, 233), (223, 237), (229, 247), (230, 249), (232, 255), (503, 0)],
  [(517, 263), (198, 229), (212, 233), (225, 237), (243, 247), (247, 249), (252, 255), (253, 257), (254, 259), (256, 265), (598, 184), (144, 155), (159, 159), (181, 175), (187, 177), (500, 0)],
  [(514, 317), (515, 325), (516, 323), (517, 263), (520, 313), (537, 309), (561, 331), (595, 183), (598, 184), (602, 251), (144, 155), (159, 159), (181, 175), (187, 177), (190, 181), (582, 257), (583, 326), (600, 259), (327, 341), (601, 230), (473, 238), (203, 0)],
  [(517, 263), (595, 183), (199, 229), (204, 231), (213, 233), (226, 237), (237, 245), (244, 247), (248, 249), (251, 251), (257, 255), (260, 265), (502, 0)],
  [(598, 184), (144, 155), (159, 159), (181, 175), (187, 177), (190, 181), (599, 257), (600, 259), (604, 253), (580, 235), (603, 0)],
  [(517, 263), (598, 184), (605, 244), (144, 155), (159, 159), (181, 175), (187, 177), (211, 233), (224, 237), (235, 247), (236, 249), (238, 255), (239, 257), (240, 259), (500, 0)],
  [(517, 263), (602, 251), (606, 228), (194, 231), (195, 235), (196, 239), (197, 245), (199, 253), (200, 257), (201, 259), (469, 0)],
  [(517, 263), (602, 251), (607, 264), (208, 231), (222, 235), (234, 239), (242, 245), (260, 253), (264, 257), (266, 259), (478, 0)],
  [(546, 609), (549, 613), (608, 168), (436, 617), (445, 627), (449, 629), (453, 635), (454, 637), (455, 639), (456, 643), (457, 645), (137, 155), (151, 159), (166, 175), (167, 177), (170, 185), (498, 0)],
  [(609, 631), (414, 611), (427, 615), (435, 619), (437, 633), (438, 637), (439, 639), (472, 0)],
  [(546, 609), (549, 613), (608, 168), (610, 617), (428, 627), (429, 629), (430, 635), (431, 637), (432, 639), (433, 643), (434, 645), (137, 155), (151, 159), (166, 175), (167, 177), (170, 185), (498, 0)],
  [(609, 631), (611, 615), (415, 611), (441, 619), (450, 633), (451, 637), (452, 639), (472, 0)],
  [(546, 609), (549, 613), (595, 183), (608, 168), (610, 617), (612, 629), (417, 611), (447, 627), (461, 635), (463, 643), (464, 645), (151, 159), (166, 175), (167, 177), (168, 181), (170, 185), (512, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(609, 631), (611, 615), (613, 637), (416, 611), (442, 619), (458, 633), (462, 639), (472, 0)],
  [(514, 317), (515, 325), (516, 323), (520, 313), (537, 309), (546, 609), (549, 613), (551, 337), (561, 331), (608, 168), (609, 631), (610, 617), (611, 615), (612, 629), (613, 637), (614, 635), (137, 155), (151, 159), (166, 175), (167, 177), (170, 185), (505, 618), (498, 626), (440, 0)],
  [(546, 609), (549, 613), (595, 183), (608, 168), (610, 617), (612, 629), (614, 635), (418, 611), (448, 627), (465, 643), (466, 645), (151, 159), (166, 175), (167, 177), (168, 181), (170, 185), (512, 0)],
  [(546, 609), (549, 613), (608, 168), (610, 617), (612, 629), (613, 637), (614, 635), (616, 639), (137, 155), (151, 159), (166, 175), (167, 177), (170, 185), (615, 632), (498, 626), (446, 0)],
  [(609, 631), (611, 615), (613, 637), (616, 639), (420, 611), (444, 619), (460, 633), (472, 0)],
  [(609, 631), (611, 615), (613, 637), (616, 639), (618, 645), (617, 642), (419, 611), (443, 619), (459, 633), (472, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 574 then (if i < 534 then hintsAtPart0[i-514]?.getD [] else (if i < 554 then hintsAtPart1[i-534]?.getD [] else hintsAtPart2[i-554]?.getD [])) else (if i < 594 then hintsAtPart3[i-574]?.getD [] else (if i < 614 then hintsAtPart4[i-594]?.getD [] else hintsAtPart5[i-614]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (514+i)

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
theorem allSeedsChunk512 : (List.range' 512 2).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 514) : testSeed i = true := by
  have partition : List.range 514 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 2) := by decide +kernel
  have all : (List.range 514).all testSeed = true := by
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
theorem allRupChunk96 : (List.range' 96 10).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 106) : testRup i = true := by
  have partition : List.range 106 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 10) := by decide +kernel
  have all : (List.range 106).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 514 619 allSeeds
  · intro j lo hi
    have check := allRup (j-514) (by omega)
    have e : 514+(j-514) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30663_aux

theorem PEqualNP.Outside.L_lib_30663 :
    let N : List (List ℕ) := [[1, 9], [2, 11], [3, 13], [4, 5], [5, 6], [6, 14], [7, 16], [8, 17], [0, 1], [1, 10], [1, 2], [2, 12], [2, 3], [3, 4], [6, 15], [6, 7], [7, 8], [8, 18], [0, 8]]
    ∀ M : List (List ℕ), M.length = 19 →
      (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 9 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30663_aux.verified M hM
