import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29959_aux
def base : List (List ℕ) := [[1, 2], [2, 3], [3, 10], [4, 11], [5, 6], [0, 7], [5, 13], [0, 8], [1, 9], [0, 1], [3, 4], [4, 12], [4, 6], [0, 5]]
def n : ℕ := 14
def s : ℕ := 5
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
  [7, 9],
  [7, 11],
  [7, 15],
  [7, 17],
  [7, 21],
  [9, 11],
  [9, 15],
  [9, 17],
  [9, 19],
  [9, 21],
  [9, 23],
  [9, 27],
  [11, 13],
  [11, 19],
  [11, 21],
  [11, 23],
  [11, 25],
  [11, 27],
  [13, 15],
  [13, 17]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [15, 19],
  [15, 21],
  [15, 23],
  [15, 25],
  [15, 27],
  [17, 19],
  [17, 21],
  [17, 23],
  [17, 25],
  [17, 27],
  [19, 21],
  [21, 23],
  [21, 27],
  [29, 37],
  [29, 39],
  [29, 41],
  [29, 43],
  [29, 45],
  [29, 47],
  [29, 49]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [29, 51],
  [29, 53],
  [29, 55],
  [37, 47],
  [37, 55],
  [39, 41],
  [39, 47],
  [39, 51],
  [39, 53],
  [39, 55],
  [41, 47],
  [41, 49],
  [41, 51],
  [41, 53],
  [41, 55],
  [43, 47],
  [47, 49],
  [47, 51],
  [47, 53],
  [47, 55]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [49, 51],
  [49, 53],
  [49, 55],
  [51, 53],
  [51, 55],
  [53, 55],
  [57, 59],
  [57, 65],
  [57, 67],
  [57, 71],
  [57, 73],
  [59, 65],
  [59, 67],
  [59, 69],
  [59, 71],
  [59, 73],
  [59, 75],
  [59, 79],
  [59, 81],
  [59, 83]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [65, 69],
  [65, 75],
  [65, 79],
  [65, 81],
  [65, 83],
  [67, 69],
  [67, 75],
  [67, 79],
  [67, 81],
  [67, 83],
  [69, 71],
  [69, 73],
  [71, 75],
  [71, 79],
  [71, 81],
  [71, 83],
  [73, 75],
  [73, 79],
  [73, 81],
  [73, 83]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [85, 87],
  [85, 95],
  [85, 97],
  [85, 99],
  [85, 101],
  [85, 105],
  [85, 109],
  [85, 111],
  [87, 89],
  [87, 97],
  [87, 103],
  [87, 105],
  [87, 109],
  [87, 111],
  [89, 95],
  [89, 99],
  [89, 101],
  [95, 97],
  [95, 103],
  [95, 105]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [95, 109],
  [95, 111],
  [97, 99],
  [97, 101],
  [99, 103],
  [99, 105],
  [99, 109],
  [99, 111],
  [101, 103],
  [101, 105],
  [101, 109],
  [101, 111],
  [105, 109],
  [169, 171],
  [169, 175],
  [169, 183],
  [169, 185],
  [169, 191],
  [171, 173],
  [171, 177]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [171, 189],
  [173, 175],
  [173, 183],
  [173, 185],
  [173, 191],
  [175, 177],
  [175, 189],
  [177, 183],
  [177, 185],
  [177, 191],
  [183, 189],
  [185, 189],
  [189, 191],
  [225, 229],
  [225, 231],
  [225, 233],
  [225, 237],
  [225, 245],
  [225, 247],
  [225, 249]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [225, 251],
  [229, 231],
  [229, 237],
  [229, 247],
  [229, 249],
  [229, 251],
  [231, 245],
  [237, 245],
  [245, 247],
  [245, 249],
  [245, 251],
  [281, 283],
  [281, 291],
  [281, 295],
  [281, 297],
  [283, 291],
  [283, 293],
  [283, 295],
  [283, 297],
  [283, 299]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [283, 303],
  [283, 305],
  [283, 307],
  [291, 293],
  [291, 297],
  [291, 299],
  [291, 303],
  [291, 305],
  [291, 307],
  [293, 295],
  [293, 297],
  [295, 297],
  [295, 299],
  [295, 303],
  [295, 305],
  [295, 307],
  [297, 299],
  [297, 303],
  [297, 305],
  [297, 307]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [309, 311],
  [309, 319],
  [309, 321],
  [309, 323],
  [309, 325],
  [309, 335],
  [311, 313],
  [311, 321],
  [311, 329],
  [313, 319],
  [313, 323],
  [313, 325],
  [313, 335],
  [319, 321],
  [319, 327],
  [319, 329],
  [321, 323],
  [321, 325],
  [321, 329],
  [321, 335]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [323, 327],
  [323, 329],
  [325, 329],
  [327, 335],
  [329, 335],
  [337, 339],
  [337, 347],
  [337, 351],
  [337, 353],
  [339, 341],
  [339, 355],
  [339, 357],
  [339, 363],
  [341, 347],
  [341, 351],
  [341, 353],
  [347, 355],
  [347, 357],
  [347, 363],
  [351, 355]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [351, 357],
  [351, 363],
  [353, 355],
  [353, 357],
  [353, 363],
  [369, 379],
  [369, 381],
  [373, 379],
  [373, 381],
  [379, 385],
  [381, 385],
  [58, 64, 66, 68, 70, 72, 78, 80, 82],
  [8, 10, 14, 16, 20],
  [282, 290, 294, 296, 302],
  [368, 372, 378, 384],
  [16, 18, 20, 280, 290, 292, 294, 302, 304, 306],
  [8, 10, 14, 16, 56, 68, 74, 78, 80, 82],
  [10, 14, 16, 20, 280, 292, 298, 302, 304, 306],
  [6, 8, 12, 16, 18, 20, 22, 24, 26, 378],
  [368, 372, 384]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [58, 64, 66, 70, 72],
  [282, 290, 294, 296],
  [28, 46, 86, 94, 96, 98, 100, 104, 108, 110],
  [168, 172, 176, 188],
  [28, 40, 46, 50, 52, 54],
  [28, 40, 46, 52, 54, 86, 94, 98, 100, 104],
  [28, 40, 46, 48, 54, 86, 94, 98, 100, 108],
  [84, 88, 96, 102, 104, 108, 110],
  [28, 46, 48, 50, 52, 54, 338, 346, 350, 352],
  [336, 340, 354, 356, 362],
  [28, 36, 40, 46, 48, 50, 52, 170, 182, 184],
  [28, 46, 48, 50, 310, 318, 320, 322, 324, 334],
  [170, 174, 182, 184, 190, 308, 312, 320, 326, 328],
  [28, 36, 38, 40, 42, 48, 50, 52, 54],
  [308, 312, 318, 320, 328, 334],
  [224, 230, 236, 246, 248, 250],
  [36, 38, 40, 42, 44, 48, 50, 52, 54, 224],
  [18, 56, 64, 66, 68, 70, 72, 78, 80, 82, 228],
  [18, 20, 228, 244, 280, 290, 292, 294, 296, 302, 304, 306],
  [28, 40, 46, 48, 50, 54, 310, 318, 322, 324]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [6, 8, 12, 18, 20, 22, 24, 26, 228, 230, 232, 236, 244, 246, 248, 250, 378, 380],
  [19],
  [245],
  [378, 8, 20, 230, 26, 6, 12, 236, 246, 248, 250, 22, 24],
  [379],
  [27],
  [59, 228],
  [229],
  [299, 20],
  [75],
  [82, 80, 78, 68, 10, 14, 16, 8],
  [283, 20],
  [303],
  [305],
  [29, 38, 42, 40, 48, 50, 52, 36, 224],
  [39],
  [183],
  [185],
  [171],
  [46, 40, 50, 52, 28]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [40, 50, 28, 52],
  [309, 50, 28, 46, 48],
  [323, 190, 174],
  [329, 320, 28, 50, 46, 48, 322],
  [335, 190, 174],
  [312, 308, 174, 190, 320, 328],
  [48, 328, 50, 46, 320, 174, 190, 28],
  [49],
  [47],
  [329, 50, 28],
  [40, 310, 50, 28, 318, 322, 324],
  [175],
  [191],
  [353],
  [339],
  [351],
  [347],
  [50, 28],
  [101],
  [85, 28]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [98, 94, 104, 28],
  [99],
  [7],
  [79],
  [81],
  [29, 224],
  [104, 28],
  [28],
  [17],
  [23],
  [15],
  [20, 8],
  [83],
  [69],
  [8],
  [297],
  [281],
  [295],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 3, 4),
  (1, 0, 3, 5),
  (1, 0, 3, 7),
  (1, 0, 3, 8),
  (1, 0, 3, 10),
  (1, 0, 4, 5),
  (1, 0, 4, 7),
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 4, 13),
  (1, 0, 5, 6),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 5, 11),
  (1, 0, 5, 12),
  (1, 0, 5, 13),
  (1, 0, 6, 7),
  (1, 0, 6, 8)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 7, 9),
  (1, 0, 7, 10),
  (1, 0, 7, 11),
  (1, 0, 7, 12),
  (1, 0, 7, 13),
  (1, 0, 8, 9),
  (1, 0, 8, 10),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 9, 10),
  (1, 0, 10, 11),
  (1, 0, 10, 13),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 10)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 4, 9),
  (1, 1, 4, 13),
  (1, 1, 5, 6),
  (1, 1, 5, 9),
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 5, 13),
  (1, 1, 6, 9),
  (1, 1, 6, 10),
  (1, 1, 6, 11),
  (1, 1, 6, 12),
  (1, 1, 6, 13),
  (1, 1, 7, 9),
  (1, 1, 9, 10),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 9, 13)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 10, 11),
  (1, 1, 10, 12),
  (1, 1, 10, 13),
  (1, 1, 11, 12),
  (1, 1, 11, 13),
  (1, 1, 12, 13),
  (1, 2, 0, 1),
  (1, 2, 0, 4),
  (1, 2, 0, 5),
  (1, 2, 0, 7),
  (1, 2, 0, 8),
  (1, 2, 1, 4),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 13)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 4, 6),
  (1, 2, 4, 9),
  (1, 2, 4, 11),
  (1, 2, 4, 12),
  (1, 2, 4, 13),
  (1, 2, 5, 6),
  (1, 2, 5, 9),
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 7, 9),
  (1, 2, 7, 11),
  (1, 2, 7, 12),
  (1, 2, 7, 13),
  (1, 2, 8, 9),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 8, 13)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 0, 1),
  (1, 3, 0, 5),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 10),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 1, 2),
  (1, 3, 1, 6),
  (1, 3, 1, 9),
  (1, 3, 1, 10),
  (1, 3, 1, 12),
  (1, 3, 1, 13),
  (1, 3, 2, 5),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 5, 6),
  (1, 3, 5, 9),
  (1, 3, 5, 10)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 5, 12),
  (1, 3, 5, 13),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 8, 9),
  (1, 3, 8, 10),
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 10, 12),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 7),
  (1, 6, 0, 8),
  (1, 6, 0, 11),
  (1, 6, 1, 2),
  (1, 6, 1, 4)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 1, 10),
  (1, 6, 2, 3),
  (1, 6, 2, 7),
  (1, 6, 2, 8),
  (1, 6, 2, 11),
  (1, 6, 3, 4),
  (1, 6, 3, 10),
  (1, 6, 4, 7),
  (1, 6, 4, 8),
  (1, 6, 4, 11),
  (1, 6, 7, 10),
  (1, 6, 8, 10),
  (1, 6, 10, 11),
  (1, 8, 0, 2),
  (1, 8, 0, 3),
  (1, 8, 0, 4),
  (1, 8, 0, 6),
  (1, 8, 0, 10),
  (1, 8, 0, 11),
  (1, 8, 0, 12)
]

def keysAtPart8 : Array (Key) := #[
  (1, 8, 0, 13),
  (1, 8, 2, 3),
  (1, 8, 2, 6),
  (1, 8, 2, 11),
  (1, 8, 2, 12),
  (1, 8, 2, 13),
  (1, 8, 3, 10),
  (1, 8, 6, 10),
  (1, 8, 10, 11),
  (1, 8, 10, 12),
  (1, 8, 10, 13),
  (1, 10, 0, 1),
  (1, 10, 0, 5),
  (1, 10, 0, 7),
  (1, 10, 0, 8),
  (1, 10, 1, 5),
  (1, 10, 1, 6),
  (1, 10, 1, 7),
  (1, 10, 1, 8),
  (1, 10, 1, 9)
]

def keysAtPart9 : Array (Key) := #[
  (1, 10, 1, 11),
  (1, 10, 1, 12),
  (1, 10, 1, 13),
  (1, 10, 5, 6),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 7, 8),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 8, 9),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13)
]

def keysAtPart10 : Array (Key) := #[
  (1, 11, 0, 1),
  (1, 11, 0, 5),
  (1, 11, 0, 6),
  (1, 11, 0, 7),
  (1, 11, 0, 8),
  (1, 11, 0, 13),
  (1, 11, 1, 2),
  (1, 11, 1, 6),
  (1, 11, 1, 10),
  (1, 11, 2, 5),
  (1, 11, 2, 7),
  (1, 11, 2, 8),
  (1, 11, 2, 13),
  (1, 11, 5, 6),
  (1, 11, 5, 9),
  (1, 11, 5, 10),
  (1, 11, 6, 7),
  (1, 11, 6, 8),
  (1, 11, 6, 10),
  (1, 11, 6, 13)
]

def keysAtPart11 : Array (Key) := #[
  (1, 11, 7, 9),
  (1, 11, 7, 10),
  (1, 11, 8, 10),
  (1, 11, 9, 13),
  (1, 11, 10, 13),
  (1, 12, 0, 1),
  (1, 12, 0, 5),
  (1, 12, 0, 7),
  (1, 12, 0, 8),
  (1, 12, 1, 2),
  (1, 12, 1, 9),
  (1, 12, 1, 10),
  (1, 12, 1, 13),
  (1, 12, 2, 5),
  (1, 12, 2, 7),
  (1, 12, 2, 8),
  (1, 12, 5, 9),
  (1, 12, 5, 10),
  (1, 12, 5, 13),
  (1, 12, 7, 9)
]

def keysAtPart12 : Array (Key) := #[
  (1, 12, 7, 10),
  (1, 12, 7, 13),
  (1, 12, 8, 9),
  (1, 12, 8, 10),
  (1, 12, 8, 13),
  (1, 13, 2, 7),
  (1, 13, 2, 8),
  (1, 13, 4, 7),
  (1, 13, 4, 8),
  (1, 13, 7, 10),
  (1, 13, 8, 10),
  (2, 15866, 0, 0),
  (2, 1462, 0, 0),
  (2, 2490, 0, 0),
  (2, 1205, 0, 0),
  (2, 14585, 0, 0),
  (2, 438, 0, 0),
  (2, 1446, 0, 0),
  (2, 161, 0, 0),
  (2, 1077, 0, 0)
]

def keysAtPart13 : Array (Key) := #[
  (2, 1466, 0, 0),
  (2, 442, 0, 0),
  (2, 15858, 0, 0),
  (2, 9269, 0, 0),
  (2, 1458, 0, 0),
  (2, 3506, 0, 0),
  (2, 6578, 0, 0),
  (2, 426, 0, 0),
  (2, 498, 0, 0),
  (2, 6570, 0, 0),
  (2, 8610, 0, 0),
  (2, 12786, 0, 0),
  (2, 10666, 0, 0),
  (2, 15613, 0, 0),
  (2, 13429, 0, 0),
  (2, 1460, 0, 0),
  (2, 15868, 0, 0),
  (2, 15865, 0, 0),
  (2, 14841, 0, 0),
  (2, 4530, 0, 0)
]

def keysAtPart14 : Array (Key) := #[
  (2, 417, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 220 then (if i < 180 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))) else (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(8, 9), (13, 11), (20, 15), (25, 17), (30, 21), (252, 0)],
  [(157, 225), (166, 231), (167, 237), (168, 247), (169, 249), (170, 251), (275, 0)],
  [(281, 19), (282, 245), (275, 224), (153, 229), (155, 233), (280, 380), (246, 369), (248, 373), (250, 385), (254, 0)],
  [(245, 369), (247, 373), (249, 385), (259, 0)],
  [(11, 9), (17, 11), (24, 15), (29, 17), (32, 21), (252, 0)],
  [(281, 19), (66, 57), (71, 65), (72, 67), (73, 69), (74, 71), (75, 73), (77, 79), (78, 81), (79, 83), (277, 0)],
  [(153, 225), (161, 231), (162, 237), (163, 247), (164, 249), (165, 251), (275, 0)],
  [(179, 283), (185, 291), (192, 295), (196, 297), (261, 0)],
  [(76, 59), (81, 65), (86, 67), (92, 71), (96, 73), (260, 0)],
  [(287, 229), (289, 75), (286, 59), (256, 56), (67, 65), (68, 67), (69, 71), (70, 73), (251, 0)],
  [(281, 19), (282, 245), (287, 229), (171, 281), (175, 291), (176, 293), (177, 295), (178, 297), (180, 303), (181, 305), (182, 307), (278, 0)],
  [(180, 283), (186, 291), (193, 295), (197, 297), (261, 0)],
  [(292, 303), (181, 283), (187, 291), (194, 295), (198, 297), (253, 0)],
  [(37, 45), (42, 55), (276, 0)],
  [(34, 29), (45, 41), (46, 47), (47, 51), (48, 53), (49, 55), (264, 0)],
  [(135, 169), (142, 173), (147, 177), (150, 189), (263, 0)],
  [(136, 169), (143, 173), (148, 177), (151, 189), (263, 0)],
  [(133, 169), (138, 173), (139, 177), (140, 189), (263, 0)],
  [(296, 183), (297, 185), (298, 171), (264, 54), (44, 37), (62, 49), (270, 0)],
  [(295, 39), (299, 46), (43, 37), (55, 43), (56, 49), (59, 55), (273, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(200, 311), (201, 319), (202, 321), (203, 323), (204, 325), (205, 335), (271, 0)],
  [(296, 183), (297, 185), (298, 171), (203, 309), (210, 313), (216, 321), (220, 327), (221, 329), (272, 0)],
  [(208, 311), (215, 319), (222, 325), (224, 335), (271, 0)],
  [(296, 183), (297, 185), (298, 171), (205, 309), (212, 313), (219, 321), (223, 327), (224, 329), (272, 0)],
  [(296, 183), (297, 185), (298, 171), (304, 335), (272, 326), (274, 318), (214, 0)],
  [(302, 323), (304, 335), (301, 309), (305, 312), (206, 311), (209, 319), (211, 325), (271, 0)],
  [(39, 29), (51, 41), (56, 47), (60, 51), (61, 53), (299, 0)],
  [(38, 29), (50, 41), (57, 51), (58, 53), (300, 0)],
  [(307, 49), (308, 47), (218, 321), (221, 323), (303, 0)],
  [(307, 49), (308, 47), (300, 52), (279, 54), (65, 0)],
  [(134, 169), (141, 173), (145, 177), (146, 189), (263, 0)],
  [(137, 169), (144, 173), (149, 177), (152, 189), (263, 0)],
  [(228, 337), (235, 341), (242, 355), (243, 357), (244, 363), (269, 0)],
  [(225, 337), (229, 341), (230, 355), (231, 357), (232, 363), (269, 0)],
  [(227, 337), (234, 341), (239, 355), (240, 357), (241, 363), (269, 0)],
  [(226, 337), (233, 341), (236, 355), (237, 357), (238, 363), (269, 0)],
  [(307, 49), (308, 47), (311, 175), (312, 191), (313, 353), (314, 339), (315, 351), (316, 347), (309, 329), (302, 323), (306, 320), (207, 311), (213, 319), (217, 325), (310, 40), (53, 53), (54, 55), (268, 0)],
  [(104, 85), (116, 89), (123, 97), (128, 103), (129, 105), (130, 109), (131, 111), (267, 0)],
  [(308, 47), (318, 101), (100, 87), (101, 95), (102, 97), (103, 99), (105, 105), (106, 109), (107, 111), (262, 0)],
  [(308, 47), (318, 101), (317, 50), (319, 85), (52, 41), (63, 53), (64, 55), (265, 86), (108, 89), (109, 97), (110, 103), (112, 109), (113, 111), (267, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(103, 85), (115, 89), (122, 97), (124, 103), (125, 105), (126, 109), (127, 111), (267, 0)],
  [(0, 9), (1, 11), (2, 15), (3, 17), (4, 21), (252, 0)],
  [(77, 59), (82, 65), (87, 67), (93, 71), (97, 73), (260, 0)],
  [(78, 59), (83, 65), (88, 67), (94, 71), (98, 73), (260, 0)],
  [(295, 39), (307, 49), (33, 37), (35, 41), (36, 43), (40, 51), (41, 53), (294, 0)],
  [(321, 99), (319, 85), (320, 94), (114, 89), (117, 97), (118, 103), (120, 109), (121, 111), (267, 0)],
  [(307, 49), (308, 47), (318, 101), (321, 99), (317, 50), (326, 104), (52, 41), (64, 55), (111, 87), (119, 95), (132, 109), (266, 0)],
  [(284, 379), (285, 27), (322, 7), (327, 28), (7, 9), (19, 13), (26, 21), (27, 23), (28, 25), (325, 224), (154, 231), (156, 237), (158, 247), (159, 249), (160, 251), (283, 0)],
  [(328, 17), (10, 9), (15, 11), (22, 15), (31, 21), (252, 0)],
  [(281, 19), (284, 379), (285, 27), (322, 7), (328, 17), (329, 23), (6, 9), (18, 13), (21, 21), (23, 25), (258, 0)],
  [(281, 19), (284, 379), (285, 27), (322, 7), (328, 17), (329, 23), (330, 15), (252, 10), (12, 13), (16, 25), (258, 0)],
  [(79, 59), (84, 65), (89, 67), (95, 71), (99, 73), (260, 0)],
  [(73, 59), (80, 65), (85, 67), (90, 71), (91, 73), (260, 0)],
  [(323, 79), (324, 81), (328, 17), (330, 15), (332, 83), (333, 69), (331, 20), (290, 10), (14, 0)],
  [(281, 19), (292, 303), (293, 305), (328, 17), (334, 8), (174, 281), (184, 291), (190, 293), (191, 295), (199, 307), (9, 21), (255, 0)],
  [(292, 303), (335, 297), (171, 283), (172, 291), (173, 295), (253, 0)],
  [(292, 303), (293, 305), (328, 17), (330, 15), (334, 8), (336, 281), (189, 293), (192, 299), (195, 307), (5, 11), (9, 21), (257, 0)],
  [(292, 303), (293, 305), (328, 17), (330, 15), (334, 8), (335, 297), (336, 281), (337, 295), (5, 11), (9, 21), (288, 299), (291, 283), (253, 290), (183, 293), (188, 307), (257, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 301 then hintsAtPart0[i-281]?.getD [] else (if i < 321 then hintsAtPart1[i-301]?.getD [] else hintsAtPart2[i-321]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (281+i)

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
theorem allSeedsChunk272 : (List.range' 272 9).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 281) : testSeed i = true := by
  have partition : List.range 281 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 9) := by decide +kernel
  have all : (List.range 281).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272]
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
theorem allRupChunk48 : (List.range' 48 10).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 58) : testRup i = true := by
  have partition : List.range 58 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 10) := by decide +kernel
  have all : (List.range 58).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 281 338 allSeeds
  · intro j lo hi
    have check := allRup (j-281) (by omega)
    have e : 281+(j-281) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29959_aux

theorem PEqualNP.Outside.L_lib_29959 :
    let N : List (List ℕ) := [[1, 2], [2, 3], [3, 10], [4, 11], [5, 6], [0, 7], [5, 13], [0, 8], [1, 9], [0, 1], [3, 4], [4, 12], [4, 6], [0, 5]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 9 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29959_aux.verified M hM
