import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29936_aux
def base : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 6], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [0, 6], [0, 1]]
def n : ℕ := 15
def s : ℕ := 9
def t : ℕ := 11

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
  [5, 21],
  [5, 27],
  [7, 9],
  [7, 13],
  [7, 17],
  [7, 19],
  [7, 25],
  [7, 29],
  [9, 11],
  [9, 19],
  [9, 21],
  [9, 27],
  [11, 13],
  [11, 17],
  [11, 23],
  [11, 25],
  [11, 29],
  [13, 19],
  [13, 21]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [13, 27],
  [17, 21],
  [17, 27],
  [19, 21],
  [19, 23],
  [19, 25],
  [19, 27],
  [19, 29],
  [21, 25],
  [21, 29],
  [25, 27],
  [27, 29],
  [31, 45],
  [31, 47],
  [31, 49],
  [37, 45],
  [37, 47],
  [37, 49],
  [39, 45],
  [39, 47]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [41, 45],
  [41, 47],
  [41, 49],
  [43, 45],
  [43, 47],
  [45, 47],
  [45, 49],
  [45, 53],
  [45, 55],
  [45, 57],
  [45, 59],
  [47, 49],
  [47, 53],
  [47, 55],
  [47, 57],
  [47, 59],
  [49, 53],
  [49, 57],
  [61, 63],
  [61, 69]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [61, 73],
  [61, 81],
  [61, 85],
  [61, 89],
  [63, 71],
  [63, 75],
  [63, 77],
  [63, 81],
  [63, 87],
  [69, 71],
  [69, 75],
  [69, 77],
  [69, 81],
  [69, 87],
  [71, 73],
  [71, 81],
  [71, 85],
  [71, 89],
  [73, 75],
  [73, 77]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [73, 81],
  [73, 87],
  [75, 81],
  [75, 85],
  [75, 89],
  [77, 81],
  [77, 85],
  [77, 89],
  [81, 85],
  [81, 87],
  [81, 89],
  [85, 87],
  [87, 89],
  [91, 93],
  [91, 103],
  [91, 109],
  [91, 111],
  [91, 113],
  [91, 115],
  [91, 117]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [91, 119],
  [93, 95],
  [93, 105],
  [93, 107],
  [93, 113],
  [93, 115],
  [93, 117],
  [95, 103],
  [95, 109],
  [95, 111],
  [95, 117],
  [95, 119],
  [103, 105],
  [103, 107],
  [103, 113],
  [103, 115],
  [103, 117],
  [105, 109],
  [105, 111],
  [105, 113]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [105, 115],
  [105, 117],
  [105, 119],
  [107, 109],
  [107, 111],
  [107, 113],
  [107, 115],
  [107, 117],
  [107, 119],
  [109, 113],
  [109, 115],
  [109, 117],
  [111, 113],
  [111, 115],
  [111, 117],
  [113, 117],
  [113, 119],
  [115, 117],
  [115, 119],
  [117, 119]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [151, 153],
  [151, 157],
  [151, 159],
  [151, 169],
  [151, 171],
  [151, 179],
  [153, 155],
  [153, 159],
  [153, 165],
  [153, 167],
  [153, 173],
  [153, 175],
  [155, 157],
  [155, 159],
  [155, 169],
  [155, 171],
  [155, 179],
  [157, 159],
  [157, 165],
  [157, 167]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [157, 175],
  [159, 165],
  [159, 167],
  [159, 169],
  [159, 171],
  [159, 179],
  [165, 169],
  [165, 171],
  [165, 179],
  [167, 169],
  [167, 171],
  [167, 179],
  [169, 173],
  [169, 175],
  [171, 173],
  [171, 175],
  [173, 179],
  [175, 179],
  [215, 231],
  [219, 229]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [219, 231],
  [223, 229],
  [223, 231],
  [229, 231],
  [229, 233],
  [229, 235],
  [229, 239],
  [231, 235],
  [231, 239],
  [241, 243],
  [241, 249],
  [241, 253],
  [241, 261],
  [241, 265],
  [241, 269],
  [243, 247],
  [243, 251],
  [243, 255],
  [243, 267],
  [247, 249]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [247, 253],
  [247, 261],
  [247, 265],
  [247, 269],
  [249, 251],
  [249, 255],
  [249, 267],
  [251, 253],
  [251, 261],
  [251, 265],
  [251, 269],
  [253, 255],
  [253, 267],
  [255, 261],
  [255, 265],
  [255, 269],
  [261, 267],
  [265, 267],
  [267, 269],
  [301, 309]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [301, 311],
  [301, 315],
  [301, 317],
  [301, 319],
  [301, 323],
  [301, 325],
  [301, 327],
  [309, 315],
  [309, 317],
  [311, 315],
  [311, 317],
  [311, 319],
  [311, 323],
  [311, 325],
  [311, 327],
  [313, 317],
  [315, 317],
  [315, 319],
  [315, 323],
  [315, 325]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [315, 327],
  [317, 319],
  [317, 323],
  [317, 325],
  [317, 327],
  [317, 329],
  [319, 323],
  [319, 325],
  [323, 327],
  [325, 327],
  [393, 395],
  [393, 399],
  [393, 405],
  [393, 407],
  [393, 413],
  [393, 415],
  [395, 405],
  [395, 409],
  [395, 411],
  [395, 419]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [399, 405],
  [399, 407],
  [399, 409],
  [399, 411],
  [399, 419],
  [405, 407],
  [405, 409],
  [405, 411],
  [405, 413],
  [405, 415],
  [405, 419],
  [407, 409],
  [407, 411],
  [407, 413],
  [407, 415],
  [407, 419],
  [409, 413],
  [409, 415],
  [411, 413],
  [411, 415]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [413, 419],
  [415, 419],
  [62, 68, 70, 72, 80, 84, 88],
  [394, 398, 404, 406, 412, 414],
  [62, 68, 72, 80, 84, 88],
  [308, 310, 322, 324, 326, 392, 404, 406, 408, 410, 418],
  [36, 38, 40, 52, 54, 56, 392, 404, 406, 408, 418],
  [150, 154, 158, 164, 166, 172, 174],
  [92, 102, 110, 112, 114, 118, 300, 314, 316, 318, 326],
  [112, 114, 150, 152, 154, 156, 164, 166, 168, 170, 178],
  [36, 52, 54, 90, 92, 102, 104, 106, 108, 116, 118],
  [30, 36, 40, 44, 46, 52, 56],
  [18, 30, 36, 38, 40, 42, 46, 52, 54, 56, 58],
  [8, 12, 22, 24, 28, 30, 36, 40, 46, 48, 56],
  [90, 94, 104, 106, 112, 114, 116],
  [152, 158, 168, 170, 178, 300, 310, 314, 316, 322, 324],
  [228, 230, 300, 308, 310, 312, 314, 322, 324, 326, 328],
  [300, 310, 314, 316, 322, 324, 326],
  [60, 68, 70, 72, 74, 76, 80, 84, 86, 242, 268],
  [90, 94, 104, 106, 112, 114, 152, 156, 168, 170, 178]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [310, 314, 316, 318, 326, 392, 398, 410, 412, 414, 418],
  [310, 316, 318, 326, 392, 398, 404, 410, 412, 414, 418],
  [8, 12, 20, 22, 24, 28, 300, 310, 316, 318, 326],
  [12, 16, 18, 28, 30, 36, 38, 40, 52, 54, 56],
  [16, 18, 30, 36, 38, 40, 42, 52, 54, 56, 58],
  [44, 46, 48, 60, 62, 68, 70, 72, 84, 86, 88],
  [48, 60, 62, 68, 70, 72, 74, 76, 84, 86, 88, 260],
  [6, 10, 18, 20, 26, 394, 398, 406, 412, 414, 418],
  [218, 222, 230, 232, 234, 238, 240, 246, 250, 254, 266, 300, 310, 314, 318, 326],
  [30, 36, 40, 44, 52, 54, 56, 218, 222, 228, 238],
  [300, 310, 314, 316, 318, 326],
  [60, 70, 74, 76, 80, 86, 242, 248, 252, 264, 268],
  [60, 70, 74, 80, 86, 214, 218, 222, 228, 234, 238],
  [4, 8, 12, 16, 18, 24, 28, 60, 70, 80, 86],
  [70, 80, 150, 152, 154, 158, 164, 166, 168, 174, 178],
  [92, 102, 108, 110, 118, 300, 314, 316, 322, 324, 326],
  [92, 102, 108, 110, 116, 118, 300, 314, 316, 322, 324],
  [323],
  [326, 314, 300, 316, 310],
  [173, 178, 152, 158, 300, 310, 314, 316]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [179],
  [169],
  [165, 300, 316, 310, 314],
  [153],
  [316, 314, 300, 310, 158, 170],
  [71],
  [228, 86, 80, 60, 74, 300, 310, 314, 324, 326],
  [255, 74, 76, 80, 86, 60],
  [265, 232, 326, 234, 238, 222, 230, 218, 300, 310, 314, 318],
  [267, 74, 76, 80, 86, 60],
  [269, 232, 326, 234, 238, 222, 230, 218, 318, 300, 310, 314],
  [241, 74, 76, 80, 86, 60],
  [249, 232, 326, 234, 238, 222, 230, 218, 318, 314, 300, 310],
  [247, 74, 76, 80, 86, 60],
  [85, 80, 326, 300, 310, 314, 324],
  [80, 72, 68, 326, 300, 310, 314, 324, 62],
  [49],
  [46, 52, 36, 30, 62, 68, 60, 72, 84, 86, 88],
  [53, 62, 68, 60, 72, 84, 86, 88],
  [46, 62, 68, 60, 72, 84, 86, 88]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [326, 300, 230, 310, 228, 314],
  [158, 316, 310, 314, 300, 324],
  [115, 36, 52, 54],
  [300, 314, 114, 316, 310, 112],
  [117, 156, 170],
  [407, 318, 316, 310, 326],
  [409],
  [326, 310, 316, 398, 410, 392, 404, 412, 414, 418],
  [310, 316, 114, 112, 398, 410, 392, 404, 412, 414, 418],
  [316, 92, 112, 114, 102, 110, 118, 398, 410, 392, 404, 412, 414, 418],
  [317, 410, 406, 392, 404, 418],
  [111],
  [103],
  [93],
  [119],
  [228, 68, 30, 36, 62, 52, 60, 72, 84, 86, 88, 312, 326, 310, 300, 314, 324, 308, 328],
  [68, 88, 300, 310, 314, 30, 36, 62, 52, 60, 72, 84, 86, 326, 312, 324, 308, 328],
  [77],
  [300, 314, 80, 86, 60, 326, 246, 254, 266, 240, 310, 74],
  [411]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [413, 308, 326, 310, 324],
  [393],
  [109],
  [326, 316, 398, 404, 412, 414, 418],
  [398, 414, 404, 412, 406],
  [327],
  [404, 406, 308, 310, 324],
  [157, 80],
  [171],
  [81, 113],
  [13, 394, 398, 406, 412, 414, 418],
  [25, 418, 414, 394, 398, 406, 412],
  [27, 86, 80, 60],
  [406, 418, 18, 20, 10, 6, 398, 412, 414, 26],
  [7, 86, 80, 60],
  [418, 398, 18, 10, 20, 6, 412, 414, 26, 316],
  [398, 414, 412, 18, 10, 20, 6, 26, 316],
  [311, 116],
  [28, 8, 60, 80, 86, 300, 20, 316, 310],
  [29, 412, 398, 414, 316]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [86, 60, 20, 80, 18, 300, 316, 310],
  [87],
  [61],
  [9, 316, 80],
  [301],
  [80, 316],
  [21, 30, 40, 38, 36, 42, 52, 54, 56, 58],
  [399, 52, 56, 54, 36, 38, 40],
  [418, 404, 316],
  [404, 316],
  [18, 316],
  [310, 316],
  [316],
  [74, 80],
  [80],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 140 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []) else (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])))) else (if i < 300 then (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))) else (if i < 340 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []) else (if i < 360 then rowsAtPart17[i-340]?.getD [] else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 10),
  (1, 0, 2, 13),
  (1, 0, 3, 4),
  (1, 0, 3, 6),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 12),
  (1, 0, 3, 14),
  (1, 0, 4, 5),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 13),
  (1, 0, 5, 6),
  (1, 0, 5, 8),
  (1, 0, 5, 11),
  (1, 0, 5, 12),
  (1, 0, 5, 14),
  (1, 0, 6, 9),
  (1, 0, 6, 10)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 6, 13),
  (1, 0, 8, 10),
  (1, 0, 8, 13),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 9, 13),
  (1, 0, 9, 14),
  (1, 0, 10, 12),
  (1, 0, 10, 14),
  (1, 0, 12, 13),
  (1, 0, 13, 14),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 9),
  (1, 1, 4, 7),
  (1, 1, 4, 8)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 7, 14),
  (1, 1, 8, 9),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 8, 14),
  (1, 1, 9, 11),
  (1, 1, 9, 13),
  (1, 2, 0, 1),
  (1, 2, 0, 4)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 0, 6),
  (1, 2, 0, 10),
  (1, 2, 0, 12),
  (1, 2, 0, 14),
  (1, 2, 1, 5),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 10),
  (1, 2, 1, 13),
  (1, 2, 4, 5),
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 10),
  (1, 2, 4, 13),
  (1, 2, 5, 6),
  (1, 2, 5, 10),
  (1, 2, 5, 12),
  (1, 2, 5, 14),
  (1, 2, 6, 7),
  (1, 2, 6, 8)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 6, 10),
  (1, 2, 6, 13),
  (1, 2, 7, 10),
  (1, 2, 7, 12),
  (1, 2, 7, 14),
  (1, 2, 8, 10),
  (1, 2, 8, 12),
  (1, 2, 8, 14),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 10, 14),
  (1, 2, 12, 13),
  (1, 2, 13, 14),
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 9),
  (1, 3, 0, 10),
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 0, 13)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 0, 14),
  (1, 3, 1, 2),
  (1, 3, 1, 7),
  (1, 3, 1, 8),
  (1, 3, 1, 11),
  (1, 3, 1, 12),
  (1, 3, 1, 13),
  (1, 3, 2, 6),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 6, 13),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 11)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 14),
  (1, 3, 8, 9),
  (1, 3, 8, 10),
  (1, 3, 8, 11),
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 8, 14),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 10, 11),
  (1, 3, 10, 12),
  (1, 3, 10, 13),
  (1, 3, 11, 13),
  (1, 3, 11, 14),
  (1, 3, 12, 13),
  (1, 3, 12, 14),
  (1, 3, 13, 14)
]

def keysAtPart7 : Array (Key) := #[
  (1, 5, 0, 1),
  (1, 5, 0, 3),
  (1, 5, 0, 4),
  (1, 5, 0, 9),
  (1, 5, 0, 10),
  (1, 5, 0, 14),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 8),
  (1, 5, 1, 11),
  (1, 5, 1, 12),
  (1, 5, 2, 3),
  (1, 5, 2, 4),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 14),
  (1, 5, 3, 4),
  (1, 5, 3, 7),
  (1, 5, 3, 8)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 3, 12),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 14),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 14),
  (1, 5, 8, 9),
  (1, 5, 8, 10),
  (1, 5, 8, 14),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 10, 11),
  (1, 5, 10, 12),
  (1, 5, 11, 14),
  (1, 5, 12, 14),
  (1, 7, 2, 10),
  (1, 7, 4, 9)
]

def keysAtPart9 : Array (Key) := #[
  (1, 7, 4, 10),
  (1, 7, 6, 9),
  (1, 7, 6, 10),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 14),
  (1, 7, 10, 12),
  (1, 7, 10, 14),
  (1, 8, 0, 1),
  (1, 8, 0, 4),
  (1, 8, 0, 6),
  (1, 8, 0, 10),
  (1, 8, 0, 12),
  (1, 8, 0, 14),
  (1, 8, 1, 3),
  (1, 8, 1, 5),
  (1, 8, 1, 7),
  (1, 8, 1, 13),
  (1, 8, 3, 4)
]

def keysAtPart10 : Array (Key) := #[
  (1, 8, 3, 6),
  (1, 8, 3, 10),
  (1, 8, 3, 12),
  (1, 8, 3, 14),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 13),
  (1, 8, 5, 6),
  (1, 8, 5, 10),
  (1, 8, 5, 12),
  (1, 8, 5, 14),
  (1, 8, 6, 7),
  (1, 8, 6, 13),
  (1, 8, 7, 10),
  (1, 8, 7, 12),
  (1, 8, 7, 14),
  (1, 8, 10, 13),
  (1, 8, 12, 13),
  (1, 8, 13, 14),
  (1, 10, 0, 4)
]

def keysAtPart11 : Array (Key) := #[
  (1, 10, 0, 5),
  (1, 10, 0, 7),
  (1, 10, 0, 8),
  (1, 10, 0, 9),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 0, 13),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 6, 8),
  (1, 10, 7, 8),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12)
]

def keysAtPart12 : Array (Key) := #[
  (1, 10, 7, 13),
  (1, 10, 8, 9),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 8, 14),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 11, 13),
  (1, 10, 12, 13),
  (1, 13, 1, 2),
  (1, 13, 1, 4),
  (1, 13, 1, 7),
  (1, 13, 1, 8),
  (1, 13, 1, 11),
  (1, 13, 1, 12),
  (1, 13, 2, 7),
  (1, 13, 2, 9),
  (1, 13, 2, 10),
  (1, 13, 2, 14)
]

def keysAtPart13 : Array (Key) := #[
  (1, 13, 4, 7),
  (1, 13, 4, 8),
  (1, 13, 4, 9),
  (1, 13, 4, 10),
  (1, 13, 4, 14),
  (1, 13, 7, 8),
  (1, 13, 7, 9),
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 7, 12),
  (1, 13, 7, 14),
  (1, 13, 8, 9),
  (1, 13, 8, 10),
  (1, 13, 8, 11),
  (1, 13, 8, 12),
  (1, 13, 8, 14),
  (1, 13, 9, 11),
  (1, 13, 9, 12),
  (1, 13, 10, 11),
  (1, 13, 10, 12)
]

def keysAtPart14 : Array (Key) := #[
  (1, 13, 11, 14),
  (1, 13, 12, 14),
  (2, 9093, 0, 0),
  (2, 26154, 0, 0),
  (2, 9125, 0, 0),
  (2, 18371, 0, 0),
  (2, 17347, 0, 0),
  (2, 17962, 0, 0),
  (2, 9101, 0, 0),
  (2, 26575, 0, 0),
  (2, 25587, 0, 0),
  (2, 21074, 0, 0),
  (2, 642, 0, 0),
  (2, 10029, 0, 0),
  (2, 17994, 0, 0),
  (2, 26194, 0, 0),
  (2, 1794, 0, 0),
  (2, 18002, 0, 0),
  (2, 16902, 0, 0),
  (2, 26186, 0, 0)
]

def keysAtPart15 : Array (Key) := #[
  (2, 9132, 0, 0),
  (2, 9004, 0, 0),
  (2, 9005, 0, 0),
  (2, 17346, 0, 0),
  (2, 898, 0, 0),
  (2, 1924, 0, 0),
  (2, 1540, 0, 0),
  (2, 9898, 0, 0),
  (2, 8877, 0, 0),
  (2, 17234, 0, 0),
  (2, 9133, 0, 0),
  (2, 21078, 0, 0),
  (2, 21334, 0, 0),
  (2, 21462, 0, 0),
  (2, 29655, 0, 0),
  (2, 18034, 0, 0),
  (2, 26226, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0)))) else (if i < 240 then (if i < 200 then (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0)) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))) else (if i < 280 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(224, 301), (232, 311), (238, 315), (242, 317), (246, 319), (248, 327), (310, 0)],
  [(317, 323), (310, 318), (297, 324), (247, 0)],
  [(317, 323), (172, 169), (174, 171), (318, 326), (295, 324), (249, 0)],
  [(145, 151), (156, 155), (165, 159), (168, 165), (171, 167), (176, 173), (177, 175), (287, 0)],
  [(143, 151), (154, 155), (163, 159), (166, 165), (169, 167), (172, 173), (173, 175), (287, 0)],
  [(317, 323), (320, 179), (321, 169), (148, 153), (161, 159), (167, 171), (318, 326), (295, 324), (249, 0)],
  [(140, 151), (146, 155), (147, 159), (148, 165), (149, 167), (150, 173), (151, 175), (287, 0)],
  [(317, 323), (320, 179), (321, 169), (323, 153), (318, 326), (295, 324), (249, 0)],
  [(64, 63), (69, 69), (74, 73), (75, 81), (76, 85), (77, 89), (284, 0)],
  [(317, 323), (325, 71), (318, 316), (228, 309), (235, 313), (245, 329), (296, 230), (178, 215), (180, 219), (182, 223), (187, 235), (188, 239), (312, 0)],
  [(325, 71), (197, 243), (205, 249), (211, 253), (214, 265), (215, 269), (311, 0)],
  [(193, 241), (202, 247), (209, 251), (214, 255), (217, 267), (308, 0)],
  [(325, 71), (198, 243), (206, 249), (212, 253), (217, 265), (218, 269), (311, 0)],
  [(194, 241), (203, 247), (210, 251), (215, 255), (218, 267), (308, 0)],
  [(325, 71), (189, 243), (190, 249), (191, 253), (193, 265), (194, 269), (311, 0)],
  [(190, 241), (199, 247), (204, 251), (205, 255), (206, 267), (308, 0)],
  [(325, 71), (195, 243), (199, 249), (200, 253), (202, 265), (203, 269), (311, 0)],
  [(325, 71), (62, 61), (83, 75), (86, 77), (91, 87), (318, 316), (326, 228), (327, 255), (329, 267), (331, 241), (333, 247), (241, 319), (179, 219), (181, 223), (183, 231), (184, 233), (185, 235), (186, 239), (308, 250), (328, 265), (330, 269), (332, 249), (196, 243), (207, 253), (311, 0)],
  [(325, 71), (318, 316), (334, 85), (241, 319), (282, 88), (63, 61), (84, 75), (87, 77), (92, 87), (326, 228), (327, 255), (329, 267), (331, 241), (333, 247), (179, 219), (181, 223), (183, 231), (184, 233), (185, 235), (186, 239), (308, 250), (330, 269), (196, 243), (298, 0)],
  [(34, 31), (37, 37), (42, 41), (46, 45), (51, 47), (56, 53), (57, 57), (291, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(325, 71), (336, 49), (305, 44), (38, 39), (40, 41), (43, 43), (48, 55), (49, 57), (50, 59), (292, 18), (10, 9), (18, 13), (24, 23), (25, 25), (27, 29), (293, 0)],
  [(325, 71), (336, 49), (47, 45), (52, 47), (305, 0)],
  [(325, 71), (336, 49), (338, 53), (305, 44), (32, 31), (35, 37), (337, 0)],
  [(317, 323), (318, 316), (228, 309), (235, 313), (243, 325), (245, 329), (296, 0)],
  [(320, 179), (323, 153), (322, 165), (324, 170), (319, 173), (144, 151), (155, 155), (170, 167), (175, 175), (287, 0)],
  [(98, 91), (105, 93), (115, 103), (120, 105), (126, 107), (130, 109), (137, 117), (138, 119), (290, 0)],
  [(320, 179), (321, 169), (323, 153), (318, 326), (322, 165), (249, 325), (341, 158), (142, 151), (153, 155), (157, 157), (162, 167), (164, 171), (289, 0)],
  [(320, 179), (321, 169), (323, 153), (99, 91), (110, 95), (121, 105), (127, 107), (135, 113), (137, 115), (299, 0)],
  [(253, 393), (261, 399), (265, 405), (272, 411), (273, 413), (274, 415), (275, 419), (301, 0)],
  [(257, 395), (262, 399), (266, 405), (271, 407), (276, 413), (277, 415), (283, 0)],
  [(301, 318), (223, 301), (237, 315), (318, 0)],
  [(347, 326), (226, 301), (240, 315), (343, 0)],
  [(348, 310), (220, 301), (229, 315), (231, 319), (234, 327), (288, 0)],
  [(317, 323), (346, 409), (228, 309), (230, 311), (243, 325), (244, 327), (285, 0)],
  [(96, 91), (109, 95), (118, 105), (124, 107), (132, 113), (133, 115), (134, 117), (294, 0)],
  [(94, 91), (107, 95), (112, 105), (113, 107), (114, 113), (115, 115), (116, 117), (294, 0)],
  [(93, 91), (101, 95), (102, 105), (103, 107), (104, 113), (105, 115), (106, 117), (294, 0)],
  [(100, 91), (111, 95), (122, 105), (128, 107), (136, 113), (138, 115), (139, 117), (294, 0)],
  [(337, 46), (340, 230), (41, 41), (45, 45), (53, 55), (54, 57), (180, 219), (182, 223), (188, 239), (309, 0)],
  [(325, 71), (336, 49), (284, 80), (318, 316), (355, 228), (82, 75), (85, 77), (241, 319), (179, 219), (181, 223), (183, 231), (184, 233), (185, 235), (186, 239), (306, 260), (192, 241), (201, 247), (208, 251), (213, 255), (216, 267), (308, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(325, 71), (66, 63), (71, 69), (79, 73), (85, 81), (86, 85), (87, 89), (282, 0)],
  [(325, 71), (357, 77), (318, 316), (241, 319), (243, 325), (326, 228), (179, 219), (181, 223), (183, 231), (184, 233), (185, 235), (186, 239), (308, 250), (328, 265), (330, 269), (332, 249), (196, 243), (207, 253), (311, 0)],
  [(258, 395), (263, 399), (267, 405), (272, 407), (278, 413), (279, 415), (283, 0)],
  [(317, 323), (346, 409), (359, 411), (254, 393), (268, 405), (273, 407), (280, 419), (285, 0)],
  [(250, 395), (251, 399), (252, 405), (253, 407), (254, 413), (255, 415), (283, 0)],
  [(95, 91), (108, 95), (117, 105), (123, 107), (129, 113), (130, 115), (131, 117), (294, 0)],
  [(317, 323), (351, 111), (352, 103), (353, 93), (354, 119), (359, 411), (361, 393), (362, 109), (347, 310), (220, 301), (229, 315), (233, 325), (315, 0)],
  [(317, 323), (351, 111), (352, 103), (353, 93), (354, 119), (359, 411), (361, 393), (362, 109), (283, 394), (259, 419), (350, 317), (363, 326), (226, 301), (234, 311), (240, 315), (249, 325), (316, 116), (135, 113), (137, 115), (343, 0)],
  [(317, 323), (351, 111), (352, 103), (353, 93), (354, 119), (362, 109), (226, 301), (234, 311), (240, 315), (244, 317), (249, 325), (316, 116), (135, 113), (137, 115), (343, 0)],
  [(317, 323), (346, 409), (359, 411), (361, 393), (365, 327), (285, 418), (360, 413), (259, 395), (264, 399), (281, 415), (283, 0)],
  [(320, 179), (321, 169), (323, 153), (325, 71), (141, 151), (152, 155), (157, 159), (158, 165), (159, 167), (160, 175), (314, 0)],
  [(144, 151), (155, 155), (164, 159), (167, 165), (170, 167), (174, 173), (175, 175), (287, 0)],
  [(352, 103), (353, 93), (354, 119), (362, 109), (61, 61), (67, 63), (72, 69), (80, 73), (88, 85), (89, 87), (90, 89), (97, 91), (119, 105), (125, 107), (135, 117), (338, 53), (339, 46), (36, 37), (53, 55), (290, 0)],
  [(4, 7), (13, 11), (18, 19), (19, 21), (20, 27), (307, 0)],
  [(7, 7), (16, 11), (25, 19), (28, 21), (30, 27), (307, 0)],
  [(325, 71), (2, 5), (12, 9), (20, 13), (22, 17), (26, 19), (30, 25), (31, 29), (313, 0)],
  [(364, 404), (307, 394), (256, 0)],
  [(325, 71), (0, 5), (3, 9), (4, 13), (5, 17), (6, 19), (7, 25), (8, 29), (313, 0)],
  [(365, 327), (373, 406), (363, 404), (265, 0)],
  [(375, 418), (259, 395), (270, 405), (275, 407), (283, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(317, 323), (351, 111), (352, 103), (353, 93), (354, 119), (362, 109), (365, 327), (220, 301), (229, 315), (230, 317), (233, 325), (315, 0)],
  [(365, 327), (372, 27), (374, 7), (318, 314), (227, 309), (237, 319), (239, 325), (345, 407), (360, 413), (366, 404), (256, 395), (260, 399), (269, 415), (270, 419), (370, 13), (371, 25), (302, 22), (15, 11), (24, 19), (307, 0)],
  [(8, 7), (17, 11), (27, 19), (29, 21), (31, 27), (376, 0)],
  [(365, 327), (372, 27), (374, 7), (318, 314), (227, 309), (237, 319), (239, 325), (345, 407), (360, 413), (366, 404), (260, 399), (269, 415), (376, 10), (379, 29), (9, 9), (378, 0)],
  [(325, 71), (68, 63), (73, 69), (81, 73), (89, 81), (91, 85), (92, 89), (282, 0)],
  [(325, 71), (58, 63), (59, 69), (60, 73), (61, 81), (62, 85), (63, 89), (282, 0)],
  [(365, 327), (368, 171), (381, 87), (382, 61), (3, 7), (9, 11), (10, 19), (11, 21), (12, 27), (367, 157), (344, 117), (377, 311), (380, 300), (219, 309), (223, 319), (225, 325), (345, 407), (360, 413), (366, 404), (260, 399), (269, 415), (376, 0)],
  [(359, 411), (361, 393), (365, 327), (219, 309), (220, 311), (221, 315), (222, 317), (223, 319), (225, 325), (345, 407), (360, 413), (366, 404), (260, 399), (269, 415), (270, 419), (300, 0)],
  [(325, 71), (365, 327), (368, 171), (381, 87), (382, 61), (384, 301), (367, 157), (383, 9), (344, 117), (377, 311), (318, 314), (227, 309), (237, 319), (239, 325), (345, 407), (360, 413), (366, 404), (256, 395), (260, 399), (269, 415), (270, 419), (379, 29), (370, 13), (371, 25), (378, 20), (1, 5), (21, 17), (23, 19), (313, 0)],
  [(21, 17), (23, 19), (304, 0)],
  [(346, 409), (361, 393), (260, 405), (261, 407), (264, 419), (286, 0)],
  [(346, 409), (351, 111), (352, 103), (353, 93), (354, 119), (359, 411), (361, 393), (381, 87), (382, 61), (385, 80), (67, 63), (72, 69), (80, 73), (88, 85), (90, 89), (369, 113), (338, 53), (339, 46), (36, 37), (39, 39), (41, 41), (53, 55), (54, 57), (342, 115), (286, 406), (387, 399), (273, 413), (274, 415), (349, 0)],
  [(388, 418), (259, 395), (264, 399), (275, 407), (280, 413), (281, 415), (283, 0)],
  [(381, 87), (382, 61), (385, 80), (389, 404), (67, 63), (72, 69), (80, 73), (88, 85), (90, 89), (256, 395), (260, 399), (265, 407), (268, 413), (269, 415), (270, 419), (338, 53), (339, 46), (379, 29), (370, 13), (33, 31), (36, 37), (39, 39), (41, 41), (44, 43), (53, 55), (54, 57), (55, 59), (303, 16), (386, 21), (5, 7), (14, 11), (22, 27), (307, 0)],
  [(365, 327), (384, 301), (390, 18), (318, 314), (10, 9), (18, 13), (23, 21), (24, 23), (25, 25), (27, 29), (237, 319), (302, 0)],
  [(317, 323), (351, 111), (352, 103), (353, 93), (354, 119), (362, 109), (365, 327), (384, 301), (391, 310), (229, 315), (233, 325), (315, 0)],
  [(357, 77), (365, 327), (381, 87), (382, 61), (384, 301), (392, 316), (327, 255), (329, 267), (331, 241), (333, 247), (230, 311), (236, 315), (358, 0)],
  [(365, 327), (384, 301), (392, 316), (393, 74), (230, 311), (236, 315), (243, 325), (65, 63), (70, 69), (78, 73), (335, 0)],
  [(365, 327), (381, 87), (382, 61), (384, 301), (392, 316), (394, 80), (228, 309), (230, 311), (235, 313), (236, 315), (243, 325), (245, 329), (67, 63), (72, 69), (80, 73), (88, 85), (90, 89), (338, 53), (339, 46), (33, 31), (36, 37), (356, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 357 then (if i < 337 then hintsAtPart0[i-317]?.getD [] else hintsAtPart1[i-337]?.getD []) else (if i < 377 then hintsAtPart2[i-357]?.getD [] else hintsAtPart3[i-377]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (317+i)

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
theorem allSeedsChunk304 : (List.range' 304 13).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 317) : testSeed i = true := by
  have partition : List.range 317 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 13) := by decide +kernel
  have all : (List.range 317).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304]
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
theorem allRupChunk72 : (List.range' 72 7).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 79) : testRup i = true := by
  have partition : List.range 79 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 7) := by decide +kernel
  have all : (List.range 79).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 317 395 allSeeds
  · intro j lo hi
    have check := allRup (j-317) (by omega)
    have e : 317+(j-317) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29936_aux

theorem PEqualNP.Outside.L_lib_29936 :
    let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 6], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [0, 6], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 11 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29936_aux.verified M hM
