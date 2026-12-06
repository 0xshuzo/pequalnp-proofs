import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29973_aux
def base : List (List ℕ) := [[5, 6], [2, 10], [3, 12], [0, 4], [0, 11], [1, 9], [5, 7], [1, 8], [1, 5], [1, 2], [2, 12], [0, 13], [3, 4], [0, 5]]
def n : ℕ := 14
def s : ℕ := 5
def t : ℕ := 12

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
  [3, 5],
  [3, 7],
  [3, 19],
  [3, 23],
  [3, 27],
  [5, 9],
  [5, 15],
  [5, 17],
  [5, 21],
  [5, 23],
  [5, 27],
  [7, 9],
  [7, 15],
  [7, 17],
  [7, 21],
  [7, 23],
  [7, 27],
  [9, 15],
  [9, 19],
  [15, 19]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [15, 23],
  [15, 27],
  [17, 19],
  [17, 23],
  [17, 27],
  [19, 21],
  [19, 23],
  [19, 27],
  [21, 23],
  [21, 27],
  [29, 39],
  [29, 47],
  [29, 55],
  [35, 39],
  [35, 45],
  [35, 47],
  [35, 55],
  [37, 39],
  [37, 47],
  [37, 53]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [39, 41],
  [39, 43],
  [39, 45],
  [39, 51],
  [39, 53],
  [39, 55],
  [41, 47],
  [41, 55],
  [43, 47],
  [43, 55],
  [45, 47],
  [45, 53],
  [45, 55],
  [47, 51],
  [47, 53],
  [47, 55],
  [51, 53],
  [53, 55],
  [57, 59],
  [57, 69]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [57, 71],
  [57, 77],
  [59, 65],
  [59, 69],
  [59, 71],
  [59, 73],
  [59, 75],
  [59, 77],
  [59, 79],
  [59, 83],
  [65, 69],
  [65, 71],
  [65, 77],
  [69, 71],
  [69, 73],
  [69, 75],
  [69, 77],
  [69, 79],
  [69, 83],
  [71, 75]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [71, 77],
  [71, 79],
  [71, 83],
  [73, 77],
  [75, 77],
  [77, 79],
  [77, 83],
  [87, 89],
  [87, 95],
  [87, 97],
  [87, 99],
  [87, 101],
  [87, 103],
  [87, 107],
  [87, 111],
  [89, 97],
  [89, 99],
  [89, 105],
  [89, 109],
  [95, 97]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [95, 99],
  [95, 105],
  [95, 109],
  [97, 99],
  [97, 101],
  [97, 103],
  [97, 105],
  [97, 107],
  [97, 109],
  [97, 111],
  [99, 101],
  [99, 103],
  [99, 105],
  [99, 107],
  [99, 109],
  [99, 111],
  [101, 105],
  [101, 109],
  [103, 105],
  [103, 109]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [105, 107],
  [105, 111],
  [107, 109],
  [109, 111],
  [171, 173],
  [171, 185],
  [171, 187],
  [173, 177],
  [173, 185],
  [173, 189],
  [173, 191],
  [173, 195],
  [175, 185],
  [177, 187],
  [185, 187],
  [187, 189],
  [187, 191],
  [187, 195],
  [225, 233],
  [225, 243]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [225, 245],
  [225, 247],
  [225, 251],
  [229, 233],
  [229, 243],
  [229, 245],
  [229, 247],
  [229, 251],
  [231, 233],
  [231, 243],
  [231, 245],
  [231, 247],
  [231, 251],
  [233, 239],
  [233, 243],
  [233, 245],
  [239, 245],
  [239, 247],
  [239, 251],
  [243, 245]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [243, 247],
  [243, 251],
  [245, 247],
  [245, 251],
  [253, 259],
  [253, 261],
  [253, 263],
  [253, 265],
  [253, 267],
  [253, 269],
  [253, 273],
  [253, 275],
  [253, 277],
  [253, 279],
  [259, 261],
  [259, 263],
  [259, 265],
  [259, 267],
  [259, 269],
  [259, 273]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [259, 275],
  [259, 277],
  [259, 279],
  [261, 265],
  [261, 267],
  [261, 277],
  [263, 265],
  [263, 267],
  [263, 277],
  [265, 273],
  [265, 275],
  [265, 279],
  [267, 273],
  [267, 275],
  [267, 279],
  [273, 277],
  [275, 277],
  [277, 279],
  [281, 289],
  [281, 299]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [281, 303],
  [281, 307],
  [283, 289],
  [283, 299],
  [283, 303],
  [283, 307],
  [287, 289],
  [287, 299],
  [287, 303],
  [287, 307],
  [289, 293],
  [289, 295],
  [289, 297],
  [289, 299],
  [293, 299],
  [293, 303],
  [293, 307],
  [295, 299],
  [295, 303],
  [295, 307]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [297, 299],
  [297, 303],
  [297, 307],
  [299, 303],
  [299, 307],
  [367, 369],
  [367, 371],
  [367, 383],
  [369, 371],
  [369, 377],
  [369, 379],
  [369, 381],
  [369, 383],
  [369, 385],
  [371, 377],
  [371, 379],
  [371, 381],
  [371, 383],
  [371, 385],
  [377, 379]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [377, 381],
  [377, 383],
  [379, 383],
  [381, 383],
  [383, 385],
  [368, 370, 380, 382],
  [58, 68, 70, 76, 88, 94, 100, 102, 106, 110],
  [86, 96, 98, 104, 108],
  [76, 86, 88, 94, 96, 98, 100, 102, 106, 110],
  [36, 38, 44, 46, 50, 54, 56, 58, 68, 70],
  [86, 88, 94, 96, 98, 100, 102, 104, 106, 110],
  [34, 52, 86, 94, 96, 98, 100, 102, 106, 110],
  [58, 76, 88, 94, 96, 98, 100, 102, 106, 110],
  [56, 58, 64, 68, 76, 78, 82, 172, 184, 186],
  [288, 302, 306, 366, 370, 376, 378, 380, 382, 384],
  [288, 298, 302, 306, 366, 370, 376, 378, 380, 384],
  [252, 258, 264, 266, 276, 280, 282, 286, 292, 294],
  [170, 176, 184, 186, 188, 190, 194, 280, 286, 292],
  [2, 4, 14, 16, 18, 20, 56, 64, 78, 82],
  [38, 44, 46, 56, 58, 64, 68, 70, 78, 82]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [4, 6, 18, 26, 86, 98, 100, 104, 106, 108],
  [28, 34, 40, 42, 44, 46, 52, 232, 246, 250],
  [4, 6, 14, 16, 18, 22, 26, 86, 104, 108],
  [368, 370, 376, 382],
  [56, 64, 68, 70, 72, 78, 82, 228, 242, 244],
  [34, 36, 50, 52, 54, 366, 376, 378, 380, 382],
  [58, 64, 76, 78, 82, 368, 376, 378, 380, 382],
  [64, 76, 78, 82, 366, 368, 376, 378, 380, 382],
  [232, 242, 244, 246, 250, 280, 286, 292, 294, 296],
  [56, 64, 68, 70, 72, 76, 78, 228, 242, 250],
  [232, 244, 246, 250, 280, 286, 292, 294, 296, 298],
  [4, 8, 16, 18, 22, 26, 56, 58, 70, 76],
  [4, 18, 22, 26, 56, 58, 64, 70, 72, 76],
  [28, 34, 36, 40, 42, 44, 50, 52, 54, 242],
  [38, 46, 54, 56, 58, 64, 68, 70, 72, 78],
  [56, 68, 70, 72, 74, 228, 232, 244, 246, 250, 260, 262, 272, 274, 278],
  [2, 8, 14, 16, 20, 22, 26, 280, 286, 298],
  [170, 176, 184, 188, 190, 194, 280, 286, 292, 298],
  [36, 46, 50, 52, 54, 366, 370, 376, 378, 380],
  [224, 228, 230, 252, 258, 262, 366, 368, 370]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [94, 102, 106, 110, 258, 264, 266, 268, 272, 276],
  [64, 74, 76, 78, 82, 252, 262, 264, 266, 268, 366, 368, 376, 378, 380],
  [260, 264, 266, 268, 272, 274, 276, 278, 370, 382],
  [96, 100, 104, 106, 108, 110, 170, 172, 174, 186, 228, 230, 238, 242],
  [261, 294, 280, 282, 286, 292],
  [95],
  [104, 98, 86, 96],
  [53, 70, 56, 58, 68],
  [98, 86, 96],
  [277, 260, 72, 74, 68, 70, 228, 246, 250, 232, 244, 56],
  [279, 282, 280, 294, 286, 292],
  [265, 260, 72, 74, 68, 70, 228, 246, 250, 232, 244, 56, 278],
  [275, 282, 292, 280, 294, 286],
  [253, 260, 72, 74, 68, 70, 228, 246, 250, 232, 244, 56, 278, 274],
  [263, 282, 292, 286, 280, 294],
  [282, 280, 286, 292, 294, 56, 72, 74, 68, 70, 228, 246, 250, 232, 244],
  [379],
  [281, 376, 370, 366, 380, 384],
  [295, 376, 384, 380, 370, 366],
  [297, 376, 384, 380, 370, 366]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [289, 246, 250, 232, 244],
  [303, 246, 250, 232, 244],
  [298, 246, 250, 232, 244, 376, 370, 366, 380, 384],
  [111],
  [71, 96, 98],
  [252, 368, 76, 82, 64, 262, 78, 366, 74, 376, 380, 370, 230, 228, 224],
  [253, 106, 102],
  [366, 370, 302, 306, 380, 288, 252, 258, 230, 262, 228, 224],
  [370, 380, 302, 306, 288, 252, 258, 230, 262, 228, 224],
  [380, 58, 76, 82, 64, 78, 302, 306, 288, 252, 258, 230, 262, 228, 224],
  [69, 376, 380, 382, 366, 368],
  [371, 64, 76, 82, 78],
  [380, 82, 76, 74, 262, 78, 252, 64, 260, 274, 278, 58, 302, 306, 288, 230, 228, 224],
  [69, 224, 228, 262, 252, 260, 274, 278, 302, 306, 288, 230],
  [381],
  [54, 36, 52, 242, 50, 366, 370, 376],
  [55, 250, 232, 246],
  [39, 242, 376, 370, 366],
  [245, 56, 370, 376, 68, 366, 58, 64, 70, 72, 78],
  [243, 77, 68, 74, 376, 370, 366, 384]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [77, 376, 370, 366, 384],
  [244, 246, 250, 232, 242, 376, 370, 366, 384],
  [299, 263],
  [283, 376, 384, 370, 366],
  [71, 224, 370, 262, 252, 368, 230, 228],
  [89],
  [87, 58, 70, 76, 68],
  [101],
  [225, 384, 366, 376, 370],
  [97, 58, 70, 76, 68],
  [58, 76, 70, 68, 86],
  [251, 72, 82, 78, 70, 68, 56, 64],
  [385],
  [383, 244, 242, 250, 232, 246],
  [229, 370],
  [58, 76, 68, 70],
  [366, 376, 72, 246, 244, 68, 74, 56, 232, 70, 370, 250],
  [367],
  [377],
  [70, 68, 370]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [187, 298, 280, 292, 286],
  [68, 172, 184, 186, 370],
  [5, 298, 280, 286],
  [7, 14, 26, 16, 2, 280, 286, 298],
  [86, 18, 26, 6, 98, 4],
  [87, 370],
  [231, 370],
  [287, 370],
  [19, 22, 298, 26, 16, 14, 280, 2, 286],
  [22, 2, 16, 26, 14, 298, 280, 86, 286],
  [2, 14, 16, 78, 64, 56, 82, 26, 298, 280, 86, 286],
  [14, 16, 86, 26, 78, 64, 56, 82, 298, 280, 286],
  [184, 186, 292, 68, 370],
  [7, 298, 280, 286],
  [71, 16, 26, 14, 86, 298, 280, 286],
  [16, 14, 26, 298, 370],
  [239, 298, 370],
  [293, 370],
  [243, 298, 370],
  [26, 98, 280, 286, 86, 298]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [27, 82, 78, 64, 56],
  [16, 58, 26, 70, 56, 298, 370],
  [69, 298, 370],
  [298, 370],
  [99, 253],
  [253, 86],
  [370],
  [76, 78, 70],
  [47],
  [71],
  [76],
  [54, 36],
  [55],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 280 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []))) else (if i < 320 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 1, 2),
  (1, 0, 1, 3),
  (1, 0, 1, 9),
  (1, 0, 1, 11),
  (1, 0, 1, 13),
  (1, 0, 2, 4),
  (1, 0, 2, 7),
  (1, 0, 2, 8),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 13),
  (1, 0, 3, 4),
  (1, 0, 3, 7),
  (1, 0, 3, 8),
  (1, 0, 3, 10),
  (1, 0, 3, 11),
  (1, 0, 3, 13),
  (1, 0, 4, 7),
  (1, 0, 4, 9),
  (1, 0, 7, 9)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 7, 11),
  (1, 0, 7, 13),
  (1, 0, 8, 9),
  (1, 0, 8, 11),
  (1, 0, 8, 13),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 13),
  (1, 0, 10, 11),
  (1, 0, 10, 13),
  (1, 1, 0, 5),
  (1, 1, 0, 9),
  (1, 1, 0, 13),
  (1, 1, 3, 5),
  (1, 1, 3, 8),
  (1, 1, 3, 9),
  (1, 1, 3, 13),
  (1, 1, 4, 5),
  (1, 1, 4, 9),
  (1, 1, 4, 12)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 5, 6),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 5, 13),
  (1, 1, 6, 9),
  (1, 1, 6, 13),
  (1, 1, 7, 9),
  (1, 1, 7, 13),
  (1, 1, 8, 9),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 9, 13),
  (1, 1, 11, 12),
  (1, 1, 12, 13),
  (1, 2, 0, 1),
  (1, 2, 0, 6)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 0, 7),
  (1, 2, 0, 10),
  (1, 2, 1, 4),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 11),
  (1, 2, 1, 13),
  (1, 2, 4, 6),
  (1, 2, 4, 7),
  (1, 2, 4, 10),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 13),
  (1, 2, 7, 9)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 7, 10),
  (1, 2, 7, 11),
  (1, 2, 7, 13),
  (1, 2, 8, 10),
  (1, 2, 9, 10),
  (1, 2, 10, 11),
  (1, 2, 10, 13),
  (1, 3, 1, 2),
  (1, 3, 1, 5),
  (1, 3, 1, 6),
  (1, 3, 1, 7),
  (1, 3, 1, 8),
  (1, 3, 1, 9),
  (1, 3, 1, 11),
  (1, 3, 1, 13),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 10),
  (1, 3, 2, 12),
  (1, 3, 5, 6)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 5, 7),
  (1, 3, 5, 10),
  (1, 3, 5, 12),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 9),
  (1, 3, 6, 10),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 6, 13),
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 8, 10),
  (1, 3, 8, 12),
  (1, 3, 9, 10),
  (1, 3, 9, 12)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 10, 11),
  (1, 3, 10, 13),
  (1, 3, 11, 12),
  (1, 3, 12, 13),
  (1, 6, 1, 2),
  (1, 6, 1, 8),
  (1, 6, 1, 9),
  (1, 6, 2, 4),
  (1, 6, 2, 8),
  (1, 6, 2, 10),
  (1, 6, 2, 11),
  (1, 6, 2, 13),
  (1, 6, 3, 8),
  (1, 6, 4, 9),
  (1, 6, 8, 9),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 13),
  (1, 8, 0, 4),
  (1, 8, 0, 9)
]

def keysAtPart7 : Array (Key) := #[
  (1, 8, 0, 10),
  (1, 8, 0, 11),
  (1, 8, 0, 13),
  (1, 8, 2, 4),
  (1, 8, 2, 9),
  (1, 8, 2, 10),
  (1, 8, 2, 11),
  (1, 8, 2, 13),
  (1, 8, 3, 4),
  (1, 8, 3, 9),
  (1, 8, 3, 10),
  (1, 8, 3, 11),
  (1, 8, 3, 13),
  (1, 8, 4, 7),
  (1, 8, 4, 9),
  (1, 8, 4, 10),
  (1, 8, 7, 10),
  (1, 8, 7, 11),
  (1, 8, 7, 13),
  (1, 8, 9, 10)
]

def keysAtPart8 : Array (Key) := #[
  (1, 8, 9, 11),
  (1, 8, 9, 13),
  (1, 8, 10, 11),
  (1, 8, 10, 13),
  (1, 9, 0, 3),
  (1, 9, 0, 4),
  (1, 9, 0, 5),
  (1, 9, 0, 6),
  (1, 9, 0, 7),
  (1, 9, 0, 8),
  (1, 9, 0, 10),
  (1, 9, 0, 11),
  (1, 9, 0, 12),
  (1, 9, 0, 13),
  (1, 9, 3, 4),
  (1, 9, 3, 5),
  (1, 9, 3, 6),
  (1, 9, 3, 7),
  (1, 9, 3, 8),
  (1, 9, 3, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 9, 3, 11),
  (1, 9, 3, 12),
  (1, 9, 3, 13),
  (1, 9, 4, 6),
  (1, 9, 4, 7),
  (1, 9, 4, 12),
  (1, 9, 5, 6),
  (1, 9, 5, 7),
  (1, 9, 5, 12),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 13),
  (1, 9, 7, 10),
  (1, 9, 7, 11),
  (1, 9, 7, 13),
  (1, 9, 10, 12),
  (1, 9, 11, 12),
  (1, 9, 12, 13),
  (1, 10, 0, 4),
  (1, 10, 0, 9)
]

def keysAtPart10 : Array (Key) := #[
  (1, 10, 0, 11),
  (1, 10, 0, 13),
  (1, 10, 1, 4),
  (1, 10, 1, 9),
  (1, 10, 1, 11),
  (1, 10, 1, 13),
  (1, 10, 3, 4),
  (1, 10, 3, 9),
  (1, 10, 3, 11),
  (1, 10, 3, 13),
  (1, 10, 4, 6),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 9),
  (1, 10, 6, 9),
  (1, 10, 6, 11),
  (1, 10, 6, 13),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 13)
]

def keysAtPart11 : Array (Key) := #[
  (1, 10, 8, 9),
  (1, 10, 8, 11),
  (1, 10, 8, 13),
  (1, 10, 9, 11),
  (1, 10, 9, 13),
  (1, 13, 1, 2),
  (1, 13, 1, 3),
  (1, 13, 1, 9),
  (1, 13, 2, 3),
  (1, 13, 2, 6),
  (1, 13, 2, 7),
  (1, 13, 2, 8),
  (1, 13, 2, 9),
  (1, 13, 2, 10),
  (1, 13, 3, 6),
  (1, 13, 3, 7),
  (1, 13, 3, 8),
  (1, 13, 3, 9),
  (1, 13, 3, 10),
  (1, 13, 6, 7)
]

def keysAtPart12 : Array (Key) := #[
  (1, 13, 6, 8),
  (1, 13, 6, 9),
  (1, 13, 7, 9),
  (1, 13, 8, 9),
  (1, 13, 9, 10),
  (2, 813, 0, 0),
  (2, 11061, 0, 0),
  (2, 11052, 0, 0),
  (2, 11255, 0, 0),
  (2, 12084, 0, 0),
  (2, 12279, 0, 0),
  (2, 11251, 0, 0),
  (2, 11253, 0, 0),
  (2, 932, 0, 0),
  (2, 2027, 0, 0),
  (2, 1515, 0, 0),
  (2, 12080, 0, 0),
  (2, 12210, 0, 0),
  (2, 2022, 0, 0),
  (2, 1828, 0, 0)
]

def keysAtPart13 : Array (Key) := #[
  (2, 8812, 0, 0),
  (2, 10290, 0, 0),
  (2, 11244, 0, 0),
  (2, 621, 0, 0),
  (2, 1574, 0, 0),
  (2, 995, 0, 0),
  (2, 997, 0, 0),
  (2, 999, 0, 0),
  (2, 11826, 0, 0),
  (2, 8742, 0, 0),
  (2, 11314, 0, 0),
  (2, 11124, 0, 0),
  (2, 10852, 0, 0),
  (2, 546, 0, 0),
  (2, 9764, 0, 0),
  (2, 11318, 0, 0),
  (2, 11762, 0, 0),
  (2, 11698, 0, 0),
  (2, 491, 0, 0),
  (2, 47, 0, 0)
]

def keysAtPart14 : Array (Key) := #[
  (2, 10801, 0, 0),
  (2, 487, 0, 0),
  (2, 553, 0, 0),
  (2, 686, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 220 then (if i < 180 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))) else (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(165, 253), (174, 259), (183, 265), (184, 267), (185, 277), (256, 0)],
  [(88, 87), (99, 97), (100, 99), (101, 105), (102, 109), (247, 0)],
  [(285, 95), (247, 108), (98, 89), (117, 101), (119, 103), (122, 107), (123, 111), (250, 0)],
  [(39, 37), (44, 39), (51, 45), (54, 47), (56, 51), (57, 55), (249, 0)],
  [(285, 95), (286, 104), (97, 89), (116, 101), (118, 103), (120, 107), (121, 111), (248, 76), (61, 57), (67, 59), (72, 65), (76, 69), (80, 71), (85, 79), (86, 83), (287, 53), (251, 34), (33, 39), (34, 45), (35, 47), (259, 0)],
  [(188, 263), (195, 273), (196, 275), (197, 279), (275, 0)],
  [(173, 253), (182, 259), (191, 265), (194, 267), (197, 277), (256, 0)],
  [(186, 263), (189, 273), (190, 275), (275, 0)],
  [(171, 253), (180, 259), (190, 265), (193, 267), (196, 277), (256, 0)],
  [(166, 263), (170, 273), (275, 0)],
  [(166, 253), (175, 259), (186, 265), (187, 267), (188, 277), (256, 0)],
  [(284, 261), (290, 279), (292, 275), (294, 263), (289, 277), (291, 265), (293, 253), (275, 272), (179, 259), (192, 267), (256, 0)],
  [(230, 369), (235, 371), (239, 377), (242, 383), (263, 0)],
  [(296, 379), (198, 289), (199, 299), (200, 303), (201, 307), (255, 0)],
  [(296, 379), (211, 289), (217, 299), (218, 303), (219, 307), (255, 0)],
  [(296, 379), (212, 289), (220, 299), (221, 303), (222, 307), (255, 0)],
  [(198, 281), (206, 287), (210, 293), (211, 295), (212, 297), (213, 299), (270, 0)],
  [(200, 281), (208, 287), (215, 293), (218, 295), (221, 297), (223, 299), (270, 0)],
  [(296, 379), (300, 289), (301, 303), (297, 281), (298, 295), (299, 297), (255, 306), (209, 287), (216, 293), (270, 0)],
  [(94, 87), (109, 97), (115, 99), (288, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(285, 95), (303, 111), (64, 59), (80, 77), (288, 86), (87, 89), (91, 101), (92, 103), (93, 107), (252, 0)],
  [(296, 379), (279, 258), (176, 265), (177, 267), (178, 269), (281, 0)],
  [(285, 95), (303, 111), (164, 259), (167, 265), (168, 267), (169, 269), (170, 273), (172, 277), (280, 0)],
  [(296, 379), (279, 368), (229, 377), (232, 383), (233, 385), (254, 0)],
  [(307, 366), (225, 369), (227, 383), (245, 0)],
  [(296, 379), (308, 370), (228, 369), (234, 377), (237, 383), (266, 0)],
  [(296, 379), (63, 59), (70, 65), (76, 77), (77, 79), (78, 83), (266, 0)],
  [(296, 379), (226, 367), (228, 369), (234, 377), (236, 381), (237, 383), (267, 0)],
  [(296, 379), (311, 371), (309, 258), (176, 265), (177, 267), (178, 269), (179, 273), (181, 277), (282, 382), (227, 367), (232, 369), (241, 377), (281, 0)],
  [(63, 59), (70, 65), (75, 75), (76, 77), (77, 79), (78, 83), (311, 371), (312, 380), (231, 369), (240, 377), (243, 383), (263, 0)],
  [(231, 369), (236, 371), (240, 377), (243, 383), (263, 0)],
  [(296, 379), (314, 381), (278, 46), (31, 29), (35, 35), (46, 41), (48, 43), (50, 45), (273, 0)],
  [(32, 29), (36, 35), (47, 41), (49, 43), (52, 45), (55, 47), (57, 53), (261, 0)],
  [(30, 29), (33, 35), (37, 37), (40, 41), (41, 43), (42, 45), (43, 51), (44, 53), (45, 55), (273, 0)],
  [(155, 233), (159, 243), (162, 247), (163, 251), (287, 53), (317, 39), (316, 55), (274, 46), (38, 37), (53, 51), (315, 0)],
  [(314, 381), (144, 229), (154, 233), (159, 245), (160, 247), (161, 251), (61, 57), (80, 71), (83, 73), (297, 281), (298, 295), (302, 298), (203, 283), (207, 287), (214, 293), (295, 0)],
  [(314, 381), (61, 57), (67, 59), (72, 65), (76, 69), (80, 71), (83, 73), (84, 75), (85, 79), (86, 83), (297, 281), (298, 295), (299, 297), (319, 243), (318, 245), (264, 228), (143, 233), (146, 247), (147, 251), (302, 298), (207, 287), (214, 293), (268, 0)],
  [(314, 381), (297, 281), (298, 295), (299, 297), (302, 298), (207, 287), (214, 293), (268, 0)],
  [(199, 281), (203, 283), (207, 287), (214, 293), (217, 295), (294, 0)],
  [(296, 379), (314, 381), (202, 289), (203, 299), (204, 303), (205, 307), (255, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(314, 381), (71, 65), (79, 75), (80, 77), (81, 79), (82, 83), (245, 382), (227, 367), (241, 377), (305, 0)],
  [(87, 87), (95, 97), (96, 99), (288, 0)],
  [(285, 95), (303, 111), (325, 89), (91, 101), (92, 103), (93, 107), (246, 0)],
  [(91, 87), (104, 97), (110, 99), (288, 0)],
  [(138, 233), (139, 243), (140, 245), (141, 247), (142, 251), (321, 0)],
  [(285, 95), (303, 111), (325, 89), (327, 101), (105, 103), (107, 107), (246, 0)],
  [(285, 95), (303, 111), (325, 89), (327, 101), (329, 97), (288, 98), (111, 103), (113, 107), (246, 0)],
  [(147, 229), (161, 243), (163, 245), (264, 0)],
  [(314, 381), (233, 369), (238, 371), (244, 383), (245, 0)],
  [(332, 385), (227, 367), (237, 371), (241, 377), (321, 0)],
  [(314, 381), (332, 385), (143, 233), (144, 243), (145, 245), (146, 247), (147, 251), (333, 383), (245, 368), (225, 367), (229, 377), (321, 0)],
  [(326, 87), (330, 0)],
  [(314, 381), (332, 385), (334, 229), (297, 281), (298, 295), (302, 298), (323, 283), (207, 287), (214, 293), (295, 0)],
  [(314, 381), (225, 369), (226, 371), (227, 383), (245, 0)],
  [(314, 381), (229, 369), (234, 371), (241, 383), (245, 0)],
  [(332, 385), (337, 367), (338, 377), (334, 229), (320, 77), (335, 58), (58, 57), (62, 65), (65, 73), (66, 75), (68, 79), (69, 83), (331, 251), (269, 242), (154, 233), (159, 245), (160, 247), (336, 0)],
  [(126, 171), (133, 177), (134, 185), (135, 189), (136, 191), (137, 195), (277, 0)],
  [(332, 385), (337, 367), (338, 377), (339, 70), (320, 77), (60, 57), (64, 59), (71, 65), (81, 79), (82, 83), (253, 0)],
  [(0, 3), (5, 9), (6, 15), (7, 17), (8, 21), (9, 23), (10, 27), (276, 0)],
  [(11, 9), (14, 21), (15, 23), (276, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(327, 101), (288, 96), (106, 105), (107, 107), (108, 109), (260, 0)],
  [(285, 95), (303, 111), (325, 89), (327, 101), (332, 385), (337, 367), (338, 377), (89, 97), (90, 99), (92, 103), (93, 107), (320, 77), (304, 71), (252, 58), (339, 68), (63, 0)],
  [(332, 385), (337, 367), (338, 377), (148, 233), (149, 243), (150, 245), (151, 247), (152, 251), (321, 0)],
  [(296, 379), (314, 381), (332, 385), (337, 367), (338, 377), (206, 289), (207, 299), (208, 303), (209, 307), (255, 0)],
  [(18, 9), (25, 21), (276, 0)],
  [(342, 5), (343, 7), (348, 19), (344, 98), (112, 105), (114, 109), (262, 0)],
  [(342, 5), (349, 22), (26, 19), (28, 21), (258, 0)],
  [(342, 5), (350, 2), (1, 7), (2, 19), (3, 23), (344, 98), (112, 105), (114, 109), (262, 0)],
  [(314, 381), (332, 385), (337, 367), (338, 377), (341, 172), (347, 287), (297, 281), (124, 171), (127, 177), (129, 189), (130, 191), (131, 195), (257, 0)],
  [(1, 3), (12, 15), (13, 17), (16, 27), (343, 0)],
  [(60, 57), (71, 65), (81, 79), (82, 83), (351, 0)],
  [(314, 381), (332, 385), (337, 367), (338, 377), (345, 87), (347, 287), (297, 281), (354, 71), (339, 68), (59, 57), (70, 65), (77, 79), (78, 83), (351, 0)],
  [(314, 381), (332, 385), (337, 367), (338, 377), (153, 233), (156, 245), (157, 247), (158, 251), (302, 0)],
  [(296, 379), (314, 381), (332, 385), (337, 367), (338, 377), (210, 289), (214, 299), (215, 303), (216, 307), (255, 0)],
  [(314, 381), (332, 385), (337, 367), (338, 377), (154, 233), (159, 245), (160, 247), (161, 251), (302, 0)],
  [(342, 5), (353, 7), (344, 18), (2, 3), (19, 15), (22, 17), (26, 23), (348, 0)],
  [(4, 3), (10, 5), (21, 15), (24, 17), (27, 19), (29, 21), (258, 0)],
  [(332, 385), (337, 367), (338, 377), (355, 14), (320, 77), (6, 5), (17, 9), (19, 19), (20, 23), (271, 0)],
  [(314, 381), (332, 385), (337, 367), (338, 377), (59, 57), (63, 59), (70, 65), (73, 71), (74, 73), (76, 77), (77, 79), (78, 83), (347, 287), (297, 281), (360, 27), (342, 5), (361, 16), (22, 19), (23, 23), (272, 0)],
  [(303, 111), (314, 381), (327, 101), (332, 385), (337, 367), (338, 377), (334, 229), (345, 87), (346, 231), (347, 287), (356, 239), (357, 293), (358, 243), (362, 69), (297, 281), (339, 70), (340, 187), (60, 57), (71, 65), (81, 79), (82, 83), (352, 184), (360, 27), (125, 171), (128, 173), (132, 175), (359, 98), (103, 97), (112, 105), (113, 107), (114, 109), (283, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(111, 103), (113, 107), (306, 0)],
  [(285, 95), (303, 111), (164, 259), (167, 265), (168, 267), (169, 269), (170, 273), (172, 277), (364, 99), (288, 96), (105, 103), (107, 107), (280, 0)],
  [(296, 379), (314, 381), (332, 385), (337, 367), (338, 377), (334, 229), (345, 87), (346, 231), (347, 287), (357, 293), (363, 298), (297, 281), (298, 295), (323, 283), (328, 225), (365, 253), (213, 289), (223, 303), (224, 307), (322, 263), (284, 261), (290, 279), (292, 275), (254, 382), (313, 69), (232, 369), (339, 70), (324, 0)],
  [(296, 379), (314, 381), (337, 367), (338, 377), (366, 370), (228, 369), (237, 383), (310, 69), (335, 58), (62, 65), (69, 83), (267, 0)],
  [(296, 379), (314, 381), (337, 367), (338, 377), (366, 370), (35, 35), (38, 37), (53, 51), (54, 53), (55, 55), (237, 383), (265, 0)],
  [(366, 370), (71, 65), (80, 77), (81, 79), (82, 83), (311, 0)],
  [(314, 381), (337, 367), (338, 377), (366, 370), (369, 71), (228, 369), (237, 383), (367, 78), (310, 69), (68, 59), (335, 0)],
  [(296, 379), (314, 381), (337, 367), (338, 377), (366, 370), (368, 47), (369, 71), (370, 76), (237, 383), (61, 57), (67, 59), (72, 65), (76, 69), (83, 73), (85, 79), (287, 53), (274, 38), (33, 35), (43, 51), (265, 0)],
  [(368, 47), (369, 71), (370, 76), (45, 39), (52, 45), (61, 57), (67, 59), (72, 65), (76, 69), (85, 79), (86, 83), (259, 0)],
  [(368, 47), (369, 71), (370, 76), (372, 55), (61, 57), (67, 59), (72, 65), (76, 69), (83, 73), (85, 79), (371, 36), (274, 38), (37, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 324 then (if i < 304 then hintsAtPart0[i-284]?.getD [] else hintsAtPart1[i-304]?.getD []) else (if i < 344 then hintsAtPart2[i-324]?.getD [] else (if i < 364 then hintsAtPart3[i-344]?.getD [] else hintsAtPart4[i-364]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (284+i)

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
theorem allSeedsChunk272 : (List.range' 272 12).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 284) : testSeed i = true := by
  have partition : List.range 284 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 12) := by decide +kernel
  have all : (List.range 284).all testSeed = true := by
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
theorem allRupChunk48 : (List.range' 48 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk60 : (List.range' 60 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk72 : (List.range' 72 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk84 : (List.range' 84 6).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 90) : testRup i = true := by
  have partition : List.range 90 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 6) := by decide +kernel
  have all : (List.range 90).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 284 373 allSeeds
  · intro j lo hi
    have check := allRup (j-284) (by omega)
    have e : 284+(j-284) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29973_aux

theorem PEqualNP.Outside.L_lib_29973 :
    let N : List (List ℕ) := [[5, 6], [2, 10], [3, 12], [0, 4], [0, 11], [1, 9], [5, 7], [1, 8], [1, 5], [1, 2], [2, 12], [0, 13], [3, 4], [0, 5]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 12 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29973_aux.verified M hM
