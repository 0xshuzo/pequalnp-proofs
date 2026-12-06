import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29105_aux
def base : List (List ℕ) := [[1, 3], [2, 9], [0, 11], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 2], [0, 12], [0, 1]]
def n : ℕ := 13
def s : ℕ := 7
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
  [5, 19],
  [5, 21],
  [5, 25],
  [9, 15],
  [9, 17],
  [9, 19],
  [9, 21],
  [9, 25],
  [11, 15],
  [11, 17],
  [11, 19],
  [11, 21],
  [11, 25],
  [13, 19],
  [13, 21],
  [13, 25],
  [15, 19],
  [15, 21],
  [15, 23],
  [15, 25]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [17, 19],
  [17, 21],
  [17, 23],
  [17, 25],
  [19, 25],
  [27, 39],
  [27, 41],
  [27, 43],
  [27, 49],
  [27, 51],
  [33, 39],
  [33, 41],
  [33, 43],
  [33, 47],
  [33, 49],
  [33, 51],
  [35, 39],
  [35, 41],
  [35, 43],
  [35, 47]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [35, 49],
  [35, 51],
  [37, 47],
  [39, 47],
  [39, 49],
  [41, 47],
  [41, 49],
  [43, 47],
  [43, 49],
  [47, 49],
  [47, 51],
  [55, 59],
  [55, 61],
  [55, 63],
  [55, 65],
  [55, 69],
  [55, 71],
  [55, 73],
  [55, 77],
  [59, 63]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [59, 71],
  [59, 73],
  [59, 77],
  [61, 71],
  [61, 73],
  [63, 71],
  [63, 73],
  [71, 73],
  [71, 77],
  [73, 77],
  [83, 97],
  [83, 99],
  [83, 101],
  [83, 103],
  [89, 91],
  [89, 93],
  [89, 95],
  [89, 97],
  [89, 99],
  [89, 101]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [89, 103],
  [91, 97],
  [91, 99],
  [91, 101],
  [91, 103],
  [93, 97],
  [93, 99],
  [93, 101],
  [93, 103],
  [95, 97],
  [95, 99],
  [95, 101],
  [95, 103],
  [105, 107],
  [105, 117],
  [105, 119],
  [105, 121],
  [105, 123],
  [107, 111],
  [107, 127]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [107, 129],
  [111, 117],
  [111, 119],
  [111, 121],
  [111, 123],
  [111, 125],
  [111, 129],
  [117, 119],
  [117, 121],
  [117, 127],
  [119, 127],
  [119, 129],
  [121, 127],
  [121, 129],
  [123, 127],
  [123, 129],
  [135, 139],
  [135, 149],
  [135, 151],
  [135, 153]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [135, 155],
  [139, 145],
  [145, 149],
  [145, 151],
  [145, 153],
  [145, 155],
  [147, 149],
  [147, 151],
  [147, 155],
  [157, 159],
  [159, 163],
  [159, 167],
  [159, 173],
  [173, 175],
  [173, 177],
  [209, 233],
  [215, 233],
  [217, 233],
  [219, 233],
  [221, 231]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [223, 231],
  [227, 231],
  [227, 233],
  [229, 231],
  [229, 233],
  [235, 247],
  [235, 249],
  [235, 251],
  [235, 257],
  [235, 259],
  [241, 247],
  [241, 249],
  [241, 251],
  [241, 257],
  [241, 259],
  [243, 247],
  [243, 249],
  [243, 251],
  [243, 257],
  [243, 259]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [245, 257],
  [245, 259],
  [247, 257],
  [247, 259],
  [249, 257],
  [249, 259],
  [251, 257],
  [251, 259],
  [267, 269],
  [267, 271],
  [267, 273],
  [267, 275],
  [267, 277],
  [267, 283],
  [269, 271],
  [269, 273],
  [269, 275],
  [269, 277],
  [269, 283],
  [269, 285]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [273, 283],
  [275, 283],
  [277, 283],
  [317, 327],
  [319, 323],
  [319, 325],
  [319, 327],
  [319, 329],
  [319, 331],
  [319, 333],
  [321, 327],
  [321, 329],
  [321, 331],
  [321, 333],
  [323, 327],
  [323, 329],
  [323, 331],
  [323, 333],
  [325, 333],
  [327, 331]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [327, 333],
  [327, 335],
  [329, 331],
  [329, 333],
  [331, 333],
  [322, 324, 326, 328, 330, 332],
  [326, 328, 330, 332],
  [266, 268, 272, 274, 276],
  [230, 232],
  [58, 60, 62, 64, 70, 72, 76, 158, 172],
  [54, 62, 70, 72, 76],
  [54, 70, 72, 76],
  [58, 60, 106, 116, 118, 120, 122, 124, 128],
  [58, 60, 62, 72, 134, 144, 146, 148, 154],
  [38, 40, 42, 46, 54, 58, 60, 62, 76],
  [58, 76, 82, 88, 90, 92, 94, 96, 98],
  [14, 16, 18, 20, 24, 268, 270, 272, 282],
  [54, 58, 60, 62, 70, 76, 246, 248, 250],
  [234, 240, 242, 256, 258],
  [234, 240, 242, 244, 246, 248, 250]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [4, 8, 10, 12, 14, 16, 18, 72, 76],
  [266, 268, 282],
  [58, 60, 72, 76, 106, 116, 118, 120, 122],
  [34, 36, 38, 40, 42, 54, 58, 72, 76],
  [58, 60, 62, 70, 72, 76, 134, 144, 146],
  [4, 8, 10, 12, 14, 16, 70, 72, 76],
  [8, 10, 18, 20, 22, 24, 272, 274, 276],
  [208, 214, 216, 218, 226, 228, 230, 316, 318, 320, 322, 330, 332, 334],
  [32, 34, 36, 38, 48, 50, 326, 328, 332],
  [26, 32, 34, 46, 48],
  [256, 258, 318, 320, 322, 324, 326, 328, 330],
  [26, 32, 34, 38, 40, 42, 46],
  [318, 320, 322, 326, 330, 332],
  [54, 70, 72, 330, 332, 334],
  [38, 48, 50, 318, 320, 322, 326, 328, 332],
  [58, 60, 62, 68, 76, 134, 144, 148, 150, 220, 222, 226, 228],
  [58, 60, 62, 64, 68, 76, 158, 174, 176, 222, 226, 228],
  [90, 96, 98, 100, 102, 104, 110, 118, 120, 138, 148, 150, 152, 154, 156, 162, 166, 172, 266, 270, 274, 276],
  [58, 70, 72, 76, 82, 88, 90, 92, 94],
  [88, 96, 98, 100, 102, 266, 272, 274, 276]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [92, 94, 96, 98, 104, 110, 116, 126, 128, 266, 270, 272, 282, 284],
  [59],
  [19, 10, 12, 14, 16, 70, 72, 76],
  [10, 12, 14, 16, 70, 72, 76, 24, 268, 270, 272, 282],
  [11, 14, 16, 24, 268, 270, 272, 282],
  [14, 16, 272, 274, 276, 24, 70, 72, 76, 268, 270, 282],
  [15, 272, 276, 274],
  [268, 24, 274, 276, 70, 72, 76, 272, 16, 282],
  [96, 98, 104, 102, 100, 110, 118, 120, 138, 148, 150, 152, 154, 156, 162, 166, 172, 266, 270, 274, 276, 272],
  [97, 76, 72, 70],
  [95, 266, 88, 96, 272, 274, 276],
  [99, 94, 72, 76, 90, 88, 70],
  [83, 266, 88, 96, 98, 272, 274, 276],
  [266, 88, 272, 274, 276, 76, 90, 72, 70],
  [88, 98, 266, 272, 274, 276, 76, 72, 70],
  [120, 118, 60, 96, 102, 100, 98, 104, 138, 148, 150, 152, 154, 156, 162, 166, 172, 266, 270, 274, 276, 272],
  [121, 104, 94, 98, 92, 266, 96, 270, 272, 282, 284],
  [104, 138, 94, 98, 92, 96, 270, 272, 60, 102, 100, 266, 148, 150, 152, 154, 156, 162, 166, 172, 274, 276],
  [105, 76, 72, 60],
  [127, 76, 72, 60]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [107, 94, 126, 266, 116, 98, 104, 92, 96, 270, 272, 282, 284],
  [274, 276, 116, 98, 272, 72, 76, 120, 118, 266, 70],
  [275],
  [93, 276, 266, 272],
  [91, 276, 272, 266],
  [333, 256, 258],
  [47, 328, 332, 326],
  [48, 34, 326, 318, 320, 322, 38, 328, 332],
  [34, 38, 326, 318, 320, 322, 328, 332],
  [38, 318, 326, 320, 322, 328, 332],
  [319],
  [328, 332, 326],
  [332, 326],
  [39],
  [257],
  [259],
  [277],
  [116, 70, 282, 266, 72],
  [17, 272],
  [41]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [43],
  [71, 36, 34],
  [273],
  [227],
  [230],
  [173, 60, 76, 64, 62, 68],
  [149, 70, 72, 76],
  [25, 76, 72],
  [267, 70, 76, 72],
  [155, 70, 72, 76],
  [144, 134, 76, 70, 72],
  [145, 104, 172, 156, 96, 166, 60, 100, 266, 94, 98, 102, 162],
  [70, 76, 72],
  [76, 34, 72],
  [77],
  [72],
  [243],
  [249],
  [241],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 220 then (if i < 180 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD []) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])) else (if i < 260 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []) else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 2, 12),
  (1, 0, 4, 7),
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 12),
  (1, 0, 5, 7),
  (1, 0, 5, 8),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 5, 12),
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 0, 6, 12),
  (1, 0, 7, 9),
  (1, 0, 7, 10),
  (1, 0, 7, 11),
  (1, 0, 7, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 8, 9),
  (1, 0, 8, 10),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 9, 12),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 10),
  (1, 1, 3, 11),
  (1, 1, 3, 12),
  (1, 1, 4, 6),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 10)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 4, 11),
  (1, 1, 4, 12),
  (1, 1, 5, 10),
  (1, 1, 6, 10),
  (1, 1, 6, 11),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 8, 10),
  (1, 1, 8, 11),
  (1, 1, 10, 11),
  (1, 1, 10, 12),
  (1, 2, 1, 3),
  (1, 2, 1, 4),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 12),
  (1, 2, 3, 5)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 3, 9),
  (1, 2, 3, 10),
  (1, 2, 3, 12),
  (1, 2, 4, 9),
  (1, 2, 4, 10),
  (1, 2, 5, 9),
  (1, 2, 5, 10),
  (1, 2, 9, 10),
  (1, 2, 9, 12),
  (1, 2, 10, 12),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 5, 6),
  (1, 3, 5, 7),
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 10),
  (1, 3, 5, 11)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 5, 12),
  (1, 3, 6, 9),
  (1, 3, 6, 10),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 8, 9),
  (1, 3, 8, 10),
  (1, 3, 8, 11),
  (1, 3, 8, 12),
  (1, 4, 0, 1),
  (1, 4, 0, 6),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 9),
  (1, 4, 1, 3),
  (1, 4, 1, 11)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 1, 12),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 12),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 11),
  (1, 4, 7, 11),
  (1, 4, 7, 12),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 9, 11),
  (1, 4, 9, 12),
  (1, 5, 2, 4),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 11)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 2, 12),
  (1, 5, 4, 7),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 7, 12),
  (1, 5, 8, 9),
  (1, 5, 8, 10),
  (1, 5, 8, 12),
  (1, 6, 0, 1),
  (1, 6, 1, 3),
  (1, 6, 1, 5),
  (1, 6, 1, 8),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 8, 0, 12),
  (1, 8, 3, 12),
  (1, 8, 4, 12),
  (1, 8, 5, 12),
  (1, 8, 6, 11)
]

def keysAtPart7 : Array (Key) := #[
  (1, 8, 7, 11),
  (1, 8, 9, 11),
  (1, 8, 9, 12),
  (1, 8, 10, 11),
  (1, 8, 10, 12),
  (1, 9, 0, 6),
  (1, 9, 0, 7),
  (1, 9, 0, 8),
  (1, 9, 0, 11),
  (1, 9, 0, 12),
  (1, 9, 3, 6),
  (1, 9, 3, 7),
  (1, 9, 3, 8),
  (1, 9, 3, 11),
  (1, 9, 3, 12),
  (1, 9, 4, 6),
  (1, 9, 4, 7),
  (1, 9, 4, 8),
  (1, 9, 4, 11),
  (1, 9, 4, 12)
]

def keysAtPart8 : Array (Key) := #[
  (1, 9, 5, 11),
  (1, 9, 5, 12),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 7, 11),
  (1, 9, 7, 12),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 10, 3, 4),
  (1, 10, 3, 5),
  (1, 10, 3, 6),
  (1, 10, 3, 7),
  (1, 10, 3, 8),
  (1, 10, 3, 11),
  (1, 10, 4, 5),
  (1, 10, 4, 6),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 11),
  (1, 10, 4, 12)
]

def keysAtPart9 : Array (Key) := #[
  (1, 10, 6, 11),
  (1, 10, 7, 11),
  (1, 10, 8, 11),
  (1, 12, 2, 7),
  (1, 12, 3, 5),
  (1, 12, 3, 6),
  (1, 12, 3, 7),
  (1, 12, 3, 8),
  (1, 12, 3, 9),
  (1, 12, 3, 10),
  (1, 12, 4, 7),
  (1, 12, 4, 8),
  (1, 12, 4, 9),
  (1, 12, 4, 10),
  (1, 12, 5, 7),
  (1, 12, 5, 8),
  (1, 12, 5, 9),
  (1, 12, 5, 10),
  (1, 12, 6, 10),
  (1, 12, 7, 9)
]

def keysAtPart10 : Array (Key) := #[
  (1, 12, 7, 10),
  (1, 12, 7, 11),
  (1, 12, 8, 9),
  (1, 12, 8, 10),
  (1, 12, 9, 10),
  (2, 2019, 0, 0),
  (2, 1923, 0, 0),
  (2, 477, 0, 0),
  (2, 2041, 0, 0),
  (2, 390, 0, 0),
  (2, 476, 0, 0),
  (2, 508, 0, 0),
  (2, 6118, 0, 0),
  (2, 5062, 0, 0),
  (2, 1988, 0, 0),
  (2, 2038, 0, 0),
  (2, 6026, 0, 0),
  (2, 1476, 0, 0),
  (2, 994, 0, 0),
  (2, 1533, 0, 0)
]

def keysAtPart11 : Array (Key) := #[
  (2, 1022, 0, 0),
  (2, 6114, 0, 0),
  (2, 998, 0, 0),
  (2, 1012, 0, 0),
  (2, 454, 0, 0),
  (2, 510, 0, 0),
  (2, 453, 0, 0),
  (2, 4544, 0, 0),
  (2, 1411, 0, 0),
  (2, 4578, 0, 0),
  (2, 1019, 0, 0),
  (2, 2013, 0, 0),
  (2, 1723, 0, 0),
  (2, 4604, 0, 0),
  (2, 1467, 0, 0),
  (2, 1734, 0, 0),
  (2, 1670, 0, 0),
  (2, 429, 0, 0),
  (2, 502, 0, 0),
  (2, 461, 0, 0)
]

def keysAtPart12 : Array (Key) := #[
  (2, 1938, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(51, 55), (59, 63), (60, 71), (61, 73), (62, 77), (210, 0)],
  [(0, 5), (5, 9), (225, 0)],
  [(242, 19), (216, 20), (1, 5), (6, 9), (220, 0)],
  [(10, 19), (11, 21), (216, 0)],
  [(244, 11), (243, 12), (13, 19), (14, 21), (216, 0)],
  [(3, 9), (8, 11), (16, 19), (17, 21), (18, 23), (19, 25), (226, 0)],
  [(207, 266), (246, 15), (169, 271), (245, 0)],
  [(237, 90), (239, 88), (74, 0)],
  [(241, 59), (70, 83), (77, 89), (81, 91), (85, 93), (89, 95), (238, 0)],
  [(90, 99), (91, 101), (92, 103), (239, 0)],
  [(241, 59), (71, 83), (86, 93), (238, 0)],
  [(72, 101), (73, 103), (239, 0)],
  [(241, 59), (249, 97), (250, 95), (251, 99), (252, 83), (215, 92), (87, 101), (88, 103), (239, 0)],
  [(249, 97), (253, 90), (83, 101), (84, 103), (239, 0)],
  [(241, 59), (248, 110), (98, 107), (101, 117), (104, 123), (105, 125), (106, 129), (212, 0)],
  [(103, 111), (108, 117), (112, 127), (113, 129), (240, 0)],
  [(207, 268), (178, 283), (179, 285), (256, 121), (255, 118), (102, 111), (107, 117), (110, 127), (111, 129), (240, 0)],
  [(241, 59), (93, 107), (94, 117), (95, 119), (96, 121), (97, 123), (222, 0)],
  [(241, 59), (99, 107), (109, 117), (110, 119), (112, 121), (114, 123), (222, 0)],
  [(98, 111), (100, 129), (240, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(241, 59), (207, 268), (211, 54), (249, 97), (254, 88), (174, 271), (178, 283), (179, 285), (52, 61), (75, 93), (76, 95), (258, 105), (259, 127), (260, 107), (222, 122), (104, 111), (115, 129), (240, 0)],
  [(171, 267), (176, 269), (181, 283), (221, 0)],
  [(262, 275), (75, 89), (85, 97), (86, 99), (87, 101), (88, 103), (239, 0)],
  [(262, 275), (74, 89), (81, 97), (82, 99), (83, 101), (84, 103), (239, 0)],
  [(189, 319), (193, 321), (197, 323), (198, 325), (200, 327), (203, 329), (204, 331), (230, 0)],
  [(33, 33), (39, 35), (42, 37), (43, 39), (49, 49), (50, 51), (228, 0)],
  [(234, 50), (266, 47), (29, 27), (35, 33), (229, 0)],
  [(266, 47), (267, 48), (28, 27), (34, 33), (46, 41), (48, 43), (231, 0)],
  [(268, 34), (40, 49), (41, 51), (234, 0)],
  [(184, 323), (185, 325), (186, 327), (187, 329), (188, 331), (189, 333), (205, 0)],
  [(270, 319), (206, 330), (266, 47), (192, 321), (196, 323), (269, 38), (25, 27), (30, 33), (36, 35), (44, 49), (229, 0)],
  [(270, 319), (271, 328), (191, 321), (195, 323), (202, 331), (232, 0)],
  [(25, 27), (30, 33), (36, 35), (43, 47), (44, 49), (229, 0)],
  [(148, 235), (153, 241), (158, 243), (160, 245), (162, 247), (164, 249), (166, 251), (219, 0)],
  [(149, 235), (154, 241), (159, 243), (161, 245), (163, 247), (165, 249), (167, 251), (219, 0)],
  [(172, 267), (177, 269), (182, 283), (221, 0)],
  [(262, 275), (274, 257), (275, 259), (276, 277), (221, 268), (265, 333), (174, 271), (175, 273), (179, 285), (272, 326), (263, 93), (264, 91), (199, 331), (201, 335), (233, 54), (52, 61), (58, 77), (249, 97), (253, 88), (258, 105), (259, 127), (76, 95), (78, 99), (256, 121), (261, 118), (102, 111), (111, 129), (240, 0)],
  [(262, 275), (276, 277), (4, 9), (9, 11), (20, 19), (21, 21), (22, 23), (23, 25), (226, 0)],
  [(26, 27), (31, 33), (37, 35), (45, 47), (46, 49), (229, 0)],
  [(27, 27), (32, 33), (38, 35), (47, 47), (48, 49), (229, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(241, 59), (273, 39), (279, 41), (280, 43), (56, 55), (67, 73), (68, 77), (223, 0)],
  [(170, 267), (175, 269), (180, 283), (221, 0)],
  [(141, 231), (142, 233), (208, 0)],
  [(270, 319), (274, 257), (275, 259), (283, 227), (208, 232), (265, 333), (135, 209), (136, 215), (137, 217), (138, 219), (144, 229), (272, 326), (183, 317), (190, 321), (194, 323), (199, 331), (201, 335), (227, 0)],
  [(241, 59), (283, 227), (284, 230), (132, 159), (133, 175), (134, 177), (140, 223), (143, 229), (236, 0)],
  [(241, 59), (117, 135), (122, 145), (126, 147), (211, 54), (52, 61), (53, 63), (224, 0)],
  [(2, 5), (7, 9), (12, 11), (15, 13), (19, 15), (23, 17), (24, 19), (220, 0)],
  [(262, 275), (276, 277), (282, 273), (168, 269), (173, 283), (287, 25), (278, 17), (247, 0)],
  [(241, 59), (120, 135), (125, 145), (128, 147), (211, 54), (52, 61), (53, 63), (224, 0)],
  [(241, 59), (283, 227), (284, 230), (211, 54), (286, 149), (289, 155), (139, 221), (140, 223), (143, 229), (52, 61), (53, 63), (55, 69), (213, 146), (235, 150), (127, 0)],
  [(262, 275), (276, 277), (282, 273), (121, 139), (122, 149), (123, 151), (124, 153), (125, 155), (207, 268), (263, 93), (174, 271), (257, 0)],
  [(241, 59), (262, 275), (276, 277), (282, 273), (211, 54), (249, 97), (286, 149), (288, 267), (289, 155), (52, 61), (53, 63), (54, 65), (55, 69), (207, 268), (264, 91), (258, 105), (285, 173), (174, 271), (178, 283), (253, 88), (209, 158), (277, 116), (76, 95), (78, 99), (79, 101), (80, 103), (129, 157), (130, 163), (131, 167), (101, 111), (107, 119), (108, 121), (291, 145), (290, 134), (116, 139), (118, 151), (119, 153), (237, 0)],
  [(241, 59), (273, 39), (279, 41), (280, 43), (292, 70), (56, 55), (63, 61), (65, 63), (281, 36), (214, 46), (42, 0)],
  [(274, 257), (275, 259), (58, 55), (68, 71), (69, 73), (265, 333), (272, 326), (199, 331), (201, 335), (233, 0)],
  [(241, 59), (273, 39), (279, 41), (280, 43), (294, 77), (292, 70), (293, 34), (56, 55), (63, 61), (65, 63), (39, 47), (214, 0)],
  [(241, 59), (294, 77), (295, 72), (155, 247), (156, 249), (157, 251), (57, 55), (64, 61), (66, 63), (67, 71), (217, 0)],
  [(274, 257), (275, 259), (296, 243), (146, 235), (151, 241), (218, 0)],
  [(241, 59), (294, 77), (295, 72), (297, 249), (150, 247), (152, 251), (57, 55), (64, 61), (66, 63), (67, 71), (217, 0)],
  [(241, 59), (274, 257), (275, 259), (294, 77), (295, 72), (296, 243), (297, 249), (298, 241), (57, 55), (64, 61), (66, 63), (67, 71), (218, 234), (145, 247), (147, 251), (217, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 261 then hintsAtPart0[i-241]?.getD [] else (if i < 281 then hintsAtPart1[i-261]?.getD [] else hintsAtPart2[i-281]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (241+i)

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
theorem allSeedsChunk240 : (List.range' 240 1).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 241) : testSeed i = true := by
  have partition : List.range 241 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 1) := by decide +kernel
  have all : (List.range 241).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240]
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
theorem allRupChunk48 : (List.range' 48 11).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 59) : testRup i = true := by
  have partition : List.range 59 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 11) := by decide +kernel
  have all : (List.range 59).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 241 299 allSeeds
  · intro j lo hi
    have check := allRup (j-241) (by omega)
    have e : 241+(j-241) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29105_aux

theorem PEqualNP.Outside.L_lib_29105 :
    let N : List (List ℕ) := [[1, 3], [2, 9], [0, 11], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 2], [0, 12], [0, 1]]
    ∀ M : List (List ℕ), M.length = 13 →
      (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 11 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29105_aux.verified M hM
