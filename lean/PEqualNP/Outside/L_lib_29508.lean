import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29508_aux
def base : List (List ℕ) := [[11, 12], [2, 3], [13, 14], [4, 5], [5, 15], [6, 16], [7, 8], [17, 18], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [3, 4, 14], [3, 4], [5, 6], [6, 7], [8, 9, 18], [8, 9]]
def n : ℕ := 19
def s : ℕ := 5
def t : ℕ := 18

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
  [39, 47],
  [39, 49],
  [39, 51],
  [39, 53],
  [39, 55],
  [39, 59],
  [39, 61],
  [39, 63],
  [39, 65],
  [39, 67],
  [39, 69],
  [39, 71],
  [39, 73],
  [39, 75],
  [47, 49],
  [47, 53],
  [47, 57],
  [47, 63],
  [47, 67],
  [47, 71]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [47, 73],
  [49, 51],
  [49, 53],
  [49, 57],
  [49, 59],
  [49, 61],
  [49, 63],
  [49, 67],
  [49, 73],
  [49, 75],
  [51, 53],
  [51, 57],
  [51, 63],
  [51, 71],
  [51, 73],
  [53, 55],
  [53, 57],
  [53, 59],
  [53, 61],
  [53, 63]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [53, 65],
  [53, 67],
  [53, 69],
  [53, 71],
  [53, 73],
  [53, 75],
  [55, 57],
  [55, 71],
  [55, 73],
  [57, 59],
  [57, 61],
  [57, 63],
  [57, 65],
  [57, 67],
  [57, 69],
  [57, 71],
  [57, 73],
  [57, 75],
  [59, 71],
  [59, 73]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [61, 63],
  [61, 71],
  [61, 73],
  [63, 65],
  [63, 67],
  [63, 69],
  [63, 71],
  [63, 73],
  [65, 67],
  [65, 71],
  [65, 73],
  [67, 71],
  [67, 73],
  [69, 71],
  [69, 73],
  [71, 73],
  [71, 75],
  [73, 75],
  [115, 117],
  [115, 127]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [115, 131],
  [115, 135],
  [115, 141],
  [115, 145],
  [115, 149],
  [117, 119],
  [117, 129],
  [117, 133],
  [117, 137],
  [117, 143],
  [117, 147],
  [117, 149],
  [119, 127],
  [119, 131],
  [119, 135],
  [119, 141],
  [119, 145],
  [119, 149],
  [127, 129],
  [127, 131]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [127, 133],
  [127, 137],
  [127, 139],
  [127, 141],
  [127, 147],
  [127, 149],
  [129, 131],
  [129, 135],
  [129, 141],
  [129, 145],
  [129, 149],
  [131, 133],
  [131, 137],
  [131, 143],
  [131, 145],
  [131, 147],
  [131, 149],
  [133, 135],
  [133, 141],
  [133, 145]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [135, 137],
  [135, 143],
  [135, 147],
  [135, 149],
  [137, 141],
  [137, 145],
  [137, 149],
  [139, 145],
  [139, 149],
  [141, 143],
  [141, 145],
  [141, 147],
  [141, 149],
  [143, 149],
  [145, 147],
  [145, 149],
  [147, 149],
  [153, 165],
  [155, 169],
  [155, 185]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [155, 187],
  [157, 165],
  [159, 169],
  [159, 185],
  [159, 187],
  [165, 167],
  [165, 171],
  [165, 177],
  [165, 181],
  [165, 185],
  [165, 187],
  [169, 185],
  [173, 185],
  [175, 185],
  [181, 185],
  [185, 187],
  [229, 261],
  [231, 235],
  [231, 239],
  [231, 247]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [231, 257],
  [231, 261],
  [231, 263],
  [231, 265],
  [233, 261],
  [235, 247],
  [235, 253],
  [235, 263],
  [235, 265],
  [237, 261],
  [239, 247],
  [239, 253],
  [239, 263],
  [239, 265],
  [247, 249],
  [247, 261],
  [249, 261],
  [249, 263],
  [249, 265],
  [251, 261]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [253, 261],
  [253, 263],
  [255, 261],
  [255, 263],
  [257, 261],
  [261, 263],
  [261, 265],
  [263, 265],
  [267, 269],
  [267, 275],
  [267, 279],
  [267, 283],
  [267, 287],
  [267, 291],
  [267, 293],
  [267, 297],
  [269, 271],
  [269, 275],
  [269, 279],
  [269, 283]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [269, 285],
  [269, 289],
  [269, 293],
  [269, 297],
  [271, 273],
  [271, 275],
  [271, 279],
  [271, 283],
  [271, 287],
  [271, 291],
  [271, 293],
  [271, 297],
  [273, 275],
  [273, 279],
  [273, 285],
  [273, 297],
  [275, 283],
  [275, 285],
  [275, 287],
  [275, 289]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [275, 291],
  [275, 293],
  [275, 295],
  [279, 283],
  [279, 285],
  [279, 287],
  [279, 289],
  [279, 291],
  [279, 293],
  [279, 295],
  [283, 285],
  [283, 289],
  [283, 291],
  [283, 293],
  [283, 295],
  [283, 297],
  [285, 287],
  [285, 291],
  [285, 293],
  [285, 297]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [287, 289],
  [287, 293],
  [287, 297],
  [289, 291],
  [289, 293],
  [289, 297],
  [291, 293],
  [291, 297],
  [293, 295],
  [293, 297],
  [295, 297],
  [305, 315],
  [305, 319],
  [305, 337],
  [305, 339],
  [307, 313],
  [307, 315],
  [307, 317],
  [307, 319],
  [307, 337]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [307, 339],
  [309, 315],
  [309, 319],
  [309, 337],
  [309, 339],
  [311, 313],
  [311, 315],
  [311, 317],
  [311, 319],
  [311, 337],
  [311, 339],
  [313, 315],
  [313, 319],
  [313, 337],
  [313, 339],
  [315, 317],
  [315, 319],
  [315, 327],
  [315, 329],
  [315, 333]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [315, 337],
  [315, 339],
  [315, 341],
  [317, 319],
  [317, 337],
  [317, 339],
  [319, 327],
  [319, 329],
  [319, 331],
  [319, 333],
  [319, 335],
  [319, 337],
  [319, 339],
  [327, 337],
  [327, 339],
  [329, 337],
  [329, 339],
  [331, 337],
  [331, 339],
  [333, 337]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [333, 339],
  [335, 337],
  [335, 339],
  [337, 339],
  [337, 341],
  [339, 341],
  [345, 355],
  [345, 359],
  [345, 379],
  [347, 355],
  [347, 359],
  [347, 365],
  [347, 367],
  [347, 371],
  [347, 379],
  [349, 355],
  [349, 359],
  [349, 379],
  [351, 355],
  [351, 359]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [351, 365],
  [351, 367],
  [351, 371],
  [351, 379],
  [353, 359],
  [353, 379],
  [355, 359],
  [355, 365],
  [355, 367],
  [355, 369],
  [355, 371],
  [355, 373],
  [355, 379],
  [359, 365],
  [359, 367],
  [359, 369],
  [359, 371],
  [359, 373],
  [359, 375],
  [359, 379]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [365, 367],
  [365, 371],
  [365, 373],
  [365, 379],
  [367, 369],
  [367, 373],
  [367, 379],
  [369, 371],
  [369, 379],
  [371, 373],
  [371, 379],
  [373, 379],
  [375, 379],
  [385, 391],
  [385, 395],
  [385, 399],
  [385, 413],
  [385, 415],
  [387, 389],
  [387, 391]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [387, 393],
  [387, 395],
  [387, 397],
  [387, 399],
  [387, 403],
  [387, 407],
  [387, 411],
  [387, 413],
  [387, 415],
  [387, 417],
  [389, 391],
  [389, 395],
  [389, 399],
  [389, 403],
  [389, 413],
  [389, 415],
  [391, 393],
  [391, 397],
  [391, 403],
  [391, 405]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [391, 407],
  [391, 409],
  [391, 411],
  [391, 417],
  [393, 395],
  [393, 399],
  [393, 403],
  [393, 413],
  [393, 415],
  [395, 397],
  [395, 403],
  [395, 405],
  [395, 407],
  [395, 409],
  [395, 411],
  [395, 413],
  [395, 415],
  [395, 417],
  [397, 399],
  [397, 403]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [397, 407],
  [397, 413],
  [397, 415],
  [399, 403],
  [399, 405],
  [399, 407],
  [399, 409],
  [399, 411],
  [399, 413],
  [399, 415],
  [399, 417],
  [403, 405],
  [403, 411],
  [403, 413],
  [403, 415],
  [403, 417],
  [405, 407],
  [405, 413],
  [405, 415],
  [407, 411]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [407, 413],
  [407, 415],
  [407, 417],
  [409, 413],
  [409, 415],
  [411, 413],
  [411, 415],
  [413, 415],
  [413, 417],
  [415, 417],
  [463, 469],
  [463, 473],
  [463, 477],
  [463, 493],
  [465, 467],
  [465, 469],
  [465, 471],
  [465, 473],
  [465, 477],
  [465, 483]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [465, 485],
  [465, 493],
  [467, 469],
  [467, 473],
  [467, 477],
  [467, 483],
  [467, 485],
  [467, 487],
  [467, 493],
  [469, 471],
  [469, 475],
  [469, 479],
  [469, 483],
  [469, 485],
  [469, 487],
  [469, 489],
  [469, 491],
  [471, 473],
  [471, 477],
  [471, 483]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [471, 485],
  [471, 487],
  [471, 493],
  [473, 475],
  [473, 479],
  [473, 483],
  [473, 485],
  [473, 487],
  [473, 489],
  [473, 491],
  [475, 477],
  [477, 479],
  [477, 483],
  [477, 485],
  [477, 487],
  [477, 489],
  [477, 491],
  [479, 483],
  [479, 485],
  [479, 493]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [483, 485],
  [483, 487],
  [483, 493],
  [485, 487],
  [485, 493],
  [487, 493],
  [489, 493],
  [491, 493],
  [533, 535],
  [533, 545],
  [535, 543],
  [535, 547],
  [535, 551],
  [535, 555],
  [535, 557],
  [535, 563],
  [535, 565],
  [535, 567],
  [543, 545],
  [543, 549]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [543, 553],
  [543, 569],
  [545, 547],
  [545, 551],
  [545, 555],
  [545, 557],
  [545, 563],
  [545, 565],
  [545, 567],
  [547, 549],
  [547, 553],
  [547, 563],
  [547, 569],
  [549, 551],
  [549, 553],
  [549, 555],
  [549, 559],
  [549, 563],
  [549, 565],
  [551, 553]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [551, 563],
  [553, 555],
  [553, 559],
  [553, 563],
  [553, 565],
  [553, 567],
  [555, 563],
  [559, 563],
  [563, 569],
  [565, 569],
  [567, 569],
  [573, 585],
  [573, 589],
  [573, 599],
  [573, 603],
  [573, 605],
  [577, 585],
  [577, 589],
  [577, 603],
  [577, 605]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [585, 587],
  [585, 591],
  [585, 599],
  [585, 603],
  [587, 589],
  [587, 599],
  [587, 603],
  [587, 605],
  [589, 591],
  [589, 603],
  [591, 599],
  [591, 603],
  [591, 605],
  [599, 603],
  [599, 605],
  [603, 605],
  [230, 234, 238, 248, 260, 262],
  [306, 310, 314, 318, 336, 338],
  [572, 576, 584, 586, 590, 602, 604],
  [534, 542, 544, 546, 548, 552, 562, 564, 566]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [462, 464, 466, 468, 470, 472, 476, 478, 482, 484, 486, 488, 490],
  [386, 390, 394, 398, 402, 406, 412, 414],
  [464, 468, 472, 476, 482, 484, 486, 492],
  [346, 350, 354, 358, 366, 370, 372, 378],
  [154, 158, 164, 168, 172, 174, 180, 186],
  [230, 234, 238, 248, 254, 260, 266, 270, 274, 278, 284, 288, 290, 294, 296],
  [266, 268, 270, 274, 278, 282, 284, 286, 288, 290, 294, 296],
  [46, 48, 50, 64, 66, 68, 70, 228, 230, 246, 248, 250, 252, 262, 264],
  [38, 48, 52, 56, 62, 66, 70, 72],
  [38, 48, 52, 56, 62, 64, 70, 72],
  [38, 48, 52, 56, 60, 64, 66, 70, 72],
  [346, 350, 354, 358, 364, 368, 372, 378],
  [114, 118, 126, 128, 132, 136, 142, 144, 146, 148],
  [114, 118, 128, 132, 136, 138, 140, 146, 148],
  [128, 146, 266, 268, 270, 272, 278, 282, 284, 286, 288, 290, 292, 294, 296],
  [154, 158, 164, 184, 228, 232, 236, 246, 248, 250, 252, 254, 256, 262, 264],
  [46, 48, 50, 52, 54, 60, 64, 66, 68, 70, 72, 304, 306, 328, 340],
  [46, 50, 54, 58, 62, 64, 66, 68, 74, 390, 394, 398, 402, 412, 414],
  [314, 318, 336, 338, 384, 386, 388, 392, 396, 402, 404, 406, 408, 410, 416],
  [164, 168, 184, 186, 304, 306, 308, 310, 312, 318, 326, 328, 330, 332, 340]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [262, 264, 304, 306, 308, 310, 312, 314, 316, 326, 328, 330, 332, 334, 336],
  [126, 130, 134, 144, 146, 384, 386, 394, 398, 402, 404, 406, 408, 414, 416],
  [114, 118, 126, 130, 136, 138, 140, 142, 144, 146, 306, 310, 318, 338, 340],
  [38, 52, 56, 60, 62, 66, 70, 74, 116, 126, 130, 134, 140, 144, 148],
  [126, 130, 140, 144, 148, 304, 306, 308, 310, 318, 326, 328, 332, 336, 340],
  [234, 238, 256, 260, 262, 304, 306, 308, 312, 316, 326, 328, 330, 334, 340],
  [534, 544, 548, 552, 562, 568],
  [260, 264, 304, 306, 308, 310, 312, 314, 316, 326, 328, 330, 332, 334, 338],
  [38, 52, 56, 60, 62, 66, 72, 74, 116, 126, 130, 134, 140, 144, 146],
  [38, 46, 48, 50, 56, 60, 64, 66, 68, 70, 72, 230, 248, 252, 264],
  [344, 346, 348, 350, 352, 354, 358, 364, 366, 368, 370, 372, 374],
  [126, 128, 140, 144, 146, 266, 268, 270, 272, 282, 284, 286, 288, 290, 294],
  [38, 48, 52, 56, 60, 66, 70, 268, 274, 278, 282, 286, 290, 292, 296],
  [386, 390, 394, 398, 404, 412, 414],
  [266, 270, 274, 278, 282, 284, 288, 292, 296],
  [468, 472, 476, 482, 484, 492, 532, 542, 546, 550, 554, 556, 562, 564, 566],
  [126, 130, 134, 144, 148, 384, 386, 394, 398, 402, 404, 406, 408, 412, 416],
  [354, 358, 366, 378, 462, 464, 466, 470, 474, 478, 482, 484, 486, 488, 490],
  [228, 232, 246, 252, 256, 262, 264, 534, 542, 544, 552, 554, 558, 562, 564],
  [304, 308, 328, 332, 340, 534, 542, 544, 546, 548, 554, 558, 562, 564, 566]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [152, 156, 166, 170, 176, 180, 184, 186, 534, 544, 548, 552, 554, 558, 568],
  [344, 346, 350, 358, 364, 366, 368, 372, 378, 576, 584, 588, 598, 602, 604],
  [572, 576, 586, 590, 598, 602],
  [464, 468, 472, 476, 478, 484, 486, 492],
  [464, 468, 472, 476, 478, 482, 486, 492],
  [246, 262, 264, 344, 346, 348, 350, 352, 354, 364, 366, 368, 370, 372, 374],
  [572, 576, 586, 590, 598, 604],
  [344, 346, 348, 350, 358, 364, 366, 368, 370, 372, 378, 584, 588, 602, 604],
  [141],
  [336, 310, 148, 126, 130, 306, 308, 318, 144, 340, 338, 384, 386, 388, 392, 396, 402, 404, 406, 408, 410, 416],
  [307, 396, 386, 388, 392, 384, 402, 404, 406, 408, 410, 416],
  [338, 318, 126, 130, 336, 148, 144, 384, 386, 388, 392, 396, 402, 404, 406, 408, 410, 416],
  [318, 336, 148, 126, 130, 144, 384, 386, 388, 392, 396, 402, 404, 406, 408, 410, 416],
  [319, 264, 260],
  [149, 340, 144, 146, 306, 310, 318, 338, 126],
  [131],
  [397],
  [395, 406, 144, 318, 148, 336, 386, 402, 126],
  [417],
  [415, 336, 144, 318, 148, 386, 126, 402, 406]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [411],
  [391, 336, 126, 318, 386, 148, 402, 144, 406],
  [389, 390, 386, 414, 402, 406, 394],
  [399, 336, 126, 318, 386, 148, 402, 144, 406, 388],
  [336, 148, 126, 318, 386, 144, 402, 406, 394, 414],
  [47],
  [63, 262, 264, 252, 228, 230, 246, 248, 250],
  [51, 70, 66, 62, 116, 126, 134, 144, 148],
  [73, 56, 66, 38, 52, 70, 62, 116, 126, 134, 144, 148],
  [56, 38, 66, 62, 52, 70, 116, 126, 134, 144, 148],
  [57, 304, 306, 340, 328],
  [52, 70, 304, 306, 66, 328, 340, 62, 116, 126, 134, 144, 148],
  [70, 66, 230, 248, 252, 264, 304, 306, 328, 340, 62, 116, 126, 134, 144, 148],
  [187, 262, 264, 228, 232, 236, 246, 248, 250, 252, 254, 256],
  [184, 164, 262, 228, 232, 236, 246, 248, 250, 252, 254, 256, 264, 304, 308, 306, 310, 312, 318, 326, 328, 330, 332, 340],
  [164, 262, 228, 232, 236, 246, 248, 250, 252, 254, 256, 264, 304, 308, 306, 310, 312, 318, 326, 328, 330, 332, 340],
  [604, 576, 598, 346, 350, 344, 364, 366, 368, 348, 372, 370, 358, 378, 584, 588],
  [576, 598, 346, 350, 344, 364, 366, 368, 348, 372, 370, 358, 378, 584, 588],
  [577, 588, 350, 344, 364, 366, 368, 348, 372, 370, 358, 378, 584, 346],
  [588, 584, 346, 350, 344, 364, 366, 368, 348, 372, 370, 358, 378]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [585],
  [586, 572, 576, 590, 602],
  [262, 248, 370, 354, 264, 344, 350, 346, 352, 364, 366, 368, 348, 372, 374],
  [337, 312, 260, 306, 304, 310, 308, 264, 326, 328, 330, 332],
  [144, 126, 306, 340, 318, 338, 310, 326, 336, 308, 328, 332, 304],
  [145],
  [127],
  [359, 370, 262, 264, 344, 350, 346, 246, 364, 366, 368, 348, 372],
  [371],
  [354, 350, 358, 346, 364, 368, 372],
  [67],
  [117],
  [135],
  [62, 52, 146, 328, 340, 304, 306, 148],
  [52, 148, 328, 340, 304, 306, 146],
  [230, 248, 70, 72, 56, 64, 68, 50, 60, 48, 38, 264],
  [231, 308, 306, 304, 312, 316, 326, 328, 330, 334, 340],
  [265],
  [317],
  [313]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [337, 260],
  [336, 338, 310, 318, 306],
  [146, 338, 310, 318, 306],
  [467],
  [367],
  [379],
  [469, 478, 354, 464, 462, 358, 484, 486, 488, 482],
  [471],
  [477, 482, 464, 354, 478, 484, 486, 358],
  [491, 476, 478, 468, 484, 486, 464],
  [473, 490, 464, 354, 478, 358, 484, 486, 482],
  [482, 354, 464, 358, 478, 484, 486, 468],
  [483],
  [468, 476, 464, 478, 484, 486, 490, 472],
  [71, 146],
  [72, 60, 56, 62, 38, 146, 52],
  [589],
  [60, 282, 38, 278, 52, 56, 70, 274, 268, 286, 290, 292, 296, 62, 146],
  [61],
  [291]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [293],
  [267, 38, 56, 70, 52, 282, 278, 274, 296],
  [38, 56, 52, 70, 282, 278, 274, 296, 270, 284],
  [365],
  [478, 484, 358, 464, 354, 486],
  [484, 464, 486, 358, 354],
  [464, 486, 358, 354],
  [386, 406, 336, 318, 402, 148],
  [387, 64, 62, 50, 68, 74, 54, 58],
  [407],
  [412, 390, 394, 414, 398, 386],
  [547],
  [534, 552, 548, 544, 562],
  [551],
  [476, 472, 468, 484, 556, 542, 532, 554, 562, 564, 566],
  [262, 359],
  [413, 146],
  [398, 394, 386, 146, 414, 402],
  [53, 68, 70, 56, 64, 50, 248, 230],
  [53, 230, 248]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [63],
  [279, 128, 146],
  [273, 286, 38, 70, 56, 282, 268, 52],
  [297, 128, 146],
  [268, 286, 282, 38, 70, 56, 52],
  [269, 56, 70, 38, 52],
  [282, 56, 70, 52, 38],
  [399, 336, 318, 338, 314],
  [393],
  [389],
  [395, 338, 318, 336, 314, 402, 386],
  [338, 314, 318, 336, 386, 402],
  [283, 230, 260, 238, 234, 248, 254],
  [314, 318, 336, 386, 402],
  [318, 336, 386, 402],
  [336, 402, 386],
  [415],
  [555],
  [552, 544, 252, 256, 228, 232, 246, 262, 534, 562],
  [544, 534, 340, 308, 328, 304, 332, 562, 252, 256, 228, 232, 246, 262]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [465, 556, 566, 542, 564, 532, 562],
  [545, 354, 358],
  [562, 354, 340, 308, 328, 304, 332, 252, 256, 228, 232, 246, 262],
  [354, 186, 166, 176, 180, 184, 170, 156, 152, 340, 308, 328, 304, 332, 252, 256, 228, 232, 246, 262],
  [337],
  [71, 387],
  [57, 398, 390, 394, 412, 402],
  [386],
  [59],
  [73],
  [75],
  [52, 38],
  [53],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 360 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 260 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])) else (if i < 300 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []) else (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []))))) else (if i < 540 then (if i < 440 then (if i < 400 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])))) else (if i < 640 then (if i < 580 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD []) else (if i < 600 then rowsAtPart29[i-580]?.getD [] else (if i < 620 then rowsAtPart30[i-600]?.getD [] else rowsAtPart31[i-620]?.getD []))) else (if i < 680 then (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD []) else (if i < 700 then rowsAtPart34[i-680]?.getD [] else (if i < 720 then rowsAtPart35[i-700]?.getD [] else rowsAtPart36[i-720]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 0, 14),
  (1, 1, 0, 15),
  (1, 1, 0, 16),
  (1, 1, 0, 17),
  (1, 1, 0, 18),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 9),
  (1, 1, 4, 12),
  (1, 1, 4, 14),
  (1, 1, 4, 16)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 4, 17),
  (1, 1, 5, 6),
  (1, 1, 5, 7),
  (1, 1, 5, 9),
  (1, 1, 5, 10),
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 5, 14),
  (1, 1, 5, 17),
  (1, 1, 5, 18),
  (1, 1, 6, 7),
  (1, 1, 6, 9),
  (1, 1, 6, 12),
  (1, 1, 6, 16),
  (1, 1, 6, 17),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 7, 12)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 7, 13),
  (1, 1, 7, 14),
  (1, 1, 7, 15),
  (1, 1, 7, 16),
  (1, 1, 7, 17),
  (1, 1, 7, 18),
  (1, 1, 8, 9),
  (1, 1, 8, 16),
  (1, 1, 8, 17),
  (1, 1, 9, 10),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 9, 13),
  (1, 1, 9, 14),
  (1, 1, 9, 15),
  (1, 1, 9, 16),
  (1, 1, 9, 17),
  (1, 1, 9, 18),
  (1, 1, 10, 16),
  (1, 1, 10, 17)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 11, 12),
  (1, 1, 11, 16),
  (1, 1, 11, 17),
  (1, 1, 12, 13),
  (1, 1, 12, 14),
  (1, 1, 12, 15),
  (1, 1, 12, 16),
  (1, 1, 12, 17),
  (1, 1, 13, 14),
  (1, 1, 13, 16),
  (1, 1, 13, 17),
  (1, 1, 14, 16),
  (1, 1, 14, 17),
  (1, 1, 15, 16),
  (1, 1, 15, 17),
  (1, 1, 16, 17),
  (1, 1, 16, 18),
  (1, 1, 17, 18),
  (1, 3, 0, 1),
  (1, 3, 0, 6)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 0, 8),
  (1, 3, 0, 10),
  (1, 3, 0, 13),
  (1, 3, 0, 15),
  (1, 3, 0, 17),
  (1, 3, 1, 2),
  (1, 3, 1, 7),
  (1, 3, 1, 9),
  (1, 3, 1, 11),
  (1, 3, 1, 14),
  (1, 3, 1, 16),
  (1, 3, 1, 17),
  (1, 3, 2, 6),
  (1, 3, 2, 8),
  (1, 3, 2, 10),
  (1, 3, 2, 13),
  (1, 3, 2, 15),
  (1, 3, 2, 17),
  (1, 3, 6, 7),
  (1, 3, 6, 8)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 6, 9),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 6, 13),
  (1, 3, 6, 16),
  (1, 3, 6, 17),
  (1, 3, 7, 8),
  (1, 3, 7, 10),
  (1, 3, 7, 13),
  (1, 3, 7, 15),
  (1, 3, 7, 17),
  (1, 3, 8, 9),
  (1, 3, 8, 11),
  (1, 3, 8, 14),
  (1, 3, 8, 15),
  (1, 3, 8, 16),
  (1, 3, 8, 17),
  (1, 3, 9, 10),
  (1, 3, 9, 13),
  (1, 3, 9, 15)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 10, 11),
  (1, 3, 10, 14),
  (1, 3, 10, 16),
  (1, 3, 10, 17),
  (1, 3, 11, 13),
  (1, 3, 11, 15),
  (1, 3, 11, 17),
  (1, 3, 12, 15),
  (1, 3, 12, 17),
  (1, 3, 13, 14),
  (1, 3, 13, 15),
  (1, 3, 13, 16),
  (1, 3, 13, 17),
  (1, 3, 14, 17),
  (1, 3, 15, 16),
  (1, 3, 15, 17),
  (1, 3, 16, 17),
  (1, 4, 0, 6),
  (1, 4, 1, 8),
  (1, 4, 1, 16)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 1, 17),
  (1, 4, 2, 6),
  (1, 4, 3, 8),
  (1, 4, 3, 16),
  (1, 4, 3, 17),
  (1, 4, 6, 7),
  (1, 4, 6, 9),
  (1, 4, 6, 12),
  (1, 4, 6, 14),
  (1, 4, 6, 16),
  (1, 4, 6, 17),
  (1, 4, 8, 16),
  (1, 4, 10, 16),
  (1, 4, 11, 16),
  (1, 4, 14, 16),
  (1, 4, 16, 17),
  (1, 6, 0, 16),
  (1, 6, 1, 3),
  (1, 6, 1, 5),
  (1, 6, 1, 9)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 1, 14),
  (1, 6, 1, 16),
  (1, 6, 1, 17),
  (1, 6, 1, 18),
  (1, 6, 2, 16),
  (1, 6, 3, 9),
  (1, 6, 3, 12),
  (1, 6, 3, 17),
  (1, 6, 3, 18),
  (1, 6, 4, 16),
  (1, 6, 5, 9),
  (1, 6, 5, 12),
  (1, 6, 5, 17),
  (1, 6, 5, 18),
  (1, 6, 9, 10),
  (1, 6, 9, 16),
  (1, 6, 10, 16),
  (1, 6, 10, 17),
  (1, 6, 10, 18),
  (1, 6, 11, 16)
]

def keysAtPart9 : Array (Key) := #[
  (1, 6, 12, 16),
  (1, 6, 12, 17),
  (1, 6, 13, 16),
  (1, 6, 13, 17),
  (1, 6, 14, 16),
  (1, 6, 16, 17),
  (1, 6, 16, 18),
  (1, 6, 17, 18),
  (1, 7, 0, 1),
  (1, 7, 0, 4),
  (1, 7, 0, 6),
  (1, 7, 0, 8),
  (1, 7, 0, 10),
  (1, 7, 0, 12),
  (1, 7, 0, 13),
  (1, 7, 0, 15),
  (1, 7, 1, 2),
  (1, 7, 1, 4),
  (1, 7, 1, 6),
  (1, 7, 1, 8)
]

def keysAtPart10 : Array (Key) := #[
  (1, 7, 1, 9),
  (1, 7, 1, 11),
  (1, 7, 1, 13),
  (1, 7, 1, 15),
  (1, 7, 2, 3),
  (1, 7, 2, 4),
  (1, 7, 2, 6),
  (1, 7, 2, 8),
  (1, 7, 2, 10),
  (1, 7, 2, 12),
  (1, 7, 2, 13),
  (1, 7, 2, 15),
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 3, 9),
  (1, 7, 3, 15),
  (1, 7, 4, 8),
  (1, 7, 4, 9),
  (1, 7, 4, 10),
  (1, 7, 4, 11)
]

def keysAtPart11 : Array (Key) := #[
  (1, 7, 4, 12),
  (1, 7, 4, 13),
  (1, 7, 4, 14),
  (1, 7, 6, 8),
  (1, 7, 6, 9),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 12),
  (1, 7, 6, 13),
  (1, 7, 6, 14),
  (1, 7, 8, 9),
  (1, 7, 8, 11),
  (1, 7, 8, 12),
  (1, 7, 8, 13),
  (1, 7, 8, 14),
  (1, 7, 8, 15),
  (1, 7, 9, 10),
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 7, 9, 15)
]

def keysAtPart12 : Array (Key) := #[
  (1, 7, 10, 11),
  (1, 7, 10, 13),
  (1, 7, 10, 15),
  (1, 7, 11, 12),
  (1, 7, 11, 13),
  (1, 7, 11, 15),
  (1, 7, 12, 13),
  (1, 7, 12, 15),
  (1, 7, 13, 14),
  (1, 7, 13, 15),
  (1, 7, 14, 15),
  (1, 8, 0, 5),
  (1, 8, 0, 7),
  (1, 8, 0, 16),
  (1, 8, 0, 17),
  (1, 8, 1, 4),
  (1, 8, 1, 5),
  (1, 8, 1, 6),
  (1, 8, 1, 7),
  (1, 8, 1, 16)
]

def keysAtPart13 : Array (Key) := #[
  (1, 8, 1, 17),
  (1, 8, 2, 5),
  (1, 8, 2, 7),
  (1, 8, 2, 16),
  (1, 8, 2, 17),
  (1, 8, 3, 4),
  (1, 8, 3, 5),
  (1, 8, 3, 6),
  (1, 8, 3, 7),
  (1, 8, 3, 16),
  (1, 8, 3, 17),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 16),
  (1, 8, 4, 17),
  (1, 8, 5, 6),
  (1, 8, 5, 7),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 14)
]

def keysAtPart14 : Array (Key) := #[
  (1, 8, 5, 16),
  (1, 8, 5, 17),
  (1, 8, 5, 18),
  (1, 8, 6, 7),
  (1, 8, 6, 16),
  (1, 8, 6, 17),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 13),
  (1, 8, 7, 14),
  (1, 8, 7, 15),
  (1, 8, 7, 16),
  (1, 8, 7, 17),
  (1, 8, 11, 16),
  (1, 8, 11, 17),
  (1, 8, 12, 16),
  (1, 8, 12, 17),
  (1, 8, 13, 16),
  (1, 8, 13, 17),
  (1, 8, 14, 16)
]

def keysAtPart15 : Array (Key) := #[
  (1, 8, 14, 17),
  (1, 8, 15, 16),
  (1, 8, 15, 17),
  (1, 8, 16, 17),
  (1, 8, 16, 18),
  (1, 8, 17, 18),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 18),
  (1, 9, 2, 6),
  (1, 9, 2, 8),
  (1, 9, 2, 11),
  (1, 9, 2, 12),
  (1, 9, 2, 14),
  (1, 9, 2, 18),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 18),
  (1, 9, 4, 6),
  (1, 9, 4, 8)
]

def keysAtPart16 : Array (Key) := #[
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 14),
  (1, 9, 4, 18),
  (1, 9, 5, 8),
  (1, 9, 5, 18),
  (1, 9, 6, 8),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 6, 15),
  (1, 9, 6, 18),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 8, 15),
  (1, 9, 8, 16),
  (1, 9, 8, 18)
]

def keysAtPart17 : Array (Key) := #[
  (1, 9, 11, 12),
  (1, 9, 11, 14),
  (1, 9, 11, 15),
  (1, 9, 11, 18),
  (1, 9, 12, 13),
  (1, 9, 12, 15),
  (1, 9, 12, 18),
  (1, 9, 13, 14),
  (1, 9, 13, 18),
  (1, 9, 14, 15),
  (1, 9, 14, 18),
  (1, 9, 15, 18),
  (1, 9, 16, 18),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 2, 16),
  (1, 10, 2, 17),
  (1, 10, 3, 4),
  (1, 10, 3, 5)
]

def keysAtPart18 : Array (Key) := #[
  (1, 10, 3, 6),
  (1, 10, 3, 7),
  (1, 10, 3, 8),
  (1, 10, 3, 9),
  (1, 10, 3, 11),
  (1, 10, 3, 13),
  (1, 10, 3, 15),
  (1, 10, 3, 16),
  (1, 10, 3, 17),
  (1, 10, 3, 18),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 9),
  (1, 10, 4, 11),
  (1, 10, 4, 16),
  (1, 10, 4, 17),
  (1, 10, 5, 6),
  (1, 10, 5, 8),
  (1, 10, 5, 11),
  (1, 10, 5, 12)
]

def keysAtPart19 : Array (Key) := #[
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 5, 15),
  (1, 10, 5, 18),
  (1, 10, 6, 7),
  (1, 10, 6, 9),
  (1, 10, 6, 11),
  (1, 10, 6, 16),
  (1, 10, 6, 17),
  (1, 10, 7, 8),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 7, 15),
  (1, 10, 7, 16),
  (1, 10, 7, 17),
  (1, 10, 7, 18),
  (1, 10, 8, 9),
  (1, 10, 8, 11)
]

def keysAtPart20 : Array (Key) := #[
  (1, 10, 8, 13),
  (1, 10, 8, 16),
  (1, 10, 8, 17),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 14),
  (1, 10, 9, 15),
  (1, 10, 9, 16),
  (1, 10, 9, 17),
  (1, 10, 9, 18),
  (1, 10, 11, 12),
  (1, 10, 11, 15),
  (1, 10, 11, 16),
  (1, 10, 11, 17),
  (1, 10, 11, 18),
  (1, 10, 12, 13),
  (1, 10, 12, 16),
  (1, 10, 12, 17),
  (1, 10, 13, 15)
]

def keysAtPart21 : Array (Key) := #[
  (1, 10, 13, 16),
  (1, 10, 13, 17),
  (1, 10, 13, 18),
  (1, 10, 14, 16),
  (1, 10, 14, 17),
  (1, 10, 15, 16),
  (1, 10, 15, 17),
  (1, 10, 16, 17),
  (1, 10, 16, 18),
  (1, 10, 17, 18),
  (1, 12, 3, 6),
  (1, 12, 3, 8),
  (1, 12, 3, 10),
  (1, 12, 3, 18),
  (1, 12, 4, 5),
  (1, 12, 4, 6),
  (1, 12, 4, 7),
  (1, 12, 4, 8),
  (1, 12, 4, 10),
  (1, 12, 4, 13)
]

def keysAtPart22 : Array (Key) := #[
  (1, 12, 4, 14),
  (1, 12, 4, 18),
  (1, 12, 5, 6),
  (1, 12, 5, 8),
  (1, 12, 5, 10),
  (1, 12, 5, 13),
  (1, 12, 5, 14),
  (1, 12, 5, 15),
  (1, 12, 5, 18),
  (1, 12, 6, 7),
  (1, 12, 6, 9),
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 6, 15),
  (1, 12, 6, 16),
  (1, 12, 6, 17),
  (1, 12, 7, 8),
  (1, 12, 7, 10),
  (1, 12, 7, 13)
]

def keysAtPart23 : Array (Key) := #[
  (1, 12, 7, 14),
  (1, 12, 7, 15),
  (1, 12, 7, 18),
  (1, 12, 8, 9),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 8, 15),
  (1, 12, 8, 16),
  (1, 12, 8, 17),
  (1, 12, 9, 10),
  (1, 12, 10, 11),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 10, 15),
  (1, 12, 10, 16),
  (1, 12, 10, 17),
  (1, 12, 11, 13),
  (1, 12, 11, 14),
  (1, 12, 11, 18)
]

def keysAtPart24 : Array (Key) := #[
  (1, 12, 13, 14),
  (1, 12, 13, 15),
  (1, 12, 13, 18),
  (1, 12, 14, 15),
  (1, 12, 14, 18),
  (1, 12, 15, 18),
  (1, 12, 16, 18),
  (1, 12, 17, 18),
  (1, 14, 0, 1),
  (1, 14, 0, 6),
  (1, 14, 1, 5),
  (1, 14, 1, 7),
  (1, 14, 1, 9),
  (1, 14, 1, 11),
  (1, 14, 1, 12),
  (1, 14, 1, 15),
  (1, 14, 1, 16),
  (1, 14, 1, 17),
  (1, 14, 5, 6),
  (1, 14, 5, 8)
]

def keysAtPart25 : Array (Key) := #[
  (1, 14, 5, 10),
  (1, 14, 5, 18),
  (1, 14, 6, 7),
  (1, 14, 6, 9),
  (1, 14, 6, 11),
  (1, 14, 6, 12),
  (1, 14, 6, 15),
  (1, 14, 6, 16),
  (1, 14, 6, 17),
  (1, 14, 7, 8),
  (1, 14, 7, 10),
  (1, 14, 7, 15),
  (1, 14, 7, 18),
  (1, 14, 8, 9),
  (1, 14, 8, 10),
  (1, 14, 8, 11),
  (1, 14, 8, 13),
  (1, 14, 8, 15),
  (1, 14, 8, 16),
  (1, 14, 9, 10)
]

def keysAtPart26 : Array (Key) := #[
  (1, 14, 9, 15),
  (1, 14, 10, 11),
  (1, 14, 10, 13),
  (1, 14, 10, 15),
  (1, 14, 10, 16),
  (1, 14, 10, 17),
  (1, 14, 11, 15),
  (1, 14, 13, 15),
  (1, 14, 15, 18),
  (1, 14, 16, 18),
  (1, 14, 17, 18),
  (1, 15, 1, 7),
  (1, 15, 1, 9),
  (1, 15, 1, 14),
  (1, 15, 1, 16),
  (1, 15, 1, 17),
  (1, 15, 3, 7),
  (1, 15, 3, 9),
  (1, 15, 3, 16),
  (1, 15, 3, 17)
]

def keysAtPart27 : Array (Key) := #[
  (1, 15, 7, 8),
  (1, 15, 7, 10),
  (1, 15, 7, 14),
  (1, 15, 7, 16),
  (1, 15, 8, 9),
  (1, 15, 8, 14),
  (1, 15, 8, 16),
  (1, 15, 8, 17),
  (1, 15, 9, 10),
  (1, 15, 9, 16),
  (1, 15, 10, 14),
  (1, 15, 10, 16),
  (1, 15, 10, 17),
  (1, 15, 14, 16),
  (1, 15, 14, 17),
  (1, 15, 16, 17),
  (2, 198058, 0, 0),
  (2, 198314, 0, 0),
  (2, 198122, 0, 0),
  (2, 230906, 0, 0)
]

def keysAtPart28 : Array (Key) := #[
  (2, 257534, 0, 0),
  (2, 207531, 0, 0),
  (2, 203433, 0, 0),
  (2, 207530, 0, 0),
  (2, 183658, 0, 0),
  (2, 75178, 0, 0),
  (2, 73896, 0, 0),
  (2, 123004, 0, 0),
  (2, 217773, 0, 0),
  (2, 209581, 0, 0),
  (2, 223917, 0, 0),
  (2, 217770, 0, 0),
  (2, 248565, 0, 0),
  (2, 211637, 0, 0),
  (2, 65712, 0, 0),
  (2, 98410, 0, 0),
  (2, 256508, 0, 0),
  (2, 199331, 0, 0),
  (2, 198304, 0, 0),
  (2, 229728, 0, 0)
]

def keysAtPart29 : Array (Key) := #[
  (2, 130687, 0, 0),
  (2, 99696, 0, 0),
  (2, 129397, 0, 0),
  (2, 173426, 0, 0),
  (2, 172400, 0, 0),
  (2, 213416, 0, 0),
  (2, 228005, 0, 0),
  (2, 196223, 0, 0),
  (2, 107890, 0, 0),
  (2, 256637, 0, 0),
  (2, 130431, 0, 0),
  (2, 106736, 0, 0),
  (2, 84653, 0, 0),
  (2, 201387, 0, 0),
  (2, 87210, 0, 0),
  (2, 236217, 0, 0),
  (2, 165232, 0, 0),
  (2, 256702, 0, 0),
  (2, 109690, 0, 0),
  (2, 240122, 0, 0)
]

def keysAtPart30 : Array (Key) := #[
  (2, 250533, 0, 0),
  (2, 213736, 0, 0),
  (2, 83306, 0, 0),
  (2, 209577, 0, 0),
  (2, 217769, 0, 0),
  (2, 130175, 0, 0),
  (2, 148842, 0, 0),
  (2, 197344, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 300 then (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 220 then (if i < 180 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))) else (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0))))) else (if i < 460 then (if i < 380 then (if i < 340 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0))) else (if i < 420 then (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0)) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0)))) else (if i < 540 then (if i < 500 then (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0)) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0))) else (if i < 580 then (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0)) else (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else keysAtPart30[i-600]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(82, 115), (95, 119), (103, 127), (108, 129), (118, 133), (124, 137), (129, 143), (130, 145), (131, 147), (132, 149), (572, 0)],
  [(608, 141), (557, 314), (251, 305), (277, 327), (278, 329), (279, 333), (584, 0)],
  [(256, 315), (258, 319), (259, 337), (260, 339), (578, 0)],
  [(578, 314), (610, 307), (261, 309), (266, 311), (282, 341), (609, 0)],
  [(608, 141), (610, 307), (611, 338), (254, 305), (264, 309), (270, 311), (294, 327), (296, 329), (300, 333), (305, 341), (584, 0)],
  [(252, 305), (258, 307), (262, 309), (268, 311), (272, 313), (276, 315), (283, 317), (286, 327), (287, 329), (288, 331), (289, 333), (290, 335), (292, 339), (587, 0)],
  [(608, 141), (84, 115), (97, 119), (116, 131), (126, 137), (128, 139), (133, 143), (582, 0)],
  [(80, 115), (93, 119), (99, 127), (106, 129), (111, 133), (112, 137), (113, 143), (114, 145), (115, 147), (116, 149), (572, 0)],
  [(362, 387), (377, 391), (389, 395), (398, 399), (399, 403), (400, 407), (401, 413), (402, 415), (561, 0)],
  [(615, 131), (616, 397), (354, 385), (371, 389), (384, 393), (391, 405), (393, 409), (394, 411), (397, 417), (612, 0)],
  [(369, 387), (383, 391), (397, 395), (410, 399), (415, 403), (422, 407), (428, 413), (429, 415), (561, 0)],
  [(615, 131), (616, 397), (618, 417), (357, 385), (375, 389), (388, 393), (418, 405), (424, 409), (426, 411), (612, 0)],
  [(366, 387), (382, 391), (394, 395), (407, 399), (412, 403), (419, 407), (425, 413), (426, 415), (561, 0)],
  [(615, 131), (616, 397), (618, 417), (620, 411), (353, 385), (370, 389), (376, 393), (379, 405), (381, 409), (612, 0)],
  [(372, 399), (374, 413), (561, 0)],
  [(615, 131), (616, 397), (618, 417), (620, 411), (355, 385), (385, 393), (404, 405), (406, 409), (612, 0)],
  [(615, 131), (616, 397), (618, 417), (620, 411), (621, 391), (622, 389), (623, 399), (561, 412), (356, 385), (387, 393), (417, 405), (423, 409), (612, 0)],
  [(0, 39), (14, 49), (15, 53), (16, 57), (17, 63), (18, 67), (19, 71), (20, 73), (568, 0)],
  [(625, 47), (26, 49), (32, 51), (63, 65), (64, 67), (65, 69), (66, 71), (567, 0)],
  [(2, 39), (21, 49), (30, 53), (31, 57), (34, 73), (568, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(608, 141), (615, 131), (62, 61), (77, 75), (583, 0)],
  [(608, 141), (615, 131), (628, 73), (568, 48), (25, 61), (29, 75), (583, 0)],
  [(625, 47), (23, 49), (31, 51), (36, 53), (46, 55), (50, 61), (52, 65), (53, 67), (54, 69), (55, 71), (56, 73), (576, 0)],
  [(625, 47), (630, 57), (627, 51), (629, 38), (1, 49), (4, 55), (6, 61), (8, 65), (10, 69), (12, 73), (576, 0)],
  [(625, 47), (630, 57), (627, 51), (631, 52), (3, 39), (22, 49), (38, 61), (40, 65), (42, 69), (44, 73), (589, 0)],
  [(140, 155), (144, 159), (150, 165), (155, 185), (575, 0)],
  [(633, 187), (579, 168), (138, 155), (142, 159), (575, 0)],
  [(633, 187), (634, 184), (139, 155), (143, 159), (151, 169), (152, 173), (153, 175), (154, 181), (564, 0)],
  [(601, 602), (534, 573), (546, 587), (551, 591), (606, 0)],
  [(636, 604), (535, 573), (547, 587), (552, 591), (555, 603), (602, 0)],
  [(538, 603), (539, 605), (607, 0)],
  [(638, 577), (637, 598), (533, 573), (545, 587), (550, 591), (553, 603), (554, 605), (558, 0)],
  [(531, 573), (536, 577), (540, 587), (541, 591), (542, 599), (543, 603), (602, 0)],
  [(640, 585), (602, 598), (558, 604), (554, 0)],
  [(605, 246), (159, 231), (165, 235), (170, 239), (175, 261), (556, 0)],
  [(280, 315), (284, 317), (301, 335), (303, 339), (587, 0)],
  [(608, 141), (615, 131), (584, 148), (136, 147), (614, 0)],
  [(608, 141), (83, 115), (96, 119), (109, 129), (119, 133), (125, 137), (127, 139), (134, 147), (135, 149), (573, 0)],
  [(608, 141), (79, 115), (92, 119), (98, 129), (100, 133), (101, 137), (102, 139), (104, 147), (105, 149), (573, 0)],
  [(324, 353), (326, 355), (338, 375), (605, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(313, 347), (322, 351), (330, 355), (336, 359), (341, 365), (347, 369), (349, 373), (350, 379), (571, 0)],
  [(648, 371), (571, 378), (308, 345), (317, 349), (325, 353), (346, 367), (352, 375), (590, 0)],
  [(9, 39), (27, 49), (41, 53), (53, 57), (64, 63), (68, 65), (71, 71), (72, 73), (569, 0)],
  [(645, 145), (646, 127), (78, 115), (85, 119), (86, 129), (87, 133), (88, 137), (89, 143), (90, 147), (91, 149), (572, 0)],
  [(645, 145), (646, 127), (81, 115), (94, 119), (107, 129), (117, 133), (120, 137), (121, 143), (122, 147), (123, 149), (572, 0)],
  [(608, 141), (615, 131), (645, 145), (646, 127), (650, 67), (651, 117), (652, 135), (630, 57), (631, 70), (11, 39), (61, 61), (75, 73), (76, 75), (588, 0)],
  [(650, 67), (630, 57), (653, 62), (7, 39), (26, 49), (60, 61), (63, 65), (66, 71), (67, 73), (570, 0)],
  [(625, 47), (650, 67), (589, 252), (166, 235), (171, 239), (180, 261), (181, 263), (556, 0)],
  [(157, 235), (158, 239), (160, 257), (161, 261), (162, 263), (585, 0)],
  [(163, 231), (168, 235), (173, 239), (178, 249), (186, 261), (187, 263), (556, 0)],
  [(257, 307), (267, 311), (275, 315), (283, 319), (284, 337), (285, 339), (557, 0)],
  [(255, 307), (265, 311), (271, 315), (272, 319), (273, 337), (274, 339), (557, 0)],
  [(657, 265), (659, 313), (253, 305), (259, 307), (263, 309), (269, 311), (293, 327), (295, 329), (297, 331), (299, 333), (643, 0)],
  [(645, 145), (646, 127), (557, 314), (251, 305), (261, 309), (277, 327), (278, 329), (279, 333), (282, 341), (644, 0)],
  [(645, 145), (646, 127), (650, 67), (651, 117), (652, 135), (657, 265), (658, 317), (659, 313), (661, 336), (253, 305), (263, 309), (293, 327), (295, 329), (297, 331), (301, 335), (304, 341), (660, 260), (614, 149), (656, 231), (156, 229), (175, 247), (176, 249), (179, 251), (180, 253), (185, 263), (654, 52), (626, 63), (43, 71), (632, 0)],
  [(434, 465), (442, 469), (443, 473), (444, 477), (445, 483), (446, 485), (447, 487), (448, 493), (562, 0)],
  [(312, 347), (321, 351), (328, 355), (334, 359), (340, 365), (344, 369), (345, 373), (649, 0)],
  [(314, 347), (323, 351), (332, 355), (339, 359), (343, 365), (348, 369), (351, 373), (649, 0)],
  [(663, 467), (664, 367), (665, 379), (449, 471), (450, 475), (456, 491), (597, 0)],
  [(436, 465), (449, 469), (457, 473), (458, 477), (459, 483), (460, 485), (461, 487), (462, 493), (562, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(663, 467), (664, 367), (665, 379), (667, 471), (432, 463), (470, 475), (475, 489), (476, 491), (597, 0)],
  [(469, 473), (487, 493), (603, 0)],
  [(663, 467), (664, 367), (665, 379), (667, 471), (431, 463), (463, 475), (468, 489), (597, 0)],
  [(663, 467), (667, 471), (668, 477), (669, 491), (670, 473), (562, 492), (433, 463), (486, 489), (560, 0)],
  [(439, 465), (452, 469), (465, 473), (472, 477), (477, 479), (480, 485), (481, 487), (482, 493), (603, 0)],
  [(663, 467), (667, 471), (672, 483), (603, 492), (433, 463), (486, 489), (560, 0)],
  [(608, 141), (615, 131), (645, 145), (646, 127), (650, 67), (651, 117), (652, 135), (11, 39), (43, 53), (55, 57), (61, 61), (66, 63), (75, 73), (76, 75), (588, 0)],
  [(608, 141), (615, 131), (645, 145), (646, 127), (650, 67), (651, 117), (652, 135), (674, 71), (588, 74), (568, 48), (29, 0)],
  [(532, 573), (537, 577), (544, 587), (548, 591), (549, 603), (641, 0)],
  [(650, 67), (675, 72), (592, 48), (28, 0)],
  [(650, 67), (6, 39), (25, 49), (38, 53), (50, 57), (60, 63), (61, 71), (62, 73), (568, 0)],
  [(193, 267), (209, 271), (220, 275), (227, 279), (232, 283), (237, 285), (243, 289), (246, 293), (247, 297), (594, 0)],
  [(679, 291), (194, 267), (202, 269), (210, 271), (221, 275), (228, 279), (233, 283), (238, 285), (241, 287), (244, 289), (248, 295), (249, 297), (566, 0)],
  [(645, 145), (646, 127), (650, 67), (651, 117), (652, 135), (678, 61), (679, 291), (680, 293), (188, 269), (192, 287), (592, 48), (26, 63), (629, 148), (677, 146), (136, 0)],
  [(645, 145), (646, 127), (650, 67), (651, 117), (652, 135), (678, 61), (679, 291), (680, 293), (681, 267), (594, 288), (201, 269), (240, 287), (592, 48), (26, 63), (629, 148), (677, 146), (136, 0)],
  [(648, 371), (664, 367), (665, 379), (311, 347), (320, 351), (327, 355), (333, 359), (342, 373), (563, 0)],
  [(672, 483), (671, 468), (430, 463), (455, 489), (666, 0)],
  [(672, 483), (684, 478), (451, 469), (464, 473), (471, 477), (479, 493), (562, 0)],
  [(672, 483), (685, 484), (453, 469), (466, 473), (473, 477), (478, 479), (484, 493), (604, 0)],
  [(645, 145), (646, 127), (617, 395), (619, 415), (624, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(625, 47), (650, 67), (359, 391), (361, 395), (363, 399), (364, 403), (367, 413), (368, 415), (577, 0)],
  [(365, 387), (380, 391), (392, 395), (405, 399), (416, 405), (420, 413), (421, 415), (593, 0)],
  [(689, 407), (593, 404), (561, 402), (411, 0)],
  [(491, 535), (502, 545), (509, 549), (510, 553), (511, 563), (512, 569), (586, 0)],
  [(691, 547), (586, 568), (501, 543), (529, 565), (530, 567), (559, 0)],
  [(492, 535), (503, 545), (513, 549), (519, 553), (520, 563), (692, 0)],
  [(672, 483), (691, 547), (693, 551), (595, 492), (441, 465), (479, 479), (485, 487), (487, 491), (673, 0)],
  [(648, 371), (657, 265), (664, 367), (683, 365), (307, 345), (310, 347), (316, 349), (319, 351), (324, 353), (326, 355), (335, 369), (337, 373), (338, 375), (647, 246), (642, 248), (174, 0)],
  [(615, 131), (618, 417), (645, 145), (646, 127), (652, 135), (689, 407), (356, 385), (367, 387), (395, 395), (408, 399), (413, 403), (417, 405), (423, 409), (427, 415), (581, 0)],
  [(615, 131), (618, 417), (645, 145), (646, 127), (652, 135), (689, 407), (696, 413), (561, 390), (353, 385), (379, 405), (381, 409), (581, 0)],
  [(657, 265), (678, 61), (3, 39), (22, 49), (44, 73), (655, 0)],
  [(30, 51), (36, 57), (40, 65), (42, 69), (43, 71), (698, 0)],
  [(650, 67), (678, 61), (7, 39), (26, 49), (39, 53), (51, 57), (63, 65), (66, 71), (67, 73), (570, 0)],
  [(608, 141), (645, 145), (646, 127), (679, 291), (190, 267), (198, 269), (206, 271), (213, 273), (223, 283), (224, 285), (225, 287), (226, 289), (229, 295), (591, 0)],
  [(204, 271), (212, 275), (213, 279), (214, 285), (215, 297), (682, 0)],
  [(608, 141), (645, 145), (646, 127), (679, 291), (195, 267), (203, 269), (211, 271), (215, 273), (235, 283), (239, 285), (242, 287), (245, 289), (250, 295), (591, 0)],
  [(645, 145), (646, 127), (650, 67), (651, 117), (652, 135), (678, 61), (679, 291), (680, 293), (700, 63), (702, 273), (629, 148), (110, 129), (136, 147), (701, 279), (703, 297), (677, 274), (189, 267), (205, 271), (217, 285), (219, 289), (222, 295), (574, 0)],
  [(196, 271), (197, 275), (198, 279), (199, 283), (200, 285), (203, 297), (682, 0)],
  [(705, 269), (704, 286), (208, 271), (218, 275), (225, 279), (236, 285), (242, 297), (682, 0)],
  [(616, 397), (618, 417), (620, 411), (689, 407), (355, 385), (363, 387), (372, 389), (385, 393), (403, 403), (404, 405), (406, 409), (578, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(689, 407), (360, 387), (376, 391), (384, 395), (385, 399), (386, 403), (387, 413), (388, 415), (561, 0)],
  [(689, 407), (358, 387), (370, 391), (371, 395), (373, 403), (375, 415), (622, 0)],
  [(616, 397), (618, 417), (620, 411), (689, 407), (708, 393), (709, 389), (354, 385), (391, 405), (393, 409), (578, 0)],
  [(616, 397), (618, 417), (620, 411), (689, 407), (708, 393), (709, 389), (707, 399), (710, 395), (687, 148), (136, 147), (697, 414), (357, 385), (418, 405), (424, 409), (578, 0)],
  [(679, 291), (191, 267), (207, 271), (216, 275), (223, 279), (230, 285), (231, 289), (234, 295), (235, 297), (565, 0)],
  [(625, 47), (650, 67), (657, 265), (658, 317), (659, 313), (678, 61), (689, 407), (711, 338), (687, 148), (254, 305), (260, 307), (264, 309), (270, 311), (294, 327), (296, 329), (298, 331), (300, 333), (302, 335), (305, 341), (136, 147), (580, 262), (630, 57), (656, 231), (674, 71), (167, 235), (172, 239), (177, 249), (183, 255), (185, 261), (699, 53), (712, 283), (706, 38), (1, 49), (2, 51), (4, 55), (8, 65), (10, 69), (12, 73), (576, 0)],
  [(713, 314), (256, 307), (266, 311), (281, 339), (661, 0)],
  [(657, 265), (658, 317), (659, 313), (714, 318), (252, 305), (258, 307), (262, 309), (268, 311), (276, 315), (286, 327), (287, 329), (288, 331), (289, 333), (290, 335), (613, 260), (580, 262), (185, 0)],
  [(615, 131), (616, 397), (618, 417), (620, 411), (645, 145), (646, 127), (652, 135), (689, 407), (708, 393), (709, 389), (357, 385), (368, 387), (396, 395), (409, 399), (414, 403), (418, 405), (424, 409), (427, 413), (715, 336), (610, 307), (596, 148), (269, 311), (291, 319), (303, 339), (136, 147), (662, 0)],
  [(493, 535), (504, 545), (515, 549), (521, 553), (526, 563), (692, 0)],
  [(657, 265), (717, 555), (692, 548), (499, 543), (516, 559), (518, 565), (598, 0)],
  [(691, 547), (717, 555), (718, 552), (500, 543), (514, 549), (522, 559), (524, 565), (525, 567), (599, 0)],
  [(717, 555), (435, 469), (437, 473), (438, 477), (440, 485), (694, 0)],
  [(717, 555), (489, 533), (498, 543), (505, 557), (506, 563), (507, 565), (508, 567), (720, 465), (686, 486), (454, 469), (467, 473), (474, 477), (483, 485), (694, 0)],
  [(717, 555), (695, 359), (721, 545), (719, 534), (488, 533), (490, 543), (494, 557), (496, 565), (497, 567), (720, 465), (686, 486), (454, 469), (467, 473), (474, 477), (483, 485), (694, 0)],
  [(717, 555), (695, 359), (722, 562), (721, 545), (495, 535), (517, 549), (523, 553), (527, 559), (528, 569), (600, 0)],
  [(640, 585), (648, 371), (657, 265), (659, 313), (664, 367), (665, 379), (676, 589), (683, 365), (253, 305), (259, 307), (263, 309), (269, 311), (291, 319), (293, 327), (295, 329), (297, 331), (299, 333), (304, 341), (660, 260), (156, 229), (164, 233), (169, 237), (175, 247), (176, 249), (179, 251), (180, 253), (182, 255), (184, 257), (185, 263), (633, 187), (635, 164), (695, 359), (137, 153), (141, 157), (145, 167), (146, 171), (147, 177), (148, 181), (149, 185), (723, 354), (306, 345), (309, 347), (315, 349), (318, 351), (329, 369), (331, 373), (639, 0)],
  [(700, 63), (33, 51), (47, 55), (58, 59), (69, 65), (73, 69), (76, 75), (688, 0)],
  [(625, 47), (650, 67), (700, 63), (716, 415), (31, 51), (46, 55), (49, 59), (52, 65), (54, 69), (57, 75), (577, 0)],
  [(716, 415), (724, 337), (715, 402), (378, 391), (390, 395), (403, 399), (413, 413), (690, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(650, 67), (700, 63), (5, 39), (24, 49), (37, 53), (49, 57), (58, 71), (59, 73), (568, 0)],
  [(700, 63), (727, 386), (728, 59), (34, 51), (48, 55), (70, 65), (74, 69), (77, 75), (688, 0)],
  [(650, 67), (700, 63), (729, 73), (13, 39), (29, 49), (45, 53), (57, 57), (76, 71), (568, 0)],
  [(608, 141), (615, 131), (645, 145), (646, 127), (650, 67), (651, 117), (652, 135), (678, 61), (700, 63), (727, 386), (729, 73), (730, 75), (359, 391), (361, 395), (363, 399), (364, 403), (367, 413), (725, 71), (726, 57), (583, 148), (588, 146), (136, 0)],
  [(700, 63), (727, 386), (728, 59), (730, 75), (30, 51), (35, 55), (40, 65), (42, 69), (688, 0)],
  [(625, 47), (650, 67), (700, 63), (716, 415), (727, 386), (728, 59), (730, 75), (732, 53), (359, 391), (361, 395), (363, 399), (364, 403), (367, 413), (731, 38), (2, 51), (4, 55), (8, 65), (10, 69), (577, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 668 then (if i < 628 then hintsAtPart0[i-608]?.getD [] else (if i < 648 then hintsAtPart1[i-628]?.getD [] else hintsAtPart2[i-648]?.getD [])) else (if i < 708 then (if i < 688 then hintsAtPart3[i-668]?.getD [] else hintsAtPart4[i-688]?.getD []) else (if i < 728 then hintsAtPart5[i-708]?.getD [] else hintsAtPart6[i-728]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (608+i)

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
theorem allSeedsChunk512 : (List.range' 512 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk528 : (List.range' 528 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk544 : (List.range' 544 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk560 : (List.range' 560 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk576 : (List.range' 576 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk592 : (List.range' 592 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 608) : testSeed i = true := by
  have partition : List.range 608 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) := by decide +kernel
  have all : (List.range 608).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592]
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
theorem allRupChunk120 : (List.range' 120 6).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 126) : testRup i = true := by
  have partition : List.range 126 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 6) := by decide +kernel
  have all : (List.range 126).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 608 733 allSeeds
  · intro j lo hi
    have check := allRup (j-608) (by omega)
    have e : 608+(j-608) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29508_aux

theorem PEqualNP.Outside.L_lib_29508 :
    let N : List (List ℕ) := [[11, 12], [2, 3], [13, 14], [4, 5], [5, 15], [6, 16], [7, 8], [17, 18], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [3, 4, 14], [3, 4], [5, 6], [6, 7], [8, 9, 18], [8, 9]]
    ∀ M : List (List ℕ), M.length = 19 →
      (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 18 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29508_aux.verified M hM
