import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30727_aux
def base : List (List ℕ) := [[9, 10, 18], [2, 3], [14, 15], [4, 16], [5, 6], [6, 7], [7, 8], [0, 8], [0, 17], [1, 10, 11, 18], [2, 11, 12], [1, 12, 13], [1, 2, 13], [1, 2], [3, 4, 15], [3, 4], [4, 5], [0, 1], [2, 11, 12]]
def n : ℕ := 19
def s : ℕ := 5
def t : ℕ := 15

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
  [39, 51],
  [39, 57],
  [39, 59],
  [39, 61],
  [39, 65],
  [39, 67],
  [39, 69],
  [39, 75],
  [47, 49],
  [47, 53],
  [47, 59],
  [47, 67],
  [47, 71],
  [49, 51],
  [49, 57],
  [49, 59],
  [49, 61],
  [49, 65],
  [49, 67]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [49, 69],
  [49, 75],
  [51, 53],
  [51, 59],
  [51, 67],
  [51, 71],
  [53, 57],
  [53, 59],
  [53, 61],
  [53, 65],
  [53, 67],
  [53, 69],
  [53, 75],
  [57, 59],
  [57, 67],
  [57, 71],
  [59, 61],
  [59, 65],
  [59, 67],
  [59, 69]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [59, 71],
  [59, 75],
  [61, 67],
  [61, 71],
  [65, 67],
  [65, 71],
  [67, 69],
  [67, 71],
  [67, 75],
  [69, 71],
  [71, 75],
  [79, 83],
  [79, 85],
  [83, 85],
  [83, 89],
  [83, 93],
  [83, 95],
  [83, 99],
  [83, 101],
  [83, 111]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [85, 89],
  [85, 93],
  [85, 95],
  [85, 97],
  [85, 99],
  [85, 101],
  [85, 103],
  [85, 109],
  [85, 111],
  [115, 145],
  [119, 145],
  [125, 145],
  [129, 145],
  [135, 145],
  [143, 145],
  [153, 159],
  [153, 185],
  [155, 159],
  [155, 167],
  [155, 169]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [155, 177],
  [155, 181],
  [155, 185],
  [155, 187],
  [157, 159],
  [157, 185],
  [159, 167],
  [159, 169],
  [159, 171],
  [159, 173],
  [159, 175],
  [159, 177],
  [159, 179],
  [159, 181],
  [159, 185],
  [159, 187],
  [159, 189],
  [167, 169],
  [167, 177],
  [167, 185]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [167, 187],
  [169, 175],
  [169, 177],
  [169, 179],
  [169, 181],
  [169, 185],
  [169, 187],
  [169, 189],
  [171, 177],
  [171, 185],
  [173, 185],
  [175, 185],
  [175, 187],
  [177, 185],
  [177, 187],
  [179, 185],
  [179, 187],
  [181, 185],
  [181, 187],
  [185, 187]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [185, 189],
  [187, 189],
  [229, 231],
  [229, 235],
  [229, 239],
  [229, 257],
  [229, 261],
  [229, 263],
  [231, 233],
  [231, 235],
  [231, 237],
  [231, 247],
  [231, 249],
  [231, 259],
  [233, 235],
  [233, 239],
  [233, 257],
  [233, 261],
  [233, 263],
  [235, 237]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [235, 239],
  [235, 247],
  [235, 249],
  [235, 253],
  [235, 259],
  [235, 263],
  [237, 239],
  [237, 257],
  [237, 261],
  [237, 263],
  [239, 247],
  [239, 249],
  [239, 251],
  [239, 253],
  [239, 255],
  [239, 257],
  [239, 259],
  [239, 263],
  [239, 265],
  [247, 257]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [247, 261],
  [247, 263],
  [249, 257],
  [249, 261],
  [249, 263],
  [257, 259],
  [259, 261],
  [259, 263],
  [307, 309],
  [307, 313],
  [307, 319],
  [307, 323],
  [307, 325],
  [307, 329],
  [307, 331],
  [307, 335],
  [307, 337],
  [309, 311],
  [309, 315],
  [309, 319]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [309, 327],
  [309, 337],
  [311, 313],
  [311, 319],
  [311, 323],
  [311, 325],
  [311, 329],
  [311, 331],
  [311, 335],
  [311, 337],
  [313, 315],
  [313, 319],
  [313, 327],
  [313, 337],
  [315, 323],
  [315, 325],
  [315, 329],
  [315, 331],
  [315, 333],
  [315, 335]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [315, 341],
  [319, 323],
  [319, 325],
  [319, 327],
  [319, 329],
  [319, 331],
  [319, 333],
  [319, 335],
  [319, 341],
  [323, 325],
  [323, 327],
  [323, 331],
  [323, 337],
  [325, 327],
  [325, 329],
  [325, 335],
  [325, 337],
  [325, 341],
  [327, 329],
  [327, 331]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [327, 335],
  [327, 337],
  [329, 331],
  [329, 337],
  [331, 335],
  [331, 337],
  [331, 341],
  [333, 337],
  [335, 337],
  [337, 341],
  [609, 611],
  [609, 621],
  [609, 625],
  [609, 629],
  [609, 633],
  [609, 637],
  [609, 643],
  [609, 645],
  [611, 613],
  [611, 623]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [613, 621],
  [613, 625],
  [613, 629],
  [613, 633],
  [613, 637],
  [613, 643],
  [613, 645],
  [621, 623],
  [621, 645],
  [623, 625],
  [623, 629],
  [623, 633],
  [623, 637],
  [623, 643],
  [623, 645],
  [625, 645],
  [629, 645],
  [637, 645],
  [643, 645],
  [651, 653]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [651, 657],
  [651, 661],
  [651, 665],
  [651, 679],
  [653, 655],
  [653, 665],
  [653, 667],
  [653, 669],
  [653, 671],
  [653, 673],
  [653, 675],
  [653, 677],
  [653, 683],
  [655, 657],
  [655, 661],
  [655, 665],
  [655, 679],
  [657, 665],
  [657, 667],
  [657, 669]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [657, 671],
  [657, 673],
  [657, 675],
  [657, 677],
  [657, 683],
  [661, 665],
  [661, 667],
  [661, 669],
  [661, 671],
  [661, 673],
  [661, 675],
  [661, 677],
  [661, 683],
  [665, 667],
  [665, 669],
  [665, 671],
  [665, 673],
  [665, 675],
  [665, 679],
  [665, 683]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [667, 679],
  [669, 679],
  [671, 679],
  [673, 679],
  [675, 679],
  [677, 679],
  [679, 683],
  [78, 82, 84, 88, 92, 94, 110],
  [154, 158, 166, 168, 170, 180, 184, 186],
  [652, 656, 660, 664, 678],
  [38, 48, 52, 58, 66, 70],
  [38, 48, 52, 64, 66, 70, 74],
  [652, 656, 660, 668, 670, 672, 674, 678, 682],
  [154, 158, 168, 184, 186],
  [154, 158, 184, 228, 232, 236, 246, 248, 250, 252, 254, 256, 258, 262, 264],
  [230, 234, 238, 256, 260, 262],
  [38, 48, 52, 58, 64, 70, 74, 78, 84, 88, 92, 94, 98, 100, 110],
  [144, 152, 154, 156, 158, 166, 168, 170, 172, 174, 176, 178, 180, 186, 188],
  [114, 118, 124, 128, 134, 142],
  [154, 158, 174, 176, 178, 180, 184, 186, 188, 228, 232, 236, 246, 248, 258]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [154, 158, 168, 174, 176, 178, 180, 184, 188, 308, 312, 318, 322, 324, 334],
  [306, 310, 314, 318, 326, 328, 336, 340],
  [166, 168, 184, 306, 308, 310, 312, 322, 324, 326, 328, 330, 332, 334, 340],
  [306, 310, 314, 318, 324, 326, 330, 336],
  [46, 56, 58, 66, 68, 152, 154, 166, 168, 174, 176, 178, 184, 186, 188],
  [46, 50, 56, 60, 64, 66, 68, 70, 74, 228, 230, 238, 248, 252, 262],
  [608, 612, 620, 622, 624, 628, 636, 642],
  [158, 166, 168, 184, 186, 650, 654, 664, 666, 668, 670, 672, 674, 676, 682],
  [82, 84, 152, 154, 156, 166, 168, 170, 172, 174, 176, 178, 184, 186, 188],
  [78, 82, 88, 92, 94, 96, 98, 100, 102, 108, 110, 608, 612, 622, 644],
  [38, 52, 56, 60, 64, 68, 70, 610, 620, 624, 628, 632, 636, 642, 644],
  [57],
  [609, 68, 38, 52, 70, 60, 64],
  [683],
  [61],
  [65],
  [69],
  [262, 248, 238, 252, 230, 46, 66, 70, 74, 50],
  [239, 154, 184, 158],
  [337, 166, 184, 168]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [181],
  [75],
  [51],
  [177],
  [47],
  [319, 308, 168, 184, 166, 306, 312, 324, 334],
  [329],
  [167],
  [330, 310, 168, 306, 326, 324, 184, 318],
  [331, 318, 158, 154, 184, 168, 324],
  [323, 168, 184],
  [154, 158, 308, 168, 184, 318, 312, 324, 334],
  [651],
  [653, 674, 168, 158, 186, 668, 670, 672, 184],
  [655],
  [679, 186, 168, 158, 184],
  [667],
  [335, 168, 184],
  [311, 154, 184, 158, 318, 324, 168],
  [309, 310, 168, 330, 324, 184, 318]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [154, 330, 168, 324, 184, 318, 158],
  [657, 186, 168, 158, 184],
  [186, 158, 168, 184, 664, 652, 678],
  [613, 52, 38, 70],
  [644, 82, 38, 70, 52, 94, 96, 98, 100, 102, 108, 110, 78, 92, 88],
  [645],
  [92, 78, 38, 52, 82, 94, 110, 70, 88],
  [154, 186, 84, 168, 184, 82],
  [653, 158, 168, 186, 184],
  [186, 84, 184, 168, 82],
  [665],
  [325],
  [82, 38, 52, 70, 156, 186, 152, 168, 170, 172, 174, 178, 184, 154, 188],
  [67, 156, 186, 152, 168, 170, 172, 174, 178, 184, 154, 188],
  [261, 158, 178, 154, 186, 188, 174, 184],
  [233],
  [319, 168, 184],
  [185, 144],
  [154, 186, 252, 262, 238, 230, 168, 184, 248],
  [186, 168, 184, 252, 262, 238, 230, 248]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [168, 184, 252, 262, 238, 230, 248],
  [184, 236, 258, 248, 246, 228, 252, 262, 238, 230],
  [145],
  [154, 186, 168],
  [186, 168],
  [168],
  [235],
  [230, 262, 248],
  [262, 248],
  [248],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 140 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []) else (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])))) else (if i < 300 then (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))) else (if i < 340 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []) else (if i < 360 then rowsAtPart17[i-340]?.getD [] else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 0, 6),
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 13),
  (1, 1, 0, 14),
  (1, 1, 0, 15),
  (1, 1, 0, 18),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 10),
  (1, 1, 4, 14),
  (1, 1, 4, 16),
  (1, 1, 5, 6),
  (1, 1, 5, 9),
  (1, 1, 5, 10),
  (1, 1, 5, 11),
  (1, 1, 5, 13),
  (1, 1, 5, 14)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 5, 15),
  (1, 1, 5, 18),
  (1, 1, 6, 7),
  (1, 1, 6, 10),
  (1, 1, 6, 14),
  (1, 1, 6, 16),
  (1, 1, 7, 9),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 7, 13),
  (1, 1, 7, 14),
  (1, 1, 7, 15),
  (1, 1, 7, 18),
  (1, 1, 9, 10),
  (1, 1, 9, 14),
  (1, 1, 9, 16),
  (1, 1, 10, 11),
  (1, 1, 10, 13),
  (1, 1, 10, 14),
  (1, 1, 10, 15)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 10, 16),
  (1, 1, 10, 18),
  (1, 1, 11, 14),
  (1, 1, 11, 16),
  (1, 1, 13, 14),
  (1, 1, 13, 16),
  (1, 1, 14, 15),
  (1, 1, 14, 16),
  (1, 1, 14, 18),
  (1, 1, 15, 16),
  (1, 1, 16, 18),
  (1, 2, 1, 3),
  (1, 2, 1, 4),
  (1, 2, 3, 4),
  (1, 2, 3, 6),
  (1, 2, 3, 8),
  (1, 2, 3, 9),
  (1, 2, 3, 11),
  (1, 2, 3, 12),
  (1, 2, 3, 17)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 4, 6),
  (1, 2, 4, 8),
  (1, 2, 4, 9),
  (1, 2, 4, 10),
  (1, 2, 4, 11),
  (1, 2, 4, 12),
  (1, 2, 4, 13),
  (1, 2, 4, 16),
  (1, 2, 4, 17),
  (1, 3, 0, 15),
  (1, 3, 2, 15),
  (1, 3, 5, 15),
  (1, 3, 7, 15),
  (1, 3, 10, 15),
  (1, 3, 14, 15),
  (1, 4, 0, 3),
  (1, 4, 0, 16),
  (1, 4, 1, 3),
  (1, 4, 1, 7),
  (1, 4, 1, 8)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 1, 12),
  (1, 4, 1, 14),
  (1, 4, 1, 16),
  (1, 4, 1, 17),
  (1, 4, 2, 3),
  (1, 4, 2, 16),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 4, 3, 16),
  (1, 4, 3, 17),
  (1, 4, 3, 18),
  (1, 4, 7, 8),
  (1, 4, 7, 12),
  (1, 4, 7, 16)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 7, 17),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 13),
  (1, 4, 8, 14),
  (1, 4, 8, 16),
  (1, 4, 8, 17),
  (1, 4, 8, 18),
  (1, 4, 9, 12),
  (1, 4, 9, 16),
  (1, 4, 10, 16),
  (1, 4, 11, 16),
  (1, 4, 11, 17),
  (1, 4, 12, 16),
  (1, 4, 12, 17),
  (1, 4, 13, 16),
  (1, 4, 13, 17),
  (1, 4, 14, 16),
  (1, 4, 14, 17),
  (1, 4, 16, 17)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 16, 18),
  (1, 4, 17, 18),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 14),
  (1, 6, 0, 16),
  (1, 6, 0, 17),
  (1, 6, 1, 2),
  (1, 6, 1, 3),
  (1, 6, 1, 4),
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 15),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 14),
  (1, 6, 2, 16),
  (1, 6, 2, 17),
  (1, 6, 3, 4)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 3, 5),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 12),
  (1, 6, 3, 15),
  (1, 6, 3, 17),
  (1, 6, 4, 5),
  (1, 6, 4, 14),
  (1, 6, 4, 16),
  (1, 6, 4, 17),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 5, 15),
  (1, 6, 5, 17),
  (1, 6, 5, 18),
  (1, 6, 9, 14)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 9, 16),
  (1, 6, 9, 17),
  (1, 6, 10, 14),
  (1, 6, 10, 16),
  (1, 6, 10, 17),
  (1, 6, 14, 15),
  (1, 6, 15, 16),
  (1, 6, 15, 17),
  (1, 8, 1, 2),
  (1, 8, 1, 4),
  (1, 8, 1, 7),
  (1, 8, 1, 9),
  (1, 8, 1, 10),
  (1, 8, 1, 12),
  (1, 8, 1, 13),
  (1, 8, 1, 15),
  (1, 8, 1, 16),
  (1, 8, 2, 3),
  (1, 8, 2, 5),
  (1, 8, 2, 7)
]

def keysAtPart9 : Array (Key) := #[
  (1, 8, 2, 11),
  (1, 8, 2, 16),
  (1, 8, 3, 4),
  (1, 8, 3, 7),
  (1, 8, 3, 9),
  (1, 8, 3, 10),
  (1, 8, 3, 12),
  (1, 8, 3, 13),
  (1, 8, 3, 15),
  (1, 8, 3, 16),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 11),
  (1, 8, 4, 16),
  (1, 8, 5, 9),
  (1, 8, 5, 10),
  (1, 8, 5, 12),
  (1, 8, 5, 13),
  (1, 8, 5, 14),
  (1, 8, 5, 15)
]

def keysAtPart10 : Array (Key) := #[
  (1, 8, 5, 18),
  (1, 8, 7, 9),
  (1, 8, 7, 10),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 13),
  (1, 8, 7, 14),
  (1, 8, 7, 15),
  (1, 8, 7, 18),
  (1, 8, 9, 10),
  (1, 8, 9, 11),
  (1, 8, 9, 13),
  (1, 8, 9, 16),
  (1, 8, 10, 11),
  (1, 8, 10, 12),
  (1, 8, 10, 15),
  (1, 8, 10, 16),
  (1, 8, 10, 18),
  (1, 8, 11, 12),
  (1, 8, 11, 13)
]

def keysAtPart11 : Array (Key) := #[
  (1, 8, 11, 15),
  (1, 8, 11, 16),
  (1, 8, 12, 13),
  (1, 8, 12, 16),
  (1, 8, 13, 15),
  (1, 8, 13, 16),
  (1, 8, 13, 18),
  (1, 8, 14, 16),
  (1, 8, 15, 16),
  (1, 8, 16, 18),
  (1, 16, 0, 1),
  (1, 16, 0, 6),
  (1, 16, 0, 8),
  (1, 16, 0, 10),
  (1, 16, 0, 12),
  (1, 16, 0, 14),
  (1, 16, 0, 17),
  (1, 16, 0, 18),
  (1, 16, 1, 2),
  (1, 16, 1, 7)
]

def keysAtPart12 : Array (Key) := #[
  (1, 16, 2, 6),
  (1, 16, 2, 8),
  (1, 16, 2, 10),
  (1, 16, 2, 12),
  (1, 16, 2, 14),
  (1, 16, 2, 17),
  (1, 16, 2, 18),
  (1, 16, 6, 7),
  (1, 16, 6, 18),
  (1, 16, 7, 8),
  (1, 16, 7, 10),
  (1, 16, 7, 12),
  (1, 16, 7, 14),
  (1, 16, 7, 17),
  (1, 16, 7, 18),
  (1, 16, 8, 18),
  (1, 16, 10, 18),
  (1, 16, 14, 18),
  (1, 16, 17, 18),
  (1, 17, 2, 3)
]

def keysAtPart13 : Array (Key) := #[
  (1, 17, 2, 5),
  (1, 17, 2, 7),
  (1, 17, 2, 9),
  (1, 17, 2, 16),
  (1, 17, 3, 4),
  (1, 17, 3, 9),
  (1, 17, 3, 10),
  (1, 17, 3, 11),
  (1, 17, 3, 12),
  (1, 17, 3, 13),
  (1, 17, 3, 14),
  (1, 17, 3, 15),
  (1, 17, 3, 18),
  (1, 17, 4, 5),
  (1, 17, 4, 7),
  (1, 17, 4, 9),
  (1, 17, 4, 16),
  (1, 17, 5, 9),
  (1, 17, 5, 10),
  (1, 17, 5, 11)
]

def keysAtPart14 : Array (Key) := #[
  (1, 17, 5, 12),
  (1, 17, 5, 13),
  (1, 17, 5, 14),
  (1, 17, 5, 15),
  (1, 17, 5, 18),
  (1, 17, 7, 9),
  (1, 17, 7, 10),
  (1, 17, 7, 11),
  (1, 17, 7, 12),
  (1, 17, 7, 13),
  (1, 17, 7, 14),
  (1, 17, 7, 15),
  (1, 17, 7, 18),
  (1, 17, 9, 10),
  (1, 17, 9, 11),
  (1, 17, 9, 12),
  (1, 17, 9, 13),
  (1, 17, 9, 14),
  (1, 17, 9, 16),
  (1, 17, 9, 18)
]

def keysAtPart15 : Array (Key) := #[
  (1, 17, 10, 16),
  (1, 17, 11, 16),
  (1, 17, 12, 16),
  (1, 17, 13, 16),
  (1, 17, 14, 16),
  (1, 17, 15, 16),
  (1, 17, 16, 18),
  (2, 343205, 0, 0),
  (2, 213994, 0, 0),
  (2, 66219, 0, 0),
  (2, 83117, 0, 0),
  (2, 352429, 0, 0),
  (2, 358571, 0, 0),
  (2, 196970, 0, 0),
  (2, 65642, 0, 0),
  (2, 213418, 0, 0),
  (2, 337069, 0, 0),
  (2, 425967, 0, 0),
  (2, 83125, 0, 0),
  (2, 489578, 0, 0)
]

def keysAtPart16 : Array (Key) := #[
  (2, 358762, 0, 0),
  (2, 465067, 0, 0),
  (2, 66016, 0, 0),
  (2, 208043, 0, 0),
  (2, 473571, 0, 0),
  (2, 136611, 0, 0),
  (2, 148981, 0, 0),
  (2, 197096, 0, 0),
  (2, 475111, 0, 0),
  (2, 262325, 0, 0),
  (2, 415090, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0)))) else (if i < 240 then (if i < 200 then (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0)) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))) else (if i < 280 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(2, 39), (15, 49), (26, 53), (33, 59), (34, 67), (35, 71), (310, 0)],
  [(331, 57), (230, 611), (231, 621), (232, 625), (233, 629), (234, 633), (235, 637), (236, 643), (237, 645), (330, 0)],
  [(272, 653), (284, 657), (292, 661), (299, 665), (306, 679), (309, 0)],
  [(4, 39), (17, 49), (28, 53), (36, 59), (42, 67), (43, 71), (310, 0)],
  [(5, 39), (18, 49), (29, 53), (37, 59), (44, 67), (45, 71), (310, 0)],
  [(7, 39), (20, 49), (31, 53), (39, 59), (46, 67), (49, 71), (310, 0)],
  [(331, 57), (334, 61), (335, 65), (336, 69), (325, 228), (123, 235), (125, 257), (126, 261), (315, 0)],
  [(124, 229), (135, 233), (146, 237), (150, 247), (151, 249), (152, 251), (153, 253), (154, 255), (155, 257), (156, 259), (157, 263), (158, 265), (314, 0)],
  [(176, 307), (181, 309), (189, 311), (193, 313), (212, 323), (216, 325), (221, 327), (223, 329), (225, 331), (227, 333), (228, 335), (229, 341), (322, 0)],
  [(81, 155), (93, 159), (104, 169), (117, 185), (118, 187), (313, 0)],
  [(8, 39), (21, 49), (32, 53), (41, 59), (48, 67), (50, 71), (310, 0)],
  [(1, 39), (14, 49), (22, 53), (23, 59), (24, 67), (25, 71), (310, 0)],
  [(340, 181), (80, 155), (91, 159), (98, 167), (102, 169), (108, 171), (113, 185), (114, 187), (308, 0)],
  [(0, 39), (9, 49), (10, 53), (11, 59), (12, 67), (13, 71), (310, 0)],
  [(183, 311), (201, 323), (203, 327), (204, 329), (205, 331), (206, 333), (208, 341), (322, 0)],
  [(173, 307), (186, 311), (196, 315), (204, 319), (214, 325), (218, 327), (222, 331), (223, 337), (323, 0)],
  [(78, 155), (86, 159), (97, 169), (99, 185), (100, 187), (313, 0)],
  [(346, 329), (347, 167), (339, 337), (323, 314), (178, 309), (190, 313), (194, 323), (198, 333), (199, 335), (200, 341), (322, 0)],
  [(346, 329), (174, 307), (187, 311), (197, 315), (219, 327), (225, 337), (226, 341), (321, 0)],
  [(171, 307), (184, 311), (201, 319), (209, 325), (210, 327), (211, 331), (348, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(340, 181), (343, 177), (313, 186), (350, 323), (112, 175), (116, 179), (121, 189), (320, 0)],
  [(259, 653), (260, 657), (261, 661), (262, 665), (263, 679), (309, 0)],
  [(333, 683), (347, 167), (352, 651), (264, 655), (265, 665), (266, 667), (271, 677), (327, 0)],
  [(264, 653), (273, 657), (274, 661), (275, 665), (276, 679), (309, 0)],
  [(333, 683), (347, 167), (352, 651), (354, 655), (298, 665), (300, 667), (301, 669), (302, 671), (303, 673), (304, 675), (305, 677), (327, 0)],
  [(266, 653), (278, 657), (286, 661), (293, 665), (300, 679), (309, 0)],
  [(175, 307), (188, 311), (207, 319), (215, 325), (220, 327), (224, 331), (348, 0)],
  [(177, 309), (182, 313), (188, 335), (351, 0)],
  [(168, 307), (180, 327), (348, 0)],
  [(340, 181), (343, 177), (350, 323), (357, 335), (313, 186), (358, 311), (112, 175), (116, 179), (121, 189), (359, 309), (320, 312), (169, 307), (192, 327), (348, 0)],
  [(333, 683), (347, 167), (352, 651), (354, 655), (356, 667), (277, 665), (279, 669), (280, 671), (281, 673), (282, 675), (283, 677), (327, 0)],
  [(333, 683), (347, 167), (352, 651), (354, 655), (356, 667), (361, 657), (309, 660), (287, 669), (288, 671), (289, 673), (290, 675), (291, 677), (327, 0)],
  [(331, 57), (334, 61), (335, 65), (336, 69), (238, 611), (240, 621), (241, 625), (242, 629), (243, 633), (244, 637), (245, 643), (246, 645), (330, 0)],
  [(331, 57), (334, 61), (335, 65), (336, 69), (363, 613), (332, 609), (329, 622), (239, 611), (247, 621), (249, 625), (250, 629), (251, 633), (252, 637), (253, 643), (330, 0)],
  [(237, 609), (246, 613), (248, 621), (254, 623), (255, 625), (256, 629), (257, 637), (258, 643), (326, 0)],
  [(365, 645), (307, 84), (63, 97), (64, 99), (65, 101), (66, 103), (67, 109), (364, 0)],
  [(343, 177), (347, 167), (313, 158), (75, 153), (84, 157), (88, 171), (89, 173), (90, 175), (92, 179), (96, 189), (328, 0)],
  [(267, 669), (268, 671), (269, 673), (270, 675), (353, 0)],
  [(333, 683), (367, 154), (77, 159), (355, 679), (361, 657), (368, 653), (362, 664), (285, 661), (294, 669), (295, 671), (296, 673), (297, 675), (312, 0)],
  [(333, 683), (265, 653), (277, 657), (285, 661), (294, 669), (295, 671), (296, 673), (297, 675), (298, 679), (312, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(346, 329), (172, 307), (185, 311), (195, 315), (202, 319), (213, 327), (216, 337), (217, 341), (321, 0)],
  [(369, 84), (52, 79), (60, 89), (61, 93), (62, 95), (68, 111), (366, 0)],
  [(335, 65), (341, 75), (6, 39), (19, 49), (30, 53), (38, 59), (47, 71), (372, 82), (51, 79), (53, 85), (54, 89), (55, 93), (56, 95), (57, 99), (58, 101), (59, 111), (316, 0)],
  [(340, 181), (343, 177), (126, 229), (137, 233), (148, 237), (160, 247), (163, 249), (166, 259), (319, 0)],
  [(128, 231), (134, 235), (135, 239), (136, 257), (137, 261), (138, 263), (315, 0)],
  [(347, 167), (371, 325), (170, 307), (179, 309), (191, 313), (207, 335), (345, 0)],
  [(340, 181), (343, 177), (347, 167), (76, 153), (82, 155), (85, 157), (94, 159), (105, 169), (109, 171), (110, 173), (111, 175), (115, 179), (119, 187), (120, 189), (317, 0)],
  [(331, 57), (336, 69), (341, 75), (342, 51), (343, 177), (344, 47), (347, 167), (313, 158), (75, 153), (84, 157), (88, 171), (89, 173), (90, 175), (92, 179), (96, 189), (373, 67), (324, 58), (337, 70), (40, 0)],
  [(370, 665), (378, 154), (77, 159), (355, 679), (368, 653), (362, 0)],
  [(371, 325), (376, 319), (379, 186), (83, 155), (95, 159), (349, 331), (360, 0)],
  [(340, 181), (343, 177), (375, 233), (380, 168), (79, 155), (87, 159), (101, 175), (103, 179), (106, 187), (107, 189), (319, 0)],
  [(69, 115), (70, 119), (71, 125), (72, 129), (73, 135), (74, 143), (318, 0)],
  [(331, 57), (335, 65), (336, 69), (341, 75), (343, 177), (344, 47), (347, 167), (382, 145), (377, 185), (313, 158), (75, 153), (84, 157), (88, 171), (89, 173), (90, 175), (92, 179), (96, 189), (373, 67), (324, 58), (3, 39), (16, 49), (27, 53), (40, 71), (311, 0)],
  [(370, 665), (382, 145), (383, 154), (377, 185), (77, 159), (355, 679), (368, 653), (362, 0)],
  [(371, 325), (382, 145), (384, 186), (377, 185), (83, 155), (95, 159), (376, 319), (349, 331), (360, 0)],
  [(382, 145), (123, 229), (129, 231), (139, 237), (140, 239), (141, 247), (142, 249), (143, 253), (144, 259), (145, 263), (377, 185), (381, 0)],
  [(340, 181), (343, 177), (375, 233), (382, 145), (385, 168), (386, 235), (377, 185), (79, 155), (87, 159), (101, 175), (103, 179), (106, 187), (107, 189), (338, 239), (374, 261), (315, 256), (125, 229), (147, 237), (159, 247), (165, 259), (319, 0)],
  [(340, 181), (343, 177), (375, 233), (382, 145), (385, 168), (387, 230), (377, 185), (79, 155), (87, 159), (101, 175), (103, 179), (106, 187), (107, 189), (122, 229), (130, 237), (131, 247), (133, 259), (319, 0)],
  [(340, 181), (343, 177), (375, 233), (382, 145), (385, 168), (388, 262), (377, 185), (79, 155), (87, 159), (101, 175), (103, 179), (106, 187), (107, 189), (127, 229), (149, 237), (161, 247), (167, 259), (319, 0)],
  [(386, 235), (389, 248), (132, 231), (151, 239), (162, 257), (163, 261), (164, 263), (315, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 351 then hintsAtPart0[i-331]?.getD [] else (if i < 371 then hintsAtPart1[i-351]?.getD [] else hintsAtPart2[i-371]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (331+i)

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
theorem allSeedsChunk320 : (List.range' 320 11).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 331) : testSeed i = true := by
  have partition : List.range 331 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 11) := by decide +kernel
  have all : (List.range 331).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320]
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
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 60) : testRup i = true := by
  have partition : List.range 60 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) := by decide +kernel
  have all : (List.range 60).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 331 390 allSeeds
  · intro j lo hi
    have check := allRup (j-331) (by omega)
    have e : 331+(j-331) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30727_aux

theorem PEqualNP.Outside.L_lib_30727 :
    let N : List (List ℕ) := [[9, 10, 18], [2, 3], [14, 15], [4, 16], [5, 6], [6, 7], [7, 8], [0, 8], [0, 17], [1, 10, 11, 18], [2, 11, 12], [1, 12, 13], [1, 2, 13], [1, 2], [3, 4, 15], [3, 4], [4, 5], [0, 1], [2, 11, 12]]
    ∀ M : List (List ℕ), M.length = 19 →
      (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 15 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30727_aux.verified M hM
