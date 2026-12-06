import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29871_aux
def base : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 11], [5, 13], [6, 14], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [4, 12], [4, 5], [5, 6], [6, 15], [0, 6]]
def n : ℕ := 16
def s : ℕ := 4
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
  [33, 41],
  [33, 45],
  [33, 59],
  [39, 41],
  [39, 45],
  [39, 59],
  [41, 43],
  [41, 47],
  [41, 49],
  [41, 53],
  [41, 55],
  [41, 57],
  [41, 61],
  [41, 63],
  [43, 45],
  [43, 59],
  [45, 47],
  [45, 49],
  [45, 53],
  [45, 55]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [45, 57],
  [45, 61],
  [45, 63],
  [47, 59],
  [49, 59],
  [53, 59],
  [55, 59],
  [57, 59],
  [59, 61],
  [59, 63],
  [67, 75],
  [67, 77],
  [67, 87],
  [67, 89],
  [67, 91],
  [75, 77],
  [75, 83],
  [75, 85],
  [75, 91],
  [77, 83]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [77, 85],
  [77, 87],
  [77, 89],
  [77, 91],
  [77, 93],
  [83, 87],
  [83, 89],
  [83, 91],
  [85, 87],
  [85, 89],
  [85, 91],
  [87, 91],
  [89, 91],
  [91, 93],
  [97, 99],
  [97, 109],
  [97, 115],
  [97, 117],
  [97, 123],
  [97, 125]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [99, 101],
  [99, 107],
  [99, 111],
  [99, 113],
  [99, 121],
  [99, 125],
  [101, 109],
  [101, 115],
  [101, 117],
  [101, 123],
  [107, 109],
  [107, 113],
  [107, 115],
  [107, 117],
  [107, 121],
  [107, 123],
  [109, 111],
  [109, 113],
  [109, 121],
  [109, 125]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [111, 115],
  [111, 117],
  [111, 123],
  [113, 115],
  [113, 117],
  [113, 123],
  [115, 121],
  [115, 125],
  [117, 121],
  [117, 125],
  [121, 123],
  [123, 125],
  [161, 163],
  [161, 167],
  [161, 179],
  [161, 181],
  [161, 183],
  [161, 185],
  [161, 187],
  [163, 165]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [163, 175],
  [163, 177],
  [163, 187],
  [165, 167],
  [165, 179],
  [165, 181],
  [165, 183],
  [165, 185],
  [165, 187],
  [167, 175],
  [167, 177],
  [169, 191],
  [175, 179],
  [175, 181],
  [175, 183],
  [175, 185],
  [175, 187],
  [177, 179],
  [177, 181],
  [177, 183]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [177, 185],
  [177, 187],
  [179, 187],
  [181, 187],
  [187, 191],
  [197, 199],
  [197, 203],
  [197, 207],
  [197, 211],
  [197, 213],
  [197, 215],
  [197, 217],
  [197, 221],
  [197, 223],
  [199, 201],
  [199, 203],
  [199, 207],
  [199, 209],
  [199, 211],
  [199, 213]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [199, 219],
  [199, 221],
  [199, 223],
  [201, 203],
  [201, 207],
  [201, 211],
  [201, 213],
  [201, 215],
  [201, 217],
  [201, 221],
  [201, 223],
  [203, 207],
  [203, 209],
  [203, 211],
  [203, 213],
  [203, 215],
  [203, 217],
  [203, 219],
  [203, 221],
  [203, 223]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [207, 211],
  [207, 213],
  [207, 215],
  [207, 217],
  [207, 219],
  [207, 221],
  [207, 223],
  [209, 211],
  [209, 213],
  [209, 215],
  [209, 217],
  [209, 221],
  [209, 223],
  [211, 213],
  [211, 215],
  [211, 217],
  [211, 219],
  [211, 221],
  [211, 223],
  [213, 215]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [213, 217],
  [213, 219],
  [213, 221],
  [213, 223],
  [215, 219],
  [215, 221],
  [215, 223],
  [217, 219],
  [217, 221],
  [217, 223],
  [219, 221],
  [219, 223],
  [221, 223],
  [289, 297],
  [289, 301],
  [289, 315],
  [295, 297],
  [295, 301],
  [295, 305],
  [295, 315]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [297, 299],
  [297, 303],
  [297, 305],
  [297, 311],
  [297, 313],
  [297, 317],
  [297, 319],
  [299, 301],
  [299, 315],
  [301, 303],
  [301, 305],
  [301, 311],
  [301, 313],
  [301, 317],
  [301, 319],
  [303, 315],
  [305, 315],
  [311, 315],
  [313, 315],
  [315, 317]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [315, 319],
  [321, 329],
  [321, 331],
  [321, 333],
  [321, 343],
  [321, 345],
  [321, 347],
  [329, 331],
  [329, 335],
  [329, 337],
  [329, 343],
  [329, 345],
  [329, 349],
  [329, 351],
  [331, 333],
  [331, 343],
  [331, 345],
  [331, 347],
  [331, 351],
  [333, 335]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [333, 337],
  [333, 343],
  [333, 345],
  [333, 349],
  [333, 351],
  [335, 343],
  [335, 345],
  [335, 347],
  [337, 343],
  [337, 345],
  [337, 347],
  [343, 345],
  [343, 347],
  [343, 349],
  [343, 351],
  [345, 347],
  [345, 349],
  [345, 351],
  [347, 349],
  [347, 351]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [353, 355],
  [353, 365],
  [353, 371],
  [353, 373],
  [353, 379],
  [355, 357],
  [355, 363],
  [355, 367],
  [355, 369],
  [355, 381],
  [357, 365],
  [357, 371],
  [357, 373],
  [357, 379],
  [363, 365],
  [363, 371],
  [363, 373],
  [363, 379],
  [365, 367],
  [365, 369]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [365, 379],
  [365, 381],
  [367, 371],
  [367, 373],
  [367, 379],
  [369, 371],
  [369, 373],
  [369, 379],
  [371, 381],
  [373, 381],
  [379, 381],
  [385, 397],
  [385, 411],
  [387, 389],
  [387, 411],
  [387, 413],
  [389, 391],
  [389, 397],
  [389, 403],
  [389, 405]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [389, 411],
  [391, 411],
  [391, 413],
  [397, 399],
  [397, 401],
  [397, 411],
  [397, 413],
  [399, 411],
  [401, 411],
  [403, 411],
  [403, 413],
  [405, 411],
  [405, 413],
  [411, 413],
  [417, 423],
  [417, 445],
  [419, 423],
  [419, 439],
  [419, 441],
  [419, 445]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [419, 447],
  [423, 431],
  [423, 435],
  [423, 437],
  [423, 439],
  [423, 441],
  [423, 445],
  [423, 447],
  [425, 439],
  [425, 441],
  [425, 445],
  [425, 447],
  [431, 445],
  [433, 445],
  [435, 439],
  [435, 441],
  [435, 445],
  [435, 447],
  [437, 439],
  [437, 441]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [437, 445],
  [437, 447],
  [439, 445],
  [439, 447],
  [441, 445],
  [441, 447],
  [449, 451],
  [449, 455],
  [449, 467],
  [449, 469],
  [449, 471],
  [449, 473],
  [449, 475],
  [451, 453],
  [451, 463],
  [451, 465],
  [451, 471],
  [451, 475],
  [453, 455],
  [453, 467]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [453, 469],
  [453, 471],
  [453, 473],
  [453, 475],
  [455, 463],
  [455, 465],
  [455, 475],
  [459, 475],
  [463, 467],
  [463, 469],
  [463, 471],
  [463, 473],
  [463, 475],
  [465, 467],
  [465, 469],
  [465, 471],
  [465, 473],
  [465, 475],
  [467, 471],
  [467, 475]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [469, 471],
  [469, 475],
  [471, 475],
  [473, 475],
  [66, 76, 82, 84, 90],
  [198, 202, 206, 208, 210, 212, 214, 216, 220, 222],
  [418, 422, 434, 436, 438, 440, 444, 446],
  [198, 202, 210, 212, 214, 216, 220, 222],
  [74, 84, 86, 88, 160, 162, 164, 174, 176, 178, 186, 190],
  [186, 190, 196, 198, 200, 202, 206, 208, 210, 212, 214, 216],
  [196, 198, 200, 202, 206, 208, 210, 212, 214, 216, 218, 220],
  [32, 38, 42, 46, 48, 52, 54, 56, 60, 62],
  [196, 198, 206, 208, 210, 212, 214, 216, 220, 222, 396, 410],
  [206, 208, 210, 212, 220, 222, 328, 330, 332, 342, 344, 346],
  [320, 330, 334, 336, 342, 344, 348, 350],
  [66, 74, 82, 84, 86, 88, 90, 160, 164, 174, 176, 190],
  [74, 76, 86, 88, 90, 196, 206, 208, 210, 212, 220, 222],
  [384, 388, 398, 400, 412, 450, 454, 466, 468, 470, 472, 474],
  [162, 166, 178, 180, 182, 184, 186, 190, 384, 388, 398, 400],
  [320, 330, 334, 336, 342, 348, 350, 354, 364, 370, 372, 378]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [288, 294, 298, 302, 304, 310, 312, 316, 318],
  [40, 44, 58, 198, 202, 206, 208, 212, 214, 216, 220, 222],
  [74, 86, 88, 90, 92, 448, 450, 452, 462, 464, 466, 468],
  [66, 74, 82, 84, 86, 88, 92, 448, 452, 462, 464, 474],
  [416, 418, 422, 430, 432, 434, 436, 438, 440, 446, 448, 450, 454, 458, 462, 464, 466, 468, 470, 472],
  [196, 198, 200, 206, 208, 210, 212, 214, 216, 218, 444, 446],
  [66, 74, 76, 82, 84, 86, 88, 418, 422, 424, 434, 436, 438, 440],
  [198, 202, 206, 210, 214, 216, 220, 222, 296, 300, 304, 314],
  [202, 206, 208, 210, 214, 216, 220, 222, 294, 296, 300, 314],
  [410, 412, 448, 450, 452, 454, 462, 464, 466, 468, 470, 472],
  [352, 356, 362, 366, 368, 380, 450, 454, 466, 468, 470, 474],
  [96, 100, 106, 110, 112, 120, 124, 450, 454, 466, 468, 474],
  [98, 106, 108, 114, 116, 120, 122, 124, 320, 334, 336, 350],
  [202, 206, 208, 210, 212, 220, 222, 328, 332, 342, 344, 346],
  [168, 186, 196, 198, 202, 206, 208, 210, 212, 214, 216, 222],
  [74, 86, 88, 90, 160, 162, 164, 174, 176, 178, 180, 190],
  [66, 74, 76, 82, 84, 386, 390, 396, 402, 404, 418, 422, 424, 434, 436],
  [388, 410, 412, 448, 450, 454, 462, 464, 466, 468, 470, 472],
  [328, 336, 346, 416, 418, 430, 434, 436, 438, 440, 444, 446],
  [98, 108, 114, 116, 120, 122, 320, 330, 334, 336, 348, 350]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [356, 362, 366, 368, 378, 380, 448, 450, 454, 466, 468, 470],
  [98, 108, 114, 116, 122, 320, 330, 334, 336, 344, 348, 350],
  [196, 200, 206, 208, 210, 212, 218, 422, 438, 440, 444, 446],
  [41],
  [45],
  [59],
  [190, 162, 90, 86, 74, 164, 88, 196, 198, 200, 202, 206, 208, 210, 212, 214, 216],
  [191, 196, 198, 202, 206, 208, 210, 212, 214, 216, 222],
  [89],
  [200, 202, 190, 74, 86, 196, 198, 90, 206, 208, 210, 212, 214, 216],
  [202, 74, 206, 208, 214, 216, 212, 190, 198, 86, 196, 90, 210],
  [187, 86, 90, 74],
  [353, 330, 336, 342, 348, 350, 320, 334],
  [411, 184, 178, 180, 186, 162, 190, 166, 182],
  [175, 180, 178, 186, 162, 190, 206, 210, 198, 212, 214, 216, 208, 196, 220, 222],
  [180, 176, 162, 190, 206, 210, 198, 212, 214, 216, 208, 196, 90, 74, 86, 164, 178],
  [176, 178, 190, 84, 66, 82, 164, 162, 206, 210, 198, 212, 214, 216, 208, 196, 90],
  [178, 164, 190, 206, 210, 198, 212, 214, 216, 208, 196, 84, 66, 82, 162, 90],
  [164, 162, 190, 84, 82, 90, 206, 210, 198, 212, 214, 216, 208, 196, 66],
  [162, 84, 206, 210, 198, 212, 214, 216, 208, 196, 190, 82, 90, 66]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [84, 82, 190, 66, 90, 206, 210, 198, 212, 214, 216, 208, 196],
  [85, 190, 196, 206, 208, 210, 212, 214, 216, 90, 198],
  [77, 190, 90, 206, 210, 198, 212, 214, 216, 208, 196],
  [67, 190, 196, 206, 208, 210, 212, 214, 216, 90, 198],
  [190, 196, 90, 206, 208, 210, 212, 214, 216, 198],
  [222, 76, 198, 206, 208, 210, 212, 214, 216, 90, 196, 74, 86],
  [223, 196, 206, 210, 198, 212, 214, 216, 208],
  [469, 66, 84, 86, 92, 82, 74],
  [397, 472, 468, 474, 450, 470, 454, 466],
  [465, 474, 468, 206, 210, 198, 212, 214, 216, 208, 196, 220],
  [473, 66, 84, 86, 92, 82, 74],
  [467, 66, 84, 86, 92, 82, 74],
  [453, 474, 472, 466, 468, 206, 210, 198, 212, 214, 216, 208, 196, 220],
  [455, 66, 84, 86, 92, 82, 74],
  [463, 384, 412, 388, 400, 398],
  [411, 474, 66, 84, 86, 92, 82, 74, 464, 452],
  [474, 66, 84, 86, 92, 82, 74, 206, 210, 198, 212, 214, 216, 208, 196, 220],
  [74, 86, 90, 206, 210, 198, 212, 214, 216, 208, 196],
  [75],
  [351, 342, 210, 212, 208, 222, 220, 202, 206]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [345, 372, 378, 370, 354, 364],
  [321, 342, 210, 212, 208, 222, 220, 202, 344, 206],
  [329],
  [333],
  [347, 350, 344, 342, 320, 330, 348],
  [437, 200, 206, 196, 198, 212, 214, 216, 218, 208, 210],
  [447, 84, 82, 66, 86, 76],
  [413, 424, 66, 82, 86, 76, 436, 438, 418, 422, 434, 84],
  [475, 388, 412, 410],
  [471, 86, 66, 84, 92, 82],
  [389, 418, 66, 82, 76, 436, 424, 396, 84, 422, 434],
  [418, 422, 66, 82, 76, 436, 424, 396, 84, 434, 470, 464, 462, 412, 450, 454, 466, 468, 448, 472],
  [123, 96, 454, 474, 450, 468, 466],
  [295, 216, 198, 206, 214, 202, 222, 210, 220],
  [297],
  [315],
  [301],
  [91, 473],
  [90, 210, 206, 198, 212, 214, 216, 208, 196],
  [209]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [203, 198, 206, 214, 216, 210, 220],
  [198, 220, 206, 214, 222, 210, 216],
  [440, 438, 200, 212, 218, 210, 196, 206, 422, 84, 82, 66, 86, 76, 436, 418, 434],
  [438, 418, 452, 462, 470, 450, 464, 466, 468, 448, 454, 66, 82, 76, 436, 422, 472, 84, 434, 86, 200, 212, 218, 210, 196, 206],
  [397, 475],
  [344, 342, 210, 212, 222, 220, 202, 206],
  [342, 108, 122, 120, 116, 114, 98, 210, 212, 222, 220, 202, 206],
  [107, 212, 210, 222, 220, 202, 206],
  [423, 336, 346],
  [83, 196, 222, 206, 210, 212, 220],
  [451, 92, 86, 66, 84, 82],
  [397, 472, 468, 470, 450, 454, 466],
  [113, 124, 122, 120, 210, 212, 222, 220, 202, 206],
  [124, 110, 210, 212, 222, 220, 202, 206, 450, 474, 96, 120, 454, 468, 466],
  [125, 122, 120, 210, 212, 222, 220, 202, 206],
  [96, 120, 210, 212, 222, 220, 202, 206, 450, 474, 454, 468, 466],
  [120, 474, 212, 222, 220, 202, 206, 450, 210, 454, 468, 466],
  [343, 98, 108, 122, 114, 116],
  [435, 196, 206, 200, 212, 218, 210],
  [355, 470, 466, 474, 352, 450, 468, 454]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [357, 330, 334, 320, 342, 350, 348, 336],
  [373, 470, 466, 474, 352, 468, 450, 356, 454],
  [381, 345],
  [371, 470, 380, 474, 352, 466, 468, 450, 356, 454],
  [367, 345],
  [85, 196, 222, 206, 210, 212, 220],
  [91, 471],
  [86, 448, 450, 452, 90, 462, 464, 466, 468, 222, 196, 206, 210, 212, 220],
  [471, 196, 222, 206, 210, 212, 220],
  [87],
  [223],
  [197],
  [365, 448, 470, 450, 468, 466, 454],
  [448, 464, 212, 220, 202, 206, 90, 462, 210],
  [379, 474, 454, 450, 468, 470, 466],
  [474, 202, 468, 450, 454, 210, 212, 220, 466, 206],
  [203],
  [445, 438, 448, 452, 450, 462, 466, 468, 464, 454, 66, 82, 76, 422, 470, 472, 84, 200, 212, 218, 210, 206],
  [438, 200, 448, 452, 450, 462, 466, 468, 464, 454, 66, 82, 76, 422, 472, 84, 470, 212, 218, 210, 206],
  [439, 434, 66, 84, 76, 422, 82, 470, 464, 448, 450, 454, 466, 468, 462, 472]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [219],
  [201],
  [213],
  [422, 468, 450, 466, 448, 462, 454, 464, 82, 452, 66, 472, 84, 470, 76, 210, 206],
  [469, 220, 206, 210],
  [343, 423],
  [423, 220, 210, 206],
  [464, 462, 220, 206, 448, 210],
  [465, 220, 210, 206],
  [475, 220, 206, 210],
  [467, 220, 206, 210],
  [463, 220, 210, 206],
  [220, 206, 210],
  [206, 210],
  [210],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])))) else (if i < 400 then (if i < 320 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])) else (if i < 360 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []))) else (if i < 460 then (if i < 420 then rowsAtPart20[i-400]?.getD [] else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD [])) else (if i < 500 then (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []) else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 0, 6),
  (1, 1, 0, 13),
  (1, 1, 3, 4),
  (1, 1, 3, 6),
  (1, 1, 3, 13),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 10),
  (1, 1, 4, 11),
  (1, 1, 4, 12),
  (1, 1, 4, 14),
  (1, 1, 4, 15),
  (1, 1, 5, 6),
  (1, 1, 5, 13),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 10),
  (1, 1, 6, 11)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 6, 12),
  (1, 1, 6, 14),
  (1, 1, 6, 15),
  (1, 1, 7, 13),
  (1, 1, 8, 13),
  (1, 1, 10, 13),
  (1, 1, 11, 13),
  (1, 1, 12, 13),
  (1, 1, 13, 14),
  (1, 1, 13, 15),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 5, 6),
  (1, 2, 5, 9),
  (1, 2, 5, 10),
  (1, 2, 5, 13),
  (1, 2, 6, 9)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 6, 14),
  (1, 2, 9, 11),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 11, 13),
  (1, 2, 12, 13),
  (1, 2, 13, 14),
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 9),
  (1, 3, 0, 10),
  (1, 3, 0, 13),
  (1, 3, 0, 14)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 1, 2),
  (1, 3, 1, 5),
  (1, 3, 1, 7),
  (1, 3, 1, 8),
  (1, 3, 1, 12),
  (1, 3, 1, 14),
  (1, 3, 2, 6),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 13),
  (1, 3, 5, 6),
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 10),
  (1, 3, 5, 12),
  (1, 3, 5, 13),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 12),
  (1, 3, 6, 14)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 13),
  (1, 3, 8, 9),
  (1, 3, 8, 10),
  (1, 3, 8, 13),
  (1, 3, 9, 12),
  (1, 3, 9, 14),
  (1, 3, 10, 12),
  (1, 3, 10, 14),
  (1, 3, 12, 13),
  (1, 3, 13, 14),
  (1, 5, 0, 1),
  (1, 5, 0, 3),
  (1, 5, 0, 9),
  (1, 5, 0, 10),
  (1, 5, 0, 11),
  (1, 5, 0, 12),
  (1, 5, 0, 13),
  (1, 5, 1, 2)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 1, 7),
  (1, 5, 1, 8),
  (1, 5, 1, 13),
  (1, 5, 2, 3),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 3, 7),
  (1, 5, 3, 8),
  (1, 5, 4, 15),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 7, 12),
  (1, 5, 7, 13),
  (1, 5, 8, 9),
  (1, 5, 8, 10),
  (1, 5, 8, 11)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 8, 12),
  (1, 5, 8, 13),
  (1, 5, 9, 13),
  (1, 5, 10, 13),
  (1, 5, 13, 15),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 7),
  (1, 6, 2, 9),
  (1, 6, 2, 10),
  (1, 6, 2, 11),
  (1, 6, 2, 12),
  (1, 6, 2, 14),
  (1, 6, 2, 15),
  (1, 6, 3, 4),
  (1, 6, 3, 5),
  (1, 6, 3, 7),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 10)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 3, 13),
  (1, 6, 3, 14),
  (1, 6, 3, 15),
  (1, 6, 4, 5),
  (1, 6, 4, 7),
  (1, 6, 4, 9),
  (1, 6, 4, 10),
  (1, 6, 4, 11),
  (1, 6, 4, 12),
  (1, 6, 4, 14),
  (1, 6, 4, 15),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 5, 15)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 7, 9),
  (1, 6, 7, 10),
  (1, 6, 7, 11),
  (1, 6, 7, 12),
  (1, 6, 7, 13),
  (1, 6, 7, 14),
  (1, 6, 7, 15),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 8, 14),
  (1, 6, 8, 15),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 12),
  (1, 6, 9, 13),
  (1, 6, 9, 14),
  (1, 6, 9, 15),
  (1, 6, 10, 11)
]

def keysAtPart9 : Array (Key) := #[
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 10, 14),
  (1, 6, 10, 15),
  (1, 6, 11, 13),
  (1, 6, 11, 14),
  (1, 6, 11, 15),
  (1, 6, 12, 13),
  (1, 6, 12, 14),
  (1, 6, 12, 15),
  (1, 6, 13, 14),
  (1, 6, 13, 15),
  (1, 6, 14, 15),
  (1, 9, 0, 4),
  (1, 9, 0, 6),
  (1, 9, 0, 13),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 13)
]

def keysAtPart10 : Array (Key) := #[
  (1, 9, 4, 5),
  (1, 9, 4, 7),
  (1, 9, 4, 8),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 14),
  (1, 9, 4, 15),
  (1, 9, 5, 6),
  (1, 9, 5, 13),
  (1, 9, 6, 7),
  (1, 9, 6, 8),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 14),
  (1, 9, 6, 15),
  (1, 9, 7, 13),
  (1, 9, 8, 13),
  (1, 9, 11, 13),
  (1, 9, 12, 13),
  (1, 9, 13, 14)
]

def keysAtPart11 : Array (Key) := #[
  (1, 9, 13, 15),
  (1, 10, 0, 4),
  (1, 10, 0, 5),
  (1, 10, 0, 6),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 0, 13),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 11),
  (1, 10, 4, 12),
  (1, 10, 4, 14),
  (1, 10, 4, 15),
  (1, 10, 5, 6),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 15),
  (1, 10, 6, 7)
]

def keysAtPart12 : Array (Key) := #[
  (1, 10, 6, 8),
  (1, 10, 6, 11),
  (1, 10, 6, 12),
  (1, 10, 6, 14),
  (1, 10, 6, 15),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 11, 14),
  (1, 10, 11, 15),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 10, 12, 15),
  (1, 10, 13, 14),
  (1, 10, 13, 15)
]

def keysAtPart13 : Array (Key) := #[
  (1, 11, 0, 1),
  (1, 11, 0, 6),
  (1, 11, 0, 9),
  (1, 11, 0, 10),
  (1, 11, 0, 13),
  (1, 11, 1, 2),
  (1, 11, 1, 5),
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 1, 14),
  (1, 11, 2, 6),
  (1, 11, 2, 9),
  (1, 11, 2, 10),
  (1, 11, 2, 13),
  (1, 11, 5, 6),
  (1, 11, 5, 9),
  (1, 11, 5, 10),
  (1, 11, 5, 13),
  (1, 11, 6, 7),
  (1, 11, 6, 8)
]

def keysAtPart14 : Array (Key) := #[
  (1, 11, 6, 13),
  (1, 11, 6, 14),
  (1, 11, 7, 9),
  (1, 11, 7, 10),
  (1, 11, 7, 13),
  (1, 11, 8, 9),
  (1, 11, 8, 10),
  (1, 11, 8, 13),
  (1, 11, 9, 14),
  (1, 11, 10, 14),
  (1, 11, 13, 14),
  (1, 12, 0, 6),
  (1, 12, 0, 13),
  (1, 12, 1, 2),
  (1, 12, 1, 13),
  (1, 12, 1, 14),
  (1, 12, 2, 3),
  (1, 12, 2, 6),
  (1, 12, 2, 9),
  (1, 12, 2, 10)
]

def keysAtPart15 : Array (Key) := #[
  (1, 12, 2, 13),
  (1, 12, 3, 13),
  (1, 12, 3, 14),
  (1, 12, 6, 7),
  (1, 12, 6, 8),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 7, 13),
  (1, 12, 8, 13),
  (1, 12, 9, 13),
  (1, 12, 9, 14),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 13, 14),
  (1, 13, 0, 3),
  (1, 13, 0, 14),
  (1, 13, 1, 3),
  (1, 13, 1, 11),
  (1, 13, 1, 12),
  (1, 13, 1, 14)
]

def keysAtPart16 : Array (Key) := #[
  (1, 13, 1, 15),
  (1, 13, 3, 7),
  (1, 13, 3, 9),
  (1, 13, 3, 10),
  (1, 13, 3, 11),
  (1, 13, 3, 12),
  (1, 13, 3, 14),
  (1, 13, 3, 15),
  (1, 13, 4, 11),
  (1, 13, 4, 12),
  (1, 13, 4, 14),
  (1, 13, 4, 15),
  (1, 13, 7, 14),
  (1, 13, 8, 14),
  (1, 13, 9, 11),
  (1, 13, 9, 12),
  (1, 13, 9, 14),
  (1, 13, 9, 15),
  (1, 13, 10, 11),
  (1, 13, 10, 12)
]

def keysAtPart17 : Array (Key) := #[
  (1, 13, 10, 14),
  (1, 13, 10, 15),
  (1, 13, 11, 14),
  (1, 13, 11, 15),
  (1, 13, 12, 14),
  (1, 13, 12, 15),
  (1, 14, 0, 1),
  (1, 14, 0, 3),
  (1, 14, 0, 9),
  (1, 14, 0, 10),
  (1, 14, 0, 11),
  (1, 14, 0, 12),
  (1, 14, 0, 13),
  (1, 14, 1, 2),
  (1, 14, 1, 7),
  (1, 14, 1, 8),
  (1, 14, 1, 11),
  (1, 14, 1, 13),
  (1, 14, 2, 3),
  (1, 14, 2, 9)
]

def keysAtPart18 : Array (Key) := #[
  (1, 14, 2, 10),
  (1, 14, 2, 11),
  (1, 14, 2, 12),
  (1, 14, 2, 13),
  (1, 14, 3, 7),
  (1, 14, 3, 8),
  (1, 14, 3, 13),
  (1, 14, 5, 13),
  (1, 14, 7, 9),
  (1, 14, 7, 10),
  (1, 14, 7, 11),
  (1, 14, 7, 12),
  (1, 14, 7, 13),
  (1, 14, 8, 9),
  (1, 14, 8, 10),
  (1, 14, 8, 11),
  (1, 14, 8, 12),
  (1, 14, 8, 13),
  (1, 14, 9, 11),
  (1, 14, 9, 13)
]

def keysAtPart19 : Array (Key) := #[
  (1, 14, 10, 11),
  (1, 14, 10, 13),
  (1, 14, 11, 13),
  (1, 14, 12, 13),
  (2, 9818, 0, 0),
  (2, 8276, 0, 0),
  (2, 8597, 0, 0),
  (2, 8660, 0, 0),
  (2, 7224, 0, 0),
  (2, 8127, 0, 0),
  (2, 32703, 0, 0),
  (2, 8274, 0, 0),
  (2, 8304, 0, 0),
  (2, 14460, 0, 0),
  (2, 9810, 0, 0),
  (2, 15930, 0, 0),
  (2, 14456, 0, 0),
  (2, 16821, 0, 0),
  (2, 437, 0, 0),
  (2, 13906, 0, 0)
]

def keysAtPart20 : Array (Key) := #[
  (2, 8786, 0, 0),
  (2, 8788, 0, 0),
  (2, 30776, 0, 0),
  (2, 24122, 0, 0),
  (2, 24596, 0, 0),
  (2, 16287, 0, 0),
  (2, 7802, 0, 0),
  (2, 9556, 0, 0),
  (2, 9308, 0, 0),
  (2, 24624, 0, 0),
  (2, 20917, 0, 0),
  (2, 22965, 0, 0),
  (2, 32370, 0, 0),
  (2, 14428, 0, 0),
  (2, 24656, 0, 0),
  (2, 14392, 0, 0),
  (2, 1658, 0, 0),
  (2, 24628, 0, 0),
  (2, 8476, 0, 0),
  (2, 15954, 0, 0)
]

def keysAtPart21 : Array (Key) := #[
  (2, 29108, 0, 0),
  (2, 11858, 0, 0),
  (2, 10135, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 160 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))))) else (if i < 320 then (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)))) else (if i < 380 then (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0))) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(0, 33), (3, 39), (6, 43), (7, 47), (8, 49), (9, 53), (10, 55), (11, 57), (12, 61), (13, 63), (391, 0)],
  [(1, 33), (4, 39), (14, 43), (16, 47), (17, 49), (18, 53), (19, 55), (20, 57), (21, 61), (22, 63), (391, 0)],
  [(2, 33), (5, 39), (15, 43), (23, 47), (24, 49), (25, 53), (26, 55), (27, 57), (28, 61), (29, 63), (391, 0)],
  [(389, 186), (98, 161), (116, 175), (121, 177), (122, 179), (123, 181), (415, 0)],
  [(111, 169), (124, 187), (414, 0)],
  [(33, 67), (42, 77), (46, 83), (49, 85), (52, 91), (384, 0)],
  [(428, 89), (389, 186), (102, 163), (108, 165), (426, 0)],
  [(429, 200), (149, 221), (150, 223), (385, 0)],
  [(428, 89), (98, 161), (102, 163), (108, 165), (116, 175), (121, 177), (122, 179), (123, 181), (124, 191), (415, 0)],
  [(260, 355), (261, 365), (262, 371), (263, 373), (264, 379), (399, 0)],
  [(292, 385), (300, 389), (307, 399), (308, 401), (398, 0)],
  [(109, 167), (114, 183), (115, 185), (433, 411), (392, 396), (291, 385), (297, 389), (303, 399), (304, 401), (398, 0)],
  [(428, 89), (430, 202), (431, 187), (158, 221), (159, 223), (434, 175), (415, 160), (93, 167), (96, 183), (97, 185), (433, 411), (392, 396), (291, 385), (297, 389), (303, 399), (304, 401), (398, 0)],
  [(428, 89), (384, 76), (35, 75), (41, 87), (431, 187), (435, 180), (95, 161), (113, 175), (388, 0)],
  [(384, 76), (436, 176), (35, 75), (41, 87), (110, 167), (118, 181), (119, 183), (120, 185), (121, 187), (430, 202), (433, 411), (158, 221), (159, 223), (392, 396), (291, 385), (297, 389), (303, 399), (304, 401), (398, 0)],
  [(428, 89), (384, 76), (437, 178), (35, 75), (41, 87), (94, 161), (112, 175), (117, 177), (395, 0)],
  [(384, 76), (438, 164), (35, 75), (41, 87), (103, 167), (104, 179), (105, 181), (106, 183), (107, 185), (108, 187), (430, 202), (433, 411), (158, 221), (159, 223), (392, 396), (291, 385), (297, 389), (303, 399), (304, 401), (398, 0)],
  [(428, 89), (384, 76), (439, 162), (35, 75), (41, 87), (92, 161), (99, 165), (100, 175), (101, 177), (395, 0)],
  [(428, 89), (37, 75), (40, 77), (48, 87), (430, 202), (158, 221), (159, 223), (396, 0)],
  [(31, 67), (39, 83), (40, 85), (440, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(428, 89), (30, 75), (31, 77), (32, 87), (430, 202), (158, 221), (159, 223), (396, 0)],
  [(428, 89), (441, 85), (442, 77), (443, 67), (384, 82), (36, 75), (45, 87), (430, 202), (158, 221), (159, 223), (396, 0)],
  [(428, 89), (444, 190), (396, 220), (427, 202), (158, 0)],
  [(150, 201), (159, 203), (191, 219), (192, 221), (390, 0)],
  [(428, 89), (349, 449), (360, 453), (369, 463), (374, 465), (381, 475), (403, 0)],
  [(291, 385), (297, 389), (303, 399), (304, 401), (306, 413), (397, 0)],
  [(355, 451), (365, 455), (373, 467), (375, 471), (376, 473), (446, 223), (448, 397), (392, 410), (292, 385), (300, 389), (307, 399), (308, 401), (313, 413), (397, 0)],
  [(428, 89), (351, 449), (362, 453), (371, 463), (376, 465), (383, 475), (403, 0)],
  [(428, 89), (348, 449), (359, 453), (368, 463), (373, 465), (379, 475), (403, 0)],
  [(353, 451), (358, 455), (361, 471), (446, 223), (448, 397), (392, 410), (292, 385), (300, 389), (307, 399), (308, 401), (313, 413), (397, 0)],
  [(428, 89), (347, 449), (358, 453), (364, 463), (365, 465), (366, 475), (403, 0)],
  [(354, 451), (364, 455), (368, 467), (369, 469), (370, 471), (371, 473), (372, 475), (397, 0)],
  [(428, 89), (292, 385), (300, 389), (307, 399), (308, 401), (313, 413), (447, 469), (450, 473), (451, 467), (453, 455), (454, 463), (403, 448), (346, 451), (350, 471), (397, 0)],
  [(428, 89), (447, 469), (450, 473), (451, 467), (453, 455), (446, 223), (449, 465), (452, 453), (455, 411), (392, 396), (291, 385), (297, 389), (303, 399), (304, 401), (306, 413), (454, 463), (403, 448), (346, 451), (350, 471), (397, 0)],
  [(428, 89), (444, 190), (446, 223), (427, 202), (445, 76), (158, 221), (31, 67), (39, 83), (40, 85), (44, 93), (447, 469), (451, 467), (456, 474), (352, 449), (357, 451), (363, 453), (372, 463), (377, 465), (402, 0)],
  [(30, 67), (35, 77), (36, 83), (37, 85), (38, 91), (384, 0)],
  [(233, 329), (238, 331), (244, 333), (257, 345), (259, 347), (393, 0)],
  [(225, 321), (236, 331), (246, 335), (249, 337), (251, 343), (256, 349), (257, 351), (399, 0)],
  [(221, 329), (222, 331), (223, 333), (226, 347), (393, 0)],
  [(221, 321), (227, 331), (228, 335), (229, 337), (230, 343), (231, 345), (232, 349), (233, 351), (394, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(223, 321), (234, 331), (239, 335), (240, 337), (241, 343), (242, 345), (243, 349), (244, 351), (394, 0)],
  [(247, 335), (250, 337), (394, 0)],
  [(340, 445), (341, 447), (405, 0)],
  [(428, 89), (458, 75), (320, 419), (327, 423), (331, 425), (337, 435), (341, 437), (343, 439), (345, 441), (406, 0)],
  [(458, 75), (295, 387), (302, 391), (306, 397), (310, 403), (312, 405), (416, 0)],
  [(352, 449), (357, 451), (363, 453), (366, 455), (372, 463), (377, 465), (379, 467), (381, 469), (382, 471), (383, 473), (409, 0)],
  [(428, 89), (458, 75), (350, 449), (361, 453), (370, 463), (375, 465), (382, 475), (403, 0)],
  [(458, 75), (293, 387), (296, 391), (298, 403), (299, 405), (416, 0)],
  [(458, 75), (470, 389), (417, 410), (294, 387), (301, 391), (309, 403), (311, 405), (416, 0)],
  [(69, 101), (75, 107), (82, 111), (85, 113), (90, 121), (91, 125), (411, 0)],
  [(196, 297), (197, 301), (198, 305), (199, 315), (407, 0)],
  [(193, 289), (196, 295), (200, 299), (201, 303), (202, 305), (203, 311), (204, 313), (205, 317), (206, 319), (400, 0)],
  [(195, 289), (199, 295), (208, 299), (215, 303), (216, 305), (217, 311), (218, 313), (219, 317), (220, 319), (400, 0)],
  [(194, 289), (197, 295), (207, 299), (209, 303), (210, 305), (211, 311), (212, 313), (213, 317), (214, 319), (400, 0)],
  [(458, 75), (34, 67), (47, 83), (50, 85), (51, 87), (53, 93), (450, 0)],
  [(458, 75), (457, 86), (32, 67), (41, 77), (45, 83), (48, 85), (384, 0)],
  [(137, 199), (152, 203), (167, 211), (168, 213), (169, 215), (170, 217), (171, 221), (172, 223), (387, 0)],
  [(458, 75), (479, 209), (126, 197), (143, 201), (154, 213), (157, 219), (478, 90), (465, 437), (34, 67), (43, 77), (47, 83), (50, 85), (51, 87), (53, 93), (477, 473), (466, 447), (447, 469), (451, 467), (453, 455), (456, 474), (469, 471), (405, 444), (352, 449), (357, 451), (367, 459), (372, 463), (377, 465), (315, 417), (319, 419), (326, 423), (332, 431), (333, 433), (336, 435), (342, 439), (344, 441), (404, 0)],
  [(474, 297), (475, 315), (476, 301), (479, 209), (480, 203), (408, 294), (473, 0)],
  [(428, 89), (458, 75), (466, 447), (406, 424), (386, 444), (330, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(482, 440), (329, 425), (467, 413), (409, 410), (471, 396), (305, 0)],
  [(297, 389), (305, 411), (306, 413), (468, 0)],
  [(462, 329), (463, 333), (479, 209), (413, 346), (459, 351), (461, 321), (237, 331), (258, 349), (464, 0)],
  [(479, 209), (485, 344), (459, 351), (225, 321), (236, 331), (246, 335), (249, 337), (256, 349), (419, 0)],
  [(61, 99), (70, 109), (72, 115), (73, 117), (74, 121), (75, 123), (486, 342), (224, 321), (235, 331), (245, 335), (248, 337), (253, 349), (254, 351), (419, 0)],
  [(462, 329), (314, 417), (316, 419), (321, 431), (322, 435), (323, 437), (324, 439), (325, 441), (326, 445), (327, 447), (418, 0)],
  [(428, 89), (458, 75), (479, 209), (39, 77), (45, 87), (47, 91), (396, 0)],
  [(428, 89), (458, 75), (346, 449), (353, 453), (354, 463), (355, 465), (357, 475), (403, 0)],
  [(484, 475), (448, 0)],
  [(63, 99), (71, 107), (77, 109), (83, 115), (84, 117), (486, 342), (224, 321), (245, 335), (248, 337), (254, 351), (412, 0)],
  [(487, 107), (472, 123), (492, 113), (411, 100), (60, 99), (66, 109), (67, 115), (68, 117), (486, 342), (224, 321), (245, 335), (248, 337), (254, 351), (412, 0)],
  [(65, 99), (79, 109), (87, 115), (89, 117), (486, 342), (224, 321), (235, 331), (245, 335), (248, 337), (253, 349), (254, 351), (419, 0)],
  [(487, 107), (472, 123), (494, 125), (493, 110), (62, 99), (76, 109), (80, 115), (81, 117), (486, 342), (224, 321), (245, 335), (248, 337), (254, 351), (412, 0)],
  [(487, 107), (495, 96), (54, 99), (55, 109), (56, 115), (57, 117), (58, 123), (59, 125), (486, 342), (224, 321), (245, 335), (248, 337), (254, 351), (412, 0)],
  [(224, 321), (235, 331), (245, 335), (248, 337), (251, 345), (253, 349), (254, 351), (421, 0)],
  [(479, 209), (322, 423), (334, 439), (335, 441), (336, 445), (337, 447), (422, 0)],
  [(265, 357), (266, 363), (267, 367), (268, 369), (269, 381), (410, 0)],
  [(265, 355), (270, 365), (271, 371), (272, 373), (273, 379), (399, 0)],
  [(276, 363), (283, 367), (286, 369), (289, 381), (410, 0)],
  [(269, 355), (281, 365), (288, 371), (289, 373), (290, 379), (460, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(275, 363), (282, 367), (285, 369), (410, 0)],
  [(267, 355), (278, 365), (282, 371), (283, 373), (284, 379), (460, 0)],
  [(428, 89), (458, 75), (479, 209), (40, 77), (48, 87), (50, 91), (396, 0)],
  [(34, 67), (47, 83), (50, 85), (51, 87), (53, 93), (469, 0)],
  [(428, 89), (458, 75), (479, 209), (402, 92), (396, 76), (44, 0)],
  [(350, 449), (356, 451), (361, 453), (370, 463), (375, 465), (378, 467), (380, 469), (506, 91), (489, 83), (505, 85), (507, 86), (32, 67), (41, 77), (384, 0)],
  [(32, 67), (41, 77), (45, 83), (48, 85), (51, 91), (384, 0)],
  [(479, 209), (133, 197), (142, 199), (166, 207), (178, 211), (183, 213), (186, 215), (189, 217), (446, 0)],
  [(479, 209), (510, 223), (125, 199), (126, 203), (127, 207), (128, 211), (129, 213), (130, 215), (131, 217), (132, 221), (385, 0)],
  [(270, 357), (274, 363), (278, 367), (279, 369), (280, 379), (281, 381), (420, 0)],
  [(428, 89), (458, 75), (479, 209), (509, 87), (510, 223), (511, 197), (396, 76), (489, 83), (505, 85), (508, 471), (31, 67), (44, 93), (447, 469), (451, 467), (453, 455), (490, 451), (402, 452), (512, 365), (363, 475), (496, 120), (64, 99), (78, 109), (86, 115), (88, 117), (90, 123), (497, 343), (459, 351), (485, 344), (225, 321), (236, 331), (246, 335), (249, 337), (256, 349), (502, 381), (504, 367), (432, 353), (500, 357), (499, 355), (501, 373), (503, 371), (399, 378), (277, 363), (287, 369), (410, 0)],
  [(264, 353), (273, 357), (277, 363), (284, 367), (287, 369), (290, 381), (410, 0)],
  [(479, 209), (510, 223), (511, 197), (496, 120), (508, 471), (64, 99), (78, 109), (86, 115), (88, 117), (90, 123), (514, 379), (497, 343), (459, 351), (485, 344), (225, 321), (236, 331), (246, 335), (249, 337), (256, 349), (502, 381), (504, 367), (432, 353), (500, 357), (499, 355), (501, 373), (503, 371), (399, 364), (274, 363), (279, 369), (410, 0)],
  [(135, 199), (151, 207), (153, 211), (155, 215), (156, 217), (158, 221), (480, 0)],
  [(509, 87), (511, 197), (319, 419), (336, 435), (340, 437), (483, 0)],
  [(479, 209), (509, 87), (511, 197), (517, 445), (466, 447), (498, 435), (422, 440), (318, 419), (339, 437), (483, 0)],
  [(458, 75), (317, 419), (328, 425), (338, 437), (491, 397), (471, 412), (295, 387), (302, 391), (310, 403), (312, 405), (416, 0)],
  [(479, 209), (510, 223), (516, 203), (140, 199), (164, 207), (176, 211), (181, 213), (184, 215), (187, 217), (190, 221), (385, 0)],
  [(479, 209), (510, 223), (516, 203), (134, 199), (144, 207), (145, 211), (146, 213), (147, 215), (148, 217), (149, 221), (385, 0)],
  [(510, 223), (139, 199), (161, 207), (173, 211), (179, 215), (180, 217), (182, 221), (481, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(511, 197), (520, 219), (521, 201), (522, 213), (498, 435), (518, 438), (519, 0)],
  [(428, 89), (458, 75), (509, 87), (510, 223), (511, 197), (516, 203), (522, 213), (349, 449), (360, 453), (369, 463), (374, 465), (381, 475), (489, 83), (505, 85), (513, 90), (34, 67), (53, 93), (403, 0)],
  [(248, 337), (252, 347), (488, 0)],
  [(462, 329), (510, 223), (516, 203), (522, 213), (314, 417), (316, 419), (321, 431), (322, 435), (323, 437), (324, 439), (325, 441), (326, 445), (327, 447), (525, 343), (485, 344), (249, 337), (255, 347), (418, 0)],
  [(458, 75), (509, 87), (510, 223), (511, 197), (516, 203), (522, 213), (524, 469), (526, 423), (489, 83), (505, 85), (508, 471), (513, 90), (34, 67), (43, 77), (53, 93), (477, 473), (451, 467), (453, 455), (490, 451), (515, 474), (523, 452), (363, 0)],
  [(516, 203), (522, 213), (355, 451), (365, 455), (373, 467), (374, 469), (377, 475), (515, 0)],
  [(352, 449), (372, 463), (377, 465), (527, 0)],
  [(348, 449), (368, 463), (373, 465), (527, 0)],
  [(516, 203), (522, 213), (354, 451), (364, 455), (368, 467), (369, 469), (372, 475), (515, 0)],
  [(516, 203), (522, 213), (524, 469), (528, 465), (529, 475), (530, 467), (531, 463), (527, 448), (346, 451), (347, 455), (515, 0)],
  [(428, 89), (458, 75), (479, 209), (509, 87), (511, 197), (520, 219), (521, 201), (522, 213), (532, 220), (498, 435), (141, 199), (185, 215), (188, 217), (457, 90), (465, 437), (34, 67), (43, 77), (47, 83), (50, 85), (466, 447), (405, 444), (319, 419), (326, 423), (330, 425), (342, 439), (344, 441), (406, 0)],
  [(510, 223), (516, 203), (522, 213), (533, 206), (136, 199), (162, 215), (163, 217), (165, 221), (387, 0)],
  [(423, 41), (424, 45), (425, 59), (479, 209), (510, 223), (516, 203), (522, 213), (534, 210), (138, 199), (160, 207), (174, 215), (175, 217), (177, 221), (401, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 483 then (if i < 443 then hintsAtPart0[i-423]?.getD [] else (if i < 463 then hintsAtPart1[i-443]?.getD [] else hintsAtPart2[i-463]?.getD [])) else (if i < 503 then hintsAtPart3[i-483]?.getD [] else (if i < 523 then hintsAtPart4[i-503]?.getD [] else hintsAtPart5[i-523]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (423+i)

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
theorem allSeedsChunk416 : (List.range' 416 7).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 423) : testSeed i = true := by
  have partition : List.range 423 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 7) := by decide +kernel
  have all : (List.range 423).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416]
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
theorem allRupChunk108 : (List.range' 108 5).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 113) : testRup i = true := by
  have partition : List.range 113 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 5) := by decide +kernel
  have all : (List.range 113).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 423 535 allSeeds
  · intro j lo hi
    have check := allRup (j-423) (by omega)
    have e : 423+(j-423) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29871_aux

theorem PEqualNP.Outside.L_lib_29871 :
    let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 11], [5, 13], [6, 14], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [4, 12], [4, 5], [5, 6], [6, 15], [0, 6]]
    ∀ M : List (List ℕ), M.length = 16 →
      (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 15 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29871_aux.verified M hM
