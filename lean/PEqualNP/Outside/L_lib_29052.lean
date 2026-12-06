import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29052_aux
def base : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [4, 11], [5, 6], [12, 13], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6, 13], [0, 6]]
def n : ℕ := 14
def s : ℕ := 5
def t : ℕ := 13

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
  [29, 37],
  [29, 39],
  [29, 41],
  [29, 43],
  [29, 49],
  [29, 51],
  [29, 53],
  [29, 55],
  [35, 37],
  [35, 41],
  [35, 43],
  [35, 49],
  [35, 51],
  [35, 55],
  [37, 39],
  [37, 43],
  [37, 51],
  [37, 53],
  [37, 55],
  [39, 41]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [39, 43],
  [39, 49],
  [39, 55],
  [41, 43],
  [41, 51],
  [41, 53],
  [43, 45],
  [43, 51],
  [43, 53],
  [43, 55],
  [45, 49],
  [49, 51],
  [49, 53],
  [51, 55],
  [53, 55],
  [85, 97],
  [85, 111],
  [87, 111],
  [89, 97],
  [89, 111]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [95, 97],
  [95, 111],
  [97, 101],
  [97, 105],
  [97, 109],
  [101, 111],
  [105, 111],
  [109, 111],
  [115, 137],
  [119, 137],
  [129, 137],
  [131, 137],
  [135, 137],
  [141, 143],
  [141, 147],
  [141, 153],
  [141, 159],
  [141, 163],
  [143, 145],
  [143, 149]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [143, 153],
  [143, 155],
  [143, 161],
  [145, 147],
  [145, 153],
  [145, 159],
  [145, 163],
  [147, 149],
  [147, 153],
  [147, 155],
  [147, 161],
  [149, 153],
  [149, 159],
  [149, 163],
  [153, 155],
  [153, 159],
  [153, 161],
  [153, 163],
  [155, 159],
  [155, 163]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [159, 161],
  [161, 163],
  [173, 175],
  [173, 179],
  [173, 183],
  [173, 187],
  [173, 191],
  [173, 193],
  [175, 179],
  [175, 183],
  [175, 185],
  [175, 187],
  [175, 191],
  [175, 193],
  [175, 195],
  [177, 179],
  [177, 193],
  [179, 183],
  [179, 185],
  [179, 187]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [179, 189],
  [179, 191],
  [179, 193],
  [179, 195],
  [183, 185],
  [183, 187],
  [183, 191],
  [183, 193],
  [185, 187],
  [185, 191],
  [185, 193],
  [187, 191],
  [187, 193],
  [187, 195],
  [189, 191],
  [189, 193],
  [191, 193],
  [191, 195],
  [193, 195],
  [253, 261]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [253, 265],
  [253, 273],
  [253, 279],
  [261, 263],
  [261, 267],
  [261, 275],
  [261, 277],
  [263, 265],
  [263, 267],
  [263, 273],
  [263, 279],
  [265, 267],
  [265, 275],
  [265, 277],
  [267, 273],
  [267, 277],
  [273, 275],
  [273, 277],
  [275, 277],
  [275, 279]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [277, 279],
  [309, 321],
  [309, 333],
  [313, 321],
  [313, 333],
  [321, 323],
  [321, 329],
  [323, 333],
  [325, 333],
  [329, 333],
  [174, 178, 182, 186, 190, 192],
  [34, 36, 40, 42, 48, 54, 178, 184, 190, 192],
  [34, 36, 38, 40, 42, 48, 50, 52, 184, 194],
  [140, 144, 148, 152, 154, 160],
  [174, 178, 184, 186, 190, 192],
  [36, 40, 48, 54, 174, 178, 182, 184, 190, 192],
  [28, 34, 38, 42, 48, 50, 52],
  [28, 34, 42, 48, 54, 86, 94, 96, 100, 108],
  [84, 88, 94, 100, 104, 108],
  [114, 118, 128, 130, 134, 140, 144, 148, 154, 160]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [28, 34, 38, 44, 50, 52],
  [182, 184, 186, 194, 260, 262, 264, 272, 274, 276],
  [178, 182, 184, 186, 190, 192, 260, 264, 272, 278],
  [178, 184, 186, 192, 260, 264, 266, 272, 274, 278],
  [172, 174, 182, 184, 186, 188, 190, 194, 320, 332],
  [142, 146, 152, 158, 162, 308, 312, 322, 324, 328],
  [252, 262, 266, 274, 276],
  [308, 312, 322, 328, 332],
  [96, 110, 172, 174, 178, 182, 184, 186, 188, 192],
  [136, 172, 174, 176, 182, 184, 186, 188, 190, 194],
  [48, 50, 42, 52, 40, 54, 174, 178, 182, 184, 190, 192],
  [51, 190, 192, 184, 178],
  [54, 48, 40, 174, 178, 182, 184, 190, 192, 42],
  [48, 42, 34, 40, 174, 178, 182, 184, 190, 192],
  [49],
  [37],
  [184, 178, 42, 34, 192, 50, 52, 38],
  [178, 192, 42, 34, 50, 52, 38],
  [179, 38, 42, 50, 52, 34],
  [38, 42, 34, 50, 52]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [332, 172, 184, 174, 188, 190, 194, 182, 186],
  [153, 128, 130, 134, 114, 118],
  [145, 308, 328, 312, 322, 324],
  [163, 128, 130, 134, 114, 118],
  [161, 308, 328, 324, 312, 322],
  [159],
  [28, 42, 34, 86, 108, 100, 94, 96],
  [42, 34, 86, 108, 100, 94, 96],
  [34, 86, 108, 100, 94, 96],
  [190, 178, 184, 40, 174, 54, 182, 42, 332, 172, 194, 186],
  [178, 172, 174, 110, 182, 184, 186, 96, 40, 54, 42, 332, 194],
  [173, 54, 42, 40],
  [187, 54, 42, 40],
  [277, 178, 186, 184, 192],
  [273],
  [253, 274, 184, 186, 178, 266, 192],
  [274, 266, 184, 186, 178, 192],
  [275, 190, 184, 186, 178, 182, 192],
  [175],
  [143, 128, 130, 134, 114, 118]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [147],
  [333, 142, 152, 162],
  [41],
  [185],
  [190, 182, 186, 192],
  [163],
  [143],
  [96, 34, 186, 192, 182],
  [182, 192, 110, 186, 172, 96],
  [192, 186, 110, 172, 96],
  [35, 96, 332, 110],
  [172, 186, 332, 110, 96],
  [186, 96, 332, 110],
  [187],
  [97],
  [111],
  [192],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 160 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])) else (if i < 180 then rowsAtPart8[i-160]?.getD [] else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 3, 4),
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 10),
  (1, 1, 3, 11),
  (1, 1, 3, 13),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 11),
  (1, 1, 4, 12),
  (1, 1, 4, 13),
  (1, 1, 5, 6)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 5, 7),
  (1, 1, 5, 10),
  (1, 1, 5, 13),
  (1, 1, 6, 7),
  (1, 1, 6, 11),
  (1, 1, 6, 12),
  (1, 1, 7, 8),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 8, 10),
  (1, 1, 10, 11),
  (1, 1, 10, 12),
  (1, 1, 11, 13),
  (1, 1, 12, 13),
  (1, 3, 0, 6),
  (1, 3, 0, 13),
  (1, 3, 1, 13),
  (1, 3, 2, 6),
  (1, 3, 2, 13)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 5, 6),
  (1, 3, 5, 13),
  (1, 3, 6, 8),
  (1, 3, 6, 10),
  (1, 3, 6, 12),
  (1, 3, 8, 13),
  (1, 3, 10, 13),
  (1, 3, 12, 13),
  (1, 4, 1, 12),
  (1, 4, 3, 12),
  (1, 4, 8, 12),
  (1, 4, 9, 12),
  (1, 4, 11, 12),
  (1, 5, 0, 1),
  (1, 5, 0, 3),
  (1, 5, 0, 6),
  (1, 5, 0, 9),
  (1, 5, 0, 11),
  (1, 5, 1, 2),
  (1, 5, 1, 4)
]

def keysAtPart3 : Array (Key) := #[
  (1, 5, 1, 6),
  (1, 5, 1, 7),
  (1, 5, 1, 10),
  (1, 5, 2, 3),
  (1, 5, 2, 6),
  (1, 5, 2, 9),
  (1, 5, 2, 11),
  (1, 5, 3, 4),
  (1, 5, 3, 6),
  (1, 5, 3, 7),
  (1, 5, 3, 10),
  (1, 5, 4, 6),
  (1, 5, 4, 9),
  (1, 5, 4, 11),
  (1, 5, 6, 7),
  (1, 5, 6, 9),
  (1, 5, 6, 10),
  (1, 5, 6, 11),
  (1, 5, 7, 9),
  (1, 5, 7, 11)
]

def keysAtPart4 : Array (Key) := #[
  (1, 5, 9, 10),
  (1, 5, 10, 11),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 7),
  (1, 6, 2, 9),
  (1, 6, 2, 11),
  (1, 6, 2, 12),
  (1, 6, 3, 5),
  (1, 6, 3, 7),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 13),
  (1, 6, 4, 5),
  (1, 6, 4, 12),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9)
]

def keysAtPart5 : Array (Key) := #[
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 7, 8),
  (1, 6, 7, 9),
  (1, 6, 7, 11),
  (1, 6, 7, 12),
  (1, 6, 8, 9),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 9, 11),
  (1, 6, 9, 12),
  (1, 6, 9, 13),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 11, 12),
  (1, 6, 11, 13),
  (1, 6, 12, 13),
  (1, 9, 0, 4)
]

def keysAtPart6 : Array (Key) := #[
  (1, 9, 0, 6),
  (1, 9, 0, 10),
  (1, 9, 0, 13),
  (1, 9, 4, 5),
  (1, 9, 4, 7),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 5, 6),
  (1, 9, 5, 7),
  (1, 9, 5, 10),
  (1, 9, 5, 13),
  (1, 9, 6, 7),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 7, 10),
  (1, 9, 7, 12),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 11, 12),
  (1, 9, 11, 13)
]

def keysAtPart7 : Array (Key) := #[
  (1, 9, 12, 13),
  (1, 11, 0, 6),
  (1, 11, 0, 12),
  (1, 11, 2, 6),
  (1, 11, 2, 12),
  (1, 11, 6, 7),
  (1, 11, 6, 10),
  (1, 11, 7, 12),
  (1, 11, 8, 12),
  (1, 11, 10, 12),
  (2, 6827, 0, 0),
  (2, 6435, 0, 0),
  (2, 7932, 0, 0),
  (2, 2858, 0, 0),
  (2, 6955, 0, 0),
  (2, 6571, 0, 0),
  (2, 7853, 0, 0),
  (2, 6514, 0, 0),
  (2, 7477, 0, 0),
  (2, 2922, 0, 0)
]

def keysAtPart8 : Array (Key) := #[
  (2, 6957, 0, 0),
  (2, 7292, 0, 0),
  (2, 7075, 0, 0),
  (2, 4899, 0, 0),
  (2, 4208, 0, 0),
  (2, 1461, 0, 0),
  (2, 6317, 0, 0),
  (2, 5301, 0, 0),
  (2, 6063, 0, 0),
  (2, 4192, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(155, 36), (0, 29), (8, 35), (14, 39), (156, 0)],
  [(12, 35), (16, 37), (24, 41), (27, 43), (31, 49), (33, 55), (151, 0)],
  [(155, 36), (171, 51), (17, 53), (170, 0)],
  [(150, 186), (171, 51), (172, 54), (113, 195), (18, 37), (22, 39), (34, 53), (152, 0)],
  [(4, 29), (11, 35), (21, 39), (30, 45), (31, 51), (32, 53), (160, 0)],
  [(174, 49), (0, 29), (8, 35), (14, 39), (15, 43), (16, 51), (17, 53), (156, 0)],
  [(174, 49), (175, 37), (156, 28), (2, 41), (7, 55), (152, 194), (151, 190), (117, 0)],
  [(176, 184), (90, 175), (104, 183), (108, 187), (109, 191), (150, 0)],
  [(174, 49), (175, 37), (98, 185), (103, 195), (156, 28), (152, 40), (2, 0)],
  [(174, 49), (175, 37), (178, 179), (156, 28), (177, 192), (2, 41), (110, 185), (118, 195), (152, 0)],
  [(164, 320), (141, 309), (143, 313), (145, 323), (146, 329), (167, 0)],
  [(55, 141), (64, 145), (71, 149), (74, 155), (76, 161), (159, 0)],
  [(58, 143), (63, 147), (64, 153), (65, 159), (66, 163), (165, 0)],
  [(57, 141), (66, 145), (73, 149), (77, 153), (79, 155), (81, 161), (153, 0)],
  [(62, 143), (70, 147), (76, 153), (80, 159), (81, 163), (165, 0)],
  [(56, 141), (65, 145), (72, 149), (75, 153), (78, 155), (80, 161), (153, 0)],
  [(174, 49), (157, 54), (22, 39), (33, 51), (34, 53), (156, 0)],
  [(186, 28), (1, 39), (5, 51), (6, 53), (179, 0)],
  [(187, 42), (3, 29), (20, 39), (26, 45), (27, 51), (28, 53), (160, 0)],
  [(150, 192), (180, 188), (115, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(189, 190), (114, 189), (116, 193), (168, 0)],
  [(82, 175), (83, 179), (84, 183), (85, 187), (86, 191), (87, 193), (150, 0)],
  [(174, 49), (175, 37), (91, 175), (99, 179), (105, 183), (108, 185), (111, 191), (112, 193), (155, 0)],
  [(126, 261), (133, 265), (135, 267), (137, 273), (138, 275), (140, 279), (163, 0)],
  [(121, 253), (129, 263), (134, 267), (136, 275), (137, 277), (166, 0)],
  [(194, 273), (119, 261), (120, 265), (122, 279), (163, 0)],
  [(194, 273), (193, 277), (195, 253), (166, 262), (123, 261), (127, 265), (130, 279), (163, 0)],
  [(194, 273), (125, 261), (132, 265), (139, 279), (162, 0)],
  [(194, 273), (88, 179), (89, 183), (90, 185), (91, 187), (92, 191), (93, 193), (94, 195), (193, 277), (197, 275), (196, 266), (124, 261), (128, 263), (131, 265), (161, 0)],
  [(53, 141), (58, 145), (59, 149), (60, 153), (61, 155), (62, 161), (153, 0)],
  [(54, 141), (63, 145), (67, 149), (68, 153), (69, 155), (70, 161), (153, 0)],
  [(185, 159), (200, 147), (142, 309), (144, 313), (147, 323), (148, 325), (149, 329), (165, 0)],
  [(174, 49), (2, 29), (9, 35), (19, 39), (23, 43), (24, 51), (25, 53), (156, 0)],
  [(198, 175), (98, 179), (104, 183), (108, 187), (109, 191), (110, 193), (150, 0)],
  [(185, 159), (198, 175), (200, 147), (203, 185), (150, 178), (83, 173), (95, 177), (100, 189), (103, 195), (169, 136), (180, 332), (48, 115), (49, 119), (50, 129), (51, 131), (52, 135), (142, 309), (144, 313), (147, 323), (148, 325), (149, 329), (181, 153), (183, 163), (199, 143), (165, 0)],
  [(57, 141), (66, 145), (73, 149), (77, 153), (79, 155), (81, 161), (153, 0)],
  [(53, 141), (58, 145), (59, 149), (60, 153), (61, 155), (62, 161), (153, 0)],
  [(198, 175), (203, 185), (204, 190), (86, 173), (101, 179), (114, 189), (168, 110), (37, 87), (41, 95), (45, 101), (47, 109), (188, 0)],
  [(198, 175), (203, 185), (204, 190), (101, 179), (114, 189), (168, 0)],
  [(198, 175), (203, 185), (208, 182), (97, 179), (106, 191), (154, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(198, 175), (202, 41), (203, 185), (10, 43), (13, 55), (191, 173), (192, 187), (209, 192), (102, 179), (107, 183), (118, 195), (190, 0)],
  [(198, 175), (203, 185), (209, 192), (107, 183), (115, 189), (116, 191), (118, 195), (180, 0)],
  [(210, 35), (211, 172), (84, 183), (87, 193), (207, 0)],
  [(174, 49), (175, 37), (198, 175), (202, 41), (203, 185), (99, 179), (105, 183), (111, 191), (112, 193), (155, 54), (13, 35), (29, 43), (173, 0)],
  [(35, 85), (38, 89), (40, 95), (42, 101), (43, 105), (44, 109), (158, 0)],
  [(36, 85), (39, 89), (41, 95), (45, 101), (46, 105), (47, 109), (158, 0)],
  [(198, 175), (203, 185), (213, 187), (214, 97), (215, 111), (209, 172), (83, 179), (86, 191), (154, 0)],
  [(198, 175), (203, 185), (205, 163), (206, 143), (213, 187), (214, 97), (215, 111), (216, 192), (212, 332), (87, 173), (96, 177), (107, 183), (115, 189), (116, 191), (118, 195), (142, 309), (144, 313), (147, 323), (148, 325), (149, 329), (201, 152), (169, 136), (182, 145), (184, 161), (55, 141), (71, 149), (74, 155), (48, 115), (49, 119), (50, 129), (51, 131), (52, 135), (159, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 190 then hintsAtPart0[i-170]?.getD [] else (if i < 210 then hintsAtPart1[i-190]?.getD [] else hintsAtPart2[i-210]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (170+i)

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
theorem allSeedsChunk160 : (List.range' 160 10).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 170) : testSeed i = true := by
  have partition : List.range 170 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 10) := by decide +kernel
  have all : (List.range 170).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160]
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
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 48) : testRup i = true := by
  have partition : List.range 48 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) := by decide +kernel
  have all : (List.range 48).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 170 217 allSeeds
  · intro j lo hi
    have check := allRup (j-170) (by omega)
    have e : 170+(j-170) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29052_aux

theorem PEqualNP.Outside.L_lib_29052 :
    let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [4, 11], [5, 6], [12, 13], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6, 13], [0, 6]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 13 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29052_aux.verified M hM
