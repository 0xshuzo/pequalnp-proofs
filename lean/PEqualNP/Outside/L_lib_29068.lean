import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29068_aux
def base : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 5], [12, 13], [0, 6], [0, 14], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [5, 6, 13], [5, 6], [0, 1]]
def n : ℕ := 15
def s : ℕ := 1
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
  [63, 71],
  [63, 87],
  [69, 71],
  [69, 87],
  [71, 73],
  [71, 75],
  [71, 81],
  [71, 85],
  [71, 89],
  [73, 87],
  [75, 87],
  [81, 87],
  [85, 87],
  [87, 89],
  [153, 159],
  [153, 173],
  [153, 177],
  [155, 159],
  [155, 165],
  [155, 167]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [155, 173],
  [155, 175],
  [155, 177],
  [155, 179],
  [159, 165],
  [159, 167],
  [159, 171],
  [159, 173],
  [159, 175],
  [159, 179],
  [165, 167],
  [165, 169],
  [165, 173],
  [165, 177],
  [167, 171],
  [167, 173],
  [167, 177],
  [167, 179],
  [169, 171],
  [169, 173]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [169, 177],
  [169, 179],
  [171, 173],
  [173, 175],
  [173, 179],
  [175, 177],
  [177, 179],
  [247, 249],
  [247, 253],
  [247, 263],
  [247, 265],
  [247, 269],
  [249, 251],
  [249, 255],
  [249, 259],
  [249, 261],
  [249, 269],
  [251, 253],
  [251, 255],
  [251, 261]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [251, 263],
  [251, 265],
  [251, 269],
  [253, 255],
  [253, 259],
  [253, 261],
  [253, 263],
  [253, 265],
  [253, 269],
  [255, 261],
  [255, 263],
  [255, 265],
  [255, 269],
  [259, 261],
  [259, 263],
  [259, 265],
  [259, 269],
  [261, 263],
  [261, 265],
  [261, 269]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [263, 265],
  [263, 269],
  [265, 269],
  [333, 341],
  [333, 349],
  [333, 357],
  [341, 343],
  [341, 345],
  [341, 351],
  [341, 355],
  [341, 359],
  [343, 349],
  [343, 357],
  [345, 349],
  [345, 357],
  [349, 351],
  [349, 355],
  [349, 359],
  [351, 357],
  [355, 357]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [357, 359],
  [332, 342, 344, 350, 354, 358],
  [62, 68, 72, 74, 80, 84, 88],
  [154, 158, 166, 168, 172, 176],
  [248, 252, 254, 260, 262, 264, 268],
  [152, 154, 158, 164, 166, 168, 172, 174, 178],
  [154, 158, 164, 170, 172, 176, 178],
  [248, 252, 260, 262, 264, 268],
  [248, 252, 254, 258, 262, 264, 268],
  [158, 166, 176, 246, 250, 254, 258, 260, 262, 264, 268],
  [70, 86, 152, 154, 158, 164, 166, 168, 170, 174, 178],
  [158, 166, 174, 176, 246, 250, 254, 258, 260, 262, 268],
  [166, 176, 178, 246, 248, 250, 254, 258, 260, 262, 264],
  [158, 166, 172, 176, 246, 250, 254, 258, 260, 264, 268],
  [152, 154, 164, 166, 170, 172, 174, 178, 340, 348, 356],
  [71],
  [87],
  [173],
  [165],
  [176, 166, 154, 158]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [166, 158, 154],
  [158, 154],
  [349],
  [359, 154, 166],
  [341],
  [154],
  [251],
  [253],
  [263],
  [264, 260, 268],
  [260, 268],
  [268],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD [])))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 1, 5),
  (1, 2, 1, 13),
  (1, 2, 4, 5),
  (1, 2, 4, 13),
  (1, 2, 5, 6),
  (1, 2, 5, 7),
  (1, 2, 5, 10),
  (1, 2, 5, 12),
  (1, 2, 5, 14),
  (1, 2, 6, 13),
  (1, 2, 7, 13),
  (1, 2, 10, 13),
  (1, 2, 12, 13),
  (1, 2, 13, 14),
  (1, 5, 1, 4),
  (1, 5, 1, 11),
  (1, 5, 1, 13),
  (1, 5, 2, 4),
  (1, 5, 2, 7),
  (1, 5, 2, 8)
]

def keysAtPart1 : Array (Key) := #[
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 2, 14),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 4, 14),
  (1, 5, 7, 8),
  (1, 5, 7, 9),
  (1, 5, 7, 11),
  (1, 5, 7, 13),
  (1, 5, 8, 10),
  (1, 5, 8, 11),
  (1, 5, 8, 13),
  (1, 5, 8, 14),
  (1, 5, 9, 10),
  (1, 5, 9, 11)
]

def keysAtPart2 : Array (Key) := #[
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 10, 11),
  (1, 5, 11, 12),
  (1, 5, 11, 14),
  (1, 5, 12, 13),
  (1, 5, 13, 14),
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 14),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 9),
  (1, 8, 4, 10),
  (1, 8, 4, 14),
  (1, 8, 5, 6),
  (1, 8, 5, 7),
  (1, 8, 5, 10)
]

def keysAtPart3 : Array (Key) := #[
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 14),
  (1, 8, 6, 7),
  (1, 8, 6, 9),
  (1, 8, 6, 10),
  (1, 8, 6, 11),
  (1, 8, 6, 12),
  (1, 8, 6, 14),
  (1, 8, 7, 10),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 14),
  (1, 8, 9, 10),
  (1, 8, 9, 11),
  (1, 8, 9, 12),
  (1, 8, 9, 14),
  (1, 8, 10, 11),
  (1, 8, 10, 12),
  (1, 8, 10, 14)
]

def keysAtPart4 : Array (Key) := #[
  (1, 8, 11, 12),
  (1, 8, 11, 14),
  (1, 8, 12, 14),
  (1, 11, 1, 5),
  (1, 11, 1, 9),
  (1, 11, 1, 13),
  (1, 11, 5, 6),
  (1, 11, 5, 7),
  (1, 11, 5, 10),
  (1, 11, 5, 12),
  (1, 11, 5, 14),
  (1, 11, 6, 9),
  (1, 11, 6, 13),
  (1, 11, 7, 9),
  (1, 11, 7, 13),
  (1, 11, 9, 10),
  (1, 11, 9, 12),
  (1, 11, 9, 14),
  (1, 11, 10, 13),
  (1, 11, 12, 13)
]

def keysAtPart5 : Array (Key) := #[
  (1, 11, 13, 14),
  (2, 21722, 0, 0),
  (2, 23770, 0, 0),
  (2, 21674, 0, 0),
  (2, 23766, 0, 0),
  (2, 23511, 0, 0),
  (2, 4906, 0, 0),
  (2, 23638, 0, 0),
  (2, 23254, 0, 0),
  (2, 24238, 0, 0),
  (2, 22487, 0, 0),
  (2, 20142, 0, 0),
  (2, 7870, 0, 0),
  (2, 22190, 0, 0),
  (2, 24007, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(0, 63), (2, 69), (4, 73), (5, 75), (6, 81), (7, 85), (8, 89), (102, 0)],
  [(1, 63), (3, 69), (9, 73), (10, 75), (11, 81), (12, 85), (13, 89), (102, 0)],
  [(115, 71), (116, 87), (15, 153), (20, 155), (27, 159), (32, 165), (35, 167), (39, 169), (42, 171), (43, 175), (44, 179), (110, 0)],
  [(117, 173), (18, 155), (24, 159), (30, 167), (31, 169), (33, 177), (103, 0)],
  [(117, 173), (118, 165), (103, 168), (38, 171), (41, 179), (106, 0)],
  [(117, 173), (118, 165), (119, 176), (16, 153), (40, 169), (45, 175), (46, 179), (105, 0)],
  [(117, 173), (118, 165), (120, 166), (34, 171), (36, 177), (37, 179), (106, 0)],
  [(84, 333), (91, 343), (93, 345), (95, 351), (96, 355), (97, 359), (101, 0)],
  [(117, 173), (118, 165), (122, 349), (90, 341), (100, 357), (121, 158), (14, 153), (26, 171), (28, 175), (29, 179), (114, 0)],
  [(83, 333), (86, 343), (87, 345), (88, 351), (89, 355), (90, 359), (101, 0)],
  [(117, 173), (118, 165), (122, 349), (124, 341), (121, 158), (14, 153), (25, 167), (26, 171), (28, 175), (29, 179), (123, 359), (114, 356), (85, 333), (92, 343), (94, 345), (98, 351), (99, 355), (101, 0)],
  [(52, 249), (57, 253), (58, 255), (59, 261), (60, 263), (61, 265), (62, 269), (104, 0)],
  [(125, 154), (126, 251), (48, 247), (63, 255), (64, 259), (65, 261), (66, 263), (67, 265), (68, 269), (17, 159), (19, 167), (22, 177), (109, 0)],
  [(117, 173), (125, 154), (126, 251), (49, 247), (70, 255), (74, 259), (77, 261), (80, 265), (81, 269), (17, 159), (19, 167), (22, 177), (113, 0)],
  [(125, 154), (126, 251), (127, 253), (128, 263), (17, 159), (19, 167), (22, 177), (107, 248), (47, 247), (53, 255), (54, 259), (109, 0)],
  [(125, 154), (126, 251), (128, 263), (129, 264), (17, 159), (19, 167), (21, 175), (22, 177), (50, 247), (71, 255), (75, 259), (111, 0)],
  [(127, 253), (128, 263), (130, 260), (55, 249), (69, 255), (73, 259), (78, 265), (108, 0)],
  [(125, 154), (126, 251), (128, 263), (131, 268), (19, 167), (22, 177), (23, 179), (51, 247), (56, 249), (72, 255), (76, 259), (79, 261), (82, 265), (112, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  hintsAtPart0[i-115]?.getD []

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (115+i)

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
theorem allSeedsChunk112 : (List.range' 112 3).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 115) : testSeed i = true := by
  have partition : List.range 115 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 3) := by decide +kernel
  have all : (List.range 115).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk12 : (List.range' 12 6).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 18) : testRup i = true := by
  have partition : List.range 18 = (List.range' 0 12) ++ (List.range' 12 6) := by decide +kernel
  have all : (List.range 18).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 115 132 allSeeds
  · intro j lo hi
    have check := allRup (j-115) (by omega)
    have e : 115+(j-115) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29068_aux

theorem PEqualNP.Outside.L_lib_29068 :
    let N : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 5], [12, 13], [0, 6], [0, 14], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [5, 6, 13], [5, 6], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 13 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29068_aux.verified M hM
