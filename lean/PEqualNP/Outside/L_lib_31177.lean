import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_31177_aux
def base : List (List ℕ) := [[3, 4], [25, 26], [28, 29], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 22, 23], [2, 23, 24], [1, 2, 24], [1, 2], [2, 26, 27], [0, 2, 27], [0, 2], [0, 29, 30], [0, 1, 30], [0, 1]]
def n : ℕ := 31
def s : ℕ := 20
def t : ℕ := 22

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
  [1489, 1495],
  [1489, 1501],
  [1489, 1505],
  [1489, 1515],
  [1489, 1519],
  [1489, 1521],
  [1489, 1523],
  [1489, 1529],
  [1489, 1535],
  [1495, 1497],
  [1495, 1501],
  [1495, 1505],
  [1495, 1507],
  [1495, 1511],
  [1495, 1517],
  [1495, 1521],
  [1495, 1525],
  [1495, 1529],
  [1495, 1533],
  [1495, 1539]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [1495, 1541],
  [1495, 1543],
  [1495, 1545],
  [1495, 1547],
  [1495, 1549],
  [1497, 1501],
  [1497, 1505],
  [1497, 1515],
  [1497, 1519],
  [1497, 1521],
  [1497, 1523],
  [1497, 1529],
  [1497, 1535],
  [1499, 1501],
  [1499, 1505],
  [1499, 1511],
  [1499, 1517],
  [1499, 1521],
  [1499, 1529],
  [1499, 1541]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [1499, 1543],
  [1499, 1547],
  [1501, 1503],
  [1501, 1507],
  [1501, 1515],
  [1501, 1519],
  [1501, 1523],
  [1501, 1525],
  [1501, 1533],
  [1501, 1535],
  [1501, 1539],
  [1501, 1545],
  [1501, 1549],
  [1503, 1505],
  [1503, 1511],
  [1503, 1517],
  [1503, 1521],
  [1503, 1529],
  [1503, 1541],
  [1503, 1543]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [1503, 1547],
  [1505, 1507],
  [1505, 1515],
  [1505, 1519],
  [1505, 1523],
  [1505, 1525],
  [1505, 1533],
  [1505, 1535],
  [1505, 1539],
  [1505, 1545],
  [1505, 1549],
  [1507, 1521],
  [1507, 1529],
  [1509, 1511],
  [1509, 1517],
  [1509, 1539],
  [1509, 1541],
  [1509, 1543],
  [1509, 1545],
  [1509, 1547]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [1509, 1549],
  [1511, 1515],
  [1511, 1519],
  [1511, 1521],
  [1511, 1523],
  [1511, 1525],
  [1511, 1529],
  [1511, 1533],
  [1511, 1535],
  [1513, 1539],
  [1513, 1545],
  [1513, 1549],
  [1515, 1517],
  [1515, 1521],
  [1515, 1525],
  [1515, 1529],
  [1515, 1533],
  [1515, 1541],
  [1515, 1543],
  [1515, 1547]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [1517, 1519],
  [1517, 1523],
  [1517, 1535],
  [1517, 1539],
  [1517, 1545],
  [1517, 1549],
  [1519, 1521],
  [1519, 1525],
  [1519, 1529],
  [1519, 1533],
  [1519, 1541],
  [1519, 1543],
  [1519, 1547],
  [1521, 1535],
  [1521, 1539],
  [1521, 1545],
  [1521, 1549],
  [1523, 1525],
  [1523, 1533],
  [1525, 1529]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [1525, 1535],
  [1525, 1539],
  [1525, 1541],
  [1525, 1545],
  [1525, 1547],
  [1525, 1549],
  [1529, 1533],
  [1533, 1535],
  [1533, 1539],
  [1533, 1541],
  [1533, 1543],
  [1533, 1545],
  [1533, 1547],
  [1533, 1549],
  [1539, 1541],
  [1539, 1547],
  [1541, 1545],
  [1541, 1549],
  [1545, 1547],
  [1547, 1549]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [1494, 1500, 1504, 1510, 1514, 1518, 1522, 1528, 1534, 1538, 1540, 1546],
  [1488, 1496, 1500, 1504, 1510, 1516, 1520, 1524, 1532, 1538, 1540, 1542, 1544, 1546, 1548],
  [1488, 1494, 1496, 1498, 1502, 1506, 1510, 1514, 1518, 1524, 1532, 1538, 1540, 1542, 1544, 1546, 1548],
  [1494, 1498, 1502, 1508, 1514, 1518, 1524, 1532, 1538, 1544, 1548],
  [1494, 1500, 1504, 1508, 1512, 1516, 1520, 1524, 1532, 1540, 1546],
  [1500, 1504, 1510, 1516, 1520, 1524, 1532, 1538, 1540, 1542, 1544, 1546, 1548, 1514, 1518, 1522, 1528, 1534],
  [1501, 1506, 1510, 1514, 1518, 1524, 1532, 1538, 1540, 1542, 1544, 1546, 1548],
  [1506, 1510, 1514, 1518, 1524, 1532, 1538, 1540, 1542, 1544, 1546, 1548, 1516, 1520, 1522, 1528, 1534],
  [1510, 1514, 1520, 1524, 1532, 1538, 1540, 1542, 1544, 1546, 1548, 1516, 1518, 1522, 1528, 1534],
  [1514, 1516, 1524, 1532, 1538, 1544, 1548, 1520, 1540, 1542, 1546, 1518, 1522, 1528, 1534],
  [1516, 1518, 1524, 1532, 1540, 1546, 1538, 1544, 1548, 1542, 1520, 1522, 1528, 1534],
  [1518, 1520, 1532, 1538, 1544, 1548, 1540, 1546, 1542, 1524, 1522, 1528, 1534],
  [1520, 1522, 1532, 1540, 1546, 1538, 1544, 1548, 1542, 1524, 1528, 1534],
  [1521, 1524, 1532, 1538, 1540, 1542, 1544, 1546, 1548],
  [1524, 1528, 1540, 1546, 1538, 1544, 1548, 1542, 1532, 1534],
  [1528, 1532, 1538, 1540, 1546, 1544, 1548, 1542, 1534],
  [1532, 1534, 1540, 1542, 1544, 1546, 1548, 1538],
  [1534, 1538, 1540, 1546, 1542, 1544, 1548],
  [1538, 1540, 1548, 1544, 1546, 1542],
  [1541]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [1547, 1524, 1532, 1494, 1538, 1544, 1548],
  [1524, 1494, 1532, 1538, 1544, 1548],
  [1494, 1548, 1532, 1544, 1538],
  [1548, 1544, 1538, 1532],
  [1549],
  [1544, 1538, 1546],
  [1538, 1546],
  [1546],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 24, 0, 3),
  (1, 24, 0, 6),
  (1, 24, 0, 8),
  (1, 24, 0, 13),
  (1, 24, 0, 15),
  (1, 24, 0, 16),
  (1, 24, 0, 17),
  (1, 24, 0, 20),
  (1, 24, 0, 23),
  (1, 24, 3, 4),
  (1, 24, 3, 6),
  (1, 24, 3, 8),
  (1, 24, 3, 9),
  (1, 24, 3, 11),
  (1, 24, 3, 14),
  (1, 24, 3, 16),
  (1, 24, 3, 18),
  (1, 24, 3, 20),
  (1, 24, 3, 22),
  (1, 24, 3, 25)
]

def keysAtPart1 : Array (Key) := #[
  (1, 24, 3, 26),
  (1, 24, 3, 27),
  (1, 24, 3, 28),
  (1, 24, 3, 29),
  (1, 24, 3, 30),
  (1, 24, 4, 6),
  (1, 24, 4, 8),
  (1, 24, 4, 13),
  (1, 24, 4, 15),
  (1, 24, 4, 16),
  (1, 24, 4, 17),
  (1, 24, 4, 20),
  (1, 24, 4, 23),
  (1, 24, 5, 6),
  (1, 24, 5, 8),
  (1, 24, 5, 11),
  (1, 24, 5, 14),
  (1, 24, 5, 16),
  (1, 24, 5, 20),
  (1, 24, 5, 26)
]

def keysAtPart2 : Array (Key) := #[
  (1, 24, 5, 27),
  (1, 24, 5, 29),
  (1, 24, 6, 7),
  (1, 24, 6, 9),
  (1, 24, 6, 13),
  (1, 24, 6, 15),
  (1, 24, 6, 17),
  (1, 24, 6, 18),
  (1, 24, 6, 22),
  (1, 24, 6, 23),
  (1, 24, 6, 25),
  (1, 24, 6, 28),
  (1, 24, 6, 30),
  (1, 24, 7, 8),
  (1, 24, 7, 11),
  (1, 24, 7, 14),
  (1, 24, 7, 16),
  (1, 24, 7, 20),
  (1, 24, 7, 26),
  (1, 24, 7, 27)
]

def keysAtPart3 : Array (Key) := #[
  (1, 24, 7, 29),
  (1, 24, 8, 9),
  (1, 24, 8, 13),
  (1, 24, 8, 15),
  (1, 24, 8, 17),
  (1, 24, 8, 18),
  (1, 24, 8, 22),
  (1, 24, 8, 23),
  (1, 24, 8, 25),
  (1, 24, 8, 28),
  (1, 24, 8, 30),
  (1, 24, 9, 16),
  (1, 24, 9, 20),
  (1, 24, 10, 11),
  (1, 24, 10, 14),
  (1, 24, 10, 25),
  (1, 24, 10, 26),
  (1, 24, 10, 27),
  (1, 24, 10, 28),
  (1, 24, 10, 29)
]

def keysAtPart4 : Array (Key) := #[
  (1, 24, 10, 30),
  (1, 24, 11, 13),
  (1, 24, 11, 15),
  (1, 24, 11, 16),
  (1, 24, 11, 17),
  (1, 24, 11, 18),
  (1, 24, 11, 20),
  (1, 24, 11, 22),
  (1, 24, 11, 23),
  (1, 24, 12, 25),
  (1, 24, 12, 28),
  (1, 24, 12, 30),
  (1, 24, 13, 14),
  (1, 24, 13, 16),
  (1, 24, 13, 18),
  (1, 24, 13, 20),
  (1, 24, 13, 22),
  (1, 24, 13, 26),
  (1, 24, 13, 27),
  (1, 24, 13, 29)
]

def keysAtPart5 : Array (Key) := #[
  (1, 24, 14, 15),
  (1, 24, 14, 17),
  (1, 24, 14, 23),
  (1, 24, 14, 25),
  (1, 24, 14, 28),
  (1, 24, 14, 30),
  (1, 24, 15, 16),
  (1, 24, 15, 18),
  (1, 24, 15, 20),
  (1, 24, 15, 22),
  (1, 24, 15, 26),
  (1, 24, 15, 27),
  (1, 24, 15, 29),
  (1, 24, 16, 23),
  (1, 24, 16, 25),
  (1, 24, 16, 28),
  (1, 24, 16, 30),
  (1, 24, 17, 18),
  (1, 24, 17, 22),
  (1, 24, 18, 20)
]

def keysAtPart6 : Array (Key) := #[
  (1, 24, 18, 23),
  (1, 24, 18, 25),
  (1, 24, 18, 26),
  (1, 24, 18, 28),
  (1, 24, 18, 29),
  (1, 24, 18, 30),
  (1, 24, 20, 22),
  (1, 24, 22, 23),
  (1, 24, 22, 25),
  (1, 24, 22, 26),
  (1, 24, 22, 27),
  (1, 24, 22, 28),
  (1, 24, 22, 29),
  (1, 24, 22, 30),
  (1, 24, 25, 26),
  (1, 24, 25, 29),
  (1, 24, 26, 28),
  (1, 24, 26, 30),
  (1, 24, 28, 29),
  (1, 24, 29, 30)
]

def keysAtPart7 : Array (Key) := #[
  (2, 647145806, 0, 0),
  (2, 29013672, 0, 0),
  (2, 29054272, 0, 0),
  (2, 767253329, 0, 0),
  (2, 1538960049, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(140, 1494), (0, 1489), (9, 1497), (141, 0)],
  [(1, 1489), (10, 1495), (25, 1497), (33, 1499), (42, 1503), (142, 0)],
  [(146, 1501), (145, 1504), (2, 1489), (11, 1495), (26, 1497), (34, 1499), (53, 1503), (142, 0)],
  [(147, 1506), (12, 1495), (43, 1501), (61, 1505), (140, 0)],
  [(148, 1510), (13, 1495), (35, 1499), (54, 1503), (73, 1509), (143, 0)],
  [(149, 1514), (3, 1489), (27, 1497), (44, 1501), (62, 1505), (81, 1511), (141, 0)],
  [(150, 1516), (14, 1495), (36, 1499), (55, 1503), (74, 1509), (92, 1515), (143, 0)],
  [(151, 1518), (4, 1489), (28, 1497), (45, 1501), (63, 1505), (82, 1511), (100, 1517), (141, 0)],
  [(5, 1489), (15, 1495), (29, 1497), (37, 1499), (56, 1503), (71, 1507), (83, 1511), (93, 1515), (106, 1519), (142, 0)],
  [(153, 1521), (152, 1522), (6, 1489), (30, 1497), (46, 1501), (64, 1505), (84, 1511), (101, 1517), (141, 0)],
  [(154, 1524), (16, 1495), (47, 1501), (65, 1505), (85, 1511), (94, 1515), (107, 1519), (117, 1523), (140, 0)],
  [(155, 1528), (7, 1489), (17, 1495), (31, 1497), (38, 1499), (57, 1503), (72, 1507), (86, 1511), (95, 1515), (108, 1519), (119, 1525), (142, 0)],
  [(156, 1532), (18, 1495), (48, 1501), (66, 1505), (87, 1511), (96, 1515), (109, 1519), (118, 1523), (126, 1529), (140, 0)],
  [(157, 1534), (8, 1489), (32, 1497), (49, 1501), (67, 1505), (88, 1511), (102, 1517), (113, 1521), (120, 1525), (127, 1533), (141, 0)],
  [(20, 1495), (39, 1499), (58, 1503), (76, 1509), (97, 1515), (110, 1519), (122, 1525), (129, 1533), (134, 1539), (136, 1545), (137, 1549), (143, 0)],
  [(41, 1499), (60, 1503), (79, 1509), (99, 1515), (112, 1519), (143, 0)],
  [(159, 1541), (160, 1547), (158, 1542), (40, 1499), (59, 1503), (77, 1509), (98, 1515), (111, 1519), (143, 0)],
  [(159, 1541), (161, 1524), (47, 1501), (65, 1505), (85, 1511), (94, 1515), (107, 1519), (117, 1523), (119, 1529), (120, 1535), (124, 1547), (140, 0)],
  [(159, 1541), (162, 1494), (0, 1489), (9, 1497), (10, 1501), (11, 1505), (13, 1511), (14, 1517), (15, 1521), (16, 1525), (21, 1543), (23, 1547), (141, 0)],
  [(159, 1541), (24, 1495), (52, 1501), (70, 1505), (80, 1509), (91, 1513), (105, 1517), (116, 1521), (125, 1525), (133, 1533), (139, 1547), (144, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(159, 1541), (164, 1549), (158, 1542), (163, 1532), (130, 0)],
  [(159, 1541), (165, 1544), (22, 1495), (51, 1501), (69, 1505), (78, 1509), (90, 1513), (104, 1517), (115, 1521), (123, 1525), (131, 1533), (144, 0)],
  [(159, 1541), (166, 1538), (19, 1495), (50, 1501), (68, 1505), (75, 1509), (89, 1513), (103, 1517), (114, 1521), (121, 1525), (128, 1533), (144, 0)],
  [(164, 1549), (167, 1546), (23, 1495), (41, 1499), (60, 1503), (79, 1509), (99, 1515), (112, 1519), (124, 1525), (132, 1533), (135, 1539), (138, 1545), (143, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 165 then hintsAtPart0[i-145]?.getD [] else hintsAtPart1[i-165]?.getD [])

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (145+i)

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
theorem allSeedsChunk144 : (List.range' 144 1).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 145) : testSeed i = true := by
  have partition : List.range 145 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 1) := by decide +kernel
  have all : (List.range 145).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk12 : (List.range' 12 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 24) : testRup i = true := by
  have partition : List.range 24 = (List.range' 0 12) ++ (List.range' 12 12) := by decide +kernel
  have all : (List.range 24).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 145 168 allSeeds
  · intro j lo hi
    have check := allRup (j-145) (by omega)
    have e : 145+(j-145) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_31177_aux

theorem PEqualNP.Outside.L_lib_31177 :
    let N : List (List ℕ) := [[3, 4], [25, 26], [28, 29], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 22, 23], [2, 23, 24], [1, 2, 24], [1, 2], [2, 26, 27], [0, 2, 27], [0, 2], [0, 29, 30], [0, 1, 30], [0, 1]]
    ∀ M : List (List ℕ), M.length = 31 →
      (∀ v : ℕ, v < 31 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 31 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 20 ∧ q 0 = 22 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_31177_aux.verified M hM
