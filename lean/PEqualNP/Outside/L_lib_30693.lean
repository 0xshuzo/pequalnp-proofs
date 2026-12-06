import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30693_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [16, 17], [6, 18], [7, 19], [20, 21], [9, 10], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6, 17], [5, 6], [6, 7], [7, 8], [8, 9, 21], [8, 9], [0, 10]]
def n : ℕ := 23
def s : ℕ := 11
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
  [139, 141],
  [139, 149],
  [139, 151],
  [139, 155],
  [139, 159],
  [139, 161],
  [139, 167],
  [139, 171],
  [139, 173],
  [139, 175],
  [139, 177],
  [139, 179],
  [141, 143],
  [141, 149],
  [141, 153],
  [141, 157],
  [141, 183],
  [143, 151],
  [143, 155],
  [143, 159]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [143, 161],
  [143, 167],
  [143, 171],
  [143, 173],
  [143, 177],
  [143, 179],
  [149, 151],
  [149, 155],
  [149, 159],
  [149, 161],
  [149, 167],
  [149, 171],
  [149, 173],
  [149, 177],
  [149, 179],
  [151, 153],
  [151, 157],
  [151, 183],
  [153, 155],
  [153, 159]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [153, 161],
  [153, 167],
  [153, 171],
  [153, 173],
  [153, 177],
  [153, 179],
  [155, 157],
  [155, 183],
  [157, 159],
  [157, 161],
  [157, 167],
  [157, 171],
  [157, 173],
  [157, 177],
  [157, 179],
  [159, 183],
  [161, 163],
  [161, 165],
  [161, 171],
  [161, 173]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [161, 175],
  [161, 183],
  [163, 167],
  [163, 179],
  [165, 167],
  [165, 179],
  [167, 171],
  [167, 173],
  [167, 175],
  [167, 183],
  [171, 173],
  [171, 175],
  [171, 179],
  [171, 183],
  [173, 179],
  [173, 183],
  [175, 179],
  [177, 183],
  [179, 181],
  [179, 183]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [231, 233],
  [231, 237],
  [231, 247],
  [231, 251],
  [231, 253],
  [231, 255],
  [231, 257],
  [231, 259],
  [231, 261],
  [231, 265],
  [231, 269],
  [231, 273],
  [233, 235],
  [233, 239],
  [233, 245],
  [233, 249],
  [233, 255],
  [233, 263],
  [233, 271],
  [233, 273]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [233, 275],
  [235, 237],
  [235, 247],
  [235, 251],
  [235, 253],
  [235, 255],
  [235, 257],
  [235, 259],
  [235, 261],
  [235, 265],
  [235, 269],
  [235, 273],
  [237, 239],
  [237, 245],
  [237, 249],
  [237, 255],
  [237, 263],
  [237, 271],
  [237, 273],
  [237, 275]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [239, 247],
  [239, 251],
  [239, 253],
  [239, 255],
  [239, 257],
  [239, 259],
  [239, 261],
  [239, 265],
  [239, 269],
  [239, 273],
  [245, 247],
  [245, 251],
  [245, 255],
  [245, 257],
  [245, 259],
  [245, 261],
  [245, 265],
  [245, 269],
  [245, 273],
  [247, 249]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [247, 253],
  [247, 259],
  [247, 263],
  [247, 271],
  [247, 273],
  [247, 275],
  [249, 251],
  [249, 255],
  [249, 257],
  [249, 259],
  [249, 261],
  [249, 265],
  [249, 269],
  [249, 273],
  [251, 255],
  [251, 263],
  [251, 271],
  [251, 273],
  [251, 275],
  [253, 255]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [253, 257],
  [253, 265],
  [253, 273],
  [253, 275],
  [255, 259],
  [255, 263],
  [255, 265],
  [255, 271],
  [255, 273],
  [255, 275],
  [257, 259],
  [257, 263],
  [257, 265],
  [257, 271],
  [257, 273],
  [257, 275],
  [259, 263],
  [259, 265],
  [259, 271],
  [259, 273]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [259, 275],
  [261, 263],
  [261, 271],
  [261, 273],
  [261, 275],
  [263, 265],
  [263, 269],
  [263, 273],
  [265, 269],
  [265, 271],
  [265, 273],
  [265, 275],
  [269, 271],
  [269, 273],
  [269, 275],
  [271, 273],
  [273, 275],
  [369, 375],
  [369, 379],
  [369, 383]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [369, 393],
  [369, 395],
  [369, 399],
  [369, 409],
  [371, 375],
  [371, 379],
  [371, 383],
  [371, 395],
  [371, 399],
  [371, 403],
  [371, 405],
  [371, 409],
  [371, 411],
  [371, 413],
  [375, 383],
  [375, 397],
  [375, 405],
  [375, 409],
  [375, 411],
  [375, 413]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [379, 383],
  [379, 393],
  [379, 395],
  [379, 397],
  [379, 405],
  [379, 409],
  [379, 411],
  [379, 413],
  [383, 391],
  [383, 393],
  [383, 395],
  [383, 397],
  [383, 399],
  [383, 401],
  [383, 405],
  [383, 409],
  [383, 411],
  [383, 413],
  [391, 393],
  [391, 395]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [391, 405],
  [393, 397],
  [393, 399],
  [393, 409],
  [393, 411],
  [393, 413],
  [395, 397],
  [395, 399],
  [395, 405],
  [395, 409],
  [395, 411],
  [395, 413],
  [397, 399],
  [397, 405],
  [397, 409],
  [399, 405],
  [399, 409],
  [399, 411],
  [399, 413],
  [401, 405]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [405, 409],
  [405, 411],
  [405, 413],
  [409, 411],
  [409, 413],
  [415, 417],
  [415, 427],
  [415, 431],
  [415, 437],
  [415, 439],
  [415, 441],
  [415, 443],
  [415, 447],
  [415, 449],
  [415, 453],
  [415, 455],
  [415, 457],
  [417, 419],
  [417, 423],
  [417, 427]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [417, 431],
  [417, 441],
  [417, 449],
  [417, 453],
  [417, 455],
  [417, 457],
  [419, 437],
  [419, 439],
  [419, 443],
  [419, 447],
  [419, 457],
  [423, 437],
  [423, 439],
  [423, 443],
  [423, 447],
  [423, 457],
  [427, 437],
  [427, 439],
  [427, 443],
  [427, 447]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [427, 457],
  [431, 437],
  [431, 439],
  [431, 443],
  [431, 447],
  [431, 449],
  [431, 455],
  [431, 457],
  [437, 439],
  [437, 441],
  [437, 447],
  [437, 449],
  [437, 453],
  [437, 455],
  [437, 457],
  [439, 443],
  [439, 457],
  [441, 443],
  [443, 447],
  [443, 449]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [443, 453],
  [443, 455],
  [443, 457],
  [447, 457],
  [449, 457],
  [453, 457],
  [465, 467],
  [465, 471],
  [465, 475],
  [465, 479],
  [465, 487],
  [465, 491],
  [465, 497],
  [465, 501],
  [465, 505],
  [467, 469],
  [467, 473],
  [467, 477],
  [467, 483],
  [467, 485]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [467, 489],
  [467, 493],
  [467, 499],
  [469, 471],
  [469, 475],
  [469, 479],
  [469, 487],
  [469, 491],
  [469, 497],
  [469, 501],
  [469, 505],
  [471, 473],
  [471, 477],
  [471, 483],
  [471, 485],
  [471, 489],
  [471, 493],
  [471, 499],
  [473, 475],
  [473, 479]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [473, 487],
  [473, 491],
  [473, 497],
  [473, 501],
  [473, 505],
  [475, 477],
  [475, 483],
  [475, 485],
  [475, 489],
  [475, 493],
  [475, 499],
  [477, 479],
  [477, 487],
  [477, 491],
  [477, 497],
  [477, 501],
  [477, 505],
  [479, 483],
  [479, 485],
  [479, 489]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [479, 493],
  [479, 499],
  [483, 485],
  [483, 487],
  [483, 491],
  [483, 497],
  [483, 501],
  [483, 505],
  [485, 489],
  [485, 491],
  [485, 493],
  [485, 497],
  [485, 499],
  [485, 501],
  [485, 505],
  [487, 489],
  [487, 493],
  [487, 499],
  [489, 491],
  [489, 497]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [489, 501],
  [489, 505],
  [491, 493],
  [491, 499],
  [493, 497],
  [493, 501],
  [493, 505],
  [497, 499],
  [499, 501],
  [499, 505],
  [645, 653],
  [645, 655],
  [645, 657],
  [645, 659],
  [645, 661],
  [645, 663],
  [645, 665],
  [645, 669],
  [645, 671],
  [645, 675]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [645, 677],
  [645, 679],
  [645, 681],
  [645, 683],
  [645, 685],
  [645, 687],
  [645, 689],
  [653, 659],
  [653, 663],
  [653, 667],
  [653, 669],
  [653, 681],
  [653, 687],
  [653, 689],
  [655, 659],
  [655, 663],
  [655, 667],
  [655, 669],
  [655, 671],
  [655, 675]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [655, 681],
  [655, 685],
  [655, 687],
  [655, 689],
  [657, 659],
  [657, 663],
  [657, 669],
  [657, 681],
  [657, 689],
  [659, 661],
  [659, 663],
  [659, 667],
  [659, 669],
  [659, 671],
  [659, 675],
  [659, 677],
  [659, 679],
  [659, 681],
  [659, 683],
  [659, 685]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [659, 687],
  [659, 689],
  [661, 663],
  [661, 669],
  [661, 681],
  [661, 689],
  [663, 667],
  [663, 669],
  [663, 671],
  [663, 675],
  [663, 677],
  [663, 679],
  [663, 681],
  [663, 683],
  [663, 685],
  [663, 687],
  [663, 689],
  [667, 669],
  [667, 671],
  [667, 679]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [667, 681],
  [667, 685],
  [667, 687],
  [669, 675],
  [669, 677],
  [669, 679],
  [669, 681],
  [669, 683],
  [669, 685],
  [669, 687],
  [669, 689],
  [671, 675],
  [671, 681],
  [671, 687],
  [671, 689],
  [675, 681],
  [675, 685],
  [675, 687],
  [675, 689],
  [677, 681]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [677, 687],
  [677, 689],
  [679, 681],
  [679, 687],
  [679, 689],
  [681, 683],
  [681, 685],
  [681, 687],
  [681, 689],
  [683, 689],
  [685, 687],
  [685, 689],
  [687, 689],
  [691, 693],
  [691, 703],
  [691, 707],
  [691, 711],
  [691, 713],
  [691, 715],
  [691, 717]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [691, 719],
  [691, 723],
  [691, 725],
  [691, 727],
  [691, 729],
  [691, 731],
  [691, 733],
  [693, 695],
  [693, 705],
  [693, 709],
  [693, 727],
  [693, 735],
  [695, 703],
  [695, 705],
  [695, 707],
  [695, 711],
  [695, 713],
  [695, 719],
  [695, 723],
  [695, 725]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [695, 727],
  [695, 729],
  [695, 731],
  [695, 733],
  [703, 705],
  [703, 709],
  [703, 713],
  [703, 715],
  [703, 719],
  [703, 725],
  [703, 727],
  [703, 731],
  [703, 733],
  [703, 735],
  [705, 707],
  [705, 711],
  [705, 713],
  [705, 715],
  [705, 717],
  [705, 719]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [705, 723],
  [705, 725],
  [705, 727],
  [705, 729],
  [705, 733],
  [705, 735],
  [707, 709],
  [707, 715],
  [707, 717],
  [707, 727],
  [707, 735],
  [709, 711],
  [709, 713],
  [709, 715],
  [709, 717],
  [709, 719],
  [709, 723],
  [709, 725],
  [709, 727],
  [709, 729]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [709, 731],
  [709, 733],
  [711, 727],
  [711, 735],
  [713, 715],
  [713, 717],
  [713, 723],
  [713, 727],
  [713, 729],
  [713, 735],
  [715, 719],
  [715, 725],
  [715, 727],
  [715, 731],
  [715, 733],
  [717, 719],
  [717, 725],
  [717, 727],
  [717, 731],
  [717, 733]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [719, 723],
  [719, 727],
  [719, 729],
  [719, 735],
  [723, 725],
  [723, 727],
  [723, 731],
  [723, 735],
  [725, 727],
  [725, 729],
  [725, 731],
  [725, 733],
  [725, 735],
  [727, 729],
  [727, 731],
  [727, 733],
  [727, 735],
  [729, 731],
  [729, 735],
  [731, 733]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [731, 735],
  [733, 735],
  [829, 833],
  [829, 837],
  [829, 845],
  [829, 851],
  [829, 863],
  [829, 867],
  [829, 869],
  [831, 833],
  [831, 837],
  [833, 835],
  [833, 845],
  [833, 847],
  [833, 849],
  [833, 853],
  [833, 855],
  [833, 859],
  [833, 863],
  [833, 867]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [833, 869],
  [833, 871],
  [833, 873],
  [835, 837],
  [837, 845],
  [837, 847],
  [837, 849],
  [837, 851],
  [837, 853],
  [837, 855],
  [837, 859],
  [837, 863],
  [837, 867],
  [837, 869],
  [837, 871],
  [837, 873],
  [845, 847],
  [845, 853],
  [845, 855],
  [845, 863]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [845, 873],
  [847, 851],
  [847, 863],
  [847, 867],
  [847, 869],
  [849, 863],
  [851, 853],
  [851, 855],
  [851, 863],
  [851, 873],
  [853, 867],
  [853, 869],
  [855, 867],
  [855, 869],
  [861, 863],
  [861, 869],
  [863, 867],
  [863, 869],
  [863, 871],
  [863, 873]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [867, 869],
  [867, 873],
  [869, 871],
  [869, 873],
  [370, 374, 378, 382, 392, 394, 398, 404, 408],
  [466, 470, 474, 478, 484, 486, 490, 496, 500, 504],
  [138, 142, 148, 152, 156, 160, 166, 172, 174, 178, 182],
  [414, 418, 422, 426, 430, 438, 440, 446, 452, 454],
  [230, 234, 238, 244, 248, 252, 258, 262, 264, 270, 272, 274],
  [644, 652, 654, 658, 662, 666, 668, 674, 676, 678, 680, 684, 688],
  [230, 234, 238, 244, 248, 252, 254, 258, 262, 268, 270, 274],
  [230, 234, 238, 244, 248, 254, 256, 262, 264, 272, 274],
  [690, 694, 704, 708, 714, 716, 722, 726, 730, 732, 734],
  [368, 370, 374, 378, 392, 394, 396, 398, 400, 404, 410, 412, 832, 836, 844, 850, 862, 866, 868],
  [140, 148, 150, 154, 158, 160, 166, 170, 172, 174, 176, 178, 644, 658, 662, 668, 670, 686, 688],
  [138, 142, 148, 152, 156, 162, 164, 170, 172, 174, 180, 182],
  [690, 694, 702, 704, 708, 714, 716, 722, 724, 726, 728, 730, 734],
  [690, 694, 702, 704, 706, 708, 712, 718, 722, 724, 726, 728, 730, 732, 734],
  [138, 142, 148, 152, 156, 162, 164, 170, 174, 178, 182],
  [644, 652, 654, 658, 662, 668, 670, 674, 678, 680, 684, 688]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [644, 654, 658, 662, 666, 668, 674, 680, 686, 688],
  [414, 416, 418, 422, 426, 430, 436, 438, 442, 446, 448, 452],
  [414, 418, 422, 426, 430, 436, 442, 448, 452, 456],
  [374, 378, 382, 394, 398, 402, 404, 408, 410, 412, 464, 468, 472, 476, 482, 484, 488, 492, 498],
  [644, 652, 654, 656, 658, 660, 662, 666, 674, 676, 678, 680, 682, 684, 686, 688],
  [368, 370, 374, 378, 382, 392, 394, 396, 398, 404, 410, 412],
  [690, 694, 702, 704, 708, 714, 716, 722, 724, 726, 728, 732, 734],
  [138, 142, 148, 152, 156, 160, 166, 170, 178, 182, 232, 236, 246, 250, 254, 256, 264, 268, 272],
  [828, 832, 836, 844, 846, 848, 850, 860, 866, 868, 870, 872],
  [828, 832, 836, 846, 852, 854, 862, 868, 872],
  [414, 416, 430, 436, 442, 452, 652, 654, 656, 658, 662, 668, 670, 674, 676, 678, 680, 684, 686],
  [370, 382, 394, 396, 410, 412, 644, 652, 654, 656, 660, 666, 668, 674, 676, 678, 680, 682, 684],
  [230, 234, 238, 246, 254, 256, 264, 268, 272, 274, 370, 374, 378, 382, 390, 396, 398, 400, 408],
  [368, 370, 378, 382, 390, 396, 398, 404, 408, 412, 652, 656, 660, 668, 670, 676, 678, 682, 686],
  [644, 662, 668, 670, 674, 686, 688, 692, 702, 704, 706, 710, 712, 718, 722, 724, 726, 728, 730],
  [690, 694, 704, 708, 712, 718, 724, 726, 730, 734],
  [828, 832, 836, 846, 852, 854, 860, 862, 866, 870, 872],
  [368, 370, 382, 392, 394, 396, 404, 408, 410, 412, 652, 654, 656, 660, 666, 674, 676, 678, 682],
  [644, 658, 662, 666, 674, 680, 684, 688, 692, 702, 706, 710, 714, 716, 718, 722, 724, 728, 732],
  [140, 150, 154, 158, 160, 166, 170, 172, 176, 644, 654, 658, 662, 668, 670, 680, 684, 686, 688]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [232, 246, 250, 252, 258, 268, 644, 652, 654, 658, 662, 668, 670, 674, 676, 678, 684, 686, 688],
  [232, 236, 246, 250, 254, 256, 258, 260, 264, 268, 690, 694, 704, 708, 712, 722, 730, 732, 734],
  [466, 470, 474, 478, 482, 488, 490, 496, 500, 504],
  [414, 416, 436, 442, 652, 654, 656, 658, 660, 662, 668, 670, 674, 676, 678, 680, 682, 684, 686],
  [482, 488, 652, 654, 656, 658, 660, 662, 664, 668, 670, 674, 676, 678, 680, 682, 684, 686, 688],
  [416, 426, 430, 436, 442, 452, 456, 644, 652, 654, 658, 662, 668, 670, 674, 676, 678, 680, 684],
  [694, 712, 718, 722, 726, 828, 830, 834, 844, 846, 848, 852, 854, 858, 862, 866, 868, 870, 872],
  [370, 390, 396, 644, 652, 654, 656, 658, 660, 668, 670, 674, 676, 678, 680, 682, 684, 686, 688],
  [457],
  [426, 430, 436, 438, 440, 442, 446, 452, 454, 689],
  [430, 436, 438, 440, 442, 446, 452, 454, 689],
  [436, 438, 440, 442, 446, 452, 454, 689],
  [438, 440, 689, 442, 446, 452, 454],
  [439, 442, 448, 452],
  [442, 446, 448, 452, 454, 689],
  [446, 448, 689, 452, 454],
  [448, 452, 689, 454],
  [452, 454, 689],
  [453, 689],
  [452, 689]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [689],
  [655, 662, 668, 670, 674, 735],
  [413],
  [371, 394, 398, 402, 404, 408, 410, 505],
  [399, 404, 408, 410, 682, 666, 660, 656, 652, 654, 674, 676, 678],
  [405, 410, 682, 666, 660, 656, 652, 644, 654, 668, 674, 676, 678, 680, 684],
  [411, 682, 660, 656, 652, 686, 668, 670, 676, 678],
  [370, 396, 398, 652, 644, 686, 654, 658, 668, 670, 674, 676, 678, 680, 684],
  [465, 484, 504],
  [469, 484, 504],
  [473, 484, 504],
  [477, 484, 504],
  [484, 488, 492, 498, 371, 398, 408, 504, 404, 410],
  [489, 504],
  [370, 408, 652, 644, 686, 654, 658, 668, 670, 674, 676, 678, 680, 684],
  [485, 504],
  [493, 504],
  [499, 504],
  [408, 652, 644, 686, 654, 658, 668, 670, 674, 676, 678, 680, 684],
  [652, 644, 686, 654, 658, 668, 670, 674, 676, 678, 680, 684]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [644, 686, 684, 654, 658, 668, 670, 674, 676, 678, 680],
  [409, 404, 410],
  [393, 378, 382, 396, 370, 398, 404, 682, 660, 656, 652, 686, 668, 670, 676, 678],
  [394, 392, 378, 382, 396, 370, 404, 410, 682, 666, 660, 656, 652, 654, 674, 676, 678],
  [378, 382, 396, 370, 404, 682, 666, 660, 656, 652, 686, 654, 668, 670, 674, 676, 678],
  [382, 396, 370, 404, 682, 666, 660, 656, 652, 686, 654, 668, 670, 674, 676, 678],
  [504, 686, 654, 658, 668, 670, 674, 676, 678, 680, 684],
  [686, 654, 684, 680, 658, 668, 670, 674, 676, 678],
  [654, 658, 684, 680, 678, 668, 670, 674, 676],
  [705, 714, 716, 710, 732, 702, 706, 722, 724, 728, 666, 662, 644, 658, 674, 680, 684],
  [715, 732, 694, 702, 706, 722, 724, 728, 734],
  [717, 732, 694, 702, 706, 722, 724, 728, 734],
  [703, 722, 734],
  [725, 734],
  [715, 732, 694, 722, 728, 734],
  [732, 690, 708, 730, 704, 726, 694, 722, 728, 734],
  [733, 730, 704, 726, 722, 728, 655, 668, 670, 674],
  [691, 730, 704, 726, 722, 728, 655, 668, 670, 674],
  [730, 704, 726, 694, 722, 728, 655, 668, 670, 674],
  [704, 726, 694, 722, 728, 655, 668, 670, 674]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [705, 702, 722, 728, 724, 666, 662, 644, 658, 674, 680, 684],
  [727, 702, 722, 728, 724, 666, 662, 644, 658, 674, 680, 684],
  [722, 728, 655, 658, 668, 670, 674, 680, 684],
  [723, 734],
  [729],
  [733, 730, 704, 726, 734, 686, 662, 644, 668, 670, 722, 674],
  [691, 730, 704, 726, 734, 686, 662, 644, 668, 670, 722, 674],
  [730, 704, 726, 694, 734, 686, 662, 644, 668, 670, 722, 674],
  [704, 726, 694, 734, 686, 662, 644, 668, 670, 722, 674],
  [873, 400, 394, 392, 378, 374, 368, 396, 370, 398, 404, 410],
  [833, 844, 862, 866, 868, 872, 718, 712, 726, 694, 722],
  [844, 850, 862, 866, 868, 400, 394, 392, 378, 374, 368, 396, 370, 718, 712, 726, 694, 398, 404, 410, 722],
  [845, 862, 866, 868, 872],
  [862, 866, 868, 400, 394, 392, 378, 374, 368, 396, 370, 718, 712, 726, 694, 398, 404, 410, 722],
  [866, 868, 400, 394, 392, 378, 374, 368, 396, 370, 718, 712, 726, 694, 398, 404, 410, 722],
  [868, 400, 394, 392, 378, 374, 368, 396, 370, 718, 712, 726, 694, 398, 404, 410, 722],
  [396, 370, 718, 712, 726, 694, 404, 686, 682, 666, 660, 656, 652, 668, 670, 722, 654, 674, 676, 678],
  [370, 718, 712, 726, 694, 404, 686, 682, 666, 660, 656, 652, 668, 670, 722, 654, 674, 676, 678],
  [394, 371, 398, 402, 404, 408, 410],
  [371, 398, 404, 410]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [726, 694, 734, 404, 686, 682, 666, 662, 660, 656, 652, 644, 668, 670, 722, 654, 674, 676, 678],
  [231, 254, 256, 264, 732, 730, 712, 708, 704, 690, 694, 734, 722],
  [235, 254, 256, 264, 732, 730, 712, 708, 704, 690, 694, 734, 722],
  [239, 254, 256, 264, 732, 730, 712, 708, 704, 690, 694, 734, 722],
  [245, 254, 256, 264, 732, 730, 712, 708, 704, 690, 694, 734, 722],
  [255, 264, 270, 272, 274],
  [271, 732, 730, 712, 708, 704, 690, 694, 734, 722],
  [273, 732, 730, 712, 708, 704, 690, 694, 734, 722],
  [265, 274, 270],
  [257, 274, 272, 270],
  [249, 256, 264, 732, 730, 712, 708, 704, 690, 694, 734, 722],
  [247, 230, 258, 234, 238, 244, 248, 264, 272, 270],
  [255, 264, 272, 270],
  [257, 272, 270],
  [263, 264, 732, 730, 712, 708, 704, 690, 694, 734, 722],
  [264, 732, 730, 712, 708, 704, 690, 694, 734, 722],
  [732, 730, 722, 712, 708, 704, 690, 694, 734],
  [694, 734, 678, 404, 686, 682, 666, 662, 660, 656, 652, 644, 668, 670, 722, 654, 674, 676],
  [734, 404, 686, 682, 666, 662, 660, 656, 652, 644, 668, 670, 722, 654, 674, 676, 678],
  [404, 686, 678, 682, 666, 662, 660, 656, 652, 644, 668, 670, 722, 654, 674, 676]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [668, 670, 722, 654, 674, 676, 678, 680, 684],
  [669, 654, 674, 676, 678, 680, 684],
  [723],
  [265],
  [139, 150, 154, 160, 166, 170, 172, 176, 178, 675],
  [151, 160, 166, 170, 178, 182, 250, 236, 232, 246, 268, 254, 272, 256],
  [173, 178, 182, 250, 236, 232, 246, 268, 254, 272, 256],
  [179, 675, 680, 684],
  [141, 138, 166, 160, 170, 254, 232, 236, 250, 246, 268, 272, 256, 178],
  [150, 154, 166, 172, 176, 160, 170, 254, 232, 236, 250, 246, 268, 272, 256, 675],
  [151, 166, 160, 170, 254, 232, 236, 250, 246, 268, 272, 256, 178],
  [166, 172, 176, 160, 170, 254, 232, 236, 250, 246, 268, 272, 256, 675],
  [167, 170, 178],
  [173, 254, 232, 236, 250, 246, 268, 272, 256, 178],
  [160, 170, 254, 232, 236, 250, 246, 268, 272, 256, 675],
  [170, 254, 232, 236, 250, 246, 268, 272, 256, 675],
  [254, 232, 236, 250, 246, 268, 272, 256, 675],
  [255, 272],
  [233, 272, 256],
  [237, 272, 256]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [251, 272, 256],
  [247, 272],
  [246, 254, 675, 232, 236, 250, 272, 256],
  [272, 256, 675],
  [273],
  [255],
  [247],
  [257],
  [675],
  [233],
  [251],
  [663, 684, 680],
  [659, 684, 680],
  [645, 684, 680],
  [669, 684, 680],
  [681, 275, 268],
  [685, 686, 662, 658, 644, 668, 680],
  [663, 680],
  [659, 680],
  [645, 680]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [669, 680],
  [681, 231, 268],
  [239, 681, 268],
  [235, 681, 268],
  [686, 670, 680],
  [670, 680],
  [680],
  [645],
  [653],
  [655],
  [657],
  [661],
  [663],
  [667],
  [669],
  [671],
  [677],
  [679],
  [683],
  [687]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [404],
  [371],
  [375],
  [379],
  [383],
  [391],
  [397],
  [399],
  [401],
  [409],
  [268],
  [231],
  [235],
  [239],
  [245],
  [249],
  [263],
  [275],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 440 then (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 160 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])) else (if i < 180 then rowsAtPart8[i-160]?.getD [] else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])))) else (if i < 320 then (if i < 260 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []) else (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []))) else (if i < 380 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD [])) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []))))) else (if i < 660 then (if i < 540 then (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD []))) else (if i < 600 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD [])) else (if i < 620 then rowsAtPart30[i-600]?.getD [] else (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD [])))) else (if i < 780 then (if i < 720 then (if i < 680 then rowsAtPart33[i-660]?.getD [] else (if i < 700 then rowsAtPart34[i-680]?.getD [] else rowsAtPart35[i-700]?.getD [])) else (if i < 740 then rowsAtPart36[i-720]?.getD [] else (if i < 760 then rowsAtPart37[i-740]?.getD [] else rowsAtPart38[i-760]?.getD []))) else (if i < 840 then (if i < 800 then rowsAtPart39[i-780]?.getD [] else (if i < 820 then rowsAtPart40[i-800]?.getD [] else rowsAtPart41[i-820]?.getD [])) else (if i < 860 then rowsAtPart42[i-840]?.getD [] else (if i < 880 then rowsAtPart43[i-860]?.getD [] else rowsAtPart44[i-880]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 3, 0, 1),
  (1, 3, 0, 5),
  (1, 3, 0, 6),
  (1, 3, 0, 8),
  (1, 3, 0, 10),
  (1, 3, 0, 11),
  (1, 3, 0, 14),
  (1, 3, 0, 16),
  (1, 3, 0, 17),
  (1, 3, 0, 18),
  (1, 3, 0, 19),
  (1, 3, 0, 20),
  (1, 3, 1, 2),
  (1, 3, 1, 5),
  (1, 3, 1, 7),
  (1, 3, 1, 9),
  (1, 3, 1, 22),
  (1, 3, 2, 6),
  (1, 3, 2, 8),
  (1, 3, 2, 10)
]

def keysAtPart1 : Array (Key) := #[
  (1, 3, 2, 11),
  (1, 3, 2, 14),
  (1, 3, 2, 16),
  (1, 3, 2, 17),
  (1, 3, 2, 19),
  (1, 3, 2, 20),
  (1, 3, 5, 6),
  (1, 3, 5, 8),
  (1, 3, 5, 10),
  (1, 3, 5, 11),
  (1, 3, 5, 14),
  (1, 3, 5, 16),
  (1, 3, 5, 17),
  (1, 3, 5, 19),
  (1, 3, 5, 20),
  (1, 3, 6, 7),
  (1, 3, 6, 9),
  (1, 3, 6, 22),
  (1, 3, 7, 8),
  (1, 3, 7, 10)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 7, 11),
  (1, 3, 7, 14),
  (1, 3, 7, 16),
  (1, 3, 7, 17),
  (1, 3, 7, 19),
  (1, 3, 7, 20),
  (1, 3, 8, 9),
  (1, 3, 8, 22),
  (1, 3, 9, 10),
  (1, 3, 9, 11),
  (1, 3, 9, 14),
  (1, 3, 9, 16),
  (1, 3, 9, 17),
  (1, 3, 9, 19),
  (1, 3, 9, 20),
  (1, 3, 10, 22),
  (1, 3, 11, 12),
  (1, 3, 11, 13),
  (1, 3, 11, 16),
  (1, 3, 11, 17)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 11, 18),
  (1, 3, 11, 22),
  (1, 3, 12, 14),
  (1, 3, 12, 20),
  (1, 3, 13, 14),
  (1, 3, 13, 20),
  (1, 3, 14, 16),
  (1, 3, 14, 17),
  (1, 3, 14, 18),
  (1, 3, 14, 22),
  (1, 3, 16, 17),
  (1, 3, 16, 18),
  (1, 3, 16, 20),
  (1, 3, 16, 22),
  (1, 3, 17, 20),
  (1, 3, 17, 22),
  (1, 3, 18, 20),
  (1, 3, 19, 22),
  (1, 3, 20, 21),
  (1, 3, 20, 22)
]

def keysAtPart4 : Array (Key) := #[
  (1, 5, 0, 1),
  (1, 5, 0, 3),
  (1, 5, 0, 8),
  (1, 5, 0, 10),
  (1, 5, 0, 11),
  (1, 5, 0, 12),
  (1, 5, 0, 13),
  (1, 5, 0, 14),
  (1, 5, 0, 15),
  (1, 5, 0, 17),
  (1, 5, 0, 19),
  (1, 5, 0, 21),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 9),
  (1, 5, 1, 12),
  (1, 5, 1, 16),
  (1, 5, 1, 20),
  (1, 5, 1, 21)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 1, 22),
  (1, 5, 2, 3),
  (1, 5, 2, 8),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 2, 14),
  (1, 5, 2, 15),
  (1, 5, 2, 17),
  (1, 5, 2, 19),
  (1, 5, 2, 21),
  (1, 5, 3, 4),
  (1, 5, 3, 7),
  (1, 5, 3, 9),
  (1, 5, 3, 12),
  (1, 5, 3, 16),
  (1, 5, 3, 20),
  (1, 5, 3, 21),
  (1, 5, 3, 22)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 4, 8),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 4, 15),
  (1, 5, 4, 17),
  (1, 5, 4, 19),
  (1, 5, 4, 21),
  (1, 5, 7, 8),
  (1, 5, 7, 10),
  (1, 5, 7, 12),
  (1, 5, 7, 13),
  (1, 5, 7, 14),
  (1, 5, 7, 15),
  (1, 5, 7, 17),
  (1, 5, 7, 19),
  (1, 5, 7, 21),
  (1, 5, 8, 9)
]

def keysAtPart7 : Array (Key) := #[
  (1, 5, 8, 11),
  (1, 5, 8, 14),
  (1, 5, 8, 16),
  (1, 5, 8, 20),
  (1, 5, 8, 21),
  (1, 5, 8, 22),
  (1, 5, 9, 10),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 9, 15),
  (1, 5, 9, 17),
  (1, 5, 9, 19),
  (1, 5, 9, 21),
  (1, 5, 10, 12),
  (1, 5, 10, 16),
  (1, 5, 10, 20),
  (1, 5, 10, 21),
  (1, 5, 10, 22),
  (1, 5, 11, 12)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 11, 13),
  (1, 5, 11, 17),
  (1, 5, 11, 21),
  (1, 5, 11, 22),
  (1, 5, 12, 14),
  (1, 5, 12, 16),
  (1, 5, 12, 17),
  (1, 5, 12, 20),
  (1, 5, 12, 21),
  (1, 5, 12, 22),
  (1, 5, 13, 14),
  (1, 5, 13, 16),
  (1, 5, 13, 17),
  (1, 5, 13, 20),
  (1, 5, 13, 21),
  (1, 5, 13, 22),
  (1, 5, 14, 16),
  (1, 5, 14, 17),
  (1, 5, 14, 20),
  (1, 5, 14, 21)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 14, 22),
  (1, 5, 15, 16),
  (1, 5, 15, 20),
  (1, 5, 15, 21),
  (1, 5, 15, 22),
  (1, 5, 16, 17),
  (1, 5, 16, 19),
  (1, 5, 16, 21),
  (1, 5, 17, 19),
  (1, 5, 17, 20),
  (1, 5, 17, 21),
  (1, 5, 17, 22),
  (1, 5, 19, 20),
  (1, 5, 19, 21),
  (1, 5, 19, 22),
  (1, 5, 20, 21),
  (1, 5, 21, 22),
  (1, 8, 0, 3),
  (1, 8, 0, 5),
  (1, 8, 0, 7)
]

def keysAtPart10 : Array (Key) := #[
  (1, 8, 0, 12),
  (1, 8, 0, 13),
  (1, 8, 0, 15),
  (1, 8, 0, 20),
  (1, 8, 1, 3),
  (1, 8, 1, 5),
  (1, 8, 1, 7),
  (1, 8, 1, 13),
  (1, 8, 1, 15),
  (1, 8, 1, 17),
  (1, 8, 1, 18),
  (1, 8, 1, 20),
  (1, 8, 1, 21),
  (1, 8, 1, 22),
  (1, 8, 3, 7),
  (1, 8, 3, 14),
  (1, 8, 3, 18),
  (1, 8, 3, 20),
  (1, 8, 3, 21),
  (1, 8, 3, 22)
]

def keysAtPart11 : Array (Key) := #[
  (1, 8, 5, 7),
  (1, 8, 5, 12),
  (1, 8, 5, 13),
  (1, 8, 5, 14),
  (1, 8, 5, 18),
  (1, 8, 5, 20),
  (1, 8, 5, 21),
  (1, 8, 5, 22),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 13),
  (1, 8, 7, 14),
  (1, 8, 7, 15),
  (1, 8, 7, 16),
  (1, 8, 7, 18),
  (1, 8, 7, 20),
  (1, 8, 7, 21),
  (1, 8, 7, 22),
  (1, 8, 11, 12),
  (1, 8, 11, 13)
]

def keysAtPart12 : Array (Key) := #[
  (1, 8, 11, 18),
  (1, 8, 12, 14),
  (1, 8, 12, 15),
  (1, 8, 12, 20),
  (1, 8, 12, 21),
  (1, 8, 12, 22),
  (1, 8, 13, 14),
  (1, 8, 13, 15),
  (1, 8, 13, 18),
  (1, 8, 13, 20),
  (1, 8, 13, 21),
  (1, 8, 13, 22),
  (1, 8, 14, 15),
  (1, 8, 14, 18),
  (1, 8, 14, 20),
  (1, 8, 15, 18),
  (1, 8, 15, 20),
  (1, 8, 15, 21),
  (1, 8, 15, 22),
  (1, 8, 16, 18)
]

def keysAtPart13 : Array (Key) := #[
  (1, 8, 18, 20),
  (1, 8, 18, 21),
  (1, 8, 18, 22),
  (1, 8, 20, 21),
  (1, 8, 20, 22),
  (1, 9, 0, 1),
  (1, 9, 0, 6),
  (1, 9, 0, 8),
  (1, 9, 0, 11),
  (1, 9, 0, 12),
  (1, 9, 0, 13),
  (1, 9, 0, 14),
  (1, 9, 0, 16),
  (1, 9, 0, 17),
  (1, 9, 0, 19),
  (1, 9, 0, 20),
  (1, 9, 0, 21),
  (1, 9, 1, 2),
  (1, 9, 1, 4),
  (1, 9, 1, 6)
]

def keysAtPart14 : Array (Key) := #[
  (1, 9, 1, 8),
  (1, 9, 1, 13),
  (1, 9, 1, 17),
  (1, 9, 1, 19),
  (1, 9, 1, 20),
  (1, 9, 1, 21),
  (1, 9, 2, 11),
  (1, 9, 2, 12),
  (1, 9, 2, 14),
  (1, 9, 2, 16),
  (1, 9, 2, 21),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 14),
  (1, 9, 4, 16),
  (1, 9, 4, 21),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 14),
  (1, 9, 6, 16)
]

def keysAtPart15 : Array (Key) := #[
  (1, 9, 6, 21),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 14),
  (1, 9, 8, 16),
  (1, 9, 8, 17),
  (1, 9, 8, 20),
  (1, 9, 8, 21),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 11, 16),
  (1, 9, 11, 17),
  (1, 9, 11, 19),
  (1, 9, 11, 20),
  (1, 9, 11, 21),
  (1, 9, 12, 14),
  (1, 9, 12, 21),
  (1, 9, 13, 14),
  (1, 9, 14, 16),
  (1, 9, 14, 17)
]

def keysAtPart16 : Array (Key) := #[
  (1, 9, 14, 19),
  (1, 9, 14, 20),
  (1, 9, 14, 21),
  (1, 9, 16, 21),
  (1, 9, 17, 21),
  (1, 9, 19, 21),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 2, 13),
  (1, 10, 2, 15),
  (1, 10, 2, 18),
  (1, 10, 2, 20),
  (1, 10, 2, 22),
  (1, 10, 3, 4),
  (1, 10, 3, 6),
  (1, 10, 3, 8),
  (1, 10, 3, 11),
  (1, 10, 3, 12)
]

def keysAtPart17 : Array (Key) := #[
  (1, 10, 3, 14),
  (1, 10, 3, 16),
  (1, 10, 3, 19),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 9),
  (1, 10, 4, 13),
  (1, 10, 4, 15),
  (1, 10, 4, 18),
  (1, 10, 4, 20),
  (1, 10, 4, 22),
  (1, 10, 5, 6),
  (1, 10, 5, 8),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 14),
  (1, 10, 5, 16),
  (1, 10, 5, 19),
  (1, 10, 6, 7),
  (1, 10, 6, 9)
]

def keysAtPart18 : Array (Key) := #[
  (1, 10, 6, 13),
  (1, 10, 6, 15),
  (1, 10, 6, 18),
  (1, 10, 6, 20),
  (1, 10, 6, 22),
  (1, 10, 7, 8),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 14),
  (1, 10, 7, 16),
  (1, 10, 7, 19),
  (1, 10, 8, 9),
  (1, 10, 8, 13),
  (1, 10, 8, 15),
  (1, 10, 8, 18),
  (1, 10, 8, 20),
  (1, 10, 8, 22),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 14)
]

def keysAtPart19 : Array (Key) := #[
  (1, 10, 9, 16),
  (1, 10, 9, 19),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 11, 15),
  (1, 10, 11, 18),
  (1, 10, 11, 20),
  (1, 10, 11, 22),
  (1, 10, 12, 14),
  (1, 10, 12, 15),
  (1, 10, 12, 16),
  (1, 10, 12, 18),
  (1, 10, 12, 19),
  (1, 10, 12, 20),
  (1, 10, 12, 22),
  (1, 10, 13, 14),
  (1, 10, 13, 16),
  (1, 10, 13, 19),
  (1, 10, 14, 15),
  (1, 10, 14, 18)
]

def keysAtPart20 : Array (Key) := #[
  (1, 10, 14, 20),
  (1, 10, 14, 22),
  (1, 10, 15, 16),
  (1, 10, 15, 19),
  (1, 10, 16, 18),
  (1, 10, 16, 20),
  (1, 10, 16, 22),
  (1, 10, 18, 19),
  (1, 10, 19, 20),
  (1, 10, 19, 22),
  (1, 14, 0, 4),
  (1, 14, 0, 5),
  (1, 14, 0, 6),
  (1, 14, 0, 7),
  (1, 14, 0, 8),
  (1, 14, 0, 9),
  (1, 14, 0, 10),
  (1, 14, 0, 12),
  (1, 14, 0, 13),
  (1, 14, 0, 15)
]

def keysAtPart21 : Array (Key) := #[
  (1, 14, 0, 16),
  (1, 14, 0, 17),
  (1, 14, 0, 18),
  (1, 14, 0, 19),
  (1, 14, 0, 20),
  (1, 14, 0, 21),
  (1, 14, 0, 22),
  (1, 14, 4, 7),
  (1, 14, 4, 9),
  (1, 14, 4, 11),
  (1, 14, 4, 12),
  (1, 14, 4, 18),
  (1, 14, 4, 21),
  (1, 14, 4, 22),
  (1, 14, 5, 7),
  (1, 14, 5, 9),
  (1, 14, 5, 11),
  (1, 14, 5, 12),
  (1, 14, 5, 13),
  (1, 14, 5, 15)
]

def keysAtPart22 : Array (Key) := #[
  (1, 14, 5, 18),
  (1, 14, 5, 20),
  (1, 14, 5, 21),
  (1, 14, 5, 22),
  (1, 14, 6, 7),
  (1, 14, 6, 9),
  (1, 14, 6, 12),
  (1, 14, 6, 18),
  (1, 14, 6, 22),
  (1, 14, 7, 8),
  (1, 14, 7, 9),
  (1, 14, 7, 11),
  (1, 14, 7, 12),
  (1, 14, 7, 13),
  (1, 14, 7, 15),
  (1, 14, 7, 16),
  (1, 14, 7, 17),
  (1, 14, 7, 18),
  (1, 14, 7, 19),
  (1, 14, 7, 20)
]

def keysAtPart23 : Array (Key) := #[
  (1, 14, 7, 21),
  (1, 14, 7, 22),
  (1, 14, 8, 9),
  (1, 14, 8, 12),
  (1, 14, 8, 18),
  (1, 14, 8, 22),
  (1, 14, 9, 11),
  (1, 14, 9, 12),
  (1, 14, 9, 13),
  (1, 14, 9, 15),
  (1, 14, 9, 16),
  (1, 14, 9, 17),
  (1, 14, 9, 18),
  (1, 14, 9, 19),
  (1, 14, 9, 20),
  (1, 14, 9, 21),
  (1, 14, 9, 22),
  (1, 14, 11, 12),
  (1, 14, 11, 13),
  (1, 14, 11, 17)
]

def keysAtPart24 : Array (Key) := #[
  (1, 14, 11, 18),
  (1, 14, 11, 20),
  (1, 14, 11, 21),
  (1, 14, 12, 15),
  (1, 14, 12, 16),
  (1, 14, 12, 17),
  (1, 14, 12, 18),
  (1, 14, 12, 19),
  (1, 14, 12, 20),
  (1, 14, 12, 21),
  (1, 14, 12, 22),
  (1, 14, 13, 15),
  (1, 14, 13, 18),
  (1, 14, 13, 21),
  (1, 14, 13, 22),
  (1, 14, 15, 18),
  (1, 14, 15, 20),
  (1, 14, 15, 21),
  (1, 14, 15, 22),
  (1, 14, 16, 18)
]

def keysAtPart25 : Array (Key) := #[
  (1, 14, 16, 21),
  (1, 14, 16, 22),
  (1, 14, 17, 18),
  (1, 14, 17, 21),
  (1, 14, 17, 22),
  (1, 14, 18, 19),
  (1, 14, 18, 20),
  (1, 14, 18, 21),
  (1, 14, 18, 22),
  (1, 14, 19, 22),
  (1, 14, 20, 21),
  (1, 14, 20, 22),
  (1, 14, 21, 22),
  (1, 15, 0, 1),
  (1, 15, 0, 6),
  (1, 15, 0, 8),
  (1, 15, 0, 10),
  (1, 15, 0, 11),
  (1, 15, 0, 12),
  (1, 15, 0, 13)
]

def keysAtPart26 : Array (Key) := #[
  (1, 15, 0, 14),
  (1, 15, 0, 16),
  (1, 15, 0, 17),
  (1, 15, 0, 18),
  (1, 15, 0, 19),
  (1, 15, 0, 20),
  (1, 15, 0, 21),
  (1, 15, 1, 2),
  (1, 15, 1, 7),
  (1, 15, 1, 9),
  (1, 15, 1, 18),
  (1, 15, 1, 22),
  (1, 15, 2, 6),
  (1, 15, 2, 7),
  (1, 15, 2, 8),
  (1, 15, 2, 10),
  (1, 15, 2, 11),
  (1, 15, 2, 14),
  (1, 15, 2, 16),
  (1, 15, 2, 17)
]

def keysAtPart27 : Array (Key) := #[
  (1, 15, 2, 18),
  (1, 15, 2, 19),
  (1, 15, 2, 20),
  (1, 15, 2, 21),
  (1, 15, 6, 7),
  (1, 15, 6, 9),
  (1, 15, 6, 11),
  (1, 15, 6, 12),
  (1, 15, 6, 14),
  (1, 15, 6, 17),
  (1, 15, 6, 18),
  (1, 15, 6, 20),
  (1, 15, 6, 21),
  (1, 15, 6, 22),
  (1, 15, 7, 8),
  (1, 15, 7, 10),
  (1, 15, 7, 11),
  (1, 15, 7, 12),
  (1, 15, 7, 13),
  (1, 15, 7, 14)
]

def keysAtPart28 : Array (Key) := #[
  (1, 15, 7, 16),
  (1, 15, 7, 17),
  (1, 15, 7, 18),
  (1, 15, 7, 19),
  (1, 15, 7, 21),
  (1, 15, 7, 22),
  (1, 15, 8, 9),
  (1, 15, 8, 12),
  (1, 15, 8, 13),
  (1, 15, 8, 18),
  (1, 15, 8, 22),
  (1, 15, 9, 10),
  (1, 15, 9, 11),
  (1, 15, 9, 12),
  (1, 15, 9, 13),
  (1, 15, 9, 14),
  (1, 15, 9, 16),
  (1, 15, 9, 17),
  (1, 15, 9, 18),
  (1, 15, 9, 19)
]

def keysAtPart29 : Array (Key) := #[
  (1, 15, 9, 20),
  (1, 15, 9, 21),
  (1, 15, 10, 18),
  (1, 15, 10, 22),
  (1, 15, 11, 12),
  (1, 15, 11, 13),
  (1, 15, 11, 16),
  (1, 15, 11, 18),
  (1, 15, 11, 19),
  (1, 15, 11, 22),
  (1, 15, 12, 14),
  (1, 15, 12, 17),
  (1, 15, 12, 18),
  (1, 15, 12, 20),
  (1, 15, 12, 21),
  (1, 15, 13, 14),
  (1, 15, 13, 17),
  (1, 15, 13, 18),
  (1, 15, 13, 20),
  (1, 15, 13, 21)
]

def keysAtPart30 : Array (Key) := #[
  (1, 15, 14, 16),
  (1, 15, 14, 18),
  (1, 15, 14, 19),
  (1, 15, 14, 22),
  (1, 15, 16, 17),
  (1, 15, 16, 18),
  (1, 15, 16, 20),
  (1, 15, 16, 22),
  (1, 15, 17, 18),
  (1, 15, 17, 19),
  (1, 15, 17, 20),
  (1, 15, 17, 21),
  (1, 15, 17, 22),
  (1, 15, 18, 19),
  (1, 15, 18, 20),
  (1, 15, 18, 21),
  (1, 15, 18, 22),
  (1, 15, 19, 20),
  (1, 15, 19, 22),
  (1, 15, 20, 21)
]

def keysAtPart31 : Array (Key) := #[
  (1, 15, 20, 22),
  (1, 15, 21, 22),
  (1, 18, 0, 2),
  (1, 18, 0, 4),
  (1, 18, 0, 8),
  (1, 18, 0, 11),
  (1, 18, 0, 17),
  (1, 18, 0, 19),
  (1, 18, 0, 20),
  (1, 18, 1, 2),
  (1, 18, 1, 4),
  (1, 18, 2, 3),
  (1, 18, 2, 8),
  (1, 18, 2, 9),
  (1, 18, 2, 10),
  (1, 18, 2, 12),
  (1, 18, 2, 13),
  (1, 18, 2, 15),
  (1, 18, 2, 17),
  (1, 18, 2, 19)
]

def keysAtPart32 : Array (Key) := #[
  (1, 18, 2, 20),
  (1, 18, 2, 21),
  (1, 18, 2, 22),
  (1, 18, 3, 4),
  (1, 18, 4, 8),
  (1, 18, 4, 9),
  (1, 18, 4, 10),
  (1, 18, 4, 11),
  (1, 18, 4, 12),
  (1, 18, 4, 13),
  (1, 18, 4, 15),
  (1, 18, 4, 17),
  (1, 18, 4, 19),
  (1, 18, 4, 20),
  (1, 18, 4, 21),
  (1, 18, 4, 22),
  (1, 18, 8, 9),
  (1, 18, 8, 12),
  (1, 18, 8, 13),
  (1, 18, 8, 17)
]

def keysAtPart33 : Array (Key) := #[
  (1, 18, 8, 22),
  (1, 18, 9, 11),
  (1, 18, 9, 17),
  (1, 18, 9, 19),
  (1, 18, 9, 20),
  (1, 18, 10, 17),
  (1, 18, 11, 12),
  (1, 18, 11, 13),
  (1, 18, 11, 17),
  (1, 18, 11, 22),
  (1, 18, 12, 19),
  (1, 18, 12, 20),
  (1, 18, 13, 19),
  (1, 18, 13, 20),
  (1, 18, 16, 17),
  (1, 18, 16, 20),
  (1, 18, 17, 19),
  (1, 18, 17, 20),
  (1, 18, 17, 21),
  (1, 18, 17, 22)
]

def keysAtPart34 : Array (Key) := #[
  (1, 18, 19, 20),
  (1, 18, 19, 22),
  (1, 18, 20, 21),
  (1, 18, 20, 22),
  (2, 7031125, 0, 0),
  (2, 2837844, 0, 0),
  (2, 5687989, 0, 0),
  (2, 2542250, 0, 0),
  (2, 7817941, 0, 0),
  (2, 5741245, 0, 0),
  (2, 6118101, 0, 0),
  (2, 1625386, 0, 0),
  (2, 707914, 0, 0),
  (2, 1706452, 0, 0),
  (2, 2084210, 0, 0),
  (2, 1592650, 0, 0),
  (2, 2149642, 0, 0),
  (2, 8342517, 0, 0),
  (2, 2772298, 0, 0),
  (2, 2706754, 0, 0)
]

def keysAtPart35 : Array (Key) := #[
  (2, 6593197, 0, 0),
  (2, 4939095, 0, 0),
  (2, 6966613, 0, 0),
  (2, 612695, 0, 0),
  (2, 8358909, 0, 0),
  (2, 1771860, 0, 0),
  (2, 1101066, 0, 0),
  (2, 5360309, 0, 0),
  (2, 7933909, 0, 0),
  (2, 3001642, 0, 0),
  (2, 4738307, 0, 0),
  (2, 2070909, 0, 0),
  (2, 1167018, 0, 0),
  (2, 5557923, 0, 0),
  (2, 2051570, 0, 0),
  (2, 5655221, 0, 0),
  (2, 1363242, 0, 0),
  (2, 756092, 0, 0),
  (2, 5540493, 0, 0),
  (2, 773458, 0, 0)
]

def keysAtPart36 : Array (Key) := #[
  (2, 806210, 0, 0),
  (2, 7408309, 0, 0),
  (2, 5556907, 0, 0),
  (2, 4213763, 0, 0),
  (2, 18435, 0, 0),
  (2, 6835522, 0, 0),
  (2, 346164, 0, 0),
  (2, 19970, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 360 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 260 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))) else (if i < 300 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)))))) else (if i < 540 then (if i < 440 then (if i < 400 then (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))) else (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0))))) else (if i < 640 then (if i < 580 then (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0)) else (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else keysAtPart31[i-620]?.getD (3,0,0,0)))) else (if i < 680 then (if i < 660 then keysAtPart32[i-640]?.getD (3,0,0,0) else keysAtPart33[i-660]?.getD (3,0,0,0)) else (if i < 700 then keysAtPart34[i-680]?.getD (3,0,0,0) else (if i < 720 then keysAtPart35[i-700]?.getD (3,0,0,0) else keysAtPart36[i-720]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(276, 415), (285, 417), (290, 419), (295, 423), (300, 427), (307, 431), (314, 437), (316, 439), (322, 443), (323, 447), (324, 449), (325, 453), (701, 0)],
  [(728, 457), (426, 645), (433, 653), (443, 655), (461, 659), (476, 663), (490, 669), (494, 671), (498, 675), (501, 677), (504, 679), (508, 681), (511, 685), (725, 416), (265, 415), (277, 419), (278, 423), (687, 0)],
  [(433, 653), (443, 655), (448, 657), (461, 659), (476, 663), (490, 669), (494, 671), (498, 675), (501, 677), (504, 679), (508, 681), (511, 685), (512, 687), (729, 426), (266, 415), (279, 417), (710, 0)],
  [(433, 653), (443, 655), (448, 657), (461, 659), (465, 661), (476, 663), (490, 669), (494, 671), (498, 675), (501, 677), (504, 679), (508, 681), (509, 683), (511, 685), (512, 687), (730, 430), (267, 415), (280, 417), (723, 0)],
  [(731, 436), (268, 415), (286, 419), (291, 423), (296, 427), (301, 431), (687, 0)],
  [(728, 457), (269, 415), (287, 419), (292, 423), (297, 427), (302, 431), (308, 437), (702, 0)],
  [(733, 439), (433, 653), (443, 655), (448, 657), (461, 659), (465, 661), (476, 663), (490, 669), (494, 671), (498, 675), (501, 677), (504, 679), (508, 681), (509, 683), (511, 685), (512, 687), (732, 440), (270, 415), (281, 417), (309, 437), (723, 0)],
  [(734, 442), (271, 415), (288, 419), (293, 423), (298, 427), (303, 431), (315, 439), (317, 441), (687, 0)],
  [(728, 457), (735, 446), (272, 415), (289, 419), (294, 423), (299, 427), (304, 431), (310, 437), (318, 443), (702, 0)],
  [(433, 653), (443, 655), (448, 657), (461, 659), (476, 663), (490, 669), (494, 671), (498, 675), (501, 677), (504, 679), (508, 681), (511, 685), (512, 687), (736, 448), (273, 415), (282, 417), (305, 431), (311, 437), (319, 443), (710, 0)],
  [(274, 415), (283, 417), (312, 437), (320, 443), (433, 653), (443, 655), (448, 657), (461, 659), (465, 661), (476, 663), (490, 669), (494, 671), (498, 675), (501, 677), (504, 679), (508, 681), (509, 683), (511, 685), (512, 687), (723, 0)],
  [(433, 653), (443, 655), (448, 657), (461, 659), (476, 663), (490, 669), (494, 671), (498, 675), (501, 677), (504, 679), (508, 681), (511, 685), (512, 687), (737, 454), (275, 415), (284, 417), (306, 431), (313, 437), (321, 443), (710, 0)],
  [(738, 453), (739, 0)],
  [(740, 689), (411, 645), (442, 687), (531, 693), (553, 703), (565, 705), (570, 707), (583, 711), (589, 713), (603, 719), (607, 723), (612, 725), (616, 727), (618, 729), (620, 731), (714, 0)],
  [(213, 371), (219, 375), (227, 379), (237, 383), (245, 393), (251, 395), (258, 399), (262, 405), (264, 409), (684, 0)],
  [(742, 413), (204, 375), (205, 379), (206, 383), (334, 465), (350, 469), (364, 473), (376, 477), (387, 483), (394, 485), (401, 489), (406, 493), (409, 499), (703, 0)],
  [(742, 413), (202, 369), (208, 371), (232, 383), (242, 393), (247, 395), (252, 397), (717, 0)],
  [(742, 413), (210, 371), (234, 383), (248, 395), (253, 397), (711, 0)],
  [(212, 371), (218, 375), (226, 379), (236, 383), (244, 393), (250, 395), (257, 399), (261, 405), (263, 409), (684, 0)],
  [(740, 689), (742, 413), (699, 662), (445, 657), (462, 661), (466, 667), (473, 683), (727, 390), (746, 411), (228, 383), (239, 395), (711, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(326, 467), (327, 471), (328, 475), (329, 479), (330, 487), (331, 491), (332, 497), (333, 501), (685, 0)],
  [(335, 467), (343, 471), (344, 475), (345, 479), (346, 487), (347, 491), (348, 497), (349, 501), (685, 0)],
  [(336, 467), (351, 471), (358, 475), (359, 479), (360, 487), (361, 491), (362, 497), (363, 501), (685, 0)],
  [(337, 467), (352, 471), (365, 475), (371, 479), (372, 487), (373, 491), (374, 497), (375, 501), (685, 0)],
  [(742, 413), (204, 375), (205, 379), (206, 383), (207, 395), (209, 403), (748, 465), (749, 469), (750, 473), (751, 477), (703, 482), (338, 467), (353, 471), (366, 475), (377, 479), (383, 487), (384, 491), (385, 497), (386, 501), (685, 0)],
  [(340, 467), (355, 471), (368, 475), (379, 479), (388, 485), (395, 487), (398, 491), (399, 497), (400, 501), (685, 0)],
  [(740, 689), (699, 662), (445, 657), (462, 661), (466, 667), (473, 683), (746, 411), (745, 405), (744, 399), (747, 396), (215, 375), (223, 379), (231, 383), (241, 393), (246, 395), (684, 0)],
  [(339, 467), (354, 471), (367, 475), (378, 479), (382, 483), (388, 489), (389, 491), (391, 497), (393, 501), (722, 0)],
  [(341, 467), (356, 471), (369, 475), (380, 479), (390, 485), (396, 487), (402, 491), (404, 497), (405, 501), (685, 0)],
  [(342, 467), (357, 471), (370, 475), (381, 479), (392, 485), (397, 487), (403, 491), (407, 497), (408, 501), (685, 0)],
  [(754, 370), (207, 395), (208, 399), (209, 403), (210, 405), (212, 411), (743, 505), (753, 489), (755, 485), (756, 493), (757, 499), (752, 0)],
  [(758, 408), (211, 371), (254, 397), (256, 399), (747, 0)],
  [(740, 689), (759, 652), (428, 663), (429, 667), (700, 0)],
  [(742, 413), (203, 369), (211, 371), (217, 375), (225, 379), (235, 383), (243, 393), (249, 395), (254, 397), (256, 399), (705, 0)],
  [(742, 413), (200, 369), (238, 391), (243, 409), (713, 0)],
  [(742, 413), (761, 409), (717, 368), (744, 399), (197, 375), (684, 0)],
  [(742, 413), (746, 411), (761, 409), (744, 399), (762, 393), (763, 394), (201, 369), (239, 391), (713, 0)],
  [(742, 413), (746, 411), (764, 378), (761, 409), (198, 369), (221, 393), (222, 395), (717, 0)],
  [(740, 689), (753, 489), (755, 485), (760, 644), (410, 653), (412, 657), (414, 661), (415, 663), (416, 665), (423, 683), (724, 482), (338, 467), (353, 471), (366, 475), (377, 479), (383, 487), (384, 491), (385, 497), (386, 501), (685, 0)],
  [(740, 689), (760, 644), (766, 504), (410, 653), (412, 657), (414, 661), (415, 663), (416, 665), (423, 683), (387, 483), (401, 489), (724, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(740, 689), (767, 686), (425, 645), (432, 653), (475, 663), (699, 0)],
  [(740, 689), (528, 693), (559, 719), (718, 0)],
  [(518, 691), (557, 705), (573, 709), (584, 713), (590, 719), (592, 727), (593, 731), (697, 0)],
  [(519, 691), (558, 705), (574, 709), (585, 713), (595, 719), (597, 727), (598, 731), (697, 0)],
  [(514, 691), (532, 695), (544, 705), (545, 709), (546, 713), (548, 719), (549, 725), (550, 727), (551, 731), (715, 0)],
  [(522, 691), (539, 695), (561, 705), (577, 709), (591, 715), (596, 717), (604, 723), (608, 727), (610, 731), (611, 733), (692, 0)],
  [(547, 703), (567, 707), (591, 725), (770, 0)],
  [(772, 703), (773, 725), (774, 715), (692, 716), (568, 707), (771, 0)],
  [(526, 691), (543, 695), (552, 703), (581, 709), (594, 715), (599, 717), (611, 725), (621, 735), (696, 0)],
  [(740, 689), (513, 693), (514, 703), (515, 707), (516, 711), (517, 713), (520, 719), (522, 725), (411, 645), (435, 663), (442, 687), (714, 0)],
  [(740, 689), (411, 645), (435, 663), (442, 687), (776, 733), (777, 691), (741, 735), (772, 703), (773, 725), (775, 708), (529, 693), (566, 707), (571, 711), (572, 713), (575, 719), (714, 0)],
  [(435, 663), (778, 730), (741, 735), (525, 691), (551, 703), (580, 709), (593, 715), (598, 717), (610, 725), (619, 733), (706, 0)],
  [(554, 707), (555, 711), (557, 715), (558, 717), (564, 733), (769, 0)],
  [(740, 689), (530, 693), (569, 707), (582, 711), (592, 715), (597, 717), (601, 719), (615, 733), (718, 0)],
  [(740, 689), (411, 645), (435, 663), (436, 667), (442, 687), (741, 735), (772, 703), (773, 725), (780, 705), (781, 727), (779, 694), (527, 693), (534, 707), (535, 711), (536, 713), (537, 719), (542, 731), (714, 0)],
  [(521, 691), (538, 695), (560, 705), (576, 709), (586, 713), (600, 719), (604, 725), (605, 727), (606, 731), (715, 0)],
  [(524, 691), (541, 695), (563, 705), (579, 709), (588, 713), (602, 719), (609, 725), (613, 727), (617, 731), (618, 735), (715, 0)],
  [(784, 729), (526, 691), (543, 695), (552, 703), (581, 709), (594, 715), (599, 717), (611, 725), (696, 0)],
  [(740, 689), (784, 729), (513, 693), (514, 703), (515, 707), (516, 711), (517, 713), (520, 719), (522, 725), (714, 0)],
  [(740, 689), (784, 729), (773, 725), (772, 703), (785, 733), (786, 691), (775, 708), (529, 693), (566, 707), (571, 711), (572, 713), (575, 719), (714, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(784, 729), (773, 725), (772, 703), (787, 730), (525, 691), (580, 709), (593, 715), (598, 717), (619, 733), (706, 0)],
  [(742, 413), (642, 833), (655, 837), (660, 845), (669, 851), (679, 863), (681, 867), (683, 869), (693, 0)],
  [(622, 829), (629, 831), (631, 835), (633, 847), (634, 849), (635, 853), (636, 855), (637, 859), (641, 871), (726, 0)],
  [(742, 413), (789, 873), (790, 833), (693, 836), (623, 829), (630, 831), (643, 835), (645, 847), (646, 849), (648, 853), (649, 855), (650, 859), (654, 871), (726, 0)],
  [(624, 829), (632, 833), (644, 837), (656, 847), (657, 853), (658, 855), (709, 0)],
  [(789, 873), (792, 845), (790, 833), (791, 850), (625, 829), (647, 837), (661, 847), (666, 853), (667, 855), (709, 0)],
  [(789, 873), (793, 862), (626, 829), (638, 833), (651, 837), (659, 845), (662, 847), (665, 849), (668, 851), (674, 861), (678, 871), (708, 0)],
  [(789, 873), (794, 866), (627, 829), (639, 833), (652, 837), (663, 847), (670, 853), (672, 855), (676, 863), (709, 0)],
  [(746, 411), (765, 382), (199, 369), (214, 375), (220, 379), (229, 393), (230, 395), (232, 399), (233, 401), (789, 873), (795, 868), (628, 829), (640, 833), (653, 837), (664, 847), (671, 853), (673, 855), (675, 861), (677, 863), (680, 867), (682, 871), (716, 0)],
  [(746, 411), (796, 396), (761, 409), (215, 375), (223, 379), (231, 383), (241, 393), (246, 395), (252, 399), (684, 0)],
  [(743, 505), (753, 489), (755, 485), (756, 493), (757, 499), (752, 0)],
  [(207, 395), (209, 403), (211, 409), (798, 0)],
  [(788, 704), (746, 411), (556, 713), (559, 719), (761, 409), (797, 370), (744, 399), (799, 0)],
  [(80, 233), (81, 237), (82, 247), (83, 251), (87, 259), (88, 261), (90, 269), (721, 0)],
  [(92, 233), (101, 237), (102, 247), (103, 251), (107, 259), (108, 261), (110, 269), (721, 0)],
  [(93, 233), (112, 237), (120, 247), (121, 251), (125, 259), (126, 261), (128, 269), (721, 0)],
  [(94, 233), (113, 237), (130, 247), (131, 251), (134, 259), (135, 261), (137, 269), (721, 0)],
  [(85, 231), (105, 235), (123, 239), (132, 245), (147, 249), (159, 253), (164, 259), (165, 263), (688, 0)],
  [(98, 233), (117, 237), (143, 247), (156, 251), (167, 255), (173, 257), (178, 259), (182, 261), (189, 265), (192, 269), (721, 0)],
  [(99, 233), (118, 237), (144, 247), (157, 251), (168, 255), (174, 257), (179, 259), (183, 261), (190, 265), (193, 269), (721, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(89, 231), (109, 235), (127, 239), (136, 245), (151, 249), (161, 253), (166, 255), (177, 259), (185, 263), (188, 269), (690, 0)],
  [(86, 231), (106, 235), (124, 239), (133, 245), (148, 249), (160, 253), (170, 259), (171, 263), (172, 265), (688, 0)],
  [(95, 233), (114, 237), (139, 247), (146, 251), (147, 255), (149, 259), (150, 261), (152, 269), (721, 0)],
  [(140, 253), (142, 263), (145, 275), (688, 0)],
  [(169, 275), (805, 0)],
  [(175, 275), (809, 0)],
  [(97, 233), (116, 237), (142, 247), (155, 251), (165, 255), (171, 257), (176, 259), (181, 261), (186, 269), (721, 0)],
  [(806, 271), (807, 273), (814, 263), (812, 255), (813, 257), (801, 231), (802, 235), (803, 239), (804, 245), (810, 249), (691, 274), (100, 233), (119, 237), (145, 247), (158, 251), (180, 259), (184, 261), (194, 269), (721, 0)],
  [(806, 271), (815, 264), (191, 275), (808, 0)],
  [(800, 726), (523, 691), (562, 705), (578, 709), (587, 713), (614, 731), (615, 733), (816, 0)],
  [(740, 689), (784, 729), (773, 725), (772, 703), (817, 694), (527, 693), (533, 705), (534, 707), (535, 711), (536, 713), (537, 719), (540, 727), (542, 731), (714, 0)],
  [(740, 689), (784, 729), (818, 734), (531, 693), (553, 703), (565, 705), (570, 707), (583, 711), (589, 713), (603, 719), (612, 725), (616, 727), (620, 731), (714, 0)],
  [(768, 658), (413, 645), (427, 653), (444, 657), (449, 661), (450, 663), (451, 667), (458, 683), (460, 687), (746, 411), (819, 404), (745, 0)],
  [(740, 689), (417, 645), (430, 653), (446, 657), (452, 659), (463, 661), (467, 663), (477, 667), (487, 683), (489, 687), (704, 0)],
  [(607, 735), (783, 0)],
  [(89, 231), (109, 235), (127, 239), (136, 245), (151, 249), (161, 253), (166, 255), (177, 259), (185, 263), (188, 269), (189, 271), (191, 275), (690, 0)],
  [(740, 689), (0, 141), (1, 149), (4, 159), (9, 175), (419, 645), (454, 659), (469, 663), (483, 669), (491, 671), (497, 687), (694, 0)],
  [(823, 265), (2, 139), (17, 143), (26, 149), (35, 153), (36, 157), (707, 0)],
  [(823, 265), (8, 139), (23, 143), (32, 149), (43, 153), (52, 157), (59, 161), (67, 167), (70, 171), (707, 0)],
  [(11, 139), (25, 143), (34, 149), (45, 153), (54, 157), (63, 163), (65, 165), (72, 171), (74, 173), (76, 175), (78, 181), (79, 183), (695, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(823, 265), (12, 143), (13, 149), (14, 153), (15, 157), (16, 183), (707, 0)],
  [(740, 689), (823, 265), (419, 645), (439, 655), (454, 659), (469, 663), (483, 669), (491, 671), (495, 681), (496, 685), (497, 687), (827, 179), (824, 139), (828, 141), (719, 158), (19, 143), (28, 149), (39, 153), (48, 157), (55, 183), (707, 0)],
  [(37, 183), (825, 0)],
  [(823, 265), (495, 681), (496, 685), (827, 179), (830, 151), (829, 154), (3, 139), (18, 143), (27, 149), (38, 153), (46, 157), (47, 183), (707, 0)],
  [(6, 139), (21, 143), (30, 149), (41, 153), (50, 157), (62, 163), (64, 165), (68, 175), (69, 183), (698, 0)],
  [(75, 183), (826, 0)],
  [(823, 265), (495, 681), (496, 685), (827, 179), (832, 167), (833, 173), (831, 176), (10, 139), (24, 143), (33, 149), (44, 153), (53, 157), (77, 183), (707, 0)],
  [(495, 681), (496, 685), (834, 160), (827, 179), (5, 139), (20, 143), (29, 149), (40, 153), (49, 157), (56, 163), (57, 165), (60, 175), (61, 183), (698, 0)],
  [(495, 681), (496, 685), (835, 170), (827, 179), (7, 139), (22, 143), (31, 149), (42, 153), (51, 157), (58, 161), (66, 167), (70, 173), (71, 175), (73, 183), (686, 0)],
  [(823, 265), (167, 271), (812, 0)],
  [(823, 265), (80, 231), (92, 235), (93, 239), (94, 245), (95, 249), (96, 255), (97, 263), (100, 275), (691, 0)],
  [(823, 265), (81, 231), (101, 235), (112, 239), (113, 245), (114, 249), (115, 255), (116, 263), (119, 275), (691, 0)],
  [(823, 265), (83, 231), (103, 235), (121, 239), (131, 245), (146, 249), (154, 255), (155, 263), (158, 275), (691, 0)],
  [(823, 265), (82, 231), (102, 235), (120, 239), (130, 245), (139, 249), (141, 259), (143, 271), (811, 0)],
  [(823, 265), (836, 268), (90, 231), (110, 235), (128, 239), (137, 245), (152, 249), (186, 263), (194, 275), (691, 0)],
  [(837, 255), (841, 247), (838, 233), (839, 237), (840, 251), (842, 0)],
  [(91, 231), (111, 235), (129, 239), (138, 245), (153, 249), (162, 253), (168, 255), (179, 259), (187, 263), (193, 269), (195, 271), (196, 275), (690, 0)],
  [(844, 273), (837, 0)],
  [(844, 273), (841, 0)],
  [(844, 273), (173, 271), (813, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(844, 273), (847, 257), (843, 0)],
  [(844, 273), (847, 257), (838, 0)],
  [(844, 273), (847, 257), (840, 0)],
  [(848, 675), (435, 655), (450, 659), (467, 669), (468, 671), (470, 677), (471, 679), (768, 0)],
  [(822, 723), (848, 675), (434, 655), (452, 669), (453, 671), (455, 677), (456, 679), (820, 0)],
  [(848, 675), (411, 655), (413, 659), (417, 669), (418, 671), (420, 677), (421, 679), (768, 0)],
  [(848, 675), (437, 655), (484, 677), (485, 679), (821, 0)],
  [(740, 689), (846, 247), (848, 675), (849, 233), (850, 251), (422, 645), (431, 653), (440, 655), (457, 659), (472, 663), (486, 669), (492, 671), (499, 677), (502, 679), (506, 685), (507, 687), (163, 253), (180, 259), (720, 0)],
  [(740, 689), (848, 675), (441, 655), (481, 667), (700, 0)],
  [(474, 685), (851, 0)],
  [(459, 685), (852, 0)],
  [(424, 685), (853, 0)],
  [(488, 685), (854, 0)],
  [(740, 689), (846, 247), (848, 675), (849, 233), (850, 251), (422, 645), (431, 653), (440, 655), (457, 659), (472, 663), (486, 669), (492, 671), (499, 677), (502, 679), (506, 685), (507, 687), (84, 253), (87, 259), (720, 0)],
  [(740, 689), (846, 247), (848, 675), (849, 233), (850, 251), (122, 253), (125, 259), (422, 645), (431, 653), (440, 655), (457, 659), (472, 663), (486, 669), (492, 671), (499, 677), (502, 679), (506, 685), (507, 687), (720, 0)],
  [(740, 689), (846, 247), (848, 675), (849, 233), (850, 251), (104, 253), (107, 259), (422, 645), (431, 653), (440, 655), (457, 659), (472, 663), (486, 669), (492, 671), (499, 677), (502, 679), (506, 685), (507, 687), (720, 0)],
  [(740, 689), (784, 729), (822, 723), (848, 675), (857, 663), (858, 659), (859, 645), (860, 669), (856, 685), (782, 655), (700, 666), (429, 653), (479, 679), (699, 0)],
  [(740, 689), (848, 675), (857, 663), (858, 659), (859, 645), (860, 669), (864, 686), (432, 653), (442, 655), (482, 667), (500, 677), (503, 679), (510, 685), (689, 0)],
  [(740, 689), (848, 675), (857, 663), (858, 659), (859, 645), (860, 669), (865, 670), (438, 655), (478, 667), (493, 687), (700, 0)],
  [(866, 680), (422, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(866, 680), (431, 0)],
  [(866, 680), (440, 0)],
  [(866, 680), (447, 0)],
  [(866, 680), (464, 0)],
  [(866, 680), (472, 0)],
  [(866, 680), (480, 0)],
  [(866, 680), (486, 0)],
  [(866, 680), (492, 0)],
  [(866, 680), (499, 0)],
  [(866, 680), (502, 0)],
  [(866, 680), (505, 0)],
  [(866, 680), (507, 0)],
  [(822, 723), (848, 675), (867, 645), (868, 653), (869, 655), (870, 657), (871, 661), (872, 663), (873, 667), (874, 669), (875, 671), (876, 677), (877, 679), (878, 683), (879, 687), (819, 0)],
  [(880, 404), (210, 0)],
  [(880, 404), (216, 0)],
  [(880, 404), (224, 0)],
  [(880, 404), (234, 0)],
  [(880, 404), (240, 0)],
  [(880, 404), (253, 0)],
  [(880, 404), (255, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(880, 404), (259, 0)],
  [(880, 404), (260, 0)],
  [(823, 265), (844, 273), (845, 255), (846, 247), (847, 257), (866, 680), (881, 371), (882, 375), (883, 379), (884, 383), (885, 391), (886, 397), (887, 399), (888, 401), (889, 409), (855, 275), (861, 231), (862, 239), (863, 235), (712, 0)],
  [(890, 268), (90, 0)],
  [(890, 268), (110, 0)],
  [(890, 268), (128, 0)],
  [(890, 268), (137, 0)],
  [(890, 268), (152, 0)],
  [(890, 268), (186, 0)],
  [(890, 268), (194, 0)],
  [(823, 265), (844, 273), (845, 255), (847, 257), (891, 231), (892, 235), (893, 239), (894, 245), (895, 249), (896, 263), (897, 275), (691, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 808 then (if i < 768 then (if i < 748 then hintsAtPart0[i-728]?.getD [] else hintsAtPart1[i-748]?.getD []) else (if i < 788 then hintsAtPart2[i-768]?.getD [] else hintsAtPart3[i-788]?.getD [])) else (if i < 848 then (if i < 828 then hintsAtPart4[i-808]?.getD [] else hintsAtPart5[i-828]?.getD []) else (if i < 868 then hintsAtPart6[i-848]?.getD [] else (if i < 888 then hintsAtPart7[i-868]?.getD [] else hintsAtPart8[i-888]?.getD []))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (728+i)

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
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk608 : (List.range' 608 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk624 : (List.range' 624 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk640 : (List.range' 640 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk656 : (List.range' 656 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk672 : (List.range' 672 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk688 : (List.range' 688 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk704 : (List.range' 704 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk720 : (List.range' 720 8).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 728) : testSeed i = true := by
  have partition : List.range 728 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 8) := by decide +kernel
  have all : (List.range 728).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720]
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
theorem allRupChunk120 : (List.range' 120 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk132 : (List.range' 132 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk144 : (List.range' 144 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk156 : (List.range' 156 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk168 : (List.range' 168 3).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 171) : testRup i = true := by
  have partition : List.range 171 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 3) := by decide +kernel
  have all : (List.range 171).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 728 898 allSeeds
  · intro j lo hi
    have check := allRup (j-728) (by omega)
    have e : 728+(j-728) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30693_aux

theorem PEqualNP.Outside.L_lib_30693 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [16, 17], [6, 18], [7, 19], [20, 21], [9, 10], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6, 17], [5, 6], [6, 7], [7, 8], [8, 9, 21], [8, 9], [0, 10]]
    ∀ M : List (List ℕ), M.length = 23 →
      (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 13 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30693_aux.verified M hM
