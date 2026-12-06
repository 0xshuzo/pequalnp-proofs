import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29902_aux
def base : List (List ℕ) := [[2, 9], [2, 3], [3, 10], [4, 5], [5, 12], [7, 13], [0, 8], [6, 8], [0, 14], [1, 2], [3, 11], [3, 4], [5, 7], [7, 8], [0, 2]]
def n : ℕ := 15
def s : ℕ := 1
def t : ℕ := 6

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
  [61, 69],
  [61, 71],
  [61, 73],
  [61, 75],
  [61, 77],
  [61, 83],
  [61, 85],
  [61, 87],
  [61, 89],
  [63, 69],
  [63, 71],
  [63, 73],
  [63, 75],
  [63, 77],
  [63, 83],
  [63, 85],
  [63, 87],
  [63, 89],
  [69, 71],
  [69, 77]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [69, 79],
  [69, 87],
  [69, 89],
  [71, 73],
  [71, 75],
  [71, 79],
  [71, 83],
  [71, 85],
  [73, 79],
  [73, 87],
  [75, 77],
  [75, 79],
  [75, 87],
  [75, 89],
  [77, 79],
  [77, 83],
  [77, 85],
  [79, 85],
  [79, 87],
  [79, 89]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [83, 87],
  [83, 89],
  [85, 87],
  [85, 89],
  [121, 123],
  [121, 125],
  [121, 133],
  [121, 135],
  [121, 137],
  [121, 141],
  [121, 143],
  [121, 147],
  [121, 149],
  [123, 125],
  [123, 133],
  [123, 135],
  [123, 137],
  [123, 147],
  [123, 149],
  [125, 127]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [125, 133],
  [125, 135],
  [125, 139],
  [127, 133],
  [127, 135],
  [127, 137],
  [127, 141],
  [127, 143],
  [127, 147],
  [127, 149],
  [133, 139],
  [133, 147],
  [135, 137],
  [135, 139],
  [135, 147],
  [135, 149],
  [137, 139],
  [139, 141],
  [139, 143],
  [139, 147]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [139, 149],
  [211, 215],
  [211, 219],
  [211, 221],
  [211, 231],
  [211, 233],
  [211, 235],
  [211, 237],
  [211, 239],
  [215, 217],
  [215, 221],
  [215, 229],
  [215, 237],
  [217, 219],
  [217, 231],
  [217, 233],
  [217, 235],
  [217, 239],
  [219, 221],
  [219, 229]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [219, 237],
  [221, 229],
  [221, 231],
  [221, 233],
  [221, 235],
  [221, 239],
  [229, 231],
  [229, 233],
  [229, 235],
  [229, 237],
  [229, 239],
  [231, 237],
  [233, 237],
  [235, 237],
  [237, 239],
  [243, 245],
  [243, 249],
  [243, 253],
  [243, 255],
  [243, 261]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [243, 263],
  [243, 265],
  [245, 247],
  [245, 251],
  [245, 253],
  [245, 259],
  [245, 267],
  [247, 249],
  [247, 253],
  [247, 255],
  [247, 261],
  [247, 263],
  [247, 265],
  [249, 251],
  [249, 253],
  [249, 259],
  [249, 267],
  [251, 253],
  [251, 255],
  [251, 261]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [251, 263],
  [251, 265],
  [253, 255],
  [253, 259],
  [253, 261],
  [253, 263],
  [253, 265],
  [253, 267],
  [255, 259],
  [255, 267],
  [259, 261],
  [259, 263],
  [259, 265],
  [261, 267],
  [263, 267],
  [265, 267],
  [277, 279],
  [277, 281],
  [277, 285],
  [277, 287]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [277, 291],
  [277, 293],
  [277, 295],
  [277, 297],
  [277, 299],
  [279, 281],
  [279, 287],
  [279, 297],
  [279, 299],
  [281, 285],
  [281, 287],
  [281, 291],
  [281, 293],
  [281, 295],
  [281, 297],
  [281, 299],
  [285, 287],
  [285, 297],
  [285, 299],
  [287, 291]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [287, 293],
  [287, 295],
  [287, 297],
  [287, 299],
  [291, 297],
  [291, 299],
  [293, 297],
  [293, 299],
  [295, 297],
  [295, 299],
  [297, 299],
  [301, 303],
  [301, 311],
  [301, 317],
  [301, 327],
  [301, 329],
  [303, 309],
  [303, 311],
  [303, 313],
  [303, 315]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [303, 317],
  [303, 319],
  [303, 325],
  [303, 327],
  [303, 329],
  [309, 311],
  [309, 315],
  [309, 317],
  [309, 325],
  [309, 327],
  [309, 329],
  [311, 313],
  [311, 315],
  [311, 317],
  [311, 319],
  [311, 325],
  [311, 327],
  [311, 329],
  [313, 319],
  [313, 327]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [315, 317],
  [315, 319],
  [315, 327],
  [315, 329],
  [317, 319],
  [317, 325],
  [319, 325],
  [319, 327],
  [319, 329],
  [325, 327],
  [325, 329],
  [331, 333],
  [331, 341],
  [331, 345],
  [331, 347],
  [331, 355],
  [331, 357],
  [331, 359],
  [333, 341],
  [333, 343]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [333, 345],
  [333, 347],
  [333, 349],
  [333, 355],
  [333, 357],
  [341, 343],
  [341, 345],
  [341, 349],
  [341, 355],
  [341, 359],
  [343, 349],
  [343, 357],
  [343, 359],
  [345, 347],
  [345, 349],
  [345, 355],
  [345, 357],
  [345, 359],
  [347, 349],
  [347, 355]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [347, 359],
  [349, 355],
  [349, 357],
  [349, 359],
  [355, 357],
  [355, 359],
  [357, 359],
  [361, 363],
  [361, 367],
  [361, 373],
  [361, 377],
  [361, 381],
  [361, 383],
  [361, 387],
  [361, 389],
  [363, 373],
  [363, 377],
  [363, 379],
  [363, 387],
  [365, 367]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [365, 379],
  [365, 387],
  [367, 373],
  [367, 377],
  [367, 379],
  [367, 381],
  [367, 383],
  [367, 387],
  [367, 389],
  [373, 379],
  [373, 381],
  [373, 383],
  [373, 387],
  [373, 389],
  [377, 379],
  [377, 381],
  [377, 383],
  [377, 387],
  [379, 381],
  [379, 383]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [379, 387],
  [379, 389],
  [381, 387],
  [383, 387],
  [387, 389],
  [391, 399],
  [391, 413],
  [391, 415],
  [393, 395],
  [393, 399],
  [393, 403],
  [393, 411],
  [393, 413],
  [393, 415],
  [393, 419],
  [395, 397],
  [395, 399],
  [395, 401],
  [395, 403],
  [395, 411]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [395, 413],
  [395, 415],
  [395, 419],
  [397, 399],
  [397, 403],
  [397, 411],
  [397, 413],
  [397, 415],
  [397, 419],
  [399, 401],
  [399, 403],
  [399, 409],
  [399, 411],
  [399, 413],
  [399, 415],
  [399, 419],
  [401, 403],
  [401, 411],
  [401, 413],
  [401, 415]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [401, 419],
  [403, 411],
  [403, 413],
  [403, 415],
  [403, 419],
  [409, 413],
  [409, 415],
  [411, 415],
  [411, 419],
  [413, 415],
  [413, 419],
  [415, 419],
  [423, 429],
  [423, 433],
  [423, 435],
  [423, 441],
  [423, 443],
  [423, 445],
  [427, 429],
  [427, 433]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [427, 435],
  [427, 441],
  [427, 443],
  [427, 445],
  [429, 431],
  [429, 433],
  [429, 435],
  [429, 439],
  [429, 441],
  [429, 443],
  [429, 445],
  [429, 447],
  [431, 433],
  [431, 435],
  [431, 441],
  [431, 443],
  [431, 445],
  [433, 435],
  [433, 439],
  [433, 441]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [433, 443],
  [433, 445],
  [433, 447],
  [435, 439],
  [435, 441],
  [435, 443],
  [435, 445],
  [435, 447],
  [439, 441],
  [439, 443],
  [439, 445],
  [441, 443],
  [441, 445],
  [441, 447],
  [443, 445],
  [443, 447],
  [445, 447],
  [428, 432, 434, 440, 442, 444],
  [394, 398, 402, 410, 412, 414, 418],
  [244, 248, 252, 254, 260, 262, 264]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [302, 308, 310, 314, 316, 318, 324, 326, 328, 432, 440],
  [332, 340, 344, 346, 348, 354, 356, 358, 432, 440, 442],
  [398, 402, 414, 418, 422, 426, 430, 438, 440, 442, 446],
  [60, 68, 72, 74, 78, 82, 84, 280, 286, 296, 298],
  [68, 70, 72, 74, 76, 82, 84, 86, 88, 422, 438],
  [122, 126, 134, 136, 138, 146, 148, 428, 432, 440, 442],
  [122, 126, 136, 138, 146, 148, 428, 432, 434, 440, 442],
  [120, 126, 132, 134, 138, 278, 286, 290, 292, 296, 298],
  [402, 414, 418, 422, 426, 428, 430, 438, 440, 442, 446],
  [340, 342, 344, 346, 354, 356, 358, 422, 438, 440, 442],
  [214, 230, 232, 238, 330, 332, 340, 344, 348, 354, 356],
  [308, 310, 312, 314, 316, 324, 326, 328, 422, 438, 440],
  [132, 134, 136, 146, 148, 422, 426, 428, 438, 440, 442],
  [214, 220, 230, 232, 236, 238, 330, 332, 344, 348, 354],
  [330, 332, 348, 354, 364, 372, 376, 380, 382, 386, 388],
  [214, 218, 230, 232, 234, 238, 360, 362, 366, 378, 386],
  [238, 422, 426, 428, 430, 434, 438, 440, 442, 444, 446],
  [278, 284, 286, 290, 292, 294, 298, 392, 394, 398, 410, 412, 414, 418],
  [242, 246, 250, 258, 266, 394, 398, 402, 410, 412, 414],
  [210, 216, 220, 228, 236, 278, 284, 290, 292, 294, 298]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [276, 280, 286, 296, 298],
  [302, 308, 310, 316, 318, 326, 328, 432, 434, 440, 444],
  [280, 286, 290, 296, 298, 300, 308, 312, 314, 318, 324],
  [120, 122, 126, 138, 146, 394, 398, 402, 410, 412, 418],
  [278, 290, 292, 294, 298, 360, 366, 372, 376, 378, 386],
  [60, 62, 68, 78, 82, 124, 132, 134, 136, 146, 148],
  [242, 244, 246, 248, 258, 260, 262, 264, 372, 376, 386],
  [398, 402, 412, 414, 418, 422, 426, 430, 438, 440, 446],
  [242, 244, 246, 248, 250, 258, 260, 262, 264, 266, 402],
  [242, 244, 246, 248, 250, 254, 258, 260, 262, 264, 266],
  [124, 132, 134, 136, 140, 142, 146, 148, 330, 332, 348],
  [210, 214, 228, 230, 232, 238, 332, 340, 344, 354, 356],
  [214, 218, 230, 232, 234, 236, 238, 360, 362, 366, 378],
  [252, 258, 276, 278, 280, 284, 286, 290, 292, 294, 296],
  [60, 62, 70, 78, 82, 86, 394, 398, 402, 414, 418],
  [242, 244, 246, 250, 258, 260, 262, 266, 398, 402, 414],
  [398, 402, 410, 412, 414, 418, 422, 426, 430, 438, 446],
  [60, 62, 68, 74, 78, 82, 84, 214, 220, 236, 238],
  [122, 126, 134, 138, 210, 214, 218, 230, 232, 236, 238],
  [122, 126, 134, 138, 146, 210, 214, 218, 230, 232, 238]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [60, 62, 68, 78, 82, 84, 364, 372, 376, 386, 388],
  [290, 292, 298, 330, 340, 342, 344, 346, 348, 354, 356],
  [276, 278, 286, 290, 292, 294, 296, 298, 360, 372, 378],
  [276, 278, 280, 290, 292, 294, 296, 298, 390, 402, 408],
  [290, 300, 308, 310, 312, 314, 316, 318, 324, 326, 328],
  [332, 340, 346, 356, 358, 432, 434, 438, 440, 442, 444],
  [302, 310, 316, 326, 328, 428, 432, 434, 438, 440, 444],
  [332, 340, 356, 390, 394, 402, 408, 410, 412, 414, 418],
  [62, 70, 76, 86, 88, 428, 432, 434, 438, 442, 444],
  [210, 214, 230, 238, 302, 308, 310, 314, 318, 324, 326],
  [286, 290, 296, 298, 300, 308, 310, 312, 314, 318, 324],
  [214, 230, 236, 238, 300, 302, 308, 310, 314, 318, 324],
  [210, 214, 218, 228, 230, 232, 234, 238, 362, 366, 386],
  [276, 278, 286, 290, 292, 294, 298, 360, 372, 378, 386],
  [210, 228, 276, 278, 280, 284, 290, 292, 294, 296, 298],
  [214, 220, 230, 236, 238, 300, 302, 308, 314, 318, 324],
  [280, 286, 290, 292, 296, 298, 330, 342, 344, 348, 354],
  [276, 280, 284, 286, 298, 362, 364, 366, 376, 388, 392, 394, 396, 400, 418],
  [120, 122, 126, 134, 138, 214, 218, 230, 232, 236, 238],
  [276, 278, 290, 292, 294, 360, 372, 376, 378, 386, 388]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [362, 366, 376, 386, 388, 428, 432, 438, 440, 442, 444],
  [341, 348, 354, 364, 372, 376, 380, 382, 386, 388],
  [357, 364, 372, 376, 380, 382, 386, 388],
  [279],
  [295],
  [291],
  [341, 388, 364, 372, 376, 380, 382, 386],
  [243],
  [254, 250, 248, 246, 258, 260, 262, 264, 244],
  [281, 398, 418, 392, 394, 414, 410, 412],
  [293],
  [246, 258, 250, 248, 260, 262, 264, 244, 402],
  [247],
  [254, 264, 260, 262, 248, 244],
  [286, 298, 398, 412, 394, 410, 418, 414, 392],
  [231, 276, 280, 284, 296, 298],
  [361, 386, 248, 260, 262, 264, 244],
  [379, 386, 248, 260, 262, 264, 244],
  [386, 366, 248, 260, 262, 264, 230, 232, 234, 238, 214, 218, 244],
  [366, 232, 230, 234, 236, 238, 214, 218, 248, 260, 262, 264, 244]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [367, 264, 248, 260, 262, 244],
  [299, 252, 258],
  [229, 386, 260, 262, 264, 248, 244],
  [386, 264, 260, 262, 248, 244],
  [237, 298, 280, 284, 296, 276],
  [211, 264, 260, 262, 248, 244],
  [264, 262, 260, 248, 244],
  [89, 148, 146, 124, 132, 134, 136],
  [83, 444, 442, 438, 428, 432, 434],
  [87, 388, 386, 364, 372, 376],
  [137, 218, 214, 230, 232, 236, 238],
  [332, 348, 440, 354, 432, 442, 372, 364, 376, 380, 382, 386, 388],
  [348, 354, 298, 440, 432, 442, 372, 364, 376, 380, 382, 386, 388],
  [354, 380, 440, 438, 442, 298, 432, 372, 364, 376, 422, 382, 386, 388],
  [355, 134, 136, 132, 142, 146, 148, 124, 140],
  [333, 298],
  [383, 298],
  [381, 298],
  [379, 354, 380, 348, 332, 376, 372, 330, 386, 382],
  [354, 330, 376, 372, 348, 386, 360, 298]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [147, 286, 296, 298],
  [139, 330, 332, 348],
  [238, 232, 138, 218, 230, 214, 146, 137],
  [239, 284, 298],
  [221, 126, 146, 138, 134, 122],
  [215, 284, 298],
  [233, 284, 298],
  [277, 147],
  [378, 276, 360, 376, 372, 386, 298],
  [218, 230, 238, 366, 232, 210, 214, 228, 362, 386, 134, 126, 122, 138],
  [219, 284, 298],
  [228, 210, 298, 284, 366, 362, 386, 134, 126, 122, 138],
  [210, 134, 126, 122, 138, 298, 284, 366, 362, 386],
  [309, 428, 440, 444, 432, 434, 438],
  [329, 236, 238, 214, 230],
  [87, 214, 220, 236, 238],
  [433, 238],
  [63, 438, 422],
  [327, 230, 236, 238, 214, 220],
  [315, 444, 438, 440, 434, 432, 428]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [317, 230, 236, 238, 214, 220],
  [303],
  [439],
  [263, 299],
  [258, 299],
  [299],
  [259],
  [285],
  [221, 344, 340, 354, 356],
  [69, 428, 444, 442, 434],
  [61, 422],
  [423],
  [79, 88, 76, 82, 86, 70, 68],
  [231],
  [367, 286, 276],
  [287, 228, 210],
  [397],
  [401],
  [393],
  [387, 286, 276, 394, 418]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [228, 210, 386, 362, 366],
  [267],
  [260, 244, 262, 414, 398, 402],
  [82, 68, 86, 146, 132, 136, 124, 134, 148],
  [441, 134, 146, 124, 136, 148, 132, 86],
  [445, 146, 136, 122, 148, 138, 126],
  [359, 236],
  [340, 356, 236, 444, 442, 440, 434],
  [221, 362, 386, 366],
  [341, 236, 220],
  [376, 444, 366, 386, 442, 440, 362, 428],
  [235, 362, 386, 366],
  [377],
  [135, 445],
  [146, 136, 445, 138, 148, 442, 440],
  [147, 362, 366, 386],
  [237, 362, 386, 366],
  [443, 220, 236],
  [357, 220, 236],
  [444, 440, 386, 366, 362]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [149, 236],
  [440, 362, 366, 386],
  [139, 86, 441],
  [125, 236],
  [134, 236, 146, 441, 86],
  [89, 236, 220],
  [75, 442, 434, 428, 444],
  [77, 236, 220],
  [362, 366, 386],
  [366, 386],
  [403, 286],
  [447],
  [435, 418, 402, 414, 440, 428, 442],
  [418, 414, 402, 442, 440, 428],
  [414, 398, 402, 442, 440, 428],
  [251],
  [402, 414, 442, 440, 428],
  [235, 287],
  [387, 236, 234],
  [414, 440, 442, 428]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [135, 394, 402, 418, 398, 412, 410],
  [133, 394, 402, 418, 398, 412, 410],
  [419],
  [276, 286, 394],
  [125, 286, 296],
  [126, 138, 134, 132, 146, 386, 286, 296],
  [345, 386],
  [237, 354, 344, 356, 340],
  [354, 386, 134, 146],
  [386, 146, 134, 132, 286, 296],
  [236, 387],
  [138, 126, 134, 146, 286, 296, 132],
  [331, 237],
  [349, 237],
  [286, 134, 132, 394],
  [412, 410, 394, 398, 402],
  [287, 390, 402, 408],
  [134, 286, 394],
  [69, 82, 398, 414, 86, 402, 394],
  [78, 82, 286, 402, 398, 414, 86, 394]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [82, 86, 286, 402, 398, 414, 394],
  [325, 434, 440, 444],
  [327, 296, 286],
  [318, 314, 324, 308, 310, 286, 402, 398, 414, 394],
  [441, 286, 402, 398, 414, 394],
  [442, 414, 440, 402, 398],
  [311, 280, 286, 296],
  [413],
  [440, 414, 402, 398],
  [414, 398, 286],
  [398, 286],
  [341, 286],
  [286],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 300 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 220 then (if i < 180 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD []) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])) else (if i < 260 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []) else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD [])))) else (if i < 460 then (if i < 380 then (if i < 340 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []) else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD [])) else (if i < 420 then (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []) else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []))) else (if i < 540 then (if i < 500 then (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []) else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])) else (if i < 580 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD []) else (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 0, 4),
  (1, 2, 0, 5),
  (1, 2, 0, 6),
  (1, 2, 0, 7),
  (1, 2, 0, 8),
  (1, 2, 0, 11),
  (1, 2, 0, 12),
  (1, 2, 0, 13),
  (1, 2, 0, 14),
  (1, 2, 1, 4),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 4, 5),
  (1, 2, 4, 8)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 4, 9),
  (1, 2, 4, 13),
  (1, 2, 4, 14),
  (1, 2, 5, 6),
  (1, 2, 5, 7),
  (1, 2, 5, 9),
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 6, 9),
  (1, 2, 6, 13),
  (1, 2, 7, 8),
  (1, 2, 7, 9),
  (1, 2, 7, 13),
  (1, 2, 7, 14),
  (1, 2, 8, 9),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 9, 14)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 11, 13),
  (1, 2, 11, 14),
  (1, 2, 12, 13),
  (1, 2, 12, 14),
  (1, 4, 0, 1),
  (1, 4, 0, 2),
  (1, 4, 0, 6),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 10),
  (1, 4, 0, 11),
  (1, 4, 0, 13),
  (1, 4, 0, 14),
  (1, 4, 1, 2),
  (1, 4, 1, 6),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 13),
  (1, 4, 1, 14),
  (1, 4, 2, 3)
]

def keysAtPart3 : Array (Key) := #[
  (1, 4, 2, 6),
  (1, 4, 2, 7),
  (1, 4, 2, 9),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 4, 6, 9),
  (1, 4, 6, 13),
  (1, 4, 7, 8),
  (1, 4, 7, 9),
  (1, 4, 7, 13),
  (1, 4, 7, 14),
  (1, 4, 8, 9),
  (1, 4, 9, 10),
  (1, 4, 9, 11),
  (1, 4, 9, 13)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 9, 14),
  (1, 7, 0, 2),
  (1, 7, 0, 4),
  (1, 7, 0, 5),
  (1, 7, 0, 10),
  (1, 7, 0, 11),
  (1, 7, 0, 12),
  (1, 7, 0, 13),
  (1, 7, 0, 14),
  (1, 7, 2, 3),
  (1, 7, 2, 5),
  (1, 7, 2, 9),
  (1, 7, 2, 13),
  (1, 7, 3, 4),
  (1, 7, 3, 10),
  (1, 7, 3, 11),
  (1, 7, 3, 12),
  (1, 7, 3, 14),
  (1, 7, 4, 5),
  (1, 7, 4, 9)
]

def keysAtPart5 : Array (Key) := #[
  (1, 7, 4, 13),
  (1, 7, 5, 9),
  (1, 7, 5, 10),
  (1, 7, 5, 11),
  (1, 7, 5, 12),
  (1, 7, 5, 14),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 7, 9, 14),
  (1, 7, 10, 13),
  (1, 7, 11, 13),
  (1, 7, 12, 13),
  (1, 7, 13, 14),
  (1, 8, 1, 2),
  (1, 8, 1, 4),
  (1, 8, 1, 6),
  (1, 8, 1, 7),
  (1, 8, 1, 10)
]

def keysAtPart6 : Array (Key) := #[
  (1, 8, 1, 11),
  (1, 8, 1, 12),
  (1, 8, 2, 3),
  (1, 8, 2, 5),
  (1, 8, 2, 6),
  (1, 8, 2, 9),
  (1, 8, 2, 13),
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 7),
  (1, 8, 3, 10),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 4, 5),
  (1, 8, 4, 6),
  (1, 8, 4, 9),
  (1, 8, 4, 13),
  (1, 8, 5, 6),
  (1, 8, 5, 7),
  (1, 8, 5, 10)
]

def keysAtPart7 : Array (Key) := #[
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 6, 7),
  (1, 8, 6, 9),
  (1, 8, 6, 10),
  (1, 8, 6, 11),
  (1, 8, 6, 12),
  (1, 8, 6, 13),
  (1, 8, 7, 9),
  (1, 8, 7, 13),
  (1, 8, 9, 10),
  (1, 8, 9, 11),
  (1, 8, 9, 12),
  (1, 8, 10, 13),
  (1, 8, 11, 13),
  (1, 8, 12, 13),
  (1, 9, 3, 4),
  (1, 9, 3, 5),
  (1, 9, 3, 7),
  (1, 9, 3, 8)
]

def keysAtPart8 : Array (Key) := #[
  (1, 9, 3, 10),
  (1, 9, 3, 11),
  (1, 9, 3, 12),
  (1, 9, 3, 13),
  (1, 9, 3, 14),
  (1, 9, 4, 5),
  (1, 9, 4, 8),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 5, 7),
  (1, 9, 5, 8),
  (1, 9, 5, 10),
  (1, 9, 5, 11),
  (1, 9, 5, 12),
  (1, 9, 5, 13),
  (1, 9, 5, 14),
  (1, 9, 7, 8),
  (1, 9, 7, 13),
  (1, 9, 7, 14),
  (1, 9, 8, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 10, 13),
  (1, 9, 10, 14),
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 12, 13),
  (1, 9, 12, 14),
  (1, 9, 13, 14),
  (1, 10, 0, 1),
  (1, 10, 0, 5),
  (1, 10, 0, 8),
  (1, 10, 0, 13),
  (1, 10, 0, 14),
  (1, 10, 1, 4),
  (1, 10, 1, 5),
  (1, 10, 1, 6),
  (1, 10, 1, 7)
]

def keysAtPart10 : Array (Key) := #[
  (1, 10, 1, 8),
  (1, 10, 1, 9),
  (1, 10, 1, 12),
  (1, 10, 1, 13),
  (1, 10, 1, 14),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 4, 14),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 6, 9),
  (1, 10, 6, 13)
]

def keysAtPart11 : Array (Key) := #[
  (1, 10, 7, 8),
  (1, 10, 7, 9),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 8, 9),
  (1, 10, 8, 12),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 14),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 11, 0, 1),
  (1, 11, 0, 5),
  (1, 11, 0, 7),
  (1, 11, 0, 8),
  (1, 11, 0, 12),
  (1, 11, 0, 13),
  (1, 11, 0, 14),
  (1, 11, 1, 5),
  (1, 11, 1, 6)
]

def keysAtPart12 : Array (Key) := #[
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 1, 9),
  (1, 11, 1, 12),
  (1, 11, 1, 13),
  (1, 11, 5, 6),
  (1, 11, 5, 7),
  (1, 11, 5, 9),
  (1, 11, 5, 12),
  (1, 11, 5, 14),
  (1, 11, 6, 9),
  (1, 11, 6, 13),
  (1, 11, 6, 14),
  (1, 11, 7, 8),
  (1, 11, 7, 9),
  (1, 11, 7, 12),
  (1, 11, 7, 13),
  (1, 11, 7, 14),
  (1, 11, 8, 9),
  (1, 11, 8, 12)
]

def keysAtPart13 : Array (Key) := #[
  (1, 11, 8, 14),
  (1, 11, 9, 12),
  (1, 11, 9, 13),
  (1, 11, 9, 14),
  (1, 11, 12, 13),
  (1, 11, 12, 14),
  (1, 11, 13, 14),
  (1, 12, 0, 1),
  (1, 12, 0, 3),
  (1, 12, 0, 6),
  (1, 12, 0, 8),
  (1, 12, 0, 10),
  (1, 12, 0, 11),
  (1, 12, 0, 13),
  (1, 12, 0, 14),
  (1, 12, 1, 6),
  (1, 12, 1, 8),
  (1, 12, 1, 9),
  (1, 12, 1, 13),
  (1, 12, 2, 3)
]

def keysAtPart14 : Array (Key) := #[
  (1, 12, 2, 9),
  (1, 12, 2, 13),
  (1, 12, 3, 6),
  (1, 12, 3, 8),
  (1, 12, 3, 9),
  (1, 12, 3, 10),
  (1, 12, 3, 11),
  (1, 12, 3, 13),
  (1, 12, 3, 14),
  (1, 12, 6, 9),
  (1, 12, 6, 10),
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 8, 9),
  (1, 12, 8, 10),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 9, 10),
  (1, 12, 9, 11)
]

def keysAtPart15 : Array (Key) := #[
  (1, 12, 9, 13),
  (1, 12, 9, 14),
  (1, 12, 10, 13),
  (1, 12, 11, 13),
  (1, 12, 13, 14),
  (1, 13, 0, 4),
  (1, 13, 0, 11),
  (1, 13, 0, 12),
  (1, 13, 1, 2),
  (1, 13, 1, 4),
  (1, 13, 1, 6),
  (1, 13, 1, 10),
  (1, 13, 1, 11),
  (1, 13, 1, 12),
  (1, 13, 1, 14),
  (1, 13, 2, 3),
  (1, 13, 2, 4),
  (1, 13, 2, 5),
  (1, 13, 2, 6),
  (1, 13, 2, 10)
]

def keysAtPart16 : Array (Key) := #[
  (1, 13, 2, 11),
  (1, 13, 2, 12),
  (1, 13, 2, 14),
  (1, 13, 3, 4),
  (1, 13, 3, 6),
  (1, 13, 3, 10),
  (1, 13, 3, 11),
  (1, 13, 3, 12),
  (1, 13, 3, 14),
  (1, 13, 4, 5),
  (1, 13, 4, 6),
  (1, 13, 4, 9),
  (1, 13, 4, 10),
  (1, 13, 4, 11),
  (1, 13, 4, 12),
  (1, 13, 4, 14),
  (1, 13, 5, 6),
  (1, 13, 5, 10),
  (1, 13, 5, 11),
  (1, 13, 5, 12)
]

def keysAtPart17 : Array (Key) := #[
  (1, 13, 5, 14),
  (1, 13, 6, 10),
  (1, 13, 6, 11),
  (1, 13, 6, 12),
  (1, 13, 6, 14),
  (1, 13, 9, 11),
  (1, 13, 9, 12),
  (1, 13, 10, 12),
  (1, 13, 10, 14),
  (1, 13, 11, 12),
  (1, 13, 11, 14),
  (1, 13, 12, 14),
  (1, 14, 1, 4),
  (1, 14, 1, 6),
  (1, 14, 1, 7),
  (1, 14, 1, 10),
  (1, 14, 1, 11),
  (1, 14, 1, 12),
  (1, 14, 3, 4),
  (1, 14, 3, 6)
]

def keysAtPart18 : Array (Key) := #[
  (1, 14, 3, 7),
  (1, 14, 3, 10),
  (1, 14, 3, 11),
  (1, 14, 3, 12),
  (1, 14, 4, 5),
  (1, 14, 4, 6),
  (1, 14, 4, 7),
  (1, 14, 4, 9),
  (1, 14, 4, 10),
  (1, 14, 4, 11),
  (1, 14, 4, 12),
  (1, 14, 4, 13),
  (1, 14, 5, 6),
  (1, 14, 5, 7),
  (1, 14, 5, 10),
  (1, 14, 5, 11),
  (1, 14, 5, 12),
  (1, 14, 6, 7),
  (1, 14, 6, 9),
  (1, 14, 6, 10)
]

def keysAtPart19 : Array (Key) := #[
  (1, 14, 6, 11),
  (1, 14, 6, 12),
  (1, 14, 6, 13),
  (1, 14, 7, 9),
  (1, 14, 7, 10),
  (1, 14, 7, 11),
  (1, 14, 7, 12),
  (1, 14, 7, 13),
  (1, 14, 9, 10),
  (1, 14, 9, 11),
  (1, 14, 9, 12),
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (1, 14, 10, 13),
  (1, 14, 11, 12),
  (1, 14, 11, 13),
  (1, 14, 12, 13),
  (2, 25386, 0, 0),
  (2, 8747, 0, 0),
  (2, 9002, 0, 0)
]

def keysAtPart20 : Array (Key) := #[
  (2, 31674, 0, 0),
  (2, 29626, 0, 0),
  (2, 11823, 0, 0),
  (2, 24870, 0, 0),
  (2, 519, 0, 0),
  (2, 29610, 0, 0),
  (2, 29482, 0, 0),
  (2, 27926, 0, 0),
  (2, 11839, 0, 0),
  (2, 3591, 0, 0),
  (2, 12987, 0, 0),
  (2, 1543, 0, 0),
  (2, 3615, 0, 0),
  (2, 4763, 0, 0),
  (2, 4635, 0, 0),
  (2, 8875, 0, 0),
  (2, 16063, 0, 0),
  (2, 23958, 0, 0),
  (2, 25131, 0, 0),
  (2, 23702, 0, 0)
]

def keysAtPart21 : Array (Key) := #[
  (2, 24878, 0, 0),
  (2, 27450, 0, 0),
  (2, 25894, 0, 0),
  (2, 12843, 0, 0),
  (2, 23574, 0, 0),
  (2, 3611, 0, 0),
  (2, 24095, 0, 0),
  (2, 9775, 0, 0),
  (2, 32319, 0, 0),
  (2, 32447, 0, 0),
  (2, 539, 0, 0),
  (2, 12474, 0, 0),
  (2, 683, 0, 0),
  (2, 15806, 0, 0),
  (2, 11819, 0, 0),
  (2, 28207, 0, 0),
  (2, 8751, 0, 0),
  (2, 7835, 0, 0),
  (2, 4778, 0, 0),
  (2, 12970, 0, 0)
]

def keysAtPart22 : Array (Key) := #[
  (2, 7707, 0, 0),
  (2, 19462, 0, 0),
  (2, 32030, 0, 0),
  (2, 31806, 0, 0),
  (2, 1030, 0, 0),
  (2, 24890, 0, 0),
  (2, 26922, 0, 0),
  (2, 8250, 0, 0),
  (2, 25898, 0, 0),
  (2, 15034, 0, 0),
  (2, 25862, 0, 0),
  (2, 6843, 0, 0),
  (2, 8362, 0, 0),
  (2, 23838, 0, 0),
  (2, 31934, 0, 0),
  (2, 6811, 0, 0),
  (2, 27942, 0, 0),
  (2, 16814, 0, 0),
  (2, 4779, 0, 0),
  (2, 7198, 0, 0)
]

def keysAtPart23 : Array (Key) := #[
  (2, 25002, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 240 then (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))))) else (if i < 360 then (if i < 300 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0))) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)))) else (if i < 420 then (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0))) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(232, 331), (238, 333), (414, 0)],
  [(236, 331), (244, 333), (262, 349), (264, 355), (414, 0)],
  [(156, 277), (165, 281), (166, 287), (167, 297), (168, 299), (420, 0)],
  [(162, 277), (173, 281), (181, 287), (188, 297), (189, 299), (420, 0)],
  [(160, 277), (171, 281), (179, 287), (184, 297), (185, 299), (420, 0)],
  [(232, 331), (238, 333), (247, 349), (248, 355), (414, 0)],
  [(115, 245), (116, 249), (117, 253), (118, 255), (119, 261), (120, 263), (121, 265), (399, 0)],
  [(467, 243), (399, 252), (429, 266), (147, 0)],
  [(463, 279), (464, 295), (465, 291), (169, 285), (170, 287), (172, 293), (175, 299), (417, 0)],
  [(161, 277), (172, 281), (180, 287), (186, 297), (187, 299), (420, 0)],
  [(467, 243), (468, 254), (428, 266), (149, 0)],
  [(122, 245), (127, 249), (128, 253), (129, 255), (130, 261), (131, 263), (132, 265), (399, 0)],
  [(472, 247), (399, 252), (137, 251), (143, 259), (468, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (469, 281), (417, 284), (158, 277), (177, 297), (420, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (84, 211), (106, 229), (454, 0)],
  [(467, 243), (472, 247), (269, 373), (270, 377), (473, 254), (426, 258), (148, 0)],
  [(467, 243), (472, 247), (289, 373), (294, 377), (473, 254), (426, 258), (148, 0)],
  [(467, 243), (472, 247), (473, 254), (476, 361), (477, 379), (148, 259), (415, 362), (275, 373), (276, 377), (426, 0)],
  [(478, 386), (273, 361), (278, 363), (300, 379), (432, 0)],
  [(467, 243), (472, 247), (282, 373), (283, 377), (287, 387), (473, 254), (426, 258), (148, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(463, 279), (464, 295), (465, 291), (470, 293), (164, 277), (175, 281), (178, 285), (183, 287), (190, 297), (433, 0)],
  [(91, 215), (99, 219), (106, 231), (107, 233), (108, 235), (110, 239), (480, 367), (478, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (472, 247), (473, 254), (480, 367), (482, 229), (138, 251), (142, 253), (148, 259), (471, 402), (481, 299), (310, 393), (318, 395), (330, 399), (341, 411), (342, 413), (343, 415), (344, 419), (469, 281), (474, 286), (159, 277), (176, 285), (182, 297), (454, 210), (475, 231), (81, 215), (82, 219), (85, 233), (86, 235), (88, 239), (478, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (87, 211), (109, 229), (454, 0)],
  [(81, 215), (82, 219), (84, 231), (85, 233), (86, 235), (87, 237), (88, 239), (480, 367), (479, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (472, 247), (473, 254), (480, 367), (483, 386), (485, 211), (138, 251), (142, 253), (148, 259), (273, 361), (278, 363), (300, 379), (471, 402), (481, 299), (310, 393), (318, 395), (330, 399), (341, 411), (342, 413), (343, 415), (344, 419), (469, 281), (474, 286), (159, 277), (176, 285), (182, 297), (454, 228), (475, 231), (484, 237), (91, 215), (99, 219), (107, 233), (108, 235), (110, 239), (432, 0)],
  [(8, 61), (17, 63), (22, 69), (39, 79), (41, 83), (425, 0)],
  [(14, 63), (26, 71), (35, 77), (40, 87), (41, 89), (448, 0)],
  [(7, 61), (16, 63), (21, 69), (38, 79), (40, 83), (42, 85), (440, 0)],
  [(48, 121), (56, 123), (65, 127), (72, 135), (76, 139), (458, 0)],
  [(414, 330), (461, 341), (462, 357), (233, 345), (234, 347), (237, 359), (401, 0)],
  [(465, 291), (470, 293), (461, 341), (462, 357), (491, 332), (231, 331), (239, 343), (240, 345), (241, 347), (441, 0)],
  [(462, 357), (466, 341), (492, 348), (250, 343), (254, 345), (258, 347), (263, 359), (409, 0)],
  [(235, 331), (243, 333), (261, 349), (430, 0)],
  [(465, 291), (470, 293), (231, 331), (238, 341), (239, 343), (240, 345), (241, 347), (242, 349), (243, 355), (244, 357), (441, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (272, 361), (286, 367), (291, 373), (296, 377), (299, 379), (303, 387), (424, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (271, 361), (285, 367), (290, 373), (295, 377), (298, 379), (302, 387), (424, 0)],
  [(280, 365), (301, 389), (414, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (495, 333), (496, 383), (497, 381), (498, 379), (424, 366), (279, 365), (288, 389), (414, 0)],
  [(463, 279), (465, 291), (470, 293), (51, 121), (68, 127), (71, 133), (74, 135), (79, 139), (407, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(62, 125), (70, 133), (73, 135), (76, 137), (77, 141), (78, 143), (79, 147), (80, 149), (430, 0)],
  [(56, 123), (65, 127), (72, 135), (490, 236), (439, 210), (87, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (88, 211), (97, 217), (105, 221), (110, 229), (114, 237), (419, 0)],
  [(83, 211), (90, 215), (98, 219), (102, 231), (103, 233), (105, 239), (439, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (81, 211), (89, 217), (90, 221), (91, 229), (92, 237), (419, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (85, 211), (95, 217), (103, 221), (107, 229), (112, 237), (419, 0)],
  [(159, 287), (163, 297), (164, 299), (500, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (424, 366), (459, 388), (288, 0)],
  [(452, 234), (438, 236), (113, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (82, 211), (93, 217), (98, 221), (99, 229), (100, 237), (419, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (503, 239), (505, 215), (506, 233), (510, 219), (509, 230), (94, 217), (102, 221), (111, 237), (419, 0)],
  [(503, 239), (505, 215), (506, 233), (510, 219), (511, 228), (106, 231), (109, 237), (438, 0)],
  [(196, 303), (205, 311), (207, 317), (209, 327), (210, 329), (446, 0)],
  [(195, 301), (204, 303), (210, 309), (217, 311), (223, 315), (228, 319), (230, 325), (451, 0)],
  [(7, 61), (16, 63), (21, 69), (32, 75), (38, 79), (40, 83), (42, 85), (437, 0)],
  [(353, 423), (359, 427), (365, 429), (372, 431), (377, 435), (378, 439), (379, 441), (380, 443), (381, 445), (382, 447), (416, 0)],
  [(9, 69), (10, 71), (11, 73), (12, 75), (13, 77), (14, 83), (15, 85), (16, 87), (17, 89), (404, 0)],
  [(194, 301), (203, 303), (209, 309), (216, 311), (222, 315), (227, 319), (229, 325), (451, 0)],
  [(199, 303), (206, 309), (212, 311), (220, 317), (221, 319), (222, 327), (223, 329), (421, 0)],
  [(193, 301), (200, 303), (207, 309), (213, 311), (220, 315), (224, 319), (225, 325), (451, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(465, 291), (191, 301), (196, 309), (197, 311), (198, 313), (199, 315), (200, 317), (201, 319), (202, 325), (203, 327), (204, 329), (444, 0)],
  [(367, 429), (378, 433), (383, 435), (388, 441), (389, 443), (390, 445), (397, 0)],
  [(145, 253), (151, 259), (481, 0)],
  [(472, 247), (481, 252), (523, 263), (124, 245), (134, 249), (137, 251), (142, 255), (144, 261), (146, 265), (468, 0)],
  [(523, 263), (524, 258), (125, 245), (135, 249), (143, 253), (148, 255), (150, 261), (152, 265), (399, 0)],
  [(125, 245), (135, 249), (143, 253), (148, 255), (150, 261), (151, 263), (152, 265), (399, 0)],
  [(525, 299), (158, 277), (169, 281), (176, 287), (177, 297), (420, 0)],
  [(525, 299), (83, 211), (90, 215), (101, 229), (102, 231), (103, 233), (105, 239), (495, 333), (431, 0)],
  [(522, 439), (525, 299), (527, 285), (9, 63), (18, 71), (19, 77), (21, 87), (22, 89), (503, 239), (448, 432), (516, 0)],
  [(522, 439), (0, 69), (1, 71), (2, 73), (3, 75), (4, 77), (5, 83), (6, 85), (7, 87), (8, 89), (404, 0)],
  [(352, 429), (353, 433), (354, 435), (355, 441), (356, 443), (357, 445), (397, 0)],
  [(522, 439), (531, 423), (28, 73), (31, 75), (37, 85), (404, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (525, 299), (527, 285), (84, 211), (94, 217), (102, 221), (106, 229), (111, 237), (419, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (525, 299), (268, 361), (282, 373), (284, 379), (287, 387), (453, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (525, 299), (527, 285), (159, 277), (170, 281), (182, 297), (454, 0)],
  [(315, 395), (323, 399), (324, 403), (325, 411), (326, 413), (327, 415), (328, 419), (398, 0)],
  [(317, 395), (329, 399), (336, 403), (337, 411), (338, 413), (339, 415), (340, 419), (398, 0)],
  [(308, 395), (309, 399), (310, 403), (311, 411), (312, 413), (313, 415), (314, 419), (398, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (525, 299), (527, 285), (536, 397), (537, 401), (538, 393), (273, 361), (278, 363), (281, 365), (287, 367), (292, 373), (297, 377), (300, 379), (304, 389), (442, 296), (457, 280), (174, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (525, 299), (527, 285), (533, 231), (503, 239), (505, 215), (506, 233), (510, 219), (452, 234), (96, 217), (104, 221), (113, 237), (419, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(126, 245), (136, 249), (147, 253), (149, 255), (153, 261), (154, 263), (155, 265), (399, 0)],
  [(467, 243), (472, 247), (526, 259), (541, 267), (435, 250), (133, 249), (141, 265), (486, 0)],
  [(522, 439), (531, 423), (487, 89), (517, 63), (530, 61), (425, 78), (25, 71), (34, 77), (532, 0)],
  [(522, 439), (368, 429), (379, 433), (384, 435), (391, 443), (392, 445), (488, 83), (529, 69), (543, 0)],
  [(370, 429), (381, 433), (386, 435), (392, 441), (394, 443), (406, 0)],
  [(465, 291), (470, 293), (525, 299), (237, 331), (249, 341), (252, 343), (257, 345), (260, 347), (263, 349), (265, 355), (266, 357), (441, 0)],
  [(522, 439), (525, 299), (527, 285), (533, 231), (546, 359), (495, 333), (503, 239), (505, 215), (506, 233), (516, 433), (445, 346), (234, 331), (253, 345), (258, 349), (259, 355), (410, 0)],
  [(83, 211), (101, 229), (540, 0)],
  [(525, 299), (527, 285), (533, 231), (232, 331), (238, 333), (246, 345), (247, 349), (248, 355), (503, 239), (505, 215), (506, 233), (413, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (522, 439), (525, 299), (527, 285), (503, 239), (516, 433), (460, 388), (274, 361), (293, 373), (301, 379), (424, 0)],
  [(86, 211), (108, 229), (540, 0)],
  [(525, 299), (527, 285), (533, 231), (270, 361), (276, 363), (283, 367), (294, 379), (297, 387), (503, 239), (505, 215), (506, 233), (510, 219), (551, 235), (415, 0)],
  [(55, 123), (64, 127), (72, 137), (73, 139), (74, 147), (75, 149), (545, 0)],
  [(522, 439), (531, 423), (363, 427), (370, 429), (381, 433), (553, 135), (412, 132), (54, 123), (63, 127), (405, 0)],
  [(525, 299), (527, 285), (533, 231), (51, 121), (57, 123), (68, 127), (74, 135), (79, 139), (503, 239), (505, 215), (506, 233), (510, 219), (512, 210), (458, 236), (87, 0)],
  [(87, 211), (109, 229), (540, 0)],
  [(521, 303), (522, 439), (525, 299), (527, 285), (533, 231), (369, 429), (380, 433), (385, 435), (391, 441), (394, 445), (503, 239), (505, 215), (513, 309), (519, 315), (514, 329), (518, 327), (520, 317), (446, 310), (192, 301), (214, 319), (215, 325), (455, 0)],
  [(525, 299), (527, 285), (533, 231), (236, 331), (244, 333), (256, 345), (262, 349), (264, 355), (503, 239), (505, 215), (506, 233), (413, 0)],
  [(552, 377), (548, 221), (556, 237), (549, 341), (557, 443), (558, 357), (550, 428), (547, 434), (366, 0)],
  [(525, 299), (527, 285), (533, 231), (52, 121), (58, 123), (69, 127), (75, 135), (80, 139), (503, 239), (505, 215), (506, 233), (510, 219), (458, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(522, 439), (525, 299), (527, 285), (531, 423), (533, 231), (548, 221), (555, 147), (556, 237), (559, 444), (503, 239), (505, 215), (506, 233), (510, 219), (557, 443), (560, 149), (363, 427), (370, 429), (553, 135), (490, 137), (412, 132), (554, 138), (70, 0)],
  [(62, 125), (70, 133), (73, 135), (76, 137), (79, 147), (80, 149), (544, 0)],
  [(525, 299), (527, 285), (533, 231), (45, 121), (53, 123), (59, 127), (61, 135), (62, 139), (503, 239), (505, 215), (506, 233), (510, 219), (458, 0)],
  [(522, 439), (525, 299), (527, 285), (533, 231), (560, 149), (563, 125), (368, 429), (379, 433), (384, 435), (391, 443), (392, 445), (562, 139), (503, 239), (505, 215), (506, 233), (510, 219), (488, 83), (529, 69), (490, 137), (543, 132), (46, 121), (54, 123), (63, 127), (458, 0)],
  [(525, 299), (527, 285), (8, 61), (17, 63), (22, 69), (33, 75), (39, 79), (41, 83), (43, 85), (503, 239), (505, 215), (437, 0)],
  [(522, 439), (525, 299), (527, 285), (12, 63), (24, 71), (30, 77), (32, 87), (33, 89), (503, 239), (448, 432), (516, 0)],
  [(525, 299), (527, 285), (4, 61), (13, 63), (19, 69), (30, 75), (34, 79), (35, 83), (36, 85), (503, 239), (505, 215), (437, 0)],
  [(522, 439), (525, 299), (527, 285), (531, 423), (548, 221), (556, 237), (561, 440), (503, 239), (505, 215), (517, 63), (530, 61), (557, 443), (565, 89), (567, 77), (368, 429), (379, 433), (384, 435), (392, 445), (515, 87), (488, 83), (529, 69), (566, 75), (448, 70), (25, 79), (27, 85), (437, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (525, 299), (552, 377), (568, 362), (267, 361), (275, 373), (277, 379), (424, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (525, 299), (527, 285), (538, 393), (318, 395), (330, 399), (341, 411), (342, 413), (343, 415), (344, 419), (417, 0)],
  [(371, 429), (382, 433), (387, 435), (393, 441), (395, 443), (396, 445), (397, 0)],
  [(522, 439), (531, 423), (571, 447), (360, 427), (373, 431), (408, 0)],
  [(522, 439), (525, 299), (527, 285), (531, 423), (571, 447), (572, 435), (503, 239), (516, 433), (397, 444), (363, 427), (376, 431), (408, 0)],
  [(467, 243), (472, 247), (526, 259), (541, 267), (573, 418), (322, 395), (348, 411), (350, 413), (418, 250), (123, 245), (139, 261), (140, 263), (542, 0)],
  [(123, 245), (133, 249), (137, 253), (138, 255), (139, 261), (140, 263), (141, 265), (399, 0)],
  [(573, 418), (574, 398), (335, 0)],
  [(86, 211), (108, 229), (535, 0)],
  [(525, 299), (527, 285), (533, 231), (273, 361), (278, 363), (287, 367), (300, 379), (503, 239), (505, 215), (506, 233), (510, 219), (432, 0)],
  [(525, 299), (527, 285), (538, 393), (552, 377), (576, 402), (318, 395), (330, 399), (341, 411), (342, 413), (344, 419), (570, 286), (469, 281), (159, 277), (182, 297), (577, 235), (484, 237), (578, 387), (569, 366), (268, 361), (282, 373), (284, 379), (508, 0)],
  [(47, 121), (55, 123), (64, 127), (73, 139), (74, 147), (423, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(46, 121), (54, 123), (63, 127), (70, 139), (71, 147), (423, 0)],
  [(467, 243), (472, 247), (526, 259), (541, 267), (575, 251), (322, 395), (335, 399), (344, 403), (348, 411), (350, 413), (351, 415), (418, 0)],
  [(582, 419), (534, 367), (539, 387), (569, 0)],
  [(463, 279), (465, 291), (470, 293), (525, 299), (45, 121), (59, 127), (60, 133), (61, 135), (62, 139), (407, 0)],
  [(463, 279), (465, 291), (470, 293), (522, 439), (525, 299), (527, 285), (531, 423), (533, 231), (552, 377), (569, 366), (584, 125), (407, 120), (496, 383), (497, 381), (503, 239), (505, 215), (506, 233), (510, 219), (279, 365), (282, 373), (288, 389), (44, 123), (48, 137), (49, 141), (50, 143), (52, 149), (516, 433), (489, 87), (439, 210), (504, 221), (494, 355), (544, 441), (87, 237), (493, 442), (557, 0)],
  [(525, 299), (552, 377), (233, 331), (254, 349), (255, 355), (569, 366), (268, 361), (282, 373), (499, 0)],
  [(525, 299), (533, 231), (87, 211), (92, 215), (109, 229), (112, 233), (114, 239), (495, 333), (431, 0)],
  [(522, 439), (525, 299), (527, 285), (531, 423), (552, 377), (569, 366), (586, 345), (496, 383), (497, 381), (503, 239), (279, 365), (282, 373), (288, 389), (516, 433), (462, 357), (466, 341), (489, 87), (528, 221), (587, 237), (557, 443), (564, 441), (493, 0)],
  [(525, 299), (527, 285), (533, 231), (588, 354), (584, 125), (495, 333), (503, 239), (505, 215), (506, 233), (510, 219), (235, 331), (261, 349), (501, 139), (502, 137), (585, 126), (66, 141), (67, 143), (69, 149), (430, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (525, 299), (527, 285), (578, 234), (86, 211), (96, 217), (104, 221), (108, 229), (419, 0)],
  [(463, 279), (465, 291), (470, 293), (525, 299), (527, 285), (533, 231), (585, 386), (407, 120), (503, 239), (505, 215), (506, 233), (510, 219), (590, 236), (44, 123), (87, 211), (439, 0)],
  [(232, 341), (233, 345), (235, 355), (236, 357), (587, 0)],
  [(247, 341), (254, 345), (261, 355), (262, 357), (587, 0)],
  [(525, 299), (527, 285), (533, 231), (583, 276), (495, 333), (503, 239), (505, 215), (506, 233), (510, 219), (163, 297), (507, 147), (584, 125), (589, 386), (590, 236), (592, 331), (593, 349), (501, 139), (502, 137), (591, 126), (66, 141), (67, 143), (69, 149), (430, 0)],
  [(463, 279), (464, 295), (465, 291), (467, 243), (470, 293), (472, 247), (525, 299), (526, 259), (541, 267), (575, 251), (582, 419), (418, 414), (580, 135), (581, 133), (307, 391), (346, 409), (594, 286), (159, 277), (170, 281), (182, 297), (443, 0)],
  [(463, 279), (464, 295), (465, 291), (470, 293), (525, 299), (159, 277), (170, 281), (182, 297), (443, 0)],
  [(525, 299), (527, 285), (533, 231), (583, 276), (594, 132), (503, 239), (505, 215), (506, 233), (510, 219), (507, 147), (46, 121), (54, 123), (63, 127), (70, 139), (439, 210), (458, 236), (87, 0)],
  [(582, 419), (0, 61), (9, 63), (18, 71), (20, 79), (434, 0)],
  [(522, 439), (525, 299), (531, 423), (582, 419), (583, 276), (598, 69), (517, 63), (530, 61), (157, 281), (163, 297), (434, 70), (23, 73), (24, 75), (27, 85), (403, 0)],
  [(598, 69), (599, 78), (25, 71), (34, 77), (39, 89), (532, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(521, 303), (525, 299), (527, 285), (208, 309), (215, 311), (225, 317), (226, 319), (229, 327), (230, 329), (503, 239), (421, 432), (516, 0)],
  [(465, 291), (525, 299), (194, 301), (209, 309), (216, 311), (219, 313), (222, 315), (227, 319), (229, 325), (450, 0)],
  [(521, 303), (522, 439), (525, 299), (527, 285), (531, 423), (533, 231), (583, 276), (597, 134), (503, 239), (505, 215), (517, 63), (163, 297), (553, 445), (516, 433), (602, 327), (449, 210), (83, 221), (87, 237), (514, 329), (515, 87), (520, 317), (557, 443), (565, 89), (567, 77), (600, 82), (400, 440), (26, 71), (368, 429), (384, 435), (448, 0)],
  [(522, 439), (525, 299), (531, 423), (368, 429), (379, 433), (384, 435), (391, 443), (392, 445), (583, 276), (530, 61), (488, 83), (529, 69), (566, 75), (157, 281), (163, 297), (600, 86), (29, 73), (38, 79), (42, 85), (403, 0)],
  [(522, 439), (531, 423), (571, 447), (582, 419), (579, 428), (358, 427), (364, 431), (402, 0)],
  [(465, 291), (525, 299), (192, 301), (205, 309), (211, 313), (212, 315), (214, 319), (215, 325), (422, 0)],
  [(522, 439), (525, 299), (527, 285), (531, 423), (306, 391), (320, 395), (333, 399), (342, 403), (345, 409), (349, 415), (503, 239), (596, 287), (516, 433), (583, 276), (597, 134), (604, 441), (157, 281), (163, 297), (553, 445), (605, 442), (602, 327), (606, 311), (369, 429), (385, 435), (513, 309), (519, 315), (601, 325), (603, 318), (218, 313), (224, 317), (228, 329), (411, 0)],
  [(522, 439), (531, 423), (571, 447), (582, 419), (607, 413), (605, 442), (362, 427), (375, 431), (427, 0)],
  [(522, 439), (531, 423), (571, 447), (582, 419), (607, 413), (570, 403), (608, 440), (361, 427), (374, 431), (604, 394), (436, 410), (319, 0)],
  [(607, 413), (570, 403), (609, 414), (321, 395), (347, 411), (595, 0)],
  [(465, 291), (470, 293), (525, 299), (232, 331), (245, 343), (246, 345), (247, 349), (248, 355), (610, 398), (316, 395), (583, 276), (157, 281), (163, 297), (456, 0)],
  [(465, 291), (470, 293), (525, 299), (582, 419), (607, 413), (570, 403), (610, 398), (611, 341), (495, 333), (305, 391), (316, 395), (331, 409), (332, 411), (334, 415), (583, 276), (447, 356), (157, 281), (163, 297), (236, 331), (251, 343), (256, 345), (262, 349), (264, 355), (456, 0)],
  [(525, 299), (527, 285), (552, 377), (612, 286), (159, 277), (170, 281), (182, 297), (577, 235), (484, 237), (578, 387), (569, 366), (268, 361), (282, 373), (284, 379), (508, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 541 then (if i < 501 then (if i < 481 then hintsAtPart0[i-461]?.getD [] else hintsAtPart1[i-481]?.getD []) else (if i < 521 then hintsAtPart2[i-501]?.getD [] else hintsAtPart3[i-521]?.getD [])) else (if i < 581 then (if i < 561 then hintsAtPart4[i-541]?.getD [] else hintsAtPart5[i-561]?.getD []) else (if i < 601 then hintsAtPart6[i-581]?.getD [] else hintsAtPart7[i-601]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (461+i)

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
theorem allSeedsChunk448 : (List.range' 448 13).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 461) : testSeed i = true := by
  have partition : List.range 461 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 13) := by decide +kernel
  have all : (List.range 461).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448]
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
theorem allRupChunk144 : (List.range' 144 9).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 153) : testRup i = true := by
  have partition : List.range 153 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 9) := by decide +kernel
  have all : (List.range 153).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 461 613 allSeeds
  · intro j lo hi
    have check := allRup (j-461) (by omega)
    have e : 461+(j-461) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29902_aux

theorem PEqualNP.Outside.L_lib_29902 :
    let N : List (List ℕ) := [[2, 9], [2, 3], [3, 10], [4, 5], [5, 12], [7, 13], [0, 8], [6, 8], [0, 14], [1, 2], [3, 11], [3, 4], [5, 7], [7, 8], [0, 2]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29902_aux.verified M hM
