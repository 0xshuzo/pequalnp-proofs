import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29903_aux
def base : List (List ℕ) := [[7, 8], [9, 10], [3, 4], [4, 11], [5, 12], [6, 13], [0, 14], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [4, 5], [5, 6], [0, 6], [0, 1]]
def n : ℕ := 15
def s : ℕ := 2
def t : ℕ := 5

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
  [91, 93],
  [91, 101],
  [91, 103],
  [91, 105],
  [91, 107],
  [91, 109],
  [91, 111],
  [91, 115],
  [91, 117],
  [91, 119],
  [93, 95],
  [93, 105],
  [93, 109],
  [95, 101],
  [95, 103],
  [95, 107],
  [95, 111],
  [95, 115],
  [95, 117],
  [95, 119]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [101, 105],
  [101, 109],
  [101, 115],
  [103, 105],
  [103, 107],
  [103, 109],
  [105, 107],
  [105, 111],
  [105, 115],
  [105, 117],
  [105, 119],
  [107, 109],
  [107, 115],
  [109, 111],
  [109, 115],
  [109, 117],
  [109, 119],
  [115, 117],
  [121, 123],
  [121, 127]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [121, 133],
  [121, 141],
  [121, 143],
  [121, 149],
  [123, 127],
  [123, 135],
  [123, 137],
  [123, 139],
  [123, 143],
  [123, 147],
  [123, 149],
  [127, 135],
  [127, 137],
  [127, 141],
  [127, 143],
  [127, 147],
  [127, 149],
  [133, 135],
  [133, 137],
  [133, 143]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [133, 147],
  [135, 137],
  [135, 141],
  [135, 143],
  [135, 149],
  [137, 139],
  [137, 143],
  [137, 147],
  [137, 149],
  [139, 141],
  [141, 143],
  [141, 147],
  [141, 149],
  [143, 147],
  [143, 149],
  [147, 149],
  [183, 185],
  [183, 189],
  [183, 195],
  [183, 197]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [183, 199],
  [183, 203],
  [183, 205],
  [183, 207],
  [185, 187],
  [185, 191],
  [185, 195],
  [185, 201],
  [185, 203],
  [185, 207],
  [187, 189],
  [187, 195],
  [187, 197],
  [187, 199],
  [187, 203],
  [187, 205],
  [187, 207],
  [189, 191],
  [189, 195],
  [189, 201]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [189, 203],
  [189, 207],
  [191, 195],
  [191, 197],
  [191, 199],
  [191, 205],
  [191, 207],
  [195, 197],
  [195, 201],
  [195, 203],
  [195, 205],
  [195, 207],
  [197, 201],
  [197, 203],
  [197, 207],
  [199, 201],
  [199, 203],
  [199, 207],
  [201, 203],
  [201, 205]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [201, 207],
  [203, 205],
  [205, 207],
  [247, 249],
  [247, 253],
  [247, 255],
  [247, 265],
  [247, 269],
  [249, 253],
  [249, 255],
  [249, 259],
  [249, 261],
  [249, 263],
  [249, 265],
  [249, 269],
  [253, 255],
  [253, 259],
  [253, 261],
  [253, 263],
  [253, 265]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [255, 259],
  [255, 265],
  [259, 261],
  [259, 265],
  [259, 269],
  [261, 265],
  [261, 269],
  [263, 269],
  [265, 269],
  [301, 309],
  [301, 317],
  [301, 323],
  [301, 325],
  [309, 315],
  [309, 317],
  [309, 319],
  [309, 323],
  [309, 327],
  [315, 317],
  [315, 323]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [315, 325],
  [317, 319],
  [317, 325],
  [319, 323],
  [319, 325],
  [323, 325],
  [325, 327],
  [331, 333],
  [331, 343],
  [331, 345],
  [331, 349],
  [331, 351],
  [331, 355],
  [331, 359],
  [333, 347],
  [333, 357],
  [343, 347],
  [343, 357],
  [345, 347],
  [345, 357]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [347, 349],
  [347, 351],
  [347, 355],
  [347, 359],
  [349, 357],
  [351, 357],
  [355, 357],
  [357, 359],
  [361, 367],
  [361, 383],
  [363, 367],
  [363, 375],
  [363, 383],
  [363, 387],
  [363, 389],
  [367, 375],
  [367, 377],
  [367, 379],
  [367, 381],
  [367, 383]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [367, 387],
  [367, 389],
  [375, 377],
  [375, 381],
  [375, 383],
  [375, 389],
  [377, 379],
  [377, 383],
  [377, 387],
  [377, 389],
  [379, 383],
  [379, 389],
  [381, 383],
  [381, 387],
  [381, 389],
  [383, 387],
  [383, 389],
  [387, 389],
  [425, 427],
  [425, 431]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [425, 437],
  [425, 441],
  [425, 443],
  [425, 447],
  [427, 429],
  [427, 435],
  [427, 437],
  [427, 439],
  [427, 441],
  [427, 445],
  [429, 431],
  [429, 437],
  [429, 441],
  [429, 443],
  [429, 447],
  [431, 435],
  [431, 437],
  [431, 439],
  [431, 441],
  [431, 445]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [435, 437],
  [435, 443],
  [435, 447],
  [437, 439],
  [437, 441],
  [437, 443],
  [437, 445],
  [437, 447],
  [439, 441],
  [439, 443],
  [439, 447],
  [441, 443],
  [441, 445],
  [441, 447],
  [443, 445],
  [445, 447],
  [122, 126, 132, 134, 138, 142, 146, 148],
  [248, 252, 254, 260, 264, 268],
  [426, 430, 436, 440, 442, 446],
  [362, 366, 376, 380, 382, 388]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [366, 382, 386, 388, 424, 428, 434, 436, 438, 440, 444],
  [90, 100, 106, 116, 246, 252, 254, 258, 260, 264, 268],
  [120, 126, 132, 136, 138, 142, 146, 148, 248, 254, 260],
  [426, 430, 436, 438, 442, 446],
  [120, 136, 142, 146, 246, 248, 252, 254, 258, 260, 268],
  [122, 126, 132, 136, 140, 142, 148],
  [122, 126, 132, 134, 140, 142, 184, 188, 196, 198, 206],
  [182, 186, 190, 194, 200, 202, 206],
  [90, 94, 106, 108, 122, 126, 132, 134, 140, 146, 148],
  [308, 314, 318, 322, 324, 360, 362, 376, 380, 386, 388],
  [308, 314, 318, 324, 360, 362, 376, 380, 382, 386, 388],
  [94, 104, 108, 114, 360, 362, 366, 376, 380, 386, 388],
  [94, 104, 108, 120, 122, 126, 132, 136, 140, 146, 148],
  [248, 252, 258, 264, 268],
  [182, 186, 190, 196, 200, 202, 206],
  [132, 142, 146, 182, 184, 186, 188, 194, 196, 198, 200],
  [300, 316, 322, 326, 332, 342, 344, 348, 350, 354, 358],
  [308, 316, 322, 324, 360, 362, 374, 378, 380, 386, 388],
  [246, 248, 258, 260, 262, 264, 360, 374, 376, 386, 388],
  [92, 100, 102, 106, 110, 114, 116, 118, 300, 314, 318]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [246, 252, 254, 258, 260, 262, 264, 268, 330, 346, 356],
  [426, 430, 434, 440, 442, 446],
  [120, 122, 132, 134, 136, 140, 142, 146, 148, 308, 318],
  [184, 188, 194, 196, 198, 204, 206, 362, 366, 380, 382],
  [184, 188, 194, 204, 362, 366, 376, 378, 380, 382, 386],
  [362, 360, 308, 318, 322, 314, 324, 380, 386, 388, 316, 374],
  [363, 386, 388, 424, 428, 434, 436, 438, 440, 444],
  [386, 388, 380, 308, 318, 322, 314, 324, 316, 374, 424, 428, 434, 436, 438, 440, 444],
  [388, 380, 308, 318, 322, 314, 324, 316, 374, 424, 428, 434, 436, 438, 440, 444],
  [261],
  [439],
  [445],
  [429],
  [308, 324, 382, 362, 360, 388, 380, 386, 376, 316, 374, 378],
  [103, 132, 122, 126, 148, 134, 140, 146],
  [248, 246, 120, 136, 146, 252, 142, 258, 268],
  [247],
  [137],
  [121],
  [122, 146, 126, 132, 142, 148]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [425],
  [375, 434, 440, 436],
  [382, 308, 388, 386, 324, 316, 436, 440, 434],
  [308, 322, 316, 386, 324, 388, 436, 440, 434],
  [331, 300, 322, 316, 326],
  [347, 300, 322, 316, 326],
  [357, 300, 322, 316, 326],
  [253, 146, 126, 132, 148, 142],
  [441],
  [268, 254, 252, 248, 146, 142],
  [377, 434, 436],
  [386, 388, 436, 434, 248, 262, 258, 264],
  [388, 262, 434, 248, 436, 258, 264],
  [187, 134, 126, 142, 132, 122, 140],
  [189],
  [191, 389, 376],
  [205],
  [185],
  [389, 194],
  [106, 94, 314, 318, 122, 300, 90, 126, 132, 134, 140, 146, 148]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [94, 90, 122, 126, 140, 146, 148, 314, 318, 300, 132, 134],
  [95, 300, 318, 314],
  [309, 132, 122, 126, 140, 146, 148, 134],
  [91, 300, 314, 318],
  [259, 146, 142],
  [325, 249],
  [309, 249],
  [437],
  [388, 362, 382, 314, 308, 318, 324, 386, 434],
  [389],
  [147],
  [269, 434],
  [434, 142, 248],
  [435],
  [325, 132, 140, 122, 148, 126, 134],
  [300, 314, 140, 122, 148, 126, 318, 132, 134],
  [314, 318, 140, 122, 148, 126, 132, 134],
  [387],
  [315],
  [148, 140, 122, 126, 132, 318]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [195],
  [203, 142, 132],
  [200, 182, 132, 206, 186, 142],
  [201, 206, 134, 126, 122, 140, 142, 132],
  [206, 140, 134, 126, 122, 132, 142],
  [140, 122, 134, 126, 132, 318],
  [122, 126, 132, 134, 318],
  [107, 366, 360, 380],
  [105, 300, 318],
  [114, 300, 318, 366, 360, 380],
  [126, 132, 318, 134],
  [132, 318, 134],
  [318, 134],
  [319],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 260 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])) else (if i < 300 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []) else (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 3, 0, 1),
  (1, 3, 0, 5),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 10),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 0, 14),
  (1, 3, 1, 2),
  (1, 3, 1, 7),
  (1, 3, 1, 9),
  (1, 3, 2, 5),
  (1, 3, 2, 6),
  (1, 3, 2, 8),
  (1, 3, 2, 10),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 14)
]

def keysAtPart1 : Array (Key) := #[
  (1, 3, 5, 7),
  (1, 3, 5, 9),
  (1, 3, 5, 12),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 9),
  (1, 3, 7, 8),
  (1, 3, 7, 10),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 14),
  (1, 3, 8, 9),
  (1, 3, 8, 12),
  (1, 3, 9, 10),
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 9, 14),
  (1, 3, 12, 13),
  (1, 4, 0, 1),
  (1, 4, 0, 3)
]

def keysAtPart2 : Array (Key) := #[
  (1, 4, 0, 6),
  (1, 4, 0, 10),
  (1, 4, 0, 11),
  (1, 4, 0, 14),
  (1, 4, 1, 3),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 13),
  (1, 4, 1, 14),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 11)
]

def keysAtPart3 : Array (Key) := #[
  (1, 4, 6, 13),
  (1, 4, 7, 8),
  (1, 4, 7, 10),
  (1, 4, 7, 11),
  (1, 4, 7, 14),
  (1, 4, 8, 9),
  (1, 4, 8, 11),
  (1, 4, 8, 13),
  (1, 4, 8, 14),
  (1, 4, 9, 10),
  (1, 4, 10, 11),
  (1, 4, 10, 13),
  (1, 4, 10, 14),
  (1, 4, 11, 13),
  (1, 4, 11, 14),
  (1, 4, 13, 14),
  (1, 6, 1, 2),
  (1, 6, 1, 4),
  (1, 6, 1, 7),
  (1, 6, 1, 8)
]

def keysAtPart4 : Array (Key) := #[
  (1, 6, 1, 9),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 1, 13),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 7),
  (1, 6, 2, 10),
  (1, 6, 2, 11),
  (1, 6, 2, 13),
  (1, 6, 3, 4),
  (1, 6, 3, 7),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 13),
  (1, 6, 4, 5),
  (1, 6, 4, 7),
  (1, 6, 4, 10)
]

def keysAtPart5 : Array (Key) := #[
  (1, 6, 4, 11),
  (1, 6, 4, 13),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 7, 8),
  (1, 6, 7, 10),
  (1, 6, 7, 11),
  (1, 6, 7, 12),
  (1, 6, 7, 13),
  (1, 6, 8, 10),
  (1, 6, 8, 11),
  (1, 6, 8, 13),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 13),
  (1, 6, 10, 11),
  (1, 6, 10, 12)
]

def keysAtPart6 : Array (Key) := #[
  (1, 6, 10, 13),
  (1, 6, 11, 12),
  (1, 6, 12, 13),
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 7),
  (1, 8, 3, 12),
  (1, 8, 3, 14),
  (1, 8, 4, 6),
  (1, 8, 4, 7),
  (1, 8, 4, 9),
  (1, 8, 4, 10),
  (1, 8, 4, 11),
  (1, 8, 4, 12),
  (1, 8, 4, 14),
  (1, 8, 6, 7),
  (1, 8, 6, 9),
  (1, 8, 6, 10),
  (1, 8, 6, 11),
  (1, 8, 6, 12)
]

def keysAtPart7 : Array (Key) := #[
  (1, 8, 7, 9),
  (1, 8, 7, 12),
  (1, 8, 9, 10),
  (1, 8, 9, 12),
  (1, 8, 9, 14),
  (1, 8, 10, 12),
  (1, 8, 10, 14),
  (1, 8, 11, 14),
  (1, 8, 12, 14),
  (1, 10, 0, 4),
  (1, 10, 0, 8),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 9),
  (1, 10, 4, 11),
  (1, 10, 4, 13),
  (1, 10, 7, 8),
  (1, 10, 7, 11)
]

def keysAtPart8 : Array (Key) := #[
  (1, 10, 7, 12),
  (1, 10, 8, 9),
  (1, 10, 8, 12),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 11, 12),
  (1, 10, 12, 13),
  (1, 11, 0, 1),
  (1, 11, 0, 6),
  (1, 11, 0, 7),
  (1, 11, 0, 9),
  (1, 11, 0, 10),
  (1, 11, 0, 12),
  (1, 11, 0, 14),
  (1, 11, 1, 8),
  (1, 11, 1, 13),
  (1, 11, 6, 8),
  (1, 11, 6, 13),
  (1, 11, 7, 8),
  (1, 11, 7, 13)
]

def keysAtPart9 : Array (Key) := #[
  (1, 11, 8, 9),
  (1, 11, 8, 10),
  (1, 11, 8, 12),
  (1, 11, 8, 14),
  (1, 11, 9, 13),
  (1, 11, 10, 13),
  (1, 11, 12, 13),
  (1, 11, 13, 14),
  (1, 12, 0, 3),
  (1, 12, 0, 11),
  (1, 12, 1, 3),
  (1, 12, 1, 7),
  (1, 12, 1, 11),
  (1, 12, 1, 13),
  (1, 12, 1, 14),
  (1, 12, 3, 7),
  (1, 12, 3, 8),
  (1, 12, 3, 9),
  (1, 12, 3, 10),
  (1, 12, 3, 11)
]

def keysAtPart10 : Array (Key) := #[
  (1, 12, 3, 13),
  (1, 12, 3, 14),
  (1, 12, 7, 8),
  (1, 12, 7, 10),
  (1, 12, 7, 11),
  (1, 12, 7, 14),
  (1, 12, 8, 9),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 9, 11),
  (1, 12, 9, 14),
  (1, 12, 10, 11),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 11, 13),
  (1, 12, 11, 14),
  (1, 12, 13, 14),
  (1, 14, 2, 3),
  (1, 14, 2, 5)
]

def keysAtPart11 : Array (Key) := #[
  (1, 14, 2, 8),
  (1, 14, 2, 10),
  (1, 14, 2, 11),
  (1, 14, 2, 13),
  (1, 14, 3, 4),
  (1, 14, 3, 7),
  (1, 14, 3, 8),
  (1, 14, 3, 9),
  (1, 14, 3, 10),
  (1, 14, 3, 12),
  (1, 14, 4, 5),
  (1, 14, 4, 8),
  (1, 14, 4, 10),
  (1, 14, 4, 11),
  (1, 14, 4, 13),
  (1, 14, 5, 7),
  (1, 14, 5, 8),
  (1, 14, 5, 9),
  (1, 14, 5, 10),
  (1, 14, 5, 12)
]

def keysAtPart12 : Array (Key) := #[
  (1, 14, 7, 8),
  (1, 14, 7, 11),
  (1, 14, 7, 13),
  (1, 14, 8, 9),
  (1, 14, 8, 10),
  (1, 14, 8, 11),
  (1, 14, 8, 12),
  (1, 14, 8, 13),
  (1, 14, 9, 10),
  (1, 14, 9, 11),
  (1, 14, 9, 13),
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (1, 14, 10, 13),
  (1, 14, 11, 12),
  (1, 14, 12, 13),
  (2, 1301, 0, 0),
  (2, 21718, 0, 0),
  (2, 21204, 0, 0),
  (2, 12949, 0, 0)
]

def keysAtPart13 : Array (Key) := #[
  (2, 6039, 0, 0),
  (2, 22222, 0, 0),
  (2, 1174, 0, 0),
  (2, 21716, 0, 0),
  (2, 18142, 0, 0),
  (2, 8853, 0, 0),
  (2, 25365, 0, 0),
  (2, 4948, 0, 0),
  (2, 2837, 0, 0),
  (2, 6812, 0, 0),
  (2, 4764, 0, 0),
  (2, 6804, 0, 0),
  (2, 2708, 0, 0),
  (2, 21078, 0, 0),
  (2, 4820, 0, 0),
  (2, 18335, 0, 0),
  (2, 10509, 0, 0),
  (2, 6428, 0, 0),
  (2, 7710, 0, 0),
  (2, 653, 0, 0)
]

def keysAtPart14 : Array (Key) := #[
  (2, 24270, 0, 0),
  (2, 21332, 0, 0),
  (2, 540, 0, 0),
  (2, 29589, 0, 0),
  (2, 20629, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 220 then (if i < 180 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))) else (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(269, 376), (277, 378), (206, 0)],
  [(190, 367), (192, 383), (260, 0)],
  [(286, 363), (285, 360), (188, 367), (189, 383), (260, 0)],
  [(287, 386), (193, 363), (200, 367), (208, 377), (215, 383), (259, 0)],
  [(131, 249), (137, 253), (142, 259), (145, 265), (146, 269), (273, 0)],
  [(227, 427), (237, 431), (243, 437), (248, 441), (249, 443), (250, 447), (258, 0)],
  [(229, 427), (239, 431), (246, 437), (252, 441), (254, 443), (255, 447), (258, 0)],
  [(224, 427), (230, 431), (231, 437), (232, 441), (233, 443), (234, 447), (258, 0)],
  [(277, 322), (159, 315), (163, 319), (270, 0)],
  [(2, 91), (14, 95), (24, 107), (25, 109), (268, 0)],
  [(289, 261), (273, 264), (264, 254), (141, 0)],
  [(289, 261), (123, 249), (124, 253), (125, 255), (126, 265), (127, 269), (257, 0)],
  [(46, 123), (52, 127), (58, 133), (61, 135), (65, 139), (66, 143), (67, 147), (68, 149), (256, 0)],
  [(297, 137), (38, 123), (39, 127), (40, 133), (41, 141), (42, 143), (43, 149), (265, 0)],
  [(297, 137), (265, 140), (62, 135), (69, 139), (256, 0)],
  [(218, 427), (219, 431), (220, 437), (221, 441), (222, 443), (223, 447), (258, 0)],
  [(191, 363), (195, 367), (202, 377), (203, 381), (204, 383), (205, 389), (259, 0)],
  [(290, 439), (291, 445), (292, 429), (300, 425), (301, 375), (260, 366), (286, 363), (188, 361), (196, 377), (197, 379), (198, 381), (293, 0)],
  [(290, 439), (291, 445), (292, 429), (300, 425), (301, 375), (302, 382), (286, 363), (189, 361), (210, 379), (212, 381), (277, 0)],
  [(167, 333), (168, 343), (169, 345), (170, 349), (171, 351), (172, 355), (173, 359), (276, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(174, 333), (176, 343), (178, 345), (180, 349), (181, 351), (182, 355), (183, 359), (276, 0)],
  [(175, 333), (177, 343), (179, 345), (184, 349), (185, 351), (186, 355), (187, 359), (276, 0)],
  [(289, 261), (297, 137), (298, 121), (128, 249), (135, 255), (299, 122), (262, 138), (47, 0)],
  [(290, 439), (228, 427), (238, 431), (244, 437), (251, 443), (253, 447), (263, 0)],
  [(289, 261), (296, 247), (297, 137), (298, 121), (257, 264), (264, 258), (143, 0)],
  [(290, 439), (291, 445), (292, 429), (300, 425), (308, 441), (196, 367), (207, 383), (208, 387), (209, 389), (260, 0)],
  [(289, 261), (290, 439), (291, 445), (292, 429), (296, 247), (300, 425), (308, 441), (310, 377), (301, 375), (278, 360), (188, 367), (189, 383), (260, 0)],
  [(310, 377), (311, 386), (193, 363), (200, 367), (213, 381), (215, 383), (259, 0)],
  [(84, 185), (90, 189), (92, 197), (93, 199), (96, 207), (266, 0)],
  [(77, 183), (90, 187), (97, 191), (98, 195), (99, 201), (100, 203), (101, 207), (267, 0)],
  [(314, 189), (85, 185), (102, 195), (103, 197), (104, 199), (105, 205), (106, 207), (194, 363), (201, 367), (214, 381), (216, 383), (283, 0)],
  [(82, 183), (95, 187), (105, 191), (110, 195), (119, 201), (121, 203), (122, 207), (267, 0)],
  [(76, 183), (84, 187), (85, 191), (86, 195), (87, 201), (88, 203), (89, 207), (267, 0)],
  [(314, 189), (316, 205), (317, 185), (194, 363), (201, 367), (209, 377), (211, 379), (214, 381), (216, 383), (217, 387), (284, 0)],
  [(268, 108), (294, 103), (12, 93), (21, 101), (33, 111), (34, 115), (35, 117), (36, 119), (279, 0)],
  [(297, 137), (298, 121), (319, 106), (26, 105), (31, 109), (272, 0)],
  [(10, 93), (13, 101), (14, 103), (15, 107), (16, 111), (17, 115), (18, 117), (19, 119), (279, 0)],
  [(297, 137), (298, 121), (149, 301), (153, 315), (155, 319), (321, 95), (320, 90), (3, 105), (5, 109), (272, 0)],
  [(0, 93), (1, 101), (2, 103), (4, 107), (6, 111), (7, 115), (8, 117), (9, 119), (279, 0)],
  [(130, 249), (136, 253), (140, 255), (144, 269), (309, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(289, 261), (296, 247), (152, 301), (162, 317), (165, 323), (166, 327), (128, 253), (129, 255), (130, 259), (132, 263), (133, 265), (134, 269), (304, 331), (305, 347), (306, 357), (280, 0)],
  [(289, 261), (296, 247), (149, 301), (154, 317), (156, 323), (157, 327), (128, 253), (129, 255), (130, 259), (132, 263), (133, 265), (134, 269), (304, 331), (305, 347), (306, 357), (280, 0)],
  [(308, 441), (226, 427), (236, 431), (240, 435), (245, 443), (247, 447), (281, 0)],
  [(290, 439), (291, 445), (292, 429), (300, 425), (308, 441), (327, 437), (260, 366), (310, 377), (188, 361), (198, 381), (270, 0)],
  [(209, 377), (318, 194), (315, 191), (78, 183), (91, 187), (107, 197), (108, 201), (109, 203), (111, 207), (274, 0)],
  [(297, 137), (49, 123), (55, 127), (60, 133), (71, 141), (73, 143), (75, 149), (265, 0)],
  [(327, 437), (329, 389), (134, 249), (144, 259), (147, 263), (148, 265), (312, 0)],
  [(296, 247), (297, 137), (298, 121), (327, 437), (329, 389), (330, 147), (331, 269), (324, 259), (295, 252), (138, 263), (139, 265), (312, 0)],
  [(308, 441), (327, 437), (225, 427), (235, 431), (241, 443), (242, 447), (258, 0)],
  [(330, 147), (152, 301), (160, 315), (164, 319), (321, 95), (323, 91), (320, 0)],
  [(330, 147), (321, 95), (323, 91), (320, 0)],
  [(290, 439), (291, 445), (292, 429), (300, 425), (308, 441), (327, 437), (329, 389), (330, 147), (333, 435), (334, 325), (335, 300), (322, 309), (301, 375), (150, 317), (151, 323), (288, 380), (303, 386), (213, 0)],
  [(329, 389), (193, 363), (200, 367), (208, 377), (213, 381), (215, 383), (259, 0)],
  [(308, 441), (327, 437), (329, 389), (333, 435), (337, 387), (153, 309), (158, 317), (159, 323), (160, 325), (303, 0)],
  [(297, 137), (338, 315), (265, 142), (336, 134), (63, 0)],
  [(78, 183), (91, 187), (102, 191), (107, 197), (108, 201), (109, 203), (111, 207), (274, 0)],
  [(314, 189), (317, 185), (330, 147), (340, 195), (81, 183), (94, 187), (113, 197), (116, 199), (118, 201), (275, 0)],
  [(314, 189), (317, 185), (330, 147), (340, 195), (341, 203), (267, 190), (103, 197), (104, 199), (275, 0)],
  [(314, 189), (317, 185), (112, 197), (115, 199), (266, 0)],
  [(314, 189), (317, 185), (313, 187), (343, 201), (342, 182), (79, 197), (80, 199), (266, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(314, 189), (317, 185), (330, 147), (340, 195), (339, 148), (74, 143), (313, 187), (344, 206), (83, 183), (114, 197), (117, 199), (120, 201), (275, 0)],
  [(330, 147), (345, 140), (69, 139), (70, 143), (72, 149), (256, 0)],
  [(290, 439), (291, 445), (292, 429), (300, 425), (308, 441), (327, 437), (329, 389), (333, 435), (337, 387), (15, 95), (26, 105), (31, 109), (32, 115), (310, 377), (286, 363), (271, 0)],
  [(338, 315), (11, 93), (20, 101), (23, 103), (26, 107), (27, 111), (28, 115), (29, 117), (30, 119), (279, 0)],
  [(290, 439), (291, 445), (292, 429), (300, 425), (308, 441), (327, 437), (329, 389), (333, 435), (337, 387), (338, 315), (348, 105), (347, 107), (310, 377), (286, 363), (321, 95), (271, 108), (12, 93), (21, 101), (25, 103), (33, 111), (35, 117), (36, 119), (279, 0)],
  [(289, 261), (290, 439), (291, 445), (292, 429), (296, 247), (300, 425), (308, 441), (327, 437), (329, 389), (330, 147), (333, 435), (337, 387), (338, 315), (346, 122), (310, 377), (331, 269), (286, 363), (48, 143), (50, 149), (324, 259), (332, 248), (307, 253), (129, 255), (133, 265), (325, 325), (326, 309), (328, 382), (189, 361), (199, 367), (212, 381), (269, 322), (347, 107), (151, 301), (323, 91), (349, 114), (22, 101), (37, 117), (261, 0)],
  [(297, 137), (298, 121), (330, 147), (333, 435), (350, 126), (44, 123), (53, 141), (54, 143), (56, 149), (332, 248), (282, 308), (326, 0)],
  [(289, 261), (290, 439), (291, 445), (292, 429), (296, 247), (300, 425), (308, 441), (327, 437), (329, 389), (330, 147), (333, 435), (337, 387), (338, 315), (351, 132), (310, 377), (331, 269), (286, 363), (59, 143), (324, 259), (332, 248), (128, 253), (129, 255), (133, 265), (325, 325), (326, 309), (328, 382), (189, 361), (199, 367), (212, 381), (269, 322), (347, 107), (151, 301), (323, 91), (349, 114), (22, 101), (37, 117), (261, 0)],
  [(308, 441), (327, 437), (329, 389), (333, 435), (337, 387), (155, 309), (161, 317), (163, 323), (164, 325), (303, 0)],
  [(353, 319), (352, 134), (45, 123), (51, 127), (57, 133), (62, 141), (64, 149), (339, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 325 then (if i < 305 then hintsAtPart0[i-285]?.getD [] else hintsAtPart1[i-305]?.getD []) else (if i < 345 then hintsAtPart2[i-325]?.getD [] else hintsAtPart3[i-345]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (285+i)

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
theorem allSeedsChunk272 : (List.range' 272 13).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 285) : testSeed i = true := by
  have partition : List.range 285 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 13) := by decide +kernel
  have all : (List.range 285).all testSeed = true := by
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
theorem allRupChunk60 : (List.range' 60 10).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 70) : testRup i = true := by
  have partition : List.range 70 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 10) := by decide +kernel
  have all : (List.range 70).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 285 354 allSeeds
  · intro j lo hi
    have check := allRup (j-285) (by omega)
    have e : 285+(j-285) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29903_aux

theorem PEqualNP.Outside.L_lib_29903 :
    let N : List (List ℕ) := [[7, 8], [9, 10], [3, 4], [4, 11], [5, 12], [6, 13], [0, 14], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [4, 5], [5, 6], [0, 6], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29903_aux.verified M hM
