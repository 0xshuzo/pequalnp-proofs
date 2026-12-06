import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30678_aux
def base : List (List ℕ) := [[3, 14], [10, 11, 20], [12, 13], [4, 15], [5, 16], [6, 7], [17, 18], [8, 9], [9, 19], [1, 20], [11, 21], [0, 2], [0, 3, 13], [0, 3], [3, 4], [4, 5], [5, 6], [7, 8, 18], [7, 8], [9, 10], [10, 11], [2, 11]]
def n : ℕ := 22
def s : ℕ := 0
def t : ℕ := 1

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
  [133, 135],
  [133, 137],
  [133, 143],
  [133, 145],
  [133, 147],
  [133, 149],
  [133, 151],
  [133, 153],
  [133, 157],
  [133, 159],
  [133, 165],
  [133, 167],
  [133, 169],
  [133, 171],
  [133, 173],
  [133, 175],
  [135, 143],
  [135, 147],
  [135, 151],
  [135, 155]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [135, 161],
  [135, 173],
  [137, 143],
  [137, 147],
  [137, 151],
  [137, 155],
  [137, 161],
  [137, 173],
  [143, 145],
  [143, 149],
  [143, 153],
  [143, 157],
  [143, 159],
  [143, 165],
  [143, 167],
  [143, 171],
  [143, 175],
  [145, 151],
  [145, 155],
  [145, 157]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [145, 159],
  [145, 161],
  [145, 173],
  [147, 149],
  [147, 153],
  [147, 157],
  [147, 159],
  [147, 161],
  [147, 165],
  [147, 167],
  [147, 169],
  [147, 171],
  [147, 175],
  [149, 151],
  [149, 155],
  [149, 159],
  [149, 161],
  [149, 167],
  [149, 173],
  [151, 153]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [151, 157],
  [151, 159],
  [151, 161],
  [151, 165],
  [151, 167],
  [151, 169],
  [151, 171],
  [151, 175],
  [153, 155],
  [153, 159],
  [153, 161],
  [153, 167],
  [153, 173],
  [155, 157],
  [155, 159],
  [155, 165],
  [155, 167],
  [155, 169],
  [155, 171],
  [155, 175]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [157, 159],
  [157, 161],
  [157, 173],
  [159, 161],
  [159, 165],
  [159, 167],
  [159, 169],
  [159, 173],
  [159, 175],
  [161, 165],
  [161, 167],
  [161, 169],
  [161, 171],
  [161, 173],
  [161, 175],
  [165, 167],
  [165, 173],
  [167, 169],
  [167, 173],
  [167, 175]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [169, 173],
  [171, 173],
  [173, 175],
  [221, 223],
  [221, 225],
  [221, 227],
  [221, 237],
  [221, 239],
  [221, 241],
  [221, 245],
  [221, 247],
  [221, 251],
  [221, 255],
  [221, 257],
  [221, 259],
  [221, 261],
  [221, 263],
  [223, 229],
  [223, 243],
  [223, 245]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [223, 249],
  [223, 253],
  [223, 261],
  [225, 229],
  [225, 243],
  [225, 245],
  [225, 249],
  [225, 253],
  [225, 261],
  [227, 229],
  [227, 243],
  [227, 249],
  [227, 253],
  [229, 237],
  [229, 239],
  [229, 241],
  [229, 243],
  [229, 245],
  [229, 247],
  [229, 251]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [229, 253],
  [229, 255],
  [229, 257],
  [229, 259],
  [229, 261],
  [229, 263],
  [237, 243],
  [237, 245],
  [237, 249],
  [237, 253],
  [237, 261],
  [239, 243],
  [239, 245],
  [239, 247],
  [239, 249],
  [239, 253],
  [239, 255],
  [239, 257],
  [239, 261],
  [241, 243]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [241, 249],
  [241, 253],
  [243, 245],
  [243, 247],
  [243, 249],
  [243, 251],
  [243, 255],
  [243, 257],
  [243, 259],
  [243, 261],
  [243, 263],
  [245, 247],
  [245, 249],
  [245, 253],
  [245, 255],
  [245, 259],
  [245, 261],
  [247, 249],
  [247, 253],
  [247, 257]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [247, 261],
  [249, 251],
  [249, 253],
  [249, 255],
  [249, 257],
  [249, 259],
  [249, 261],
  [249, 263],
  [251, 253],
  [253, 255],
  [253, 257],
  [253, 259],
  [253, 261],
  [253, 263],
  [255, 257],
  [255, 261],
  [257, 261],
  [259, 261],
  [309, 311],
  [309, 313]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [309, 315],
  [309, 319],
  [309, 329],
  [309, 335],
  [309, 339],
  [309, 343],
  [309, 345],
  [309, 347],
  [309, 351],
  [311, 317],
  [311, 321],
  [311, 331],
  [311, 333],
  [311, 337],
  [311, 341],
  [311, 349],
  [313, 317],
  [313, 321],
  [313, 331],
  [313, 333]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [313, 337],
  [313, 341],
  [313, 349],
  [315, 317],
  [315, 321],
  [315, 331],
  [315, 333],
  [315, 337],
  [315, 341],
  [315, 349],
  [317, 319],
  [317, 329],
  [317, 333],
  [317, 335],
  [317, 339],
  [317, 343],
  [317, 345],
  [317, 347],
  [317, 349],
  [317, 351]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [319, 321],
  [319, 331],
  [319, 333],
  [319, 337],
  [319, 341],
  [319, 349],
  [321, 329],
  [321, 335],
  [321, 339],
  [321, 343],
  [321, 345],
  [321, 347],
  [321, 349],
  [321, 351],
  [329, 331],
  [329, 333],
  [329, 337],
  [329, 341],
  [329, 349],
  [331, 333]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [331, 335],
  [331, 339],
  [331, 343],
  [331, 345],
  [331, 347],
  [331, 349],
  [331, 351],
  [333, 335],
  [333, 339],
  [333, 343],
  [333, 347],
  [333, 349],
  [333, 351],
  [335, 337],
  [335, 341],
  [335, 345],
  [337, 339],
  [337, 343],
  [337, 345],
  [337, 347]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [337, 349],
  [337, 351],
  [339, 341],
  [339, 349],
  [341, 343],
  [341, 345],
  [341, 347],
  [341, 349],
  [341, 351],
  [343, 345],
  [343, 349],
  [345, 349],
  [347, 349],
  [349, 351],
  [441, 443],
  [443, 445],
  [443, 447],
  [443, 449],
  [443, 451],
  [443, 455]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [443, 459],
  [443, 465],
  [443, 467],
  [443, 469],
  [443, 471],
  [443, 473],
  [443, 481],
  [491, 493],
  [491, 497],
  [491, 501],
  [491, 505],
  [491, 509],
  [491, 513],
  [491, 517],
  [491, 519],
  [491, 521],
  [491, 523],
  [491, 527],
  [493, 495],
  [493, 499]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [493, 505],
  [493, 509],
  [493, 511],
  [493, 515],
  [493, 525],
  [493, 527],
  [495, 497],
  [495, 501],
  [495, 505],
  [495, 511],
  [495, 513],
  [495, 517],
  [495, 519],
  [495, 521],
  [495, 523],
  [495, 527],
  [497, 499],
  [497, 505],
  [497, 509],
  [497, 511]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [497, 515],
  [497, 525],
  [497, 527],
  [499, 501],
  [499, 505],
  [499, 513],
  [499, 517],
  [499, 521],
  [499, 523],
  [499, 527],
  [501, 505],
  [501, 509],
  [501, 511],
  [501, 515],
  [501, 525],
  [501, 527],
  [503, 505],
  [503, 527],
  [505, 509],
  [505, 511]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [505, 513],
  [505, 515],
  [505, 517],
  [505, 519],
  [505, 521],
  [505, 523],
  [505, 525],
  [505, 527],
  [509, 511],
  [509, 513],
  [509, 517],
  [509, 521],
  [509, 523],
  [509, 525],
  [509, 527],
  [511, 513],
  [511, 515],
  [511, 517],
  [511, 521],
  [511, 523]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [511, 525],
  [511, 527],
  [513, 515],
  [513, 517],
  [513, 525],
  [513, 527],
  [515, 517],
  [515, 519],
  [515, 521],
  [515, 523],
  [515, 527],
  [517, 525],
  [517, 527],
  [519, 525],
  [519, 527],
  [521, 525],
  [521, 527],
  [523, 525],
  [523, 527],
  [525, 527]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [581, 591],
  [581, 595],
  [581, 613],
  [583, 585],
  [583, 591],
  [583, 593],
  [583, 595],
  [583, 597],
  [583, 601],
  [583, 603],
  [583, 605],
  [583, 613],
  [585, 587],
  [585, 591],
  [585, 595],
  [585, 597],
  [585, 613],
  [587, 591],
  [587, 593],
  [587, 595]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [587, 597],
  [587, 601],
  [587, 603],
  [587, 605],
  [587, 613],
  [589, 595],
  [591, 593],
  [591, 595],
  [591, 597],
  [591, 601],
  [591, 603],
  [591, 605],
  [591, 609],
  [593, 595],
  [593, 597],
  [593, 601],
  [593, 603],
  [593, 613],
  [595, 597],
  [595, 601]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [595, 603],
  [595, 605],
  [595, 607],
  [595, 609],
  [595, 611],
  [595, 613],
  [595, 615],
  [597, 601],
  [597, 603],
  [597, 605],
  [597, 609],
  [597, 613],
  [601, 603],
  [601, 605],
  [601, 613],
  [603, 605],
  [603, 609],
  [603, 613],
  [605, 613],
  [609, 613]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [661, 663],
  [661, 665],
  [661, 673],
  [661, 675],
  [661, 677],
  [661, 679],
  [661, 681],
  [661, 683],
  [661, 687],
  [661, 693],
  [661, 695],
  [661, 697],
  [661, 699],
  [661, 701],
  [661, 703],
  [663, 679],
  [663, 683],
  [663, 689],
  [663, 701],
  [665, 675]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [665, 679],
  [665, 683],
  [665, 689],
  [665, 701],
  [673, 675],
  [673, 679],
  [673, 683],
  [673, 685],
  [673, 689],
  [673, 693],
  [673, 701],
  [675, 683],
  [675, 685],
  [675, 687],
  [675, 689],
  [675, 693],
  [675, 701],
  [675, 703],
  [677, 679],
  [677, 683]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [677, 689],
  [677, 701],
  [679, 681],
  [679, 687],
  [679, 689],
  [679, 693],
  [679, 695],
  [679, 697],
  [679, 699],
  [679, 703],
  [681, 683],
  [681, 689],
  [681, 701],
  [683, 687],
  [683, 689],
  [683, 693],
  [683, 695],
  [683, 697],
  [683, 699],
  [683, 703]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [685, 687],
  [685, 695],
  [687, 689],
  [687, 693],
  [687, 701],
  [689, 693],
  [689, 695],
  [689, 697],
  [689, 699],
  [689, 701],
  [689, 703],
  [693, 695],
  [693, 701],
  [695, 701],
  [697, 701],
  [699, 701],
  [701, 703],
  [881, 883],
  [883, 889],
  [883, 893]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [883, 897],
  [883, 905],
  [883, 909],
  [883, 913],
  [883, 915],
  [883, 917],
  [883, 919],
  [883, 923],
  [925, 927],
  [927, 931],
  [927, 933],
  [927, 935],
  [927, 937],
  [927, 939],
  [927, 941],
  [927, 943],
  [927, 949],
  [927, 951],
  [927, 953],
  [927, 955]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [927, 957],
  [927, 959],
  [927, 961],
  [927, 963],
  [927, 965],
  [931, 951],
  [935, 951],
  [939, 951],
  [943, 951],
  [949, 951],
  [951, 955],
  [440, 444, 446, 448, 450, 454, 458, 464, 466, 468, 470, 472, 480],
  [492, 496, 500, 504, 508, 510, 512, 516, 518, 520, 522, 526],
  [926, 930, 934, 938, 942, 948, 954],
  [924, 930, 932, 934, 936, 938, 940, 942, 948, 950, 952, 954, 956, 958, 960, 962, 964],
  [132, 142, 144, 146, 150, 154, 158, 160, 164, 168, 172],
  [220, 228, 238, 242, 246, 248, 252, 254, 260],
  [222, 228, 236, 238, 242, 252, 254, 256, 258, 260, 490, 494, 504, 508, 510, 512, 514, 526],
  [660, 674, 678, 682, 686, 688, 694, 700],
  [582, 586, 590, 594, 596, 600, 602, 612]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [132, 142, 146, 150, 154, 158, 160, 166, 172],
  [220, 228, 238, 242, 244, 248, 252, 256, 260],
  [308, 316, 320, 330, 334, 336, 340, 342, 348],
  [308, 316, 320, 330, 332, 336, 340, 344, 348],
  [220, 228, 244, 248, 252, 254, 256, 310, 312, 314, 318, 328, 330, 334, 338, 346, 348, 350],
  [492, 496, 500, 504, 510, 512, 516, 520, 522, 524, 526],
  [590, 594, 596, 600, 602, 612, 662, 664, 672, 674, 676, 680, 686, 692, 694, 696, 698, 702],
  [222, 236, 238, 240, 242, 254, 256, 258, 260, 490, 492, 494, 508, 510, 512, 514, 516, 526],
  [310, 312, 328, 334, 342, 346, 348, 350, 580, 582, 584, 586, 594, 596, 600, 602, 604, 608],
  [580, 582, 584, 586, 588, 590, 592, 596, 600, 602, 604, 606, 608, 610, 612, 614, 926, 950],
  [134, 136, 144, 148, 152, 156, 158, 164, 166, 170, 174, 582, 586, 590, 594, 600, 608, 612],
  [132, 142, 144, 146, 148, 150, 154, 156, 160, 164, 166, 168, 172],
  [132, 142, 156, 160, 164, 222, 224, 226, 236, 238, 240, 242, 246, 254, 256, 258, 260, 262],
  [310, 316, 320, 330, 336, 340, 342, 344, 346, 490, 494, 498, 504, 508, 510, 514, 524, 526],
  [134, 136, 142, 144, 146, 148, 150, 152, 158, 164, 166, 168, 170, 172, 174, 594, 596, 600],
  [220, 228, 242, 246, 248, 252, 254, 310, 312, 314, 318, 328, 332, 338, 344, 346, 348, 350],
  [582, 586, 590, 594, 596, 602, 612],
  [222, 224, 226, 236, 238, 240, 242, 244, 250, 252, 254, 256, 258, 260, 262, 660, 686, 688],
  [222, 224, 228, 236, 238, 240, 246, 252, 254, 256, 258, 260, 262, 582, 594, 596, 600, 602],
  [596, 600, 602, 662, 664, 672, 674, 676, 678, 680, 682, 686, 692, 694, 696, 698, 700, 702]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [660, 674, 678, 682, 684, 688, 692, 700],
  [492, 496, 500, 504, 508, 512, 516, 520, 522, 526],
  [490, 492, 496, 500, 504, 508, 510, 512, 514, 516, 518, 522, 524, 526],
  [222, 224, 226, 236, 238, 240, 246, 250, 254, 256, 258, 260, 262, 660, 682, 684, 688, 692],
  [220, 228, 242, 246, 248, 252, 256, 260, 310, 312, 314, 318, 328, 332, 338, 342, 346, 350],
  [132, 142, 150, 154, 158, 160, 164, 172, 222, 224, 226, 236, 240, 244, 254, 256, 258, 262],
  [490, 492, 494, 496, 498, 500, 502, 508, 510, 512, 514, 516, 518, 520, 522, 524, 526, 882],
  [880, 888, 892, 896, 904, 908, 912, 914, 916, 918, 922],
  [442, 490, 492, 494, 496, 498, 500, 502, 504, 508, 510, 512, 514, 516, 518, 520, 522, 524],
  [605],
  [700, 698, 674, 678, 682, 692, 694, 600, 602, 596, 664, 662, 676, 680, 686, 696, 672],
  [593],
  [673],
  [699, 686, 700, 682, 678, 694, 674],
  [686, 664, 700, 682, 678, 694, 692, 600, 602, 596, 662, 676, 680, 674],
  [687],
  [688, 660, 700, 682, 678, 674],
  [443],
  [527],
  [491, 516, 510, 512, 492, 504, 524]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [149],
  [582, 586, 590, 594, 600, 612, 144, 152, 156, 158, 164, 166, 170, 174, 134, 136],
  [499, 522, 510, 512, 516, 524, 504],
  [509],
  [583, 600, 146, 142, 136, 152, 158, 164, 166, 168, 170, 172, 174, 134, 150, 144],
  [689, 596, 602, 600],
  [951],
  [175],
  [153, 150, 146, 142, 158, 144, 164, 168, 172],
  [155, 150, 600, 596, 144, 142, 158, 164, 168, 172, 146, 926],
  [586, 612, 600, 582, 596, 590, 926, 602],
  [161, 594, 142, 596, 158, 164, 144, 168, 170, 172, 146, 134, 150, 600],
  [594, 134, 142, 596, 158, 164, 168, 170, 172, 146, 144, 150, 600, 154],
  [595, 926],
  [135, 154, 146, 142, 144, 158, 150, 164, 168, 172],
  [150, 172, 146, 142, 158, 164, 168, 144, 596, 600, 926],
  [679, 680, 602, 600, 590, 612, 594, 674, 696, 662, 676, 692, 694, 596, 664],
  [703],
  [701, 612, 600, 602, 590, 594, 674, 596],
  [345]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [347],
  [311],
  [329],
  [159, 156, 146, 142, 144, 160, 132, 164, 166, 168],
  [601],
  [927],
  [151, 158, 156, 164, 608, 144, 612, 582, 166, 586, 590],
  [158, 156, 144, 164, 612, 582, 166, 586, 590, 142, 168, 146, 596],
  [156, 146, 142, 144, 164, 166, 168, 612, 582, 586, 590, 596],
  [146, 166, 164, 168, 144, 596, 142, 612, 582, 586, 590],
  [166, 142, 164, 612, 582, 586, 590, 168, 596, 144],
  [142, 168, 164, 144, 596, 612, 582, 586, 590],
  [143, 164, 144, 608, 612, 582, 586, 590],
  [164, 144, 612, 582, 586, 590, 596],
  [165],
  [135, 172, 142, 144, 158, 150, 168, 146],
  [171, 172, 144, 156, 150, 146, 168, 166, 142],
  [172, 168, 144, 156, 146, 142, 166, 590, 586, 582, 612, 158],
  [173, 156, 144, 586, 582, 612, 590, 166, 158],
  [153]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [166, 168, 146, 158, 150, 172, 144, 142],
  [168, 150, 144, 172, 158, 146, 142],
  [150, 146, 142, 158, 172, 144],
  [679, 696, 590, 612, 674, 602, 662, 692, 596],
  [664, 676, 590, 612, 596, 674, 662, 696, 692, 694, 680, 602],
  [665],
  [602, 596, 612, 674, 590, 694, 682, 700, 678],
  [603, 134, 144, 166, 156, 170, 136, 158],
  [602, 596, 590, 612, 674, 694, 682, 678],
  [156, 166, 597, 144, 158, 150, 612, 590],
  [157],
  [150, 158, 144, 597],
  [158, 597, 144],
  [597, 144],
  [159],
  [701, 602, 590, 612, 596],
  [694, 682, 590, 612, 674, 144, 602],
  [682, 674, 590, 612, 144, 602],
  [674, 602, 612, 590, 144],
  [257]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [319],
  [317, 248, 246, 220, 260, 228, 242, 252],
  [313],
  [321, 228, 248, 260, 220, 242, 252, 332, 246],
  [339],
  [309, 228, 260, 248, 220, 252, 332, 242, 246],
  [351],
  [133],
  [142, 240, 226, 238, 224, 236, 222, 242, 246, 254, 258, 260, 262],
  [229],
  [251, 238, 246, 254, 252, 242, 260],
  [221, 238, 144, 226, 224, 242, 252, 254, 258, 260, 602, 246],
  [238, 258, 144, 226, 224, 242, 252, 254, 602, 260, 246],
  [661, 602, 596],
  [333, 248, 252, 254, 220, 244],
  [348, 316, 320, 308, 332, 246, 254, 242, 252, 248, 220],
  [239],
  [883],
  [495],
  [496, 492, 500, 510, 512, 518, 516, 504, 522]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [245, 492, 516, 490, 510, 512, 514],
  [223],
  [249, 260, 242, 492, 490, 510, 512, 514, 516],
  [259],
  [221, 492, 242, 260, 490, 510, 512, 514, 516],
  [492, 516, 260, 490, 510, 512, 514, 242],
  [585, 674, 144],
  [341, 608, 584, 602, 596, 586, 580, 582],
  [348, 342, 584, 608, 596, 602, 580, 582, 586],
  [342, 608, 490, 504, 510, 514, 524, 584, 498, 596, 602, 580, 582, 586],
  [591, 584, 504, 510, 514, 524, 490, 498, 596, 602],
  [674, 602, 504, 510, 514, 524, 498, 490, 144],
  [236, 254, 260, 504, 510, 514, 524, 498, 490, 242, 512],
  [237],
  [343],
  [525],
  [515],
  [145, 224, 226, 240, 244, 254, 262],
  [603, 144],
  [317, 242, 246, 254, 252, 248, 220]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [348, 261, 332, 316],
  [349, 490, 498, 504, 510],
  [254, 260, 498, 510, 504, 490, 512],
  [260, 490, 510, 504, 498, 512],
  [490, 498, 504, 510, 512],
  [516, 522, 512, 504, 510],
  [517],
  [261, 348],
  [249],
  [252, 244, 254, 242, 260],
  [675, 246, 260, 224, 254, 250, 262, 226, 240],
  [504, 510, 674, 498, 144],
  [510, 498, 260, 674, 242, 144],
  [511],
  [512, 504],
  [253, 675],
  [225],
  [254, 252, 242, 260],
  [252, 242, 260],
  [499]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [242, 260],
  [505],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 380 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 280 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []))) else (if i < 320 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []))))) else (if i < 560 then (if i < 460 then (if i < 420 then (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []) else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD [])) else (if i < 500 then (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []) else (if i < 520 then rowsAtPart25[i-500]?.getD [] else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])))) else (if i < 660 then (if i < 600 then (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD []) else (if i < 620 then rowsAtPart30[i-600]?.getD [] else (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD []))) else (if i < 700 then (if i < 680 then rowsAtPart33[i-660]?.getD [] else rowsAtPart34[i-680]?.getD []) else (if i < 720 then rowsAtPart35[i-700]?.getD [] else (if i < 740 then rowsAtPart36[i-720]?.getD [] else rowsAtPart37[i-740]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 3, 0, 1),
  (1, 3, 0, 2),
  (1, 3, 0, 5),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 10),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 0, 16),
  (1, 3, 0, 17),
  (1, 3, 0, 18),
  (1, 3, 0, 19),
  (1, 3, 0, 20),
  (1, 3, 0, 21),
  (1, 3, 1, 5),
  (1, 3, 1, 7),
  (1, 3, 1, 9),
  (1, 3, 1, 11)
]

def keysAtPart1 : Array (Key) := #[
  (1, 3, 1, 14),
  (1, 3, 1, 20),
  (1, 3, 2, 5),
  (1, 3, 2, 7),
  (1, 3, 2, 9),
  (1, 3, 2, 11),
  (1, 3, 2, 14),
  (1, 3, 2, 20),
  (1, 3, 5, 6),
  (1, 3, 5, 8),
  (1, 3, 5, 10),
  (1, 3, 5, 12),
  (1, 3, 5, 13),
  (1, 3, 5, 16),
  (1, 3, 5, 17),
  (1, 3, 5, 19),
  (1, 3, 5, 21),
  (1, 3, 6, 9),
  (1, 3, 6, 11),
  (1, 3, 6, 12)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 6, 13),
  (1, 3, 6, 14),
  (1, 3, 6, 20),
  (1, 3, 7, 8),
  (1, 3, 7, 10),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 14),
  (1, 3, 7, 16),
  (1, 3, 7, 17),
  (1, 3, 7, 18),
  (1, 3, 7, 19),
  (1, 3, 7, 21),
  (1, 3, 8, 9),
  (1, 3, 8, 11),
  (1, 3, 8, 13),
  (1, 3, 8, 14),
  (1, 3, 8, 17),
  (1, 3, 8, 20),
  (1, 3, 9, 10)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 9, 14),
  (1, 3, 9, 16),
  (1, 3, 9, 17),
  (1, 3, 9, 18),
  (1, 3, 9, 19),
  (1, 3, 9, 21),
  (1, 3, 10, 11),
  (1, 3, 10, 13),
  (1, 3, 10, 14),
  (1, 3, 10, 17),
  (1, 3, 10, 20),
  (1, 3, 11, 12),
  (1, 3, 11, 13),
  (1, 3, 11, 16),
  (1, 3, 11, 17),
  (1, 3, 11, 18),
  (1, 3, 11, 19),
  (1, 3, 11, 21)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 12, 13),
  (1, 3, 12, 14),
  (1, 3, 12, 20),
  (1, 3, 13, 14),
  (1, 3, 13, 16),
  (1, 3, 13, 17),
  (1, 3, 13, 18),
  (1, 3, 13, 20),
  (1, 3, 13, 21),
  (1, 3, 14, 16),
  (1, 3, 14, 17),
  (1, 3, 14, 18),
  (1, 3, 14, 19),
  (1, 3, 14, 20),
  (1, 3, 14, 21),
  (1, 3, 16, 17),
  (1, 3, 16, 20),
  (1, 3, 17, 18),
  (1, 3, 17, 20),
  (1, 3, 17, 21)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 18, 20),
  (1, 3, 19, 20),
  (1, 3, 20, 21),
  (1, 5, 0, 1),
  (1, 5, 0, 2),
  (1, 5, 0, 3),
  (1, 5, 0, 8),
  (1, 5, 0, 9),
  (1, 5, 0, 10),
  (1, 5, 0, 12),
  (1, 5, 0, 13),
  (1, 5, 0, 15),
  (1, 5, 0, 17),
  (1, 5, 0, 18),
  (1, 5, 0, 19),
  (1, 5, 0, 20),
  (1, 5, 0, 21),
  (1, 5, 1, 4),
  (1, 5, 1, 11),
  (1, 5, 1, 12)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 1, 14),
  (1, 5, 1, 16),
  (1, 5, 1, 20),
  (1, 5, 2, 4),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 14),
  (1, 5, 2, 16),
  (1, 5, 2, 20),
  (1, 5, 3, 4),
  (1, 5, 3, 11),
  (1, 5, 3, 14),
  (1, 5, 3, 16),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 4, 15)
]

def keysAtPart7 : Array (Key) := #[
  (1, 5, 4, 16),
  (1, 5, 4, 17),
  (1, 5, 4, 18),
  (1, 5, 4, 19),
  (1, 5, 4, 20),
  (1, 5, 4, 21),
  (1, 5, 8, 11),
  (1, 5, 8, 12),
  (1, 5, 8, 14),
  (1, 5, 8, 16),
  (1, 5, 8, 20),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 9, 16),
  (1, 5, 9, 17),
  (1, 5, 9, 18),
  (1, 5, 9, 20),
  (1, 5, 10, 11)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 10, 14),
  (1, 5, 10, 16),
  (1, 5, 11, 12),
  (1, 5, 11, 13),
  (1, 5, 11, 14),
  (1, 5, 11, 15),
  (1, 5, 11, 17),
  (1, 5, 11, 18),
  (1, 5, 11, 19),
  (1, 5, 11, 20),
  (1, 5, 11, 21),
  (1, 5, 12, 13),
  (1, 5, 12, 14),
  (1, 5, 12, 16),
  (1, 5, 12, 17),
  (1, 5, 12, 19),
  (1, 5, 12, 20),
  (1, 5, 13, 14),
  (1, 5, 13, 16),
  (1, 5, 13, 18)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 13, 20),
  (1, 5, 14, 15),
  (1, 5, 14, 16),
  (1, 5, 14, 17),
  (1, 5, 14, 18),
  (1, 5, 14, 19),
  (1, 5, 14, 20),
  (1, 5, 14, 21),
  (1, 5, 15, 16),
  (1, 5, 16, 17),
  (1, 5, 16, 18),
  (1, 5, 16, 19),
  (1, 5, 16, 20),
  (1, 5, 16, 21),
  (1, 5, 17, 18),
  (1, 5, 17, 20),
  (1, 5, 18, 20),
  (1, 5, 19, 20),
  (1, 7, 0, 1),
  (1, 7, 0, 2)
]

def keysAtPart10 : Array (Key) := #[
  (1, 7, 0, 3),
  (1, 7, 0, 5),
  (1, 7, 0, 10),
  (1, 7, 0, 13),
  (1, 7, 0, 15),
  (1, 7, 0, 17),
  (1, 7, 0, 18),
  (1, 7, 0, 19),
  (1, 7, 0, 21),
  (1, 7, 1, 4),
  (1, 7, 1, 6),
  (1, 7, 1, 11),
  (1, 7, 1, 12),
  (1, 7, 1, 14),
  (1, 7, 1, 16),
  (1, 7, 1, 20),
  (1, 7, 2, 4),
  (1, 7, 2, 6),
  (1, 7, 2, 11),
  (1, 7, 2, 12)
]

def keysAtPart11 : Array (Key) := #[
  (1, 7, 2, 14),
  (1, 7, 2, 16),
  (1, 7, 2, 20),
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 3, 11),
  (1, 7, 3, 12),
  (1, 7, 3, 14),
  (1, 7, 3, 16),
  (1, 7, 3, 20),
  (1, 7, 4, 5),
  (1, 7, 4, 10),
  (1, 7, 4, 12),
  (1, 7, 4, 13),
  (1, 7, 4, 15),
  (1, 7, 4, 17),
  (1, 7, 4, 18),
  (1, 7, 4, 19),
  (1, 7, 4, 20),
  (1, 7, 4, 21)
]

def keysAtPart12 : Array (Key) := #[
  (1, 7, 5, 6),
  (1, 7, 5, 11),
  (1, 7, 5, 12),
  (1, 7, 5, 14),
  (1, 7, 5, 16),
  (1, 7, 5, 20),
  (1, 7, 6, 10),
  (1, 7, 6, 13),
  (1, 7, 6, 15),
  (1, 7, 6, 17),
  (1, 7, 6, 18),
  (1, 7, 6, 19),
  (1, 7, 6, 20),
  (1, 7, 6, 21),
  (1, 7, 10, 11),
  (1, 7, 10, 12),
  (1, 7, 10, 14),
  (1, 7, 10, 16),
  (1, 7, 10, 20),
  (1, 7, 11, 12)
]

def keysAtPart13 : Array (Key) := #[
  (1, 7, 11, 13),
  (1, 7, 11, 15),
  (1, 7, 11, 17),
  (1, 7, 11, 18),
  (1, 7, 11, 19),
  (1, 7, 11, 20),
  (1, 7, 11, 21),
  (1, 7, 12, 13),
  (1, 7, 12, 15),
  (1, 7, 12, 17),
  (1, 7, 12, 19),
  (1, 7, 12, 20),
  (1, 7, 12, 21),
  (1, 7, 13, 14),
  (1, 7, 13, 16),
  (1, 7, 13, 18),
  (1, 7, 14, 15),
  (1, 7, 14, 17),
  (1, 7, 14, 18),
  (1, 7, 14, 19)
]

def keysAtPart14 : Array (Key) := #[
  (1, 7, 14, 20),
  (1, 7, 14, 21),
  (1, 7, 15, 16),
  (1, 7, 15, 20),
  (1, 7, 16, 17),
  (1, 7, 16, 18),
  (1, 7, 16, 19),
  (1, 7, 16, 20),
  (1, 7, 16, 21),
  (1, 7, 17, 18),
  (1, 7, 17, 20),
  (1, 7, 18, 20),
  (1, 7, 19, 20),
  (1, 7, 20, 21),
  (1, 10, 0, 1),
  (1, 10, 1, 2),
  (1, 10, 1, 3),
  (1, 10, 1, 4),
  (1, 10, 1, 5),
  (1, 10, 1, 7)
]

def keysAtPart15 : Array (Key) := #[
  (1, 10, 1, 9),
  (1, 10, 1, 12),
  (1, 10, 1, 13),
  (1, 10, 1, 14),
  (1, 10, 1, 15),
  (1, 10, 1, 16),
  (1, 10, 1, 20),
  (1, 11, 3, 4),
  (1, 11, 3, 6),
  (1, 11, 3, 8),
  (1, 11, 3, 10),
  (1, 11, 3, 12),
  (1, 11, 3, 14),
  (1, 11, 3, 16),
  (1, 11, 3, 17),
  (1, 11, 3, 18),
  (1, 11, 3, 19),
  (1, 11, 3, 21),
  (1, 11, 4, 5),
  (1, 11, 4, 7)
]

def keysAtPart16 : Array (Key) := #[
  (1, 11, 4, 10),
  (1, 11, 4, 12),
  (1, 11, 4, 13),
  (1, 11, 4, 15),
  (1, 11, 4, 20),
  (1, 11, 4, 21),
  (1, 11, 5, 6),
  (1, 11, 5, 8),
  (1, 11, 5, 10),
  (1, 11, 5, 13),
  (1, 11, 5, 14),
  (1, 11, 5, 16),
  (1, 11, 5, 17),
  (1, 11, 5, 18),
  (1, 11, 5, 19),
  (1, 11, 5, 21),
  (1, 11, 6, 7),
  (1, 11, 6, 10),
  (1, 11, 6, 12),
  (1, 11, 6, 13)
]

def keysAtPart17 : Array (Key) := #[
  (1, 11, 6, 15),
  (1, 11, 6, 20),
  (1, 11, 6, 21),
  (1, 11, 7, 8),
  (1, 11, 7, 10),
  (1, 11, 7, 14),
  (1, 11, 7, 16),
  (1, 11, 7, 18),
  (1, 11, 7, 19),
  (1, 11, 7, 21),
  (1, 11, 8, 10),
  (1, 11, 8, 12),
  (1, 11, 8, 13),
  (1, 11, 8, 15),
  (1, 11, 8, 20),
  (1, 11, 8, 21),
  (1, 11, 9, 10),
  (1, 11, 9, 21),
  (1, 11, 10, 12),
  (1, 11, 10, 13)
]

def keysAtPart18 : Array (Key) := #[
  (1, 11, 10, 14),
  (1, 11, 10, 15),
  (1, 11, 10, 16),
  (1, 11, 10, 17),
  (1, 11, 10, 18),
  (1, 11, 10, 19),
  (1, 11, 10, 20),
  (1, 11, 10, 21),
  (1, 11, 12, 13),
  (1, 11, 12, 14),
  (1, 11, 12, 16),
  (1, 11, 12, 18),
  (1, 11, 12, 19),
  (1, 11, 12, 20),
  (1, 11, 12, 21),
  (1, 11, 13, 14),
  (1, 11, 13, 15),
  (1, 11, 13, 16),
  (1, 11, 13, 18),
  (1, 11, 13, 19)
]

def keysAtPart19 : Array (Key) := #[
  (1, 11, 13, 20),
  (1, 11, 13, 21),
  (1, 11, 14, 15),
  (1, 11, 14, 16),
  (1, 11, 14, 20),
  (1, 11, 14, 21),
  (1, 11, 15, 16),
  (1, 11, 15, 17),
  (1, 11, 15, 18),
  (1, 11, 15, 19),
  (1, 11, 15, 21),
  (1, 11, 16, 20),
  (1, 11, 16, 21),
  (1, 11, 17, 20),
  (1, 11, 17, 21),
  (1, 11, 18, 20),
  (1, 11, 18, 21),
  (1, 11, 19, 20),
  (1, 11, 19, 21),
  (1, 11, 20, 21)
]

def keysAtPart20 : Array (Key) := #[
  (1, 13, 4, 9),
  (1, 13, 4, 11),
  (1, 13, 4, 20),
  (1, 13, 5, 6),
  (1, 13, 5, 9),
  (1, 13, 5, 10),
  (1, 13, 5, 11),
  (1, 13, 5, 12),
  (1, 13, 5, 14),
  (1, 13, 5, 15),
  (1, 13, 5, 16),
  (1, 13, 5, 20),
  (1, 13, 6, 7),
  (1, 13, 6, 9),
  (1, 13, 6, 11),
  (1, 13, 6, 12),
  (1, 13, 6, 20),
  (1, 13, 7, 9),
  (1, 13, 7, 10),
  (1, 13, 7, 11)
]

def keysAtPart21 : Array (Key) := #[
  (1, 13, 7, 12),
  (1, 13, 7, 14),
  (1, 13, 7, 15),
  (1, 13, 7, 16),
  (1, 13, 7, 20),
  (1, 13, 8, 11),
  (1, 13, 9, 10),
  (1, 13, 9, 11),
  (1, 13, 9, 12),
  (1, 13, 9, 14),
  (1, 13, 9, 15),
  (1, 13, 9, 16),
  (1, 13, 9, 18),
  (1, 13, 10, 11),
  (1, 13, 10, 12),
  (1, 13, 10, 14),
  (1, 13, 10, 15),
  (1, 13, 10, 20),
  (1, 13, 11, 12),
  (1, 13, 11, 14)
]

def keysAtPart22 : Array (Key) := #[
  (1, 13, 11, 15),
  (1, 13, 11, 16),
  (1, 13, 11, 17),
  (1, 13, 11, 18),
  (1, 13, 11, 19),
  (1, 13, 11, 20),
  (1, 13, 11, 21),
  (1, 13, 12, 14),
  (1, 13, 12, 15),
  (1, 13, 12, 16),
  (1, 13, 12, 18),
  (1, 13, 12, 20),
  (1, 13, 14, 15),
  (1, 13, 14, 16),
  (1, 13, 14, 20),
  (1, 13, 15, 16),
  (1, 13, 15, 18),
  (1, 13, 15, 20),
  (1, 13, 16, 20),
  (1, 13, 18, 20)
]

def keysAtPart23 : Array (Key) := #[
  (1, 15, 0, 1),
  (1, 15, 0, 2),
  (1, 15, 0, 6),
  (1, 15, 0, 7),
  (1, 15, 0, 8),
  (1, 15, 0, 9),
  (1, 15, 0, 10),
  (1, 15, 0, 11),
  (1, 15, 0, 13),
  (1, 15, 0, 16),
  (1, 15, 0, 17),
  (1, 15, 0, 18),
  (1, 15, 0, 19),
  (1, 15, 0, 20),
  (1, 15, 0, 21),
  (1, 15, 1, 9),
  (1, 15, 1, 11),
  (1, 15, 1, 14),
  (1, 15, 1, 20),
  (1, 15, 2, 7)
]

def keysAtPart24 : Array (Key) := #[
  (1, 15, 2, 9),
  (1, 15, 2, 11),
  (1, 15, 2, 14),
  (1, 15, 2, 20),
  (1, 15, 6, 7),
  (1, 15, 6, 9),
  (1, 15, 6, 11),
  (1, 15, 6, 12),
  (1, 15, 6, 14),
  (1, 15, 6, 16),
  (1, 15, 6, 20),
  (1, 15, 7, 11),
  (1, 15, 7, 12),
  (1, 15, 7, 13),
  (1, 15, 7, 14),
  (1, 15, 7, 16),
  (1, 15, 7, 20),
  (1, 15, 7, 21),
  (1, 15, 8, 9),
  (1, 15, 8, 11)
]

def keysAtPart25 : Array (Key) := #[
  (1, 15, 8, 14),
  (1, 15, 8, 20),
  (1, 15, 9, 10),
  (1, 15, 9, 13),
  (1, 15, 9, 14),
  (1, 15, 9, 16),
  (1, 15, 9, 17),
  (1, 15, 9, 18),
  (1, 15, 9, 19),
  (1, 15, 9, 21),
  (1, 15, 10, 11),
  (1, 15, 10, 14),
  (1, 15, 10, 20),
  (1, 15, 11, 13),
  (1, 15, 11, 14),
  (1, 15, 11, 16),
  (1, 15, 11, 17),
  (1, 15, 11, 18),
  (1, 15, 11, 19),
  (1, 15, 11, 21)
]

def keysAtPart26 : Array (Key) := #[
  (1, 15, 12, 13),
  (1, 15, 12, 17),
  (1, 15, 13, 14),
  (1, 15, 13, 16),
  (1, 15, 13, 20),
  (1, 15, 14, 16),
  (1, 15, 14, 17),
  (1, 15, 14, 18),
  (1, 15, 14, 19),
  (1, 15, 14, 20),
  (1, 15, 14, 21),
  (1, 15, 16, 17),
  (1, 15, 16, 20),
  (1, 15, 17, 20),
  (1, 15, 18, 20),
  (1, 15, 19, 20),
  (1, 15, 20, 21),
  (1, 20, 0, 1),
  (1, 20, 1, 4),
  (1, 20, 1, 6)
]

def keysAtPart27 : Array (Key) := #[
  (1, 20, 1, 8),
  (1, 20, 1, 12),
  (1, 20, 1, 14),
  (1, 20, 1, 16),
  (1, 20, 1, 17),
  (1, 20, 1, 18),
  (1, 20, 1, 19),
  (1, 20, 1, 21),
  (1, 21, 0, 1),
  (1, 21, 1, 3),
  (1, 21, 1, 4),
  (1, 21, 1, 5),
  (1, 21, 1, 6),
  (1, 21, 1, 7),
  (1, 21, 1, 8),
  (1, 21, 1, 9),
  (1, 21, 1, 12),
  (1, 21, 1, 13),
  (1, 21, 1, 14),
  (1, 21, 1, 15)
]

def keysAtPart28 : Array (Key) := #[
  (1, 21, 1, 16),
  (1, 21, 1, 17),
  (1, 21, 1, 18),
  (1, 21, 1, 19),
  (1, 21, 1, 20),
  (1, 21, 3, 13),
  (1, 21, 5, 13),
  (1, 21, 7, 13),
  (1, 21, 9, 13),
  (1, 21, 12, 13),
  (1, 21, 13, 15),
  (2, 3275453, 0, 0),
  (2, 3110229, 0, 0),
  (2, 4154705, 0, 0),
  (2, 2096125, 0, 0),
  (2, 1436401, 0, 0),
  (2, 1272529, 0, 0),
  (2, 2159661, 0, 0),
  (2, 1206961, 0, 0),
  (2, 1104553, 0, 0)
]

def keysAtPart29 : Array (Key) := #[
  (2, 1239729, 0, 0),
  (2, 1399505, 0, 0),
  (2, 1272657, 0, 0),
  (2, 1399633, 0, 0),
  (2, 479441, 0, 0),
  (2, 4023637, 0, 0),
  (2, 1104393, 0, 0),
  (2, 2224189, 0, 0),
  (2, 383225, 0, 0),
  (2, 4184057, 0, 0),
  (2, 1329833, 0, 0),
  (2, 1563633, 0, 0),
  (2, 118833, 0, 0),
  (2, 3191981, 0, 0),
  (2, 22537, 0, 0),
  (2, 223441, 0, 0),
  (2, 1088169, 0, 0),
  (2, 24625, 0, 0),
  (2, 55337, 0, 0),
  (2, 53257, 0, 0)
]

def keysAtPart30 : Array (Key) := #[
  (2, 1137329, 0, 0),
  (2, 2970965, 0, 0),
  (2, 3929437, 0, 0),
  (2, 88113, 0, 0),
  (2, 1403089, 0, 0),
  (2, 1174065, 0, 0),
  (2, 4191229, 0, 0),
  (2, 3104081, 0, 0),
  (2, 2095101, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 300 then (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 220 then (if i < 180 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))) else (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0))))) else (if i < 460 then (if i < 380 then (if i < 340 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0))) else (if i < 420 then (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0)) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0)))) else (if i < 540 then (if i < 500 then (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0)) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0))) else (if i < 580 then (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0)) else (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else keysAtPart30[i-600]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(410, 583), (423, 587), (431, 591), (441, 595), (449, 597), (453, 601), (455, 603), (458, 613), (579, 0)],
  [(599, 702), (474, 661), (530, 689), (578, 0)],
  [(405, 583), (418, 587), (426, 591), (433, 595), (434, 597), (435, 601), (436, 603), (437, 613), (579, 0)],
  [(462, 661), (484, 675), (485, 679), (486, 683), (487, 685), (488, 689), (489, 693), (490, 701), (600, 0)],
  [(472, 661), (528, 689), (578, 0)],
  [(612, 673), (613, 699), (610, 696), (471, 661), (527, 689), (578, 0)],
  [(468, 661), (493, 675), (503, 679), (513, 683), (520, 685), (522, 689), (523, 693), (524, 701), (600, 0)],
  [(615, 687), (578, 694), (521, 685), (531, 693), (600, 0)],
  [(294, 441), (295, 445), (296, 447), (297, 449), (298, 451), (299, 455), (300, 459), (301, 465), (302, 467), (303, 469), (304, 471), (305, 473), (306, 481), (571, 0)],
  [(617, 443), (317, 491), (325, 493), (335, 495), (342, 497), (349, 499), (355, 501), (357, 503), (367, 505), (374, 509), (381, 511), (385, 513), (390, 515), (392, 517), (394, 519), (396, 521), (398, 523), (399, 525), (608, 0)],
  [(618, 527), (308, 497), (309, 501), (311, 509), (314, 519), (315, 521), (316, 523), (572, 0)],
  [(5, 133), (29, 143), (43, 147), (53, 151), (54, 155), (55, 159), (56, 161), (57, 167), (58, 173), (580, 0)],
  [(620, 149), (590, 608), (450, 597), (456, 603), (579, 0)],
  [(618, 527), (319, 493), (336, 497), (343, 501), (347, 521), (585, 0)],
  [(618, 527), (321, 493), (338, 497), (351, 501), (358, 505), (368, 511), (369, 513), (370, 517), (371, 521), (372, 523), (373, 525), (585, 0)],
  [(620, 149), (406, 595), (407, 597), (594, 0)],
  [(615, 687), (477, 663), (482, 665), (494, 675), (500, 677), (504, 679), (511, 681), (514, 683), (525, 693), (526, 695), (529, 701), (614, 0)],
  [(557, 927), (565, 931), (566, 935), (567, 939), (568, 943), (569, 949), (570, 955), (573, 0)],
  [(15, 133), (36, 143), (52, 147), (67, 151), (79, 155), (88, 159), (94, 161), (99, 167), (102, 173), (580, 0)],
  [(7, 133), (68, 155), (70, 161), (575, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(609, 605), (611, 593), (620, 149), (626, 951), (627, 175), (19, 135), (25, 137), (68, 153), (76, 167), (78, 171), (594, 594), (624, 583), (401, 581), (414, 585), (419, 587), (425, 589), (427, 591), (440, 603), (442, 607), (443, 609), (444, 611), (445, 613), (446, 615), (589, 0)],
  [(609, 605), (611, 593), (626, 951), (579, 594), (401, 581), (414, 585), (425, 589), (442, 607), (443, 609), (444, 611), (446, 615), (589, 0)],
  [(620, 149), (627, 175), (26, 137), (70, 153), (90, 167), (594, 0)],
  [(620, 149), (627, 175), (628, 153), (631, 161), (575, 132), (1, 137), (11, 167), (594, 0)],
  [(406, 583), (419, 587), (427, 591), (438, 597), (439, 601), (440, 603), (445, 613), (630, 0)],
  [(0, 133), (20, 161), (575, 0)],
  [(629, 155), (633, 595), (634, 135), (632, 170), (13, 133), (92, 161), (575, 0)],
  [(612, 673), (615, 687), (508, 699), (509, 703), (586, 0)],
  [(474, 661), (497, 675), (509, 679), (519, 683), (530, 689), (536, 701), (616, 0)],
  [(612, 673), (615, 687), (637, 703), (478, 663), (483, 665), (501, 677), (512, 681), (532, 693), (533, 695), (534, 697), (535, 699), (586, 0)],
  [(206, 309), (236, 317), (250, 321), (263, 331), (275, 335), (278, 337), (285, 341), (289, 343), (291, 349), (582, 0)],
  [(639, 345), (207, 309), (237, 317), (251, 321), (264, 331), (270, 333), (279, 337), (286, 341), (292, 349), (583, 0)],
  [(639, 345), (198, 309), (209, 317), (210, 321), (211, 331), (212, 333), (213, 337), (214, 341), (215, 349), (583, 0)],
  [(639, 345), (202, 309), (231, 317), (246, 321), (254, 331), (255, 333), (256, 337), (257, 341), (258, 349), (583, 0)],
  [(620, 149), (61, 151), (74, 155), (87, 173), (591, 0)],
  [(408, 583), (421, 587), (429, 591), (439, 595), (447, 597), (452, 603), (454, 613), (596, 0)],
  [(626, 951), (548, 925), (549, 931), (550, 933), (551, 935), (552, 937), (553, 939), (554, 941), (555, 943), (556, 949), (558, 953), (559, 955), (560, 957), (561, 959), (562, 961), (563, 963), (564, 965), (574, 0)],
  [(620, 149), (627, 175), (644, 601), (645, 927), (18, 135), (24, 137), (59, 153), (66, 171), (633, 595), (590, 0)],
  [(620, 149), (627, 175), (644, 601), (645, 927), (630, 602), (633, 595), (456, 609), (646, 151), (635, 172), (21, 135), (27, 137), (72, 153), (101, 171), (590, 0)],
  [(647, 158), (9, 133), (83, 161), (643, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(644, 601), (645, 927), (648, 156), (60, 151), (80, 159), (82, 173), (635, 0)],
  [(627, 175), (644, 601), (645, 927), (649, 146), (633, 595), (17, 135), (23, 137), (44, 153), (45, 157), (46, 159), (51, 171), (621, 0)],
  [(644, 601), (645, 927), (650, 166), (49, 147), (64, 151), (85, 159), (98, 173), (635, 0)],
  [(620, 149), (627, 175), (644, 601), (645, 927), (16, 135), (22, 137), (30, 153), (31, 157), (32, 159), (34, 167), (35, 171), (633, 595), (590, 0)],
  [(644, 601), (645, 927), (630, 602), (456, 609), (652, 143), (651, 168), (12, 133), (50, 147), (65, 151), (77, 155), (86, 159), (91, 161), (97, 167), (100, 173), (580, 0)],
  [(10, 133), (33, 143), (48, 147), (63, 151), (75, 155), (84, 159), (89, 161), (95, 167), (96, 173), (580, 0)],
  [(654, 165), (19, 155), (634, 0)],
  [(620, 149), (654, 165), (13, 133), (78, 155), (92, 161), (591, 0)],
  [(620, 149), (627, 175), (644, 601), (645, 927), (654, 165), (633, 595), (647, 596), (450, 609), (646, 151), (628, 153), (655, 135), (656, 171), (590, 136), (1, 133), (25, 155), (26, 161), (575, 0)],
  [(627, 175), (644, 601), (645, 927), (654, 165), (21, 135), (27, 137), (72, 153), (101, 171), (633, 595), (621, 0)],
  [(7, 133), (30, 143), (44, 147), (59, 151), (68, 155), (69, 159), (70, 161), (71, 167), (72, 173), (580, 0)],
  [(644, 601), (645, 927), (654, 165), (635, 596), (407, 583), (420, 587), (428, 591), (451, 613), (657, 156), (8, 133), (73, 155), (81, 161), (575, 0)],
  [(654, 165), (660, 166), (11, 133), (76, 155), (90, 161), (575, 0)],
  [(661, 168), (12, 133), (77, 155), (91, 161), (97, 167), (580, 0)],
  [(644, 601), (645, 927), (480, 665), (498, 677), (502, 681), (506, 695), (633, 595), (636, 0)],
  [(612, 673), (615, 687), (637, 703), (644, 601), (645, 927), (663, 679), (633, 595), (586, 698), (638, 701), (518, 683), (613, 0)],
  [(461, 661), (479, 675), (480, 679), (481, 683), (482, 689), (483, 701), (616, 0)],
  [(615, 687), (644, 601), (665, 665), (625, 689), (578, 660), (460, 663), (464, 677), (466, 681), (469, 693), (614, 0)],
  [(627, 175), (644, 601), (654, 165), (659, 153), (409, 583), (422, 587), (430, 591), (440, 595), (457, 613), (621, 0)],
  [(644, 601), (645, 927), (666, 700), (633, 595), (638, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(620, 149), (627, 175), (644, 601), (654, 165), (659, 153), (407, 583), (420, 587), (438, 595), (450, 609), (658, 173), (652, 143), (662, 146), (17, 135), (23, 137), (51, 171), (590, 0)],
  [(31, 143), (39, 145), (45, 147), (60, 151), (80, 159), (82, 173), (662, 0)],
  [(654, 165), (670, 157), (407, 583), (420, 587), (428, 591), (450, 609), (451, 613), (652, 143), (669, 166), (49, 147), (98, 173), (662, 0)],
  [(654, 165), (670, 157), (407, 583), (420, 587), (428, 591), (450, 609), (451, 613), (671, 150), (64, 167), (646, 0)],
  [(654, 165), (670, 157), (407, 583), (420, 587), (428, 591), (450, 609), (451, 613), (672, 158), (652, 143), (9, 133), (46, 147), (83, 161), (85, 167), (86, 169), (643, 0)],
  [(654, 165), (670, 157), (9, 133), (32, 143), (40, 145), (46, 147), (83, 161), (85, 167), (86, 169), (643, 0)],
  [(644, 601), (645, 927), (496, 675), (633, 595), (638, 0)],
  [(644, 601), (645, 927), (665, 665), (673, 597), (633, 595), (668, 678), (475, 663), (498, 677), (502, 681), (505, 693), (507, 697), (636, 0)],
  [(644, 601), (673, 597), (676, 694), (625, 689), (675, 701), (470, 661), (506, 679), (616, 0)],
  [(665, 665), (673, 597), (677, 682), (476, 663), (499, 677), (510, 681), (515, 693), (516, 695), (517, 697), (664, 0)],
  [(113, 221), (142, 229), (157, 239), (167, 243), (179, 247), (184, 249), (190, 253), (194, 255), (196, 261), (576, 0)],
  [(639, 345), (201, 309), (230, 317), (240, 321), (241, 331), (242, 333), (243, 337), (244, 341), (245, 349), (583, 0)],
  [(640, 347), (641, 311), (642, 329), (679, 257), (680, 319), (216, 313), (223, 315), (232, 333), (234, 339), (235, 343), (239, 351), (604, 0)],
  [(639, 345), (199, 309), (216, 317), (217, 321), (218, 331), (219, 333), (220, 337), (221, 341), (222, 349), (583, 0)],
  [(640, 347), (641, 311), (642, 329), (679, 257), (680, 319), (682, 313), (224, 315), (248, 339), (249, 343), (253, 351), (604, 0)],
  [(639, 345), (204, 309), (234, 317), (248, 321), (261, 331), (268, 333), (276, 337), (282, 341), (283, 349), (583, 0)],
  [(640, 347), (641, 311), (642, 329), (679, 257), (680, 319), (682, 313), (684, 339), (200, 315), (205, 343), (208, 351), (604, 0)],
  [(639, 345), (208, 309), (239, 317), (253, 321), (266, 331), (272, 333), (281, 337), (288, 341), (293, 349), (583, 0)],
  [(674, 159), (2, 143), (3, 145), (4, 147), (6, 151), (14, 173), (662, 0)],
  [(654, 165), (670, 157), (674, 159), (679, 257), (687, 133), (592, 160), (41, 145), (47, 147), (62, 151), (93, 173), (662, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(615, 687), (644, 601), (665, 665), (670, 157), (674, 159), (679, 257), (117, 223), (123, 225), (129, 227), (133, 237), (134, 239), (135, 241), (136, 243), (137, 245), (138, 247), (139, 251), (140, 253), (141, 255), (143, 259), (144, 261), (145, 263), (688, 142), (16, 135), (22, 137), (28, 145), (34, 167), (35, 171), (672, 597), (667, 603), (625, 689), (597, 660), (460, 663), (463, 675), (464, 677), (465, 679), (466, 681), (467, 683), (469, 693), (470, 695), (473, 701), (614, 0)],
  [(689, 229), (111, 221), (181, 249), (576, 0)],
  [(615, 687), (644, 601), (645, 927), (679, 257), (689, 229), (103, 223), (106, 237), (108, 241), (109, 245), (111, 251), (116, 263), (673, 597), (633, 595), (625, 689), (598, 582), (597, 660), (404, 591), (411, 613), (463, 675), (678, 0)],
  [(615, 687), (644, 601), (665, 665), (679, 257), (689, 229), (673, 597), (690, 251), (691, 221), (625, 689), (576, 248), (120, 223), (148, 237), (160, 241), (172, 245), (187, 263), (597, 660), (460, 663), (463, 675), (464, 677), (465, 679), (466, 681), (467, 683), (469, 693), (470, 695), (473, 701), (614, 0)],
  [(615, 687), (644, 601), (665, 665), (460, 663), (463, 675), (464, 677), (465, 679), (466, 681), (467, 683), (469, 693), (470, 695), (473, 701), (614, 0)],
  [(640, 347), (641, 311), (642, 329), (679, 257), (680, 319), (682, 313), (684, 339), (686, 351), (689, 229), (226, 315), (259, 331), (267, 335), (271, 349), (584, 0)],
  [(639, 345), (640, 347), (641, 311), (642, 329), (680, 319), (682, 313), (684, 339), (686, 351), (689, 229), (595, 314), (225, 331), (227, 337), (228, 341), (583, 0)],
  [(640, 347), (641, 311), (642, 329), (679, 257), (680, 319), (682, 313), (684, 339), (686, 351), (689, 229), (107, 221), (151, 243), (152, 245), (153, 247), (154, 249), (155, 253), (156, 255), (158, 261), (694, 333), (681, 317), (683, 321), (685, 309), (695, 348), (229, 315), (290, 343), (604, 0)],
  [(537, 881), (538, 889), (539, 893), (540, 897), (541, 905), (542, 909), (543, 913), (544, 915), (545, 917), (546, 919), (547, 923), (607, 0)],
  [(618, 527), (623, 509), (318, 493), (326, 497), (327, 501), (328, 505), (329, 511), (330, 513), (331, 517), (332, 519), (333, 521), (334, 523), (572, 0)],
  [(618, 527), (623, 509), (572, 520), (315, 491), (388, 515), (395, 525), (602, 0)],
  [(689, 229), (696, 239), (109, 221), (162, 243), (171, 247), (172, 249), (173, 253), (174, 255), (176, 261), (576, 0)],
  [(679, 257), (689, 229), (696, 239), (103, 221), (118, 243), (119, 245), (120, 249), (121, 253), (122, 261), (581, 0)],
  [(618, 527), (623, 509), (679, 257), (696, 239), (698, 495), (701, 223), (148, 237), (160, 241), (183, 255), (185, 259), (587, 0)],
  [(679, 257), (689, 229), (696, 239), (114, 221), (168, 243), (175, 245), (185, 249), (191, 253), (197, 261), (581, 0)],
  [(618, 527), (623, 509), (679, 257), (696, 239), (698, 495), (701, 223), (703, 259), (106, 237), (108, 241), (112, 255), (587, 0)],
  [(618, 527), (623, 509), (679, 257), (689, 229), (696, 239), (698, 495), (701, 223), (703, 259), (700, 245), (702, 249), (704, 221), (581, 252), (149, 237), (161, 241), (189, 255), (587, 0)],
  [(654, 165), (403, 583), (412, 587), (413, 591), (415, 597), (416, 613), (653, 0)],
  [(609, 605), (640, 347), (641, 311), (642, 329), (644, 601), (645, 927), (682, 313), (686, 351), (274, 335), (284, 343), (287, 349), (633, 595), (588, 0)],
  [(609, 605), (639, 345), (640, 347), (641, 311), (642, 329), (644, 601), (645, 927), (682, 313), (686, 351), (707, 341), (633, 595), (588, 334), (203, 309), (233, 317), (247, 321), (260, 331), (267, 333), (273, 337), (583, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(618, 527), (623, 509), (639, 345), (640, 347), (641, 311), (698, 495), (707, 341), (708, 348), (238, 317), (252, 321), (265, 331), (280, 337), (593, 0)],
  [(639, 345), (400, 581), (404, 583), (417, 587), (432, 609), (707, 341), (709, 342), (205, 309), (235, 317), (249, 321), (262, 331), (269, 333), (277, 337), (290, 349), (583, 0)],
  [(639, 345), (673, 597), (706, 585), (710, 591), (678, 612), (402, 581), (411, 583), (424, 587), (459, 609), (707, 341), (709, 342), (205, 309), (235, 317), (249, 321), (262, 331), (269, 333), (277, 337), (290, 349), (583, 0)],
  [(618, 527), (623, 509), (644, 601), (670, 157), (674, 159), (679, 257), (689, 229), (696, 239), (698, 495), (701, 223), (703, 259), (577, 252), (127, 225), (132, 227), (161, 241), (178, 247), (188, 251), (193, 263), (688, 142), (16, 135), (22, 137), (28, 145), (34, 167), (35, 171), (672, 597), (667, 603), (625, 689), (693, 661), (711, 674), (491, 683), (492, 685), (495, 693), (603, 0)],
  [(679, 257), (689, 229), (696, 239), (106, 221), (146, 243), (147, 245), (148, 249), (149, 253), (150, 261), (581, 0)],
  [(639, 345), (205, 309), (235, 317), (249, 321), (262, 331), (269, 333), (277, 337), (284, 341), (290, 349), (583, 0)],
  [(324, 493), (341, 497), (354, 501), (366, 505), (380, 511), (384, 513), (391, 517), (393, 519), (397, 523), (699, 0)],
  [(323, 493), (340, 497), (353, 501), (361, 505), (376, 511), (382, 513), (386, 517), (387, 519), (389, 523), (699, 0)],
  [(654, 165), (674, 159), (679, 257), (687, 133), (701, 223), (703, 259), (713, 237), (28, 143), (37, 151), (38, 155), (41, 161), (42, 173), (605, 0)],
  [(654, 165), (409, 583), (422, 587), (430, 591), (448, 597), (457, 613), (653, 0)],
  [(639, 345), (640, 347), (641, 311), (642, 329), (680, 319), (682, 313), (684, 339), (686, 351), (689, 229), (223, 315), (232, 333), (238, 349), (595, 0)],
  [(639, 345), (640, 347), (641, 311), (642, 329), (680, 319), (682, 313), (684, 339), (686, 351), (689, 229), (115, 221), (169, 243), (180, 247), (186, 249), (192, 253), (195, 255), (595, 314), (200, 309), (224, 321), (695, 0)],
  [(618, 527), (623, 509), (639, 345), (640, 347), (641, 311), (698, 495), (714, 343), (715, 525), (716, 515), (238, 317), (252, 321), (265, 331), (280, 337), (287, 341), (593, 0)],
  [(644, 601), (674, 159), (679, 257), (696, 239), (701, 223), (703, 259), (713, 237), (715, 525), (716, 515), (712, 242), (124, 225), (130, 227), (159, 241), (162, 245), (163, 247), (165, 251), (170, 263), (717, 145), (672, 597), (718, 603), (625, 689), (693, 661), (711, 674), (491, 683), (492, 685), (495, 693), (603, 0)],
  [(679, 257), (689, 229), (696, 239), (722, 254), (112, 221), (166, 243), (174, 245), (183, 249), (189, 253), (581, 0)],
  [(721, 349), (723, 260), (115, 221), (169, 243), (176, 245), (180, 247), (186, 249), (192, 253), (195, 255), (694, 333), (719, 317), (720, 0)],
  [(715, 525), (622, 499), (724, 490), (307, 493), (619, 0)],
  [(313, 491), (346, 499), (362, 505), (377, 511), (383, 513), (724, 0)],
  [(115, 221), (169, 243), (176, 245), (180, 247), (186, 249), (192, 253), (195, 255), (694, 333), (719, 317), (720, 0)],
  [(696, 239), (703, 259), (126, 225), (131, 227), (160, 241), (164, 243), (172, 245), (177, 247), (182, 253), (183, 255), (186, 261), (187, 263), (717, 145), (692, 602), (718, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(679, 257), (689, 229), (696, 239), (703, 259), (728, 249), (581, 220), (104, 225), (105, 227), (108, 241), (110, 247), (116, 263), (717, 145), (691, 602), (718, 0)],
  [(679, 257), (696, 239), (701, 223), (703, 259), (713, 237), (463, 661), (491, 683), (492, 685), (494, 689), (495, 693), (603, 0)],
  [(715, 525), (716, 515), (726, 517), (718, 603), (711, 490), (307, 493), (312, 513), (619, 0)],
  [(716, 515), (726, 517), (731, 504), (310, 491), (320, 493), (360, 513), (705, 0)],
  [(618, 527), (623, 509), (726, 517), (322, 493), (339, 497), (352, 501), (359, 505), (375, 513), (378, 521), (379, 523), (601, 0)],
  [(726, 517), (733, 511), (725, 522), (316, 491), (348, 499), (724, 0)],
  [(127, 225), (132, 227), (161, 241), (178, 247), (188, 251), (189, 255), (192, 261), (193, 263), (730, 0)],
  [(679, 257), (689, 229), (696, 239), (728, 249), (104, 221), (124, 243), (125, 245), (127, 253), (128, 261), (581, 0)],
  [(689, 229), (696, 239), (728, 249), (729, 244), (109, 221), (171, 247), (576, 0)],
  [(679, 257), (689, 229), (696, 239), (728, 249), (737, 254), (112, 221), (174, 245), (581, 0)],
  [(344, 505), (345, 513), (734, 0)],
  [(733, 511), (736, 225), (739, 499), (738, 252), (132, 227), (161, 241), (173, 245), (189, 255), (193, 263), (735, 675), (717, 145), (732, 0)],
  [(618, 527), (623, 509), (697, 883), (698, 495), (715, 525), (716, 515), (726, 517), (733, 511), (739, 499), (310, 491), (320, 493), (337, 497), (350, 501), (356, 503), (360, 513), (363, 519), (364, 521), (365, 523), (606, 0)],
  [(733, 511), (736, 225), (739, 499), (741, 505), (734, 512), (312, 491), (721, 349), (727, 261), (740, 242), (130, 227), (159, 241), (162, 245), (163, 247), (165, 251), (166, 255), (170, 263), (717, 145), (730, 675), (731, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 669 then (if i < 629 then hintsAtPart0[i-609]?.getD [] else (if i < 649 then hintsAtPart1[i-629]?.getD [] else hintsAtPart2[i-649]?.getD [])) else (if i < 709 then (if i < 689 then hintsAtPart3[i-669]?.getD [] else hintsAtPart4[i-689]?.getD []) else (if i < 729 then hintsAtPart5[i-709]?.getD [] else hintsAtPart6[i-729]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (609+i)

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
theorem allSeedsChunk608 : (List.range' 608 1).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 609) : testSeed i = true := by
  have partition : List.range 609 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 1) := by decide +kernel
  have all : (List.range 609).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608]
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
theorem allRupChunk132 : (List.range' 132 2).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 134) : testRup i = true := by
  have partition : List.range 134 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 2) := by decide +kernel
  have all : (List.range 134).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 609 742 allSeeds
  · intro j lo hi
    have check := allRup (j-609) (by omega)
    have e : 609+(j-609) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30678_aux

theorem PEqualNP.Outside.L_lib_30678 :
    let N : List (List ℕ) := [[3, 14], [10, 11, 20], [12, 13], [4, 15], [5, 16], [6, 7], [17, 18], [8, 9], [9, 19], [1, 20], [11, 21], [0, 2], [0, 3, 13], [0, 3], [3, 4], [4, 5], [5, 6], [7, 8, 18], [7, 8], [9, 10], [10, 11], [2, 11]]
    ∀ M : List (List ℕ), M.length = 22 →
      (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30678_aux.verified M hM
