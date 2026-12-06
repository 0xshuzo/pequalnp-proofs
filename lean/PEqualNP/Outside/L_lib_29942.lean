import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29942_aux
def base : List (List ℕ) := [[7, 8], [2, 3], [3, 9], [4, 10], [5, 11], [6, 12], [0, 13], [1, 2, 8], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]
def n : ℕ := 14
def s : ℕ := 1
def t : ℕ := 3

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
  [29, 45],
  [29, 47],
  [29, 49],
  [29, 51],
  [29, 53],
  [29, 55],
  [37, 39],
  [37, 49],
  [37, 53],
  [39, 41],
  [39, 43],
  [39, 45],
  [39, 47],
  [39, 49],
  [39, 51],
  [39, 53]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [39, 55],
  [41, 49],
  [41, 53],
  [43, 45],
  [43, 49],
  [43, 53],
  [45, 49],
  [45, 53],
  [47, 49],
  [47, 53],
  [49, 51],
  [49, 53],
  [49, 55],
  [51, 53],
  [53, 55],
  [57, 65],
  [57, 67],
  [57, 69],
  [57, 77],
  [57, 79]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [57, 81],
  [57, 83],
  [65, 67],
  [65, 73],
  [65, 77],
  [65, 81],
  [67, 69],
  [67, 73],
  [67, 77],
  [67, 79],
  [69, 73],
  [69, 77],
  [69, 81],
  [73, 77],
  [73, 79],
  [73, 81],
  [73, 83],
  [77, 79],
  [77, 81],
  [77, 83]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [79, 81],
  [113, 119],
  [113, 125],
  [113, 133],
  [113, 137],
  [113, 139],
  [115, 119],
  [115, 125],
  [115, 129],
  [115, 133],
  [115, 137],
  [115, 139],
  [117, 119],
  [117, 125],
  [117, 133],
  [117, 139],
  [119, 125],
  [119, 127],
  [119, 129],
  [119, 131]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [119, 137],
  [119, 139],
  [125, 127],
  [125, 129],
  [125, 131],
  [125, 133],
  [125, 137],
  [127, 129],
  [127, 133],
  [127, 139],
  [129, 133],
  [129, 137],
  [129, 139],
  [131, 133],
  [131, 139],
  [133, 137],
  [133, 139],
  [137, 139],
  [141, 143],
  [141, 149]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [141, 155],
  [141, 157],
  [141, 161],
  [141, 163],
  [141, 167],
  [143, 145],
  [143, 147],
  [143, 149],
  [143, 157],
  [143, 159],
  [143, 163],
  [143, 167],
  [145, 147],
  [145, 149],
  [145, 155],
  [145, 157],
  [145, 161],
  [145, 163],
  [145, 167],
  [147, 155]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [147, 157],
  [147, 159],
  [147, 167],
  [149, 155],
  [149, 157],
  [149, 159],
  [149, 161],
  [149, 163],
  [149, 167],
  [155, 157],
  [155, 159],
  [155, 163],
  [157, 159],
  [157, 161],
  [157, 163],
  [157, 167],
  [159, 161],
  [159, 163],
  [159, 167],
  [161, 163]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [163, 167],
  [171, 173],
  [171, 175],
  [171, 177],
  [171, 183],
  [171, 185],
  [171, 187],
  [171, 189],
  [171, 191],
  [171, 193],
  [173, 179],
  [173, 183],
  [173, 189],
  [173, 193],
  [175, 183],
  [177, 179],
  [177, 183],
  [177, 189],
  [177, 193],
  [179, 183]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [179, 185],
  [179, 187],
  [179, 191],
  [183, 185],
  [183, 187],
  [183, 189],
  [183, 191],
  [183, 193],
  [185, 189],
  [185, 193],
  [187, 189],
  [187, 193],
  [189, 191],
  [191, 193],
  [233, 235],
  [233, 237],
  [233, 239],
  [233, 243],
  [233, 245],
  [233, 247]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [233, 249],
  [233, 251],
  [235, 237],
  [235, 243],
  [235, 247],
  [235, 251],
  [237, 239],
  [237, 243],
  [237, 245],
  [237, 247],
  [237, 249],
  [239, 243],
  [239, 247],
  [239, 251],
  [243, 245],
  [243, 247],
  [243, 249],
  [243, 251],
  [245, 247],
  [245, 251]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [247, 249],
  [247, 251],
  [249, 251],
  [253, 263],
  [253, 265],
  [253, 273],
  [253, 275],
  [253, 277],
  [253, 279],
  [257, 273],
  [257, 275],
  [263, 265],
  [263, 269],
  [263, 273],
  [263, 275],
  [265, 269],
  [265, 273],
  [265, 275],
  [265, 277],
  [267, 273]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [267, 275],
  [269, 273],
  [269, 275],
  [269, 277],
  [269, 279],
  [273, 275],
  [273, 277],
  [273, 279],
  [275, 277],
  [275, 279],
  [281, 283],
  [281, 285],
  [281, 287],
  [281, 293],
  [281, 295],
  [281, 299],
  [281, 303],
  [281, 305],
  [283, 287],
  [285, 287]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [285, 293],
  [285, 297],
  [285, 299],
  [285, 303],
  [285, 305],
  [285, 307],
  [287, 293],
  [287, 295],
  [287, 297],
  [287, 299],
  [287, 303],
  [287, 305],
  [287, 307],
  [293, 297],
  [293, 299],
  [293, 305],
  [295, 297],
  [295, 299],
  [297, 303],
  [297, 305]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [299, 303],
  [299, 305],
  [303, 305],
  [309, 329],
  [309, 333],
  [311, 315],
  [311, 325],
  [311, 329],
  [311, 333],
  [311, 335],
  [313, 329],
  [313, 333],
  [315, 323],
  [315, 333],
  [315, 335],
  [323, 325],
  [323, 329],
  [323, 335],
  [325, 329],
  [325, 333]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [325, 335],
  [327, 329],
  [327, 333],
  [329, 333],
  [329, 335],
  [333, 335],
  [339, 343],
  [339, 345],
  [339, 355],
  [339, 357],
  [339, 359],
  [341, 343],
  [341, 345],
  [341, 347],
  [341, 353],
  [341, 355],
  [341, 357],
  [341, 359],
  [341, 363],
  [343, 345]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [343, 347],
  [343, 351],
  [343, 353],
  [343, 355],
  [343, 357],
  [343, 359],
  [343, 363],
  [345, 347],
  [345, 351],
  [345, 353],
  [345, 355],
  [345, 357],
  [345, 359],
  [345, 363],
  [347, 353],
  [347, 355],
  [347, 359],
  [351, 353],
  [351, 355],
  [351, 357]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [351, 359],
  [353, 355],
  [353, 357],
  [353, 359],
  [353, 363],
  [355, 357],
  [355, 359],
  [355, 363],
  [357, 359],
  [359, 363],
  [369, 375],
  [369, 385],
  [369, 389],
  [373, 375],
  [373, 385],
  [373, 389],
  [375, 379],
  [375, 381],
  [375, 383],
  [375, 387]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [379, 381],
  [379, 385],
  [379, 387],
  [379, 389],
  [381, 385],
  [381, 389],
  [383, 385],
  [383, 389],
  [385, 387],
  [387, 389],
  [232, 236, 238, 242, 246, 250],
  [36, 38, 40, 46, 48, 50, 54, 378, 380, 388],
  [28, 38, 44, 48, 52],
  [28, 36, 40, 42, 46, 50, 54, 340, 342, 344, 350, 354, 358, 362],
  [36, 40, 42, 46, 50, 54, 374, 380, 384, 388],
  [28, 36, 44, 46, 50, 310, 322, 328, 332, 334],
  [314, 328, 332, 334, 368, 372, 378, 380, 382, 386],
  [28, 36, 44, 46, 48, 50, 310, 322, 332, 334],
  [28, 36, 42, 46, 50, 52, 310, 324, 328, 334],
  [262, 264, 272, 274, 276, 278, 368, 378, 380, 382]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [64, 66, 68, 76, 78, 80, 82, 368, 378, 380],
  [28, 36, 40, 42, 46, 50, 52, 54, 140, 144, 146, 148, 154, 158, 162, 166],
  [36, 40, 44, 46, 50, 170, 178, 182, 188, 192],
  [170, 172, 182, 184, 186, 192, 262, 264, 272, 274],
  [36, 40, 46, 48, 50, 170, 178, 182, 184, 192],
  [28, 36, 38, 40, 42, 46, 50, 52, 280, 284, 286, 292, 294, 298, 302, 304],
  [170, 172, 176, 182, 184, 186, 190, 192, 314, 328],
  [28, 36, 42, 46, 52, 114, 124, 128, 132, 138],
  [236, 238, 242, 246, 250, 252, 262, 268, 272, 276],
  [236, 238, 242, 250, 252, 262, 268, 272, 274, 276],
  [232, 236, 242, 246, 250],
  [28, 36, 38, 42, 52, 252, 256, 262, 266, 276, 280, 284, 286, 294, 304],
  [140, 146, 148, 156, 162, 166, 234, 238, 242, 244, 252, 264, 268, 274, 276, 278],
  [140, 142, 144, 154, 156, 158, 160, 162, 166, 262, 286],
  [36, 40, 44, 46, 50, 54, 374, 378, 384, 388],
  [28, 38, 42, 48, 52],
  [28, 36, 40, 44, 46, 50, 52, 140, 144, 146, 148, 156, 158, 162],
  [112, 114, 116, 124, 126, 128, 130, 136, 138, 272],
  [28, 36, 44, 46, 52, 114, 124, 126, 132, 138],
  [112, 118, 124, 128, 132, 136, 232, 238, 242, 250]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [28, 36, 38, 44, 46, 52, 280, 284, 286, 296, 298, 304],
  [272, 274, 308, 310, 312, 322, 324, 326, 332, 334],
  [118, 124, 132, 138, 368, 372, 378, 380, 382, 388],
  [140, 142, 144, 148, 154, 156, 158, 162, 166],
  [170, 172, 176, 182, 184, 186, 190, 314, 328, 332],
  [140, 142, 144, 154, 156, 158, 160, 166, 262, 274, 286, 302],
  [36, 40, 42, 46, 50, 170, 178, 184, 188, 192],
  [118, 124, 132, 136, 138, 368, 372, 378, 380, 382],
  [56, 66, 72, 76, 80, 232, 236, 238, 246, 250],
  [112, 118, 128, 132, 136, 232, 236, 238, 242, 250],
  [28, 36, 44, 46, 50, 54, 172, 174, 176, 184, 186, 190, 310, 322, 328, 332],
  [234, 238, 242, 244, 248, 250, 252, 264, 268, 274, 342, 344, 352, 358],
  [262, 274, 276, 286, 302, 304, 338, 340, 350, 352, 354, 356, 362],
  [280, 282, 284, 292, 294, 296, 298, 302, 304, 306],
  [28, 36, 38, 44, 46, 50, 142, 154, 160, 166, 280, 284, 286, 296, 298, 302],
  [64, 66, 80, 286, 298, 304, 338, 340, 350, 352, 356, 358, 362],
  [28, 36, 40, 44, 46, 50, 340, 342, 344, 352, 354, 358],
  [338, 340, 344, 350, 352, 354, 358, 362],
  [64, 76, 78, 308, 310, 312, 322, 324, 332, 334],
  [118, 132, 136, 338, 340, 344, 350, 352, 354, 362]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [232, 234, 238, 242, 246, 248, 282, 284, 294, 298, 302, 304, 342, 352, 356, 362],
  [56, 64, 68, 72, 78, 234, 238, 244, 248, 250, 342, 344, 352, 354, 358],
  [28, 38, 40, 44, 46, 48, 308, 312, 314, 324, 326, 328, 340, 342, 346, 352, 354, 356],
  [28, 38, 40, 44, 48, 308, 312, 314, 324, 328, 340, 342, 346, 352, 356],
  [36, 38, 40, 44, 46, 48, 50, 52, 54, 378],
  [112, 118, 124, 128, 132, 138, 232, 238, 242, 248, 342, 346, 352, 356, 358, 362],
  [232, 238, 242, 246, 248, 250, 308, 314, 324, 328, 342, 346, 352, 356],
  [238, 242, 244, 252, 262, 264, 268, 274, 276, 278, 280, 286, 292, 296, 302, 304, 306],
  [56, 64, 68, 72, 78, 82, 234, 238, 244, 248, 342, 344, 352, 354, 358, 362],
  [232, 238, 242, 246, 248, 308, 314, 324, 328, 334, 342, 346, 352, 356, 362],
  [262, 272, 276, 338, 340, 350, 352, 354, 358, 362],
  [66, 76, 80, 338, 340, 344, 350, 352, 358, 362],
  [114, 116, 126, 130, 132, 136, 234, 238, 242, 244, 246, 248, 252, 264, 268, 278, 342, 344, 352, 362],
  [45],
  [358, 354, 46, 50, 36, 40, 340, 342, 344, 28, 54, 42, 350],
  [385, 380, 138, 118, 132, 378, 124, 388],
  [380, 378, 138, 118, 132, 124, 388, 54, 46, 50, 36, 40, 42],
  [378, 388, 50, 54, 36, 40, 46, 138, 118, 132, 124, 42],
  [193, 332, 328, 314],
  [170, 182, 192, 184, 314, 328, 46, 48, 50, 36, 40]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [171, 184, 46, 50, 36, 54, 28, 310, 322, 328, 332],
  [184, 310, 46, 50, 36, 54, 28, 322, 328, 332, 314, 48, 40],
  [335, 36, 50, 40, 46, 54, 28, 48],
  [185, 36, 50, 40, 46],
  [389, 314, 332, 328, 334],
  [387, 54, 50, 46, 36, 40],
  [375, 314, 334, 328, 332],
  [378, 314, 328, 332, 334, 46, 50, 54, 36, 40],
  [314, 332, 46, 50, 36, 40, 42, 328, 54, 334],
  [332, 328, 28, 46, 50, 48, 36, 40, 42, 54],
  [328, 52, 46, 50, 28, 48],
  [52, 50, 48, 46, 28],
  [329, 50, 48, 46, 28],
  [379, 54, 46, 50, 36, 40, 42],
  [388, 374, 54, 48, 50, 36, 38, 40, 378, 46],
  [64, 82, 72, 78, 234, 238, 244, 248, 250, 342, 344, 352, 354, 358, 368, 80, 68, 66, 378, 380],
  [65, 66, 72, 80, 232, 236, 238, 246, 250],
  [66, 68, 78, 234, 238, 244, 248, 250, 342, 344, 352, 354, 358, 368, 80, 72, 378, 380, 232, 236, 246],
  [69, 80, 72, 232, 236, 238, 246, 250],
  [80, 78, 72, 234, 238, 244, 248, 250, 342, 344, 352, 354, 358, 368, 378, 380, 232, 236, 246]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [78, 72, 234, 238, 244, 248, 250, 342, 344, 352, 354, 358, 368, 378, 380, 232, 236, 246],
  [73, 368, 378, 380],
  [354, 342, 28, 46, 38, 40, 328, 324, 326, 308, 312, 314, 48, 352, 78, 238, 250, 344, 368, 378, 380, 232, 236, 246],
  [342, 352, 28, 38, 40, 328, 324, 308, 312, 314, 48, 46, 326, 78, 238, 250, 344, 368, 378, 380, 232, 236, 246],
  [343, 42, 28, 54, 46, 50, 36, 40],
  [232, 246, 238, 308, 250, 314, 324, 328, 342, 346, 352, 356, 28, 38, 40, 312, 48, 46, 326, 78, 344, 368, 378, 380],
  [269, 382, 380, 368, 378],
  [274, 276, 244, 250, 234, 248, 242, 264, 342, 344, 352, 358, 382, 262, 368, 278, 378, 380, 238],
  [277, 264, 238, 244, 250, 234, 248, 242, 268, 342, 344, 352, 358],
  [274, 264, 250, 234, 248, 242, 244, 342, 344, 352, 358, 382, 368, 378, 380, 238],
  [264, 246, 238, 250, 242, 236, 234, 248, 244, 342, 344, 352, 358, 382, 368, 378, 380],
  [233, 248, 250, 238, 342, 344, 352, 358, 382, 368, 378, 380],
  [265, 236, 238, 250, 242],
  [125, 232, 242, 236, 250, 238],
  [118, 132, 242, 236, 136, 232, 238, 250, 380, 378, 372, 368, 382],
  [119, 272],
  [136, 272, 242, 236, 232, 238, 250, 380, 378, 372, 368, 382],
  [248, 238, 342, 346, 352, 356, 358, 362, 250, 380, 378, 372, 368, 382, 344, 308, 314, 324, 328, 28, 38, 40, 312, 48, 46, 326, 78],
  [238, 250, 308, 314, 324, 328, 342, 346, 352, 356, 28, 38, 40, 312, 48, 46, 326, 78, 344, 368, 378, 380, 358, 362, 372, 382],
  [251, 346, 314, 324, 328, 334, 342, 308, 352, 356, 362]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [246, 242, 232, 250, 308, 238, 314, 324, 328, 342, 346, 352, 356],
  [380, 242, 232, 238, 248, 342, 346, 352, 356, 358, 362, 236, 250, 378, 234, 244, 344, 46, 54, 48, 50, 36, 38, 40],
  [381, 54, 48, 50, 36, 38, 40, 46],
  [346, 356, 232, 242, 352, 238, 250, 46, 48, 50, 28],
  [347, 50, 46, 36, 40, 28, 54, 42],
  [353, 50, 36, 40, 42, 46, 54, 28],
  [232, 238, 66, 56, 80, 76, 356, 46, 48, 50, 28],
  [238, 356, 358, 344, 46, 48, 50, 28],
  [356, 358, 344, 46, 48, 50, 28],
  [358, 344, 50, 46, 28, 48],
  [359, 38, 28, 46, 48, 40, 328, 324, 326, 308, 312, 314],
  [50, 46, 28, 48],
  [51],
  [48, 28],
  [239],
  [325, 28],
  [334, 328, 28],
  [275, 338, 340, 350, 352, 354, 358, 362],
  [129, 28],
  [132, 138, 124, 28]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [146, 148, 242, 268, 140, 234, 156, 244, 162, 274, 264, 252, 276, 278, 28, 158],
  [148, 158, 156, 140, 162, 242, 268, 234, 244, 274, 264, 252, 276, 278, 28],
  [287],
  [149, 262],
  [144, 166, 140, 156, 158, 162, 148, 28],
  [235],
  [137, 28],
  [138, 124, 272, 28],
  [284, 280, 166, 142, 160, 154, 296, 298, 28],
  [354, 340, 276, 304, 262, 274, 302, 356, 362, 28, 358],
  [66, 80, 344, 338, 340, 350, 352, 358, 362, 298, 304, 356],
  [179, 182, 274, 170, 192, 262, 264, 272, 184],
  [183, 328, 28],
  [328, 262, 274, 264, 272, 28],
  [329, 274, 272],
  [177, 46, 36, 40],
  [189, 332, 328, 314],
  [328, 28],
  [293, 28],
  [303, 28]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [163, 262, 302, 274],
  [133, 272, 28],
  [79, 246, 232, 250, 236],
  [65, 246, 250, 232, 236],
  [340, 362, 64, 304, 66, 80, 356, 358, 298, 276, 262, 274, 28],
  [305, 166, 142, 160, 154, 28],
  [345, 304, 276, 302, 262, 274],
  [340, 354, 344, 125, 28],
  [237, 362, 132, 278, 114, 136, 344, 126, 116, 130, 264, 268, 342, 252, 352],
  [304, 64, 266, 276, 252, 256, 262, 340, 356, 362, 28, 66, 358, 80, 274],
  [141, 280, 28, 284, 296, 298],
  [280, 284, 266, 276, 252, 256, 262, 304, 28, 141, 298],
  [67, 332, 308, 310, 312, 322, 324, 334],
  [243, 65],
  [249],
  [245],
  [341, 268, 274, 242, 264, 252, 250],
  [28, 54, 358, 344, 353],
  [54, 358, 344, 353],
  [55]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [48],
  [274, 242, 344, 358, 250],
  [124, 232, 250, 242, 272],
  [232, 362, 278, 344, 264, 268, 252, 242, 250, 272],
  [233, 276, 252, 268, 262, 272],
  [363],
  [272, 344, 242, 250],
  [132, 340, 354, 350, 344, 338],
  [156, 166, 278, 148, 242, 140, 162, 274, 264, 252, 276, 268],
  [166, 154, 305, 278, 148, 242, 162, 274, 264, 252, 276, 268],
  [167, 274, 268, 278, 276, 242, 252, 264],
  [344, 242, 250],
  [242, 250],
  [354, 340, 304, 274, 64, 78],
  [340, 304, 64, 252, 274, 78],
  [341, 64, 78],
  [304, 350, 276, 252, 256, 262, 64, 340, 266, 338, 80, 356, 358],
  [159, 280, 284, 298, 296],
  [143],
  [145, 305]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [305, 140, 156, 166, 158, 148],
  [78, 252, 304, 276, 350, 64, 340, 338, 356, 358],
  [79, 344, 358, 340],
  [253],
  [358, 340, 274, 304],
  [340, 274, 304],
  [280, 298, 274, 242, 141, 304],
  [298, 141, 242, 274, 304],
  [299, 276, 266, 256, 262],
  [243, 341],
  [274, 304],
  [357],
  [354, 358, 340, 276, 262, 272],
  [358, 340, 304],
  [340, 304],
  [157],
  [139, 278, 268, 251, 344, 264],
  [275, 251, 344],
  [341],
  [166]
]

def rowsAtPart28 : Array (List ℕ) := #[
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 200 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])) else (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])))) else (if i < 420 then (if i < 340 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD [])) else (if i < 380 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []))) else (if i < 500 then (if i < 460 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []) else (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD [])) else (if i < 540 then (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD []) else (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 4, 5),
  (1, 1, 4, 10),
  (1, 1, 4, 12),
  (1, 1, 5, 6),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 10),
  (1, 1, 5, 11),
  (1, 1, 5, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 5, 13),
  (1, 1, 6, 10),
  (1, 1, 6, 12),
  (1, 1, 7, 8),
  (1, 1, 7, 10),
  (1, 1, 7, 12),
  (1, 1, 8, 10),
  (1, 1, 8, 12),
  (1, 1, 9, 10),
  (1, 1, 9, 12),
  (1, 1, 10, 11),
  (1, 1, 10, 12),
  (1, 1, 10, 13),
  (1, 1, 11, 12),
  (1, 1, 12, 13),
  (1, 2, 0, 4),
  (1, 2, 0, 5),
  (1, 2, 0, 6),
  (1, 2, 0, 10),
  (1, 2, 0, 11)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 0, 12),
  (1, 2, 0, 13),
  (1, 2, 4, 5),
  (1, 2, 4, 8),
  (1, 2, 4, 10),
  (1, 2, 4, 12),
  (1, 2, 5, 6),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 5, 11),
  (1, 2, 6, 8),
  (1, 2, 6, 10),
  (1, 2, 6, 12),
  (1, 2, 8, 10),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 10, 13)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 11, 12),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 10),
  (1, 4, 0, 12),
  (1, 4, 0, 13),
  (1, 4, 1, 3),
  (1, 4, 1, 6),
  (1, 4, 1, 8),
  (1, 4, 1, 10),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 10),
  (1, 4, 2, 13),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 10),
  (1, 4, 6, 12),
  (1, 4, 7, 8),
  (1, 4, 7, 10),
  (1, 4, 7, 13),
  (1, 4, 8, 10),
  (1, 4, 8, 12),
  (1, 4, 8, 13),
  (1, 4, 9, 10),
  (1, 4, 9, 13),
  (1, 4, 10, 12),
  (1, 4, 10, 13),
  (1, 4, 12, 13),
  (1, 5, 0, 1),
  (1, 5, 0, 4)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 0, 7),
  (1, 5, 0, 8),
  (1, 5, 0, 10),
  (1, 5, 0, 11),
  (1, 5, 0, 13),
  (1, 5, 1, 2),
  (1, 5, 1, 3),
  (1, 5, 1, 4),
  (1, 5, 1, 8),
  (1, 5, 1, 9),
  (1, 5, 1, 11),
  (1, 5, 1, 13),
  (1, 5, 2, 3),
  (1, 5, 2, 4),
  (1, 5, 2, 7),
  (1, 5, 2, 8),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 13),
  (1, 5, 3, 7)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 3, 8),
  (1, 5, 3, 9),
  (1, 5, 3, 13),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 13),
  (1, 5, 7, 8),
  (1, 5, 7, 9),
  (1, 5, 7, 11),
  (1, 5, 8, 9),
  (1, 5, 8, 10),
  (1, 5, 8, 11),
  (1, 5, 8, 13),
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 13),
  (1, 5, 10, 11)
]

def keysAtPart7 : Array (Key) := #[
  (1, 5, 11, 13),
  (1, 6, 1, 2),
  (1, 6, 1, 3),
  (1, 6, 1, 4),
  (1, 6, 1, 7),
  (1, 6, 1, 8),
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 2, 5),
  (1, 6, 2, 7),
  (1, 6, 2, 10),
  (1, 6, 2, 12),
  (1, 6, 3, 7),
  (1, 6, 4, 5),
  (1, 6, 4, 7),
  (1, 6, 4, 10),
  (1, 6, 4, 12),
  (1, 6, 5, 7)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 11),
  (1, 6, 7, 8),
  (1, 6, 7, 9),
  (1, 6, 7, 10),
  (1, 6, 7, 11),
  (1, 6, 7, 12),
  (1, 6, 8, 10),
  (1, 6, 8, 12),
  (1, 6, 9, 10),
  (1, 6, 9, 12),
  (1, 6, 10, 11),
  (1, 6, 11, 12),
  (1, 8, 4, 5),
  (1, 8, 4, 6),
  (1, 8, 4, 7),
  (1, 8, 4, 9),
  (1, 8, 4, 10),
  (1, 8, 4, 11)
]

def keysAtPart9 : Array (Key) := #[
  (1, 8, 4, 12),
  (1, 8, 4, 13),
  (1, 8, 5, 6),
  (1, 8, 5, 9),
  (1, 8, 5, 11),
  (1, 8, 5, 13),
  (1, 8, 6, 7),
  (1, 8, 6, 9),
  (1, 8, 6, 10),
  (1, 8, 6, 11),
  (1, 8, 6, 12),
  (1, 8, 7, 9),
  (1, 8, 7, 11),
  (1, 8, 7, 13),
  (1, 8, 9, 10),
  (1, 8, 9, 11),
  (1, 8, 9, 12),
  (1, 8, 9, 13),
  (1, 8, 10, 11),
  (1, 8, 10, 13)
]

def keysAtPart10 : Array (Key) := #[
  (1, 8, 11, 12),
  (1, 8, 11, 13),
  (1, 8, 12, 13),
  (1, 9, 0, 5),
  (1, 9, 0, 6),
  (1, 9, 0, 10),
  (1, 9, 0, 11),
  (1, 9, 0, 12),
  (1, 9, 0, 13),
  (1, 9, 2, 10),
  (1, 9, 2, 11),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 10),
  (1, 9, 5, 11),
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 7, 10)
]

def keysAtPart11 : Array (Key) := #[
  (1, 9, 7, 11),
  (1, 9, 8, 10),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 10, 13),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 10, 0, 1),
  (1, 10, 0, 2),
  (1, 10, 0, 3),
  (1, 10, 0, 6),
  (1, 10, 0, 7),
  (1, 10, 0, 9),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 1, 3),
  (1, 10, 2, 3)
]

def keysAtPart12 : Array (Key) := #[
  (1, 10, 2, 6),
  (1, 10, 2, 8),
  (1, 10, 2, 9),
  (1, 10, 2, 11),
  (1, 10, 2, 12),
  (1, 10, 2, 13),
  (1, 10, 3, 6),
  (1, 10, 3, 7),
  (1, 10, 3, 8),
  (1, 10, 3, 9),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 6, 8),
  (1, 10, 6, 9),
  (1, 10, 6, 12),
  (1, 10, 7, 8),
  (1, 10, 7, 9),
  (1, 10, 8, 11),
  (1, 10, 8, 12)
]

def keysAtPart13 : Array (Key) := #[
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 11, 12),
  (1, 11, 0, 10),
  (1, 11, 0, 12),
  (1, 11, 1, 3),
  (1, 11, 1, 8),
  (1, 11, 1, 10),
  (1, 11, 1, 12),
  (1, 11, 1, 13),
  (1, 11, 2, 10),
  (1, 11, 2, 12),
  (1, 11, 3, 7),
  (1, 11, 3, 12),
  (1, 11, 3, 13),
  (1, 11, 7, 8),
  (1, 11, 7, 10),
  (1, 11, 7, 13),
  (1, 11, 8, 10),
  (1, 11, 8, 12)
]

def keysAtPart14 : Array (Key) := #[
  (1, 11, 8, 13),
  (1, 11, 9, 10),
  (1, 11, 9, 12),
  (1, 11, 10, 12),
  (1, 11, 10, 13),
  (1, 11, 12, 13),
  (1, 12, 1, 3),
  (1, 12, 1, 4),
  (1, 12, 1, 9),
  (1, 12, 1, 10),
  (1, 12, 1, 11),
  (1, 12, 2, 3),
  (1, 12, 2, 4),
  (1, 12, 2, 5),
  (1, 12, 2, 8),
  (1, 12, 2, 9),
  (1, 12, 2, 10),
  (1, 12, 2, 11),
  (1, 12, 2, 13),
  (1, 12, 3, 4)
]

def keysAtPart15 : Array (Key) := #[
  (1, 12, 3, 5),
  (1, 12, 3, 7),
  (1, 12, 3, 8),
  (1, 12, 3, 9),
  (1, 12, 3, 10),
  (1, 12, 3, 11),
  (1, 12, 3, 13),
  (1, 12, 4, 5),
  (1, 12, 4, 7),
  (1, 12, 4, 8),
  (1, 12, 4, 9),
  (1, 12, 4, 10),
  (1, 12, 4, 11),
  (1, 12, 4, 13),
  (1, 12, 5, 8),
  (1, 12, 5, 9),
  (1, 12, 5, 11),
  (1, 12, 7, 8),
  (1, 12, 7, 9),
  (1, 12, 7, 10)
]

def keysAtPart16 : Array (Key) := #[
  (1, 12, 7, 11),
  (1, 12, 8, 9),
  (1, 12, 8, 10),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 9, 10),
  (1, 12, 9, 11),
  (1, 12, 9, 13),
  (1, 12, 10, 11),
  (1, 12, 11, 13),
  (1, 13, 2, 5),
  (1, 13, 2, 10),
  (1, 13, 2, 12),
  (1, 13, 4, 5),
  (1, 13, 4, 10),
  (1, 13, 4, 12),
  (1, 13, 5, 7),
  (1, 13, 5, 8),
  (1, 13, 5, 9),
  (1, 13, 5, 11)
]

def keysAtPart17 : Array (Key) := #[
  (1, 13, 7, 8),
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 7, 12),
  (1, 13, 8, 10),
  (1, 13, 8, 12),
  (1, 13, 9, 10),
  (1, 13, 9, 12),
  (1, 13, 10, 11),
  (1, 13, 11, 12),
  (2, 10966, 0, 0),
  (2, 4483, 0, 0),
  (2, 10962, 0, 0),
  (2, 5410, 0, 0),
  (2, 5411, 0, 0),
  (2, 13538, 0, 0),
  (2, 2967, 0, 0),
  (2, 12514, 0, 0),
  (2, 9570, 0, 0),
  (2, 903, 0, 0)
]

def keysAtPart18 : Array (Key) := #[
  (2, 391, 0, 0),
  (2, 1314, 0, 0),
  (2, 13475, 0, 0),
  (2, 13191, 0, 0),
  (2, 12707, 0, 0),
  (2, 9474, 0, 0),
  (2, 15255, 0, 0),
  (2, 11618, 0, 0),
  (2, 10950, 0, 0),
  (2, 8902, 0, 0),
  (2, 10838, 0, 0),
  (2, 12098, 0, 0),
  (2, 1702, 0, 0),
  (2, 16327, 0, 0),
  (2, 5283, 0, 0),
  (2, 11090, 0, 0),
  (2, 9378, 0, 0),
  (2, 15335, 0, 0),
  (2, 11490, 0, 0),
  (2, 8854, 0, 0)
]

def keysAtPart19 : Array (Key) := #[
  (2, 11458, 0, 0),
  (2, 13287, 0, 0),
  (2, 5015, 0, 0),
  (2, 15319, 0, 0),
  (2, 11159, 0, 0),
  (2, 14279, 0, 0),
  (2, 13603, 0, 0),
  (2, 919, 0, 0),
  (2, 10454, 0, 0),
  (2, 8918, 0, 0),
  (2, 5346, 0, 0),
  (2, 13990, 0, 0),
  (2, 10183, 0, 0),
  (2, 15351, 0, 0),
  (2, 13506, 0, 0),
  (2, 11719, 0, 0),
  (2, 13474, 0, 0),
  (2, 11223, 0, 0),
  (2, 12775, 0, 0),
  (2, 9175, 0, 0)
]

def keysAtPart20 : Array (Key) := #[
  (2, 6838, 0, 0),
  (2, 13478, 0, 0),
  (2, 14482, 0, 0),
  (2, 14994, 0, 0),
  (2, 131, 0, 0),
  (2, 4758, 0, 0),
  (2, 14998, 0, 0),
  (2, 1670, 0, 0),
  (2, 5286, 0, 0),
  (2, 6806, 0, 0),
  (2, 11207, 0, 0),
  (2, 10711, 0, 0),
  (2, 7846, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 360 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0))) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(4, 29), (15, 39), (23, 43), (26, 49), (27, 53), (375, 0)],
  [(413, 45), (353, 362), (396, 352), (324, 0)],
  [(331, 369), (334, 373), (346, 383), (382, 0)],
  [(415, 385), (354, 374), (330, 369), (333, 373), (338, 383), (382, 0)],
  [(413, 45), (416, 380), (337, 375), (344, 385), (374, 0)],
  [(149, 171), (153, 173), (158, 177), (167, 183), (169, 185), (171, 187), (173, 191), (384, 0)],
  [(364, 178), (150, 173), (155, 177), (161, 187), (162, 191), (366, 0)],
  [(413, 45), (141, 173), (142, 175), (143, 177), (146, 187), (148, 191), (390, 0)],
  [(413, 45), (420, 171), (418, 193), (419, 182), (151, 173), (154, 175), (156, 177), (164, 187), (166, 191), (390, 0)],
  [(413, 45), (269, 311), (274, 315), (277, 323), (284, 329), (285, 333), (418, 193), (421, 184), (145, 171), (160, 179), (163, 183), (168, 189), (362, 0)],
  [(413, 45), (145, 171), (160, 179), (163, 183), (168, 189), (169, 193), (362, 0)],
  [(332, 369), (335, 373), (343, 379), (345, 381), (347, 383), (349, 387), (356, 0)],
  [(413, 45), (339, 375), (342, 379), (348, 385), (349, 389), (374, 0)],
  [(330, 369), (333, 373), (336, 379), (337, 381), (338, 383), (339, 387), (356, 0)],
  [(413, 45), (424, 389), (426, 375), (425, 387), (374, 384), (331, 369), (334, 373), (344, 381), (346, 383), (356, 0)],
  [(424, 389), (426, 375), (427, 378), (340, 381), (341, 385), (354, 0)],
  [(413, 45), (422, 335), (428, 314), (265, 311), (272, 323), (355, 0)],
  [(413, 45), (352, 38), (10, 37), (13, 41), (14, 43), (20, 55), (422, 335), (429, 332), (268, 311), (279, 325), (358, 0)],
  [(413, 45), (430, 328), (352, 38), (267, 311), (276, 323), (283, 333), (284, 335), (10, 37), (357, 0)],
  [(413, 45), (267, 311), (276, 323), (283, 333), (284, 335), (431, 52), (357, 36), (12, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(336, 375), (340, 381), (341, 385), (343, 389), (354, 0)],
  [(413, 45), (351, 380), (374, 384), (344, 0)],
  [(401, 56), (360, 76), (38, 0)],
  [(35, 57), (44, 77), (388, 0)],
  [(436, 65), (401, 56), (435, 82), (41, 0)],
  [(37, 57), (46, 67), (51, 77), (388, 0)],
  [(438, 69), (437, 66), (36, 57), (42, 65), (401, 0)],
  [(439, 80), (40, 57), (45, 65), (52, 69), (401, 0)],
  [(43, 65), (47, 67), (50, 69), (53, 77), (54, 79), (55, 81), (56, 83), (360, 0)],
  [(413, 45), (441, 73), (350, 242), (183, 235), (194, 245), (196, 249), (440, 358), (297, 341), (316, 347), (328, 357), (402, 0)],
  [(413, 45), (442, 354), (295, 341), (315, 347), (325, 357), (403, 0)],
  [(286, 339), (291, 341), (299, 345), (301, 351), (302, 353), (303, 355), (305, 359), (306, 363), (397, 0)],
  [(443, 236), (187, 243), (190, 249), (406, 0)],
  [(212, 263), (215, 265), (221, 273), (222, 275), (223, 277), (224, 279), (359, 0)],
  [(359, 272), (446, 269), (205, 253), (391, 0)],
  [(207, 253), (228, 275), (391, 0)],
  [(446, 269), (391, 252), (448, 277), (203, 263), (208, 279), (447, 0)],
  [(446, 269), (449, 274), (448, 277), (206, 253), (214, 263), (225, 273), (368, 0)],
  [(174, 235), (175, 237), (177, 243), (178, 245), (179, 247), (446, 269), (450, 264), (204, 253), (211, 263), (216, 273), (218, 277), (368, 0)],
  [(204, 253), (211, 263), (215, 269), (216, 273), (217, 275), (218, 277), (369, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(62, 113), (76, 119), (83, 129), (85, 133), (86, 137), (389, 0)],
  [(453, 125), (387, 138), (65, 113), (92, 129), (379, 0)],
  [(61, 113), (66, 115), (72, 117), (76, 125), (77, 127), (78, 129), (79, 131), (80, 137), (81, 139), (377, 0)],
  [(455, 119), (453, 125), (454, 132), (63, 113), (69, 115), (74, 117), (88, 127), (90, 129), (93, 131), (96, 139), (377, 0)],
  [(451, 233), (445, 246), (184, 235), (189, 237), (195, 243), (198, 245), (452, 265), (453, 125), (449, 274), (225, 273), (455, 119), (456, 136), (64, 113), (91, 129), (95, 133), (97, 139), (405, 0)],
  [(457, 248), (180, 233), (200, 247), (445, 0)],
  [(181, 233), (193, 239), (197, 243), (201, 247), (202, 249), (409, 0)],
  [(370, 236), (406, 248), (190, 0)],
  [(452, 265), (453, 125), (351, 388), (332, 369), (335, 373), (347, 383), (449, 274), (225, 273), (455, 119), (456, 136), (64, 113), (91, 129), (95, 133), (97, 139), (405, 0)],
  [(337, 375), (340, 379), (345, 389), (434, 0)],
  [(413, 45), (431, 52), (432, 329), (12, 37), (19, 39), (22, 41), (25, 43), (34, 55), (429, 332), (433, 379), (444, 343), (462, 381), (264, 309), (271, 313), (273, 315), (279, 325), (403, 340), (460, 246), (292, 345), (297, 359), (298, 363), (184, 235), (189, 237), (198, 245), (200, 249), (461, 0)],
  [(413, 45), (293, 341), (300, 343), (307, 345), (314, 353), (315, 355), (316, 359), (396, 0)],
  [(294, 341), (302, 343), (309, 345), (317, 351), (321, 355), (323, 359), (414, 0)],
  [(413, 45), (431, 52), (432, 329), (12, 37), (19, 39), (22, 41), (25, 43), (34, 55), (422, 335), (429, 332), (433, 379), (444, 343), (462, 381), (464, 347), (465, 353), (264, 309), (271, 313), (273, 315), (279, 325), (351, 388), (403, 340), (332, 369), (298, 363), (441, 73), (459, 251), (463, 242), (187, 237), (195, 247), (388, 0)],
  [(413, 45), (431, 52), (432, 329), (12, 37), (19, 39), (22, 41), (25, 43), (34, 55), (422, 335), (429, 332), (433, 379), (444, 343), (462, 381), (464, 347), (465, 353), (264, 309), (271, 313), (273, 315), (279, 325), (282, 327), (351, 388), (403, 340), (332, 369), (335, 373), (347, 383), (298, 363), (459, 251), (458, 78), (39, 57), (49, 67), (57, 77), (60, 81), (466, 232), (180, 249), (451, 0)],
  [(467, 238), (176, 233), (186, 237), (191, 243), (192, 247), (193, 251), (370, 0)],
  [(431, 52), (468, 356), (12, 37), (22, 41), (25, 43), (34, 55), (296, 341), (304, 343), (319, 351), (325, 355), (414, 0)],
  [(413, 45), (297, 341), (305, 343), (316, 347), (323, 353), (328, 357), (403, 0)],
  [(413, 45), (431, 52), (432, 329), (12, 37), (19, 39), (22, 41), (25, 43), (34, 55), (429, 332), (444, 343), (464, 347), (465, 353), (264, 309), (271, 313), (273, 315), (279, 325), (282, 327), (470, 359), (469, 344), (292, 341), (311, 357), (403, 0)],
  [(413, 45), (7, 29), (18, 39), (30, 49), (33, 53), (352, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(413, 45), (472, 51), (471, 46), (16, 39), (29, 53), (352, 0)],
  [(176, 233), (186, 237), (191, 243), (192, 247), (193, 251), (370, 0)],
  [(413, 45), (472, 51), (266, 311), (275, 323), (278, 329), (279, 333), (280, 335), (473, 48), (11, 37), (28, 47), (355, 0)],
  [(472, 51), (473, 48), (475, 325), (11, 37), (21, 41), (24, 43), (28, 47), (31, 53), (32, 55), (358, 310), (433, 379), (265, 315), (268, 333), (427, 0)],
  [(214, 263), (225, 273), (228, 277), (410, 0)],
  [(413, 45), (68, 115), (83, 125), (87, 127), (90, 133), (92, 139), (473, 48), (11, 37), (28, 47), (31, 53), (378, 0)],
  [(472, 51), (473, 48), (478, 129), (11, 37), (21, 41), (24, 43), (28, 47), (31, 53), (32, 55), (367, 114), (433, 379), (66, 119), (70, 137), (417, 388), (332, 369), (335, 373), (345, 381), (347, 383), (387, 0)],
  [(413, 45), (472, 51), (474, 239), (473, 48), (372, 166), (11, 37), (21, 41), (28, 47), (31, 53), (118, 145), (376, 0)],
  [(480, 146), (106, 143), (112, 145), (119, 155), (122, 167), (383, 0)],
  [(232, 281), (238, 283), (239, 285), (246, 293), (247, 295), (248, 297), (249, 299), (250, 303), (251, 305), (252, 307), (393, 0)],
  [(482, 287), (99, 141), (107, 143), (113, 145), (123, 155), (124, 157), (125, 159), (126, 161), (127, 163), (128, 167), (373, 0)],
  [(413, 45), (472, 51), (473, 48), (11, 37), (21, 41), (28, 47), (31, 53), (376, 146), (106, 143), (119, 155), (383, 0)],
  [(474, 239), (174, 233), (182, 237), (183, 243), (184, 247), (185, 251), (350, 0)],
  [(86, 125), (95, 133), (97, 139), (479, 0)],
  [(478, 129), (479, 132), (486, 137), (63, 113), (69, 115), (74, 117), (88, 127), (93, 131), (377, 0)],
  [(413, 45), (472, 51), (482, 287), (473, 48), (11, 37), (17, 39), (28, 47), (31, 53), (394, 302), (380, 304), (262, 0)],
  [(413, 45), (472, 51), (482, 287), (473, 48), (11, 37), (21, 41), (24, 43), (28, 47), (32, 55), (444, 343), (465, 353), (396, 344), (287, 339), (308, 351), (392, 0)],
  [(482, 287), (411, 76), (395, 64), (44, 0)],
  [(150, 173), (161, 187), (363, 0)],
  [(472, 51), (144, 171), (159, 179), (163, 185), (165, 189), (167, 193), (473, 48), (11, 37), (21, 41), (24, 43), (28, 47), (386, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(413, 45), (472, 51), (473, 48), (476, 334), (492, 183), (11, 37), (21, 41), (28, 47), (32, 55), (269, 311), (274, 315), (277, 323), (285, 333), (423, 185), (418, 193), (420, 171), (491, 179), (362, 188), (152, 173), (170, 187), (363, 0)],
  [(263, 309), (267, 311), (270, 313), (276, 323), (278, 325), (281, 327), (283, 333), (284, 335), (381, 0)],
  [(413, 45), (472, 51), (143, 171), (155, 179), (156, 183), (157, 189), (158, 193), (362, 0)],
  [(147, 171), (152, 173), (157, 177), (165, 183), (168, 185), (170, 187), (172, 191), (384, 0)],
  [(413, 45), (472, 51), (473, 48), (476, 334), (492, 183), (11, 37), (21, 41), (28, 47), (32, 55), (269, 311), (274, 315), (277, 323), (285, 333), (423, 185), (495, 177), (418, 193), (496, 189), (420, 171), (362, 178), (150, 173), (161, 187), (162, 191), (366, 0)],
  [(413, 45), (482, 287), (233, 281), (240, 285), (253, 297), (254, 299), (255, 305), (473, 48), (11, 37), (17, 39), (28, 47), (31, 53), (380, 0)],
  [(413, 45), (482, 287), (236, 281), (243, 285), (258, 297), (260, 299), (262, 305), (473, 48), (11, 37), (17, 39), (28, 47), (31, 53), (380, 0)],
  [(482, 287), (103, 141), (110, 143), (117, 145), (131, 155), (134, 157), (137, 159), (139, 161), (140, 167), (385, 0)],
  [(85, 125), (96, 139), (487, 0)],
  [(474, 239), (39, 57), (49, 67), (54, 73), (57, 77), (60, 81), (388, 0)],
  [(474, 239), (42, 67), (43, 73), (45, 81), (436, 0)],
  [(472, 51), (482, 287), (473, 48), (499, 303), (11, 37), (21, 41), (24, 43), (28, 47), (32, 55), (489, 354), (465, 353), (288, 339), (318, 351), (395, 0)],
  [(237, 281), (244, 285), (259, 297), (261, 299), (488, 0)],
  [(482, 287), (287, 339), (292, 341), (308, 351), (309, 353), (310, 355), (311, 357), (313, 363), (392, 0)],
  [(413, 45), (472, 51), (76, 119), (85, 133), (86, 137), (473, 48), (11, 37), (21, 41), (24, 43), (28, 47), (32, 55), (444, 343), (465, 353), (396, 358), (290, 339), (320, 351), (329, 363), (399, 0)],
  [(474, 239), (485, 235), (187, 243), (188, 245), (189, 247), (190, 249), (412, 0)],
  [(482, 287), (473, 48), (504, 298), (11, 37), (17, 39), (24, 43), (31, 53), (235, 281), (242, 285), (257, 295), (371, 0)],
  [(98, 143), (100, 155), (102, 161), (104, 167), (488, 0)],
  [(472, 51), (482, 287), (473, 48), (498, 293), (499, 303), (510, 296), (11, 37), (17, 39), (21, 41), (24, 43), (28, 47), (31, 53), (256, 295), (365, 0)],
  [(42, 65), (48, 77), (49, 79), (398, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(177, 233), (187, 237), (195, 247), (197, 251), (503, 0)],
  [(474, 239), (180, 233), (190, 237), (196, 243), (200, 247), (202, 251), (350, 0)],
  [(474, 239), (178, 233), (188, 237), (194, 243), (198, 247), (199, 251), (350, 0)],
  [(474, 239), (485, 235), (514, 249), (515, 245), (291, 343), (292, 345), (294, 353), (297, 359), (391, 0)],
  [(472, 51), (473, 48), (294, 341), (302, 343), (317, 351), (321, 355), (324, 363), (11, 37), (21, 41), (24, 43), (28, 47), (353, 0)],
  [(413, 45), (472, 51), (517, 28), (0, 37), (1, 39), (2, 41), (3, 43), (5, 47), (6, 49), (8, 53), (433, 379), (404, 0)],
  [(9, 29), (32, 49), (473, 0)],
  [(413, 45), (472, 51), (519, 55), (473, 28), (0, 37), (1, 39), (2, 41), (3, 43), (5, 47), (8, 53), (433, 379), (404, 0)],
  [(472, 51), (474, 239), (485, 235), (514, 249), (515, 245), (519, 55), (520, 48), (518, 353), (6, 29), (11, 37), (21, 41), (24, 43), (28, 47), (497, 328), (444, 343), (494, 272), (205, 253), (216, 265), (221, 269), (391, 0)],
  [(474, 239), (520, 48), (455, 119), (6, 29), (478, 129), (486, 137), (487, 138), (501, 133), (65, 113), (379, 0)],
  [(472, 51), (474, 239), (519, 55), (520, 48), (522, 124), (6, 29), (11, 37), (21, 41), (24, 43), (28, 47), (67, 115), (73, 117), (82, 127), (84, 131), (85, 133), (86, 137), (453, 236), (444, 343), (465, 353), (508, 0)],
  [(474, 239), (175, 237), (177, 243), (179, 247), (181, 251), (368, 0)],
  [(413, 45), (472, 51), (520, 48), (298, 341), (306, 343), (313, 345), (324, 353), (327, 355), (329, 359), (6, 29), (11, 37), (21, 41), (28, 47), (396, 0)],
  [(520, 48), (525, 363), (6, 29), (497, 328), (494, 274), (206, 253), (214, 263), (217, 265), (222, 269), (228, 277), (229, 279), (524, 233), (523, 0)],
  [(472, 51), (519, 55), (520, 48), (525, 363), (6, 29), (11, 37), (21, 41), (24, 43), (28, 47), (486, 137), (507, 125), (465, 353), (479, 138), (399, 118), (81, 0)],
  [(474, 239), (485, 235), (515, 245), (520, 48), (372, 146), (6, 29), (121, 159), (481, 0)],
  [(413, 45), (472, 51), (482, 287), (520, 48), (237, 281), (244, 285), (259, 297), (261, 299), (262, 303), (6, 29), (11, 37), (17, 39), (28, 47), (510, 141), (528, 156), (108, 143), (133, 161), (394, 0)],
  [(485, 235), (515, 245), (520, 48), (104, 141), (122, 147), (128, 149), (135, 157), (138, 159), (140, 163), (6, 29), (480, 0)],
  [(472, 51), (482, 287), (519, 55), (520, 48), (525, 363), (526, 272), (6, 29), (11, 37), (21, 41), (24, 43), (28, 47), (205, 253), (213, 263), (216, 265), (221, 269), (225, 275), (226, 277), (227, 279), (499, 303), (465, 353), (483, 149), (516, 341), (521, 358), (530, 167), (500, 163), (290, 339), (320, 351), (326, 355), (328, 357), (392, 304), (237, 281), (244, 285), (259, 297), (261, 299), (529, 154), (510, 141), (129, 157), (528, 0)],
  [(482, 287), (520, 48), (525, 363), (531, 344), (6, 29), (287, 339), (292, 341), (308, 351), (309, 353), (310, 355), (311, 357), (312, 359), (497, 328), (499, 303), (477, 275), (494, 272), (205, 253), (213, 263), (216, 265), (221, 269), (226, 277), (227, 279), (483, 149), (500, 163), (392, 304), (530, 167), (237, 281), (244, 285), (259, 297), (261, 299), (529, 154), (510, 141), (129, 157), (528, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(413, 45), (472, 51), (482, 287), (519, 55), (520, 48), (525, 363), (6, 29), (11, 37), (21, 41), (24, 43), (28, 47), (497, 328), (499, 303), (444, 343), (465, 353), (494, 272), (213, 263), (226, 277), (506, 345), (396, 358), (290, 339), (320, 351), (328, 357), (392, 0)],
  [(520, 48), (525, 363), (533, 354), (6, 29), (325, 357), (326, 359), (475, 325), (497, 328), (263, 309), (267, 311), (270, 313), (276, 323), (283, 333), (284, 335), (494, 272), (398, 76), (512, 67), (209, 257), (213, 263), (219, 267), (226, 277), (58, 81), (509, 0)],
  [(474, 239), (485, 235), (514, 249), (515, 245), (520, 48), (525, 363), (291, 343), (292, 345), (294, 353), (295, 355), (297, 359), (6, 29), (475, 325), (497, 328), (263, 309), (267, 311), (270, 313), (276, 323), (283, 333), (284, 335), (398, 76), (38, 57), (51, 69), (53, 73), (59, 83), (408, 0)],
  [(472, 51), (482, 287), (519, 55), (520, 48), (525, 363), (6, 29), (11, 37), (17, 39), (21, 41), (24, 43), (28, 47), (31, 53), (475, 325), (497, 328), (465, 353), (263, 309), (267, 311), (270, 313), (276, 323), (283, 333), (284, 335), (512, 67), (395, 298), (235, 281), (242, 285), (257, 295), (371, 0)],
  [(520, 48), (109, 143), (130, 155), (136, 161), (138, 167), (6, 29), (488, 0)],
  [(520, 48), (98, 141), (105, 145), (107, 149), (108, 157), (109, 159), (110, 163), (111, 167), (6, 29), (484, 0)],
  [(520, 48), (538, 143), (114, 155), (116, 161), (118, 167), (6, 29), (505, 0)],
  [(413, 45), (472, 51), (482, 287), (520, 48), (538, 143), (237, 281), (244, 285), (259, 297), (261, 299), (262, 303), (539, 145), (6, 29), (11, 37), (17, 39), (28, 47), (484, 162), (131, 155), (139, 161), (394, 0)],
  [(520, 48), (534, 274), (6, 29), (210, 257), (214, 263), (220, 267), (475, 325), (497, 328), (536, 80), (263, 309), (267, 311), (270, 313), (276, 323), (283, 333), (284, 335), (58, 77), (398, 0)],
  [(413, 45), (472, 51), (519, 55), (520, 48), (525, 363), (49, 67), (57, 77), (60, 81), (518, 353), (6, 29), (11, 37), (21, 41), (24, 43), (28, 47), (444, 343), (396, 354), (288, 339), (318, 351), (411, 0)],
  [(520, 48), (203, 263), (204, 265), (205, 273), (206, 275), (6, 29), (494, 329), (493, 0)],
  [(413, 45), (472, 51), (519, 55), (520, 48), (525, 363), (543, 253), (6, 29), (11, 37), (21, 41), (24, 43), (28, 47), (475, 325), (497, 328), (499, 303), (444, 343), (465, 353), (263, 309), (267, 311), (270, 313), (276, 323), (283, 333), (284, 335), (494, 272), (512, 67), (213, 263), (226, 277), (506, 345), (396, 354), (542, 79), (288, 339), (318, 351), (534, 64), (44, 77), (45, 81), (411, 0)],
  [(482, 287), (520, 48), (525, 363), (544, 358), (6, 29), (290, 339), (320, 351), (323, 353), (326, 355), (328, 357), (497, 328), (499, 303), (494, 272), (213, 263), (226, 277), (392, 0)],
  [(474, 239), (482, 287), (515, 245), (520, 48), (543, 253), (6, 29), (497, 328), (498, 293), (499, 303), (494, 272), (209, 257), (213, 263), (216, 265), (219, 267), (221, 269), (226, 277), (227, 279), (511, 284), (241, 297), (245, 307), (407, 0)],
  [(474, 239), (485, 235), (514, 249), (525, 363), (532, 250), (545, 340), (546, 280), (181, 233), (201, 247), (291, 343), (294, 353), (296, 357), (230, 283), (231, 285), (234, 295), (236, 303), (400, 0)],
  [(482, 287), (520, 48), (543, 253), (235, 281), (242, 285), (257, 295), (261, 305), (6, 29), (11, 37), (17, 39), (24, 43), (31, 53), (371, 0)],
  [(177, 233), (187, 237), (195, 247), (197, 251), (513, 65), (502, 79), (535, 0)],
  [(472, 51), (519, 55), (520, 48), (543, 253), (545, 340), (6, 29), (11, 37), (21, 41), (24, 43), (28, 47), (31, 53), (549, 243), (497, 328), (499, 303), (494, 272), (209, 257), (213, 263), (216, 265), (219, 267), (221, 269), (226, 277), (227, 279), (483, 149), (500, 163), (548, 299), (530, 167), (547, 141), (528, 156), (115, 145), (120, 147), (129, 155), (132, 159), (361, 0)],
  [(525, 363), (289, 339), (296, 341), (311, 345), (319, 351), (322, 353), (325, 355), (328, 359), (397, 0)],
  [(413, 45), (472, 51), (519, 55), (520, 48), (525, 363), (6, 29), (11, 37), (21, 41), (24, 43), (28, 47), (444, 343), (465, 353), (396, 344), (287, 339), (308, 351), (410, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(472, 51), (519, 55), (520, 48), (525, 363), (543, 253), (551, 357), (544, 274), (6, 29), (11, 37), (21, 41), (24, 43), (28, 47), (210, 257), (214, 263), (220, 267), (225, 273), (228, 277), (475, 325), (497, 328), (465, 353), (548, 299), (552, 354), (263, 309), (267, 311), (270, 313), (276, 323), (283, 333), (284, 335), (288, 339), (310, 345), (318, 351), (512, 67), (542, 79), (490, 80), (541, 64), (45, 0)],
  [(520, 48), (545, 274), (553, 358), (6, 29), (225, 273), (290, 339), (312, 345), (320, 351), (326, 355), (501, 133), (527, 0)],
  [(472, 51), (519, 55), (520, 48), (101, 141), (115, 145), (120, 147), (124, 149), (129, 155), (132, 159), (134, 163), (135, 167), (6, 29), (11, 37), (21, 41), (24, 43), (28, 47), (31, 53), (361, 0)],
  [(472, 51), (474, 239), (485, 235), (514, 249), (515, 245), (519, 55), (520, 48), (525, 363), (543, 253), (71, 115), (75, 117), (89, 127), (94, 131), (96, 133), (97, 137), (197, 243), (201, 247), (6, 29), (11, 37), (21, 41), (24, 43), (28, 47), (444, 343), (465, 353), (412, 0)],
  [(472, 51), (474, 239), (485, 235), (514, 249), (515, 245), (519, 55), (520, 48), (525, 363), (543, 253), (217, 265), (222, 269), (225, 273), (229, 279), (197, 243), (201, 247), (6, 29), (11, 37), (21, 41), (24, 43), (28, 47), (556, 139), (486, 137), (501, 133), (444, 343), (465, 353), (487, 124), (67, 115), (73, 117), (82, 127), (84, 131), (412, 0)],
  [(520, 48), (543, 253), (555, 157), (292, 345), (549, 243), (6, 29), (531, 250), (497, 328), (499, 303), (557, 275), (494, 272), (550, 304), (213, 263), (216, 265), (221, 269), (226, 277), (227, 279), (237, 281), (244, 285), (259, 297), (261, 299), (483, 149), (500, 163), (530, 167), (510, 141), (528, 0)],
  [(413, 45), (472, 51), (482, 287), (520, 48), (538, 143), (555, 157), (558, 341), (6, 29), (11, 37), (17, 39), (28, 47), (554, 304), (499, 303), (237, 281), (244, 285), (259, 297), (261, 299), (510, 141), (537, 159), (540, 148), (123, 155), (126, 161), (394, 0)],
  [(413, 45), (472, 51), (520, 48), (555, 157), (559, 166), (6, 29), (11, 37), (21, 41), (28, 47), (31, 53), (104, 141), (118, 145), (122, 147), (128, 149), (138, 159), (140, 163), (376, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 493 then (if i < 453 then (if i < 433 then hintsAtPart0[i-413]?.getD [] else hintsAtPart1[i-433]?.getD []) else (if i < 473 then hintsAtPart2[i-453]?.getD [] else hintsAtPart3[i-473]?.getD [])) else (if i < 533 then (if i < 513 then hintsAtPart4[i-493]?.getD [] else hintsAtPart5[i-513]?.getD []) else (if i < 553 then hintsAtPart6[i-533]?.getD [] else hintsAtPart7[i-553]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (413+i)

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
theorem allSeedsChunk400 : (List.range' 400 13).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 413) : testSeed i = true := by
  have partition : List.range 413 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 13) := by decide +kernel
  have all : (List.range 413).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400]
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
theorem allRupChunk144 : (List.range' 144 4).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 148) : testRup i = true := by
  have partition : List.range 148 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 4) := by decide +kernel
  have all : (List.range 148).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 413 560 allSeeds
  · intro j lo hi
    have check := allRup (j-413) (by omega)
    have e : 413+(j-413) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29942_aux

theorem PEqualNP.Outside.L_lib_29942 :
    let N : List (List ℕ) := [[7, 8], [2, 3], [3, 9], [4, 10], [5, 11], [6, 12], [0, 13], [1, 2, 8], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29942_aux.verified M hM
