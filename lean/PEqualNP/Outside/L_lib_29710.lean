import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29710_aux
def base : List (List ℕ) := [[3, 5], [2, 4], [3, 8], [1, 11], [0, 2], [2, 7], [2, 3], [3, 6], [3, 9], [1, 10], [1, 3], [1, 12], [1, 2]]
def n : ℕ := 13
def s : ℕ := 0
def t : ℕ := 7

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
  [53, 65],
  [53, 67],
  [53, 73],
  [53, 75],
  [53, 77],
  [55, 65],
  [55, 67],
  [55, 71],
  [55, 73],
  [55, 75],
  [55, 77],
  [61, 65],
  [61, 67],
  [61, 73],
  [61, 75],
  [61, 77],
  [71, 75],
  [71, 77],
  [73, 75],
  [73, 77]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [133, 137],
  [133, 153],
  [133, 155],
  [137, 143],
  [137, 147],
  [137, 149],
  [143, 149],
  [143, 153],
  [143, 155],
  [147, 153],
  [147, 155],
  [149, 153],
  [149, 155],
  [157, 171],
  [157, 179],
  [157, 181],
  [159, 171],
  [159, 179],
  [159, 181],
  [165, 171]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [165, 179],
  [165, 181],
  [171, 173],
  [171, 175],
  [171, 177],
  [173, 179],
  [173, 181],
  [175, 179],
  [175, 181],
  [177, 179],
  [177, 181],
  [209, 221],
  [209, 223],
  [209, 229],
  [209, 231],
  [209, 233],
  [211, 221],
  [211, 223],
  [211, 229],
  [211, 231]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [211, 233],
  [217, 221],
  [217, 223],
  [217, 229],
  [217, 231],
  [217, 233],
  [221, 229],
  [223, 229],
  [229, 231],
  [229, 233],
  [235, 239],
  [235, 243],
  [235, 245],
  [235, 247],
  [235, 249],
  [235, 251],
  [239, 241],
  [239, 243],
  [241, 245],
  [241, 251]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [243, 245],
  [243, 247],
  [243, 249],
  [243, 251],
  [313, 323],
  [313, 325],
  [313, 327],
  [313, 329],
  [313, 331],
  [319, 323],
  [321, 323],
  [321, 325],
  [321, 327],
  [321, 329],
  [321, 331],
  [323, 325],
  [323, 327],
  [323, 329],
  [323, 331],
  [323, 333]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [323, 335],
  [325, 329],
  [325, 331],
  [327, 329],
  [327, 331],
  [329, 331],
  [329, 333],
  [331, 333],
  [136, 142, 152, 154],
  [322, 324, 326, 328, 330],
  [220, 222, 228, 230, 232, 312, 320, 322, 328],
  [208, 210, 216, 228],
  [64, 66, 70, 72, 74, 76, 312, 320, 322],
  [52, 54, 60, 70, 72],
  [220, 222, 230, 232, 234, 238, 242, 244, 250, 312, 320, 322, 328, 332],
  [132, 142, 146, 148, 324, 326, 328, 330],
  [312, 320, 322, 328, 330],
  [234, 240, 242],
  [64, 66, 72, 74, 76, 312, 320, 322, 330],
  [52, 60, 74, 76, 322, 324, 326, 330, 332]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [208, 230, 232, 238, 242, 244, 246, 248, 250, 320, 322, 324, 326, 328, 332],
  [136, 152, 154, 170, 178, 180],
  [156, 158, 164, 172, 174, 176, 178, 180],
  [156, 158, 164, 172, 174, 176, 178, 312, 318, 320, 328, 330, 332, 334],
  [208, 216, 230, 232, 238, 244, 246, 248, 250, 322, 324, 326, 328, 332],
  [156, 158, 164, 172, 174, 176, 312, 318, 320, 328, 330, 332],
  [137, 324, 326, 328, 330],
  [149],
  [230, 232, 322, 312, 320, 328, 238, 242, 244, 246, 248, 250, 324, 326, 332],
  [231],
  [322, 232, 228, 220, 222, 328, 324, 326],
  [153, 330, 326, 328, 324],
  [330, 136, 142, 324, 326, 328],
  [221],
  [211, 322, 326, 328, 324],
  [223],
  [178, 180, 136, 152, 154],
  [179, 312, 318, 320, 328, 330, 332],
  [323],
  [327]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [330, 328],
  [228, 328],
  [251],
  [235, 328],
  [242, 328],
  [328],
  [76, 52, 74, 72],
  [52, 72, 54, 74],
  [72, 74, 54],
  [74, 54],
  [54],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 0, 6),
  (1, 2, 0, 7),
  (1, 2, 0, 10),
  (1, 2, 0, 11),
  (1, 2, 0, 12),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 4, 6),
  (1, 2, 4, 7),
  (1, 2, 4, 10),
  (1, 2, 4, 11),
  (1, 2, 4, 12),
  (1, 2, 9, 11),
  (1, 2, 9, 12),
  (1, 2, 10, 11),
  (1, 2, 10, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 5, 1, 3),
  (1, 5, 1, 11),
  (1, 5, 1, 12),
  (1, 5, 3, 6),
  (1, 5, 3, 8),
  (1, 5, 3, 9),
  (1, 5, 6, 9),
  (1, 5, 6, 11),
  (1, 5, 6, 12),
  (1, 5, 8, 11),
  (1, 5, 8, 12),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 6, 0, 7),
  (1, 6, 0, 11),
  (1, 6, 0, 12),
  (1, 6, 1, 7),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 4, 7)
]

def keysAtPart2 : Array (Key) := #[
  (1, 6, 4, 11),
  (1, 6, 4, 12),
  (1, 6, 7, 8),
  (1, 6, 7, 9),
  (1, 6, 7, 10),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 9, 11),
  (1, 6, 9, 12),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 8, 0, 6),
  (1, 8, 0, 7),
  (1, 8, 0, 10),
  (1, 8, 0, 11),
  (1, 8, 0, 12),
  (1, 8, 1, 6),
  (1, 8, 1, 7),
  (1, 8, 1, 10),
  (1, 8, 1, 11)
]

def keysAtPart3 : Array (Key) := #[
  (1, 8, 1, 12),
  (1, 8, 4, 6),
  (1, 8, 4, 7),
  (1, 8, 4, 10),
  (1, 8, 4, 11),
  (1, 8, 4, 12),
  (1, 8, 6, 10),
  (1, 8, 7, 10),
  (1, 8, 10, 11),
  (1, 8, 10, 12),
  (1, 9, 0, 2),
  (1, 9, 0, 4),
  (1, 9, 0, 5),
  (1, 9, 0, 6),
  (1, 9, 0, 7),
  (1, 9, 0, 8),
  (1, 9, 2, 3),
  (1, 9, 2, 4),
  (1, 9, 3, 5),
  (1, 9, 3, 8)
]

def keysAtPart4 : Array (Key) := #[
  (1, 9, 4, 5),
  (1, 9, 4, 6),
  (1, 9, 4, 7),
  (1, 9, 4, 8),
  (1, 12, 0, 5),
  (1, 12, 0, 6),
  (1, 12, 0, 7),
  (1, 12, 0, 8),
  (1, 12, 0, 9),
  (1, 12, 3, 5),
  (1, 12, 4, 5),
  (1, 12, 4, 6),
  (1, 12, 4, 7),
  (1, 12, 4, 8),
  (1, 12, 4, 9),
  (1, 12, 5, 6),
  (1, 12, 5, 7),
  (1, 12, 5, 8),
  (1, 12, 5, 9),
  (1, 12, 5, 10)
]

def keysAtPart5 : Array (Key) := #[
  (1, 12, 5, 11),
  (1, 12, 6, 8),
  (1, 12, 6, 9),
  (1, 12, 7, 8),
  (1, 12, 7, 9),
  (1, 12, 8, 9),
  (1, 12, 8, 10),
  (1, 12, 9, 10),
  (2, 1843, 0, 0),
  (2, 7193, 0, 0),
  (2, 311, 0, 0),
  (2, 1563, 0, 0),
  (2, 55, 0, 0),
  (2, 1819, 0, 0),
  (2, 1335, 0, 0),
  (2, 7225, 0, 0),
  (2, 823, 0, 0),
  (2, 1051, 0, 0),
  (2, 567, 0, 0),
  (2, 6425, 0, 0)
]

def keysAtPart6 : Array (Key) := #[
  (2, 6665, 0, 0),
  (2, 1907, 0, 0),
  (2, 7967, 0, 0),
  (2, 3871, 0, 0),
  (2, 6681, 0, 0),
  (2, 1823, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(20, 133), (23, 143), (24, 147), (25, 149), (115, 0)],
  [(25, 137), (26, 143), (31, 153), (32, 155), (108, 0)],
  [(120, 208), (51, 221), (52, 223), (53, 229), (110, 0)],
  [(54, 209), (59, 211), (64, 217), (68, 229), (111, 0)],
  [(129, 231), (109, 330), (88, 313), (94, 321), (110, 0)],
  [(127, 149), (21, 133), (27, 143), (29, 147), (115, 0)],
  [(127, 149), (131, 153), (108, 154), (22, 133), (30, 147), (115, 0)],
  [(51, 209), (56, 211), (61, 217), (66, 229), (111, 0)],
  [(133, 221), (57, 223), (58, 229), (60, 233), (130, 0)],
  [(52, 209), (57, 211), (62, 217), (67, 229), (111, 0)],
  [(121, 170), (33, 157), (36, 159), (39, 165), (42, 173), (43, 175), (44, 177), (122, 0)],
  [(34, 157), (37, 159), (40, 165), (45, 173), (47, 175), (49, 177), (125, 0)],
  [(84, 313), (89, 319), (90, 321), (95, 325), (96, 327), (97, 329), (98, 331), (99, 333), (100, 335), (126, 137), (131, 153), (137, 179), (132, 142), (28, 155), (136, 180), (35, 157), (38, 159), (41, 165), (46, 173), (48, 175), (50, 177), (123, 0)],
  [(138, 323), (86, 313), (92, 321), (103, 329), (104, 331), (116, 0)],
  [(138, 323), (139, 327), (109, 324), (85, 313), (91, 321), (116, 0)],
  [(129, 231), (133, 221), (135, 223), (138, 323), (139, 327), (140, 330), (88, 313), (94, 321), (102, 325), (110, 232), (134, 211), (55, 209), (65, 217), (111, 0)],
  [(75, 235), (79, 241), (83, 243), (117, 0)],
  [(129, 231), (138, 323), (139, 327), (142, 251), (70, 239), (71, 243), (72, 245), (73, 247), (74, 249), (140, 330), (141, 228), (88, 313), (94, 321), (102, 325), (107, 333), (69, 233), (128, 0)],
  [(129, 231), (133, 221), (135, 223), (138, 323), (142, 251), (140, 330), (141, 228), (143, 235), (88, 313), (94, 321), (107, 333), (69, 233), (117, 240), (76, 239), (78, 245), (114, 0)],
  [(129, 231), (138, 323), (139, 327), (142, 251), (140, 330), (141, 228), (144, 242), (102, 325), (107, 333), (53, 209), (63, 217), (69, 233), (77, 239), (80, 245), (81, 247), (82, 249), (124, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(138, 323), (139, 327), (145, 328), (87, 313), (93, 321), (101, 325), (105, 331), (106, 333), (119, 60), (11, 65), (12, 67), (118, 0)],
  [(146, 76), (15, 61), (17, 71), (113, 0)],
  [(138, 323), (145, 328), (147, 52), (87, 313), (93, 321), (105, 331), (0, 65), (1, 67), (4, 77), (118, 0)],
  [(138, 323), (139, 327), (145, 328), (148, 72), (101, 325), (105, 331), (106, 333), (2, 53), (13, 61), (19, 77), (119, 0)],
  [(149, 74), (3, 53), (14, 61), (16, 71), (18, 73), (113, 0)],
  [(138, 323), (145, 328), (150, 54), (87, 313), (93, 321), (5, 65), (6, 67), (7, 71), (8, 73), (9, 75), (10, 77), (112, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 146 then hintsAtPart0[i-126]?.getD [] else hintsAtPart1[i-146]?.getD [])

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (126+i)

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
theorem allSeedsChunk112 : (List.range' 112 14).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 126) : testSeed i = true := by
  have partition : List.range 126 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 14) := by decide +kernel
  have all : (List.range 126).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk12 : (List.range' 12 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk24 : (List.range' 24 2).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 26) : testRup i = true := by
  have partition : List.range 26 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 2) := by decide +kernel
  have all : (List.range 26).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 126 151 allSeeds
  · intro j lo hi
    have check := allRup (j-126) (by omega)
    have e : 126+(j-126) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29710_aux

theorem PEqualNP.Outside.L_lib_29710 :
    let N : List (List ℕ) := [[3, 5], [2, 4], [3, 8], [1, 11], [0, 2], [2, 7], [2, 3], [3, 6], [3, 9], [1, 10], [1, 3], [1, 12], [1, 2]]
    ∀ M : List (List ℕ), M.length = 13 →
      (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29710_aux.verified M hM
