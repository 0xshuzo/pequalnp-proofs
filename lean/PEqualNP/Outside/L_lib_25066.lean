import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25066_aux

open PEqualNP.UniformTemplate

private abbrev Trip (n : ℕ) := Fin n × Fin n × Fin n
private abbrev Rel (n : ℕ) := Trip n → Prop

private def encode {n : ℕ} (t : Trip n) : ℕ :=
  t.1.val + n * (t.2.1.val + n * t.2.2.val)

private theorem encodeBound {n : ℕ} (t : Trip n) : encode t < n ^ 3 := by
  dsimp [encode]
  have tail : t.2.1.val + n * t.2.2.val < n * n := by
    calc
      _ < n + n * t.2.2.val := Nat.add_lt_add_right t.2.1.isLt _
      _ = n * (t.2.2.val + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ n * n := Nat.mul_le_mul_left _ t.2.2.isLt
  calc
    _ < n + n * (t.2.1.val + n * t.2.2.val) := Nat.add_lt_add_right t.1.isLt _
    _ = n * (t.2.1.val + n * t.2.2.val + 1) := by ring
    _ ≤ n * (n * n) := Nat.mul_le_mul_left _ tail
    _ = n ^ 3 := by ring

private theorem encodeCovers {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 3) :
    ∃ u : Trip n, encode u = t := by
  have bound : t / n < n * n := (Nat.div_lt_iff_lt_mul hn).mpr (by simpa [pow_succ, pow_two] using ht)
  have last : (t / n) / n < n := (Nat.div_lt_iff_lt_mul hn).mpr bound
  refine ⟨(⟨t % n, Nat.mod_lt _ hn⟩, ⟨(t/n) % n, Nat.mod_lt _ hn⟩, ⟨(t/n)/n, last⟩), ?_⟩
  change t % n + n * ((t/n) % n + n * ((t/n)/n)) = t
  rw [Nat.mod_add_div, Nat.mod_add_div]

private theorem encodeQuot {n : ℕ} (hn : 0 < n) (t : Trip n) :
    encode t / n = t.2.1.val + n * t.2.2.val := by
  simp [encode, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt t.1.isLt]

private theorem digOne {n : ℕ} (t : Trip n) : dig n (encode t) 1 = t.1.val := by
  simp [dig, encode, Nat.mod_eq_of_lt t.1.isLt]

private theorem digTwo {n : ℕ} (hn : 0 < n) (t : Trip n) : dig n (encode t) 2 = t.2.1.val := by
  simp [dig, encodeQuot hn t, Nat.mod_eq_of_lt t.2.1.isLt]

private theorem digThree {n : ℕ} (hn : 0 < n) (t : Trip n) : dig n (encode t) 3 = t.2.2.val := by
  change (encode t / n ^ 2) % n = t.2.2.val
  rw [pow_two, ← Nat.div_div_eq_div_mul, encodeQuot hn t]
  simp [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt t.2.1.isLt, Nat.mod_eq_of_lt t.2.2.isLt]

private def place (a : ℕ) : Prop := a = 1 ∨ a = 2 ∨ a = 3

private def coordinate {n : ℕ} (t : Trip n) : ℕ → ℕ
  | 1 => t.1.val | 2 => t.2.1.val | 3 => t.2.2.val | _ => 0

private def replace {n : ℕ} (t : Trip n) (v : Fin n) : ℕ → Trip n
  | 1 => (v,t.2.1,t.2.2) | 2 => (t.1,v,t.2.2) | 3 => (t.1,t.2.1,v) | _ => t

private theorem digit {n : ℕ} (hn : 0 < n) (t : Trip n) {a : ℕ} (h : place a) :
    dig n (encode t) a = coordinate t a := by
  rcases h with rfl | rfl | rfl
  · exact digOne t
  · exact digTwo hn t
  · exact digThree hn t

private theorem polynomial {n : ℕ} (t : Trip n) :
    encode t = t.1.val + t.2.1.val * n + t.2.2.val * n^2 := by
  unfold encode
  ring

private theorem setEncode {n : ℕ} (hn : 0 < n) (t : Trip n) (v : Fin n) {a : ℕ} (h : place a) :
    setDig n (encode t) a v.val = encode (replace t v a) := by
  rcases h with rfl | rfl | rfl
  · rw [setDig, digOne t]
    simp only [polynomial, replace, Nat.reduceSubDiff, pow_zero, Nat.mul_one]
    omega
  · rw [setDig, digTwo hn t]
    simp only [polynomial, replace, Nat.reduceSubDiff, pow_one]
    omega
  · rw [setDig, digThree hn t]
    simp only [polynomial, replace, Nat.reduceSubDiff]
    omega

private theorem maskFoldBit (p : ℕ → Bool) (i : ℕ) (range : List ℕ) (start : ℕ) :
    (range.foldl (fun acc t => if p t then acc ||| (1 <<< t) else acc) start).testBit i = true ↔
      start.testBit i = true ∨ (i ∈ range ∧ p i = true) := by
  induction range generalizing start with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hp : p k = true <;> by_cases he : k = i
    · subst k; simp [hp, Nat.one_shiftLeft]
    · simp [hp, Nat.one_shiftLeft, he, Ne.symm he]
    · subst k; simp [hp]
    · simp [hp, ne_comm.mp he]

private theorem maskBit (width : ℕ) (p : ℕ → Bool) (i : ℕ) :
    (maskOf width p).testBit i = true ↔ i < width ∧ p i = true := by
  simp [maskOf, maskFoldBit, List.mem_range]

private def relGet {n : ℕ} (rs : List (Rel n)) (i : ℕ) : Rel n :=
  rs.getD (i - 1) (fun _ => False)

private def relRule {n : ℕ} (m : ℕ) (cur : List (Rel n)) : Rule → Rel n
  | .E a b => fun t => adj m (coordinate t a) (coordinate t b) = true
  | .eq a b => fun t => coordinate t a = coordinate t b
  | .lt a b => fun t => coordinate t a < coordinate t b
  | .and i j => fun t => relGet cur i t ∧ relGet cur j t
  | .or i j => fun t => relGet cur i t ∨ relGet cur j t
  | .not i => fun t => ¬ relGet cur i t
  | .ex a i => fun t => ∃ v : Fin n, relGet cur i (replace t v a)
  | .prev _ => fun _ => False

private def wellScoped : Rule → Prop
  | .E a b | .eq a b | .lt a b => place a ∧ place b
  | .ex a _ => place a
  | .prev _ => False
  | _ => True

private instance (r : Rule) : Decidable (wellScoped r) := by
  cases r <;> simp only [wellScoped, place] <;> infer_instance

private structure Agree {n : ℕ} (raw : List ℕ) (sem : List (Rel n)) : Prop where
  length : raw.length = sem.length
  holds : ∀ i t, (getRel raw i).testBit (encode t) = true ↔ relGet sem i t

private theorem agreeSnoc {n : ℕ} {raw : List ℕ} {sem : List (Rel n)} {v : ℕ} {R : Rel n}
    (h : Agree raw sem) (hv : ∀ t, v.testBit (encode t) = true ↔ R t) :
    Agree (raw ++ [v]) (sem ++ [R]) := by
  refine ⟨by simp [h.length], ?_⟩
  intro i t
  unfold getRel relGet
  by_cases hi : i - 1 < raw.length
  · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (by simpa only [h.length] using hi)]
    exact h.holds i t
  · have hr := Nat.le_of_not_lt hi
    have hs : sem.length ≤ i - 1 := by simpa only [h.length] using hr
    rw [List.getD_append_right _ _ _ _ hr, List.getD_append_right _ _ _ _ hs, h.length]
    cases i - 1 - sem.length with
    | zero => exact hv t
    | succ k => simp

private theorem evalSound {n m : ℕ} (hn : 0 < n) {raw : List ℕ} {sem : List (Rel n)}
    (h : Agree raw sem) (prv : List ℕ) (r : Rule) (allowed : wellScoped r) (t : Trip n) :
    (evalRule n 3 m prv raw r).testBit (encode t) = true ↔ relRule m sem r t := by
  cases r with
  | E a b => simp [evalRule, relRule, maskBit, encodeBound, digit hn t allowed.1, digit hn t allowed.2]
  | eq a b => simp [evalRule, relRule, maskBit, encodeBound, digit hn t allowed.1, digit hn t allowed.2]
  | lt a b => simp [evalRule, relRule, maskBit, encodeBound, digit hn t allowed.1, digit hn t allowed.2]
  | and a b => simp [evalRule, relRule, h.holds]
  | or a b => simp [evalRule, relRule, h.holds]
  | not a =>
    simp [evalRule, relRule, encodeBound]
    exact Bool.eq_false_iff.trans (not_congr (h.holds a t))
  | prev _ => exact False.elim allowed
  | ex a j =>
    simp only [evalRule, relRule, maskBit, encodeBound, true_and, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨v, hv, value⟩
      let u : Fin n := ⟨v,hv⟩
      refine ⟨u, (h.holds j (replace t u a)).mp ?_⟩
      rw [← setEncode hn t u allowed]
      exact value
    · rintro ⟨u, hu⟩
      refine ⟨u.val,u.isLt,?_⟩
      rw [setEncode hn t u allowed]
      exact (h.holds j (replace t u a)).mpr hu

private def relRound {n : ℕ} (m : ℕ) (rules : List Rule) : List (Rel n) :=
  rules.foldl (fun cur r => cur ++ [relRule m cur r]) []

private theorem roundSound {n m : ℕ} (hn : 0 < n) (rules : List Rule) (prv : List ℕ)
    (allowed : ∀ r ∈ rules, wellScoped r) :
    Agree (PEqualNP.UniformTemplate.round n 3 m rules prv) (relRound (n := n) m rules) := by
  unfold PEqualNP.UniformTemplate.round relRound
  suffices core : ∀ (raw : List ℕ) (sem : List (Rel n)), Agree raw sem →
      Agree (rules.foldl (fun cur r => cur ++ [evalRule n 3 m prv cur r]) raw)
        (rules.foldl (fun cur r => cur ++ [relRule m cur r]) sem) from core [] [] ⟨rfl, fun _ _ => by simp [getRel,relGet]⟩
  induction rules with
  | nil => exact fun _ _ h => h
  | cons r rs ih =>
    intro raw sem h
    simp only [List.foldl_cons]
    apply ih (fun r hr => allowed r (List.mem_cons_of_mem _ hr))
    exact agreeSnoc h (evalSound hn h prv r (allowed r (by simp)))

private theorem iterSound {n m : ℕ} (hn : 0 < n) (rules : List Rule)
    (allowed : ∀ r ∈ rules, wellScoped r) (k : ℕ) (hk : 1 ≤ k) (prv : List ℕ) :
    Agree (iter n 3 m rules k prv) (relRound (n := n) m rules) := by
  induction k generalizing prv with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa [iter] using roundSound (m := m) hn rules prv allowed
    | succ k =>
      rw [iter]
      exact ih (by omega) _

private def rules : List Rule := [
  .eq 1 2, .not 1, .E 1 2, .not 3, .and 2 4, .lt 3 2, .eq 1 3, .not 7, .E 1 3,
  .not 9, .and 8 10, .lt 2 3, .and 5 12, .ex 2 13, .and 6 11, .and 14 15,
  .ex 3 16, .and 5 17, .ex 2 18, .not 19, .lt 2 1, .eq 2 1, .not 22, .E 2 1,
  .not 24, .and 23 25, .lt 3 1, .eq 2 3, .not 28, .E 2 3, .not 30, .and 29 31,
  .lt 1 3, .and 26 33, .ex 1 34, .and 27 32, .and 35 36, .ex 3 37, .and 26 38,
  .ex 1 39, .not 40, .and 21 41, .ex 2 42, .not 43, .and 20 44]

private theorem rulesScoped : ∀ r ∈ rules, wellScoped r := by
  intro r hr
  have checked : rules.all (fun r => decide (wellScoped r)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp checked r hr)

private def nonNeighbour (m x a : ℕ) : Prop := x ≠ a ∧ ¬ adj m x a = true

private def triple {n : ℕ} (m x : ℕ) : Prop :=
  ∃ a : Fin n, nonNeighbour m x a.val ∧ ∃ b : Fin n,
    (∃ c : Fin n, nonNeighbour m x c.val ∧ c.val < b.val) ∧
    (b.val < a.val ∧ nonNeighbour m x b.val)

private def Q (n m x : ℕ) : Prop :=
  ∀ a b c : ℕ, c < b → b < a → a < n → a ≠ x → b ≠ x → c ≠ x →
    adj m x a = false → adj m x b = false → adj m x c = false → False

private theorem tripleEquiv (n m x : ℕ) : ¬ triple (n := n) m x ↔ Q n m x := by
  constructor
  · intro none a b c cb ba an ax bx cx av bv cv
    exact none ⟨⟨a,an⟩,⟨Ne.symm ax, Bool.eq_false_iff.mp av⟩,⟨b,by omega⟩,
      ⟨⟨c,by omega⟩,⟨Ne.symm cx,Bool.eq_false_iff.mp cv⟩,cb⟩,ba,⟨Ne.symm bx,Bool.eq_false_iff.mp bv⟩⟩
  · rintro p ⟨a,⟨xa,av⟩,b,⟨c,⟨xc,cv⟩,cb⟩,ba,⟨xb,bv⟩⟩
    exact p a.val b.val c.val cb ba a.isLt (Ne.symm xa) (Ne.symm xb) (Ne.symm xc)
      (Bool.eq_false_iff.mpr av) (Bool.eq_false_iff.mpr bv) (Bool.eq_false_iff.mpr cv)

-- Compile the fixed program to formulas so its output can be checked syntactically.
private inductive RuleExpr where
  | bottom
  | edge (a b : ℕ)
  | eq (a b : ℕ)
  | lt (a b : ℕ)
  | and (left right : RuleExpr)
  | or (left right : RuleExpr)
  | neg (body : RuleExpr)
  | ex (a : ℕ) (body : RuleExpr)
  deriving DecidableEq

private def RuleExpr.interp {n : ℕ} (m : ℕ) : RuleExpr → Rel n
  | .bottom => fun _ => False
  | .edge a b => fun t => adj m (coordinate t a) (coordinate t b) = true
  | .eq a b => fun t => coordinate t a = coordinate t b
  | .lt a b => fun t => coordinate t a < coordinate t b
  | .and x y => fun t => x.interp m t ∧ y.interp m t
  | .or x y => fun t => x.interp m t ∨ y.interp m t
  | .neg x => fun t => ¬ x.interp m t
  | .ex a x => fun t => ∃ v : Fin n, x.interp m (replace t v a)

private def exprGet (cur : List RuleExpr) (i : ℕ) : RuleExpr :=
  cur.getD (i - 1) .bottom

private theorem relGetInterp {n : ℕ} (m : ℕ) (cur : List RuleExpr) (i : ℕ) :
    relGet (n := n) (cur.map (RuleExpr.interp m)) i = (exprGet cur i).interp m := by
  unfold relGet exprGet
  exact List.getD_map cur RuleExpr.bottom (RuleExpr.interp m)

private def compileRule (cur : List RuleExpr) : Rule → RuleExpr
  | .E a b => .edge a b
  | .eq a b => .eq a b
  | .lt a b => .lt a b
  | .and i j => .and (exprGet cur i) (exprGet cur j)
  | .or i j => .or (exprGet cur i) (exprGet cur j)
  | .not i => .neg (exprGet cur i)
  | .ex a i => .ex a (exprGet cur i)
  | .prev _ => .bottom

private theorem compileRuleInterp {n : ℕ} (m : ℕ) (cur : List RuleExpr) (r : Rule) :
    (compileRule cur r).interp (n := n) m = relRule m (cur.map (RuleExpr.interp m)) r := by
  cases r <;> simp only [compileRule, RuleExpr.interp, relRule, relGetInterp]

private def compileRound (rs : List Rule) : List RuleExpr :=
  rs.foldl (fun cur r => cur ++ [compileRule cur r]) []

private theorem compileRoundInterp {n : ℕ} (m : ℕ) (rs : List Rule) :
    (compileRound rs).map (RuleExpr.interp (n := n) m) = relRound m rs := by
  unfold compileRound relRound
  suffices go : ∀ cur : List RuleExpr,
      (rs.foldl (fun before r => before ++ [compileRule before r]) cur).map (RuleExpr.interp (n := n) m) =
        rs.foldl (fun before r => before ++ [relRule m before r]) (cur.map (RuleExpr.interp m)) from go []
  induction rs with
  | nil => intro cur; rfl
  | cons r rest ih =>
    intro cur
    simp only [List.foldl_cons, ih, List.map_append, List.map_cons, List.map_nil, compileRuleInterp]

private def nonNeighbourExpr (x a : ℕ) : RuleExpr :=
  .and (.neg (.eq x a)) (.neg (.edge x a))

private def tripleExpr (x a b : ℕ) : RuleExpr :=
  .ex a (.and (nonNeighbourExpr x a) (.ex b
    (.and (.ex a (.and (nonNeighbourExpr x a) (.lt a b)))
      (.and (.lt b a) (nonNeighbourExpr x b)))))

private def outExpr : RuleExpr :=
  .and (.neg (tripleExpr 1 2 3))
    (.neg (.ex 2 (.and (.lt 2 1) (.neg (tripleExpr 2 1 3)))))

set_option maxRecDepth 1600 in
private theorem compiledAnswer : exprGet (compileRound rules) 45 = outExpr := by
  decide

private theorem outputMeaning {n : ℕ} (m : ℕ) (a : Trip n) :
    relGet (relRound m rules) 45 a ↔ ¬ triple (n := n) m a.1.val ∧
      ¬ (∃ u : Fin n, u.val < a.1.val ∧ ¬ triple (n := n) m u.val) := by
  rw [← compileRoundInterp (n := n), relGetInterp, compiledAnswer]
  rfl

theorem picksLeast (n m k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (t : ℕ) (ht : t < n^3) :
    (getRel (iter n 3 m rules k (rules.map fun _ => 0)) 45).testBit t = true ↔
      Q n m (dig n t 1) ∧ ∀ u : ℕ, u < dig n t 1 → ¬ Q n m u := by
  obtain ⟨a,rfl⟩ := encodeCovers (by omega) ht
  have hround := (iterSound (n := n) (m := m) (by omega) rules rulesScoped k hk (rules.map fun _ => 0)).holds 45 a
  calc
    _ ↔ relGet (relRound m rules) 45 a := hround
    _ ↔ ¬ triple (n := n) m a.1.val ∧
        ¬ (∃ u : Fin n, u.val < a.1.val ∧ ¬ triple (n := n) m u.val) := outputMeaning m a
    _ ↔ _ := by
      rw [digOne]
      constructor
      · rintro ⟨here,least⟩
        refine ⟨(tripleEquiv n m _).mp here, fun u hu qu => ?_⟩
        exact least ⟨⟨u,hu.trans a.1.isLt⟩,hu,(tripleEquiv n m u).mpr qu⟩
      · rintro ⟨here,least⟩
        refine ⟨(tripleEquiv n m _).mpr here, ?_⟩
        rintro ⟨u,hu,noTriple⟩
        exact least u.val hu ((tripleEquiv n m u.val).mp noTriple)


end PEqualNP.Outside.L_lib_25066_aux

theorem PEqualNP.Outside.L_lib_25066 :
∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 8 10, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.and 5 12, PEqualNP.UniformTemplate.Rule.ex 2 13, PEqualNP.UniformTemplate.Rule.and 6 11, PEqualNP.UniformTemplate.Rule.and 14 15, PEqualNP.UniformTemplate.Rule.ex 3 16, PEqualNP.UniformTemplate.Rule.and 5 17, PEqualNP.UniformTemplate.Rule.ex 2 18, PEqualNP.UniformTemplate.Rule.not 19, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.eq 2 1, PEqualNP.UniformTemplate.Rule.not 22, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.not 24, PEqualNP.UniformTemplate.Rule.and 23 25, PEqualNP.UniformTemplate.Rule.lt 3 1, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 28, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.and 29 31, PEqualNP.UniformTemplate.Rule.lt 1 3, PEqualNP.UniformTemplate.Rule.and 26 33, PEqualNP.UniformTemplate.Rule.ex 1 34, PEqualNP.UniformTemplate.Rule.and 27 32, PEqualNP.UniformTemplate.Rule.and 35 36, PEqualNP.UniformTemplate.Rule.ex 3 37, PEqualNP.UniformTemplate.Rule.and 26 38, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.not 40, PEqualNP.UniformTemplate.Rule.and 21 41, PEqualNP.UniformTemplate.Rule.ex 2 42, PEqualNP.UniformTemplate.Rule.not 43, PEqualNP.UniformTemplate.Rule.and 20 44]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
  let Q : ℕ → Prop := fun x => ∀ a b c : ℕ, c < b → b < a → a < n → a ≠ x → b ≠ x → c ≠ x →
    PEqualNP.UniformTemplate.adj m x a = false → PEqualNP.UniformTemplate.adj m x b = false → PEqualNP.UniformTemplate.adj m x c = false → False
  ∀ t : ℕ, t < n ^ 3 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 45) t = true ↔
      Q (PEqualNP.UniformTemplate.dig n t 1) ∧ ∀ u : ℕ, u < (PEqualNP.UniformTemplate.dig n t 1) → ¬ Q u) := by
  intro n m k hn hk
  exact fun t ht => PEqualNP.Outside.L_lib_25066_aux.picksLeast n m k hn hk t ht
