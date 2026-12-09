import Mathlib

/- The signed-tree declarations below reproduce the constructors, leaf convention and
evaluation of PEqualNP.Defs.DeMorganFormula so this adoption question can be read
with Mathlib alone. -/
namespace AndreevFloor

inductive DMFormula (n : ℕ) where
  | lit (i : Fin n) (b : Bool)
  | and (l r : DMFormula n)
  | or (l r : DMFormula n)

def DMFormula.eval : DMFormula n → (Fin n → Bool) → Bool
  | .lit i b, x => if b then x i else !x i
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

def DMFormula.leaves : DMFormula n → ℕ
  | .lit _ _ => 1
  | .and l r | .or l r => l.leaves + r.leaves

abbrev Token (m : ℕ) := Option ((Fin m × Bool) ⊕ Bool)

def step (stack : List (DMFormula m)) : Token m → List (DMFormula m)
  | none => stack
  | some (.inl (i,b)) => (.lit i b) :: stack
  | some (.inr op) => match stack with
    | r :: l :: tail => (if op then DMFormula.and l r else DMFormula.or l r) :: tail
    | _ => []

def spell : DMFormula m → List (Token m)
  | .lit i b => [some (.inl (i,b))]
  | .and l r => spell l ++ spell r ++ [some (.inr true)]
  | .or l r => spell l ++ spell r ++ [some (.inr false)]

theorem spell_reads (f : DMFormula m) (stack : List (DMFormula m)) :
    (spell f).foldl step stack = f :: stack := by
  induction f generalizing stack with
  | lit i b => rfl
  | and l r il ir => simp [spell, List.foldl_append, il, ir, step]
  | or l r il ir => simp [spell, List.foldl_append, il, ir, step]

theorem spell_length (f : DMFormula m) : (spell f).length + 1 = 2*f.leaves := by
  induction f with
  | lit i b => simp [spell, DMFormula.leaves]
  | and l r il ir =>
    simp only [spell, List.length_append, List.length_cons, List.length_nil, DMFormula.leaves]
    omega
  | or l r il ir =>
    simp only [spell, List.length_append, List.length_cons, List.length_nil, DMFormula.leaves]
    omega

theorem pad_reads (k : ℕ) (s : List (DMFormula m)) :
    (List.replicate k (none : Token m)).foldl step s = s := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, step] using ih

def tableOf {m k : ℕ} (code : Fin (2*k) → Token m) (x : Fin m → Bool) : Bool :=
  match (List.ofFn code).foldl step [] with
  | [f] => f.eval x
  | _ => false

theorem bounded_code (f : DMFormula m) (k : ℕ) (hf : f.leaves ≤ k) :
    ∃ code : Fin (2*k) → Token m, tableOf code = f.eval := by
  let w := spell f ++ List.replicate (2*k - (spell f).length) (none : Token m)
  have length : w.length = 2*k := by
    have := spell_length f
    simp only [w, List.length_append, List.length_replicate]
    omega
  have given {j : ℕ} (a : List (Token m)) (ha : a.length = j) :
      ∃ u : Fin j → Token m, List.ofFn u = a := by
    subst j
    exact ⟨a.get, List.ofFn_get a⟩
  obtain ⟨u,hu⟩ := given w length
  refine ⟨u,?_⟩
  funext x
  simp [tableOf, hu, w, List.foldl_append, spell_reads, pad_reads]

theorem hard_table (m k : ℕ) (gap : (2*m+3)^(2*k) < 2^(2^m)) :
    ∃ target : (Fin m → Bool) → Bool, ∀ f : DMFormula m,
      f.leaves ≤ k → f.eval ≠ target := by
  classical
  by_contra! h
  have onto : Function.Surjective (tableOf (m:=m) (k:=k)) := by
    intro t
    obtain ⟨f,hf,ht⟩ := h t
    obtain ⟨u,hu⟩ := bounded_code f k hf
    exact ⟨u,hu.trans ht⟩
  have tc : Fintype.card (Token m) = 2*m+3 := by
    simp [Token] <;> omega
  have cmp := Fintype.card_le_of_surjective _ onto
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, tc] at cmp
  exact (Nat.not_le_of_lt gap) cmp

end AndreevFloor
namespace AndreevFloor

/-- A nonconstant table at the leaf price used by finite_hard_join.
Here 2^m is the number of table entries, and any d with 16m ≤ 2^d suffices. -/
theorem quantitative_hard_table (m d : ℕ) (hm : 0 < m) (hd : 0 < d)
    (encoding : 16*m ≤ 2^d) (large : 2 ≤ 2^m/(2*d)) :
    ∃ (K : ℕ) (h : (Fin m → Bool) → Bool),
      K = 2^m/(2*d)+1 ∧
      (2:ℝ)^m/(2*(d:ℝ)) < (K:ℝ) ∧
      (∃ x y, h x ≠ h y) ∧
      ∀ f : DMFormula m, (∀ x, f.eval x = h x) → K ≤ f.leaves := by
  let q := 2^m/(2*d)
  have hq : 2 ≤ q := large
  have hd' : 0 < 2*d := by omega
  have base : 2*m+3 < 2^d := by omega
  have span : d*(2*q) ≤ 2^m := by
    calc
      d*(2*q) = q*(2*d) := by ring
      _ ≤ 2^m := Nat.div_mul_le_self _ _
  have gap : (2*m+3)^(2*q) < (2:ℕ)^(2^m) := by
    calc
      _ < (2^d)^(2*q) := by gcongr <;> omega
      _ = (2:ℕ)^(d*(2*q)) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) span
  obtain ⟨h,hh⟩ := hard_table m q gap
  have cut : 2^m < (q+1)*(2*d) :=
    (Nat.div_lt_iff_lt_mul hd').mp (show 2^m/(2*d) < q+1 from Nat.lt_succ_self _)
  have strict : (2:ℝ)^m/(2*(d:ℝ)) < ((q+1:ℕ):ℝ) := by
    apply (div_lt_iff₀ (by exact_mod_cast hd' : (0:ℝ) < 2*(d:ℝ))).mpr
    exact_mod_cast cut
  refine ⟨q+1,h,rfl,strict,?_,?_⟩
  · by_contra! same
    let i : Fin m := ⟨0,hm⟩
    let x₀ : Fin m → Bool := fun _ => false
    let f : DMFormula m := if h x₀ then .or (.lit i true) (.lit i false)
                           else .and (.lit i true) (.lit i false)
    have cheap : f.leaves = 2 := by cases hb : h x₀ <;> simp [f,hb,DMFormula.leaves]
    apply hh f (by rw [cheap]; exact hq)
    funext x
    rw [same x x₀]
    cases hb : h x₀ <;> cases hx : x i <;> simp [f,hb,DMFormula.eval,hx]
  · intro f hf
    by_contra! tooSmall
    exact hh f (by omega) (funext hf)

end AndreevFloor
