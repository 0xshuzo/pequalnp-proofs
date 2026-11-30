import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_32582.Queries

abbrev V (n : Nat) := Fin n
abbrev Bank (n : Nat) := Finset (V n)
abbrev Fn (n : Nat) := (Fin n → Bool) → (Fin n → Bool) → Bool

def obs {n : Nat} (f : Fn n) (R S : Bank n) :=
  f (fun i => decide (i ∈ R)) (fun j => decide (j ∈ S))

def fit {n : Nat} (realize : Fn n → Prop) (P : List (Bank n)) (N : List (Bank n × Bank n)) (f : Fn n) :=
  realize f ∧ (∀ R ∈ P, obs f R ∅ = true) ∧ (∀ z ∈ N, obs f z.1 z.2=false)

def good {n : Nat} (P : List (Bank n)) := (∀ R ∈ P, R.card ≤ 3) ∧
  ∀ i : Fin n, (P.toFinset.filter (fun R => R.card=3 ∧ i∈R)).card≤2

theorem pin_good {n : Nat} (P : List (Bank n)) (h : good P) (i j : Fin n) :
    good ({i,j} :: P) := by
  have small : ({i,j} : Bank n).card ≤ 2 := Finset.card_le_two
  have different : ({i,j} : Bank n).card ≠ 3 := by omega
  constructor
  · intro R hr
    rcases List.mem_cons.mp hr with rfl | rest
    · omega
    · exact h.1 _ rest
  · intro v
    have eq : (({i,j} :: P).toFinset.filter (fun R => R.card=3 ∧ v∈R)) =
        (P.toFinset.filter (fun R => R.card=3 ∧ v∈R)) := by
      ext R
      simp only [Finset.mem_filter,List.mem_toFinset,List.mem_cons]
      constructor
      · rintro ⟨rfl|old,hr,hv⟩
        · contradiction
        · exact ⟨old,hr,hv⟩
      · rintro ⟨old,hr,hv⟩; exact ⟨Or.inr old,hr,hv⟩
    rw [eq]
    exact h.2 v

private theorem false_child {n : Nat} (r : Fn n → Prop) (P : List (Bank n))
    (N : List (Bank n × Bank n)) (B : Bank n) (f : Fn n) :
    fit r P ((B,∅)::N) f ↔ fit r P N f ∧ obs f B ∅=false := by
  simp [fit,and_assoc,and_left_comm,and_comm]

private theorem true_child {n : Nat} (r : Fn n → Prop) (P : List (Bank n))
    (N : List (Bank n × Bank n)) (B : Bank n) (f : Fn n) :
    fit r (B::P) N f ↔ fit r P N f ∧ obs f B ∅=true := by
  simp [fit,and_assoc,and_left_comm,and_comm]

/-- The split uses the actual observation encoding and counts full functions,
including any that may have several realizing circuits. -/
noncomputable def split {n : Nat} (r : Fn n → Prop) (P : List (Bank n))
    (N : List (Bank n × Bank n)) (B : Bank n) :
    {f : Fn n // fit r P N f} ≃
      {f : Fn n // fit r P ((B,∅)::N) f} ⊕ {f : Fn n // fit r (B::P) N f} where
  toFun z := if h : obs z.val B ∅=true then
    Sum.inr ⟨z.val,(true_child r P N B z.val).mpr ⟨z.property,h⟩⟩
    else Sum.inl ⟨z.val,(false_child r P N B z.val).mpr ⟨z.property,by simpa using h⟩⟩
  invFun
    | .inl z => ⟨z.val,((false_child r P N B z.val).mp z.property).1⟩
    | .inr z => ⟨z.val,((true_child r P N B z.val).mp z.property).1⟩
  left_inv z := by split <;> rfl
  right_inv z := by
    cases z with
    | inl z => simp [((false_child r P N B z.val).mp z.property).2]
    | inr z => simp [((true_child r P N B z.val).mp z.property).2]

theorem add_counts {n : Nat} (r : Fn n → Prop) (P : List (Bank n))
    (N : List (Bank n × Bank n)) (i j : Fin n) :
    Nat.card {f : Fn n // fit r P N f} =
      Nat.card {f : Fn n // fit r P (({i,j},∅)::N) f} +
        Nat.card {f : Fn n // fit r ({i,j}::P) N f} := by
  rw [Nat.card_congr (split r P N {i,j}), Nat.card_sum]

end PEqualNP.Outside.L_meta_32582.Queries
