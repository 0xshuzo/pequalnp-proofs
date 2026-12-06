import PEqualNP.Defs

#check (∃ μ : (N : ℕ) → (Fin (N * (N - 1) / 2) → Bool) → ℕ,
  let edge : List Bool → ℕ → ℕ → Bool := fun l i j => l.getD (PEqualNP.UniformTemplate.pairIdx i j) false;
  (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool),
    (∀ K : Finset (Fin N), (∀ i ∈ K, ∀ j ∈ K, i ≠ j → edge (List.ofFn x) i j = true) →
      K.card ≤ μ N x) ∧
    (∀ (q : ℕ) (col : Fin N → Fin q), (∀ i j : Fin N, i ≠ j → edge (List.ofFn x) i j = true →
      col i ≠ col j) → μ N x ≤ q)) ∧
  (∀ (N : ℕ) (x z : Fin (N * (N - 1) / 2) → Bool) (π : Equiv.Perm (Fin N)),
    (∀ i j : Fin N, i ≠ j → edge (List.ofFn z) (π i) (π j) = edge (List.ofFn x) i j) →
      μ N z = μ N x) ∧
  (∀ (N : ℕ) (x z : Fin (N * (N - 1) / 2) → Bool),
    (∀ b, x b = true → z b = true) → μ N x ≤ μ N z) ∧
  (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool) (z : Fin ((N + 1) * (N + 1 - 1) / 2) → Bool), 1 ≤ N →
    (∀ i j : ℕ, i < j → j < N → edge (List.ofFn z) i j = edge (List.ofFn x) i j) →
    (∀ i : ℕ, i < N → edge (List.ofFn z) i N = true) → μ (N + 1) z = μ N x + 1) ∧
  (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool) (z : Fin ((N + 1) * (N + 1 - 1) / 2) → Bool), 1 ≤ N →
    (∀ i j : ℕ, i < j → j < N → edge (List.ofFn z) i j = edge (List.ofFn x) i j) →
    (∀ i : ℕ, i < N → edge (List.ofFn z) i N = false) → μ (N + 1) z = μ N x) ∧
  (∀ (N₁ N₂ : ℕ) (x : Fin (N₁ * (N₁ - 1) / 2) → Bool) (y : Fin (N₂ * (N₂ - 1) / 2) → Bool)
      (z : Fin ((N₁ + N₂) * (N₁ + N₂ - 1) / 2) → Bool),
    (∀ i j : ℕ, i < j → j < N₁ + N₂ → edge (List.ofFn z) i j =
      (if j < N₁ then edge (List.ofFn x) i j
        else if i < N₁ then false else edge (List.ofFn y) (i - N₁) (j - N₁))) →
    μ (N₁ + N₂) z = max (μ N₁ x) (μ N₂ y)) ∧
  (∃ d : ℕ, ∀ N t : ℕ,
    PEqualNP.MetaComplexity.HasCircuitSize (N * (N - 1) / 2) (fun x => decide (t ≤ μ N x))
      ((N + 2) ^ d)) ∧
  (∃ c : ℕ, ∀ d : ℕ, ∃ N : ℕ, d ≤ N ∧ ∃ t e : ℕ,
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ (N + 2) ^ d ∧
      ∀ x : Fin (N * (N - 1) / 2) → Bool, e ≤ (List.ofFn x).count true →
        (List.ofFn x).count true ≤ e + (Nat.log 2 N) ^ c →
        C.eval (List.ofFn x) = decide (t ≤ μ N x)) : Prop)
