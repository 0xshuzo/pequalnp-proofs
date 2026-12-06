import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_883_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- One gate evaluation step, as in `Circuit.wires`. -/
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

/-- Renumber the wires a gate reads. -/
def relG (rho : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map rho⟩

/-- Renumber every wire of a circuit. -/
def ren (rho : ℕ → ℕ) (C : Circuit) : Circuit := ⟨C.gates.map (relG rho), rho C.output⟩

/-- The invariant: source wires `W` (with `A` inputs) and target wires `W'` (with `B` inputs). -/
def Rel (A B : ℕ) (rho : ℕ → ℕ) (W W' : List Bool) : Prop :=
  A ≤ W.length ∧ W'.length + A = W.length + B ∧
    ∀ w : ℕ, W'.getD (rho w) false = W.getD w false

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem rel_step (A B K : ℕ) (rho : ℕ → ℕ)
    (hshift : ∀ w, A ≤ w → rho w = w - A + B)
    (hin : ∀ w, w < A → rho w < B ∨ K ≤ rho w)
    (W W' : List Bool) (g : Gate) (h : Rel A B rho W W') (hK : W'.length + 1 ≤ K) :
    Rel A B rho (step W g) (step W' (relG rho g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relG rho g).op.eval ((relG rho g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relG, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  by_cases hwA : w < A
  · have hw : w < W.length := by omega
    rw [List.getD_append _ _ _ _ hw]
    rcases hin w hwA with hb | hb
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact h3 w
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      rw [← h3 w, List.getD_eq_default _ _ (by omega)]
  · have hs := hshift w (by omega)
    rcases Nat.lt_trichotomy w W.length with hw | hw | hw
    · have hlt : rho w < W'.length := by omega
      rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
      exact h3 w
    · have he : rho w = W'.length := by omega
      rw [he, hw, getD_snoc_eq, getD_snoc_eq]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (A B K : ℕ) (rho : ℕ → ℕ)
    (hshift : ∀ w, A ≤ w → rho w = w - A + B)
    (hin : ∀ w, w < A → rho w < B ∨ K ≤ rho w) (gs : List Gate) :
    ∀ W W' : List Bool, Rel A B rho W W' → W'.length + gs.length ≤ K →
      Rel A B rho (gs.foldl step W) ((gs.map (relG rho)).foldl step W') := by
  induction gs with
  | nil => intro W W' h _; exact h
  | cons g gs ih =>
    intro W W' h hK
    simp only [List.length_cons] at hK
    simp only [List.map_cons, List.foldl_cons]
    refine ih _ _ (rel_step A B K rho hshift hin W W' g h (by omega)) ?_
    simp [step, relG]; omega

theorem ren_eval (A B K : ℕ) (rho : ℕ → ℕ)
    (hshift : ∀ w, A ≤ w → rho w = w - A + B)
    (hin : ∀ w, w < A → rho w < B ∨ K ≤ rho w) (C : Circuit) (x x' : List Bool)
    (h : Rel A B rho x x') (hK : x'.length + C.gates.length ≤ K) :
    (ren rho C).eval x' = C.eval x :=
  (rel_fold A B K rho hshift hin C.gates x x' h hK).2.2 C.output

theorem ren_monotone2 (rho : ℕ → ℕ) {C : Circuit} (hC : Monotone2 C) :
    Monotone2 (ren rho C) := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
  simpa [relG] using hC g₀ hg₀

theorem ren_fanInTwo (rho : ℕ → ℕ) {C : Circuit} (hC : FanInTwo C) :
    FanInTwo (ren rho C) := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
  simpa [relG] using hC g₀ hg₀

theorem ren_size (rho : ℕ → ℕ) (C : Circuit) : (ren rho C).size = C.size := by
  simp [ren, Circuit.size]

/-- Upward renumbering: `n` inputs to `N` inputs. -/
def rho1 (n N : ℕ) (w : ℕ) : ℕ := if w < n then w else w - n + N

/-- Downward renumbering: `N` inputs to `n` inputs; dummy inputs go to the missing wire `k`. -/
def rho2 (n N k : ℕ) (w : ℕ) : ℕ := if w < n then w else if w < N then k else w - N + n

/-- Extend `x` by `false`. -/
def pad {n N : ℕ} (x : Fin n → Bool) : Fin N → Bool :=
  fun j => if hj : (j : ℕ) < n then x ⟨j, hj⟩ else false

theorem rel1 {n N : ℕ} (hnN : n ≤ N) (y : Fin N → Bool) :
    Rel n N (rho1 n N) (List.ofFn (fun i : Fin n => y (Fin.castLE hnN i))) (List.ofFn y) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold rho1
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem rel2 {n N : ℕ} (hnN : n ≤ N) (k : ℕ) (hk : n ≤ k) (x : Fin n → Bool) :
    Rel N n (rho2 n N k) (List.ofFn (pad (N := N) x)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold rho2
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simpa using hw), List.getD_eq_getElem _ _ (by simp; omega)]
    simp [pad, hw]
  · rename_i hw
    split
    · rename_i hw2
      rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simpa using hw2)]
      simp [pad, hw]
    · rename_i hw2
      rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem pad_card {n N : ℕ} (h : n ≤ N) (x : Fin n → Bool) :
    (Finset.univ.filter (fun i : Fin N => pad x i = true)).card
      = (Finset.univ.filter (fun i : Fin n => x i = true)).card := by
  symm
  apply Finset.card_bij (fun (a : Fin n) _ => Fin.castLE h a)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    simp [pad, ha]
  · intro a _ b _ hab
    exact Fin.castLE_injective h hab
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    by_cases hbn : (b : ℕ) < n
    · refine ⟨⟨b, hbn⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [pad, hbn] using hb
      · ext; simp
    · simp [pad, hbn] at hb

theorem pad_castLE {n N : ℕ} (h : n ≤ N) (x : Fin n → Bool) :
    (fun i : Fin n => pad (N := N) x (Fin.castLE h i)) = x := by
  funext i
  simp [pad]

theorem main : ∀ c : ℕ, (∀ (n s e : ℕ) (f : (Fin n → Bool) → Bool), (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) → PEqualNP.MetaComplexity.HasCircuitSize n f s → ∃ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ (n + s + 2) ^ c ∧ ∀ x : Fin n → Bool, e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card → (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + Nat.clog 2 n → M.eval (List.ofFn x) = f x) → ∀ (n s e W : ℕ) (f : (Fin n → Bool) → Bool), 1 ≤ W → (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) → PEqualNP.MetaComplexity.HasCircuitSize n f s → ∃ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ (max n (2 ^ (W - 1)) + s + 2) ^ c ∧ ∀ x : Fin n → Bool, e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card → (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + W - 1 → M.eval (List.ofFn x) = f x := by
  intro c H n s e W f hW hmono hsize
  obtain ⟨N, hN⟩ : ∃ N, N = max n (2 ^ (W - 1)) := ⟨_, rfl⟩
  rw [← hN]
  have hnN : n ≤ N := hN ▸ le_max_left _ _
  have h2N : 2 ^ (W - 1) ≤ N := hN ▸ le_max_right _ _
  have hclog : W - 1 ≤ Nat.clog 2 N := by
    calc W - 1 = Nat.clog 2 (2 ^ (W - 1)) := (Nat.clog_pow 2 _ (by norm_num)).symm
      _ ≤ Nat.clog 2 N := Nat.clog_mono_right 2 h2N
  let g : (Fin N → Bool) → Bool := fun y => f (fun i => y (Fin.castLE hnN i))
  have hgmono : ∀ x y : Fin N → Bool, (∀ i : Fin N, x i = true → y i = true) →
      g x = true → g y = true := by
    intro x y hxy hx
    exact hmono _ _ (fun i => hxy _) hx
  have hgs : HasCircuitSize N g s := by
    obtain ⟨C, hC, hCs, hCe⟩ := hsize
    refine ⟨ren (rho1 n N) C, ren_fanInTwo _ hC, by rw [ren_size]; exact hCs, ?_⟩
    intro y
    rw [ren_eval n N ((List.ofFn y).length + C.gates.length) (rho1 n N)
      (fun w hw => by unfold rho1; split <;> omega)
      (fun w hw => Or.inl (by unfold rho1; split <;> omega))
      C _ _ (rel1 hnN y) le_rfl]
    exact hCe _
  obtain ⟨M', hM'm, hM's, hM'e⟩ := H N s e g hgmono hgs
  refine ⟨ren (rho2 n N (n + M'.size)) M', ren_monotone2 _ hM'm, by rw [ren_size]; exact hM's, ?_⟩
  intro x hx1 hx2
  rw [ren_eval N n (n + M'.size) (rho2 n N (n + M'.size))
    (fun w hw => by unfold rho2; split_ifs <;> omega)
    (fun w hw => by
      unfold rho2
      split
      · left; omega
      · right; simp)
    M' _ _ (rel2 hnN (n + M'.size) (by omega) x) (by simp [Circuit.size])]
  have hc := pad_card (N := N) hnN x
  rw [hM'e (pad x) (by rw [hc]; exact hx1) (by rw [hc]; omega)]
  show f (fun i => pad x (Fin.castLE hnN i)) = f x
  rw [pad_castLE]

end PEqualNP.Outside.L_clb_883_aux

theorem PEqualNP.Outside.L_clb_883 : ∀ c : ℕ, (∀ (n s e : ℕ) (f : (Fin n → Bool) → Bool), (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) → PEqualNP.MetaComplexity.HasCircuitSize n f s → ∃ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ (n + s + 2) ^ c ∧ ∀ x : Fin n → Bool, e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card → (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + Nat.clog 2 n → M.eval (List.ofFn x) = f x) → ∀ (n s e W : ℕ) (f : (Fin n → Bool) → Bool), 1 ≤ W → (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) → PEqualNP.MetaComplexity.HasCircuitSize n f s → ∃ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ (max n (2 ^ (W - 1)) + s + 2) ^ c ∧ ∀ x : Fin n → Bool, e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card → (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + W - 1 → M.eval (List.ofFn x) = f x :=
  PEqualNP.Outside.L_clb_883_aux.main
