import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28371

def cell (V M v : ℕ) (s : Bool) (j : ℕ) : ℕ :=
  V + M + (2 * v + (if s then 1 else 0)) * (M + 1) + j

lemma cell_ge (V M v : ℕ) (s : Bool) (j : ℕ) : V + M ≤ cell V M v s j := by
  unfold cell; omega

lemma cell_inj (V M v1 v2 : ℕ) (s1 s2 : Bool) (j1 j2 : ℕ)
    (hj1 : j1 ≤ M) (hj2 : j2 ≤ M)
    (heq : cell V M v1 s1 j1 = cell V M v2 s2 j2) :
    v1 = v2 ∧ s1 = s2 ∧ j1 = j2 := by
  unfold cell at heq
  have h1 : (2 * v1 + (if s1 then 1 else 0)) * (M + 1) + j1 =
            (2 * v2 + (if s2 then 1 else 0)) * (M + 1) + j2 := by omega
  have hpos : 0 < M + 1 := Nat.succ_pos M
  have hlt1 : j1 < M + 1 := by omega
  have hlt2 : j2 < M + 1 := by omega
  have hq : 2 * v1 + (if s1 then 1 else 0) = 2 * v2 + (if s2 then 1 else 0) := by
    have hd1 : ((2 * v1 + (if s1 then 1 else 0)) * (M + 1) + j1) / (M + 1) =
               2 * v1 + (if s1 then 1 else 0) := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt1, Nat.add_zero]
    have hd2 : ((2 * v2 + (if s2 then 1 else 0)) * (M + 1) + j2) / (M + 1) =
               2 * v2 + (if s2 then 1 else 0) := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt2, Nat.add_zero]
    rw [← hd1, h1, hd2]
  have hr : j1 = j2 := by
    have hm1 : ((2 * v1 + (if s1 then 1 else 0)) * (M + 1) + j1) % (M + 1) = j1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
    have hm2 : ((2 * v2 + (if s2 then 1 else 0)) * (M + 1) + j2) % (M + 1) = j2 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
    rw [← hm1, h1, hm2]
  cases s1 <;> cases s2 <;> simp at hq
  · exact ⟨by omega, rfl, hr⟩
  · omega
  · omega
  · exact ⟨by omega, rfl, hr⟩

lemma main_proof :
    ∀ (F : List (List (ℕ × Bool))) (V : ℕ) (N : List (List ℕ)),
      let M : ℕ := F.length
      (∀ c ∈ F, ∀ l ∈ c, l.1 < V) →
      (∀ x y : ℕ, y ∈ N.getD x [] ↔
         ((x < V ∧ ∃ s : Bool, y = V + M + (2 * x + (if s then 1 else 0)) * (M + 1)) ∨
          (∃ j v : ℕ, ∃ s : Bool, j < M ∧ x = V + j ∧ (v, s) ∈ F.getD j [] ∧
             y = V + M + (2 * v + (if s then 1 else 0)) * (M + 1) + j) ∨
          (∃ v j : ℕ, ∃ s : Bool, v < V ∧ j ≤ M ∧ x = V + M + (2 * v + (if s then 1 else 0)) * (M + 1) + j ∧
             ((j < M ∧ y = x + 1) ∨ (j = M ∧ y = v) ∨ (j < M ∧ (v, s) ∈ F.getD j [] ∧ y = V + j))))) →
      ((∃ W : ℕ → ℕ → ℕ,
          (∀ a : ℕ, a < V + M → W a 0 = a) ∧
          (∀ a i : ℕ, a < V + M → W a (i + 1) ∈ N.getD (W a i) []) ∧
          (∀ a b i j : ℕ, a < V + M → b < V + M → a ≠ b → W a i ≠ W b j)) ↔
       (∃ σ : ℕ → Bool, ∀ c ∈ F, ∃ l ∈ c, σ l.1 = l.2)) := by
  intro F V N
  dsimp only
  set M : ℕ := F.length
  intro hF hN
  constructor
  · rintro ⟨W, hW0, hWstep, hWdisj⟩
    have hfirst : ∀ v : ℕ, v < V → ∃ s : Bool, W v 1 = cell V M v s 0 := by
      intro v hv
      have hst := hWstep v 0 (by omega)
      rw [hW0 v (by omega)] at hst
      rcases (hN v (W v 1)).mp hst with ⟨_, s, hy⟩ | ⟨j, _, _, _, hx, _⟩ | ⟨v', j', s', _, _, hx, _⟩
      · exact ⟨s, by unfold cell; omega⟩
      · omega
      · omega
    let sv : ℕ → Bool := fun v => if hv : v < V then Classical.choose (hfirst v hv) else false
    have hsv_0 : ∀ v : ℕ, v < V → W v 1 = cell V M v (sv v) 0 := by
      intro v hv
      simp only [sv, hv, ↓reduceDIte]
      exact Classical.choose_spec (hfirst v hv)
    have htrack : ∀ v : ℕ, v < V → ∀ k : ℕ, k ≤ M → W v (k + 1) = cell V M v (sv v) k := by
      intro v hv k
      induction k with
      | zero => intro _; exact hsv_0 v hv
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hst := hWstep v (k + 1) (by omega)
        rw [hprev] at hst
        rcases (hN (cell V M v (sv v) k) (W v (k + 2))).mp hst with
          ⟨hlt, _⟩ | ⟨j, _, _, hj, hx, _⟩ | ⟨v', j', s', hv', hj', hx, hbr⟩
        · have := cell_ge V M v (sv v) k; omega
        · have := cell_ge V M v (sv v) k; omega
        · have hceq : cell V M v (sv v) k = cell V M v' s' j' := hx
          rcases cell_inj V M v v' (sv v) s' k j' (by omega) hj' hceq with ⟨rfl, rfl, rfl⟩
          rcases hbr with ⟨_, hy⟩ | ⟨heqM, _⟩ | ⟨_, _, hy⟩
          · rw [hy]; unfold cell; omega
          · omega
          · exfalso
            have hWcl : W (V + k) 0 = V + k := hW0 (V + k) (by omega)
            exact hWdisj v (V + k) (k + 2) 0 (by omega) (by omega) (by omega) (hy.trans hWcl.symm)
    refine ⟨fun v => !(sv v), ?_⟩
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hjM : j < M := hj
    have hcl_eq : F.getD j [] = F[j] := List.getD_eq_getElem F [] hj
    have hst := hWstep (V + j) 0 (by omega)
    rw [hW0 (V + j) (by omega)] at hst
    rcases (hN (V + j) (W (V + j) 1)).mp hst with
      ⟨hlt, _⟩ | ⟨j', v, s, hj', hxj, hmem, hy⟩ | ⟨v', j', s', _, _, hx, _⟩
    · omega
    · have hj_eq : j' = j := by omega
      rw [hj_eq] at hmem hy
      rw [hcl_eq] at hmem
      have hv_lt : v < V := hF F[j] (List.getElem_mem hj) (v, s) hmem
      have hWcl : W (V + j) 1 = cell V M v s j := hy
      have hWv : W v (j + 1) = cell V M v (sv v) j := htrack v hv_lt j (by omega)
      have hs_ne : s ≠ sv v := by
        intro heq
        rw [heq] at hWcl
        exact hWdisj v (V + j) (j + 1) 1 (by omega) (by omega) (by omega) (hWv.trans hWcl.symm)
      refine ⟨(v, s), hmem, ?_⟩
      cases h1 : sv v <;> cases h2 : s <;> simp_all
    · have : V + M ≤ V + j := by omega
      omega
  · rintro ⟨σ, hσ⟩
    have hcl_sat : ∀ j : ℕ, j < M → ∃ l : ℕ × Bool, l ∈ F.getD j [] ∧ σ l.1 = l.2 := by
      intro j hj
      have hget : F.getD j [] = F[j] := List.getD_eq_getElem F [] hj
      rw [hget]
      exact hσ F[j] (List.getElem_mem hj)
    let litOf : ℕ → ℕ × Bool := fun j =>
      if hj : j < M then Classical.choose (hcl_sat j hj) else (0, false)
    have hlit_spec : ∀ j : ℕ, j < M →
        litOf j ∈ F.getD j [] ∧ σ (litOf j).1 = (litOf j).2 ∧ (litOf j).1 < V := by
      intro j hj
      have hsp : litOf j ∈ F.getD j [] ∧ σ (litOf j).1 = (litOf j).2 := by
        simp only [litOf, hj, ↓reduceDIte]
        exact Classical.choose_spec (hcl_sat j hj)
      have hget : F.getD j [] = F[j] := List.getD_eq_getElem F [] hj
      have hv : (litOf j).1 < V := hF F[j] (List.getElem_mem hj) (litOf j) (by rw [← hget]; exact hsp.1)
      exact ⟨hsp.1, hsp.2, hv⟩
    let W : ℕ → ℕ → ℕ := fun a i =>
      if a < V then
        let r := i % (M + 2)
        if r = 0 then a else cell V M a (!(σ a)) (r - 1)
      else
        let j := a - V
        if i % 2 = 0 then a else cell V M (litOf j).1 (litOf j).2 j
    refine ⟨W, ?_, ?_, ?_⟩
    · intro a _
      dsimp only [W]
      by_cases hav : a < V
      · simp [hav]
      · simp [hav]
    · intro a i ha
      dsimp only [W]
      by_cases hav : a < V
      · simp only [hav, ↓reduceIte]
        set r := i % (M + 2)
        have hr_lt : r < M + 2 := Nat.mod_lt i (by omega)
        by_cases hr0 : r = 0
        · have hr1 : (i + 1) % (M + 2) = 1 := by
            have : (i + 1) % (M + 2) = (r + 1) % (M + 2) := by
              dsimp only [r]; rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < M + 2)]
            rw [this, hr0]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hr0, ↓reduceIte, hr1, one_ne_zero, Nat.sub_self]
          apply (hN a _).mpr
          left
          exact ⟨hav, !(σ a), by unfold cell; omega⟩
        · by_cases hrM : r = M + 1
          · have hr_nxt : (i + 1) % (M + 2) = 0 := by
              have : (i + 1) % (M + 2) = (r + 1) % (M + 2) := by
                dsimp only [r]; rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < M + 2)]
              rw [this, hrM]; simp
            simp only [hr0, ↓reduceIte, hr_nxt, hrM, Nat.add_sub_cancel]
            apply (hN _ a).mpr
            right; right
            exact ⟨a, M, !(σ a), hav, le_rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · have hr_nxt : (i + 1) % (M + 2) = r + 1 := by
              have : (i + 1) % (M + 2) = (r + 1) % (M + 2) := by
                dsimp only [r]; rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < M + 2)]
              rw [this]; exact Nat.mod_eq_of_lt (by omega)
            have hr_nxt_ne : r + 1 ≠ 0 := Nat.succ_ne_zero r
            simp only [hr0, ↓reduceIte, hr_nxt, hr_nxt_ne]
            apply (hN _ _).mpr
            right; right
            refine ⟨a, r - 1, !(σ a), hav, by omega, rfl, Or.inl ⟨by omega, ?_⟩⟩
            unfold cell; omega
      · simp only [hav, ↓reduceIte]
        set j := a - V
        have hjM : j < M := by omega
        have ha_eq : a = V + j := by omega
        have hsp := hlit_spec j hjM
        by_cases hi : i % 2 = 0
        · have hi1 : (i + 1) % 2 ≠ 0 := by omega
          simp only [hi, ↓reduceIte, hi1]
          apply (hN a _).mpr
          right; left
          exact ⟨j, (litOf j).1, (litOf j).2, hjM, ha_eq, hsp.1, rfl⟩
        · have hi1 : (i + 1) % 2 = 0 := by omega
          simp only [hi, ↓reduceIte, hi1]
          apply (hN _ a).mpr
          right; right
          exact ⟨(litOf j).1, j, (litOf j).2, hsp.2.2, by omega, rfl, Or.inr (Or.inr ⟨hjM, hsp.1, ha_eq⟩)⟩
    · intro a b i k ha hb hab heq
      dsimp only [W] at heq
      by_cases hav : a < V <;> by_cases hbv : b < V
      · simp only [hav, hbv, ↓reduceIte] at heq
        split_ifs at heq with h1 h2 h2
        · exact hab heq
        · have := cell_ge V M b (!(σ b)) (k % (M + 2) - 1); omega
        · have := cell_ge V M a (!(σ a)) (i % (M + 2) - 1); omega
        · have hri : i % (M + 2) - 1 ≤ M := by have := Nat.mod_lt i (by omega : 0 < M + 2); omega
          have hrk : k % (M + 2) - 1 ≤ M := by have := Nat.mod_lt k (by omega : 0 < M + 2); omega
          have hinj := cell_inj V M a b (!(σ a)) (!(σ b)) _ _ hri hrk heq
          exact hab hinj.1
      · simp only [hav, hbv, ↓reduceIte] at heq
        split_ifs at heq with h1 h2 h2
        · omega
        · have := cell_ge V M (litOf (b - V)).1 (litOf (b - V)).2 (b - V); omega
        · have := cell_ge V M a (!(σ a)) (i % (M + 2) - 1); omega
        · have hri : i % (M + 2) - 1 ≤ M := by have := Nat.mod_lt i (by omega : 0 < M + 2); omega
          have hjb : b - V ≤ M := by omega
          have hinj := cell_inj V M a (litOf (b - V)).1 (!(σ a)) (litOf (b - V)).2 _ _ hri hjb heq
          have hsp := hlit_spec (b - V) (by omega)
          have hsig : (!(σ a)) = σ a := hinj.2.1.trans (hsp.2.1.symm.trans (congrArg σ hinj.1.symm))
          cases h : σ a <;> simp [h] at hsig
      · simp only [hav, hbv, ↓reduceIte] at heq
        split_ifs at heq with h1 h2 h2
        · omega
        · have := cell_ge V M b (!(σ b)) (k % (M + 2) - 1); omega
        · have := cell_ge V M (litOf (a - V)).1 (litOf (a - V)).2 (a - V); omega
        · have hja : a - V ≤ M := by omega
          have hrk : k % (M + 2) - 1 ≤ M := by have := Nat.mod_lt k (by omega : 0 < M + 2); omega
          have hinj := cell_inj V M (litOf (a - V)).1 b (litOf (a - V)).2 (!(σ b)) _ _ hja hrk heq
          have hsp := hlit_spec (a - V) (by omega)
          have hsig : σ b = (!(σ b)) := (congrArg σ hinj.1.symm).trans (hsp.2.1.trans hinj.2.1)
          cases h : σ b <;> simp [h] at hsig
      · simp only [hav, hbv, ↓reduceIte] at heq
        split_ifs at heq with h1 h2 h2
        · exact hab heq
        · have := cell_ge V M (litOf (b - V)).1 (litOf (b - V)).2 (b - V); omega
        · have := cell_ge V M (litOf (a - V)).1 (litOf (a - V)).2 (a - V); omega
        · have hinj := cell_inj V M _ _ _ _ (a - V) (b - V) (by omega) (by omega) heq
          omega

end PEqualNP.Outside.L_lib_28371

theorem PEqualNP.Outside.L_lib_28371 :
  ∀ (F : List (List (ℕ × Bool))) (V : ℕ) (N : List (List ℕ)),
    let M : ℕ := F.length
    (∀ c ∈ F, ∀ l ∈ c, l.1 < V) →
    (∀ x y : ℕ, y ∈ N.getD x [] ↔
       ((x < V ∧ ∃ s : Bool, y = V + M + (2 * x + (if s then 1 else 0)) * (M + 1)) ∨
        (∃ j v : ℕ, ∃ s : Bool, j < M ∧ x = V + j ∧ (v, s) ∈ F.getD j [] ∧
           y = V + M + (2 * v + (if s then 1 else 0)) * (M + 1) + j) ∨
        (∃ v j : ℕ, ∃ s : Bool, v < V ∧ j ≤ M ∧ x = V + M + (2 * v + (if s then 1 else 0)) * (M + 1) + j ∧
           ((j < M ∧ y = x + 1) ∨ (j = M ∧ y = v) ∨ (j < M ∧ (v, s) ∈ F.getD j [] ∧ y = V + j))))) →
    ((∃ W : ℕ → ℕ → ℕ,
        (∀ a : ℕ, a < V + M → W a 0 = a) ∧
        (∀ a i : ℕ, a < V + M → W a (i + 1) ∈ N.getD (W a i) []) ∧
        (∀ a b i j : ℕ, a < V + M → b < V + M → a ≠ b → W a i ≠ W b j)) ↔
     (∃ σ : ℕ → Bool, ∀ c ∈ F, ∃ l ∈ c, σ l.1 = l.2)) :=
  PEqualNP.Outside.L_lib_28371.main_proof
