import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_781_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

lemma run_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    run (g :: gs) w = run gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

lemma run_append (a b : List Gate) (w : List Bool) : run (a ++ b) w = run b (run a w) := by
  simp [run, List.foldl_append]

lemma run_length (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih => rw [run_cons, ih]; simp; omega

def sh (n a : ℕ) (i : ℕ) : ℕ := if i < n then i else i + a

def shg (n a : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (sh n a)⟩

lemma getD_sh (n a : ℕ) (x u v0 : List Bool) (hn : x.length = n) (ha : u.length = a) (i : ℕ) :
    (x ++ u ++ v0).getD (sh n a i) false = (x ++ v0).getD i false := by
  unfold sh
  split_ifs with h
  · rw [List.append_assoc, List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
  · rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
    congr 1; omega

lemma run_shift (n a : ℕ) (x u : List Bool) (hn : x.length = n) (ha : u.length = a) (gs : List Gate) :
    ∀ v0 : List Bool, ∃ v, run gs (x ++ v0) = x ++ v0 ++ v ∧
      run (gs.map (shg n a)) (x ++ u ++ v0) = x ++ u ++ v0 ++ v := by
  induction gs with
  | nil => intro v0; exact ⟨[], by simp [run], by simp [run]⟩
  | cons g gs ih =>
    intro v0
    obtain ⟨v, h1, h2⟩ := ih (v0 ++ [g.op.eval (g.inputs.map fun i => (x ++ v0).getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => (x ++ v0).getD i false) :: v, ?_, ?_⟩
    · rw [run_cons]; simpa [List.append_assoc] using h1
    · rw [List.map_cons, run_cons]
      have e : (shg n a g).op.eval ((shg n a g).inputs.map fun i => (x ++ u ++ v0).getD i false) =
          g.op.eval (g.inputs.map fun i => (x ++ v0).getD i false) := by
        simp only [shg, List.map_map]
        congr 1
        apply List.map_congr_left
        intro i _
        exact getD_sh n a x u v0 hn ha i
      rw [e]; simpa [List.append_assoc] using h2

lemma eval_oor (n : ℕ) (C : Circuit) (x : List Bool) (hx : x.length = n) (h : n + C.size ≤ C.output) :
    C.eval x = false := by
  unfold Circuit.eval
  apply List.getD_eq_default
  have := run_length C.gates x
  unfold Circuit.size at h
  show (run C.gates x).length ≤ C.output
  omega

lemma andc (n : ℕ) (C D : Circuit) (hC : Monotone2 C) (hD : Monotone2 D)
    (hCo : C.output < n + C.size) (hDo : D.output < n + D.size) :
    ∃ E : Circuit, Monotone2 E ∧ E.size = C.size + D.size + 1 ∧
      ∀ x : List Bool, x.length = n → E.eval x = (C.eval x && D.eval x) := by
  refine ⟨⟨C.gates ++ D.gates.map (shg n C.size) ++ [⟨GateOp.and, [C.output, sh n C.size D.output]⟩],
    n + C.size + D.size⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with (hg | ⟨g', hg', rfl⟩) | rfl
    · exact hC g hg
    · have := hD g' hg'
      simpa [shg] using this
    · simp
  · simp [Circuit.size]; omega
  · intro x hx
    unfold Circuit.size at hCo hDo
    obtain ⟨u, hu, -⟩ := run_shift n 0 x [] hx rfl C.gates []
    simp only [List.append_nil] at hu
    have hul : u.length = C.gates.length := by
      have := run_length C.gates x; rw [hu] at this; simp at this; omega
    obtain ⟨v, hv, hv2⟩ := run_shift n C.gates.length x u hx hul D.gates []
    simp only [List.append_nil] at hv hv2
    have hvl : v.length = D.gates.length := by
      have := run_length D.gates x; rw [hv] at this; simp at this; omega
    have hCe : C.eval x = (x ++ u).getD C.output false := by
      show (run C.gates x).getD C.output false = _; rw [hu]
    have hDe : D.eval x = (x ++ v).getD D.output false := by
      show (run D.gates x).getD D.output false = _; rw [hv]
    have hEw : Circuit.wires ⟨C.gates ++ D.gates.map (shg n C.size) ++ [⟨GateOp.and, [C.output, sh n C.size D.output]⟩],
        n + C.size + D.size⟩ x = x ++ u ++ v ++
          [((x ++ u ++ v).getD C.output false && (x ++ u ++ v).getD (sh n C.size D.output) false)] := by
      show run _ x = _
      rw [run_append, run_append, hu]
      show run _ (run (D.gates.map (shg n C.gates.length)) (x ++ u)) = _
      rw [hv2]
      simp [run, GateOp.eval]
    unfold Circuit.eval
    rw [hEw]
    show (x ++ u ++ v ++ _).getD (n + C.gates.length + D.gates.length) false = _
    rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    have h0 : n + C.gates.length + D.gates.length - (x ++ u ++ v).length = 0 := by simp; omega
    rw [h0]
    simp only [List.getD_cons_zero]
    have h1 : (x ++ u ++ v).getD C.output false = (x ++ u).getD C.output false :=
      List.getD_append _ _ _ _ (by simp; omega)
    have h2 := getD_sh n C.gates.length x u v hx hul D.output
    show ((x ++ u ++ v).getD C.output false && (x ++ u ++ v).getD (sh n C.gates.length D.output) false) = _
    rw [h1, h2]
    show _ = ((run C.gates x).getD C.output false && (run D.gates x).getD D.output false)
    rw [hu, hv]

lemma main {n : ℕ} (S : ℕ) (L Qp : (Fin n → Bool) → Prop)
    (key : ∀ B : Finset (Fin n → Bool), B.Nonempty → (∀ x ∈ B, L x ∧ ¬ Qp x) →
      ∃ C : Circuit, Monotone2 C ∧ C.size ≤ S ∧ (∀ x, L x → Qp x → C.eval (List.ofFn x) = true) ∧
        2 * (B.filter (fun x => C.eval (List.ofFn x) = true)).card ≤ B.card) :
    ∃ M : Circuit, Monotone2 M ∧ M.size ≤ (n + 1) * (S + 1) ∧
      ∀ x, L x → (M.eval (List.ofFn x) = true ↔ Qp x) := by
  classical
  have step : ∀ t : ℕ, ∀ B : Finset (Fin n → Bool), B.Nonempty → (∀ x ∈ B, L x ∧ ¬ Qp x) →
      B.card < 2 ^ t → ∃ M : Circuit, Monotone2 M ∧ M.size + 1 ≤ t * (S + 1) ∧
        (∀ x, L x → Qp x → M.eval (List.ofFn x) = true) ∧ ∀ x ∈ B, M.eval (List.ofFn x) = false := by
    intro t
    induction t with
    | zero =>
      intro B hB _ hc
      have h1 := hB.card_pos
      rw [pow_zero] at hc
      omega
    | succ t ih =>
      intro B hB hB2 hc
      have hring : (t + 1) * (S + 1) = t * (S + 1) + S + 1 := by ring
      obtain ⟨C, hCm, hCs, hCa, hCh⟩ := key B hB hB2
      have hrej : ∀ x ∈ B, x ∉ B.filter (fun x => C.eval (List.ofFn x) = true) →
          C.eval (List.ofFn x) = false := by
        intro x hx hx'
        by_contra h
        exact hx' (Finset.mem_filter.mpr ⟨hx, by simpa using h⟩)
      by_cases hE : (B.filter (fun x => C.eval (List.ofFn x) = true)).Nonempty
      · have hc' : (B.filter (fun x => C.eval (List.ofFn x) = true)).card < 2 ^ t := by
          rw [pow_succ] at hc; omega
        obtain ⟨M', hMm, hMs, hMa, hMr⟩ :=
          ih _ hE (fun x hx => hB2 x (Finset.mem_filter.mp hx).1) hc'
        by_cases hCo : C.output < n + C.size
        · by_cases hMo : M'.output < n + M'.size
          · obtain ⟨E, hEm, hEs, hEe⟩ := andc n C M' hCm hMm hCo hMo
            refine ⟨E, hEm, ?_, ?_, ?_⟩
            · rw [hEs]; omega
            · intro x hL hQ
              rw [hEe _ (by simp), hCa x hL hQ, hMa x hL hQ]; rfl
            · intro x hx
              rw [hEe _ (by simp)]
              by_cases hx' : x ∈ B.filter (fun x => C.eval (List.ofFn x) = true)
              · rw [hMr x hx']; simp
              · rw [hrej x hx hx']; simp
          · have hf : ∀ x : Fin n → Bool, M'.eval (List.ofFn x) = false :=
              fun x => eval_oor n M' _ (by simp) (by omega)
            exact ⟨M', hMm, by omega, hMa, fun x _ => hf x⟩
        · have hf : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = false :=
            fun x => eval_oor n C _ (by simp) (by omega)
          exact ⟨C, hCm, by omega, hCa, fun x _ => hf x⟩
      · exact ⟨C, hCm, by omega, hCa, fun x hx => hrej x hx (fun h => hE ⟨x, h⟩)⟩
  by_cases h0 : (Finset.univ.filter (fun x : Fin n → Bool => L x ∧ ¬ Qp x)).Nonempty
  · have hcard : (Finset.univ.filter (fun x : Fin n → Bool => L x ∧ ¬ Qp x)).card < 2 ^ (n + 1) := by
      have h1 := Finset.card_filter_le (Finset.univ : Finset (Fin n → Bool)) (fun x => L x ∧ ¬ Qp x)
      have h2 : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
      have h3 : 2 ^ n < 2 ^ (n + 1) := by rw [pow_succ]; have := Nat.pow_pos (n := n) (show 0 < 2 by norm_num); omega
      omega
    obtain ⟨M, hm, hs, ha, hr⟩ := step (n + 1) _ h0 (fun x hx => (Finset.mem_filter.mp hx).2) hcard
    refine ⟨M, hm, by omega, fun x hL => ⟨fun h => ?_, ha x hL⟩⟩
    by_contra hq
    have := hr x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, hq⟩)
    rw [this] at h
    exact Bool.false_ne_true h
  · refine ⟨⟨[⟨GateOp.and, []⟩], n⟩, ?_, ?_, fun x hL => ⟨fun _ => ?_, fun _ => ?_⟩⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg; simp
    · show 1 ≤ (n + 1) * (S + 1)
      exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    · by_contra hq
      exact h0 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, hq⟩⟩
    · show (List.ofFn x ++ [GateOp.and.eval ([].map fun i => (List.ofFn x).getD i false)]).getD n false = true
      rw [List.getD_append_right _ _ _ _ (by simp)]
      simp [GateOp.eval]

end PEqualNP.Outside.L_clb_781_aux

open PEqualNP.Outside.L_clb_781_aux in
theorem PEqualNP.Outside.L_clb_781 : (∀ (N k e S : ℕ),
  (¬ ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ (N * (N - 1) / 2 + 1) * (S + 1) ∧
    ∀ x : Fin (N * (N - 1) / 2) → Bool, (List.ofFn x).count true = e →
      (M.eval (List.ofFn x) = true ↔
        ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  ∃ B : Finset (Fin (N * (N - 1) / 2) → Bool),
    B.Nonempty ∧
    (∀ x ∈ B, (List.ofFn x).count true = e ∧
      ¬ ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
        (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∧
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C → C.size ≤ S →
      (∀ x : Fin (N * (N - 1) / 2) → Bool, (List.ofFn x).count true = e →
        (∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
        C.eval (List.ofFn x) = true) →
      B.card < 2 * (B.filter (fun x => C.eval (List.ofFn x) = true)).card) := by
  intro N k e S H
  by_contra hno
  apply H
  refine main S (fun x => (List.ofFn x).count true = e)
    (fun x => ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ?_
  intro B hB hB2
  by_contra hc
  refine hno ⟨B, hB, hB2, fun C hC hS hacc => ?_⟩
  by_contra hlt
  exact hc ⟨C, hC, hS, hacc, by omega⟩
