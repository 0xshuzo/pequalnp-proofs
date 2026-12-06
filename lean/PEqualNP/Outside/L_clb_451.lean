import Mathlib
import PEqualNP.Defs

-- Includes the local tableau simulation, Apache-2.0.

namespace PEqualNP.Outside.L_clb_451_aux

/-- P is the union of DTIME over polynomial bounds. -/
theorem P_iff : ∀ L : Language Bool, L ∈ PEqualNP.Library.P ↔
    ∃ p : Polynomial ℕ, L ∈ PEqualNP.Library.DTIME (fun n : ℕ => Polynomial.eval n p) := by
  intro L
  constructor
  · rintro ⟨f, hf, ⟨c⟩⟩
    exact ⟨c.time, f, hf, c.toTM2ComputableInTime, fun n => le_rfl⟩
  · rintro ⟨p, f, hf, c, hc⟩
    refine ⟨f, hf, ⟨⟨c.toTM2ComputableAux, p, fun a => ?_⟩⟩⟩
    exact ⟨(c.outputsFun a).toEvalsTo, (c.outputsFun a).steps_le_m.trans (hc _)⟩

end PEqualNP.Outside.L_clb_451_aux


/-!
# Layered circuits from formulas

Helper module (proofs only, no statement may use it).

* `Ex α`: formulas over variables `α` with constants, NOT, binary AND and OR; `Ex.eval`,
  `Ex.size` (number of nodes), `Ex.bind` (substitution).
* `Sim F s`: a fan-in-two AND/OR/NOT gate list of at most `s` gates that, appended to any wire
  list whose wires `w a` carry `ρ a`, makes wires `w' b` carry `F ρ b`. The gate list depends
  only on the length of the wire list and on `w`, not on the values.
* `sim_comp`, `sim_iter`, `sim_layer`: composition, iteration and one layer of formulas.
* `exists_ex`: every function of the bits of a finite type is a formula of size bounded by the
  size of the type; `exists_ex_det`: the same for a quantity determined by an encoding.
-/

namespace PEqualNP.Outside.L_clb_451_aux.Tableau

open PEqualNP.CircuitLowerBounds

/-- Formulas. -/
inductive Ex (α : Type) where
  | var : α → Ex α
  | const : Bool → Ex α
  | not : Ex α → Ex α
  | and : Ex α → Ex α → Ex α
  | or : Ex α → Ex α → Ex α

namespace Ex

variable {α β : Type}

/-- Value of a formula. -/
def eval (ρ : α → Bool) : Ex α → Bool
  | var a => ρ a
  | const b => b
  | not e => !(eval ρ e)
  | and e f => eval ρ e && eval ρ f
  | or e f => eval ρ e || eval ρ f

/-- Number of nodes. -/
def size : Ex α → ℕ
  | var _ => 1
  | const _ => 1
  | not e => size e + 1
  | and e f => size e + size f + 1
  | or e f => size e + size f + 1

/-- Substitution. -/
def bind (σ : α → Ex β) : Ex α → Ex β
  | var a => σ a
  | const b => const b
  | not e => not (bind σ e)
  | and e f => and (bind σ e) (bind σ f)
  | or e f => or (bind σ e) (bind σ f)

theorem eval_bind (ρ : β → Bool) (σ : α → Ex β) (e : Ex α) :
    eval ρ (bind σ e) = eval (fun a => eval ρ (σ a)) e := by
  induction e with
  | var a => rfl
  | const b => rfl
  | not e ih => simp [bind, eval, ih]
  | and e f ih1 ih2 => simp [bind, eval, ih1, ih2]
  | or e f ih1 ih2 => simp [bind, eval, ih1, ih2]

theorem size_bind (σ : α → Ex β) (hσ : ∀ a, size (σ a) = 1) (e : Ex α) :
    size (bind σ e) = size e := by
  induction e with
  | var a => exact hσ a
  | const b => rfl
  | not e ih => simp [bind, size, ih]
  | and e f ih1 ih2 => simp [bind, size, ih1, ih2]
  | or e f ih1 ih2 => simp [bind, size, ih1, ih2]

end Ex

open Ex

/-! ## Wires -/

/-- All wires after running a gate list on the wire list `W`. -/
def run (gs : List Gate) (W : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) W

theorem run_wires (C : Circuit) (x : List Bool) : C.wires x = run C.gates x := rfl

theorem run_append (gs gs' : List Gate) (W : List Bool) :
    run (gs ++ gs') W = run gs' (run gs W) := by
  simp [run, List.foldl_append]

theorem run_nil (W : List Bool) : run [] W = W := rfl

theorem run_single (g : Gate) (W : List Bool) :
    run [g] W = W ++ [g.op.eval (g.inputs.map fun i => W.getD i false)] := rfl

theorem run_prefix (gs : List Gate) : ∀ W : List Bool, ∃ t, run gs W = W ++ t := by
  induction gs with
  | nil => intro W; exact ⟨[], by simp [run]⟩
  | cons g gs ih =>
    intro W
    obtain ⟨t, ht⟩ := ih (W ++ [g.op.eval (g.inputs.map fun i => W.getD i false)])
    refine ⟨[g.op.eval (g.inputs.map fun i => W.getD i false)] ++ t, ?_⟩
    change run gs _ = _
    rw [ht, List.append_assoc]

theorem length_run (gs : List Gate) : ∀ W : List Bool, (run gs W).length = W.length + gs.length := by
  induction gs with
  | nil => intro W; simp [run]
  | cons g gs ih =>
    intro W
    change (run gs _).length = _
    rw [ih]; simp; omega

theorem getD_run (gs : List Gate) (W : List Bool) (i : ℕ) (h : i < W.length) :
    (run gs W).getD i false = W.getD i false := by
  obtain ⟨t, ht⟩ := run_prefix gs W
  rw [ht, List.getD_append _ _ _ _ h]

/-- `W` carries `ρ` on the wires `w`. -/
def Rep {α : Type} (W : List Bool) (w : α → ℕ) (ρ : α → Bool) : Prop :=
  ∀ a, w a < W.length ∧ W.getD (w a) false = ρ a

theorem rep_run {α : Type} {W : List Bool} {w : α → ℕ} {ρ : α → Bool} (h : Rep W w ρ)
    (gs : List Gate) : Rep (run gs W) w ρ := by
  intro a
  refine ⟨?_, ?_⟩
  · rw [length_run]; have := (h a).1; omega
  · rw [getD_run _ _ _ (h a).1]; exact (h a).2

/-- A gate allowed in `SIZE`. -/
def Basic (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

/-! ## Compiling one formula -/

section compile

variable {α : Type} (w : α → ℕ)

/-- The gates of a formula appended after `N` wires, and its output wire. -/
def compile : Ex α → ℕ → List Gate × ℕ
  | .var a, _ => ([], w a)
  | .const b, N => ([⟨if b then GateOp.and else GateOp.or, []⟩], N)
  | .not e, N =>
    let p := compile e N
    (p.1 ++ [⟨GateOp.not, [p.2]⟩], N + p.1.length)
  | .and e f, N =>
    let p := compile e N
    let q := compile f (N + p.1.length)
    (p.1 ++ q.1 ++ [⟨GateOp.and, [p.2, q.2]⟩], N + p.1.length + q.1.length)
  | .or e f, N =>
    let p := compile e N
    let q := compile f (N + p.1.length)
    (p.1 ++ q.1 ++ [⟨GateOp.or, [p.2, q.2]⟩], N + p.1.length + q.1.length)

theorem compile_basic : ∀ (e : Ex α) (N : ℕ), ∀ g ∈ (compile w e N).1, Basic g
  | .var a, N => by simp [compile]
  | .const b, N => by
    intro g hg
    simp only [compile, List.mem_singleton] at hg
    subst hg
    cases b <;> simp [Basic]
  | .not e, N => by
    intro g hg
    simp only [compile, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | hg
    · exact compile_basic e N g hg
    · subst hg; simp [Basic]
  | .and e f, N => by
    intro g hg
    simp only [compile, List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | hg) | hg
    · exact compile_basic e N g hg
    · exact compile_basic f _ g hg
    · subst hg; simp [Basic]
  | .or e f, N => by
    intro g hg
    simp only [compile, List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | hg) | hg
    · exact compile_basic e N g hg
    · exact compile_basic f _ g hg
    · subst hg; simp [Basic]

theorem compile_length : ∀ (e : Ex α) (N : ℕ), (compile w e N).1.length ≤ size e
  | .var a, N => by simp [compile, size]
  | .const b, N => by simp [compile, size]
  | .not e, N => by
    have := compile_length e N
    simp only [compile, size, List.length_append, List.length_singleton]; omega
  | .and e f, N => by
    have := compile_length e N
    have := compile_length f (N + (compile w e N).1.length)
    simp only [compile, size, List.length_append, List.length_singleton]; omega
  | .or e f, N => by
    have := compile_length e N
    have := compile_length f (N + (compile w e N).1.length)
    simp only [compile, size, List.length_append, List.length_singleton]; omega

theorem getD_snoc_len (W : List Bool) (b : Bool) : (W ++ [b]).getD W.length false = b := by
  simp

theorem compile_spec : ∀ (e : Ex α) (W : List Bool) (ρ : α → Bool), Rep W w ρ →
    (compile w e W.length).2 < W.length + (compile w e W.length).1.length ∧
    (run (compile w e W.length).1 W).getD (compile w e W.length).2 false = eval ρ e
  | .var a, W, ρ, h => by
    simp only [compile, List.length_nil, Nat.add_zero, run_nil, eval]
    exact h a
  | .const b, W, ρ, h => by
    simp only [compile, List.length_singleton, run_single, eval]
    refine ⟨by omega, ?_⟩
    rw [getD_snoc_len]
    cases b <;> simp [GateOp.eval]
  | .not e, W, ρ, h => by
    obtain ⟨h1, h2⟩ := compile_spec e W ρ h
    simp only [compile, List.length_append, List.length_singleton, run_append, run_single,
      eval]
    refine ⟨by omega, ?_⟩
    have hl := length_run (compile w e W.length).1 W
    rw [← hl, getD_snoc_len]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons]
    exact congrArg _ h2
  | .and e f, W, ρ, h => by
    obtain ⟨h1, h2⟩ := compile_spec e W ρ h
    set p := compile w e W.length
    have hl := length_run p.1 W
    have h' := rep_run h p.1
    obtain ⟨h3, h4⟩ := compile_spec f (run p.1 W) ρ h'
    rw [hl] at h3 h4
    simp only [compile, List.length_append, List.length_singleton, run_append, run_single,
      eval]
    refine ⟨by omega, ?_⟩
    set q := compile w f (W.length + p.1.length)
    have hl2 := length_run q.1 (run p.1 W)
    rw [hl] at hl2
    have e1 : W.length + p.1.length + q.1.length = (run q.1 (run p.1 W)).length := by
      rw [hl2]
    rw [e1, getD_snoc_len]
    have e2 : (run q.1 (run p.1 W)).getD p.2 false = eval ρ e := by
      rw [getD_run _ _ _ (by rw [hl]; omega), h2]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id,
      Bool.and_true]
    exact congrArg₂ _ e2 h4
  | .or e f, W, ρ, h => by
    obtain ⟨h1, h2⟩ := compile_spec e W ρ h
    set p := compile w e W.length
    have hl := length_run p.1 W
    have h' := rep_run h p.1
    obtain ⟨h3, h4⟩ := compile_spec f (run p.1 W) ρ h'
    rw [hl] at h3 h4
    simp only [compile, List.length_append, List.length_singleton, run_append, run_single,
      eval]
    refine ⟨by omega, ?_⟩
    set q := compile w f (W.length + p.1.length)
    have hl2 := length_run q.1 (run p.1 W)
    rw [hl] at hl2
    have e1 : W.length + p.1.length + q.1.length = (run q.1 (run p.1 W)).length := by
      rw [hl2]
    rw [e1, getD_snoc_len]
    have e2 : (run q.1 (run p.1 W)).getD p.2 false = eval ρ e := by
      rw [getD_run _ _ _ (by rw [hl]; omega), h2]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id,
      Bool.or_false]
    exact congrArg₂ _ e2 h4

end compile

/-! ## Simulations -/

/-- A gate list of at most `s` gates computing `F` from wires `w` to wires `w'`. -/
def Sim {α β : Type} (F : (α → Bool) → (β → Bool)) (s : ℕ) : Prop :=
  ∀ (N : ℕ) (w : α → ℕ), ∃ (gs : List Gate) (w' : β → ℕ), (∀ g ∈ gs, Basic g) ∧
    gs.length ≤ s ∧ ∀ (W : List Bool) (ρ : α → Bool), W.length = N → Rep W w ρ →
      Rep (run gs W) w' (F ρ)

theorem sim_mono {α β : Type} {F : (α → Bool) → (β → Bool)} {s t : ℕ} (h : Sim F s)
    (hst : s ≤ t) : Sim F t := by
  intro N w
  obtain ⟨gs, w', h1, h2, h3⟩ := h N w
  exact ⟨gs, w', h1, h2.trans hst, h3⟩

theorem sim_id {α : Type} : Sim (fun ρ : α → Bool => ρ) 0 := by
  intro N w
  exact ⟨[], w, by simp, by simp, fun W ρ _ h => h⟩

theorem sim_comp {α β γ : Type} {F : (α → Bool) → (β → Bool)} {G : (β → Bool) → (γ → Bool)}
    {s t : ℕ} (hF : Sim F s) (hG : Sim G t) : Sim (fun ρ => G (F ρ)) (s + t) := by
  intro N w
  obtain ⟨gs, w', h1, h2, h3⟩ := hF N w
  obtain ⟨gs', w'', h1', h2', h3'⟩ := hG (N + gs.length) w'
  refine ⟨gs ++ gs', w'', ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact h1 g hg
    · exact h1' g hg
  · rw [List.length_append]; omega
  · intro W ρ hW hR
    rw [run_append]
    exact h3' _ _ (by rw [length_run, hW]) (h3 W ρ hW hR)

theorem sim_iter {α : Type} {F : (α → Bool) → (α → Bool)} {s : ℕ} (hF : Sim F s) :
    ∀ k : ℕ, Sim (F^[k]) (k * s) := by
  intro k
  induction k with
  | zero => rw [Nat.zero_mul]; exact sim_id
  | succ k ih =>
    have := sim_comp hF ih
    refine sim_mono ?_ (by rw [Nat.succ_mul, Nat.add_comm])
    rw [Function.iterate_succ]; exact this

theorem sim_layer_list {α β : Type} (e : β → Ex α) (l : List β) (N : ℕ) (w : α → ℕ) :
    ∃ (gs : List Gate) (w' : β → ℕ), (∀ g ∈ gs, Basic g) ∧
      gs.length ≤ (l.map fun b => size (e b)).sum ∧
      ∀ (W : List Bool) (ρ : α → Bool), W.length = N → Rep W w ρ →
        ∀ b ∈ l, w' b < (run gs W).length ∧ (run gs W).getD (w' b) false = eval ρ (e b) := by
  classical
  induction l generalizing N with
  | nil => exact ⟨[], fun _ => 0, by simp, by simp, fun W ρ _ _ b hb => by simp at hb⟩
  | cons b l ih =>
    have c0 := compile_basic w (e b) N
    have cL := compile_length w (e b) N
    have cS : ∀ (W : List Bool) (ρ : α → Bool), W.length = N → Rep W w ρ →
        (compile w (e b) N).2 < N + (compile w (e b) N).1.length ∧
        (run (compile w (e b) N).1 W).getD (compile w (e b) N).2 false = eval ρ (e b) := by
      intro W ρ hW hR; subst hW; exact compile_spec w (e b) W ρ hR
    generalize compile w (e b) N = p at c0 cL cS
    obtain ⟨gs, w', h1, h2, h3⟩ := ih (N + p.1.length)
    refine ⟨p.1 ++ gs, fun b' => if b' = b then p.2 else w' b', ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact c0 g hg
      · exact h1 g hg
    · simp only [List.length_append, List.map_cons, List.sum_cons]; omega
    · intro W ρ hW hR b' hb'
      rw [run_append]
      have hl := length_run p.1 W
      have hR' := rep_run hR p.1
      by_cases hbb : b' = b
      · subst hbb
        simp only [ite_true]
        obtain ⟨c1, c2⟩ := cS W ρ hW hR
        refine ⟨?_, ?_⟩
        · rw [length_run, hl]; omega
        · rw [getD_run _ _ _ (by rw [hl]; omega)]; exact c2
      · simp only [hbb, ite_false]
        have hb'' : b' ∈ l := by
          rcases List.mem_cons.1 hb' with h | h
          · exact absurd h hbb
          · exact h
        exact h3 (run p.1 W) ρ (by rw [hl, hW]) hR' b' hb''

theorem sim_layer {α β : Type} [Fintype β] (e : β → Ex α) :
    Sim (fun ρ b => eval ρ (e b)) (∑ b, size (e b)) := by
  classical
  intro N w
  obtain ⟨gs, w', h1, h2, h3⟩ := sim_layer_list e Finset.univ.toList N w
  refine ⟨gs, w', h1, ?_, ?_⟩
  · refine h2.trans (le_of_eq ?_)
    rw [Finset.sum_map_toList]
  · intro W ρ hW hR b
    exact h3 W ρ hW hR b (Finset.mem_toList.2 (Finset.mem_univ b))

/-! ## Every function of finitely many bits is a formula -/

theorem exists_ex_fin : ∀ (k : ℕ) (f : (Fin k → Bool) → Bool),
    ∃ E : Ex (Fin k), size E + 6 ≤ 7 * 2 ^ k ∧ ∀ ρ, eval ρ E = f ρ
  | 0, f => ⟨Ex.const (f fun i => i.elim0), by simp [size], fun ρ => by
      simp only [eval]; congr 1; funext i; exact i.elim0⟩
  | k + 1, f => by
    obtain ⟨E1, s1, e1⟩ := exists_ex_fin k (fun τ => f (Fin.snoc τ true))
    obtain ⟨E0, s0, e0⟩ := exists_ex_fin k (fun τ => f (Fin.snoc τ false))
    let σ : Fin k → Ex (Fin (k + 1)) := fun i => Ex.var i.castSucc
    have hσ : ∀ i, size (σ i) = 1 := fun i => rfl
    refine ⟨Ex.or (Ex.and (Ex.var (Fin.last k)) (bind σ E1))
      (Ex.and (Ex.not (Ex.var (Fin.last k))) (bind σ E0)),
      ?_, ?_⟩
    · simp only [size, size_bind σ hσ]; rw [pow_succ]; omega
    · intro ρ
      simp only [eval, eval_bind, σ, e1, e0]
      have h := Fin.snoc_init_self ρ
      cases hl : ρ (Fin.last k)
      · simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or]
        conv_rhs => rw [← h, hl]
        rfl
      · simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
        conv_rhs => rw [← h, hl]
        rfl

theorem exists_ex {V : Type} [Fintype V] (f : (V → Bool) → Bool) :
    ∃ E : Ex V, size E + 6 ≤ 7 * 2 ^ Fintype.card V ∧ ∀ ρ, eval ρ E = f ρ := by
  let e := Fintype.equivFin V
  obtain ⟨E, s, h⟩ := exists_ex_fin (Fintype.card V) (fun τ => f (fun v => τ (e v)))
  let σ : Fin (Fintype.card V) → Ex V := fun i => Ex.var (e.symm i)
  refine ⟨bind σ E, by rw [size_bind σ (fun _ => rfl)]; exact s, fun ρ => ?_⟩
  rw [eval_bind, h]
  simp [σ, eval]

theorem exists_ex_det {X V : Type} [Fintype V] (enc : X → V → Bool) (P : X → Prop)
    (f : X → Bool) (hdet : ∀ x y, P x → P y → enc x = enc y → f x = f y) :
    ∃ E : Ex V, size E + 6 ≤ 7 * 2 ^ Fintype.card V ∧ ∀ x, P x → eval (enc x) E = f x := by
  classical
  let F : (V → Bool) → Bool := fun b => if h : ∃ x, P x ∧ enc x = b then f h.choose else false
  obtain ⟨E, s, h⟩ := exists_ex F
  refine ⟨E, s, fun x hx => ?_⟩
  rw [h]
  have hex : ∃ y, P y ∧ enc y = enc x := ⟨x, hx, rfl⟩
  simp only [F, hex]
  exact hdet _ _ hex.choose_spec.1 hx hex.choose_spec.2

end PEqualNP.Outside.L_clb_451_aux.Tableau

/-!
# Running machines: generic facts

Helper module (proofs only, no statement may use it).

* iterating the step function from `none` stays at `none`;
* a step-by-step simulation carries a run of one machine to a run of another;
* a stack grows by at most a constant per step (`maxPush`), so the output of a machine is at
  most the input length plus a constant times the number of steps;
* the initial and the final configuration written with `Function.update`;
* a polynomial with natural coefficients is monotone.
-/

namespace PEqualNP.Outside.L_clb_451_aux.Machines

open Turing

theorem iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

/-- If every step of `f` is matched by a step of `g` through `emb`, a run of `f` is matched by a
run of `g` of the same length. -/
theorem simulate {σ τ : Type} (f : σ → Option σ) (g : τ → Option τ) (emb : σ → τ)
    (h : ∀ c c', f c = some c' → g (emb c) = some (emb c')) :
    ∀ (n : ℕ) (a b : σ), (flip bind f)^[n] (some a) = some b →
      (flip bind g)^[n] (some (emb a)) = some (emb b) := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have : a = b := Option.some.inj hab
    rw [this]; rfl
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab ⊢
    cases hfa : f a with
    | none =>
      have e : flip bind f (some a) = none := hfa
      rw [e, iterate_none] at hab
      exact absurd hab (by simp)
    | some c =>
      have e : flip bind f (some a) = some c := hfa
      have e' : flip bind g (some (emb a)) = some (emb c) := h a c hfa
      rw [e] at hab
      rw [e']
      exact ih c b hab

section pushes

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The largest number of pushes one run of a statement can make. -/
def pushes : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => max (pushes q₁) (pushes q₂)
  | .goto _ => 0
  | .halt => 0

theorem stepAux_length (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      rw [Function.update_self, List.length_cons]; omega
    · rw [Function.update_of_ne h]; omega
  | peek k' f q ih => exact ih _ _
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      rw [Function.update_self, List.length_tail]; omega
    · rw [Function.update_of_ne h]
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushes]
    cases f v
    · exact (ih₂ v S).trans (by have := le_max_right (pushes q₁) (pushes q₂); omega)
    · exact (ih₁ v S).trans (by have := le_max_left (pushes q₁) (pushes q₂); omega)
  | goto f => simp [TM2.stepAux, pushes]
  | halt => simp [TM2.stepAux, pushes]

end pushes

/-- The largest number of pushes one step of a machine can make. -/
noncomputable def maxPush (tm : FinTM2) : ℕ :=
  (@Finset.univ tm.Λ tm.ΛFin).sup fun l => pushes (tm.m l)

theorem step_length (tm : FinTM2) (c c' : TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : TM2.step tm.m c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + maxPush tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    refine (stepAux_length _ _ _ _).trans ?_
    have : pushes (tm.m l) ≤ maxPush tm :=
      Finset.le_sup (f := fun l => pushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)
    simpa using this

theorem run_length (tm : FinTM2) (k : tm.K) :
    ∀ (n : ℕ) (a b : TM2.Cfg tm.Γ tm.Λ tm.σ),
      (flip bind (TM2.step tm.m))^[n] (some a) = some b →
      (b.stk k).length ≤ (a.stk k).length + maxPush tm * n := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have : a = b := Option.some.inj hab
    rw [this]; simp
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab
    cases hfa : TM2.step tm.m a with
    | none =>
      have e : flip bind (TM2.step tm.m) (some a) = none := hfa
      rw [e, iterate_none] at hab
      exact absurd hab (by simp)
    | some c =>
      have e : flip bind (TM2.step tm.m) (some a) = some c := hfa
      rw [e] at hab
      have h1 := ih c b hab
      have h2 := step_length tm a c hfa k
      rw [Nat.mul_succ]; omega

theorem initList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    initList tm s =
      (⟨some tm.main, tm.initialState, Function.update (fun _ => []) tm.k₀ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ) := by
  unfold initList
  congr 1
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp
  · simp [h]

theorem haltList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    haltList tm s =
      (⟨none, tm.initialState, Function.update (fun _ => []) tm.k₁ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ) := by
  unfold haltList
  congr 1
  funext k
  by_cases h : k = tm.k₁
  · subst h; simp
  · simp [h]

theorem eval_mono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add]; exact add_le_add hp hq
  | monomial d c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

end PEqualNP.Outside.L_clb_451_aux.Machines

/-!
# Translating a machine to other stack indices, alphabets, labels and states

Helper module (proofs only, no statement may use it). Given an equivalence of stack indices
`eK`, a map of labels `eΛ`, an equivalence of internal states `eσ`, a map `π` of all stack
symbols into one alphabet `G`, and inverses on a subset `ι k : G → Option (Γ k)` of `π` on a set
`T` of symbols, `tr` rewrites a statement over the new types. As long as every symbol on the
stacks lies in `T` and every symbol the statement pushes lies in `T`, the translated statement
does exactly what the original does, read through `mapC` (`stepAux_tr`).
-/

open Turing

namespace PEqualNP.Outside.L_clb_451_aux.Enum


section tr

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
  {K' : Type} [DecidableEq K'] {G Λ' σ' : Type}
  (eK : K ≃ K') (eΛ : Λ → Λ') (eσ : σ ≃ σ') (π : (Σ k, Γ k) → G) (ι : ∀ k, G → Option (Γ k))

/-- The translated statement. -/
def tr : TM2.Stmt Γ Λ σ → TM2.Stmt (fun _ : K' => G) Λ' σ'
  | .push k f q => .push (eK k) (fun v => π ⟨k, f (eσ.symm v)⟩) (tr q)
  | .peek k f q => .peek (eK k) (fun v o => eσ (f (eσ.symm v) (o.bind (ι k)))) (tr q)
  | .pop k f q => .pop (eK k) (fun v o => eσ (f (eσ.symm v) (o.bind (ι k)))) (tr q)
  | .load a q => .load (fun v => eσ (a (eσ.symm v))) (tr q)
  | .branch f q₁ q₂ => .branch (fun v => f (eσ.symm v)) (tr q₁) (tr q₂)
  | .goto f => .goto (fun v => eΛ (f (eσ.symm v)))
  | .halt => .halt

/-- The translated stacks. -/
def mapS (S : ∀ k, List (Γ k)) : K' → List G :=
  fun k' => (S (eK.symm k')).map (fun s => π ⟨eK.symm k', s⟩)

/-- The translated configuration. -/
def mapC (c : TM2.Cfg Γ Λ σ) : TM2.Cfg (fun _ : K' => G) Λ' σ' :=
  ⟨c.l.map eΛ, eσ c.var, mapS eK π c.stk⟩

/-- The symbols a statement may push. -/
def pushSet : TM2.Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k f q => Set.range (fun v => (⟨k, f v⟩ : Σ k, Γ k)) ∪ pushSet q
  | .peek _ _ q => pushSet q
  | .pop _ _ q => pushSet q
  | .load _ q => pushSet q
  | .branch _ q₁ q₂ => pushSet q₁ ∪ pushSet q₂
  | .goto _ => ∅
  | .halt => ∅

theorem pushSet_finite [Finite σ] (q : TM2.Stmt Γ Λ σ) : (pushSet q).Finite := by
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | peek _ _ q ih => exact ih
  | pop _ _ q ih => exact ih
  | load _ q ih => exact ih
  | branch _ q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

/-- Every symbol on the stacks lies in `T`. -/
def Good (T : Set (Σ k, Γ k)) (S : ∀ k, List (Γ k)) : Prop :=
  ∀ k, ∀ s ∈ S k, (⟨k, s⟩ : Σ k, Γ k) ∈ T

theorem mapS_apply (S : ∀ k, List (Γ k)) (k : K) :
    mapS eK π S (eK k) = (S k).map (fun s => π ⟨k, s⟩) := by
  unfold mapS
  rw [Equiv.symm_apply_apply]

theorem mapS_update (S : ∀ k, List (Γ k)) (k : K) (l : List (Γ k)) :
    mapS eK π (Function.update S k l) =
      Function.update (mapS eK π S) (eK k) (l.map (fun s => π ⟨k, s⟩)) := by
  funext k'
  obtain ⟨j, rfl⟩ := eK.surjective k'
  rw [mapS_apply]
  by_cases h : j = k
  · subst h
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne (eK.injective.ne h), mapS_apply]

theorem mapS_empty : mapS eK π (fun _ => ([] : List (Γ _))) = fun _ => [] := rfl

variable {π ι} (T : Set (Σ k, Γ k))

theorem good_update {S : ∀ k, List (Γ k)} (hS : Good T S) (k : K) (l : List (Γ k))
    (hl : ∀ s ∈ l, (⟨k, s⟩ : Σ k, Γ k) ∈ T) : Good T (Function.update S k l) := by
  intro j s hs
  by_cases h : j = k
  · subst h; rw [Function.update_self] at hs; exact hl s hs
  · rw [Function.update_of_ne h] at hs; exact hS j s hs

theorem head_bind (hι : ∀ k s, (⟨k, s⟩ : Σ k, Γ k) ∈ T → ι k (π ⟨k, s⟩) = some s)
    {S : ∀ k, List (Γ k)} (hS : Good T S) (k : K) :
    ((mapS eK π S (eK k)).head?).bind (ι k) = (S k).head? := by
  rw [mapS_apply]
  have hk := hS k
  cases h : S k with
  | nil => rfl
  | cons s r =>
    rw [h] at hk
    simp only [List.map_cons, List.head?_cons, Option.bind_some]
    exact hι k s (hk s (by simp))

theorem stepAux_tr (hι : ∀ k s, (⟨k, s⟩ : Σ k, Γ k) ∈ T → ι k (π ⟨k, s⟩) = some s)
    (q : TM2.Stmt Γ Λ σ) (hq : pushSet q ⊆ T) (v : σ) (S : ∀ k, List (Γ k)) (hS : Good T S) :
    TM2.stepAux (tr eK eΛ eσ π ι q) (eσ v) (mapS eK π S) = mapC eK eΛ eσ π (TM2.stepAux q v S) ∧
      Good T (TM2.stepAux q v S).stk := by
  induction q generalizing v S with
  | push k f q ih =>
    have hq' : pushSet q ⊆ T := fun x hx => hq (Or.inr hx)
    have hf : (⟨k, f v⟩ : Σ k, Γ k) ∈ T := hq (Or.inl ⟨v, rfl⟩)
    have hS' : Good T (Function.update S k (f v :: S k)) := by
      refine good_update T hS k _ (fun s hs => ?_)
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hf
      · exact hS k s hs
    have e : Function.update (mapS eK π S) (eK k) (π ⟨k, f (eσ.symm (eσ v))⟩ :: mapS eK π S (eK k))
        = mapS eK π (Function.update S k (f v :: S k)) := by
      rw [mapS_update, mapS_apply, Equiv.symm_apply_apply, List.map_cons]
    simp only [tr, TM2.stepAux]
    rw [e]
    exact ih hq' v _ hS'
  | peek k f q ih =>
    simp only [tr, TM2.stepAux]
    rw [Equiv.symm_apply_apply, head_bind eK T hι hS k]
    exact ih hq _ S hS
  | pop k f q ih =>
    have hS' : Good T (Function.update S k (S k).tail) :=
      good_update T hS k _ (fun s hs => hS k s (List.mem_of_mem_tail hs))
    have e : Function.update (mapS eK π S) (eK k) (mapS eK π S (eK k)).tail
        = mapS eK π (Function.update S k (S k).tail) := by
      rw [mapS_update, mapS_apply, List.map_tail]
    simp only [tr, TM2.stepAux]
    rw [Equiv.symm_apply_apply, head_bind eK T hι hS k, e]
    exact ih hq _ _ hS'
  | load a q ih =>
    simp only [tr, TM2.stepAux]
    rw [Equiv.symm_apply_apply]
    exact ih hq _ S hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr, TM2.stepAux]
    rw [Equiv.symm_apply_apply]
    cases f v
    · exact ih₂ (fun x hx => hq (Or.inr hx)) v S hS
    · exact ih₁ (fun x hx => hq (Or.inl hx)) v S hS
  | goto f =>
    simp only [tr, TM2.stepAux, Equiv.symm_apply_apply]
    exact ⟨rfl, hS⟩
  | halt =>
    simp only [tr, TM2.stepAux]
    exact ⟨rfl, hS⟩

theorem mapC_inj (hι : ∀ k s, (⟨k, s⟩ : Σ k, Γ k) ∈ T → ι k (π ⟨k, s⟩) = some s)
    (heΛ : Function.Injective eΛ) {c c' : TM2.Cfg Γ Λ σ} (hc : Good T c.stk)
    (hc' : Good T c'.stk) (h : mapC eK eΛ eσ π c = mapC eK eΛ eσ π c') : c = c' := by
  obtain ⟨l, v, S⟩ := c
  obtain ⟨l', v', S'⟩ := c'
  simp only [mapC, TM2.Cfg.mk.injEq] at h
  obtain ⟨hl, hv, hS⟩ := h
  have hl' : l = l' := Option.map_injective heΛ hl
  have hv' : v = v' := eσ.injective hv
  subst hl' hv'
  have hS' : S = S' := by
    funext k
    have e := congrFun hS (eK k)
    rw [mapS_apply, mapS_apply] at e
    have e2 := congrArg (List.map (ι k)) e
    rw [List.map_map, List.map_map] at e2
    have r1 : (S k).map (ι k ∘ fun s => π ⟨k, s⟩) = (S k).map some :=
      List.map_congr_left (fun s hs => hι k s (hc k s hs))
    have r2 : (S' k).map (ι k ∘ fun s => π ⟨k, s⟩) = (S' k).map some :=
      List.map_congr_left (fun s hs => hι k s (hc' k s hs))
    rw [r1, r2] at e2
    exact List.map_injective_iff.mpr (Option.some_injective _) e2
  rw [hS']

end tr

end PEqualNP.Outside.L_clb_451_aux.Enum

/-!
# One step of a stack machine only looks at the tops of the stacks

Helper module (proofs only, no statement may use it).

* `pops q`: the largest number of pops and peeks along one run of the statement `q`.
* `stepAux_split`: running `q` on stacks `P k ++ R k` is running it on `P` and putting `R` back
  underneath, as long as each `P k` holds at least `pops q` symbols or `R k` is empty.
* `good_stepAux`: a statement that only pushes symbols of `T` keeps every stack inside `T`.
* `stepT`: the step function made total (a halted configuration stays put), and
  `iterate_stepT`: a run that halts within `s` steps is reached by `stepT^[m]` for every
  `m ≥ s`.
-/

open Turing

namespace PEqualNP.Outside.L_clb_451_aux.Tableau

section stmt

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The largest number of pops and peeks one run of a statement can make. -/
def pops : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pops q
  | .peek _ _ q => pops q + 1
  | .pop _ _ q => pops q + 1
  | .load _ q => pops q
  | .branch _ q₁ q₂ => max (pops q₁) (pops q₂)
  | .goto _ => 0
  | .halt => 0

theorem update_append (P R : ∀ k, List (Γ k)) (k : K) (l : List (Γ k)) :
    Function.update (fun k => P k ++ R k) k (l ++ R k) =
      fun k' => Function.update P k l k' ++ R k' := by
  funext k'
  by_cases h : k' = k
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem head_append_of (P R : List α) (h : 1 ≤ P.length ∨ R = []) :
    (P ++ R).head? = P.head? := by
  rcases h with h | h
  · cases P with
    | nil => simp at h
    | cons a P => rfl
  · subst h; simp

theorem tail_append_of (P R : List α) (h : 1 ≤ P.length ∨ R = []) :
    (P ++ R).tail = P.tail ++ R := by
  rcases h with h | h
  · cases P with
    | nil => simp at h
    | cons a P => rfl
  · subst h; simp

theorem stepAux_split (q : TM2.Stmt Γ Λ σ) : ∀ (v : σ) (P R : ∀ k, List (Γ k)),
    (∀ k, pops q ≤ (P k).length ∨ R k = []) →
    TM2.stepAux q v (fun k => P k ++ R k) =
      ⟨(TM2.stepAux q v P).l, (TM2.stepAux q v P).var,
        fun k => (TM2.stepAux q v P).stk k ++ R k⟩ := by
  induction q with
  | push k f q ih =>
    intro v P R h
    simp only [TM2.stepAux]
    have e : Function.update (fun k => P k ++ R k) k (f v :: (P k ++ R k)) =
        fun k' => Function.update P k (f v :: P k) k' ++ R k' := by
      rw [← update_append]; rfl
    rw [e]
    apply ih
    intro k'
    rcases h k' with h | h
    · left
      by_cases hk : k' = k
      · subst hk; simp only [Function.update_self, List.length_cons]; simp only [pops] at h; omega
      · rw [Function.update_of_ne hk]; exact h
    · right; exact h
  | peek k f q ih =>
    intro v P R h
    simp only [TM2.stepAux]
    have e : (P k ++ R k).head? = (P k).head? := by
      apply head_append_of
      rcases h k with h | h
      · left; simp only [pops] at h; omega
      · right; exact h
    rw [e]
    apply ih
    intro k'
    rcases h k' with h | h
    · left; simp only [pops] at h; omega
    · right; exact h
  | pop k f q ih =>
    intro v P R h
    simp only [TM2.stepAux]
    have h1 : 1 ≤ (P k).length ∨ R k = [] := by
      rcases h k with h | h
      · left; simp only [pops] at h; omega
      · right; exact h
    rw [head_append_of _ _ h1, tail_append_of _ _ h1, update_append]
    apply ih
    intro k'
    rcases h k' with h | h
    · left
      by_cases hk : k' = k
      · subst hk; simp only [Function.update_self, List.length_tail]; simp only [pops] at h
        omega
      · rw [Function.update_of_ne hk]; simp only [pops] at h; omega
    · right; exact h
  | load a q ih =>
    intro v P R h
    simp only [TM2.stepAux]
    exact ih _ P R (fun k => by simpa [pops] using h k)
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v P R h
    simp only [TM2.stepAux]
    cases f v
    · exact ih₂ v P R (fun k => by
        rcases h k with h | h
        · left; simp only [pops] at h; omega
        · right; exact h)
    · exact ih₁ v P R (fun k => by
        rcases h k with h | h
        · left; simp only [pops] at h; omega
        · right; exact h)
  | goto f => intro v P R h; rfl
  | halt => intro v P R h; rfl

/-- Running a statement on the stacks is running it on the top `d` symbols of each stack,
for `d` at least `pops q`. -/
theorem stepAux_take (q : TM2.Stmt Γ Λ σ) (d : ℕ) (hd : pops q ≤ d) (v : σ)
    (S : ∀ k, List (Γ k)) :
    TM2.stepAux q v S =
      ⟨(TM2.stepAux q v (fun k => (S k).take d)).l,
        (TM2.stepAux q v (fun k => (S k).take d)).var,
        fun k => (TM2.stepAux q v (fun k => (S k).take d)).stk k ++ (S k).drop d⟩ := by
  have e : S = fun k => (S k).take d ++ (S k).drop d := by
    funext k; simp
  conv_lhs => rw [e]
  apply stepAux_split
  intro k
  by_cases h : d ≤ (S k).length
  · left; rw [List.length_take]; omega
  · right; rw [List.drop_eq_nil_iff]; omega

open PEqualNP.Outside.L_clb_451_aux.Enum in
theorem good_stepAux (T : Set (Σ k, Γ k)) (q : TM2.Stmt Γ Λ σ) (hq : pushSet q ⊆ T) :
    ∀ (v : σ) (S : ∀ k, List (Γ k)), Good T S → Good T (TM2.stepAux q v S).stk := by
  induction q with
  | push k f q ih =>
    intro v S hS
    simp only [TM2.stepAux]
    apply ih (fun x hx => hq (Or.inr hx))
    intro k' s hs
    by_cases hk : k' = k
    · subst hk
      rw [Function.update_self] at hs
      rcases List.mem_cons.1 hs with hs | hs
      · subst hs; exact hq (Or.inl ⟨v, rfl⟩)
      · exact hS k' s hs
    · rw [Function.update_of_ne hk] at hs; exact hS k' s hs
  | peek k f q ih => intro v S hS; exact ih hq _ S hS
  | pop k f q ih =>
    intro v S hS
    simp only [TM2.stepAux]
    apply ih hq
    intro k' s hs
    by_cases hk : k' = k
    · subst hk
      rw [Function.update_self] at hs
      exact hS k' s (List.mem_of_mem_tail hs)
    · rw [Function.update_of_ne hk] at hs; exact hS k' s hs
  | load a q ih => intro v S hS; exact ih hq _ S hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S hS
    simp only [TM2.stepAux]
    cases f v
    · exact ih₂ (fun x hx => hq (Or.inr hx)) v S hS
    · exact ih₁ (fun x hx => hq (Or.inl hx)) v S hS
  | goto f => intro v S hS; exact hS
  | halt => intro v S hS; exact hS

end stmt

section run

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The step function made total: a halted configuration stays put. -/
def stepT (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ Λ σ :=
  match c.l with
  | none => c
  | some l => TM2.stepAux (M l) c.var c.stk

theorem stepT_of_step (M : Λ → TM2.Stmt Γ Λ σ) (c c' : TM2.Cfg Γ Λ σ)
    (h : TM2.step M c = some c') : stepT M c = c' := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l => simpa [TM2.step, stepT] using h

theorem stepT_none (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) (h : c.l = none) :
    stepT M c = c := by
  simp [stepT, h]

theorem iterate_stepT (M : Λ → TM2.Stmt Γ Λ σ) :
    ∀ (s : ℕ) (a b : TM2.Cfg Γ Λ σ), (flip bind (TM2.step M))^[s] (some a) = some b →
      b.l = none → ∀ m, s ≤ m → (stepT M)^[m] a = b := by
  intro s
  induction s with
  | zero =>
    intro a b hab hb m _
    have : a = b := Option.some.inj hab
    subst this
    exact Function.iterate_fixed (stepT_none M a hb) m
  | succ s ih =>
    intro a b hab hb m hm
    rw [Function.iterate_succ_apply] at hab
    cases hfa : TM2.step M a with
    | none =>
      have e : flip bind (TM2.step M) (some a) = none := hfa
      rw [e, PEqualNP.Outside.L_clb_451_aux.Machines.iterate_none] at hab
      exact absurd hab (by simp)
    | some c =>
      have e : flip bind (TM2.step M) (some a) = some c := hfa
      rw [e] at hab
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Function.iterate_succ_apply, stepT_of_step M a c hfa]
      exact ih c b hab hb m' (by omega)

/-- Every configuration of a total run: also the configurations of the real run. -/
theorem iterate_stepT_mem (M : Λ → TM2.Stmt Γ Λ σ) :
    ∀ (j : ℕ) (a : TM2.Cfg Γ Λ σ), ∃ s ≤ j,
      (flip bind (TM2.step M))^[s] (some a) = some ((stepT M)^[j] a) := by
  intro j
  induction j with
  | zero => intro a; exact ⟨0, le_rfl, rfl⟩
  | succ j ih =>
    intro a
    cases hfa : TM2.step M a with
    | none =>
      have hl : a.l = none := by
        obtain ⟨l, v, S⟩ := a
        cases l with
        | none => rfl
        | some l => simp [TM2.step] at hfa
      refine ⟨0, Nat.zero_le _, ?_⟩
      rw [Function.iterate_fixed (stepT_none M a hl)]; rfl
    | some c =>
      obtain ⟨s, hs, h⟩ := ih c
      refine ⟨s + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, stepT_of_step M a c hfa]
      have e : flip bind (TM2.step M) (some a) = some c := hfa
      rw [e]; exact h

end run

end PEqualNP.Outside.L_clb_451_aux.Tableau

/-!
# Configurations of a stack machine as bit vectors

Helper module (proofs only, no statement may use it).

A configuration whose symbols lie in a finite set `T` and whose stacks hold at most `H` symbols
is written as bits (`enc`): one bit per label and per internal state (one-hot), and for each
stack and each of `H` cells (counted from the bottom) one bit per symbol of `T`, plus a bit
saying whether the cell is below the height. `wenc` writes the label, the state and the top `d`
symbols of each stack (the window). `locenc` adds, for one cell, its old content and the height
of its stack relative to the cell, clamped. The new value of each bit after a step is
determined by the window (label and state bits) or by the local bits (cell bits).
-/

open Turing

namespace PEqualNP.Outside.L_clb_451_aux.Tableau

open PEqualNP.Outside.L_clb_451_aux.Enum
open Classical


section enc

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- Bit `g` of the content `o` of a cell of stack `k`. -/
noncomputable def symBit {T : Set (Σ k, Γ k)} (k : K) (o : Option (Γ k)) (g : T) : Bool :=
  decide (o.map (Sigma.mk k) = some g.1)

theorem symBit_inj {T : Set (Σ k, Γ k)} (k : K) (o o' : Option (Γ k))
    (ho : ∀ s, o = some s → (⟨k, s⟩ : Σ k, Γ k) ∈ T)
    (ho' : ∀ s, o' = some s → (⟨k, s⟩ : Σ k, Γ k) ∈ T)
    (h : ∀ g : T, symBit k o g = symBit k o' g) : o = o' := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some s' =>
      have := h ⟨⟨k, s'⟩, ho' s' rfl⟩
      simp [symBit] at this
  | some s =>
    have := h ⟨⟨k, s⟩, ho s rfl⟩
    simp only [symBit, Option.map_some, decide_true] at this
    cases o' with
    | none => simp at this
    | some s' =>
      simp only [Option.map_some, Option.some.injEq] at this
      have := (Sigma.mk.inj (decide_eq_true_iff.1 this.symm)).2
      rw [eq_of_heq this]

/-- The configuration bits. -/
abbrev Idx (Λ σ : Type) (T : Set (Σ k, Γ k)) (H : ℕ) : Type :=
  Option Λ ⊕ σ ⊕ (K × Fin H × T) ⊕ (K × Fin H)

/-- The window bits. -/
abbrev Wix (Λ σ : Type) (T : Set (Σ k, Γ k)) (d : ℕ) : Type :=
  Option Λ ⊕ σ ⊕ (K × Fin d × T)

variable (T : Set (Σ k, Γ k)) (H d : ℕ)

/-- The bits of a configuration. -/
noncomputable def enc (c : TM2.Cfg Γ Λ σ) : Idx Λ σ T H → Bool
  | .inl l => decide (c.l = l)
  | .inr (.inl s) => decide (c.var = s)
  | .inr (.inr (.inl (k, i, g))) => symBit k ((c.stk k).reverse[i.1]?) g
  | .inr (.inr (.inr (k, i))) => decide (i.1 < (c.stk k).length)

/-- The window bits of a configuration. -/
noncomputable def wenc (c : TM2.Cfg Γ Λ σ) : Wix Λ σ T d → Bool
  | .inl l => decide (c.l = l)
  | .inr (.inl s) => decide (c.var = s)
  | .inr (.inr (k, r, g)) => symBit k ((c.stk k)[r.1]?) g

theorem good_getElem? {S : ∀ k, List (Γ k)} (hS : Good T S) (k : K) (l : List (Γ k))
    (hl : ∀ s ∈ l, s ∈ S k) (j : ℕ) : ∀ s, l[j]? = some s → (⟨k, s⟩ : Σ k, Γ k) ∈ T := by
  intro s hs
  exact hS k s (hl s (List.mem_of_getElem? hs))

theorem window_det (c c' : TM2.Cfg Γ Λ σ) (hc : Good T c.stk) (hc' : Good T c'.stk)
    (h : wenc T d c = wenc T d c') :
    c.l = c'.l ∧ c.var = c'.var ∧ ∀ k, (c.stk k).take d = (c'.stk k).take d := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun h (.inl c.l)
    simp only [wenc, decide_true] at this
    exact (decide_eq_true_iff.1 this.symm).symm
  · have := congrFun h (.inr (.inl c.var))
    simp only [wenc, decide_true] at this
    exact (decide_eq_true_iff.1 this.symm).symm
  · intro k
    apply List.ext_getElem?
    intro r
    rw [List.getElem?_take, List.getElem?_take]
    split_ifs with hr
    · apply symBit_inj (T := T) k
      · exact good_getElem? T hc k _ (fun s hs => hs) r
      · exact good_getElem? T hc' k _ (fun s hs => hs) r
      · intro g
        exact congrFun h (.inr (.inr (k, ⟨r, hr⟩, g)))
    · rfl

/-! ## One step -/

variable (M : Λ → TM2.Stmt Γ Λ σ)

/-- The new top part of stack `k` after one step from a configuration at label `l`. -/
def newTop (l : Λ) (c : TM2.Cfg Γ Λ σ) (k : K) : List (Γ k) :=
  (TM2.stepAux (M l) c.var (fun k => (c.stk k).take d)).stk k

theorem stepT_some (hd : ∀ l, pops (M l) ≤ d) (c : TM2.Cfg Γ Λ σ) (l : Λ) (hl : c.l = some l) :
    stepT M c = ⟨(TM2.stepAux (M l) c.var (fun k => (c.stk k).take d)).l,
      (TM2.stepAux (M l) c.var (fun k => (c.stk k).take d)).var,
      fun k => newTop d M l c k ++ (c.stk k).drop d⟩ := by
  simp only [stepT, hl]
  exact stepAux_take (M l) d (hd l) c.var c.stk

theorem newTop_length (p : ℕ) (hp : ∀ l, PEqualNP.Outside.L_clb_451_aux.Machines.pushes (M l) ≤ p)
    (l : Λ) (c : TM2.Cfg Γ Λ σ) (k : K) :
    (newTop d M l c k).length ≤ min (c.stk k).length d + p := by
  have h1 := PEqualNP.Outside.L_clb_451_aux.Machines.stepAux_length (M l) c.var
    (fun k => (c.stk k).take d) k
  have h2 := hp l
  simp only [List.length_take] at h1
  unfold newTop
  omega

theorem stepT_det_l (hd : ∀ l, pops (M l) ≤ d) (c c' : TM2.Cfg Γ Λ σ) (hc : Good T c.stk)
    (hc' : Good T c'.stk) (h : wenc T d c = wenc T d c') :
    (stepT M c).l = (stepT M c').l ∧ (stepT M c).var = (stepT M c').var := by
  obtain ⟨h1, h2, h3⟩ := window_det T d c c' hc hc' h
  cases hl : c.l with
  | none =>
    have hl' : c'.l = none := by rw [← h1, hl]
    rw [stepT_none M c hl, stepT_none M c' hl']
    exact ⟨by rw [hl, hl'], h2⟩
  | some l =>
    have hl' : c'.l = some l := by rw [← h1, hl]
    rw [stepT_some d M hd c l hl, stepT_some d M hd c' l hl']
    have e : (fun k => (c.stk k).take d) = (fun k => (c'.stk k).take d) := funext h3
    simp only [e, h2]
    exact ⟨trivial, trivial⟩

/-- The new content of cell `i` given the new top `r`, the height `h` and the old content
`o`. -/
def newCell {α : Type} (r : List α) (h : ℕ) (o : Option α) (i : ℕ) : Option α :=
  if i < h - d then o else r.reverse[i - (h - d)]?

theorem newCell_true {α : Type} (r S : List α) (i : ℕ) :
    (r ++ S.drop d).reverse[i]? = newCell d r S.length S.reverse[i]? i := by
  unfold newCell
  rw [List.reverse_append, List.getElem?_append, List.length_reverse, List.length_drop]
  split_ifs with h
  · have e : S.reverse = (S.drop d).reverse ++ (S.take d).reverse := by
      rw [← List.reverse_append, List.take_append_drop]
    rw [e, List.getElem?_append_left (by rw [List.length_reverse, List.length_drop]; exact h)]
  · rfl

variable (p : ℕ)

/-- The local radius. -/
def rad : ℕ := d + p + 1

/-- The clamped height `h` of a stack seen from cell `i`. -/
def clampH (h i : ℕ) : ℕ := min (2 * rad d p) (h + rad d p - i) + i - rad d p

theorem newCell_clamp {α : Type} (r : List α) (h : ℕ) (o : Option α) (i : ℕ)
    (hr : r.length ≤ d + p) : newCell d r h o i = newCell d r (clampH d p h i) o i := by
  unfold newCell clampH rad
  rcases Nat.lt_or_ge h (i + (d + p + 1)) with h1 | h1
  · rcases Nat.lt_or_ge i (h + (d + p + 1)) with h2 | h2
    · have e : min (2 * (d + p + 1)) (h + (d + p + 1) - i) + i - (d + p + 1) = h := by omega
      rw [e]
    · have e : min (2 * (d + p + 1)) (h + (d + p + 1) - i) + i - (d + p + 1) =
          i - (d + p + 1) := by omega
      rw [e, if_neg (show ¬ _ by omega), if_neg (show ¬ _ by omega), List.getElem?_eq_none, List.getElem?_eq_none]
      · rw [List.length_reverse]; omega
      · rw [List.length_reverse]; omega
  · have e : min (2 * (d + p + 1)) (h + (d + p + 1) - i) + i - (d + p + 1) =
        i + (d + p + 1) := by omega
    rw [e, if_pos (by omega), if_pos (by omega)]

theorem newMark_clamp (rl h i : ℕ) (hr : rl ≤ d + p) :
    i < rl + (h - d) ↔ i < rl + (clampH d p h i - d) := by
  unfold clampH rad; omega

theorem oldMark_clamp (h i : ℕ) : i < h ↔ rad d p < min (2 * rad d p) (h + rad d p - i) := by
  unfold rad; omega

/-- The local bits of cell `i` of stack `k`: the window, the height of the stack seen from the
cell (in unary, clamped) and the old content of the cell. -/
noncomputable def locenc (c : TM2.Cfg Γ Λ σ) (k : K) (i : ℕ) :
    Wix Λ σ T d ⊕ Fin (2 * rad d p) ⊕ T → Bool
  | .inl w => wenc T d c w
  | .inr (.inl δ) => decide (δ.1 + i < (c.stk k).length + rad d p)
  | .inr (.inr g) => symBit k ((c.stk k).reverse[i]?) g

theorem cnt_det (R h h' i : ℕ)
    (H : ∀ δ : Fin (2 * R), decide (δ.1 + i < h + R) = decide (δ.1 + i < h' + R)) :
    min (2 * R) (h + R - i) = min (2 * R) (h' + R - i) := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hb : min (2 * R) (h + R - i) < 2 * R := by omega
    have := H ⟨_, hb⟩
    simp only [decide_eq_decide] at this
    omega
  · have hb : min (2 * R) (h' + R - i) < 2 * R := by omega
    have := H ⟨_, hb⟩
    simp only [decide_eq_decide] at this
    omega

theorem locenc_det (hd : ∀ l, pops (M l) ≤ d)
    (hp : ∀ l, PEqualNP.Outside.L_clb_451_aux.Machines.pushes (M l) ≤ p) (c c' : TM2.Cfg Γ Λ σ) (k : K) (i : ℕ)
    (hc : Good T c.stk) (hc' : Good T c'.stk) (h : locenc T d p c k i = locenc T d p c' k i) :
    ((stepT M c).stk k).reverse[i]? = ((stepT M c').stk k).reverse[i]? ∧
      (i < ((stepT M c).stk k).length ↔ i < ((stepT M c').stk k).length) := by
  have hw : wenc T d c = wenc T d c' := funext fun w => congrFun h (.inl w)
  obtain ⟨h1, h2, h3⟩ := window_det T d c c' hc hc' hw
  have ho : (c.stk k).reverse[i]? = (c'.stk k).reverse[i]? := by
    apply symBit_inj (T := T) k
    · exact good_getElem? T hc k _ (fun s hs => List.mem_reverse.1 hs) i
    · exact good_getElem? T hc' k _ (fun s hs => List.mem_reverse.1 hs) i
    · intro g; exact congrFun h (.inr (.inr g))
  have hn := cnt_det (rad d p) (c.stk k).length (c'.stk k).length i
    (fun δ => congrFun h (.inr (.inl δ)))
  have hcl : clampH d p (c.stk k).length i = clampH d p (c'.stk k).length i := by
    unfold clampH; rw [hn]
  cases hl : c.l with
  | none =>
    have hl' : c'.l = none := by rw [← h1, hl]
    rw [stepT_none M c hl, stepT_none M c' hl']
    refine ⟨ho, ?_⟩
    rw [oldMark_clamp d p (c.stk k).length i, oldMark_clamp d p (c'.stk k).length i, hn]
  | some l =>
    have hl' : c'.l = some l := by rw [← h1, hl]
    rw [stepT_some d M hd c l hl, stepT_some d M hd c' l hl']
    have hr : newTop d M l c k = newTop d M l c' k := by
      unfold newTop
      have e : (fun k => (c.stk k).take d) = (fun k => (c'.stk k).take d) := funext h3
      rw [e, h2]
    have hlen := newTop_length d M p hp l c k
    have hlen' : (newTop d M l c k).length ≤ d + p := by omega
    simp only
    refine ⟨?_, ?_⟩
    · rw [newCell_true, newCell_true, newCell_clamp d p _ _ _ _ hlen', ho, hcl, hr,
        ← newCell_clamp d p _ _ _ _ (hr ▸ hlen')]
    · rw [List.length_append, List.length_append, List.length_drop, List.length_drop,
        newMark_clamp d p _ _ _ hlen', hcl, hr, ← newMark_clamp d p _ _ _ (hr ▸ hlen')]

end enc

end PEqualNP.Outside.L_clb_451_aux.Tableau

/-!
# One step of a stack machine as a layered circuit

Helper module (proofs only, no statement may use it).

* Layer A (`eA`) computes the window bits from the configuration bits: the top symbols of each
  stack, picked out with the height bits, `O(H)` gates per window bit.
* Layer B (`exists_eB`) computes each new configuration bit from the window and the local bits
  of its cell, with a constant number of gates per bit.
* `sim_step`: the composite is a `Sim` of size linear in `H` computing `stepT` on the bits of
  every configuration with symbols in `T` and stacks of height at most `H`.
* `sim_init`: the bits of the initial configuration from the input bits.
-/

open Turing

namespace PEqualNP.Outside.L_clb_451_aux.Tableau

open PEqualNP.Outside.L_clb_451_aux.Enum
open Classical


/-- A disjunction of a list of formulas. -/
def orL {α : Type} : List (Ex α) → Ex α
  | [] => .const false
  | e :: l => .or e (orL l)

theorem eval_orL {α : Type} (ρ : α → Bool) (l : List (Ex α)) :
    Ex.eval ρ (orL l) = l.any (Ex.eval ρ) := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [orL, Ex.eval, ih]

theorem size_orL {α : Type} (l : List (Ex α)) :
    Ex.size (orL l) = (l.map Ex.size).sum + l.length + 1 := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [orL, Ex.size, ih]; omega

section step

variable {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ σ : Type} [Fintype Λ]
  [Fintype σ] (T : Set (Σ k, Γ k)) [Fintype T] (H d p : ℕ)

/-- Every stack holds at most `H` symbols. -/
def Bounded (c : TM2.Cfg Γ Λ σ) : Prop := ∀ k, (c.stk k).length ≤ H

/-- The height bit at position `m` of stack `k` (false beyond `H`). -/
def Ubit (k : K) (m : ℕ) : Ex (Idx Λ σ T H) :=
  if h : m < H then .var (.inr (.inr (.inr (k, ⟨m, h⟩)))) else .const false

theorem eval_Ubit (c : TM2.Cfg Γ Λ σ) (hc : Bounded H c) (k : K) (m : ℕ) :
    Ex.eval (enc T H c) (Ubit (Λ := Λ) (σ := σ) T H k m) = decide (m < (c.stk k).length) := by
  unfold Ubit
  split_ifs with h
  · rfl
  · have := hc k
    simp only [Ex.eval]
    symm; rw [decide_eq_false_iff_not]; omega

theorem size_Ubit (k : K) (m : ℕ) : Ex.size (Ubit (Λ := Λ) (σ := σ) T H k m) = 1 := by
  unfold Ubit; split_ifs <;> rfl

/-- Layer A: the configuration bits are kept, the window bits are computed. -/
noncomputable def eA : Idx Λ σ T H ⊕ Wix Λ σ T d → Ex (Idx Λ σ T H)
  | .inl j => .var j
  | .inr (.inl l) => .var (.inl l)
  | .inr (.inr (.inl s)) => .var (.inr (.inl s))
  | .inr (.inr (.inr (k, r, g))) =>
    orL ((List.finRange H).map fun i =>
      .and (.and (Ubit T H k (i.1 + r.1)) (.not (Ubit T H k (i.1 + r.1 + 1))))
        (.var (.inr (.inr (.inl (k, i, g))))))

theorem size_eA (b : Idx Λ σ T H ⊕ Wix Λ σ T d) : Ex.size (eA T H d b) ≤ 7 * H + 1 := by
  rcases b with j | l | s | ⟨k, r, g⟩
  · simp [eA, Ex.size]
  · simp [eA, Ex.size]
  · simp [eA, Ex.size]
  · simp only [eA, size_orL, List.length_map, List.length_finRange, List.map_map]
    have : ∀ x ∈ List.map (Ex.size ∘ fun i : Fin H =>
        Ex.and (Ex.and (Ubit (Λ := Λ) (σ := σ) T H k (i.1 + r.1))
          (Ex.not (Ubit T H k (i.1 + r.1 + 1))))
          (Ex.var (Sum.inr (Sum.inr (Sum.inl (k, i, g)))))) (List.finRange H), x = 6 := by
      intro x hx
      simp only [List.mem_map, Function.comp] at hx
      obtain ⟨i, _, rfl⟩ := hx
      simp [Ex.size, size_Ubit]
    rw [List.sum_eq_card_nsmul _ 6 this]
    simp; omega

theorem eval_eA (c : TM2.Cfg Γ Λ σ) (hc : Bounded H c) (b : Idx Λ σ T H ⊕ Wix Λ σ T d) :
    Ex.eval (enc T H c) (eA T H d b) = Sum.elim (enc T H c) (wenc T d c) b := by
  rcases b with j | l | s | ⟨k, r, g⟩
  · rfl
  · rfl
  · rfl
  · simp only [eA, eval_orL, Sum.elim_inr, wenc]
    rw [Bool.eq_iff_iff, List.any_map, List.any_eq_true]
    simp only [List.mem_finRange, true_and, Function.comp, Ex.eval, eval_Ubit T H c hc,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, enc]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, h3⟩
      have hi : i.1 < (c.stk k).length := by omega
      rw [List.getElem?_reverse hi] at h3
      have e : (c.stk k).length - 1 - i.1 = r.1 := by omega
      rw [e] at h3; exact h3
    · intro h
      have hr : r.1 < (c.stk k).length := by
        by_contra hr
        rw [List.getElem?_eq_none (by omega)] at h
        simp [symBit] at h
      have hH := hc k
      refine ⟨⟨(c.stk k).length - 1 - r.1, by omega⟩, ⟨by simp; omega, by simp; omega⟩, ?_⟩
      rw [List.getElem?_reverse (by simp; omega)]
      have e : (c.stk k).length - 1 - ((c.stk k).length - 1 - r.1) = r.1 := by omega
      simp only [e]; exact h

/-- The local variables of cell `i` of stack `k`, read off the wires of layer A. -/
noncomputable def tau (k : K) (i : Fin H) :
    Wix Λ σ T d ⊕ Fin (2 * rad d p) ⊕ T → Ex (Idx Λ σ T H ⊕ Wix Λ σ T d)
  | .inl w => .var (.inr w)
  | .inr (.inl δ) =>
    if δ.1 + i.1 < rad d p then .const true
    else if h : δ.1 + i.1 - rad d p < H then .var (.inl (.inr (.inr (.inr (k, ⟨_, h⟩)))))
    else .const false
  | .inr (.inr g) => .var (.inl (.inr (.inr (.inl (k, i, g)))))

theorem size_tau (k : K) (i : Fin H) (v : Wix Λ σ T d ⊕ Fin (2 * rad d p) ⊕ T) :
    Ex.size (tau T H d p k i v) = 1 := by
  rcases v with w | δ | g
  · rfl
  · simp only [tau]; split_ifs <;> rfl
  · rfl

theorem eval_tau (c : TM2.Cfg Γ Λ σ) (hc : Bounded H c) (k : K) (i : Fin H)
    (v : Wix Λ σ T d ⊕ Fin (2 * rad d p) ⊕ T) :
    Ex.eval (Sum.elim (enc T H c) (wenc T d c)) (tau T H d p k i v) = locenc T d p c k i.1 v := by
  rcases v with w | δ | g
  · rfl
  · simp only [tau, locenc]
    have hH := hc k
    split_ifs with h1 h2
    · simp only [Ex.eval]; symm; rw [decide_eq_true_iff]; omega
    · simp only [Ex.eval, Sum.elim_inl, enc, decide_eq_decide]; omega
    · simp only [Ex.eval]; symm; rw [decide_eq_false_iff_not]; omega
  · rfl

/-- The size bound of one formula of layer B. -/
noncomputable def CB : ℕ :=
  7 * 2 ^ (Fintype.card (Wix Λ σ T d) + 2 * rad d p + Fintype.card T)

theorem exists_eB (M : Λ → TM2.Stmt Γ Λ σ) (hd : ∀ l, pops (M l) ≤ d)
    (hp : ∀ l, PEqualNP.Outside.L_clb_451_aux.Machines.pushes (M l) ≤ p) :
    ∃ eB : Idx Λ σ T H → Ex (Idx Λ σ T H ⊕ Wix Λ σ T d),
      (∀ j, Ex.size (eB j) ≤ CB (Λ := Λ) (σ := σ) T d p) ∧
      ∀ c : TM2.Cfg Γ Λ σ, Good T c.stk → Bounded H c → ∀ j,
        Ex.eval (Sum.elim (enc T H c) (wenc T d c)) (eB j) = enc T H (stepT M c) j := by
  have hW : 7 * 2 ^ Fintype.card (Wix Λ σ T d) ≤ CB (Λ := Λ) (σ := σ) T d p := by
    unfold CB
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hL : 7 * 2 ^ Fintype.card (Wix Λ σ T d ⊕ Fin (2 * rad d p) ⊕ T) ≤
      CB (Λ := Λ) (σ := σ) T d p := by
    unfold CB
    simp [Fintype.card_sum, Nat.add_assoc]
  have key : ∀ j : Idx Λ σ T H, ∃ E : Ex (Idx Λ σ T H ⊕ Wix Λ σ T d),
      Ex.size E ≤ CB (Λ := Λ) (σ := σ) T d p ∧
      ∀ c : TM2.Cfg Γ Λ σ, Good T c.stk → Bounded H c →
        Ex.eval (Sum.elim (enc T H c) (wenc T d c)) E = enc T H (stepT M c) j := by
    intro j
    rcases j with l' | s' | ⟨k, i, g⟩ | ⟨k, i⟩
    · obtain ⟨E, hs, he⟩ := exists_ex_det (wenc T d) (fun c : TM2.Cfg Γ Λ σ => Good T c.stk)
        (fun c => decide ((stepT M c).l = l'))
        (fun x y hx hy h => by rw [(stepT_det_l T d M hd x y hx hy h).1])
      refine ⟨Ex.bind (fun w => .var (.inr w)) E, ?_, fun c hc _ => ?_⟩
      · rw [Ex.size_bind _ (fun _ => rfl)]; omega
      · rw [Ex.eval_bind]; exact he c hc
    · obtain ⟨E, hs, he⟩ := exists_ex_det (wenc T d) (fun c : TM2.Cfg Γ Λ σ => Good T c.stk)
        (fun c => decide ((stepT M c).var = s'))
        (fun x y hx hy h => by rw [(stepT_det_l T d M hd x y hx hy h).2])
      refine ⟨Ex.bind (fun w => .var (.inr w)) E, ?_, fun c hc _ => ?_⟩
      · rw [Ex.size_bind _ (fun _ => rfl)]; omega
      · rw [Ex.eval_bind]; exact he c hc
    · obtain ⟨E, hs, he⟩ := exists_ex_det (fun c => locenc T d p c k i.1)
        (fun c : TM2.Cfg Γ Λ σ => Good T c.stk)
        (fun c => symBit k (((stepT M c).stk k).reverse[i.1]?) g)
        (fun x y hx hy h => by rw [(locenc_det T d M p hd hp x y k i.1 hx hy h).1])
      refine ⟨Ex.bind (tau T H d p k i) E, ?_, fun c hc hb => ?_⟩
      · rw [Ex.size_bind _ (size_tau T H d p k i)]; omega
      · rw [Ex.eval_bind]
        have e : (fun v => Ex.eval (Sum.elim (enc T H c) (wenc T d c)) (tau T H d p k i v)) =
            locenc T d p c k i.1 := funext (eval_tau T H d p c hb k i)
        rw [e]; exact he c hc
    · obtain ⟨E, hs, he⟩ := exists_ex_det (fun c => locenc T d p c k i.1)
        (fun c : TM2.Cfg Γ Λ σ => Good T c.stk)
        (fun c => decide (i.1 < ((stepT M c).stk k).length))
        (fun x y hx hy h => by
          simp only [decide_eq_decide]; exact (locenc_det T d M p hd hp x y k i.1 hx hy h).2)
      refine ⟨Ex.bind (tau T H d p k i) E, ?_, fun c hc hb => ?_⟩
      · rw [Ex.size_bind _ (size_tau T H d p k i)]; omega
      · rw [Ex.eval_bind]
        have e : (fun v => Ex.eval (Sum.elim (enc T H c) (wenc T d c)) (tau T H d p k i v)) =
            locenc T d p c k i.1 := funext (eval_tau T H d p c hb k i)
        rw [e]; exact he c hc
  choose eB h1 h2 using key
  exact ⟨eB, h1, fun c hc hb j => h2 j c hc hb⟩

theorem sim_step (M : Λ → TM2.Stmt Γ Λ σ) (hd : ∀ l, pops (M l) ≤ d)
    (hp : ∀ l, PEqualNP.Outside.L_clb_451_aux.Machines.pushes (M l) ≤ p) :
    ∃ F : (Idx Λ σ T H → Bool) → (Idx Λ σ T H → Bool),
      Sim F (Fintype.card (Idx (K := K) Λ σ T H ⊕ Wix (K := K) Λ σ T d) * (7 * H + 1) +
        Fintype.card (Idx (K := K) Λ σ T H) * CB (Λ := Λ) (σ := σ) T d p) ∧
      ∀ c : TM2.Cfg Γ Λ σ, Good T c.stk → Bounded H c → F (enc T H c) = enc T H (stepT M c) := by
  obtain ⟨eB, hs, he⟩ := exists_eB T H d p M hd hp
  have hA := sim_layer (eA (Λ := Λ) (σ := σ) T H d)
  have hB := sim_layer eB
  refine ⟨_, sim_mono (sim_comp hA hB) ?_, fun c hc hb => ?_⟩
  · apply add_le_add
    · refine (Finset.sum_le_card_nsmul _ _ _ (fun b _ => size_eA T H d b)).trans ?_
      simp
    · refine (Finset.sum_le_card_nsmul _ _ _ (fun j _ => hs j)).trans ?_
      simp
  · funext j
    have e : (fun b => Ex.eval (enc T H c) (eA T H d b)) = Sum.elim (enc T H c) (wenc T d c) :=
      funext (eval_eA T H d c hb)
    simp only [e]
    exact he c hc hb j

end step

end PEqualNP.Outside.L_clb_451_aux.Tableau

/-!
# A whole run of a stack machine as a layered circuit

Helper module (proofs only, no statement may use it).

* `sim_init`: the bits of the initial configuration on input bits `ρ`, a constant number of
  gates per bit.
* `run_bits`: for `n + p * tt ≤ H`, a `Sim` from the `n` input bits to the bits of the
  configuration after `tt` total steps, of size linear in `H` per step.
-/

open Turing

namespace PEqualNP.Outside.L_clb_451_aux.Tableau

open PEqualNP.Outside.L_clb_451_aux.Enum
open Classical


section run

variable {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ σ : Type} [Fintype Λ]
  [Fintype σ] (T : Set (Σ k, Γ k)) [Fintype T] (H d p : ℕ)
  (k₀ : K) (main : Λ) (s0 : σ) (ι : Bool → Γ k₀)

/-- The initial configuration on input bits `ρ`. -/
def initCfg {n : ℕ} (ρ : Fin n → Bool) : TM2.Cfg Γ Λ σ :=
  ⟨some main, s0, Function.update (fun _ => []) k₀ ((List.ofFn ρ).map ι)⟩

theorem init_det {n : ℕ} (ρ ρ' : Fin n → Bool) (k : K) (i : ℕ)
    (h : ∀ hi : i < n, ρ ⟨n - 1 - i, by omega⟩ = ρ' ⟨n - 1 - i, by omega⟩) :
    ((initCfg k₀ main s0 ι ρ).stk k).reverse[i]? =
      ((initCfg k₀ main s0 ι ρ').stk k).reverse[i]? := by
  by_cases hk : k = k₀
  · subst hk
    simp only [initCfg, Function.update_self]
    by_cases hi : i < n
    · rw [List.getElem?_reverse (by simpa using hi), List.getElem?_reverse (by simpa using hi)]
      simp only [List.length_map, List.length_ofFn, List.getElem?_map, List.getElem?_ofFn]
      rw [dif_pos (by omega), dif_pos (by omega)]
      simp only [Option.map_some]
      rw [h hi]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · simp [initCfg, Function.update_of_ne hk]

theorem init_len {n : ℕ} (ρ : Fin n → Bool) (k : K) :
    ((initCfg k₀ main s0 ι ρ).stk k).length = if k = k₀ then n else 0 := by
  by_cases hk : k = k₀
  · subst hk; simp [initCfg]
  · simp [initCfg, hk]

theorem sim_init (n : ℕ) :
    ∃ F : (Fin n → Bool) → (Idx Λ σ T H → Bool),
      Sim F (Fintype.card (Idx (K := K) Λ σ T H) * 14) ∧
      ∀ ρ, F ρ = enc T H (initCfg k₀ main s0 ι ρ) := by
  have key : ∀ j : Idx Λ σ T H, ∃ E : Ex (Fin n), Ex.size E ≤ 14 ∧
      ∀ ρ, Ex.eval ρ E = enc T H (initCfg k₀ main s0 ι ρ) j := by
    intro j
    rcases j with l | s | ⟨k, i, g⟩ | ⟨k, i⟩
    · exact ⟨.const (decide (some main = l)), by simp [Ex.size], fun ρ => rfl⟩
    · exact ⟨.const (decide (s0 = s)), by simp [Ex.size], fun ρ => rfl⟩
    · let v : Unit → Ex (Fin n) := fun _ =>
        if hi : i.1 < n then .var ⟨n - 1 - i.1, by omega⟩ else .const false
      have hv : ∀ u, Ex.size (v u) = 1 := by intro u; simp only [v]; split_ifs <;> rfl
      obtain ⟨E, hs, he⟩ := exists_ex_det (V := Unit)
        (fun ρ (_ : Unit) => Ex.eval ρ (v ())) (fun _ => True)
        (fun ρ => enc T H (initCfg k₀ main s0 ι ρ) (.inr (.inr (.inl (k, i, g)))))
        (fun x y _ _ hxy => by
          simp only [enc]
          rw [init_det k₀ main s0 ι x y k i.1]
          intro hi
          have := congrFun hxy ()
          simpa [v, hi, Ex.eval] using this)
      refine ⟨Ex.bind v E, ?_, fun ρ => ?_⟩
      · rw [Ex.size_bind v hv]; simp at hs; omega
      · rw [Ex.eval_bind]; exact he ρ trivial
    · refine ⟨.const (decide (i.1 < if k = k₀ then n else 0)), by simp [Ex.size], fun ρ => ?_⟩
      simp only [Ex.eval, enc, init_len]
  choose eI h1 h2 using key
  refine ⟨_, sim_mono (sim_layer eI) ?_, fun ρ => funext fun j => h2 j ρ⟩
  refine (Finset.sum_le_card_nsmul _ _ _ (fun j _ => h1 j)).trans ?_
  simp

theorem stepT_len (M : Λ → TM2.Stmt Γ Λ σ)
    (hp : ∀ l, PEqualNP.Outside.L_clb_451_aux.Machines.pushes (M l) ≤ p) (c : TM2.Cfg Γ Λ σ) (k : K) :
    ((stepT M c).stk k).length ≤ (c.stk k).length + p := by
  cases hl : c.l with
  | none => rw [stepT_none M c hl]; omega
  | some l =>
    simp only [stepT, hl]
    exact (PEqualNP.Outside.L_clb_451_aux.Machines.stepAux_length _ _ _ _).trans (by have := hp l; omega)

theorem stepT_good (M : Λ → TM2.Stmt Γ Λ σ) (hT : ∀ l, pushSet (M l) ⊆ T) (c : TM2.Cfg Γ Λ σ)
    (hc : Good T c.stk) : Good T (stepT M c).stk := by
  cases hl : c.l with
  | none => rw [stepT_none M c hl]; exact hc
  | some l =>
    simp only [stepT, hl]
    exact good_stepAux T (M l) (hT l) c.var c.stk hc

theorem run_bits (M : Λ → TM2.Stmt Γ Λ σ) (hd : ∀ l, pops (M l) ≤ d)
    (hp : ∀ l, PEqualNP.Outside.L_clb_451_aux.Machines.pushes (M l) ≤ p) (hT : ∀ l, pushSet (M l) ⊆ T)
    (hι : ∀ b, (⟨k₀, ι b⟩ : Σ k, Γ k) ∈ T) (n tt : ℕ) (hH : n + p * tt ≤ H) :
    ∃ F : (Fin n → Bool) → (Idx Λ σ T H → Bool),
      Sim F (Fintype.card (Idx (K := K) Λ σ T H) * 14 +
        tt * (Fintype.card (Idx (K := K) Λ σ T H ⊕ Wix (K := K) Λ σ T d) * (7 * H + 1) +
          Fintype.card (Idx (K := K) Λ σ T H) * CB (Λ := Λ) (σ := σ) T d p)) ∧
      ∀ ρ, F ρ = enc T H ((stepT M)^[tt] (initCfg k₀ main s0 ι ρ)) := by
  obtain ⟨FI, hI, eI⟩ := sim_init T H k₀ main s0 ι n
  obtain ⟨stepSimulation, hS, eS⟩ := sim_step T H d p M hd hp
  refine ⟨fun ρ => stepSimulation^[tt] (FI ρ), sim_comp hI (sim_iter hS tt), fun ρ => ?_⟩
  -- invariants along the run
  have hgood : ∀ j, Good T ((stepT M)^[j] (initCfg k₀ main s0 ι ρ)).stk := by
    intro j
    induction j with
    | zero =>
      intro k s hs
      by_cases hk : k = k₀
      · subst hk
        simp only [Function.iterate_zero, id, initCfg, Function.update_self, List.mem_map] at hs
        obtain ⟨b, _, rfl⟩ := hs
        exact hι b
      · simp [initCfg, Function.update_of_ne hk] at hs
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact stepT_good T M hT _ ih
  have hlen : ∀ j k, (((stepT M)^[j] (initCfg k₀ main s0 ι ρ)).stk k).length ≤ n + p * j := by
    intro j
    induction j with
    | zero =>
      intro k
      simp only [Function.iterate_zero, id, init_len]
      split_ifs <;> omega
    | succ j ih =>
      intro k
      rw [Function.iterate_succ_apply']
      have := stepT_len p M hp ((stepT M)^[j] (initCfg k₀ main s0 ι ρ)) k
      have := ih k
      rw [Nat.mul_succ]; omega
  have main' : ∀ j, j ≤ tt →
      stepSimulation^[j] (FI ρ) = enc T H ((stepT M)^[j] (initCfg k₀ main s0 ι ρ)) := by
    intro j
    induction j with
    | zero => intro _; simp [eI]
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      apply eS _ (hgood j)
      intro k
      have := hlen j k
      have : p * j ≤ p * tt := Nat.mul_le_mul_left _ (by omega)
      omega
  exact main' tt le_rfl

end run

end PEqualNP.Outside.L_clb_451_aux.Tableau

/-!
# DTIME(t) has circuits of size O((t + n + 1)^3)

Helper module (proofs only, no statement may use it).

`dtime_size`: the machine is simulated by `t n` layers of the step circuit of
`TableauStep`, on configurations of height at most `H = n + p * t n + 1`, from the bits of the
initial configuration; the answer is the bottom cell of the output stack. The symbols are
restricted to the finitely many that can ever be on a stack (`pushSet`, the input symbols and
the accepting output symbol). The size is `O(t n * H)`, below `c * (t n + n + 1) ^ 3`.
-/

open Turing

namespace PEqualNP.Outside.L_clb_451_aux.Tableau

open PEqualNP.Outside.L_clb_451_aux.Enum
open PEqualNP.CircuitLowerBounds
open Classical


theorem arith (A W0 CB P X Y tt : ℕ) (hY : Y ≤ P * X) (ht : tt ≤ X) (hX : 1 ≤ X) :
    14 * A * Y + tt * ((A * Y + W0) * (7 * Y) + A * Y * CB) ≤
      (14 * A * P + (A * P + W0) * 7 * P + A * P * CB) * X ^ 3 := by
  have hX2 : X ≤ X ^ 3 := by nlinarith [pow_le_pow_right₀ hX (show 1 ≤ 3 by norm_num), pow_one X]
  have h1 : 14 * A * Y + tt * ((A * Y + W0) * (7 * Y) + A * Y * CB) ≤
      14 * A * (P * X) + X * ((A * (P * X) + W0 * X) * (7 * (P * X)) + A * (P * X) * (CB * X)) := by
    have : W0 ≤ W0 * X := Nat.le_mul_of_pos_right _ hX
    have : CB ≤ CB * X := Nat.le_mul_of_pos_right _ hX
    gcongr
  refine h1.trans ?_
  have e : 14 * A * (P * X) + X * ((A * (P * X) + W0 * X) * (7 * (P * X)) + A * (P * X) * (CB * X))
      = 14 * A * P * X + ((A * P + W0) * 7 * P + A * P * CB) * X ^ 3 := by ring
  rw [e]
  have e2 : (14 * A * P + (A * P + W0) * 7 * P + A * P * CB) * X ^ 3 =
      14 * A * P * X ^ 3 + ((A * P + W0) * 7 * P + A * P * CB) * X ^ 3 := by ring
  rw [e2]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hX2) _

theorem dtime_size (t : ℕ → ℕ) (L : Language Bool) (hL : L ∈ PEqualNP.Library.DTIME t) :
    ∃ c : ℕ, L ∈ SIZE (fun n : ℕ => c * (t n + n + 1) ^ 3) := by
  obtain ⟨f, hf, cm, hcm⟩ := hL
  let tm := cm.tm
  letI : Fintype tm.K := tm.kFin
  letI : Fintype tm.Λ := tm.ΛFin
  letI : Fintype tm.σ := tm.σFin
  let ι : Bool → tm.Γ tm.k₀ := cm.inputAlphabet.invFun
  let ι' : Bool → tm.Γ tm.k₁ := cm.outputAlphabet.invFun
  let T : Set (Σ k, tm.Γ k) := ((⋃ l, pushSet (tm.m l)) ∪
    Set.range (fun b => (⟨tm.k₀, ι b⟩ : Σ k, tm.Γ k))) ∪ {⟨tm.k₁, ι' true⟩}
  have hTfin : T.Finite :=
    ((Set.finite_iUnion fun l => pushSet_finite (tm.m l)).union (Set.finite_range _)).union
      (Set.finite_singleton _)
  letI : Fintype T := hTfin.fintype
  have hT : ∀ l, pushSet (tm.m l) ⊆ T := fun l x hx =>
    Or.inl (Or.inl (Set.mem_iUnion.2 ⟨l, hx⟩))
  have hι : ∀ b, (⟨tm.k₀, ι b⟩ : Σ k, tm.Γ k) ∈ T := fun b => Or.inl (Or.inr ⟨b, rfl⟩)
  have hgT : (⟨tm.k₁, ι' true⟩ : Σ k, tm.Γ k) ∈ T := Or.inr rfl
  let d : ℕ := Finset.univ.sup fun l => pops (tm.m l)
  let p : ℕ := PEqualNP.Outside.L_clb_451_aux.Machines.maxPush tm
  have hd : ∀ l, pops (tm.m l) ≤ d := fun l =>
    Finset.le_sup (f := fun l => pops (tm.m l)) (Finset.mem_univ l)
  have hp : ∀ l, PEqualNP.Outside.L_clb_451_aux.Machines.pushes (tm.m l) ≤ p := fun l =>
    Finset.le_sup (f := fun l => PEqualNP.Outside.L_clb_451_aux.Machines.pushes (tm.m l)) (Finset.mem_univ l)
  let A : ℕ := Fintype.card (Option tm.Λ) + Fintype.card tm.σ +
    Fintype.card tm.K * Fintype.card T + Fintype.card tm.K
  let W0 : ℕ := Fintype.card (Wix (K := tm.K) tm.Λ tm.σ T d)
  let C0 : ℕ := CB (Λ := tm.Λ) (σ := tm.σ) T d p
  let P : ℕ := p + 2
  refine ⟨14 * A * P + (A * P + W0) * 7 * P + A * P * C0, fun n => ?_⟩
  let H : ℕ := n + p * t n + 1
  obtain ⟨F, hF, eF⟩ := run_bits T H d p tm.k₀ tm.main tm.initialState ι tm.m hd hp hT hι n
    (t n) (by omega)
  obtain ⟨gs, w', hbasic, hlen, hsem⟩ := hF n (fun i : Fin n => i.1)
  let gT : T := ⟨⟨tm.k₁, ι' true⟩, hgT⟩
  let oIdx : Idx (K := tm.K) tm.Λ tm.σ T H := .inr (.inr (.inl (tm.k₁, ⟨0, by omega⟩, gT)))
  refine ⟨⟨gs, w' oIdx⟩, hbasic, ?_, ?_⟩
  · -- size
    change gs.length ≤ _
    refine hlen.trans ?_
    have hcI : Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H) ≤ A * (H + 1) := by
      simp only [Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, A]
      nlinarith
    have hcIW : Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H ⊕ Wix (K := tm.K) tm.Λ tm.σ T d) ≤
        A * (H + 1) + W0 := by
      rw [Fintype.card_sum]; omega
    have h7 : 7 * H + 1 ≤ 7 * (H + 1) := by omega
    have step1 : Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H) * 14 +
        t n * (Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H ⊕ Wix (K := tm.K) tm.Λ tm.σ T d) *
          (7 * H + 1) + Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H) * C0) ≤
        14 * A * (H + 1) + t n * ((A * (H + 1) + W0) * (7 * (H + 1)) + A * (H + 1) * C0) := by
      have : Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H) * 14 ≤ 14 * A * (H + 1) := by
        nlinarith
      gcongr
    refine step1.trans (arith A W0 C0 P (t n + n + 1) (H + 1) (t n) ?_ (by omega) (by omega))
    simp only [H, P]
    nlinarith
  · -- correctness
    intro x hx
    subst hx
    let ρ : Fin x.length → Bool := fun i => x[i.1]
    have hrep : Rep x (fun i : Fin x.length => i.1) ρ := by
      intro i
      refine ⟨i.2, ?_⟩
      simp [ρ, List.getD_eq_getElem?_getD]
    have hout := (hsem x ρ rfl hrep oIdx).2
    rw [eF] at hout
    -- the run of the machine
    have hrun := cm.outputsFun x
    obtain ⟨⟨s, hs⟩, hsm⟩ := hrun
    have hinit : initList tm (List.map cm.inputAlphabet.invFun x) =
        initCfg tm.k₀ tm.main tm.initialState ι ρ := by
      rw [PEqualNP.Outside.L_clb_451_aux.Machines.initList_eq]
      simp only [initCfg, ρ, List.ofFn_getElem]
      rfl
    have hfinal : (stepT tm.m)^[t x.length] (initCfg tm.k₀ tm.main tm.initialState ι ρ) =
        haltList tm [ι' (f x)] := by
      rw [← hinit]
      exact iterate_stepT tm.m s _ _ hs rfl _ (hsm.trans (hcm _))
    rw [hfinal] at hout
    change Circuit.eval _ x = true ↔ x ∈ L
    unfold Circuit.eval
    rw [run_wires]
    change (run gs x).getD (w' oIdx) false = true ↔ x ∈ L
    rw [hout]
    refine Iff.trans ?_ (hf x).symm
    simp only [oIdx, enc, PEqualNP.Outside.L_clb_451_aux.Machines.haltList_eq, Function.update_self,
      List.reverse_singleton, symBit, gT, decide_eq_true_eq]
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Sigma.mk.injEq,
      heq_eq_eq, true_and]
    constructor
    · intro h; exact cm.outputAlphabet.symm.injective h
    · intro h; rw [h]

end PEqualNP.Outside.L_clb_451_aux.Tableau

/-!
# L-lib-073: DTIME(t) has fan-in-two circuits of size O((t + n + 1)^3)

At each input length `n` the machine runs at most `T = t n` steps, so every stack holds at most
`H = n + p * T + 1` symbols (`p` the most a statement pushes). A configuration whose symbols
lie in the finite set of symbols that can ever be on a stack is written as bits: one-hot label
and state, and per stack and cell a bit per symbol and a height bit. One step is two layers of
formulas: the window (label, state, top symbols of every stack) in `O(H)` gates, then each new
bit as a fixed-size formula of the window and the local bits of its cell (the old content and
the clamped height of its stack seen from the cell). A step on a halted configuration changes
nothing. `T` steps after the bits of the initial configuration, the bottom cell of the output
stack is the answer. The size is `O(T * H)`, below `c * (t n + n + 1) ^ 3`. Proof in
`Helpers/TableauFinal.lean` and the modules it imports.
-/

namespace PEqualNP.Outside.L_clb_451_aux

theorem dtime_circ :
    ∀ (t : ℕ → ℕ) (L : Language Bool), L ∈ PEqualNP.Library.DTIME t → ∃ c : ℕ,
      L ∈ PEqualNP.CircuitLowerBounds.SIZE (fun n : ℕ => c * (t n + n + 1) ^ 3) :=
  fun t L hL => PEqualNP.Outside.L_clb_451_aux.Tableau.dtime_size t L hL

end PEqualNP.Outside.L_clb_451_aux


namespace PEqualNP.Outside.L_clb_451_aux

/-- P is contained in P/poly: a language decided in time `p n` has circuits of size
`c * (p n + n + 1) ^ 3` (L-lib-073), and that bound is itself a polynomial in `n`. -/
theorem P_poly :
    PEqualNP.Library.P ⊆ PEqualNP.CircuitLowerBounds.PPoly := by
  intro L hL
  obtain ⟨p, hp⟩ := (PEqualNP.Outside.L_clb_451_aux.P_iff L).mp hL
  obtain ⟨c, hc⟩ := PEqualNP.Outside.L_clb_451_aux.dtime_circ _ L hp
  refine ⟨Polynomial.C c * (p + Polynomial.X + 1) ^ 3, ?_⟩
  have e : (fun n : ℕ => Polynomial.eval n (Polynomial.C c * (p + Polynomial.X + 1) ^ 3)) =
      fun n : ℕ => c * (Polynomial.eval n p + n + 1) ^ 3 := by
    funext n
    simp
  rw [e]
  exact hc

end PEqualNP.Outside.L_clb_451_aux

namespace PEqualNP.Outside.L_clb_451_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Code := List Gate
abbrev Signal (n : ℕ) := (Fin n → Bool) → Bool
abbrev Good (c : Code) := Monotone2 (Circuit.mk c 0)

def run (c : Code) (x : List Bool) : List Bool := (Circuit.mk c 0).wires x

theorem run_suffix (c : Code) (x : List Bool) :
    ∃ w, run c x = x ++ w ∧ w.length = c.length := by
  induction c generalizing x with
  | nil => exact ⟨[], by simp [run, Circuit.wires]⟩
  | cons g c ih =>
    let b := g.op.eval (g.inputs.map fun i => x.getD i false)
    obtain ⟨w, h, hn⟩ := ih (x ++ [b])
    refine ⟨b :: w, ?_, by simp [hn]⟩
    change run c (x ++ [b]) = _
    simpa [List.append_assoc] using h

theorem run_length (c : Code) (x : List Bool) : (run c x).length = x.length + c.length := by
  obtain ⟨w, hw, hn⟩ := run_suffix c x
  simp [hw, hn]

theorem run_append (c d : Code) (x : List Bool) : run (c ++ d) x = run d (run c x) := by
  simp only [run, Circuit.wires, List.foldl_append]

def Extension (c d : Code) : Prop := ∃ extra, d = c ++ extra

theorem extend_refl (c : Code) : Extension c c := ⟨[], by simp⟩

theorem extend_trans {c d e : Code} (h : Extension c d) (h' : Extension d e) : Extension c e := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a ++ b, List.append_assoc _ _ _⟩

def read (w : List Bool) (p : Option ℕ) : Bool :=
  (p.map (fun i => w.getD i false)).getD false

def Ready {n : ℕ} (c : Code) (f : Signal n) : Prop :=
  ∃ p : Option ℕ, (∀ i, p = some i → i < n + c.length) ∧ ∀ x, read (run c (List.ofFn x)) p = f x

theorem keep {n : ℕ} {c d : Code} (hd : Extension c d) {f : Signal n} (hf : Ready c f) : Ready d f := by
  obtain ⟨p, hp, hs⟩ := hf
  obtain ⟨e, rfl⟩ := hd
  refine ⟨p, fun i hi => ?_, fun x => ?_⟩
  · have := hp i hi
    simp only [List.length_append]
    omega
  · rw [run_append]
    obtain ⟨w, hw, _⟩ := run_suffix e (run c (List.ofFn x))
    rw [hw, ← hs x]
    cases p with
    | none => rfl
    | some i =>
      have hi : i < (run c (List.ofFn x)).length := by simpa [run_length] using hp i rfl
      exact List.getD_append _ _ _ _ hi

theorem input {n : ℕ} (c : Code) (i : ℕ) :
    Ready c (fun x : Fin n → Bool => (List.ofFn x).getD i false) := by
  by_cases hi : i < n
  · refine ⟨some i, ?_, ?_⟩
    · rintro j ⟨rfl⟩
      omega
    · intro x
      obtain ⟨w, hw, _⟩ := run_suffix c (List.ofFn x)
      rw [hw]
      exact List.getD_append _ _ _ _ (by simpa using hi)
  · refine ⟨none, by simp, fun x => ?_⟩
    change false = (List.ofFn x).getD i false
    rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi)]

theorem off {n : ℕ} (c : Code) : Ready c (fun _ : Fin n → Bool => false) :=
  ⟨none, by simp, fun _ => rfl⟩

theorem binary {n : ℕ} {c : Code} (hc : Good c) {f g : Signal n}
    (hf : Ready c f) (hg : Ready c g) (isAnd : Bool) :
    ∃ d, Extension c d ∧ Good d ∧ d.length = c.length + 1 ∧
      Ready d (fun x => if isAnd then f x && g x else f x || g x) := by
  obtain ⟨a, _, ha⟩ := hf
  obtain ⟨b, _, hb⟩ := hg
  let o := n + c.length
  let gate : Gate := ⟨if isAnd then .and else .or, [a.getD o, b.getD o]⟩
  let d := c ++ [gate]
  have hlen : d.length = c.length + 1 := by simp [d]
  refine ⟨d, ⟨[gate], rfl⟩, ?_, hlen, ⟨some o, ?_, ?_⟩⟩
  · intro g hg
    rcases List.mem_append.mp hg with hm | hm
    · exact hc _ hm
    · obtain rfl : g = gate := by simpa using hm
      cases isAnd <;> simp [gate]
  · rintro i ⟨rfl⟩
    simp [o, hlen]
  · intro x
    let w := run c (List.ofFn x)
    have hw : w.length = o := by simp [w, run_length, o]
    have hget (p : Option ℕ) : w.getD (p.getD o) false = read w p := by
      cases p with
      | some i => rfl
      | none => exact List.getD_eq_default _ _ hw.le
    have hrun : run d (List.ofFn x) = w ++ [gate.op.eval (gate.inputs.map (fun i => w.getD i false))] := by
      change run (c ++ [gate]) (List.ofFn x) = _
      rw [run_append]
      rfl
    rw [hrun]
    simp only [read, Option.map_some, Option.getD_some]
    rw [List.getD_append_right _ _ _ _ hw.le, hw, Nat.sub_self]
    have ha' := ha x
    have hb' := hb x
    change read w a = f x at ha'
    change read w b = g x at hb'
    cases isAnd <;> simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    · change gate.op.eval (gate.inputs.map (fun i => w.getD i false)) = (f x || g x)
      simp only [gate, Bool.false_eq_true, ite_false, GateOp.eval, List.map_cons, List.map_nil,
        List.any_cons, List.any_nil, id_eq, Bool.or_false, hget, ha', hb']
    · change gate.op.eval (gate.inputs.map (fun i => w.getD i false)) = (f x && g x)
      simp only [gate, ite_true, GateOp.eval, List.map_cons, List.map_nil,
        List.all_cons, List.all_nil, id_eq, Bool.and_true, hget, ha', hb']

theorem makeAnd {n : ℕ} {c : Code} (hc : Good c) {f g : Signal n} (hf : Ready c f) (hg : Ready c g) :
    ∃ d, Extension c d ∧ Good d ∧ d.length = c.length + 1 ∧ Ready d (fun x => f x && g x) := by
  simpa using binary hc hf hg true

theorem makeOr {n : ℕ} {c : Code} (hc : Good c) {f g : Signal n} (hf : Ready c f) (hg : Ready c g) :
    ∃ d, Extension c d ∧ Good d ∧ d.length = c.length + 1 ∧ Ready d (fun x => f x || g x) := by
  simpa using binary hc hf hg false

theorem buildEach {n : ℕ} {α : Type} (xs : List α) (f : α → Signal n) (b : ℕ) (c : Code)
    (hc : Good c)
    (make : ∀ a ∈ xs, ∀ d, Extension c d → Good d →
      ∃ e, Extension d e ∧ Good e ∧ e.length ≤ d.length + b ∧ Ready e (f a)) :
    ∃ d, Extension c d ∧ Good d ∧ d.length ≤ c.length + xs.length * b ∧ ∀ a ∈ xs, Ready d (f a) := by
  induction xs generalizing c with
  | nil => exact ⟨c, extend_refl c, hc, by simp, by simp⟩
  | cons a xs ih =>
    obtain ⟨d, hd, hgd, hld, ha⟩ := make a (by simp) c (extend_refl c) hc
    obtain ⟨e, he, hge, hle, hr⟩ := ih d hgd
      (fun a ha d' hd' hgd' => make a (List.mem_cons_of_mem _ ha) d' (extend_trans hd hd') hgd')
    refine ⟨e, extend_trans hd he, hge, ?_, ?_⟩
    · simp only [List.length_cons, Nat.succ_mul]
      omega
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact keep he ha
      · exact hr z hz

def threshold {n : ℕ} (fs : List (Signal n)) (k : ℕ) : Signal n :=
  fun x => decide (k ≤ (fs.map (fun f => f x)).count true)

theorem threshold_zero_cons {n : ℕ} (f : Signal n) (fs : List (Signal n)) :
    threshold (f :: fs) 1 = fun x => threshold fs 1 x || f x := by
  funext x
  rw [Bool.eq_iff_iff]
  cases h : f x <;> simp [threshold, h]

theorem threshold_succ_cons {n : ℕ} (f : Signal n) (fs : List (Signal n)) (j : ℕ) :
    threshold (f :: fs) (j + 2) = fun x =>
      threshold fs (j + 2) x || (f x && threshold fs (j+1) x) := by
  funext x
  rw [Bool.eq_iff_iff]
  cases h : f x <;> simp [threshold, h]
  omega

theorem buildThresholds {n : ℕ} (fs : List (Signal n)) (q : ℕ) (c : Code)
    (hc : Good c) (hfs : ∀ f ∈ fs, Ready c f) :
    ∃ d, Extension c d ∧ Good d ∧ d.length ≤ c.length + 2 * fs.length * q ∧
      ∀ j < q, Ready d (threshold fs (j+1)) := by
  induction fs with
  | nil =>
    refine ⟨c, extend_refl c, hc, by simp, fun j _ => ?_⟩
    have hh : threshold (n := n) [] (j+1) = (fun _ => false) := by funext x; simp [threshold]
    rw [hh]
    exact off c
  | cons f fs ih =>
    obtain ⟨d, hd, hgd, hlen, ht⟩ := ih (fun f hf => hfs f (List.mem_cons_of_mem _ hf))
    have make (i : ℕ) (hi : i ∈ List.range q) (a : Code) (hda : Extension d a) (hga : Good a) :
        ∃ b, Extension a b ∧ Good b ∧ b.length ≤ a.length + 2 ∧
          Ready b (threshold (f :: fs) (i+1)) := by
      have hi' := List.mem_range.mp hi
      have fh : Ready a f := keep (extend_trans hd hda) (hfs f List.mem_cons_self)
      have th := keep hda (ht i hi')
      cases i with
      | zero =>
        obtain ⟨b, hb, hgb, hl, hr⟩ := makeOr hga th fh
        exact ⟨b, hb, hgb, by omega, (threshold_zero_cons f fs).symm ▸ hr⟩
      | succ j =>
        have tg := keep hda (ht j (by omega))
        obtain ⟨b, hb, hgb, hl, hr⟩ := makeAnd hga fh tg
        obtain ⟨e, he, hge, heL, heR⟩ := makeOr hgb (keep hb th) hr
        exact ⟨e, extend_trans hb he, hge, by omega, (threshold_succ_cons f fs j).symm ▸ heR⟩
    obtain ⟨e, he, hge, hl, hr⟩ := buildEach (List.range q)
      (fun i => threshold (f :: fs) (i+1)) 2 d hgd make
    refine ⟨e, extend_trans hd he, hge, ?_, fun i hi => hr i (List.mem_range.mpr hi)⟩
    simp only [List.length_range] at hl
    rw [List.length_cons, show 2 * (fs.length + 1) * q = 2 * fs.length * q + q * 2 by ring]
    omega

theorem buildThreshold {n : ℕ} (fs : List (Signal n)) (q : ℕ) (hq : 1 ≤ q) (c : Code)
    (hc : Good c) (hfs : ∀ f ∈ fs, Ready c f) :
    ∃ d, Extension c d ∧ Good d ∧ d.length ≤ c.length + 2 * fs.length * q ∧
      Ready d (threshold fs q) := by
  obtain ⟨d, hd, hgd, hl, hr⟩ := buildThresholds fs q c hc hfs
  have hh := hr (q-1) (by omega)
  rw [show q - 1 + 1 = q by omega] at hh
  exact ⟨d, hd, hgd, hl, hh⟩

theorem finishCode {n : ℕ} (c : Code) (hc : Good c) (f : Signal n) (hf : Ready c f) :
    ∃ C : Circuit, Monotone2 C ∧ C.size = c.length ∧ ∀ x, C.eval (List.ofFn x) = f x := by
  obtain ⟨p, _, hp⟩ := hf
  refine ⟨⟨c, p.getD (n+c.length)⟩, hc, rfl, fun x => ?_⟩
  change (run c (List.ofFn x)).getD (p.getD (n + c.length)) false = f x
  rw [← hp x]
  cases p with
  | some _ => rfl
  | none => exact List.getD_eq_default _ _ (by simp [run_length])



def notCount (c : Code) : ℕ := (c.filter fun g => g.op.eval [true] = false).length

def Admissible (c : Code) := FanInTwo (Circuit.mk c 0)

theorem good_basic {c : Code} (h : Good c) : Admissible c := by
  intro g hg
  have hh := h g hg
  have h' : g.op = .and ∨ g.op = .or := by simpa using hh.1
  exact ⟨by
    obtain h' | h' := h'
    · simp [h']
    · simp [h'],hh.2⟩

theorem notCount_append (c d : Code) : notCount (c++d) = notCount c+notCount d := by
  simp [notCount,List.filter_append]

theorem good_zero {c : Code} (h : Good c) : notCount c = 0 := by
  unfold notCount
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro g hg
  have h' : g.op = .and ∨ g.op = .or := by simpa using (h g hg).1
  obtain h' | h' := h' <;> simp [h',GateOp.eval]

theorem basic_append {c d : Code} (hc : Admissible c) (hd : Admissible d) :
    Admissible (c++d) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (hc g) (hd g)

theorem prefixes {c d : Code} (h : Extension c d) :
    c.length ≤ d.length ∧ (∀ g ∈ c, g ∈ d) := by
  obtain ⟨e,rfl⟩ := h
  exact ⟨by simp,fun g hg => List.mem_append_left _ hg⟩

theorem run_prefix (c d : Code) (x : List Bool) :
    ∃ z, run (c++d) x = run c x ++ z ∧ z.length = d.length := by
  rw [run_append]
  exact run_suffix d _

theorem old_value (xs ys : List Bool) (i : ℕ) (hi : i < xs.length) :
    (xs ++ ys).getD i false = xs.getD i false := List.getD_append _ _ _ _ hi

theorem append_out (w : List Bool) (v : Bool) (o : ℕ) (ho : o = w.length) :
    (w ++ [v]).getD o false = v := by subst o; simp

def Pred {n : ℕ} (p : Signal n) : Signal n := fun x => !p x

theorem addNot {n : ℕ} {c : Code} (hc : Admissible c) {f : Signal n} (hf : Ready c f) :
    ∃ d, Extension c d ∧ Admissible d ∧ d.length = c.length+1 ∧
      notCount d = notCount c+1 ∧ Ready d (Pred f) := by
  obtain ⟨p,_,hp⟩ := hf
  let o := n+c.length
  let g : Gate := ⟨.not,[p.getD o]⟩
  let d := c++[g]
  have hlen : d.length = c.length+1 := by simp [d]
  refine ⟨d,⟨[g],rfl⟩,?_,hlen,?_,⟨some o,?_,?_⟩⟩
  · intro g' hg
    rcases List.mem_append.mp hg with hm | hm
    · exact hc g' hm
    · have he : g' = g := List.mem_singleton.mp hm
      subst g'
      simp [g]
  · simp [d,notCount_append,notCount,g,GateOp.eval]
  · intro i hi
    obtain rfl : o = i := Option.some.inj hi
    rw [hlen]
    dsimp [o]
    omega
  · intro x
    have ho : o = (run c (List.ofFn x)).length := by simp [o,run_length]
    have hw : run d (List.ofFn x) = run c (List.ofFn x) ++
        [!(run c (List.ofFn x)).getD (p.getD o) false] := by
      change run (c++[g]) (List.ofFn x) = _
      rw [run_append]
      rfl
    change (run d (List.ofFn x)).getD o false = _
    rw [hw,append_out _ _ _ ho]
    have he : (run c (List.ofFn x)).getD (p.getD o) false = f x := by
      cases p with
      | none =>
        change (run c (List.ofFn x)).getD o false = _
        rw [List.getD_eq_default _ _ ho.ge]
        exact hp x
      | some i => exact hp x
    simp only [Pred,he]

theorem addMono {n : ℕ} {c : Code} (hc : Admissible c) {f g : Signal n}
    (hf : Ready c f) (hg : Ready c g) (isAnd : Bool) :
    ∃ d, Extension c d ∧ Admissible d ∧ d.length = c.length+1 ∧ notCount d = notCount c ∧
      Ready d (fun x => if isAnd then f x && g x else f x || g x) := by
  obtain ⟨a,_,ha⟩ := hf
  obtain ⟨b,_,hb⟩ := hg
  let o := n+c.length
  let gate : Gate := ⟨if isAnd then .and else .or,[a.getD o,b.getD o]⟩
  let d := c++[gate]
  have hlen : d.length = c.length+1 := by simp [d]
  refine ⟨d,⟨[gate],rfl⟩,?_,hlen,?_,⟨some o,?_,?_⟩⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hc _ hz
    · obtain rfl : z=gate := List.mem_singleton.mp hz
      cases isAnd <;> simp [gate]
  · rw [show d = c++[gate] from rfl,notCount_append]
    cases isAnd <;> simp [notCount,gate,GateOp.eval]
  · intro i hi
    obtain rfl : o = i := Option.some.inj hi
    dsimp [o]; omega
  · intro x
    let w := run c (List.ofFn x)
    have ho : o = w.length := by simp [o,w,run_length]
    have hget (p : Option ℕ) : w.getD (p.getD o) false = read w p := by
      cases p with
      | none => exact List.getD_eq_default _ _ ho.ge
      | some i => rfl
    have hw : run d (List.ofFn x) = w ++ [gate.op.eval (gate.inputs.map (fun i => w.getD i false))] := by
      change run (c++[gate]) _ = _
      rw [run_append]
      rfl
    change (run d (List.ofFn x)).getD o false = _
    rw [hw,append_out _ _ _ ho]
    have ha' : read w a = f x := ha x
    have hb' : read w b = g x := hb x
    cases isAnd
    · change gate.op.eval (gate.inputs.map (fun i => w.getD i false)) = (f x || g x)
      simp only [gate,Bool.false_eq_true,ite_false,GateOp.eval,List.map_cons,List.map_nil,List.any_cons,
        List.any_nil,id_eq,Bool.or_false,hget,ha',hb']
    · change gate.op.eval (gate.inputs.map (fun i => w.getD i false)) = (f x && g x)
      simp only [gate,ite_true,GateOp.eval,List.map_cons,List.map_nil,List.all_cons,
        List.all_nil,id_eq,Bool.and_true,hget,ha',hb']

theorem addAnd {n : ℕ} {c : Code} (hc : Admissible c) {f g : Signal n}
    (hf : Ready c f) (hg : Ready c g) :
    ∃ d, Extension c d ∧ Admissible d ∧ d.length = c.length+1 ∧ notCount d = notCount c ∧
      Ready d (fun x => f x && g x) := by simpa using addMono hc hf hg true

theorem addOr {n : ℕ} {c : Code} (hc : Admissible c) {f g : Signal n}
    (hf : Ready c f) (hg : Ready c g) :
    ∃ d, Extension c d ∧ Admissible d ∧ d.length = c.length+1 ∧ notCount d = notCount c ∧
      Ready d (fun x => f x || g x) := by simpa using addMono hc hf hg false

theorem addTrue {n : ℕ} {c : Code} (hc : Admissible c) :
    ∃ d, Extension c d ∧ Admissible d ∧ d.length = c.length+1 ∧ notCount d = notCount c ∧
      Ready d (fun _ : Fin n → Bool => true) := by
  let o := n+c.length
  let g : Gate := ⟨.and,[]⟩
  let d := c++[g]
  have hlen : d.length = c.length+1 := by simp [d]
  refine ⟨d,⟨[g],rfl⟩,?_,hlen,?_,⟨some o,?_,?_⟩⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hc _ hq
    · obtain rfl : q = g := List.mem_singleton.mp hq
      simp [g]
  · simp [d,notCount_append,notCount,g,GateOp.eval]
  · intro i hi
    obtain rfl : o=i := Option.some.inj hi
    dsimp [o]; omega
  · intro x
    have ho : o = (run c (List.ofFn x)).length := by simp [o,run_length]
    have hr : run d (List.ofFn x) = run c (List.ofFn x) ++ [true] := by
      change run (c++[g]) _ = _
      rw [run_append]
      rfl
    change (run d (List.ofFn x)).getD o false = _
    rw [hr,append_out _ _ _ ho]

theorem buildThresholdsA {n : ℕ} (fs : List (Signal n)) (q : ℕ) (c : Code)
    (hc : Admissible c) (hfs : ∀ f ∈ fs, Ready c f) :
    ∃ d, Extension c d ∧ Admissible d ∧ d.length ≤ c.length+2*fs.length*q ∧ notCount d=notCount c ∧
      ∀ j < q, Ready d (threshold fs (j+1)) := by
  induction fs with
  | nil =>
    refine ⟨c,extend_refl _,hc,by simp,rfl,fun j _ => ?_⟩
    have hh : threshold (n:=n) [] (j+1) = fun _ => false := by funext x; simp [threshold]
    exact hh.symm ▸ off c
  | cons f fs ih =>
    obtain ⟨d,hd,hgd,hlen,hnd,ht⟩ := ih (fun f hf => hfs f (List.mem_cons_of_mem _ hf))
    have make (i : ℕ) (hi : i ∈ List.range q) (a : Code) (hda : Extension d a) (hga : Admissible a) :
        ∃ b, Extension a b ∧ Admissible b ∧ b.length ≤ a.length+2 ∧ notCount b=notCount a ∧
          Ready b (threshold (f :: fs) (i+1)) := by
      have hi' := List.mem_range.mp hi
      have fh : Ready a f := keep (extend_trans hd hda) (hfs f List.mem_cons_self)
      have th := keep hda (ht i hi')
      cases i with
      | zero =>
        obtain ⟨b,hb,hgb,hl,hn,hr⟩ := addOr hga th fh
        exact ⟨b,hb,hgb,by omega,hn,(threshold_zero_cons f fs).symm ▸ hr⟩
      | succ j =>
        have tg := keep hda (ht j (by omega))
        obtain ⟨b,hb,hgb,hl,hn,hr⟩ := addAnd hga fh tg
        obtain ⟨e,he,hge,heL,heN,heR⟩ := addOr hgb (keep hb th) hr
        exact ⟨e,extend_trans hb he,hge,by omega,heN.trans hn,(threshold_succ_cons f fs j).symm ▸ heR⟩
    have process (J : List ℕ) (hJ : ∀ i ∈ J, i ∈ List.range q) (v : Code)
        (hv : Extension d v) (hAv : Admissible v) :
        ∃ z, Extension v z ∧ Admissible z ∧ z.length ≤ v.length+J.length*2 ∧
          notCount z = notCount v ∧ ∀ i ∈ J, Ready z (threshold (f::fs) (i+1)) := by
      induction J generalizing v with
      | nil => exact ⟨v,extend_refl _,hAv,by simp,rfl,by simp⟩
      | cons j J ih =>
        obtain ⟨v',hv',hAv',hl,hn,hr⟩ := make j (hJ j (by simp)) v hv hAv
        obtain ⟨z,hz,hAz,hL,hN,hR⟩ := ih (fun i hi => hJ i (List.mem_cons_of_mem _ hi))
          v' (extend_trans hv hv') hAv'
        refine ⟨z,extend_trans hv' hz,hAz,?_,hN.trans hn,?_⟩
        · simp only [List.length_cons,Nat.succ_mul]; omega
        · intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · exact keep hz hr
          · exact hR i hi
    obtain ⟨e,he,hge,hl,hn,hr⟩ := process (List.range q) (fun _ h => h) d (extend_refl _) hgd
    refine ⟨e,extend_trans hd he,hge,?_,hn.trans hnd,fun i hi => hr i (List.mem_range.mpr hi)⟩
    simp only [List.length_range] at hl
    rw [List.length_cons, show 2 * (fs.length + 1) * q = 2 * fs.length * q + q * 2 by ring]
    omega

theorem buildEachA {n : ℕ} {α : Type} (xs : List α) (f : α → Signal n) (B : ℕ) (c : Code)
    (hc : Admissible c)
    (make : ∀ a ∈ xs, ∀ d, Extension c d → Admissible d →
      ∃ e, Extension d e ∧ Admissible e ∧ e.length ≤ d.length+B ∧
        notCount e = notCount d ∧ Ready e (f a)) :
    ∃ d, Extension c d ∧ Admissible d ∧ d.length ≤ c.length+xs.length*B ∧
      notCount d = notCount c ∧ ∀ a ∈ xs, Ready d (f a) := by
  induction xs generalizing c with
  | nil => exact ⟨c,extend_refl _,hc,by simp,rfl,by simp⟩
  | cons a xs ih =>
    obtain ⟨d,hd,hgd,hld,hnd,ha⟩ := make a (by simp) _ (extend_refl _) hc
    obtain ⟨e,he,hge,hle,hne,hr⟩ := ih d hgd (fun z hz d' hd' hgd' =>
      make z (List.mem_cons_of_mem _ hz) d' (extend_trans hd hd') hgd')
    refine ⟨e,extend_trans hd he,hge,?_,hne.trans hnd,?_⟩
    · simp only [List.length_cons,Nat.succ_mul]
      omega
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact keep he ha
      · exact hr _ hz

def wt {n : ℕ} (x : Fin n → Bool) : ℕ := (List.ofFn x).count true
def geWt {n : ℕ} (j : ℕ) : Signal n := fun x => decide (j ≤ wt x)

theorem geWt_zero (n : ℕ) : geWt (n:=n) 0 = fun _ => true := by
  funext x
  exact decide_eq_true (Nat.zero_le _)

theorem count_as_sum (n : ℕ) (f : Fin n → Bool) :
    (List.ofFn f).count true = ∑ a : Fin n, (f a).toNat := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.count_cons,Fin.sum_univ_succ,ih]
    cases h : f 0 <;> simp [h,Bool.toNat,Nat.add_comm]

theorem initial {n : ℕ} :
    ∃ c, Admissible c ∧ c.length ≤ 2*n*n+1 ∧ notCount c=0 ∧
      ∀ j : ℕ, Ready c (geWt (n:=n) j) := by
  let fs : List (Signal n) := List.ofFn (fun i : Fin n => fun x => x i)
  have hready : ∀ f ∈ fs, Ready [] f := by
    intro f hf
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hf
    rw [← hi]
    have h := input (n:=n) [] i.val
    have he : (fun x : Fin n → Bool => (List.ofFn x).getD i.val false) = fun x => x i := by
      funext x
      rw [List.getD_eq_getElem _ _ (by simpa using i.isLt),List.getElem_ofFn]
    rw [he] at h
    exact h
  obtain ⟨c,_,hc,hlen,hr⟩ := buildThresholds fs n [] (by simp [Monotone2]) hready
  have hlen' : c.length ≤ 2*n*n := by simpa [fs] using hlen
  obtain ⟨d,hd,hAd,hld,hnd,ht⟩ := addTrue (n:=n) (good_basic hc)
  refine ⟨d,hAd,by omega,hnd.trans (good_zero hc),?_⟩
  intro j
  by_cases hj : j=0
  · subst j
    have he := geWt_zero n
    exact he.symm ▸ ht
  · by_cases hjn : j ≤ n
    · have h := hr (j-1) (by omega)
      rw [show j-1+1=j by omega] at h
      have he : threshold fs j = geWt (n:=n) j := by
        funext x
        have hh : (fs.map (fun f => f x)) = List.ofFn x := by
          rw [show fs = List.ofFn (fun i : Fin n => fun z => z i) from rfl,List.map_ofFn]
          rfl
        change decide (j ≤ (fs.map (fun f => f x)).count true) = decide (j ≤ (List.ofFn x).count true)
        rw [hh]
      exact he ▸ keep hd h
    · have he : geWt (n:=n) j = (fun _ => false) := by
        funext x
        have hh : wt x ≤ n := by simpa [wt] using (List.count_le_length (a:=true) (l:=List.ofFn x))
        exact decide_eq_false (by omega)
      exact he.symm ▸ off d

def digit {n : ℕ} (i : ℕ) : Signal n := fun x => (wt x).testBit i

def high {n : ℕ} (i j : ℕ) : Signal n :=
  fun x => decide (j ≤ wt x / 2^(i+1))

theorem div_mono_le (a b : ℕ) (hb : 0 < b) (j : ℕ) :
    (j ≤ a / b) ↔ b*j ≤ a := by rw [Nat.le_div_iff_mul_le hb,Nat.mul_comm]

theorem digit_set {n : ℕ} (i : ℕ) :
    digit (n:=n) i =
      fun x => (List.range (n+1)).any (fun j =>
        (geWt (2^(i+1)*j+2^i) x && !(high i (j+1) x))) := by
  funext x
  rw [Bool.eq_iff_iff]
  have hv : wt x ≤ n := by simpa [wt] using List.count_le_length (a:=true) (l:=List.ofFn x)
  have hp : 0 < (2:ℕ)^i := by positivity
  let B := 2^i
  have hBe : 2^i = B := rfl
  have hB : 0 < B := hp
  have e : 2^(i+1) = 2*B := by rw [pow_succ,hBe,mul_comm]
  simp only [digit,Nat.testBit_eq_decide_div_mod_eq,List.any_eq_true,List.mem_range,
    Bool.and_eq_true,geWt,high,decide_eq_true_eq]
  have hmul : 0 < 2*B := by omega
  rw [e,hBe]
  let a := wt x
  let u := a/(2*B)
  let r := a%(2*B)
  have hsmall : r < 2*B := Nat.mod_lt _ hmul
  have hsum : r + 2*B*u = a := Nat.mod_add_div _ _
  have hDiv : a/B = r/B + 2*u := by
    calc
      _ = (r+2*B*u)/B := congrArg (· / B) hsum.symm
      _ = (r+(2*u)*B)/B := by rw [show 2*B*u = (2*u)*B by ring]
      _ = _ := Nat.add_mul_div_right _ _ hB
  have hu : u ≤ n := (Nat.div_le_self _ _).trans hv
  have hdivide : r/B ≤ 1 := by
    have hlt : r/B < 2 := (Nat.div_lt_iff_lt_mul hB).2 (by simpa [Nat.mul_comm] using hsmall)
    omega
  change a/B%2=1 ↔ ∃ j, j<n+1 ∧ (2*B*j+B ≤ a ∧ (!decide (j+1 ≤ u)) = true)
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,not_le]
  constructor
  · intro h
    have hrq : r/B = 1 := by
      rw [hDiv, Nat.add_mod, show (2*u)%2 = 0 by simp, Nat.add_zero, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : r/B < 2)] at h
      exact h
    have hr : B ≤ r := by
      have hh := (Nat.le_div_iff_mul_le hB).mp hrq.ge
      simpa using hh
    exact ⟨u,by omega,by omega,by omega⟩
  · rintro ⟨j,_,hlo,hhi⟩
    have hlo' : j ≤ u := (div_mono_le _ _ hmul _).2 (by omega)
    have hj : u=j := by omega
    rw [hj] at hsum
    have hr : B ≤ r := by omega
    have hrq : r/B = 1 := by
      have hh : 1 ≤ r/B := (Nat.le_div_iff_mul_le hB).mpr (by simpa using hr)
      omega
    rw [hDiv,hrq]
    omega

theorem foldOr {n : ℕ} {α : Type} (L : List α) (f : α → Signal n)
    (c : Code) (hc : Admissible c) (hr : ∀ a ∈ L, Ready c (f a)) :
    ∃ d, Extension c d ∧ Admissible d ∧ d.length ≤ c.length+L.length ∧
      notCount d=notCount c ∧ Ready d (fun x => L.any (fun a => f a x)) := by
  induction L generalizing c with
  | nil => exact ⟨c,extend_refl _,hc,by simp,rfl,off c⟩
  | cons a L ih =>
    obtain ⟨d,hd,hA,hs,hn,ht⟩ := ih c hc (fun i hi => hr i (List.mem_cons_of_mem _ hi))
    obtain ⟨e,he,hB,hN,hno,h⟩ := addOr hA (keep hd (hr a List.mem_cons_self)) ht
    refine ⟨e,extend_trans hd he,hB,?_,hno.trans hn,h⟩
    simp only [List.length_cons]
    omega

theorem digit_gate {n : ℕ} (i : ℕ) (c : Code) (hc : Admissible c)
    (hW : ∀ j, Ready c (geWt (n:=n) j))
    (hU : ∀ j, Ready c (Pred (high (n:=n) i j))) :
    ∃ d, Extension c d ∧ Admissible d ∧ d.length ≤ c.length+2*(n+1) ∧
      notCount d=notCount c ∧ Ready d (digit (n:=n) i) := by
  let J := List.range (n+1)
  let f (j : ℕ) : Signal n := fun x => geWt (2^(i+1)*j+2^i) x && !(high i (j+1) x)
  obtain ⟨d,hd,hAd,hld,hnd,hr⟩ := buildEachA J f 1 c hc (fun j _ d hd hg => by
    obtain ⟨e,he,hAe,hl,hn,hh⟩ := addAnd hg (keep hd (hW _)) (keep hd (hU _))
    exact ⟨e,he,hAe,hl.le,hn,hh⟩)
  obtain ⟨e,he,hAe,hl,hn,hh⟩ := foldOr J f d hAd hr
  have dex : digit (n:=n) i = fun x => J.any (fun j => f j x) := digit_set i
  refine ⟨e,extend_trans hd he,hAe,?_,hn.trans hnd,dex.symm ▸ hh⟩
  simp [J] at hl hld
  omega

def geDiv {n : ℕ} (i j : ℕ) : Signal n := fun x => decide (j ≤ wt x / 2^i)

theorem div_bit_value (a i : ℕ) :
    a / 2^i = 2*(a / 2^(i+1))+(a.testBit i).toNat := by
  have h := Nat.mod_add_div (a / 2^i) 2
  have he : (a / 2^i) / 2 = a / 2^(i+1) := by rw [Nat.div_div_eq_div_mul,pow_succ]
  rw [he] at h
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h1 : (a / 2^i) % 2 = 1 <;> simp [h1] <;> omega

theorem geDiv_even {n : ℕ} (i j : ℕ) :
    geDiv (n:=n) i (2*j) = geDiv (i+1) j := by
  funext x
  rw [Bool.eq_iff_iff]
  simp only [geDiv,decide_eq_true_eq]
  have he := div_bit_value (wt x) i
  cases hd : (wt x).testBit i
  · rw [hd] at he
    change wt x / 2^i = 2*(wt x / 2^(i+1))+0 at he
    omega
  · rw [hd] at he
    change wt x / 2^i = 2*(wt x / 2^(i+1))+1 at he
    omega

theorem geDiv_odd {n : ℕ} (i j : ℕ) :
    geDiv (n:=n) i (2*j+1) =
      fun x => geDiv (i+1) (j+1) x || (digit i x && geDiv (i+1) j x) := by
  funext x
  rw [Bool.eq_iff_iff]
  simp only [geDiv, digit,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true]
  have he := div_bit_value (wt x) i
  cases hd : (wt x).testBit i <;> simp [hd,Bool.toNat] at he ⊢ <;> omega

theorem Pred_odd {n : ℕ} (i j : ℕ) :
    Pred (geDiv (n:=n) i (2*j+1)) =
      fun x => Pred (geDiv (i+1) (j+1)) x && (Pred (digit i) x || Pred (geDiv (i+1) j) x) := by
  rw [geDiv_odd]
  funext x
  simp [Pred,Bool.not_or,Bool.not_and]

theorem geDiv_large {n : ℕ} (i j : ℕ) (hj : n < j) :
    geDiv (n:=n) i j = fun _ => false := by
  funext x
  have hn : wt x ≤ n := by simpa [wt] using List.count_le_length (a:=true) (l:=List.ofFn x)
  have hh := Nat.div_le_self (wt x) (2^i)
  exact decide_eq_false (by omega)

theorem quot_build {n : ℕ} (i : ℕ) (c : Code) (hc : Admissible c)
    (hW : ∀ j, Ready c (geWt (n:=n) j))
    (hQ : ∀ j, Ready c (Pred (geDiv (n:=n) (i+1) j))) :
    ∃ d, Extension c d ∧ Admissible d ∧ d.length ≤ c.length+4*(n+1)+1 ∧
      notCount d = notCount c+1 ∧ Ready d (Pred (digit (n:=n) i)) ∧
      ∀ j, Ready d (Pred (geDiv (n:=n) i j)) := by
  obtain ⟨d,hd,hAd,hld,hnd,hDigit⟩ := digit_gate i c hc hW hQ
  obtain ⟨e,he,hAe,hle,hne,hneg⟩ := addNot hAd hDigit
  let f (j : ℕ) : Signal n := Pred (geDiv i j)
  have mk (j : ℕ) (_ : j ∈ List.range (n+1)) (d' : Code) (hE : Extension e d') (hAd' : Admissible d') :
      ∃ q, Extension d' q ∧ Admissible q ∧ q.length ≤ d'.length+2 ∧
        notCount q = notCount d' ∧ Ready q (f j) := by
    have hs := extend_trans hd (extend_trans he hE)
    by_cases hj : j % 2 = 0
    · have hh : j = 2*(j/2) := by omega
      have hpos := keep hs (hQ (j/2))
      have hEq : f j = Pred (geDiv (i+1) (j/2)) :=
        congrArg Pred ((congrArg (geDiv i) hh).trans (geDiv_even i (j/2)))
      exact ⟨d',extend_refl _,hAd',by omega,rfl,hEq.symm ▸ hpos⟩
    · let j0 := j/2
      have hh : j = 2*j0+1 := by dsimp [j0]; omega
      have ha := keep hs (hQ j0)
      have hb := keep hs (hQ (j0+1))
      have hm := keep hE hneg
      obtain ⟨d0,hd0,hAd0,hld0,hnd0,hv⟩ := addOr hAd' hm ha
      obtain ⟨d1,hd1,hAd1,hld1,hnd1,hw⟩ := addAnd hAd0 (keep hd0 hb) hv
      have hEq : f j = fun x => Pred (geDiv (i+1) (j0+1)) x &&
          (Pred (digit i) x || Pred (geDiv (i+1) j0) x) :=
        (congrArg (fun j => Pred (geDiv i j)) hh).trans (Pred_odd i j0)
      exact ⟨d1,extend_trans hd0 hd1,hAd1,by omega,hnd1.trans hnd0,hEq.symm ▸ hw⟩
  obtain ⟨q,hq,hAq,hlq,hnq,hr⟩ := buildEachA (List.range (n+1)) f 2 e hAe mk
  simp only [List.length_range] at hlq
  refine ⟨q,extend_trans hd (extend_trans he hq),hAq,by omega,by omega,keep hq hneg,?_⟩
  intro j
  by_cases hj : j ≤ n
  · exact hr j (List.mem_range.mpr (by omega))
  · rw [geDiv_large i j (by omega)]
    have hh : Pred (fun _ : Fin n → Bool => false) = (fun _ => true) := rfl
    rw [hh,← show geWt (n:=n) 0 = (fun _ => true) by funext x; simp [geWt]]
    exact keep (extend_trans hd (extend_trans he hq)) (hW 0)

theorem quot_all {n : ℕ} (l : ℕ) (cap : ∀ x : Fin n → Bool, wt x < 2^l) :
    ∃ c : Code, Admissible c ∧ c.length ≤ 2*n*n+1+l*(4*(n+1)+1) ∧ notCount c=l ∧
      (∀ j, Ready c (geWt (n:=n) j)) ∧ ∀ j, Ready c (Pred (geDiv (n:=n) 0 j)) := by
  obtain ⟨c,hc,hL,hN,hW⟩ := initial (n:=n)
  have hstart : ∀ j, Ready c (Pred (geDiv (n:=n) l j)) := by
    intro j
    have hzero (x : Fin n → Bool) : wt x / 2^l = 0 := Nat.div_eq_of_lt (cap x)
    let a : Bool := decide (j ≠ 0)
    have hh : Pred (geDiv (n:=n) l j) = fun _ => a := by
      funext x
      simp [Pred,geDiv,hzero,a]
    rw [hh]
    by_cases hj : j=0
    · simpa [a,hj] using (off (n:=n) c)
    · have hv : geWt (n:=n) 0 = fun _ => true := by funext x; simp [geWt]
      simpa [a,hj,hv] using hW 0
  have aux (b : ℕ) (hb : b ≤ l) :
      ∃ d, Admissible d ∧ d.length ≤ c.length+b*(4*(n+1)+1) ∧ notCount d=b ∧
        (∀ j, Ready d (geWt (n:=n) j)) ∧ ∀ j, Ready d (Pred (geDiv (n:=n) (l-b) j)) := by
    induction b with
    | zero => exact ⟨c,hc,by simp,hN,hW,by simpa using hstart⟩
    | succ b ih =>
      obtain ⟨d,hd,hl,hn,hW',hQ⟩ := ih (by omega)
      let i := l-(b+1)
      have hi : l-b=i+1 := by dsimp [i]; omega
      rw [hi] at hQ
      obtain ⟨e,he,hAe,hLe,hNe,_,hQ'⟩ := quot_build i d hd hW' hQ
      refine ⟨e,hAe,?_,by omega,fun j => keep he (hW' j),hQ'⟩
      rw [Nat.succ_mul]
      omega
  obtain ⟨d,hd,hl,hn,hW,hQ⟩ := aux l le_rfl
  rw [Nat.sub_self] at hQ
  exact ⟨d,hd,by omega,hn,hW,hQ⟩

theorem wt_cap {n : ℕ} (x : Fin n → Bool) : wt x < 2^(Nat.clog 2 (n+1)) := by
  have h := Nat.le_pow_clog (b:=2) (by decide) (n+1)
  have ht : wt x ≤ n := by simpa [wt] using List.count_le_length (a:=true) (l:=List.ofFn x)
  omega

theorem inputDual {n : ℕ} (c : Code) (hc : Admissible c)
    (hW : ∀ j, Ready c (geWt (n:=n) j))
    (hQ : ∀ j, Ready c (Pred (geDiv (n:=n) 0 j))) :
    ∃ d, Extension c d ∧ Admissible d ∧ d.length ≤ c.length+n*(2*(n+1)+2*n*n) ∧
      notCount d = notCount c ∧ ∀ i : Fin n, Ready d (fun x : Fin n → Bool => !x i) := by
  have not_ge (j : ℕ) : Ready c (Pred (geWt (n:=n) j)) := by
    have he : geDiv (n:=n) 0 j = geWt j := by funext x; simp [geDiv,geWt]
    simpa only [he] using hQ j
  let recipe (i : Fin n) (j : ℕ) : Signal n := fun x =>
    decide (j ≤ ((List.ofFn (fun a : Fin n => if a=i then false else x a))).count true) &&
      !(geWt (j+1) x)
  have count_remove (i : Fin n) (x : Fin n → Bool) :
      wt x = ((List.ofFn (fun a : Fin n => if a=i then false else x a))).count true + (x i).toNat := by
    rw [wt,count_as_sum,count_as_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [ite_true]
    change (x i).toNat + _ = (0:ℕ) + _ + (x i).toNat
    have he :
        (∑ a ∈ (Finset.univ : Finset (Fin n)).erase i, (if a=i then false else x a).toNat) =
        ∑ a ∈ (Finset.univ : Finset (Fin n)).erase i, (x a).toNat := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [(Finset.mem_erase.mp ha).1]
    rw [he,zero_add,Nat.add_comm]
  have eq (i : Fin n) : (fun x : Fin n → Bool => !x i) =
      fun x => (List.range (n+1)).any (fun j => recipe i j x) := by
    funext x
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true,List.mem_range,recipe,Bool.and_eq_true,geWt,
      decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,not_le]
    have hh := count_remove i x
    have ht : wt x ≤ n := by simpa [wt] using List.count_le_length (a:=true) (l:=List.ofFn x)
    cases hx : x i
    · rw [hx] at hh
      change wt x = _ + 0 at hh
      exact ⟨fun _ => ⟨wt x,by omega,by omega,by omega⟩,fun _ => rfl⟩
    · rw [hx] at hh
      change wt x = _ + 1 at hh
      constructor
      · intro h
        cases h
      · rintro ⟨j,_,hl,hr⟩
        omega
  have make (i : Fin n) (_ : i ∈ List.finRange n) (d : Code) (hd : Extension c d) (hAd : Admissible d) :
      ∃ e, Extension d e ∧ Admissible e ∧ e.length ≤ d.length+(2*(n+1)+2*n*n) ∧
        notCount e = notCount d ∧ Ready e (fun x : Fin n → Bool => !x i) := by
    let fs : List (Signal n) := List.ofFn (fun a : Fin n => fun x => if a=i then false else x a)
    have hfs : ∀ f ∈ fs, Ready d f := by
      intro f hf
      obtain ⟨a,ha⟩ := List.mem_ofFn.mp hf
      rw [← ha]
      by_cases e : a=i
      · simpa [e] using off (n:=n) d
      · simp only [e,ite_false]
        have hf' := input (n:=n) d a.val
        have hget : (fun x : Fin n → Bool => (List.ofFn x).getD a.val false) = fun x => x a := by
          funext x
          rw [List.getD_eq_getElem _ _ (by simpa using a.isLt),List.getElem_ofFn]
        rw [hget] at hf'
        exact hf'
    obtain ⟨d',he,hAd',hl,hn,hthr⟩ := buildThresholdsA fs n d hAd hfs
    have hf1 (j : ℕ) (hj : j < n+1) :
        Ready d' (fun x => decide (j ≤ ((List.ofFn (fun a : Fin n => if a=i then false else x a))).count true)) := by
      by_cases j0 : j=0
      · subst j
        have heq : (fun x : Fin n → Bool => decide (0 ≤ ((List.ofFn (fun a : Fin n => if a=i then false else x a))).count true)) =
            geWt (n:=n) 0 := by funext x; simp [geWt]
        exact heq.symm ▸ keep (extend_trans hd he) (hW 0)
      · have h1 := hthr (j-1) (by omega)
        rw [show j-1+1=j by omega] at h1
        have heq : threshold fs j =
            (fun x : Fin n → Bool => decide (j ≤ ((List.ofFn (fun a : Fin n => if a=i then false else x a))).count true)) := by
          funext x
          have hm : fs.map (fun f => f x) = List.ofFn (fun a : Fin n => if a=i then false else x a) := by
            rw [show fs = List.ofFn (fun a : Fin n => fun z => if a=i then false else z a) from rfl,List.map_ofFn]
            rfl
          change decide (j ≤ (fs.map (fun f => f x)).count true) = _
          rw [hm]
        exact heq ▸ h1
    have mk (j : ℕ) (hj : j ∈ List.range (n+1)) (a : Code) (ha : Extension d' a) (hA : Admissible a) :
        ∃ b, Extension a b ∧ Admissible b ∧ b.length ≤ a.length+1 ∧ notCount b=notCount a ∧
          Ready b (recipe i j) := by
      obtain ⟨b,hb,hB,hL,hN,hR⟩ := addAnd hA (keep ha (hf1 j (List.mem_range.mp hj)))
        (keep (extend_trans hd (extend_trans he ha)) (not_ge (j+1)))
      exact ⟨b,hb,hB,hL.le,hN,hR⟩
    obtain ⟨a,ha,hAa,haL,haN,haR⟩ := buildEachA (List.range (n+1)) (recipe i) 1 d' hAd' mk
    obtain ⟨b,hb,hAb,hbL,hbN,hbR⟩ := foldOr (List.range (n+1)) (recipe i) a hAa haR
    have hfsL : fs.length = n := by simp [fs]
    rw [hfsL] at hl
    simp only [List.length_range,Nat.mul_one] at haL hbL
    exact ⟨b,extend_trans he (extend_trans ha hb),hAb,by omega,hbN.trans (haN.trans hn),(eq i).symm ▸ hbR⟩
  obtain ⟨d,hd,hAd,hl,hn,hr⟩ := buildEachA (List.finRange n) (fun i : Fin n => fun x : Fin n → Bool => !x i) _ c hc make
  exact ⟨d,hd,hAd,by simpa using hl,hn,fun i => hr i (List.mem_finRange i)⟩

end PEqualNP.Outside.L_clb_451_aux

namespace PEqualNP.Outside.L_clb_451_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def both {n : ℕ} (c : Code) (f : Signal n) : Prop := Ready c f ∧ Ready c (Pred f)

theorem both_keep {n : ℕ} {c d : Code} (h : Extension c d) {f : Signal n} (hf : both c f) :
    both d f := ⟨keep h hf.1,keep h hf.2⟩

theorem both_true {n : ℕ} {c : Code} (hc : Admissible c) :
    ∃ d, Extension c d ∧ Admissible d ∧ d.length = c.length+1 ∧ notCount d=notCount c ∧
      both d (fun _ : Fin n → Bool => true) ∧ both d (fun _ : Fin n → Bool => false) := by
  obtain ⟨d,hd,hAd,hL,hN,hT⟩ := addTrue (n:=n) hc
  exact ⟨d,hd,hAd,hL,hN,⟨hT,off d⟩,⟨off d,hT⟩⟩

theorem both_not {n : ℕ} {c : Code} {f : Signal n} (hf : both c f) : both c (Pred f) := by
  refine ⟨hf.2,?_⟩
  have h : Pred (Pred f) = f := by funext x; simp [Pred]
  exact h.symm ▸ hf.1

theorem both_bin {n : ℕ} {c : Code} (hc : Admissible c) {f g : Signal n}
    (hf : both c f) (hg : both c g) (a : Bool) :
    ∃ d, Extension c d ∧ Admissible d ∧ d.length = c.length+2 ∧ notCount d=notCount c ∧
      both d (fun x => if a then f x && g x else f x || g x) := by
  obtain ⟨d,hd,hAd,hld,hnd,hF⟩ := addMono hc hf.1 hg.1 a
  obtain ⟨e,he,hAe,hle,hne,hG⟩ := addMono hAd (keep hd hf.2) (keep hd hg.2) (!a)
  have eq : Pred (fun x => if a then f x && g x else f x || g x) =
      fun x => if !a then Pred f x && Pred g x else Pred f x || Pred g x := by
    funext x
    cases a <;> simp [Pred,Bool.not_and,Bool.not_or]
  exact ⟨e,extend_trans hd he,hAe,by omega,hne.trans hnd,⟨keep he hF,eq.symm ▸ hG⟩⟩

theorem pair_for_gate {n : ℕ} (c : Code) (hc : Admissible c) (F : ℕ → Signal n)
    (hF : ∀ j, both c (F j)) (g : Gate)
    (hop : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hlen : g.inputs.length ≤ 2) :
    ∃ d, Extension c d ∧ Admissible d ∧ d.length ≤ c.length+2 ∧ notCount d=notCount c ∧
      both d (fun x => g.op.eval (g.inputs.map fun i => F i x)) := by
  cases g with
  | mk op ins =>
    obtain rfl | rfl | rfl := hop
    · rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k,rest⟩⟩⟩
      · obtain ⟨d,hd,hAd,hL,hN,ht,_⟩ := both_true (n:=n) hc
        exact ⟨d,hd,hAd,by omega,hN,ht⟩
      · exact ⟨c,extend_refl _,hc,by omega,rfl,by simpa [GateOp.eval] using hF i⟩
      · obtain ⟨d,hd,hAd,hL,hN,hfg⟩ := both_bin hc (hF i) (hF j) true
        exact ⟨d,hd,hAd,hL.le,hN,by simpa [GateOp.eval] using hfg⟩
      · simp at hlen
    · rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k,rest⟩⟩⟩
      · obtain ⟨d,hd,hAd,hL,hN,_,hf⟩ := both_true (n:=n) hc
        exact ⟨d,hd,hAd,by omega,hN,hf⟩
      · exact ⟨c,extend_refl _,hc,by omega,rfl,by simpa [GateOp.eval] using hF i⟩
      · obtain ⟨d,hd,hAd,hL,hN,hfg⟩ := both_bin hc (hF i) (hF j) false
        exact ⟨d,hd,hAd,hL.le,hN,by simpa [GateOp.eval] using hfg⟩
      · simp at hlen
    · cases ins with
      | nil =>
        obtain ⟨d,hd,hAd,hL,hN,ht,_⟩ := both_true (n:=n) hc
        exact ⟨d,hd,hAd,by omega,hN,ht⟩
      | cons i is =>
        refine ⟨c,extend_refl _,hc,by omega,rfl,?_⟩
        change both c (Pred (F i))
        exact both_not (hF i)

theorem dual_run {n : ℕ} (gs : Code) (w : (Fin n → Bool) → List Bool)
    (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (len : ℕ) (hw : ∀ x, (w x).length = len) (c : Code) (hc : Admissible c)
    (h : ∀ j, both c (fun x => (w x).getD j false)) :
    ∃ d, Extension c d ∧ Admissible d ∧ d.length ≤ c.length+2*gs.length ∧ notCount d=notCount c ∧
      ∀ j, both d (fun x => (run gs (w x)).getD j false) := by
  induction gs generalizing c len w with
  | nil => exact ⟨c,extend_refl _,hc,by simp,rfl,h⟩
  | cons g gs ih =>
    let f : Signal n := fun x => g.op.eval (g.inputs.map (fun i => (w x).getD i false))
    let w' := fun x => w x ++ [f x]
    have hh := hg g (by simp)
    obtain ⟨d,hd,hAd,hL,hN,hF⟩ := pair_for_gate c hc (fun i x => (w x).getD i false) h g hh.1 hh.2
    have hnew : ∀ j, both d (fun x => (w' x).getD j false) := by
      intro j
      by_cases hj : j < len
      · have he : (fun x => (w' x).getD j false) = fun x => (w x).getD j false := by
          funext x
          apply List.getD_append
          simpa [hw] using hj
        exact he.symm ▸ both_keep hd (h j)
      · by_cases hje : j=len
        · have he : (fun x => (w' x).getD j false) = f := by
            funext x
            exact append_out _ _ _ (hje.trans (hw x).symm)
          exact he.symm ▸ hF
        · have he : (fun x => (w' x).getD j false) = fun _ => false := by
            funext x
            apply List.getD_eq_default
            simp [w',hw]
            omega
          have hdget : (fun x => (w x).getD j false) = fun _ => false := by
            funext x
            apply List.getD_eq_default
            rw [hw]
            omega
          rw [he,← hdget]
          exact both_keep hd (h j)
    have hw' : ∀ x, (w' x).length = len+1 := by simp [w',hw]
    obtain ⟨e,he,hAe,heL,heN,hE⟩ := ih w'
      (fun g h => hg g (List.mem_cons_of_mem _ h)) (len+1) hw' d hAd hnew
    refine ⟨e,extend_trans hd he,hAe,?_,heN.trans hN,hE⟩
    simp only [List.length_cons]
    omega

theorem dual_inputs {n : ℕ} (d : Code) (hd : Admissible d)
    (hD : ∀ i : Fin n, Ready d (fun x : Fin n → Bool => !x i))
    (ht : Ready d (fun _ : Fin n → Bool => true)) :
    ∀ j, both d (fun x : Fin n → Bool => (List.ofFn x).getD j false) := by
  intro j
  refine ⟨input d j,?_⟩
  by_cases hj : j < n
  · have he : (fun x : Fin n → Bool => (List.ofFn x).getD j false) = fun x => x ⟨j,hj⟩ := by
      funext x
      rw [List.getD_eq_getElem _ _ (by simpa),List.getElem_ofFn]
    rw [he]
    exact hD _
  · have he : Pred (fun x : Fin n → Bool => (List.ofFn x).getD j false) = fun _ => true := by
      funext x
      rw [Pred,List.getD_eq_default _ _ (by simp; omega)]
      rfl
    exact he.symm ▸ ht

theorem finishA {n : ℕ} (c : Code) (hc : Admissible c) (f : Signal n) (hf : Ready c f) :
    ∃ C : Circuit, FanInTwo C ∧ C.size=c.length ∧ notCount C.gates=notCount c ∧
      ∀ x, C.eval (List.ofFn x)=f x := by
  obtain ⟨p,_,hp⟩ := hf
  refine ⟨⟨c,p.getD (n+c.length)⟩,hc,rfl,rfl,fun x => ?_⟩
  change (run c (List.ofFn x)).getD (p.getD (n+c.length)) false = f x
  rw [← hp x]
  cases p with
  | some _ => rfl
  | none => exact List.getD_eq_default _ _ (by simp [run_length])

def overhead (n : ℕ) := 2*n*n+1+(n+1)*(4*(n+1)+1)+n*(2*(n+1)+2*n*n)

theorem run_compact (n : ℕ) (C : Circuit) (hC : FanInTwo C) :
    ∃ D : Circuit, FanInTwo D ∧ D.size ≤ overhead n+2*C.size ∧
      notCount D.gates ≤ Nat.clog 2 (n+1) ∧
      ∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn x) := by
  let l := Nat.clog 2 (n+1)
  obtain ⟨a,hAa,hLa,hNa,hWt,hQ⟩ := quot_all (n:=n) l wt_cap
  obtain ⟨b,hb,hAb,hLb,hNb,hD⟩ := inputDual a hAa hWt hQ
  have hT : geWt (n:=n) 0 = fun _ => true := by
    funext x
    simp [geWt]
  have hTrue : Ready b (fun _ : Fin n → Bool => true) := hT ▸ keep hb (hWt 0)
  have hg : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g hg => ⟨by simpa using (hC g hg).1,(hC g hg).2⟩
  obtain ⟨c,hc,hAc,hLc,hNc,hAll⟩ := dual_run C.gates List.ofFn hg n (by simp) b hAb (dual_inputs b hAb hD hTrue)
  obtain ⟨D,hD,hLD,hND,hEval⟩ := finishA c hAc _
    (hAll C.output).1
  have hp : n+1 ≤ (2:ℕ)^(n+1) := Nat.lt_two_pow_self.le
  have hl : l ≤ n+1 := Nat.clog_le_of_le_pow hp
  have hLarge := Nat.mul_le_mul_right (4*(n+1)+1) hl
  refine ⟨D,hD,?_,?_,hEval⟩
  · rw [hLD]
    dsimp [overhead]
    change _ ≤ 2*n*n+1+(n+1)*(4*(n+1)+1)+n*(2*(n+1)+2*n*n)+2*C.gates.length
    omega
  · omega

theorem overhead_le (n : ℕ) : overhead n ≤ 18*(n+1)^3 := by
  unfold overhead
  nlinarith [sq_nonneg (n:ℤ),show 0 ≤ (n:ℤ)^3 by positivity]

theorem compact_decides (n : ℕ) (C : Circuit) (hC : FanInTwo C) (L : Language Bool)
    (hCL : C.Decides L n) :
    ∃ D : Circuit, FanInTwo D ∧ D.size ≤ 18*(n+1)^3+2*C.size ∧
      notCount D.gates ≤ Nat.clog 2 (n+1) ∧ D.Decides L n := by
  obtain ⟨D,hD,hDS,hDN,hDe⟩ := run_compact n C hC
  refine ⟨D,hD,hDS.trans (Nat.add_le_add_right (overhead_le n) _),hDN,?_⟩
  intro x hx
  subst n
  have he (xs : List Bool) : (List.ofFn xs.get) = xs := List.ofFn_get xs
  have hh := hDe x.get
  rw [he] at hh
  rw [hh]
  exact hCL x rfl

end PEqualNP.Outside.L_clb_451_aux

theorem PEqualNP.Outside.L_clb_451 :
    (∃ L ∈ PEqualNP.Library.NP, ∀ p : Polynomial ℕ, ∃ n : ℕ,
   ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
     (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ Nat.clog 2 (n + 1) →
     C.size ≤ p.eval n → ¬ C.Decides L n) →
  PEqualNP.Library.P ≠ PEqualNP.Library.NP := by
  rintro ⟨L,hL,hard⟩ he
  have hP : L ∈ PEqualNP.Library.P := he ▸ hL
  obtain ⟨p,hp⟩ := L_clb_451_aux.P_poly hP
  let q : Polynomial ℕ := Polynomial.C 18 * (Polynomial.X+1)^3+Polynomial.C 2*p
  obtain ⟨n,hn⟩ := hard q
  obtain ⟨C,hC,hsize,hdec⟩ := hp n
  obtain ⟨D,hD,hDsize,hnots,hDdec⟩ := L_clb_451_aux.compact_decides n C hC L hdec
  have hBound : D.size ≤ q.eval n := by
    have he : q.eval n = 18*(n+1)^3+2*p.eval n := by simp [q]
    exact hDsize.trans (he.symm ▸ Nat.add_le_add_left (Nat.mul_le_mul_left _ hsize) _)
  exact hn D hD hnots hBound hDdec
