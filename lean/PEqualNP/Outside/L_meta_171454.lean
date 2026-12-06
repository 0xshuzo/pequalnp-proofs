import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171454_aux

theorem P_iff : ∀ L : Language Bool, L ∈ PEqualNP.Library.P ↔
    ∃ p : Polynomial ℕ, L ∈ PEqualNP.Library.DTIME (fun n : ℕ => Polynomial.eval n p) := by
  intro L
  constructor
  · rintro ⟨f, hf, ⟨c⟩⟩
    exact ⟨c.time, f, hf, c.toTM2ComputableInTime, fun n => le_rfl⟩
  · rintro ⟨p, f, hf, c, hc⟩
    refine ⟨f, hf, ⟨⟨c.toTM2ComputableAux, p, fun a => ?_⟩⟩⟩
    exact ⟨(c.outputsFun a).toEvalsTo, (c.outputsFun a).steps_le_m.trans (hc _)⟩

end PEqualNP.Outside.L_meta_171454_aux

namespace PEqualNP.Outside.L_meta_171454_aux.Tableau

open PEqualNP.CircuitLowerBounds

inductive Ex (α : Type) where
  | var : α → Ex α
  | const : Bool → Ex α
  | not : Ex α → Ex α
  | and : Ex α → Ex α → Ex α
  | or : Ex α → Ex α → Ex α

namespace Ex

variable {α β : Type}

def eval (ρ : α → Bool) : Ex α → Bool
  | var a => ρ a
  | const b => b
  | not e => !(eval ρ e)
  | and e f => eval ρ e && eval ρ f
  | or e f => eval ρ e || eval ρ f

def size : Ex α → ℕ
  | var _ => 1
  | const _ => 1
  | not e => size e + 1
  | and e f => size e + size f + 1
  | or e f => size e + size f + 1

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

def Rep {α : Type} (W : List Bool) (w : α → ℕ) (ρ : α → Bool) : Prop :=
  ∀ a, w a < W.length ∧ W.getD (w a) false = ρ a

theorem rep_run {α : Type} {W : List Bool} {w : α → ℕ} {ρ : α → Bool} (h : Rep W w ρ)
    (gs : List Gate) : Rep (run gs W) w ρ := by
  intro a
  refine ⟨?_, ?_⟩
  · rw [length_run]; have := (h a).1; omega
  · rw [getD_run _ _ _ (h a).1]; exact (h a).2

def Basic (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

section compile

variable {α : Type} (w : α → ℕ)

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

end PEqualNP.Outside.L_meta_171454_aux.Tableau

namespace PEqualNP.Outside.L_meta_171454_aux.Machines

open Turing

theorem iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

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

end PEqualNP.Outside.L_meta_171454_aux.Machines

open Turing

namespace PEqualNP.Outside.L_meta_171454_aux.Enum

section tr

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
  {K' : Type} [DecidableEq K'] {G Λ' σ' : Type}
  (eK : K ≃ K') (eΛ : Λ → Λ') (eσ : σ ≃ σ') (π : (Σ k, Γ k) → G) (ι : ∀ k, G → Option (Γ k))

def tr : TM2.Stmt Γ Λ σ → TM2.Stmt (fun _ : K' => G) Λ' σ'
  | .push k f q => .push (eK k) (fun v => π ⟨k, f (eσ.symm v)⟩) (tr q)
  | .peek k f q => .peek (eK k) (fun v o => eσ (f (eσ.symm v) (o.bind (ι k)))) (tr q)
  | .pop k f q => .pop (eK k) (fun v o => eσ (f (eσ.symm v) (o.bind (ι k)))) (tr q)
  | .load a q => .load (fun v => eσ (a (eσ.symm v))) (tr q)
  | .branch f q₁ q₂ => .branch (fun v => f (eσ.symm v)) (tr q₁) (tr q₂)
  | .goto f => .goto (fun v => eΛ (f (eσ.symm v)))
  | .halt => .halt

def mapS (S : ∀ k, List (Γ k)) : K' → List G :=
  fun k' => (S (eK.symm k')).map (fun s => π ⟨eK.symm k', s⟩)

def mapC (c : TM2.Cfg Γ Λ σ) : TM2.Cfg (fun _ : K' => G) Λ' σ' :=
  ⟨c.l.map eΛ, eσ c.var, mapS eK π c.stk⟩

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

end PEqualNP.Outside.L_meta_171454_aux.Enum

open Turing

namespace PEqualNP.Outside.L_meta_171454_aux.Tableau

section stmt

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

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

open PEqualNP.Outside.L_meta_171454_aux.Enum in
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
      rw [e, PEqualNP.Outside.L_meta_171454_aux.Machines.iterate_none] at hab
      exact absurd hab (by simp)
    | some c =>
      have e : flip bind (TM2.step M) (some a) = some c := hfa
      rw [e] at hab
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Function.iterate_succ_apply, stepT_of_step M a c hfa]
      exact ih c b hab hb m' (by omega)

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

end PEqualNP.Outside.L_meta_171454_aux.Tableau

open Turing

namespace PEqualNP.Outside.L_meta_171454_aux.Tableau

open PEqualNP.Outside.L_meta_171454_aux.Enum
open Classical

section enc

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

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

abbrev Idx (Λ σ : Type) (T : Set (Σ k, Γ k)) (H : ℕ) : Type :=
  Option Λ ⊕ σ ⊕ (K × Fin H × T) ⊕ (K × Fin H)

abbrev Wix (Λ σ : Type) (T : Set (Σ k, Γ k)) (d : ℕ) : Type :=
  Option Λ ⊕ σ ⊕ (K × Fin d × T)

variable (T : Set (Σ k, Γ k)) (H d : ℕ)

noncomputable def enc (c : TM2.Cfg Γ Λ σ) : Idx Λ σ T H → Bool
  | .inl l => decide (c.l = l)
  | .inr (.inl s) => decide (c.var = s)
  | .inr (.inr (.inl (k, i, g))) => symBit k ((c.stk k).reverse[i.1]?) g
  | .inr (.inr (.inr (k, i))) => decide (i.1 < (c.stk k).length)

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

variable (M : Λ → TM2.Stmt Γ Λ σ)

def newTop (l : Λ) (c : TM2.Cfg Γ Λ σ) (k : K) : List (Γ k) :=
  (TM2.stepAux (M l) c.var (fun k => (c.stk k).take d)).stk k

theorem stepT_some (hd : ∀ l, pops (M l) ≤ d) (c : TM2.Cfg Γ Λ σ) (l : Λ) (hl : c.l = some l) :
    stepT M c = ⟨(TM2.stepAux (M l) c.var (fun k => (c.stk k).take d)).l,
      (TM2.stepAux (M l) c.var (fun k => (c.stk k).take d)).var,
      fun k => newTop d M l c k ++ (c.stk k).drop d⟩ := by
  simp only [stepT, hl]
  exact stepAux_take (M l) d (hd l) c.var c.stk

theorem newTop_length (p : ℕ) (hp : ∀ l, PEqualNP.Outside.L_meta_171454_aux.Machines.pushes (M l) ≤ p)
    (l : Λ) (c : TM2.Cfg Γ Λ σ) (k : K) :
    (newTop d M l c k).length ≤ min (c.stk k).length d + p := by
  have h1 := PEqualNP.Outside.L_meta_171454_aux.Machines.stepAux_length (M l) c.var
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

def rad : ℕ := d + p + 1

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
    (hp : ∀ l, PEqualNP.Outside.L_meta_171454_aux.Machines.pushes (M l) ≤ p) (c c' : TM2.Cfg Γ Λ σ) (k : K) (i : ℕ)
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

end PEqualNP.Outside.L_meta_171454_aux.Tableau

open Turing

namespace PEqualNP.Outside.L_meta_171454_aux.Tableau

open PEqualNP.Outside.L_meta_171454_aux.Enum
open Classical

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

def Bounded (c : TM2.Cfg Γ Λ σ) : Prop := ∀ k, (c.stk k).length ≤ H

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

noncomputable def CB : ℕ :=
  7 * 2 ^ (Fintype.card (Wix Λ σ T d) + 2 * rad d p + Fintype.card T)

theorem exists_eB (M : Λ → TM2.Stmt Γ Λ σ) (hd : ∀ l, pops (M l) ≤ d)
    (hp : ∀ l, PEqualNP.Outside.L_meta_171454_aux.Machines.pushes (M l) ≤ p) :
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
    (hp : ∀ l, PEqualNP.Outside.L_meta_171454_aux.Machines.pushes (M l) ≤ p) :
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

end PEqualNP.Outside.L_meta_171454_aux.Tableau

open Turing

namespace PEqualNP.Outside.L_meta_171454_aux.Tableau

open PEqualNP.Outside.L_meta_171454_aux.Enum
open Classical

section run

variable {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ σ : Type} [Fintype Λ]
  [Fintype σ] (T : Set (Σ k, Γ k)) [Fintype T] (H d p : ℕ)
  (k₀ : K) (main : Λ) (s0 : σ) (ι : Bool → Γ k₀)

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
    (hp : ∀ l, PEqualNP.Outside.L_meta_171454_aux.Machines.pushes (M l) ≤ p) (c : TM2.Cfg Γ Λ σ) (k : K) :
    ((stepT M c).stk k).length ≤ (c.stk k).length + p := by
  cases hl : c.l with
  | none => rw [stepT_none M c hl]; omega
  | some l =>
    simp only [stepT, hl]
    exact (PEqualNP.Outside.L_meta_171454_aux.Machines.stepAux_length _ _ _ _).trans (by have := hp l; omega)

theorem stepT_good (M : Λ → TM2.Stmt Γ Λ σ) (hT : ∀ l, pushSet (M l) ⊆ T) (c : TM2.Cfg Γ Λ σ)
    (hc : Good T c.stk) : Good T (stepT M c).stk := by
  cases hl : c.l with
  | none => rw [stepT_none M c hl]; exact hc
  | some l =>
    simp only [stepT, hl]
    exact good_stepAux T (M l) (hT l) c.var c.stk hc

theorem run_bits (M : Λ → TM2.Stmt Γ Λ σ) (hd : ∀ l, pops (M l) ≤ d)
    (hp : ∀ l, PEqualNP.Outside.L_meta_171454_aux.Machines.pushes (M l) ≤ p) (hT : ∀ l, pushSet (M l) ⊆ T)
    (hι : ∀ b, (⟨k₀, ι b⟩ : Σ k, Γ k) ∈ T) (n tt : ℕ) (hH : n + p * tt ≤ H) :
    ∃ F : (Fin n → Bool) → (Idx Λ σ T H → Bool),
      Sim F (Fintype.card (Idx (K := K) Λ σ T H) * 14 +
        tt * (Fintype.card (Idx (K := K) Λ σ T H ⊕ Wix (K := K) Λ σ T d) * (7 * H + 1) +
          Fintype.card (Idx (K := K) Λ σ T H) * CB (Λ := Λ) (σ := σ) T d p)) ∧
      ∀ ρ, F ρ = enc T H ((stepT M)^[tt] (initCfg k₀ main s0 ι ρ)) := by
  obtain ⟨FI, hI, eI⟩ := sim_init T H k₀ main s0 ι n
  obtain ⟨stepSimulation, hS, eS⟩ := sim_step T H d p M hd hp
  refine ⟨fun ρ => stepSimulation^[tt] (FI ρ), sim_comp hI (sim_iter hS tt), fun ρ => ?_⟩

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

end PEqualNP.Outside.L_meta_171454_aux.Tableau

open Turing

namespace PEqualNP.Outside.L_meta_171454_aux.Tableau

open PEqualNP.Outside.L_meta_171454_aux.Enum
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
  let p : ℕ := PEqualNP.Outside.L_meta_171454_aux.Machines.maxPush tm
  have hd : ∀ l, pops (tm.m l) ≤ d := fun l =>
    Finset.le_sup (f := fun l => pops (tm.m l)) (Finset.mem_univ l)
  have hp : ∀ l, PEqualNP.Outside.L_meta_171454_aux.Machines.pushes (tm.m l) ≤ p := fun l =>
    Finset.le_sup (f := fun l => PEqualNP.Outside.L_meta_171454_aux.Machines.pushes (tm.m l)) (Finset.mem_univ l)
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
  ·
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
  ·
    intro x hx
    subst hx
    let ρ : Fin x.length → Bool := fun i => x[i.1]
    have hrep : Rep x (fun i : Fin x.length => i.1) ρ := by
      intro i
      refine ⟨i.2, ?_⟩
      simp [ρ, List.getD_eq_getElem?_getD]
    have hout := (hsem x ρ rfl hrep oIdx).2
    rw [eF] at hout

    have hrun := cm.outputsFun x
    obtain ⟨⟨s, hs⟩, hsm⟩ := hrun
    have hinit : initList tm (List.map cm.inputAlphabet.invFun x) =
        initCfg tm.k₀ tm.main tm.initialState ι ρ := by
      rw [PEqualNP.Outside.L_meta_171454_aux.Machines.initList_eq]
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
    simp only [oIdx, enc, PEqualNP.Outside.L_meta_171454_aux.Machines.haltList_eq, Function.update_self,
      List.reverse_singleton, symBit, gT, decide_eq_true_eq]
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Sigma.mk.injEq,
      heq_eq_eq, true_and]
    constructor
    · intro h; exact cm.outputAlphabet.symm.injective h
    · intro h; rw [h]

end PEqualNP.Outside.L_meta_171454_aux.Tableau

namespace PEqualNP.Outside.L_meta_171454_aux

theorem dtime_circ :
    ∀ (t : ℕ → ℕ) (L : Language Bool), L ∈ PEqualNP.Library.DTIME t → ∃ c : ℕ,
      L ∈ PEqualNP.CircuitLowerBounds.SIZE (fun n : ℕ => c * (t n + n + 1) ^ 3) :=
  fun t L hL => PEqualNP.Outside.L_meta_171454_aux.Tableau.dtime_size t L hL

end PEqualNP.Outside.L_meta_171454_aux

namespace PEqualNP.Outside.L_meta_171454_aux

theorem P_poly :
    PEqualNP.Library.P ⊆ PEqualNP.CircuitLowerBounds.PPoly := by
  intro L hL
  obtain ⟨p, hp⟩ := (PEqualNP.Outside.L_meta_171454_aux.P_iff L).mp hL
  obtain ⟨c, hc⟩ := PEqualNP.Outside.L_meta_171454_aux.dtime_circ _ L hp
  refine ⟨Polynomial.C c * (p + Polynomial.X + 1) ^ 3, ?_⟩
  have e : (fun n : ℕ => Polynomial.eval n (Polynomial.C c * (p + Polynomial.X + 1) ^ 3)) =
      fun n : ℕ => c * (Polynomial.eval n p + n + 1) ^ 3 := by
    funext n
    simp
  rw [e]
  exact hc

end PEqualNP.Outside.L_meta_171454_aux

theorem PEqualNP.Outside.L_meta_171454 : (¬ (PEqualNP.Library.NP ⊆ PEqualNP.CircuitLowerBounds.PPoly) → PEqualNP.Library.P ≠ PEqualNP.Library.NP) := by
  intro h
  intro heq
  exact h (heq ▸ PEqualNP.Outside.L_meta_171454_aux.P_poly)
