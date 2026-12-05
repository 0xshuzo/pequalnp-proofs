import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24719_aux

inductive Instr
  | push (k : ℕ) (tbl : List ℕ) (next : ℕ)
  | pop (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ)
  | peek (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ)
  | load (tbl : List ℕ) (next : ℕ)
  | branch (tbl : List ℕ) (next₁ next₂ : ℕ)
  | goto (tbl : List ℕ)
  | halt
  deriving DecidableEq, Repr

structure Cfg where
  pc : Option ℕ
  state : ℕ
  stk : List (List ℕ)
  deriving DecidableEq, Repr

def topIndex (st : List ℕ) : ℕ :=
  match st with
  | [] => 0
  | s :: _ => s + 1

def exec (i : Instr) (v : ℕ) (S : List (List ℕ)) : Cfg :=
  match i with
  | .push k tbl next => ⟨some next, v, S.set k (tbl.getD v 0 :: S.getD k [])⟩
  | .pop k tbl w next =>
    ⟨some next, tbl.getD (v * w + topIndex (S.getD k [])) 0, S.set k (S.getD k []).tail⟩
  | .peek k tbl w next => ⟨some next, tbl.getD (v * w + topIndex (S.getD k [])) 0, S⟩
  | .load tbl next => ⟨some next, tbl.getD v 0, S⟩
  | .branch tbl next₁ next₂ => ⟨some (if tbl.getD v 0 ≠ 0 then next₁ else next₂), v, S⟩
  | .goto tbl => ⟨some (tbl.getD v 0), v, S⟩
  | .halt => ⟨none, v, S⟩

def step (P : List Instr) (c : Cfg) : Cfg :=
  match c.pc with
  | none => c
  | some n =>
    match P[n]? with
    | none => ⟨none, c.state, c.stk⟩
    | some i => exec i c.state c.stk

structure Code where
  prog : List Instr
  nstk : ℕ
  pc₀ : ℕ
  state₀ : ℕ
  kin : ℕ
  kout : ℕ
  deriving DecidableEq, Repr

def Code.init (c : Code) (input : List ℕ) : Cfg :=
  ⟨some c.pc₀, c.state₀, (List.replicate c.nstk []).set c.kin input⟩

def Code.run (c : Code) (input : List ℕ) (t : ℕ) : Cfg :=
  (step c.prog)^[t] (c.init input)

def Code.outputsWithin (c : Code) (input : List ℕ) (t : ℕ) (out : List ℕ) : Prop :=
  (c.run input t).pc = none ∧ (c.run input t).stk.getD c.kout [] = out

open Turing

def symIn : Bool ⊕ Bool → ℕ
  | Sum.inl false => 0 | Sum.inl true => 1 | Sum.inr false => 2 | Sum.inr true => 3

def bitCode (b : Bool) : ℕ := if b then 1 else 0

def symOut : ℕ → Bool ⊕ Bool
  | 0 => Sum.inl false | 1 => Sum.inl true | 2 => Sum.inr false | _ => Sum.inr true

theorem symOut_symIn (x : Bool ⊕ Bool) : symOut (symIn x) = x := by
  rcases x with (_ | _) | (_ | _) <;> rfl

theorem symIn_lt (x : Bool ⊕ Bool) : symIn x < 4 := by
  rcases x with (_ | _) | (_ | _) <;> simp [symIn]

theorem bitCode_le (b : Bool) : bitCode b ≤ 1 := by
  cases b <;> simp [bitCode]

theorem step_of_pc_none (P : List Instr) (c : Cfg) (h : c.pc = none) : step P c = c := by
  unfold step; rw [h]

theorem iterate_step_of_pc_none (P : List Instr) (c : Cfg) (h : c.pc = none) (t : ℕ) :
    (step P)^[t] c = c :=
  Function.iterate_fixed (step_of_pc_none P c h) t

theorem Code.outputsWithin_mono (c : Code) (input : List ℕ) {t t' : ℕ} (h : t ≤ t')
    (out : List ℕ) : c.outputsWithin input t out → c.outputsWithin input t' out := by
  intro ho
  have hrun : c.run input t' = c.run input t := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    unfold Code.run
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact iterate_step_of_pc_none _ _ ho.1 s
  unfold Code.outputsWithin
  rw [hrun]
  exact ho

section Flatten

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

def subs : TM2.Stmt Γ Λ σ → List (TM2.Stmt Γ Λ σ)
  | .push k f q => .push k f q :: subs q
  | .peek k f q => .peek k f q :: subs q
  | .pop k f q => .pop k f q :: subs q
  | .load a q => .load a q :: subs q
  | .branch f q₁ q₂ => .branch f q₁ q₂ :: (subs q₁ ++ subs q₂)
  | .goto f => [.goto f]
  | .halt => [.halt]

theorem subs_head (q : TM2.Stmt Γ Λ σ) : ∃ t, subs q = q :: t := by
  cases q <;> (rw [subs]; exact ⟨_, rfl⟩)

def Placed (L : List (TM2.Stmt Γ Λ σ)) (p : ℕ) (q : TM2.Stmt Γ Λ σ) : Prop :=
  ∃ A B, L = A ++ subs q ++ B ∧ A.length = p

theorem Placed.get {L : List (TM2.Stmt Γ Λ σ)} {p : ℕ} {q : TM2.Stmt Γ Λ σ}
    (h : Placed L p q) : L[p]? = some q := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  obtain ⟨t, ht⟩ := subs_head q
  rw [ht]
  simp

theorem Placed.le {L : List (TM2.Stmt Γ Λ σ)} {p : ℕ} {q : TM2.Stmt Γ Λ σ}
    (h : Placed L p q) : p + (subs q).length ≤ L.length := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  simp only [List.length_append]
  omega

theorem Placed.sub {L : List (TM2.Stmt Γ Λ σ)} {p : ℕ} {q r : TM2.Stmt Γ Λ σ}
    (h : Placed L p q) (X Y : List (TM2.Stmt Γ Λ σ)) (hq : subs q = q :: (X ++ subs r ++ Y)) :
    Placed L (p + 1 + X.length) r := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  refine ⟨A ++ q :: X, Y ++ B, ?_, ?_⟩
  · rw [hq]; simp
  · simp; omega

theorem forall₂_tail {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : List.Forall₂ R l₁.tail l₂.tail := by
  cases h with
  | nil => exact List.Forall₂.nil
  | cons _ h2 => exact h2

theorem forall₂_singleton {α β : Type} {R : α → β → Prop} {l₁ : List α} {y : β}
    (h : List.Forall₂ R l₁ [y]) : ∃ s, l₁ = [s] ∧ R s y := by
  cases h with
  | cons h1 h3 => cases h3; exact ⟨_, rfl, h1⟩

theorem exists_placed (M : Λ → TM2.Stmt Γ Λ σ) (ls : List Λ) (l : Λ) (h : l ∈ ls) :
    ∃ p, Placed ((ls.map fun l => subs (M l)).flatten) p (M l) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨((s.map fun l => subs (M l)).flatten).length, (s.map fun l => subs (M l)).flatten,
    (t.map fun l => subs (M l)).flatten, by simp, rfl⟩

end Flatten

structure Env (K : Type) [DecidableEq K] (Γ : K → Type) (Λ σ : Type) where
  M : Λ → TM2.Stmt Γ Λ σ
  nσ : ℕ
  nσ_pos : 0 < nσ
  num : σ → ℕ
  σof : ℕ → σ
  σof_num : ∀ v, σof (num v) = v
  num_lt : ∀ v, num v < nσ
  nK : ℕ
  numK : K → ℕ
  numK_lt : ∀ k, numK k < nK
  numK_inj : Function.Injective numK
  L : List (TM2.Stmt Γ Λ σ)
  start : Λ → ℕ
  placed_start : ∀ l, Placed L (start l) (M l)
  k₀ : K
  inSym : ℕ → Γ k₀
  k₁ : K
  outBit : Γ k₁ → ℕ

namespace Env

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ)

def W : ℕ := 4 + E.nσ * E.L.length + 1

theorem W_pos : 0 < E.W := by unfold W; omega

def decS (s : ℕ) : Option (Σ k, Γ k) :=
  if s < 4 then some ⟨E.k₀, E.inSym s⟩
  else match E.L[(s - 4) / E.nσ]? with
    | some (.push k f _) => some ⟨k, f (E.σof ((s - 4) % E.nσ))⟩
    | _ => none

def decode (k : K) (s : ℕ) : Option (Γ k) :=
  match E.decS s with
  | some ⟨k', y⟩ => if h : k' = k then some (h ▸ y) else none
  | none => none

theorem decode_of_decS {k : K} {s : ℕ} {y : Γ k} (h : E.decS s = some ⟨k, y⟩) :
    E.decode k s = some y := by
  simp [decode, h]

theorem decode_in {s : ℕ} (h : s < 4) : E.decode E.k₀ s = some (E.inSym s) :=
  E.decode_of_decS (by simp [decS, h])

theorem decode_push {p : ℕ} {k : K} {f : σ → Γ k} {r : TM2.Stmt Γ Λ σ}
    (h : E.L[p]? = some (.push k f r)) {a : ℕ} (ha : a < E.nσ) :
    E.decode k (4 + (a + E.nσ * p)) = some (f (E.σof a)) := by
  apply E.decode_of_decS
  unfold decS
  have e : 4 + (a + E.nσ * p) - 4 = a + E.nσ * p := by omega
  have h4 : ¬ (4 + (a + E.nσ * p) < 4) := by omega
  simp only [h4, ↓reduceIte]
  rw [e, Nat.add_mul_div_left _ _ E.nσ_pos, Nat.div_eq_of_lt ha, zero_add, h,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem decode_lt {k : K} {s : ℕ} {y : Γ k} (h : E.decode k s = some y) : s + 1 < E.W := by
  by_contra hc
  unfold W at hc
  have hd : E.decS s = none := by
    unfold decS
    have h1 : E.L.length ≤ (s - 4) / E.nσ := by
      rw [Nat.le_div_iff_mul_le E.nσ_pos, Nat.mul_comm]
      omega
    have h4 : ¬ (s < 4) := by omega
    simp only [h4, ↓reduceIte]
    rw [List.getElem?_eq_none h1]
  simp [decode, hd] at h

def arg (k : K) : ℕ → Option (Γ k)
  | 0 => none
  | s + 1 => E.decode k s

theorem top_spec {k : K} {ns : List ℕ} {ys : List (Γ k)}
    (h : List.Forall₂ (fun s y => E.decode k s = some y) ns ys) :
    topIndex ns < E.W ∧ E.arg k (topIndex ns) = ys.head? := by
  cases h with
  | nil => exact ⟨E.W_pos, rfl⟩
  | cons h1 _ => exact ⟨E.decode_lt h1, by simpa [topIndex, arg] using h1⟩

def tbl1 (g : ℕ → ℕ) : List ℕ := (List.range E.nσ).map g

def tbl2 (g : ℕ → ℕ → ℕ) : List ℕ :=
  (List.range (E.nσ * E.W)).map fun i => g (i / E.W) (i % E.W)

theorem tbl1_get (g : ℕ → ℕ) {a : ℕ} (ha : a < E.nσ) : (E.tbl1 g)[a]?.getD 0 = g a := by
  simp [tbl1, ha]

theorem tbl2_get (g : ℕ → ℕ → ℕ) {a c : ℕ} (ha : a < E.nσ) (hc : c < E.W) :
    (E.tbl2 g)[a * E.W + c]?.getD 0 = g a c := by
  have hlt : a * E.W + c < E.nσ * E.W :=
    calc a * E.W + c < a * E.W + E.W := by omega
      _ = (a + 1) * E.W := by ring
      _ ≤ E.nσ * E.W := Nat.mul_le_mul_right _ ha
  have h1 : (a * E.W + c) / E.W = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ E.W_pos, Nat.div_eq_of_lt hc, zero_add]
  have h2 : (a * E.W + c) % E.W = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  simp [tbl2, hlt, h1, h2]

def pcOf : Option Λ → ℕ
  | some l => E.start l
  | none => E.L.length

def instrOf (p : ℕ) : TM2.Stmt Γ Λ σ → Instr
  | .push k _ _ => .push (E.numK k) (E.tbl1 fun a => 4 + (a + E.nσ * p)) (p + 1)
  | .peek k f _ =>
    .peek (E.numK k) (E.tbl2 fun a c => E.num (f (E.σof a) (E.arg k c))) E.W (p + 1)
  | .pop k f _ =>
    .pop (E.numK k) (E.tbl2 fun a c => E.num (f (E.σof a) (E.arg k c))) E.W (p + 1)
  | .load f _ => .load (E.tbl1 fun a => E.num (f (E.σof a))) (p + 1)
  | .branch f q₁ _ =>
    .branch (E.tbl1 fun a => if f (E.σof a) then 1 else 0) (p + 1) (p + 1 + (subs q₁).length)
  | .goto f => .goto (E.tbl1 fun a => E.start (f (E.σof a)))
  | .halt => .branch [] E.L.length E.L.length

def finTbl : List ℕ :=
  E.tbl2 fun _ c => match E.arg E.k₁ c with
    | some y => E.outBit y
    | none => 0

def P : List Instr :=
  E.L.mapIdx E.instrOf ++
    [.pop (E.numK E.k₁) E.finTbl E.W (E.L.length + 1),
     .push (E.numK E.k₁) [0, 1] (E.L.length + 2),
     .halt]

theorem step_at {p : ℕ} {q : TM2.Stmt Γ Λ σ} (h : E.L[p]? = some q) (a : ℕ)
    (T : List (List ℕ)) : step E.P ⟨some p, a, T⟩ = exec (E.instrOf p q) a T := by
  have hp : p < E.L.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  have : E.P[p]? = some (E.instrOf p q) := by
    unfold P
    rw [List.getElem?_append_left (by simpa using hp), List.getElem?_mapIdx, h]
    rfl
  simp [step, this]

theorem step_fin (i : ℕ) (I : Instr)
    (h : [Instr.pop (E.numK E.k₁) E.finTbl E.W (E.L.length + 1),
      Instr.push (E.numK E.k₁) [0, 1] (E.L.length + 2), Instr.halt][i]? = some I)
    (a : ℕ) (T : List (List ℕ)) : step E.P ⟨some (E.L.length + i), a, T⟩ = exec I a T := by
  have : E.P[E.L.length + i]? = some I := by
    unfold P
    rw [List.getElem?_append_right (by simp)]
    simpa using h
  simp [step, this]

def StkRel (T : List (List ℕ)) (S : ∀ k, List (Γ k)) : Prop :=
  T.length = E.nK ∧
    ∀ k, List.Forall₂ (fun s y => E.decode k s = some y) (T.getD (E.numK k) []) (S k)

variable {E}

theorem StkRel.set {T : List (List ℕ)} {S : ∀ k, List (Γ k)} (h : E.StkRel T S) (k : K)
    {ns : List ℕ} {ys : List (Γ k)}
    (h2 : List.Forall₂ (fun s y => E.decode k s = some y) ns ys) :
    E.StkRel (T.set (E.numK k) ns) (Function.update S k ys) := by
  refine ⟨by simp [h.1], fun k' => ?_⟩
  by_cases hk : k' = k
  · subst hk
    have hlt : E.numK k' < T.length := by rw [h.1]; exact E.numK_lt k'
    simpa [List.getD_eq_getElem?_getD, hlt] using h2
  · have hne : E.numK k ≠ E.numK k' := fun e => hk (E.numK_inj e).symm
    rw [Function.update_of_ne hk]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne] using h.2 k'

theorem StkRel.init (k : K) {ns : List ℕ} {ys : List (Γ k)}
    (h2 : List.Forall₂ (fun s y => E.decode k s = some y) ns ys) :
    E.StkRel ((List.replicate E.nK []).set (E.numK k) ns)
      (Function.update (fun _ => []) k ys) := by
  refine StkRel.set ⟨by simp, fun k' => ?_⟩ k h2
  simp [List.getD_eq_getElem?_getD, E.numK_lt k']

variable (E)

theorem sim_stmt (q : TM2.Stmt Γ Λ σ) : ∀ (p : ℕ) (v : σ) (S : ∀ k, List (Γ k))
    (T : List (List ℕ)), Placed E.L p q → E.StkRel T S →
    ∃ t ≤ (subs q).length, ∃ T', (step E.P)^[t] ⟨some p, E.num v, T⟩ =
        ⟨some (E.pcOf (TM2.stepAux q v S).l), E.num (TM2.stepAux q v S).var, T'⟩ ∧
      E.StkRel T' (TM2.stepAux q v S).stk := by
  induction q with
  | push k f q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    have hd := E.decode_push hp.get (E.num_lt v)
    rw [E.σof_num] at hd
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) v (Function.update S k (f v :: S k)) _
      (hp.sub [] [] (by simp [subs])) (hr.set k (List.Forall₂.cons hd (hr.2 k)))
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v)] using h
  | peek k f q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    obtain ⟨htop, harg⟩ := E.top_spec (hr.2 k)
    rw [List.getD_eq_getElem?_getD] at htop harg
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) (f v (S k).head?) S T
      (hp.sub [] [] (by simp [subs])) hr
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl2_get _ (E.num_lt v) htop, harg, E.σof_num] using h
  | pop k f q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    obtain ⟨htop, harg⟩ := E.top_spec (hr.2 k)
    rw [List.getD_eq_getElem?_getD] at htop harg
    have htail : List.Forall₂ (fun s y => E.decode k s = some y)
        (T.getD (E.numK k) []).tail (S k).tail := by
      exact forall₂_tail (hr.2 k)
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) (f v (S k).head?) (Function.update S k (S k).tail) _
      (hp.sub [] [] (by simp [subs])) (hr.set k htail)
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl2_get _ (E.num_lt v) htop, harg, E.σof_num] using h
  | load a q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) (a v) S T (hp.sub [] [] (by simp [subs])) hr
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num] using h
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    cases hf : f v
    · obtain ⟨t, ht, T', h, hr'⟩ := ih₂ (p + 1 + (subs q₁).length) v S T
        (hp.sub (subs q₁) [] (by simp [subs])) hr
      refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa [hf] using hr'⟩
      rw [Function.iterate_succ_apply, hs]
      simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num, hf] using h
    · obtain ⟨t, ht, T', h, hr'⟩ := ih₁ (p + 1) v S T
        (hp.sub [] (subs q₂) (by simp [subs])) hr
      refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa [hf] using hr'⟩
      rw [Function.iterate_succ_apply, hs]
      simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num, hf] using h
  | goto f =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    refine ⟨1, by simp [subs], T, ?_, by simpa using hr⟩
    rw [Function.iterate_one, hs]
    simp [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num, pcOf]
  | halt =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    refine ⟨1, by simp [subs], T, ?_, by simpa using hr⟩
    rw [Function.iterate_one, hs]
    simp [instrOf, exec, pcOf]

def Rel (c : TM2.Cfg Γ Λ σ) (X : Cfg) : Prop :=
  X.pc = some (E.pcOf c.l) ∧ X.state = E.num c.var ∧ E.StkRel X.stk c.stk

theorem iterate_bind_none {α : Type} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem sim_run : ∀ (n : ℕ) (c c' : TM2.Cfg Γ Λ σ) (X : Cfg),
    (flip bind (TM2.step E.M))^[n] (some c) = some c' → E.Rel c X →
    ∃ t ≤ E.L.length * n, E.Rel c' ((step E.P)^[t] X) := by
  intro n
  induction n with
  | zero =>
    intro c c' X h hr
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h
    exact ⟨0, by simp, hr⟩
  | succ n ih =>
    intro c c' X h hr
    rw [Function.iterate_succ_apply] at h
    obtain ⟨l, v, S⟩ := c
    obtain ⟨pc, a, T⟩ := X
    obtain ⟨h1, h2, h3⟩ := hr
    simp only at h1 h2 h3
    subst h1 h2
    cases l with
    | none =>
      have : flip bind (TM2.step E.M) (some (⟨none, v, S⟩ : TM2.Cfg Γ Λ σ)) = none := rfl
      rw [this, iterate_bind_none] at h
      cases h
    | some l =>
      have : flip bind (TM2.step E.M) (some (⟨some l, v, S⟩ : TM2.Cfg Γ Λ σ)) =
          some (TM2.stepAux (E.M l) v S) := rfl
      rw [this] at h
      obtain ⟨t₁, ht₁, T', hs, hr'⟩ := E.sim_stmt (E.M l) (E.start l) v S T (E.placed_start l) h3
      have hle := (E.placed_start l).le
      obtain ⟨t₂, ht₂, hfin⟩ := ih _ c' ((step E.P)^[t₁] ⟨some (E.start l), E.num v, T⟩) h
        (by rw [hs]; exact ⟨rfl, rfl, hr'⟩)
      refine ⟨t₂ + t₁, ?_, ?_⟩
      · rw [Nat.mul_succ]; omega
      · rw [Function.iterate_add_apply]; exact hfin

theorem sim_fin (a : ℕ) (ha : a < E.nσ) (T : List (List ℕ)) (hT : T.length = E.nK) (s : ℕ)
    (y : Γ E.k₁) (hs : T.getD (E.numK E.k₁) [] = [s]) (hy : E.decode E.k₁ s = some y)
    (hb : E.outBit y ≤ 1) :
    ∃ T', (step E.P)^[3] ⟨some E.L.length, a, T⟩ = ⟨none, E.outBit y, T'⟩ ∧
      T'.getD (E.numK E.k₁) [] = [E.outBit y] := by
  have hlt : E.numK E.k₁ < T.length := by rw [hT]; exact E.numK_lt _
  have e1 := E.step_fin 0 _ rfl a T
  have e2 := E.step_fin 1 _ rfl
  have e3 := E.step_fin 2 _ rfl
  have hget : E.finTbl.getD (a * E.W + (s + 1)) 0 = E.outBit y := by
    unfold finTbl
    rw [List.getD_eq_getElem?_getD, E.tbl2_get _ ha (E.decode_lt hy)]
    simp [arg, hy]
  have hpush : [0, 1].getD (E.outBit y) 0 = E.outBit y := by
    generalize E.outBit y = c at hb
    interval_cases c <;> rfl
  refine ⟨(T.set (E.numK E.k₁) []).set (E.numK E.k₁) [E.outBit y], ?_, ?_⟩
  · simp only [Function.iterate_succ_apply, Function.iterate_zero, id, Nat.add_zero] at e1 ⊢
    rw [e1]
    simp only [exec, hs, topIndex, hget, List.tail_cons]
    rw [e2]
    simp only [exec, hpush]
    rw [e3]
    simp [exec, List.getD_eq_getElem?_getD, hlt]
  · simp [List.getD_eq_getElem?_getD, hlt]

end Env

section Compile

variable (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool ⊕ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)

noncomputable def σEquiv : tm.σ ≃ Fin (@Fintype.card tm.σ tm.σFin) :=
  @Fintype.equivFin tm.σ tm.σFin

noncomputable def kEquiv : tm.K ≃ Fin (@Fintype.card tm.K tm.kFin) :=
  @Fintype.equivFin tm.K tm.kFin

noncomputable def flatList : List (TM2.Stmt tm.Γ tm.Λ tm.σ) :=
  ((@Finset.univ tm.Λ tm.ΛFin).toList.map fun l => subs (tm.m l)).flatten

theorem flatList_placed (l : tm.Λ) : ∃ p, Placed (flatList tm) p (tm.m l) :=
  exists_placed tm.m _ l (by simp)

end Compile

open Turing

section CompileBool

variable (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)

noncomputable def envOfBool : Env tm.K tm.Γ tm.Λ tm.σ where
  M := tm.m
  nσ := @Fintype.card tm.σ tm.σFin
  nσ_pos := @Fintype.card_pos tm.σ tm.σFin ⟨tm.initialState⟩
  num v := (σEquiv tm v).val
  σof n := if h : n < @Fintype.card tm.σ tm.σFin then (σEquiv tm).symm ⟨n, h⟩ else tm.initialState
  σof_num v := by simp
  num_lt v := (σEquiv tm v).isLt
  nK := @Fintype.card tm.K tm.kFin
  numK k := (kEquiv tm k).val
  numK_lt k := (kEquiv tm k).isLt
  numK_inj := fun a b h => (kEquiv tm).injective (Fin.ext h)
  L := flatList tm
  start l := Classical.choose (flatList_placed tm l)
  placed_start l := Classical.choose_spec (flatList_placed tm l)
  k₀ := tm.k₀
  inSym n := eIn.symm (decide (n = 1))
  k₁ := tm.k₁
  outBit y := bitCode (eOut y)

theorem compileBool :
    ∃ (c : Code) (d : ℕ), ∀ (l : List Bool) (b : Bool) (n : ℕ),
      (flip bind (Turing.TM2.step tm.m))^[n] (some (Turing.initList tm (l.map eIn.invFun))) =
          some (Turing.haltList tm [eOut.invFun b]) →
      c.outputsWithin (l.map (fun b => cond b 1 0)) (d * n + d) [bitCode b] := by
  let E := envOfBool tm eIn eOut
  refine ⟨⟨E.P, E.nK, E.start tm.main, E.num tm.initialState, E.numK tm.k₀, E.numK tm.k₁⟩,
    E.L.length + 3, fun l b n hrun => ?_⟩

  have hin : List.Forall₂ (fun s y => E.decode tm.k₀ s = some y)
      (l.map (fun b => cond b 1 0)) (l.map eIn.invFun) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun x _ => ?_
    have hlt : (cond x 1 0 : ℕ) < 4 := by cases x <;> simp
    have := E.decode_in hlt
    cases x <;> simpa [E, envOfBool] using this
  have hstk : (Turing.initList tm (l.map eIn.invFun)).stk =
      Function.update (fun _ => []) tm.k₀ (l.map eIn.invFun) := by
    funext k
    by_cases hk : k = tm.k₀
    · subst hk; simp [Turing.initList]
    · simp [Turing.initList, hk]
  have hrel : E.Rel (Turing.initList tm (l.map eIn.invFun))
      ⟨some (E.start tm.main), E.num tm.initialState,
        (List.replicate E.nK []).set (E.numK tm.k₀) (l.map (fun b => cond b 1 0))⟩ := by
    refine ⟨rfl, rfl, ?_⟩
    rw [hstk]
    exact Env.StkRel.init tm.k₀ hin
  obtain ⟨t, ht, hpc, hst, hsr⟩ := E.sim_run n _ _ _ hrun hrel

  generalize hX : (step E.P)^[t] _ = X at hpc hst hsr
  obtain ⟨pc, a, T⟩ := X
  simp only at hpc hst hsr
  have hout : (Turing.haltList tm [eOut.invFun b]).stk tm.k₁ = [eOut.invFun b] := by
    simp [Turing.haltList]
  have h2 := hsr.2 tm.k₁
  rw [hout] at h2
  obtain ⟨s, hs, hy⟩ : ∃ s, T.getD (E.numK tm.k₁) [] = [s] ∧
      E.decode tm.k₁ s = some (eOut.invFun b) := by
    exact forall₂_singleton (R := fun s y => E.decode tm.k₁ s = some y) h2
  have hbit : E.outBit (eOut.invFun b) = bitCode b := by simp [E, envOfBool]
  obtain ⟨T', hfin, hT'⟩ := E.sim_fin a (by rw [hst]; exact E.num_lt _) T hsr.1 s
    (eOut.invFun b) hs hy (by rw [hbit]; exact bitCode_le b)
  have hpc' : pc = some E.L.length := hpc
  subst hpc'
  rw [← hX, ← Function.iterate_add_apply, hbit] at hfin
  rw [hbit] at hT'
  refine Code.outputsWithin_mono _ _ (t := 3 + t) ?_ _ ?_
  · have : E.L.length * n ≤ (E.L.length + 3) * n := Nat.mul_le_mul_right _ (by omega)
    omega
  · unfold Code.outputsWithin Code.run Code.init
    simp only
    rw [hfin]
    exact ⟨rfl, hT'⟩

end CompileBool

theorem eval_le (p : Polynomial ℕ) (x : ℕ) (hx : 1 ≤ x) :
    p.eval x ≤ p.eval 1 * x ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  simp only [one_pow, mul_one]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right hx
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem self_le_pow (s n : ℕ) (hn : 2 ≤ n) : s ≤ n ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : 1 ≤ n ^ k := Nat.one_le_pow _ _ (by omega)
    nlinarith

theorem cube_bound (n : ℕ) (hn : 2 ≤ n) : n * n + 3 ≤ n ^ 3 := by
  have h : n ^ 3 = n * n * n := by ring
  rw [h]
  have h2 : 4 ≤ n * n := by nlinarith
  nlinarith

theorem polyBound : ∀ p : Polynomial ℕ, ∃ e : ℕ, ∀ n : ℕ, 2 ≤ n → p.eval (n * n) + n * n + 2 ≤ n ^ e := by
  intro p
  refine ⟨p.eval 1 + 2 * p.natDegree + 3, ?_⟩
  intro n hn
  have h1 : 1 ≤ n * n := by nlinarith
  have hA := eval_le p (n * n) h1
  have hs := self_le_pow (p.eval 1) n hn
  have hpow : (n * n) ^ p.natDegree = n ^ (2 * p.natDegree) := by
    rw [← pow_two, ← pow_mul]
  have hm : 1 ≤ n ^ (p.eval 1 + 2 * p.natDegree) := Nat.one_le_pow _ _ (by omega)
  have hA2 : p.eval (n * n) ≤ n ^ (p.eval 1 + 2 * p.natDegree) := by
    calc p.eval (n * n) ≤ p.eval 1 * (n * n) ^ p.natDegree := hA
      _ ≤ n ^ p.eval 1 * (n * n) ^ p.natDegree := Nat.mul_le_mul_right _ hs
      _ = n ^ (p.eval 1 + 2 * p.natDegree) := by rw [hpow, pow_add]
  have h3 := cube_bound n hn
  have hsplit : n ^ (p.eval 1 + 2 * p.natDegree + 3)
      = n ^ (p.eval 1 + 2 * p.natDegree) * n ^ 3 := by rw [pow_add]
  rw [hsplit]
  have hB : n * n + 2 ≤ (n * n + 2) * n ^ (p.eval 1 + 2 * p.natDegree) :=
    Nat.le_mul_of_pos_right _ hm
  calc p.eval (n * n) + n * n + 2
      ≤ n ^ (p.eval 1 + 2 * p.natDegree) + (n * n + 2) * n ^ (p.eval 1 + 2 * p.natDegree) := by
        omega
    _ = n ^ (p.eval 1 + 2 * p.natDegree) * (n * n + 3) := by ring
    _ ≤ n ^ (p.eval 1 + 2 * p.natDegree) * n ^ 3 := Nat.mul_le_mul_left _ h3

def ib : Instr → ℕ
  | .push _ tbl next => tbl.sum + next
  | .pop _ tbl _ next => tbl.sum + next
  | .peek _ tbl _ next => tbl.sum + next
  | .load tbl next => tbl.sum + next
  | .branch tbl n1 n2 => tbl.sum + n1 + n2
  | .goto tbl => tbl.sum
  | .halt => 0

def bnd (c : Code) : ℕ := 2 + c.pc₀ + c.state₀ + (c.prog.map ib).sum

theorem getD_le_sum (l : List ℕ) (x : ℕ) : l.getD x 0 ≤ l.sum := by
  induction l generalizing x with
  | nil => simp
  | cons h t ih =>
    cases x with
    | zero => simp
    | succ x =>
      simp only [List.getD_cons_succ, List.sum_cons]
      have := ih x
      omega

theorem ib_le {P : List Instr} {n : ℕ} {i : Instr} (h : P[n]? = some i) :
    ib i ≤ (P.map ib).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? h))

def Good (B K : ℕ) (X : Cfg) : Prop :=
  (∀ j, X.pc = some j → j < B) ∧ X.state < B ∧ X.stk.length = K ∧ ∀ l ∈ X.stk, ∀ x ∈ l, x < B

theorem getD_bound {B : ℕ} {S : List (List ℕ)} (h : ∀ l ∈ S, ∀ x ∈ l, x < B) (k : ℕ) :
    ∀ x ∈ S.getD k [], x < B := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : S[k]? with
  | none => simp
  | some l => exact h l (List.mem_of_getElem? hk)

theorem getD_set (S : List (List ℕ)) (k j : ℕ) (v : List ℕ) :
    (S.set k v).getD j [] = if j = k ∧ k < S.length then v else S.getD j [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : k = j
  · subst h1
    by_cases h2 : k < S.length
    · simp [h2]
    · simp [h2, List.getElem?_eq_none (by omega : S.length ≤ k)]
  · simp [h1, Ne.symm h1]

theorem set_bound {B : ℕ} {S : List (List ℕ)} (h : ∀ l ∈ S, ∀ x ∈ l, x < B) (k : ℕ)
    {v : List ℕ} (hv : ∀ x ∈ v, x < B) : ∀ l ∈ S.set k v, ∀ x ∈ l, x < B := by
  intro l hl
  rcases List.mem_or_eq_of_mem_set hl with h' | h'
  · exact h l h'
  · subst h'; exact hv

theorem good_step (c : Code) {X : Cfg} (h : Good (bnd c) c.nstk X) :
    Good (bnd c) c.nstk (step c.prog X) := by
  obtain ⟨hpc, hst, hlen, hel⟩ := h
  obtain ⟨pc, v, S⟩ := X
  simp only at hpc hst hlen hel
  cases pc with
  | none => exact ⟨hpc, hst, hlen, hel⟩
  | some n =>
    unfold step
    simp only
    cases hP : c.prog[n]? with
    | none => exact ⟨fun j hj => by simp at hj, hst, hlen, hel⟩
    | some i =>
      have hib := ib_le hP
      have hB : (c.prog.map ib).sum < bnd c := by unfold bnd; omega
      have htb : ∀ (tbl : List ℕ) (x : ℕ), tbl.sum ≤ ib i → tbl.getD x 0 < bnd c :=
        fun tbl x h => by have := getD_le_sum tbl x; omega
      cases i with
      | push k tbl next =>
        simp only [ib] at hib htb
        refine ⟨fun j hj => ?_, hst, by simp [exec, hlen], ?_⟩
        · simp [exec] at hj; omega
        · simp only [exec]
          refine set_bound hel k fun x hx => ?_
          rcases List.mem_cons.mp hx with h' | h'
          · subst h'; exact htb tbl _ (by omega)
          · exact getD_bound hel k x h'
      | pop k tbl w next =>
        simp only [ib] at hib htb
        refine ⟨fun j hj => ?_, htb tbl _ (by omega), by simp [exec, hlen], ?_⟩
        · simp [exec] at hj; omega
        · simp only [exec]
          exact set_bound hel k fun x hx => getD_bound hel k x (List.mem_of_mem_tail hx)
      | peek k tbl w next =>
        simp only [ib] at hib htb
        exact ⟨fun j hj => by simp [exec] at hj; omega, htb tbl _ (by omega), hlen, hel⟩
      | load tbl next =>
        simp only [ib] at hib htb
        exact ⟨fun j hj => by simp [exec] at hj; omega, htb tbl _ (by omega), hlen, hel⟩
      | branch tbl n1 n2 =>
        simp only [ib] at hib htb
        refine ⟨fun j hj => ?_, hst, hlen, hel⟩
        simp only [exec, Option.some.injEq] at hj
        split at hj <;> omega
      | goto tbl =>
        simp only [ib] at hib htb
        exact ⟨fun j hj => by
          simp only [exec, Option.some.injEq] at hj
          rw [← hj]
          exact htb tbl v le_rfl, hst, hlen, hel⟩
      | halt => exact ⟨fun j hj => by simp [exec] at hj, hst, hlen, hel⟩

theorem len_step (P : List Instr) (X : Cfg) (k : ℕ) :
    ((step P X).stk.getD k []).length ≤ (X.stk.getD k []).length + 1 := by
  obtain ⟨pc, v, S⟩ := X
  cases pc with
  | none => simp [step]
  | some n =>
    unfold step
    cases hP : P[n]? with
    | none => simp [hP]
    | some i =>
      cases i with
      | push k' tbl next =>
        simp only [hP, exec, getD_set]
        by_cases h : k = k' ∧ k' < S.length
        · rw [if_pos h, h.1]
          simp
        · rw [if_neg h]
          omega
      | pop k' tbl w next =>
        simp only [hP, exec, getD_set]
        by_cases h : k = k' ∧ k' < S.length
        · rw [if_pos h, h.1, List.length_tail]
          omega
        · rw [if_neg h]
          omega
      | _ => simp [hP, exec]

def toF {a : ℕ} (f : ℕ → Bool) : Fin a → Bool := fun i => f i.val

def ofF {a : ℕ} (f : Fin a → Bool) (i : ℕ) : Bool := if h : i < a then f ⟨i, h⟩ else false

theorem ofF_toF {a : ℕ} (f : ℕ → Bool) (i : ℕ) (hi : i < a) : ofF (toF (a := a) f) i = f i := by
  unfold ofF toF
  rw [dif_pos hi]

theorem divmod_pair {c j b : ℕ} (hb : b < c) : (j * c + b) / c = j ∧ (j * c + b) % c = b := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < c), Nat.div_eq_of_lt hb,
      Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

def tb (l : List ℕ) (p r : ℕ) : Bool :=
  decide (p < l.length) && (decide (r = 0) || decide (l.reverse.getD p 0 + 1 = r))

def cellN (B : ℕ) (S : List (List ℕ)) (p i : ℕ) : Bool :=
  if i = 0 then true else tb (S.getD ((i - 1) / (B + 1)) []) p ((i - 1) % (B + 1))

def occI (B k : ℕ) : ℕ := 1 + k * (B + 1)

theorem cellN_track (B : ℕ) (S : List (List ℕ)) (p k r : ℕ) (hr : r ≤ B) :
    cellN B S p (occI B k + r) = tb (S.getD k []) p r := by
  have h : occI B k + r - 1 = k * (B + 1) + r := by unfold occI; omega
  have hd := divmod_pair (j := k) (show r < B + 1 by omega)
  unfold cellN
  rw [if_neg (by unfold occI; omega), h, hd.1, hd.2]

theorem cellN_occ (B : ℕ) (S : List (List ℕ)) (p k : ℕ) :
    cellN B S p (occI B k) = decide (p < (S.getD k []).length) := by
  have := cellN_track B S p k 0 (Nat.zero_le _)
  rw [Nat.add_zero] at this
  rw [this]
  simp [tb]

def flagN (B : ℕ) (pc : Option ℕ) (v : ℕ) (ans : Bool) (i : ℕ) : Bool :=
  if i < B then decide (pc = some i) else if i < 2 * B then decide (v + B = i) else ans

def pcD (B : ℕ) (f : ℕ → Bool) : Option ℕ := (List.range B).find? f

def stD (B : ℕ) (f : ℕ → Bool) : ℕ := ((List.range B).find? (fun j => f (B + j))).getD 0

def topD (B : ℕ) (g : ℕ → Bool) (k : ℕ) : ℕ :=
  (((List.range B).find? (fun s => g (k * B + s))).map (· + 1)).getD 0

theorem find_none (f : ℕ → Bool) :
    ∀ B, (∀ i, i < B → f i = false) → (List.range B).find? f = none
  | 0, _ => rfl
  | B + 1, h => by
    rw [List.range_succ, List.find?_append, find_none f B (fun i hi => h i (by omega))]
    simp [h B (by omega)]

theorem find_some (f : ℕ → Bool) (j : ℕ) :
    ∀ B, j < B → (∀ i, i < B → (f i = true ↔ i = j)) → (List.range B).find? f = some j
  | 0, h, _ => by omega
  | B + 1, h, hf => by
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · rw [find_some f j B h' (fun i hi => hf i (by omega))]
      rfl
    · subst h'
      rw [find_none f j (fun i hi => by
        cases hfi : f i
        · rfl
        · exact absurd ((hf i (by omega)).mp hfi) (by omega))]
      simp [(hf j (by omega)).mpr rfl]

theorem pcD_flag {B : ℕ} {pc : Option ℕ} (hpc : ∀ j, pc = some j → j < B) (g : ℕ → Bool)
    (hg : ∀ i, i < B → g i = decide (pc = some i)) : pcD B g = pc := by
  unfold pcD
  cases pc with
  | none => exact find_none g B (fun i hi => by rw [hg i hi]; simp)
  | some j =>
    exact find_some g j B (hpc j rfl) (fun i hi => by
      rw [hg i hi, decide_eq_true_eq, Option.some.injEq]
      exact eq_comm)

theorem stD_flag {B v : ℕ} (hv : v < B) (g : ℕ → Bool)
    (hg : ∀ j, j < B → g (B + j) = decide (v = j)) : stD B g = v := by
  unfold stD
  rw [find_some (fun j => g (B + j)) v B hv (fun i hi => by
    show g (B + i) = true ↔ i = v
    rw [hg i hi, decide_eq_true_eq]
    exact eq_comm)]
  rfl

theorem topD_spec {B K : ℕ} (S : List (List ℕ)) (hS : S.length = K)
    (hel : ∀ l ∈ S, ∀ x ∈ l, x < B) (g : ℕ → Bool)
    (hg : ∀ k s, k < K → s < B → g (k * B + s) = decide ((S.getD k []).head? = some s))
    (hg' : ∀ j, K * B ≤ j → g j = false) (k : ℕ) : topD B g k = topIndex (S.getD k []) := by
  have hfind : (List.range B).find? (fun s => g (k * B + s)) = (S.getD k []).head? := by
    by_cases hk : k < K
    · cases hl : S.getD k [] with
      | nil => exact find_none _ B (fun i hi => by
          show g (k * B + i) = false
          rw [hg k i hk hi, hl]
          simp)
      | cons x l' =>
        have hx : x < B := getD_bound hel k x (by rw [hl]; simp)
        exact find_some _ x B hx (fun i hi => by
          show g (k * B + i) = true ↔ i = x
          rw [hg k i hk hi, hl]
          simp only [List.head?_cons, Option.some.injEq, decide_eq_true_eq]
          exact eq_comm)
    · have hk' : S.getD k [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      rw [hk']
      exact find_none _ B (fun i hi => hg' _ (le_trans (Nat.mul_le_mul_right B (by omega))
        (Nat.le_add_right _ _)))
  unfold topD
  rw [hfind]
  cases S.getD k [] <;> rfl

def rdN {C : ℕ} (nb : Fin (2 * 1 + 1) → Fin C → Bool) (j i : ℕ) : Bool :=
  if h1 : j < 2 * 1 + 1 then if h2 : i < C then nb ⟨j, h1⟩ ⟨i, h2⟩ else false else false

def nbOf {C : ℕ} (N : ℕ) (ce : ℕ → ℕ → Fin C → Bool) (k p : ℕ) :
    Fin (2 * 1 + 1) → Fin C → Bool :=
  fun j b => decide (1 ≤ p + j.val ∧ p + j.val < N + 1) && ce k (p + j.val - 1) b

theorem rdN_enc {C B N : ℕ} {S : List (List ℕ)} {ce : ℕ → ℕ → Fin C → Bool} {k : ℕ}
    (hce : ∀ p, p < N → ce k p = toF (cellN B S p)) (p j i : ℕ) (hj : j < 3) (hi : i < C) :
    rdN (nbOf N ce k p) j i = (decide (1 ≤ p + j ∧ p + j < N + 1) && cellN B S (p + j - 1) i) := by
  unfold rdN nbOf
  rw [dif_pos hj, dif_pos hi]
  show (decide (1 ≤ p + j ∧ p + j < N + 1) && ce k (p + j - 1) ⟨i, hi⟩) = _
  by_cases h : 1 ≤ p + j ∧ p + j < N + 1
  · rw [hce _ (by omega), decide_eq_true h]
    rfl
  · rw [decide_eq_false h, Bool.false_and, Bool.false_and]

def probeN (B : ℕ) (rd : ℕ → ℕ → Bool) (j : ℕ) : Bool :=
  rd 1 (occI B (j / B)) && !rd 2 (occI B (j / B)) && rd 1 (occI B (j / B) + (1 + j % B))

theorem rev_cons_getD (x : ℕ) (l : List ℕ) (p : ℕ) :
    (x :: l).reverse.getD p 0 =
      if p < l.length then l.reverse.getD p 0 else if p = l.length then x else 0 := by
  rw [List.reverse_cons]
  split
  · rename_i h
    rw [List.getD_append _ _ _ _ (by simpa using h)]
  · rename_i h
    rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_reverse]
    split
    · rename_i h'
      subst h'
      simp
    · rename_i h'
      rw [List.getD_eq_default _ _ (by simp; omega)]

theorem probe_iff (l : List ℕ) (N s : ℕ) (hl : l.length < N) :
    (∃ p, p < N ∧ p < l.length ∧ ¬ (p + 1 < N ∧ p + 1 < l.length) ∧ l.reverse.getD p 0 = s) ↔
      l.head? = some s := by
  cases l with
  | nil => simp
  | cons x l' =>
    simp only [List.length_cons, List.head?_cons, Option.some.injEq]
    simp only [List.length_cons] at hl
    constructor
    · rintro ⟨p, hp, hp1, hp2, hp3⟩
      have hpe : p = l'.length := by omega
      rw [rev_cons_getD, if_neg (by omega), if_pos hpe] at hp3
      exact hp3
    · intro hx
      refine ⟨l'.length, by omega, by omega, by omega, ?_⟩
      rw [rev_cons_getD, if_neg (by omega), if_pos rfl, hx]

def gstep (P : List Instr) (pc : Option ℕ) (v : ℕ) (tp : ℕ → ℕ) : Option ℕ × ℕ :=
  match pc with
  | none => (none, v)
  | some n =>
    match P[n]? with
    | none => (none, v)
    | some (.push _ _ next) => (some next, v)
    | some (.pop k tbl w next) => (some next, tbl.getD (v * w + tp k) 0)
    | some (.peek k tbl w next) => (some next, tbl.getD (v * w + tp k) 0)
    | some (.load tbl next) => (some next, tbl.getD v 0)
    | some (.branch tbl n1 n2) => (some (if tbl.getD v 0 ≠ 0 then n1 else n2), v)
    | some (.goto tbl) => (some (tbl.getD v 0), v)
    | some .halt => (none, v)

theorem gstep_spec (P : List Instr) (X : Cfg) :
    gstep P X.pc X.state (fun k => topIndex (X.stk.getD k [])) =
      ((step P X).pc, (step P X).state) := by
  obtain ⟨pc, v, S⟩ := X
  cases pc with
  | none => rfl
  | some n =>
    unfold gstep step
    cases hP : P[n]? with
    | none => simp [hP]
    | some i => cases i <;> simp [hP, exec]

def gop (P : List Instr) (pc : Option ℕ) (v : ℕ) : Option (ℕ × Option ℕ) :=
  match pc with
  | none => none
  | some n =>
    match P[n]? with
    | some (.push k tbl _) => some (k, some (tbl.getD v 0))
    | some (.pop k _ _ _) => some (k, none)
    | _ => none

def applyOp (op : Option (ℕ × Option ℕ)) (S : List (List ℕ)) : List (List ℕ) :=
  match op with
  | some (k, some s) => S.set k (s :: S.getD k [])
  | some (k, none) => S.set k (S.getD k []).tail
  | none => S

theorem stk_step (P : List Instr) (X : Cfg) :
    (step P X).stk = applyOp (gop P X.pc X.state) X.stk := by
  obtain ⟨pc, v, S⟩ := X
  cases pc with
  | none => rfl
  | some n =>
    unfold gop step
    cases hP : P[n]? with
    | none => simp [hP, applyOp]
    | some i => cases i <;> simp [hP, exec, applyOp]

def cstep (B : ℕ) (op : Option (ℕ × Option ℕ)) (rd : ℕ → ℕ → Bool) (i : ℕ) : Bool :=
  if i = 0 then true else
  match op with
  | some (k', some s) =>
    if k' = (i - 1) / (B + 1) then
      (rd 1 (occI B k') && rd 1 i) ||
        (!rd 1 (occI B k') && (!rd 0 0 || rd 0 (occI B k')) &&
          (decide ((i - 1) % (B + 1) = 0) || decide (s + 1 = (i - 1) % (B + 1))))
    else rd 1 i
  | some (k', none) =>
    if k' = (i - 1) / (B + 1) then rd 1 (occI B k') && rd 2 (occI B k') && rd 1 i else rd 1 i
  | none => rd 1 i

theorem push_tb (l : List ℕ) (s p r : ℕ) :
    ((decide (p < l.length) && tb l p r) ||
      (!decide (p < l.length) && (!decide (1 ≤ p) || decide (1 ≤ p ∧ p - 1 < l.length)) &&
        (decide (r = 0) || decide (s + 1 = r)))) = tb (s :: l) p r := by
  unfold tb
  rw [rev_cons_getD]
  simp only [List.length_cons]
  by_cases h1 : p < l.length
  · simp [h1, show p < l.length + 1 by omega]
  · by_cases h2 : p = l.length
    · subst h2
      by_cases h3 : 1 ≤ l.length
      · simp [h3, show l.length - 1 < l.length by omega]
      · simp [h3]
    · simp [h1, h2, show ¬ p < l.length + 1 by omega]
      omega

theorem pop_tb (l : List ℕ) (N p r : ℕ) (hl : l.length < N) :
    (decide (p < l.length) && decide (p + 1 < N ∧ p + 1 < l.length) && tb l p r) =
      tb l.tail p r := by
  cases l with
  | nil => simp [tb]
  | cons x l' =>
    unfold tb
    rw [rev_cons_getD]
    simp only [List.length_cons, List.tail_cons]
    simp only [List.length_cons] at hl
    by_cases h1 : p < l'.length
    · simp [h1, show p < l'.length + 1 by omega, show p + 1 < N by omega]
    · simp [h1]

theorem cstep_enc (B K N : ℕ) (S : List (List ℕ)) (hS : S.length = K)
    (hlen : ∀ k, (S.getD k []).length < N) (op : Option (ℕ × Option ℕ)) (p : ℕ) (hp : p < N)
    (rd : ℕ → ℕ → Bool)
    (hrd : ∀ j i, j < 3 → i < 1 + K * (B + 1) →
      rd j i = (decide (1 ≤ p + j ∧ p + j < N + 1) && cellN B S (p + j - 1) i))
    (i : ℕ) (hi : i < 1 + K * (B + 1)) :
    cstep B op rd i = cellN B (applyOp op S) p i := by
  by_cases hi0 : i = 0
  · subst hi0
    simp [cstep, cellN]
  have hkK : (i - 1) / (B + 1) < K := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have : K * (B + 1) = (B + 1) * K := Nat.mul_comm _ _
    omega
  generalize hk : (i - 1) / (B + 1) = k at hkK
  have hoI : occI B k < 1 + K * (B + 1) := by
    unfold occI
    have : (k + 1) * (B + 1) ≤ K * (B + 1) := Nat.mul_le_mul_right _ hkK
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hcen : ∀ ii, ii < 1 + K * (B + 1) → rd 1 ii = cellN B S p ii := fun ii hii => by
    rw [hrd 1 ii (by norm_num) hii, decide_eq_true (show 1 ≤ p + 1 ∧ p + 1 < N + 1 by omega),
      Bool.true_and, show p + 1 - 1 = p by omega]
  have hS' : ∀ S' : List (List ℕ), cellN B S' p i = tb (S'.getD k []) p ((i - 1) % (B + 1)) :=
    fun S' => by unfold cellN; rw [if_neg hi0, hk]
  have ho : rd 1 (occI B k) = decide (p < (S.getD k []).length) := by
    rw [hcen _ hoI, cellN_occ]
  have hc : rd 1 i = tb (S.getD k []) p ((i - 1) % (B + 1)) := by rw [hcen i hi, hS']
  have ha : rd 0 0 = decide (1 ≤ p) := by
    rw [hrd 0 0 (by norm_num) (by omega)]
    unfold cellN
    rw [if_pos rfl, Bool.and_true]
    exact decide_eq_decide.mpr (by omega)
  have hlo : rd 0 (occI B k) = decide (1 ≤ p ∧ p - 1 < (S.getD k []).length) := by
    rw [hrd 0 _ (by norm_num) hoI, cellN_occ, ← Bool.decide_and]
    exact decide_eq_decide.mpr (by omega)
  have hro : rd 2 (occI B k) = decide (p + 1 < N ∧ p + 1 < (S.getD k []).length) := by
    rw [hrd 2 _ (by norm_num) hoI, cellN_occ, ← Bool.decide_and]
    exact decide_eq_decide.mpr (by omega)
  unfold cstep
  rw [if_neg hi0, hk]
  rcases op with _ | ⟨k', _ | s⟩
  · simp only [applyOp]
    rw [hcen i hi]
  · simp only [applyOp]
    by_cases hkk : k' = k
    · subst hkk
      rw [if_pos rfl, hS', getD_set, if_pos ⟨rfl, by omega⟩, ho, hro, hc]
      exact pop_tb _ N p _ (hlen _)
    · rw [if_neg hkk, hc, hS', getD_set, if_neg (fun h => hkk h.1.symm)]
  · simp only [applyOp]
    by_cases hkk : k' = k
    · subst hkk
      rw [if_pos rfl, hS', getD_set, if_pos ⟨rfl, by omega⟩, ho, ha, hlo, hc]
      exact push_tb _ s p _
    · rw [if_neg hkk, hc, hS', getD_set, if_neg (fun h => hkk h.1.symm)]

def FOf (c : Code) (fl : Fin (2 * bnd c + 1) → Bool) (pr : Fin (c.nstk * bnd c) → Bool) :
    Fin (2 * bnd c + 1) → Bool :=
  toF (flagN (bnd c)
    (gstep c.prog (pcD (bnd c) (ofF fl)) (stD (bnd c) (ofF fl)) (topD (bnd c) (ofF pr))).1
    (gstep c.prog (pcD (bnd c) (ofF fl)) (stD (bnd c) (ofF fl)) (topD (bnd c) (ofF pr))).2
    (decide (pcD (bnd c) (ofF fl) = none) && decide (topD (bnd c) (ofF pr) c.kout = 2)))

def GOf (c : Code) (fl : Fin (2 * bnd c + 1) → Bool) (_pr : Fin (c.nstk * bnd c) → Bool)
    (nb : Fin (2 * 1 + 1) → Fin (1 + c.nstk * (bnd c + 1)) → Bool) :
    Fin (1 + c.nstk * (bnd c + 1)) → Bool :=
  toF (cstep (bnd c) (gop c.prog (pcD (bnd c) (ofF fl)) (stD (bnd c) (ofF fl))) (rdN nb))

def PfOf (c : Code) (j : Fin (c.nstk * bnd c))
    (nb : Fin (2 * 1 + 1) → Fin (1 + c.nstk * (bnd c + 1)) → Bool) : Bool :=
  probeN (bnd c) (rdN nb) j.val

def f0Of (c : Code) : Fin (2 * bnd c + 1) → Bool :=
  toF (flagN (bnd c) (some c.pc₀) c.state₀ false)

def g0Of (c : Code) (bit inr : Bool) : Fin (1 + c.nstk * (bnd c + 1)) → Bool :=
  toF (cellN (bnd c) ((List.replicate c.nstk []).set c.kin (if inr then [cond bit 1 0] else [])) 0)

def ansAt (c : Code) (inp : List ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 => decide ((c.run inp t).pc = none) &&
      decide (topIndex ((c.run inp t).stk.getD c.kout []) = 2)

theorem pr_enc (c : Code) (N : ℕ) (S : List (List ℕ))
    (hlen : ∀ k, (S.getD k []).length < N) (ce : ℕ → ℕ → Fin (1 + c.nstk * (bnd c + 1)) → Bool)
    (t : ℕ) (hce : ∀ p, p < N → ce t p = toF (cellN (bnd c) S p)) (k s : ℕ) (hk : k < c.nstk)
    (hs : s < bnd c) :
    (List.range N).any (fun p => probeN (bnd c) (rdN (nbOf N ce t p)) (k * bnd c + s)) =
      decide ((S.getD k []).head? = some s) := by
  have hd := divmod_pair (j := k) hs
  have hC1 : occI (bnd c) k + (1 + s) < 1 + c.nstk * (bnd c + 1) := by
    unfold occI
    have : (k + 1) * (bnd c + 1) ≤ c.nstk * (bnd c + 1) := Nat.mul_le_mul_right _ hk
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hC0 : occI (bnd c) k < 1 + c.nstk * (bnd c + 1) := by omega
  have key : ∀ p, p < N → (probeN (bnd c) (rdN (nbOf N ce t p)) (k * bnd c + s) = true ↔
      (p < (S.getD k []).length ∧ ¬ (p + 1 < N ∧ p + 1 < (S.getD k []).length) ∧
        (S.getD k []).reverse.getD p 0 = s)) := by
    intro p hp
    unfold probeN
    rw [hd.1, hd.2, rdN_enc hce p 1 _ (by norm_num) hC0, rdN_enc hce p 2 _ (by norm_num) hC0,
      rdN_enc hce p 1 _ (by norm_num) hC1, show p + 1 - 1 = p by omega,
      show p + 2 - 1 = p + 1 by omega, cellN_occ, cellN_occ, cellN_track _ _ _ _ _ (by omega),
      decide_eq_true (show 1 ≤ p + 1 ∧ p + 1 < N + 1 by omega)]
    unfold tb
    by_cases hr : p + 1 < N
    · rw [decide_eq_true (show 1 ≤ p + 2 ∧ p + 2 < N + 1 by omega)]
      simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, Bool.or_eq_true]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4 | h4⟩
        · omega
        · exact ⟨h1, fun h => h2 h.2, by omega⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, fun h => h2 ⟨hr, h⟩⟩, h1, Or.inr (by omega)⟩
    · rw [decide_eq_false (show ¬ (1 ≤ p + 2 ∧ p + 2 < N + 1) by omega)]
      simp only [Bool.true_and, Bool.false_and, Bool.not_false, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq, Bool.or_eq_true]
      constructor
      · rintro ⟨h1, h3, h4 | h4⟩
        · omega
        · exact ⟨h1, fun h => hr h.1, by omega⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h1, Or.inr (by omega)⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, ← probe_iff (S.getD k []) N s (hlen k)]
  constructor
  · intro h
    obtain ⟨p, hp, hpt⟩ := List.any_eq_true.mp h
    have hp' := List.mem_range.mp hp
    exact ⟨p, hp', (key p hp').mp hpt⟩
  · rintro ⟨p, hp, hq⟩
    exact List.any_eq_true.mpr ⟨p, List.mem_range.mpr hp, (key p hp).mpr hq⟩

theorem run_succ (c : Code) (inp : List ℕ) (t : ℕ) :
    c.run inp (t + 1) = step c.prog (c.run inp t) := by
  unfold Code.run
  rw [Function.iterate_succ_apply']

theorem sim (c : Code) (inp : List ℕ) (N : ℕ) (hinp : ∀ x ∈ inp, x < bnd c)
    (hlen : ∀ t k, ((c.run inp t).stk.getD k []).length < N)
    (fl : ℕ → Fin (2 * bnd c + 1) → Bool) (ce : ℕ → ℕ → Fin (1 + c.nstk * (bnd c + 1)) → Bool)
    (h0 : fl 0 = f0Of c) (hinit : ∀ p, p < N → ce 0 p = toF (cellN (bnd c) (c.init inp).stk p))
    (hF : ∀ k, fl (k + 1) =
      FOf c (fl k) (fun j => (List.range N).any (fun p => PfOf c j (nbOf N ce k p))))
    (hG : ∀ k p, p < N → ce (k + 1) p =
      GOf c (fl k) (fun j => (List.range N).any (fun p => PfOf c j (nbOf N ce k p)))
        (nbOf N ce k p)) :
    ∀ t, Good (bnd c) c.nstk (c.run inp t) ∧
      fl t = toF (flagN (bnd c) (c.run inp t).pc (c.run inp t).state (ansAt c inp t)) ∧
      ∀ p, p < N → ce t p = toF (cellN (bnd c) (c.run inp t).stk p)
  | 0 => by
    refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_⟩, h0, hinit⟩
    · simp only [Code.run, Function.iterate_zero, id, Code.init, Option.some.injEq] at hj
      unfold bnd
      omega
    · show c.state₀ < bnd c
      unfold bnd
      omega
    · show ((List.replicate c.nstk []).set c.kin inp).length = c.nstk
      simp
    · show ∀ l ∈ (List.replicate c.nstk []).set c.kin inp, ∀ x ∈ l, x < bnd c
      refine set_bound (fun l hl x hx => ?_) _ hinp
      rw [List.eq_of_mem_replicate hl] at hx
      simp at hx
  | t + 1 => by
    obtain ⟨hg, hfl, hce⟩ := sim c inp N hinp hlen fl ce h0 hinit hF hG t
    have hB : 2 ≤ bnd c := by unfold bnd; omega
    have hpr : ∀ k s, k < c.nstk → s < bnd c →
        ofF (fun j : Fin (c.nstk * bnd c) => (List.range N).any (fun p => PfOf c j (nbOf N ce t p)))
          (k * bnd c + s) = decide (((c.run inp t).stk.getD k []).head? = some s) := by
      intro k s hk hs
      have hlt : k * bnd c + s < c.nstk * bnd c := by
        have : (k + 1) * bnd c ≤ c.nstk * bnd c := Nat.mul_le_mul_right _ hk
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      unfold ofF
      rw [dif_pos hlt]
      exact pr_enc c N _ (hlen t) ce t hce k s hk hs
    have hpr' : ∀ j, c.nstk * bnd c ≤ j → ofF (fun j : Fin (c.nstk * bnd c) =>
        (List.range N).any (fun p => PfOf c j (nbOf N ce t p))) j = false := fun j hj => by
      unfold ofF
      rw [dif_neg (by omega)]
    have htop := topD_spec _ hg.2.2.1 hg.2.2.2 _ hpr hpr'
    have hpc : pcD (bnd c) (ofF (fl t)) = (c.run inp t).pc :=
      pcD_flag hg.1 _ (fun i hi => by rw [hfl, ofF_toF _ _ (by omega)]; simp [flagN, hi])
    have hst : stD (bnd c) (ofF (fl t)) = (c.run inp t).state :=
      stD_flag hg.2.1 _ (fun j hj => by
        rw [hfl, ofF_toF _ _ (by omega)]
        unfold flagN
        rw [if_neg (by omega), if_pos (by omega)]
        exact decide_eq_decide.mpr (by omega))
    refine ⟨run_succ c inp t ▸ good_step c hg, ?_, fun p hp => ?_⟩
    · rw [hF t]
      unfold FOf
      rw [hpc, hst, show topD (bnd c) (ofF fun j : Fin (c.nstk * bnd c) =>
          (List.range N).any (fun p => PfOf c j (nbOf N ce t p))) =
          fun k => topIndex ((c.run inp t).stk.getD k []) from funext htop, gstep_spec,
        run_succ]
      rfl
    · rw [hG t p hp]
      unfold GOf
      rw [hpc, hst, run_succ, stk_step]
      funext i
      unfold toF
      exact cstep_enc (bnd c) c.nstk N _ hg.2.2.1 (hlen t) _ p hp _
        (fun j ii hj hii => rdN_enc hce p j ii hj hii) i.val i.isLt

theorem len_run (c : Code) (inp : List ℕ) :
    ∀ t k, ((c.run inp t).stk.getD k []).length ≤ inp.length + t
  | 0, k => by
    show (((List.replicate c.nstk []).set c.kin inp).getD k []).length ≤ inp.length + 0
    rw [getD_set]
    split
    · simp
    · rw [List.getD_eq_getElem?_getD]
      cases h : (List.replicate c.nstk ([] : List ℕ))[k]? with
      | none => simp
      | some l =>
        rw [List.eq_of_mem_replicate (List.mem_of_getElem? h)]
        simp
  | t + 1, k => by
    rw [run_succ]
    have := len_step c.prog (c.run inp t) k
    have := len_run c inp t k
    omega

theorem final (c : Code) (inp : List ℕ) (T : ℕ) (b : Bool)
    (hout : c.outputsWithin inp T [bitCode b]) (hinp : ∀ x ∈ inp, x < bnd c) (N : ℕ)
    (hN : inp.length + T < N)
    (fl : ℕ → Fin (2 * bnd c + 1) → Bool) (ce : ℕ → ℕ → Fin (1 + c.nstk * (bnd c + 1)) → Bool)
    (h0 : fl 0 = f0Of c) (hinit : ∀ p, p < N → ce 0 p = toF (cellN (bnd c) (c.init inp).stk p))
    (hF : ∀ k, fl (k + 1) =
      FOf c (fl k) (fun j => (List.range N).any (fun p => PfOf c j (nbOf N ce k p))))
    (hG : ∀ k p, p < N → ce (k + 1) p =
      GOf c (fl k) (fun j => (List.range N).any (fun p => PfOf c j (nbOf N ce k p)))
        (nbOf N ce k p))
    (k : ℕ) (hk : T < k) : fl k ⟨2 * bnd c, by omega⟩ = b := by
  have hhalt : ∀ t, T ≤ t → c.run inp t = c.run inp T := by
    intro t ht
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
    unfold Code.run
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact iterate_step_of_pc_none _ _ hout.1 s
  have hlen : ∀ t k, ((c.run inp t).stk.getD k []).length < N := by
    intro t k
    by_cases ht : t ≤ T
    · have := len_run c inp t k
      omega
    · rw [hhalt t (by omega)]
      have := len_run c inp T k
      omega
  have hs := (sim c inp N hinp hlen fl ce h0 hinit hF hG k).2.1
  rw [hs]
  have hB : 2 ≤ bnd c := by unfold bnd; omega
  unfold toF flagN
  simp only
  rw [if_neg (by omega), if_neg (by omega)]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  show (decide ((c.run inp k').pc = none) &&
    decide (topIndex ((c.run inp k').stk.getD c.kout []) = 2)) = b
  rw [hhalt k' (by omega), hout.1, hout.2]
  cases b <;> simp [topIndex, bitCode]

theorem inp_rev (n m p : ℕ) (hp : p < n * n) :
    (((List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n))).map
      (fun b => cond b 1 0)).reverse.getD p 0 =
      cond (PEqualNP.UniformTemplate.adj m ((n * n - 1 - p) / n) ((n * n - 1 - p) % n)) 1 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by simpa using hp)]
  simp [List.getElem?_map, List.getElem?_range (show n * n - 1 - p < n * n by omega)]

theorem g0_init (c : Code) (n m p : ℕ) :
    g0Of c (decide (p < n * n) &&
        PEqualNP.UniformTemplate.adj m ((n * n - 1 - p) / n) ((n * n - 1 - p) % n))
      (decide (p < n * n)) =
      toF (cellN (bnd c) (c.init (((List.range (n * n)).map
        (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n))).map
          (fun b => cond b 1 0))).stk p) := by
  unfold g0Of toF
  funext i
  unfold cellN
  split
  · rfl
  show tb (((List.replicate c.nstk []).set c.kin _).getD _ []) 0 _ =
    tb (((List.replicate c.nstk []).set c.kin _).getD _ []) p _
  rw [getD_set, getD_set]
  have hrep : ∀ j, (List.replicate c.nstk ([] : List ℕ)).getD j [] = [] := fun j => by
    rw [List.getD_eq_getElem?_getD]
    cases h : (List.replicate c.nstk ([] : List ℕ))[j]? with
    | none => rfl
    | some l => rw [List.eq_of_mem_replicate (List.mem_of_getElem? h)]; rfl
  split
  · by_cases hp : p < n * n
    · simp only [hp, decide_true, if_true, Bool.true_and]
      unfold tb
      rw [inp_rev n m p hp]
      simp [hp]
    · simp only [hp, decide_false, Bool.false_eq_true, if_false]
      simp [tb, hp]
  · rw [hrep]
    simp [tb]

end PEqualNP.Outside.L_lib_24719_aux

theorem PEqualNP.Outside.L_lib_24719 : ∀ L : Language Bool, L ∈ PEqualNP.Library.P →
  ∃ (a c q ρ : ℕ) (f0 : Fin a → Bool) (g0 : Bool → Bool → Fin c → Bool) (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool) (F : (Fin a → Bool) → (Fin q → Bool) → Fin a → Bool) (G : (Fin a → Bool) → (Fin q → Bool) → (Fin (2 * ρ + 1) → Fin c → Bool) → Fin c → Bool) (i0 : Fin a) (e : ℕ),
  ∀ (d n m : ℕ) (fl : ℕ → Fin a → Bool) (ce : ℕ → ℕ → Fin c → Bool), e ≤ d → 2 ≤ n →
  let nb : ℕ → ℕ → Fin (2 * ρ + 1) → Fin c → Bool := fun k p j b => decide (ρ ≤ p + j.val ∧ p + j.val < n ^ d + ρ) && ce k (p + j.val - ρ) b;
  let pr : ℕ → Fin q → Bool := fun k j => (List.range (n ^ d)).any (fun p => P j (nb k p));
  fl 0 = f0 →
  (∀ p : ℕ, p < n ^ d → ce 0 p = g0 (decide (p < n * n) && PEqualNP.UniformTemplate.adj m ((n * n - 1 - p) / n) ((n * n - 1 - p) % n)) (decide (p < n * n))) →
  (∀ k : ℕ, fl (k + 1) = F (fl k) (pr k)) →
  (∀ k p : ℕ, p < n ^ d → ce (k + 1) p = G (fl k) (pr k) (nb k p)) →
  ∀ k : ℕ, n ^ e ≤ k → (fl k i0 = true ↔ (List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n)) ∈ L) := by
  intro L hL
  obtain ⟨f, hf, ⟨cM⟩⟩ := hL
  obtain ⟨c, d', hc⟩ :=
    PEqualNP.Outside.L_lib_24719_aux.compileBool cM.tm cM.inputAlphabet cM.outputAlphabet
  obtain ⟨e, he⟩ :=
    PEqualNP.Outside.L_lib_24719_aux.polyBound (Polynomial.C d' * cM.time + Polynomial.C d')
  refine ⟨2 * PEqualNP.Outside.L_lib_24719_aux.bnd c + 1,
    1 + c.nstk * (PEqualNP.Outside.L_lib_24719_aux.bnd c + 1),
    c.nstk * PEqualNP.Outside.L_lib_24719_aux.bnd c, 1,
    PEqualNP.Outside.L_lib_24719_aux.f0Of c, PEqualNP.Outside.L_lib_24719_aux.g0Of c,
    PEqualNP.Outside.L_lib_24719_aux.PfOf c, PEqualNP.Outside.L_lib_24719_aux.FOf c,
    PEqualNP.Outside.L_lib_24719_aux.GOf c, ⟨2 * PEqualNP.Outside.L_lib_24719_aux.bnd c, by omega⟩,
    e, ?_⟩
  intro d n m fl ce hed hn nb pr h0 hinit hF hG k hk
  have hrun : ∀ z : List Bool, ∃ st, st ≤ cM.time.eval z.length ∧
      (flip bind (Turing.TM2.step cM.tm.m))^[st]
        (some (Turing.initList cM.tm (z.map cM.inputAlphabet.invFun))) =
      some (Turing.haltList cM.tm [cM.outputAlphabet.invFun (f z)]) := fun z =>
    ⟨(cM.outputsFun z).steps, (cM.outputsFun z).steps_le_m, (cM.outputsFun z).evals_in_steps⟩
  obtain ⟨st, hst, hev⟩ :=
    hrun ((List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n)))
  have ho := hc _ _ st hev
  simp only [List.length_map, List.length_range] at hst
  have hT : d' * st + d' ≤ d' * cM.time.eval (n * n) + d' := by
    have := Nat.mul_le_mul_left d' hst
    omega
  have ho' := PEqualNP.Outside.L_lib_24719_aux.Code.outputsWithin_mono c _ hT _ ho
  have hbound := he n hn
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hbound
  have hNe : n ^ e ≤ n ^ d := Nat.pow_le_pow_right (by omega) hed
  have hB : 2 ≤ PEqualNP.Outside.L_lib_24719_aux.bnd c := by
    unfold PEqualNP.Outside.L_lib_24719_aux.bnd
    omega
  have hinp : ∀ x ∈ ((List.range (n * n)).map
      (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n))).map (fun b => cond b 1 0),
      x < PEqualNP.Outside.L_lib_24719_aux.bnd c := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨b, _, rfl⟩ := hx
    cases b <;> simp <;> omega
  have hfin := PEqualNP.Outside.L_lib_24719_aux.final c _ _ _ ho' hinp (n ^ d)
    (by simp only [List.length_map, List.length_range]; omega) fl ce h0
    (fun p hp => (hinit p hp).trans (PEqualNP.Outside.L_lib_24719_aux.g0_init c n m p)) hF hG k
    (by omega)
  rw [hfin]
  exact (hf _).symm
