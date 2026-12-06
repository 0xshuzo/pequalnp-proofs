import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1726

open PEqualNP.CircuitLowerBounds

inductive Fm where
  | var (k : ℕ)
  | tt
  | ff
  | conj (a b : Fm)
  | disj (a b : Fm)

def Fm.ev (ρ : ℕ → Bool) : Fm → Bool
  | Fm.var k => ρ k
  | Fm.tt => true
  | Fm.ff => false
  | Fm.conj a b => a.ev ρ && b.ev ρ
  | Fm.disj a b => a.ev ρ || b.ev ρ

def Fm.Ok (o : ℕ) : Fm → Prop
  | Fm.var k => k < o
  | Fm.tt => True
  | Fm.ff => True
  | Fm.conj a b => a.Ok o ∧ b.Ok o
  | Fm.disj a b => a.Ok o ∧ b.Ok o

def Fm.len : Fm → ℕ
  | Fm.var _ => 0
  | Fm.tt => 1
  | Fm.ff => 1
  | Fm.conj a b => a.len + b.len + 1
  | Fm.disj a b => a.len + b.len + 1

def Fm.out : Fm → ℕ → ℕ
  | Fm.var k, _ => k
  | Fm.tt, o => o
  | Fm.ff, o => o
  | Fm.conj a b, o => o + a.len + b.len
  | Fm.disj a b, o => o + a.len + b.len

def Fm.gs : Fm → ℕ → List Gate
  | Fm.var _, _ => []
  | Fm.tt, _ => [⟨GateOp.and, []⟩]
  | Fm.ff, _ => [⟨GateOp.or, []⟩]
  | Fm.conj a b, o => a.gs o ++ b.gs (o + a.len) ++ [⟨GateOp.and, [a.out o, b.out (o + a.len)]⟩]
  | Fm.disj a b, o => a.gs o ++ b.gs (o + a.len) ++ [⟨GateOp.or, [a.out o, b.out (o + a.len)]⟩]

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (G : List Gate) (w : List Bool) : List Bool := G.foldl step w

theorem run_append (G H : List Gate) (w : List Bool) : run (G ++ H) w = run H (run G w) := by
  simp [run, List.foldl_append]

theorem run_ext (G : List Gate) (w : List Bool) :
    ∃ s, run G w = w ++ s ∧ s.length = G.length := by
  induction G generalizing w with
  | nil => exact ⟨[], by simp [run]⟩
  | cons g G ih =>
    obtain ⟨s, hs, hl⟩ := ih (step w g)
    refine ⟨[g.op.eval (g.inputs.map fun i => w.getD i false)] ++ s, ?_, ?_⟩
    · change run G (step w g) = _
      rw [hs]; simp [step]
    · simp [hl]

theorem run_length (G : List Gate) (w : List Bool) : (run G w).length = w.length + G.length := by
  obtain ⟨s, hs, hl⟩ := run_ext G w
  rw [hs]; simp [hl]

theorem run_getD (G : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (run G w).getD i false = w.getD i false := by
  obtain ⟨s, hs, _⟩ := run_ext G w
  rw [hs, List.getD_append _ _ _ _ hi]

theorem gs_length (φ : Fm) (o : ℕ) : (φ.gs o).length = φ.len := by
  induction φ generalizing o with
  | var k => rfl
  | tt => rfl
  | ff => rfl
  | conj a b iha ihb => simp [Fm.gs, Fm.len, iha, ihb]; omega
  | disj a b iha ihb => simp [Fm.gs, Fm.len, iha, ihb]; omega

theorem Fm.ok_mono {φ : Fm} {o o' : ℕ} (h : φ.Ok o) (hle : o ≤ o') : φ.Ok o' := by
  induction φ with
  | var k => exact lt_of_lt_of_le h hle
  | tt => trivial
  | ff => trivial
  | conj a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | disj a b iha ihb => exact ⟨iha h.1, ihb h.2⟩

theorem Fm.ev_congr {φ : Fm} {o : ℕ} (h : φ.Ok o) (ρ ρ' : ℕ → Bool)
    (hρ : ∀ k < o, ρ k = ρ' k) : φ.ev ρ = φ.ev ρ' := by
  induction φ with
  | var k => exact hρ k h
  | tt => rfl
  | ff => rfl
  | conj a b iha ihb => simp [Fm.ev, iha h.1, ihb h.2]
  | disj a b iha ihb => simp [Fm.ev, iha h.1, ihb h.2]

theorem last_getD (w : List Bool) (b : Bool) : (w ++ [b]).getD w.length false = b := by
  simp

theorem sem (φ : Fm) : ∀ (o : ℕ) (w : List Bool), w.length = o → φ.Ok o →
    φ.out o < o + φ.len ∧
    (run (φ.gs o) w).getD (φ.out o) false = φ.ev (fun k => w.getD k false) := by
  induction φ with
  | var k =>
    intro o w hw hok
    exact ⟨by simp only [Fm.out, Fm.len]; exact Nat.lt_of_lt_of_le hok (by omega), by simp [Fm.gs, run, Fm.out, Fm.ev]⟩
  | tt =>
    intro o w hw hok
    refine ⟨by simp [Fm.out, Fm.len], ?_⟩
    simp only [Fm.gs, run, List.foldl_cons, List.foldl_nil, step, Fm.out, Fm.ev]
    rw [← hw, last_getD]; rfl
  | ff =>
    intro o w hw hok
    refine ⟨by simp [Fm.out, Fm.len], ?_⟩
    simp only [Fm.gs, run, List.foldl_cons, List.foldl_nil, step, Fm.out, Fm.ev]
    rw [← hw, last_getD]; rfl
  | conj a b iha ihb =>
    intro o w hw hok
    obtain ⟨ha1, ha2⟩ := iha o w hw hok.1
    have hw1 : (run (a.gs o) w).length = o + a.len := by rw [run_length, gs_length, hw]
    obtain ⟨hb1, hb2⟩ := ihb (o + a.len) (run (a.gs o) w) hw1 (Fm.ok_mono hok.2 (by omega))
    have hw2 : (run (b.gs (o + a.len)) (run (a.gs o) w)).length = o + a.len + b.len := by
      rw [run_length, gs_length, hw1]
    refine ⟨by simp [Fm.out, Fm.len]; omega, ?_⟩
    simp only [Fm.gs, run_append]
    simp only [run, List.foldl_cons, List.foldl_nil, step]
    simp only [run] at hw2 hb2 ha2
    rw [show Fm.out (Fm.conj a b) o = o + a.len + b.len from rfl, ← hw2, last_getD]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id,
      Bool.and_true, Fm.ev]
    rw [hb2]
    have e1 : (List.foldl step (List.foldl step w (a.gs o)) (b.gs (o + a.len))).getD (a.out o) false
        = (List.foldl step w (a.gs o)).getD (a.out o) false := by
      have := run_getD (b.gs (o + a.len)) (run (a.gs o) w) (a.out o) (by rw [hw1]; exact ha1)
      simpa [run] using this
    rw [e1, ha2]
    congr 1
    apply Fm.ev_congr hok.2
    intro k hk
    have := run_getD (a.gs o) w k (by omega)
    simpa [run] using this
  | disj a b iha ihb =>
    intro o w hw hok
    obtain ⟨ha1, ha2⟩ := iha o w hw hok.1
    have hw1 : (run (a.gs o) w).length = o + a.len := by rw [run_length, gs_length, hw]
    obtain ⟨hb1, hb2⟩ := ihb (o + a.len) (run (a.gs o) w) hw1 (Fm.ok_mono hok.2 (by omega))
    have hw2 : (run (b.gs (o + a.len)) (run (a.gs o) w)).length = o + a.len + b.len := by
      rw [run_length, gs_length, hw1]
    refine ⟨by simp [Fm.out, Fm.len]; omega, ?_⟩
    simp only [Fm.gs, run_append]
    simp only [run, List.foldl_cons, List.foldl_nil, step]
    simp only [run] at hw2 hb2 ha2
    rw [show Fm.out (Fm.disj a b) o = o + a.len + b.len from rfl, ← hw2, last_getD]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id,
      Bool.or_false, Fm.ev]
    rw [hb2]
    have e1 : (List.foldl step (List.foldl step w (a.gs o)) (b.gs (o + a.len))).getD (a.out o) false
        = (List.foldl step w (a.gs o)).getD (a.out o) false := by
      have := run_getD (b.gs (o + a.len)) (run (a.gs o) w) (a.out o) (by rw [hw1]; exact ha1)
      simpa [run] using this
    rw [e1, ha2]
    congr 1
    apply Fm.ev_congr hok.2
    intro k hk
    have := run_getD (a.gs o) w k (by omega)
    simpa [run] using this

def RB (o : ℕ) (G : List Gate) : Prop :=
  ∀ j < G.length, ∀ i ∈ (G.getD j ⟨GateOp.or, []⟩).inputs, i < o + j

theorem RB_append {o : ℕ} {G H : List Gate} (hG : RB o G) (hH : RB (o + G.length) H) :
    RB o (G ++ H) := by
  intro j hj i hi
  by_cases h : j < G.length
  · rw [List.getD_append _ _ _ _ h] at hi
    exact hG j h i hi
  · push Not at h
    rw [List.getD_append_right _ _ _ _ h] at hi
    have := hH (j - G.length) (by simp at hj; omega) i hi
    omega

theorem RB_gs (φ : Fm) : ∀ o, φ.Ok o → RB o (φ.gs o) := by
  induction φ with
  | var k => intro o _ j hj; simp [Fm.gs] at hj
  | tt => intro o _ j hj i hi; simp [Fm.gs] at hj; subst hj; simp [Fm.gs] at hi
  | ff => intro o _ j hj i hi; simp [Fm.gs] at hj; subst hj; simp [Fm.gs] at hi
  | conj a b iha ihb =>
    intro o hok
    have hb := ihb (o + a.len) (Fm.ok_mono hok.2 (by omega))
    have hab : RB o (a.gs o ++ b.gs (o + a.len)) :=
      RB_append (iha o hok.1) (by rw [gs_length]; exact hb)
    apply RB_append hab
    intro j hj i hi
    simp at hj; subst hj
    simp [List.getD] at hi
    have s1 := (sem a o (List.replicate o false) (by simp) hok.1).1
    have s2 := (sem b (o + a.len) (List.replicate (o + a.len) false) (by simp)
      (Fm.ok_mono hok.2 (by omega))).1
    simp only [List.length_append, gs_length]
    rcases hi with rfl | rfl <;> omega
  | disj a b iha ihb =>
    intro o hok
    have hb := ihb (o + a.len) (Fm.ok_mono hok.2 (by omega))
    have hab : RB o (a.gs o ++ b.gs (o + a.len)) :=
      RB_append (iha o hok.1) (by rw [gs_length]; exact hb)
    apply RB_append hab
    intro j hj i hi
    simp at hj; subst hj
    simp [List.getD] at hi
    have s1 := (sem a o (List.replicate o false) (by simp) hok.1).1
    have s2 := (sem b (o + a.len) (List.replicate (o + a.len) false) (by simp)
      (Fm.ok_mono hok.2 (by omega))).1
    simp only [List.length_append, gs_length]
    rcases hi with rfl | rfl <;> omega

def MG (G : List Gate) : Prop :=
  ∀ g ∈ G, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem MG_gs (φ : Fm) (o : ℕ) : MG (φ.gs o) := by
  induction φ generalizing o with
  | var k => intro g hg; simp [Fm.gs] at hg
  | tt => intro g hg; simp [Fm.gs] at hg; subst hg; simp
  | ff => intro g hg; simp [Fm.gs] at hg; subst hg; simp
  | conj a b iha ihb =>
    intro g hg
    simp only [Fm.gs, List.mem_append, List.mem_singleton] at hg
    rcases hg with (h | h) | rfl
    · exact iha o g h
    · exact ihb _ g h
    · simp
  | disj a b iha ihb =>
    intro g hg
    simp only [Fm.gs, List.mem_append, List.mem_singleton] at hg
    rcases hg with (h | h) | rfl
    · exact iha o g h
    · exact ihb _ g h
    · simp

def gsL : List Fm → ℕ → List Gate
  | [], _ => []
  | φ :: Φ, o => φ.gs o ++ gsL Φ (o + φ.len)

theorem gsL_length (Φ : List Fm) (o : ℕ) : (gsL Φ o).length = (Φ.map Fm.len).sum := by
  induction Φ generalizing o with
  | nil => rfl
  | cons φ Φ ih => simp [gsL, gs_length, ih]

theorem MG_gsL (Φ : List Fm) (o : ℕ) : MG (gsL Φ o) := by
  induction Φ generalizing o with
  | nil => intro g hg; simp [gsL] at hg
  | cons φ Φ ih =>
    intro g hg
    simp only [gsL, List.mem_append] at hg
    rcases hg with h | h
    · exact MG_gs φ o g h
    · exact ih _ g h

theorem RB_gsL (Φ : List Fm) : ∀ o, (∀ φ ∈ Φ, φ.Ok o) → RB o (gsL Φ o) := by
  induction Φ with
  | nil => intro o _ j hj; simp [gsL] at hj
  | cons φ Φ ih =>
    intro o h
    apply RB_append (RB_gs φ o (h φ (by simp)))
    rw [gs_length]
    exact ih _ (fun ψ hψ => Fm.ok_mono (h ψ (by simp [hψ])) (by omega))

theorem sem_gsL (Φ : List Fm) : ∀ (o : ℕ), (∀ φ ∈ Φ, φ.Ok o) →
    ∀ φ ∈ Φ, ∃ j < o + (gsL Φ o).length, ∀ w : List Bool, w.length = o →
      (run (gsL Φ o) w).getD j false = φ.ev (fun k => w.getD k false) := by
  induction Φ with
  | nil => intro o _ φ hφ; simp at hφ
  | cons ψ Φ ih =>
    intro o h φ hφ
    simp only [gsL, run_append, List.length_append, gs_length]
    rcases List.mem_cons.mp hφ with rfl | hφ
    · refine ⟨φ.out o, ?_, ?_⟩
      · have := (sem φ o (List.replicate o false) (by simp) (h φ (by simp))).1
        omega
      · intro w hw
        have hw1 : (run (φ.gs o) w).length = o + φ.len := by rw [run_length, gs_length, hw]
        obtain ⟨s1, s2⟩ := sem φ o w hw (h φ (by simp))
        rw [run_getD _ _ _ (by rw [hw1]; exact s1), s2]
    · obtain ⟨j, hj, hv⟩ := ih (o + ψ.len)
        (fun χ hχ => Fm.ok_mono (h χ (by simp [hχ])) (by omega)) φ hφ
      refine ⟨j, by omega, ?_⟩
      intro w hw
      have hw1 : (run (ψ.gs o) w).length = o + ψ.len := by rw [run_length, gs_length, hw]
      rw [hv _ hw1]
      apply Fm.ev_congr (h φ (by simp [hφ]))
      intro k hk
      exact run_getD _ _ _ (by omega)

def rho {α : Type} (L : List (α → Bool)) (x : α) (k : ℕ) : Bool := (L.map fun g => g x).getD k false

theorem realize {α : Type} (L : List (α → Bool)) (hL : 0 < L.length) (A : Finset α)
    (Φ : List Fm) (hok : ∀ φ ∈ Φ, φ.Ok L.length) (need : Finset (α → Bool))
    (hneed : ∀ f ∈ need, ∃ φ ∈ Φ, ∀ x ∈ A, φ.ev (rho L x) = f x) :
    ∃ C : Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length + C.size ∧ C.size = (Φ.map Fm.len).sum ∧
      ∀ f ∈ need, ∃ j < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x := by
  refine ⟨⟨gsL Φ L.length, 0⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg; exact MG_gsL Φ _ g hg
  · intro j hj i hi
    exact RB_gsL Φ L.length hok j hj i hi
  · simp [Circuit.size]; omega
  · simp [Circuit.size, gsL_length]
  · intro f hf
    obtain ⟨φ, hφ, hv⟩ := hneed f hf
    obtain ⟨j, hj, hw⟩ := sem_gsL Φ L.length hok φ hφ
    refine ⟨j, by simpa [Circuit.size] using hj, ?_⟩
    intro x hx
    rw [← hv x hx]
    exact hw (L.map fun g => g x) (by simp)

theorem rho_eq {α : Type} (L : List (α → Bool)) (x : α) (k : ℕ) (hk : k < L.length) :
    rho L x k = L[k] x := by
  simp [rho, List.getD_eq_getElem?_getD, hk]

theorem varOf {α : Type} (L : List (α → Bool)) (g : α → Bool) (hg : g ∈ L) :
    ∃ φ : Fm, φ.Ok L.length ∧ φ.len = 0 ∧ ∀ x, φ.ev (rho L x) = g x := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
  exact ⟨Fm.var k, hk, rfl, fun x => rho_eq L x k hk⟩

theorem andAll {α : Type} (L : List (α → Bool)) (G : List (α → Bool)) (hG : ∀ g ∈ G, g ∈ L) :
    ∃ φ : Fm, φ.Ok L.length ∧ ∀ x, φ.ev (rho L x) = G.all (fun g => g x) := by
  induction G with
  | nil => exact ⟨Fm.tt, trivial, fun x => by simp [Fm.ev]⟩
  | cons g G ih =>
    obtain ⟨φ, h1, h2⟩ := ih (fun h hh => hG h (by simp [hh]))
    obtain ⟨ψ, k1, _, k2⟩ := varOf L g (hG g (by simp))
    exact ⟨Fm.conj ψ φ, ⟨k1, h1⟩, fun x => by simp [Fm.ev, k2, h2]⟩

theorem termOf {α : Type} (L : List (α → Bool)) (y : α) :
    ∃ φ : Fm, φ.Ok L.length ∧ ∀ x, (φ.ev (rho L x) = true ↔ ∀ g ∈ L, g y = true → g x = true) := by
  obtain ⟨φ, h1, h2⟩ := andAll L (L.filter (fun g => g y)) (fun g hg => (List.mem_filter.mp hg).1)
  refine ⟨φ, h1, fun x => ?_⟩
  rw [h2]
  simp only [List.all_eq_true, List.mem_filter, and_imp]

theorem orOver {α : Type} (L : List (α → Bool)) (f : α → Bool) (Y : Finset α) :
    ∃ φ : Fm, φ.Ok L.length ∧ ∀ x, (φ.ev (rho L x) = true ↔
      ∃ y ∈ Y, f y = true ∧ ∀ g ∈ L, g y = true → g x = true) := by
  classical
  induction Y using Finset.induction_on with
  | empty => exact ⟨Fm.ff, trivial, fun x => by simp [Fm.ev]⟩
  | insert y Y _ ih =>
    obtain ⟨φ, h1, h2⟩ := ih
    by_cases hy : f y = true
    · obtain ⟨ψ, k1, k2⟩ := termOf L y
      refine ⟨Fm.disj ψ φ, ⟨k1, h1⟩, fun x => ?_⟩
      simp only [Fm.ev, Bool.or_eq_true, k2, h2, Finset.mem_insert]
      constructor
      · rintro (h | ⟨z, hz, h⟩)
        · exact ⟨y, Or.inl rfl, hy, h⟩
        · exact ⟨z, Or.inr hz, h⟩
      · rintro ⟨z, rfl | hz, h⟩
        · exact Or.inl h.2
        · exact Or.inr ⟨z, hz, h⟩
    · refine ⟨φ, h1, fun x => ?_⟩
      rw [h2]
      constructor
      · rintro ⟨z, hz, h⟩; exact ⟨z, Finset.mem_insert_of_mem hz, h⟩
      · rintro ⟨z, hz, h⟩
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact absurd h.1 hy
        · exact ⟨z, hz, h⟩

theorem dnf {α : Type} (L : List (α → Bool)) (A : Finset α) (f : α → Bool)
    (hmono : ∀ x ∈ A, ∀ y ∈ A, (∀ g ∈ L, g y = true → g x = true) → f y = true → f x = true) :
    ∃ φ : Fm, φ.Ok L.length ∧ ∀ x ∈ A, φ.ev (rho L x) = f x := by
  obtain ⟨φ, h1, h2⟩ := orOver L f A
  refine ⟨φ, h1, fun x hx => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [h2]
  constructor
  · rintro ⟨y, hy, hf, hg⟩
    exact hmono x hx y hy hg hf
  · intro hf
    exact ⟨x, hx, hf, fun g _ h => h⟩

theorem build {β γ : Type} (P : γ → Prop) (Q : β → γ → Prop) (T : Finset β)
    (h : ∀ τ ∈ T, ∃ φ, P φ ∧ Q τ φ) :
    ∃ Φ : List γ, (∀ φ ∈ Φ, P φ) ∧ Φ.length ≤ T.card ∧ ∀ τ ∈ T, ∃ φ ∈ Φ, Q τ φ := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, by simp⟩
  | insert y Y hy ih =>
    obtain ⟨Φ, h1, h2, h3⟩ := ih (fun τ hτ => h τ (Finset.mem_insert_of_mem hτ))
    obtain ⟨φ, p1, q1⟩ := h y (Finset.mem_insert_self _ _)
    refine ⟨φ :: Φ, ?_, ?_, ?_⟩
    · intro ψ hψ
      rcases List.mem_cons.mp hψ with rfl | hψ
      · exact p1
      · exact h1 ψ hψ
    · rw [Finset.card_insert_of_notMem hy]; simp; omega
    · intro τ hτ
      rcases Finset.mem_insert.mp hτ with rfl | hτ
      · exact ⟨φ, by simp, q1⟩
      · obtain ⟨ψ, hψ, q⟩ := h3 τ hτ
        exact ⟨ψ, by simp [hψ], q⟩

theorem sum_len_le (Φ : List Fm) (s : ℕ) (h : ∀ φ ∈ Φ, φ.len ≤ s) :
    (Φ.map Fm.len).sum ≤ s * Φ.length := by
  induction Φ with
  | nil => simp
  | cons φ Φ ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := ih (fun ψ hψ => h ψ (by simp [hψ]))
    have := h φ (by simp)
    rw [Nat.mul_succ]; omega

theorem card_image_lt' {β γ : Type} [DecidableEq γ] (s : Finset β) (π : β → γ) (a b : β)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (he : π a = π b) : (s.image π).card < s.card := by
  rcases lt_or_eq_of_le (Finset.card_image_le (s := s) (f := π)) with h | h
  · exact h
  · exact absurd (Finset.card_image_iff.mp h ha hb he) hab

end PEqualNP.Outside.L_lib_1726

open PEqualNP.Outside.L_lib_1726

theorem PEqualNP.Outside.L_lib_1726 :
∀ (n c t : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  (∃ A : Finset W, A.card ≤ c+t ∧ keeps A) →
  ∃ f : Fin E.card × Bool → Finset (Fin t),
    Function.Injective f ∧ (∀ a, (f a).Nonempty) ∧
    (∀ i, Disjoint (f (i,false)) (f (i,true)) ∧
      f (i,false) ∪ f (i,true) ≠ Finset.univ) ∧
    ∀ a i, let u := f (i,false) ∪ f (i,true)
           f a ≠ u ∧ f a ≠ Finset.univ \ u := by
  intro n c t E color hsort hsurj hZ W
  dsimp (config := {zeta := false}) only [W]
  intro bit neg same raw need keeps hA
  obtain ⟨A, hcard, hk⟩ := hA
  have hnb : ∀ i x, neg i x = !bit i x := fun _ _ => rfl
  have hsb : ∀ e x, same e x = true ↔ bit e.1 x = bit e.2 x := by intro e x; simp [same]
  have hbit : ∀ i x, bit i x = true ↔ i ∈ x := by intro i x; simp [bit]
  have hsm : ∀ e x, same e x = true ↔ (e.1 ∈ x ↔ e.2 ∈ x) := by
    intro e x; rw [hsb, Bool.eq_iff_iff, hbit, hbit]
  have hneg : ∀ i x, neg i x = true ↔ i ∉ x := by
    intro i x; rw [hnb, ← hbit]; cases bit i x <;> simp
  have rawF : (fun _ => false) ∈ raw := by simp [raw]
  have rawB : ∀ i, bit i ∈ raw := by intro i; simp [raw]
  have rawS : ∀ e ∈ E, same e ∈ raw := by
    intro e he; simp only [raw, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inr ⟨e, he, rfl⟩)
  have rawN : ∀ e ∈ E, (fun x => !same e x) ∈ raw := by
    intro e he; simp only [raw, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨e, he, rfl⟩
  by_cases hm : E.card = 0
  · refine ⟨fun a => absurd a.1.isLt (by omega), ?_, ?_, ?_, ?_⟩
    · intro a; exact absurd a.1.isLt (by omega)
    · intro a; exact absurd a.1.isLt (by omega)
    · intro a; exact absurd a.isLt (by omega)
    · intro a; exact absurd a.1.isLt (by omega)
  have pair : ∀ j : Fin c, ∃ y ∈ A, (∀ i, color i = j → i ∉ y) ∧
      y ∪ Finset.univ.filter (fun i => color i = j) ∈ A := by
    intro j
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    have memL : ∀ (S : Finset (Fin n)) g, g ∈ (raw ∪ S.image neg).toList ↔ g ∈ raw ∨ ∃ i ∈ S, neg i = g := by
      intro S g; simp [Finset.mem_toList]
    have Lpos : ∀ S : Finset (Fin n), 0 < (raw ∪ S.image neg).toList.length := by
      intro S; exact List.length_pos_of_mem ((memL S _).mpr (Or.inl rawF))
    by_contra hno
    set S : Finset (Fin n) := Finset.univ.filter (fun i => color i ≠ j) with hS
    set L := (raw ∪ S.image neg).toList with hL
    have mono : ∀ x ∈ A, ∀ y ∈ A, (∀ g ∈ L, g y = true → g x = true) → y = x := by
      intro x hx y hy hg
      have h1 : ∀ i, i ∈ y → i ∈ x := fun i hi =>
        (hbit i x).mp (hg (bit i) ((memL S _).mpr (Or.inl (rawB i))) ((hbit i y).mpr hi))
      have h2 : ∀ i, color i ≠ j → i ∈ x → i ∈ y := by
        intro i hc hix; by_contra hiy
        have := hg (neg i) ((memL S _).mpr (Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩)) ((hneg i y).mpr hiy)
        exact (hneg i x).mp this hix
      have h3 : ∀ e ∈ E, same e y = same e x := by
        intro e he
        cases hy' : same e y
        · have := hg (fun x => !same e x) ((memL S _).mpr (Or.inl (rawN e he))) (by simp [hy'])
          simp at this; exact this.symm
        · exact (hg (same e) ((memL S _).mpr (Or.inl (rawS e he))) hy').symm
      set Z : Finset (Fin n) := x \ y with hZdef
      have hZe : ∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z := by
        intro e he
        have h := Bool.eq_iff_iff.mp (h3 e he)
        rw [hsm, hsm] at h
        have a1 := h1 e.1
        have a2 := h1 e.2
        rw [Finset.mem_sdiff, Finset.mem_sdiff]
        tauto
      have hZc := (hZ Z).mp hZe
      by_cases hne : Z = ∅
      · ext i; constructor
        · exact h1 i
        · intro hix; by_contra hiy
          have : i ∈ Z := by simp [hZdef, hix, hiy]
          rw [hne] at this; simp at this
      · obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hi0' := Finset.mem_sdiff.mp hi0
        have hc0 : color i0 = j := by
          by_contra hc; exact hi0'.2 (h2 i0 hc hi0'.1)
        exfalso; apply hno
        refine ⟨y, hy, ?_, ?_⟩
        · intro i hi hiy
          have : i ∈ Z := (hZc i0 i (by rw [hc0, hi])).mp hi0
          exact (Finset.mem_sdiff.mp this).2 hiy
        · convert hx using 1
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (h | h)
            · exact h1 i h
            · exact (Finset.mem_sdiff.mp ((hZc i0 i (by rw [hc0, h])).mp hi0)).1
          · intro hix
            by_cases hiy : i ∈ y
            · exact Or.inl hiy
            · right; by_contra hc; exact hiy (h2 i hc hix)
    have hd : ∀ f ∈ need, ∃ φ : Fm, φ.Ok L.length ∧ ∀ x ∈ A, φ.ev (rho L x) = f x :=
      fun f _ => dnf L A f (fun x hx y hy hg hf => by rw [← mono x hx y hy hg]; exact hf)
    obtain ⟨Φ, h1, _, h3⟩ := build (fun φ : Fm => φ.Ok L.length)
      (fun (f : Finset (Fin n) → Bool) φ => ∀ x ∈ A, φ.ev (rho L x) = f x) need hd
    obtain ⟨C, c1, c2, c3, _, c5⟩ := realize L (Lpos S) A Φ h1 need h3
    have hkS := hk S C.size
    dsimp only at hkS
    obtain ⟨i, hi, hc⟩ := ((hkS.mp ⟨C, c1, c2, c3, le_rfl, c5⟩).1 j)
    exact (Finset.mem_filter.mp hi).2 hc
  have hm1 : 1 ≤ E.card := Nat.one_le_iff_ne_zero.mpr hm
  let cell : (Fin n × Fin n) × Fin 3 → Finset (Fin n) → Bool := fun q x =>
    if q.2 = 0 then (neg q.1.1 x && neg q.1.2 x)
    else if q.2 = 1 then (bit q.1.1 x && neg q.1.2 x) else (neg q.1.1 x && bit q.1.2 x)
  let Q : Finset ((Fin n × Fin n) × Fin 3) := E ×ˢ Finset.univ
  let rA : (Finset (Fin n) → Bool) → Finset (Fin n) → Bool := fun g x => if x ∈ A then g x else false
  have rAne : ∀ g h, rA g ≠ rA h → ∃ x ∈ A, g x ≠ h x := by
    intro g h hne; by_contra hc; push Not at hc; apply hne; funext x
    simp only [rA]; split_ifs with hx
    · exact hc x hx
    · rfl
  have rAeq : ∀ g h, rA g = rA h → ∀ x ∈ A, g x = h x := by
    intro g h he x hx
    have := congrFun he x
    simpa [rA, hx] using this
  have hQ : Q.card = 3 * E.card := by
    simp only [Q, Finset.card_product, Finset.card_univ, Fintype.card_fin]; ring
  have needQ : ∀ f ∈ need, (∃ i, neg i = f) ∨ ∃ q ∈ Q, cell q = f := by
    intro f hf
    simp only [need, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with ((h | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨(e, 0), Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩, rfl⟩
    · exact Or.inr ⟨(e, 1), Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩, rfl⟩
    · exact Or.inr ⟨(e, 2), Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩, rfl⟩
  have sep : Set.InjOn (fun q => rA (cell q)) ↑Q ∧ ∀ q ∈ Q, ∀ r ∈ raw, rA (cell q) ≠ rA r := by
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    have memL : ∀ (S : Finset (Fin n)) g, g ∈ (raw ∪ S.image neg).toList ↔ g ∈ raw ∨ ∃ i ∈ S, neg i = g := by
      intro S g; simp [Finset.mem_toList]
    have Lpos : ∀ S : Finset (Fin n), 0 < (raw ∪ S.image neg).toList.length := by
      intro S; exact List.length_pos_of_mem ((memL S _).mpr (Or.inl rawF))
    by_contra hns
    set S : Finset (Fin n) := Finset.univ with hS
    set L := (raw ∪ S.image neg).toList with hL
    set I := Q.image (fun q => rA (cell q)) with hI
    set T := I \ raw.image rA with hTdef
    have hIQ : I.card ≤ Q.card := Finset.card_image_le
    have hTI : T.card ≤ I.card := Finset.card_le_card Finset.sdiff_subset
    have hT : T.card + 1 ≤ 3 * E.card := by
      rw [← hQ]
      rcases not_and_or.mp hns with h | h
      · have : I.card < Q.card := by
          rw [Set.InjOn] at h; push Not at h
          obtain ⟨a, ha, b, hb, hab, hne⟩ := h
          exact card_image_lt' Q _ a b ha hb hne hab
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hTI this)
      · push Not at h
        obtain ⟨q, hq, r, hr, he⟩ := h
        have : T.card < I.card := by
          apply Finset.card_lt_card
          refine (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
            ⟨rA (cell q), Finset.mem_image_of_mem _ hq, ?_⟩
          intro hT'
          exact (Finset.mem_sdiff.mp hT').2 (he ▸ Finset.mem_image_of_mem _ hr)
        exact Nat.succ_le_of_lt (Nat.lt_of_lt_of_le this hIQ)
    have inL : ∀ g ∈ raw ∪ S.image neg, g ∈ L := fun g hg => Finset.mem_toList.mpr hg
    have negL : ∀ i, neg i ∈ L := fun i => (memL S _).mpr (Or.inr ⟨i, Finset.mem_univ _, rfl⟩)
    have bitL : ∀ i, bit i ∈ L := fun i => (memL S _).mpr (Or.inl (rawB i))
    have hcell : ∀ q ∈ Q, ∃ g1 ∈ L, ∃ g2 ∈ L, ∀ x, cell q x = (g1 x && g2 x) := by
      rintro ⟨e, k⟩ _
      by_cases k0 : k = 0
      · exact ⟨neg e.1, negL _, neg e.2, negL _, fun x => by simp [cell, k0]⟩
      · by_cases k1 : k = 1
        · exact ⟨bit e.1, bitL _, neg e.2, negL _, fun x => by simp [cell, k1]⟩
        · exact ⟨neg e.1, negL _, bit e.2, bitL _, fun x => by simp [cell, k0, k1]⟩
    obtain ⟨Φ1, p1, _, q1⟩ := build (fun φ : Fm => φ.Ok L.length ∧ φ.len ≤ 0)
      (fun (g : Finset (Fin n) → Bool) φ => ∀ x ∈ A, φ.ev (rho L x) = g x) (raw ∪ S.image neg)
      (fun g hg => by
        obtain ⟨φ, a, b, c⟩ := varOf L g (inL g hg)
        exact ⟨φ, ⟨a, b.le⟩, fun x _ => c x⟩)
    obtain ⟨Φ2, p2, l2, q2⟩ := build (fun φ : Fm => φ.Ok L.length ∧ φ.len ≤ 1)
      (fun (g : Finset (Fin n) → Bool) φ => ∀ x ∈ A, φ.ev (rho L x) = g x) T
      (fun τ hτ => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hτ).1
        obtain ⟨g1, hg1, g2, hg2, hc⟩ := hcell q hq
        obtain ⟨φ1, a1, b1, c1⟩ := varOf L g1 hg1
        obtain ⟨φ2, a2, b2, c2⟩ := varOf L g2 hg2
        refine ⟨Fm.conj φ1 φ2, ⟨⟨a1, a2⟩, by simp [Fm.len, b1, b2]⟩, fun x hx => ?_⟩
        simp only [Fm.ev, c1, c2, rA, hx, if_true, hc])
    have hok : ∀ φ ∈ Φ1 ++ Φ2, φ.Ok L.length := by
      intro φ hφ
      rcases List.mem_append.mp hφ with h | h
      · exact (p1 φ h).1
      · exact (p2 φ h).1
    have hneed : ∀ f ∈ need, ∃ φ ∈ Φ1 ++ Φ2, ∀ x ∈ A, φ.ev (rho L x) = f x := by
      intro f hf
      rcases needQ f hf with ⟨i, rfl⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨φ, hφ, h⟩ := q1 (neg i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        exact ⟨φ, List.mem_append_left _ hφ, h⟩
      · by_cases hτ : rA (cell q) ∈ T
        · obtain ⟨φ, hφ, h⟩ := q2 _ hτ
          refine ⟨φ, List.mem_append_right _ hφ, fun x hx => ?_⟩
          rw [h x hx]; simp [rA, hx]
        · have hI' : rA (cell q) ∈ I := Finset.mem_image_of_mem _ hq
          have : rA (cell q) ∈ raw.image rA := by
            by_contra hc; exact hτ (Finset.mem_sdiff.mpr ⟨hI', hc⟩)
          obtain ⟨r, hr, hre⟩ := Finset.mem_image.mp this
          obtain ⟨φ, hφ, h⟩ := q1 r (Finset.mem_union_left _ hr)
          refine ⟨φ, List.mem_append_left _ hφ, fun x hx => ?_⟩
          rw [h x hx]; exact rAeq _ _ hre x hx
    obtain ⟨C, c1, c2, c3, c4, c5⟩ := realize L (Lpos S) A (Φ1 ++ Φ2) hok need hneed
    have hsz : C.size ≤ T.card := by
      rw [c4, List.map_append, List.sum_append]
      have s1 := sum_len_le Φ1 0 (fun φ h => (p1 φ h).2)
      have s2 := sum_len_le Φ2 1 (fun φ h => (p2 φ h).2)
      rw [Nat.zero_mul] at s1
      rw [Nat.one_mul] at s2
      rw [Nat.le_zero.mp s1, Nat.zero_add]
      exact le_trans s2 l2
    have hkS := hk S C.size
    dsimp only at hkS
    have hR := (hkS.mp ⟨C, c1, c2, c3, le_rfl, c5⟩).2
    rw [hS, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel_left] at hR
    exact absurd (le_trans hR hsz) (Nat.not_le.mpr (Nat.lt_of_succ_le hT))
  obtain ⟨hinj, hraw⟩ := sep
  let ed : Fin E.card → Fin n × Fin n := fun i => (E.equivFin.symm i).val
  have edE : ∀ i, ed i ∈ E := fun i => (E.equivFin.symm i).property
  have edinj : Function.Injective ed := fun a b h => E.equivFin.symm.injective (Subtype.ext h)
  let σ : Finset (Fin n) → Fin E.card → Bool × Bool := fun x i => (cell (ed i, 1) x, cell (ed i, 2) x)
  have Kcl : ∀ j : Fin c, ∀ e ∈ E, (color e.1 = j ↔ color e.2 = j) := by
    intro j e he
    have := ((hZ (Finset.univ.filter (fun i => color i = j))).mpr
      (by intro i i' h; simp [h])) e he
    simpa using this
  have bitU : ∀ (i : Fin n) (y K : Finset (Fin n)), bit i (y ∪ K) = (bit i y || bit i K) := by
    intro i y K
    apply Bool.eq_iff_iff.mpr
    rw [hbit, Bool.or_eq_true, hbit, hbit, Finset.mem_union]
  have bitK : ∀ (i : Fin n) (j : Fin c), bit i (Finset.univ.filter (fun i => color i = j)) = decide (color i = j) := by
    intro i j
    apply Bool.eq_iff_iff.mpr
    rw [hbit, decide_eq_true_iff, Finset.mem_filter]
    simp
  have σinv : ∀ (j : Fin c) (y : Finset (Fin n)), (∀ i, color i = j → i ∉ y) →
      σ (y ∪ Finset.univ.filter (fun i => color i = j)) = σ y := by
    intro j y hy
    funext i
    have he := Kcl j (ed i) (edE i)
    have hy' : ∀ i, color i = j → bit i y = false := by
      intro i hi; rw [Bool.eq_false_iff]; intro h; exact hy i hi ((hbit i y).mp h)
    simp only [σ, cell, hnb, bitU, bitK]
    by_cases h1 : color (ed i).1 = j
    · have h2 := he.mp h1
      simp [h1, h2, hy' _ h1, hy' _ h2]
    · have h2 : ¬ color (ed i).2 = j := fun h => h1 (he.mpr h)
      simp [h1, h2]
  let hk' : ℕ → Finset (Fin n) → (Fin E.card → Bool × Bool) × Finset (Fin n) :=
    fun k x => (σ x, x.filter (fun i => k ≤ (color i).val))
  have stepk : ∀ k, k < c → (A.image (hk' (k+1))).card < (A.image (hk' k)).card := by
    intro k hkc
    have himg : A.image (hk' (k+1)) = (A.image (hk' k)).image
        (fun p => (p.1, p.2.filter (fun i => k+1 ≤ (color i).val))) := by
      rw [Finset.image_image]
      congr 1
      funext x
      simp only [hk', Function.comp, Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro i _
      constructor
      · intro h; exact ⟨by omega, h⟩
      · intro h; exact h.2
    rw [himg]
    obtain ⟨y, hy, hyK, hyA⟩ := pair ⟨k, hkc⟩
    obtain ⟨i0, hi0⟩ := hsurj ⟨k, hkc⟩
    apply card_image_lt' _ _ (hk' k y) (hk' k (y ∪ Finset.univ.filter (fun i => color i = ⟨k, hkc⟩)))
      (Finset.mem_image_of_mem _ hy) (Finset.mem_image_of_mem _ hyA)
    · intro h
      have := congrArg (fun p => i0 ∈ p.2) h
      simp only [hk', Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at this
      have hi0y := hyK i0 hi0
      have hv : (color i0).val = k := by rw [hi0]
      simp [hi0y, hi0] at this
    · simp only [hk']
      rw [σinv _ y hyK]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      by_cases hc : color i = ⟨k, hkc⟩
      · simp [hc]
      · simp [hc]
  have count : ∀ k ≤ c, (A.image (hk' k)).card + k ≤ A.card := by
    intro k
    induction k with
    | zero => intro _; simpa using Finset.card_image_le
    | succ k ih =>
      intro hkc
      have h1 := stepk k (by omega)
      have h2 := ih (by omega)
      omega
  have hΛ : (A.image σ).card + c ≤ A.card := by
    have h := count c le_rfl
    have e : A.image (hk' c) = (A.image σ).image (fun s => (s, (∅ : Finset (Fin n)))) := by
      rw [Finset.image_image]
      congr 1
      funext x
      simp only [hk', Function.comp]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
      intro _; exact (color i).isLt
    rw [e, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)] at h
    exact h
  have hΛt : (A.image σ).card ≤ t := by omega
  have σmem : ∀ x ∈ A, σ x ∈ A.image σ := fun x hx => Finset.mem_image_of_mem σ hx
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := {s // s ∈ A.image σ}) (β := Fin t)
    (by rw [Fintype.card_coe, Fintype.card_fin]; exact hΛt)
  let pick : Fin E.card × Bool → (Fin E.card → Bool × Bool) → Bool :=
    fun a s => if a.2 then (s a.1).2 else (s a.1).1
  let F : Fin E.card × Bool → Finset (Fin t) :=
    fun a => Finset.univ.filter (fun l => ∃ s : {s // s ∈ A.image σ}, emb s = l ∧ pick a s.1 = true)
  have memF : ∀ a x (hx : x ∈ A), emb ⟨σ x, σmem x hx⟩ ∈ F a ↔ pick a (σ x) = true := by
    intro a x hx
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, hp⟩
      have := emb.injective hs
      subst this
      exact hp
    · intro h; exact ⟨_, rfl, h⟩
  have fromF : ∀ a l, l ∈ F a → ∃ x, ∃ hx : x ∈ A, emb ⟨σ x, σmem x hx⟩ = l := by
    intro a l hl
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    obtain ⟨⟨s, hs⟩, rfl, _⟩ := hl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨x, hx, rfl⟩
  let qa : Fin E.card × Bool → (Fin n × Fin n) × Fin 3 := fun a => (ed a.1, if a.2 then 2 else 1)
  have hqa : ∀ a, qa a ∈ Q := fun a => Finset.mem_product.mpr ⟨edE a.1, Finset.mem_univ _⟩
  have hpick : ∀ a x, pick a (σ x) = cell (qa a) x := by
    rintro ⟨i, b⟩ x
    cases b <;> rfl
  have cellOr : ∀ e x, (cell (e, 1) x || cell (e, 2) x) = !same e x := by
    intro e x
    have h := hsb e x
    have c1 : cell (e, 1) x = (bit e.1 x && !bit e.2 x) := rfl
    have c2 : cell (e, 2) x = (!bit e.1 x && bit e.2 x) := rfl
    rw [c1, c2]
    revert h
    generalize same e x = s0
    generalize bit e.1 x = b1
    generalize bit e.2 x = b2
    cases s0 <;> cases b1 <;> cases b2 <;> simp
  have cellAnd : ∀ e x, (cell (e, 1) x && cell (e, 2) x) = false := by
    intro e x
    simp only [cell, hnb]
    cases bit e.1 x <;> cases bit e.2 x <;> rfl
  have cell0 : ∀ e x, cell (e, 0) x = true → cell (e, 1) x = false ∧ cell (e, 2) x = false := by
    intro e x
    simp only [cell, hnb]
    cases bit e.1 x <;> cases bit e.2 x <;> simp
  have pf : ∀ i x, pick (i, false) (σ x) = cell (ed i, 1) x := fun _ _ => rfl
  have pt : ∀ i x, pick (i, true) (σ x) = cell (ed i, 2) x := fun _ _ => rfl
  have memU : ∀ i x (hx : x ∈ A), (emb ⟨σ x, σmem x hx⟩ ∈ F (i, false) ∨ emb ⟨σ x, σmem x hx⟩ ∈ F (i, true)) ↔
      same (ed i) x = false := by
    intro i x hx
    rw [memF _ x hx, memF _ x hx, pf, pt]
    have := cellOr (ed i) x
    revert this
    generalize cell (ed i, 1) x = b1
    generalize cell (ed i, 2) x = b2
    generalize same (ed i) x = s0
    cases s0 <;> cases b1 <;> cases b2 <;> simp
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hagree : ∀ x ∈ A, cell (qa a) x = cell (qa b) x := by
      intro x hx
      apply Bool.eq_iff_iff.mpr
      rw [← hpick, ← hpick, ← memF a x hx, ← memF b x hx, hab]
    have hrA : rA (cell (qa a)) = rA (cell (qa b)) := by
      funext x
      simp only [rA]
      split_ifs with hx
      · exact hagree x hx
      · rfl
    have hq := hinj (hqa a) (hqa b) hrA
    obtain ⟨i, ba⟩ := a
    obtain ⟨i', bb⟩ := b
    simp only [qa, Prod.mk.injEq] at hq
    have hi := edinj hq.1
    subst hi
    have h2 := congrArg Fin.val hq.2
    cases ba <;> cases bb
    · rfl
    · exact absurd h2 (by simp)
    · exact absurd h2 (by simp)
    · rfl
  · intro a
    obtain ⟨x, hx, hne⟩ := rAne _ _ (hraw (qa a) (hqa a) _ rawF)
    refine ⟨emb ⟨σ x, σmem x hx⟩, (memF a x hx).mpr ?_⟩
    rw [hpick]
    simpa using hne
  · intro i
    constructor
    · rw [Finset.disjoint_left]
      intro l h1 h2
      obtain ⟨x, hx, rfl⟩ := fromF _ l h1
      have a1 := (memF _ x hx).mp h1
      have a2 := (memF _ x hx).mp h2
      rw [pf] at a1
      rw [pt] at a2
      have := cellAnd (ed i) x
      rw [a1, a2] at this
      exact Bool.noConfusion this
    · intro hu
      have q0 : (ed i, (0 : Fin 3)) ∈ Q := Finset.mem_product.mpr ⟨edE i, Finset.mem_univ _⟩
      obtain ⟨x, hx, hne⟩ := rAne _ _ (hraw _ q0 _ rawF)
      have h0 : cell (ed i, 0) x = true := by simpa using hne
      have hl := Finset.mem_union.mp ((Finset.ext_iff.mp hu (emb ⟨σ x, σmem x hx⟩)).mpr
        (Finset.mem_univ _))
      rw [memF _ x hx, memF _ x hx, pf, pt] at hl
      have := cell0 (ed i) x h0
      rw [this.1, this.2] at hl
      simp at hl
  · intro a i
    constructor
    · intro hfa
      obtain ⟨x, hx, hne⟩ := rAne _ _ (hraw (qa a) (hqa a) _ (rawN _ (edE i)))
      have h1 := memF a x hx
      rw [hfa, Finset.mem_union, memU i x hx, hpick] at h1
      apply hne
      revert h1
      generalize cell (qa a) x = b1
      generalize same (ed i) x = s0
      cases s0 <;> cases b1 <;> simp
    · intro hfa
      obtain ⟨x, hx, hne⟩ := rAne _ _ (hraw (qa a) (hqa a) _ (rawS _ (edE i)))
      have h1 := memF a x hx
      rw [hfa, Finset.mem_sdiff, Finset.mem_union, memU i x hx, hpick] at h1
      simp only [Finset.mem_univ, true_and] at h1
      apply hne
      revert h1
      generalize cell (qa a) x = b1
      generalize same (ed i) x = s0
      cases s0 <;> cases b1 <;> simp
