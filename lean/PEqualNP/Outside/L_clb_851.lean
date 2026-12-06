import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_clb_851_aux

open Finset

/-! Binary search along the chain `0, 1, ..., N` (with `N = 2^t + 1`).  A search step records the
value read at the queried point and a direction bit (`true`: go right).  Each leaf of the search
tree gives one vector `E cl + E cr`, where `cl`, `cr` are the coordinates of the two end points of
the final unit interval.  The coordinate of a queried point is the list of steps leading to it
(most recent first) together with the value read there. -/

/-- one search step: the value read and the direction -/
abbrev Stp (r : ℕ) := Fin (r + 1) × Bool

/-- coordinates: the two outer end points, and one per (path, value) -/
abbrev Crd (r : ℕ) := Bool ⊕ (List (Stp r) × Fin (r + 1))

/-- the interval reached after a path (most recent step first) -/
def st (N : ℕ) {r : ℕ} : List (Stp r) → ℕ × ℕ
  | [] => (0, N)
  | ((_, b) :: π) =>
      if b then (((st N π).1 + (st N π).2) / 2, (st N π).2)
      else ((st N π).1, ((st N π).1 + (st N π).2) / 2)

/-- data of a leaf: final path, coordinates and values of the two end points -/
structure Lf (r : ℕ) where
  pi : List (Stp r)
  cl : Crd r
  cr : Crd r
  al : Fin (r + 1)
  be : Fin (r + 1)

/-- run the search from the state `π` along the remaining steps -/
def gad (N : ℕ) {r : ℕ} :
    List (Stp r) → Crd r → Crd r → Fin (r + 1) → Fin (r + 1) → List (Stp r) → Lf r
  | π, cL, cR, α, β, [] => ⟨π, cL, cR, α, β⟩
  | π, cL, cR, α, β, ((a, b) :: rest) =>
      if (st N π).2 ≤ (st N π).1 + 1 then ⟨π, cL, cR, α, β⟩
      else if b then gad N ((a, b) :: π) (Sum.inr (π, a)) cR a β rest
      else gad N ((a, b) :: π) cL (Sum.inr (π, a)) α a rest

theorem gad_nil (N : ℕ) {r : ℕ} (π : List (Stp r)) (cL cR : Crd r) (α β : Fin (r + 1)) :
    gad N π cL cR α β [] = ⟨π, cL, cR, α, β⟩ := by
  simp [gad]

theorem gad_stop (N : ℕ) {r : ℕ} (π : List (Stp r)) (cL cR : Crd r) (α β : Fin (r + 1))
    (x : Stp r) (l : List (Stp r)) (h : (st N π).2 ≤ (st N π).1 + 1) :
    gad N π cL cR α β (x :: l) = ⟨π, cL, cR, α, β⟩ := by
  obtain ⟨a, b⟩ := x
  simp [gad, h]

theorem gad_true (N : ℕ) {r : ℕ} (π : List (Stp r)) (cL cR : Crd r) (α β : Fin (r + 1))
    (a : Fin (r + 1)) (l : List (Stp r)) (h : ¬ (st N π).2 ≤ (st N π).1 + 1) :
    gad N π cL cR α β ((a, true) :: l) = gad N ((a, true) :: π) (Sum.inr (π, a)) cR a β l := by
  simp [gad, h]

theorem gad_false (N : ℕ) {r : ℕ} (π : List (Stp r)) (cL cR : Crd r) (α β : Fin (r + 1))
    (a : Fin (r + 1)) (l : List (Stp r)) (h : ¬ (st N π).2 ≤ (st N π).1 + 1) :
    gad N π cL cR α β ((a, false) :: l) = gad N ((a, false) :: π) cL (Sum.inr (π, a)) α a l := by
  simp [gad, h]

theorem st_true (N : ℕ) {r : ℕ} (π : List (Stp r)) (a : Fin (r + 1)) :
    st N ((a, true) :: π) = (((st N π).1 + (st N π).2) / 2, (st N π).2) := by
  simp [st]

theorem st_false (N : ℕ) {r : ℕ} (π : List (Stp r)) (a : Fin (r + 1)) :
    st N ((a, false) :: π) = ((st N π).1, ((st N π).1 + (st N π).2) / 2) := by
  simp [st]

/-! ### Every leaf is a unit interval inside `[0, N]` -/

theorem ok_gad (N : ℕ) {r : ℕ} :
    ∀ (l : List (Stp r)) (π : List (Stp r)) (cL cR : Crd r) (α β : Fin (r + 1)),
      (st N π).1 < (st N π).2 → (st N π).2 ≤ N → (st N π).2 ≤ (st N π).1 + 2 ^ l.length →
      (st N (gad N π cL cR α β l).pi).2 = (st N (gad N π cL cR α β l).pi).1 + 1 ∧
      (st N (gad N π cL cR α β l).pi).2 ≤ N
  | [], π, cL, cR, α, β, h1, h2, h3 => by
      rw [gad_nil]
      simp only [List.length_nil, pow_zero] at h3
      dsimp only
      exact ⟨by omega, h2⟩
  | ((a, b) :: rest), π, cL, cR, α, β, h1, h2, h3 => by
      by_cases h4 : (st N π).2 ≤ (st N π).1 + 1
      · rw [gad_stop N π cL cR α β _ _ h4]
        dsimp only
        exact ⟨by omega, h2⟩
      · rw [List.length_cons, pow_succ] at h3
        generalize hP : 2 ^ rest.length = P at h3
        cases b
        · rw [gad_false N π cL cR α β a rest h4]
          apply ok_gad N rest
          all_goals rw [st_false]
          all_goals simp only
          all_goals omega
        · rw [gad_true N π cL cR α β a rest h4]
          apply ok_gad N rest
          all_goals rw [st_true]
          all_goals simp only
          all_goals omega

/-! ### The YES side: the leaves read along `q` give a telescoping sum -/

def vecE {M : Type*} [AddCommGroup M] {r : ℕ} (E : Crd r → M) (L : Lf r) : M := E L.cl + E L.cr

def actQ (N : ℕ) {r : ℕ} (q : ℕ → Fin (r + 1)) (L : Lf r) : Prop :=
  q (st N L.pi).1 = L.al ∧ q (st N L.pi).2 = L.be

theorem two_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from by decide, zero_smul]

theorem yes_gad (N : ℕ) {r : ℕ} (q : ℕ → Fin (r + 1)) {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] (E : Crd r → M) :
    ∀ (k : ℕ) (π : List (Stp r)) (cL cR : Crd r) (α β : Fin (r + 1)),
      q (st N π).1 = α → q (st N π).2 = β →
      E cL + E cR ∈ Submodule.span (ZMod 2)
        ((fun f : Fin k → Stp r => vecE E (gad N π cL cR α β (List.ofFn f))) ''
          {f | actQ N q (gad N π cL cR α β (List.ofFn f))})
  | 0, π, cL, cR, α, β, h1, h2 => by
      apply Submodule.subset_span
      refine ⟨Fin.elim0, ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, List.ofFn_zero, gad_nil, actQ]
        exact ⟨h1, h2⟩
      · simp only [List.ofFn_zero, gad_nil, vecE]
  | (k + 1), π, cL, cR, α, β, h1, h2 => by
      by_cases h3 : (st N π).2 ≤ (st N π).1 + 1
      · apply Submodule.subset_span
        refine ⟨fun _ => (α, false), ?_, ?_⟩
        · simp only [Set.mem_ofPred_eq]
          rw [List.ofFn_succ, gad_stop N π cL cR α β _ _ h3]
          exact ⟨h1, h2⟩
        · simp only
          rw [List.ofFn_succ, gad_stop N π cL cR α β _ _ h3]
          rfl
      · obtain ⟨a, ha⟩ : ∃ a, a = q (((st N π).1 + (st N π).2) / 2) := ⟨_, rfl⟩
        have hl := yes_gad N q E k ((a, false) :: π) cL (Sum.inr (π, a)) α a
          (by rw [st_false]; exact h1) (by rw [st_false]; exact ha.symm)
        have hr := yes_gad N q E k ((a, true) :: π) (Sum.inr (π, a)) cR a β
          (by rw [st_true]; exact ha.symm) (by rw [st_true]; exact h2)
        have e : (E cL + E (Sum.inr (π, a))) + (E (Sum.inr (π, a)) + E cR) = E cL + E cR := by
          rw [add_assoc, ← add_assoc (E (Sum.inr (π, a))) (E (Sum.inr (π, a))), two_self,
            zero_add]
        rw [← e]
        refine Submodule.add_mem _ (Submodule.span_mono ?_ hl) (Submodule.span_mono ?_ hr)
        · rintro _ ⟨f, hf, rfl⟩
          refine ⟨Fin.cons (a, false) f, ?_, ?_⟩
          · simp only [Set.mem_ofPred_eq] at hf ⊢
            rw [List.ofFn_cons, gad_false N π cL cR α β a _ h3]
            exact hf
          · simp only
            rw [List.ofFn_cons, gad_false N π cL cR α β a _ h3]
        · rintro _ ⟨f, hf, rfl⟩
          refine ⟨Fin.cons (a, true) f, ?_, ?_⟩
          · simp only [Set.mem_ofPred_eq] at hf ⊢
            rw [List.ofFn_cons, gad_true N π cL cR α β a _ h3]
            exact hf
          · simp only
            rw [List.ofFn_cons, gad_true N π cL cR α β a _ h3]

/-! ### The NO side: a two-colouring of the coordinates -/

/-- `none`: every answer so far was correct; `some c`: an answer was wrong, and `c` is the
true status at the first wrong answer -/
def mode (N : ℕ) {r : ℕ} (m : ℕ → Fin (r + 1) → Bool) : List (Stp r) → Option Bool
  | [] => none
  | ((a, b) :: π) =>
      match mode N m π with
      | some c => some c
      | none => if m (((st N π).1 + (st N π).2) / 2) a = b then some b else none

def yv (N : ℕ) {r : ℕ} (m : ℕ → Fin (r + 1) → Bool) : Crd r → Bool
  | Sum.inl b => b
  | Sum.inr (π, a) =>
      match mode N m π with
      | some c => c
      | none => m (((st N π).1 + (st N π).2) / 2) a

def Good (N : ℕ) {r : ℕ} (m : ℕ → Fin (r + 1) → Bool) (L : Lf r) : Prop :=
  (∀ c, mode N m L.pi = some c → yv N m L.cl = c ∧ yv N m L.cr = c) ∧
  (mode N m L.pi = none → yv N m L.cl = false ∧ yv N m L.cr = true ∧
     m (st N L.pi).1 L.al = false ∧ m (st N L.pi).2 L.be = true)

theorem good_gad (N : ℕ) {r : ℕ} (m : ℕ → Fin (r + 1) → Bool) :
    ∀ (l : List (Stp r)) (π : List (Stp r)) (cL cR : Crd r) (α β : Fin (r + 1)),
      Good N m ⟨π, cL, cR, α, β⟩ → Good N m (gad N π cL cR α β l)
  | [], π, cL, cR, α, β, h => by rw [gad_nil]; exact h
  | ((a, b) :: rest), π, cL, cR, α, β, h => by
      by_cases h4 : (st N π).2 ≤ (st N π).1 + 1
      · rw [gad_stop N π cL cR α β _ _ h4]; exact h
      · obtain ⟨hs, hn⟩ := h
        simp only at hs hn
        cases b
        · rw [gad_false N π cL cR α β a rest h4]
          apply good_gad N m rest
          cases hm : mode N m π with
          | some c =>
            obtain ⟨hc1, hc2⟩ := hs c hm
            refine ⟨?_, ?_⟩
            · intro c' hc'
              simp only [mode, hm, Option.some.injEq] at hc'
              subst hc'
              simp only [yv, hm]
              exact ⟨hc1, trivial⟩
            · intro hc'
              simp [mode, hm] at hc'
          | none =>
            obtain ⟨h1, h2, h3, h5⟩ := hn hm
            cases hma : m (((st N π).1 + (st N π).2) / 2) a
            · refine ⟨?_, ?_⟩
              · intro c' hc'
                simp only [mode, hm, hma, ite_true, Option.some.injEq] at hc'
                subst hc'
                simp only [yv, hm, hma]
                exact ⟨h1, trivial⟩
              · intro hc'
                simp [mode, hm, hma] at hc'
            · refine ⟨?_, ?_⟩
              · intro c' hc'
                simp [mode, hm, hma] at hc'
              · intro _
                refine ⟨h1, ?_, ?_, ?_⟩
                all_goals simp [yv, hm, hma, st_false, h3]
        · rw [gad_true N π cL cR α β a rest h4]
          apply good_gad N m rest
          cases hm : mode N m π with
          | some c =>
            obtain ⟨hc1, hc2⟩ := hs c hm
            refine ⟨?_, ?_⟩
            · intro c' hc'
              simp only [mode, hm, Option.some.injEq] at hc'
              subst hc'
              simp only [yv, hm]
              exact ⟨trivial, hc2⟩
            · intro hc'
              simp [mode, hm] at hc'
          | none =>
            obtain ⟨h1, h2, h3, h5⟩ := hn hm
            cases hma : m (((st N π).1 + (st N π).2) / 2) a
            · refine ⟨?_, ?_⟩
              · intro c' hc'
                simp [mode, hm, hma] at hc'
              · intro _
                refine ⟨?_, h2, ?_, ?_⟩
                all_goals simp [yv, hm, hma, st_true, h5]
            · refine ⟨?_, ?_⟩
              · intro c' hc'
                simp only [mode, hm, hma, ite_true, Option.some.injEq] at hc'
                subst hc'
                simp only [yv, hm, hma]
                exact ⟨trivial, h2⟩
              · intro hc'
                simp [mode, hm, hma] at hc'

/-! ### Assembling the gate -/

noncomputable def eqv (t r : ℕ) : (Fin (t + 1) → Stp r) ≃ Fin ((2 * (r + 1)) ^ (t + 1)) :=
  Fintype.equivFinOfCardEq (by
    simp only [Stp, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring)

noncomputable def LL (t r : ℕ) (j : Fin ((2 * (r + 1)) ^ (t + 1))) : Lf r :=
  gad (2 ^ t + 1) [] (Sum.inl false) (Sum.inl true) 0 0 (List.ofFn ((eqv t r).symm j))

noncomputable def SS (t r : ℕ) : Finset (Crd r) :=
  insert (Sum.inl false) (insert (Sum.inl true)
    ((univ.image (fun j => (LL t r j).cl)) ∪ (univ.image (fun j => (LL t r j).cr))))

noncomputable def io (t r : ℕ) (i : Fin (SS t r).card) : Crd r := ((SS t r).equivFin.symm i).1

noncomputable def EE (t r : ℕ) (c : Crd r) : Fin (SS t r).card → ZMod 2 :=
  fun i => if io t r i = c then 1 else 0

def pos (t : ℕ) (x : ℕ) : Fin (2 ^ t + 2) := ⟨min x (2 ^ t + 1), by omega⟩

theorem mem_SS_l (t r : ℕ) (j) : (LL t r j).cl ∈ SS t r := by
  simp [SS]

theorem mem_SS_r (t r : ℕ) (j) : (LL t r j).cr ∈ SS t r := by
  simp [SS]

theorem mem_SS_0 (t r : ℕ) : (Sum.inl false : Crd r) ∈ SS t r := by
  simp [SS]

theorem mem_SS_1 (t r : ℕ) : (Sum.inl true : Crd r) ∈ SS t r := by
  simp [SS]

theorem io_eq (t r : ℕ) (c : Crd r) (hc : c ∈ SS t r) (i : Fin (SS t r).card) :
    io t r i = c ↔ i = (SS t r).equivFin ⟨c, hc⟩ := by
  constructor
  · intro h
    have h2 : (SS t r).equivFin.symm i = ⟨c, hc⟩ := Subtype.ext h
    rw [← h2, Equiv.apply_symm_apply]
  · rintro rfl
    simp [io]

theorem ok_top (t r : ℕ) (j : Fin ((2 * (r + 1)) ^ (t + 1))) :
    (st (2 ^ t + 1) (LL t r j).pi).2 = (st (2 ^ t + 1) (LL t r j).pi).1 + 1 ∧
      (st (2 ^ t + 1) (LL t r j).pi).2 ≤ 2 ^ t + 1 := by
  unfold LL
  have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have h2 : 2 ^ (t + 1) = 2 ^ t * 2 := pow_succ 2 t
  apply ok_gad
  · simp [st]
  · simp [st]
  · simp only [st, List.length_ofFn]
    omega

noncomputable def phi {d : ℕ} (Y : Fin d → ZMod 2) : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun g := ∑ i, Y i * g i
  map_add' g h := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c g := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)

theorem phi_EE (t r : ℕ) (Yb : Crd r → ZMod 2) (c : Crd r) (hc : c ∈ SS t r) :
    phi (fun i => Yb (io t r i)) (EE t r c) = Yb c := by
  simp only [phi, LinearMap.coe_mk, AddHom.coe_mk, EE]
  rw [Finset.sum_eq_single ((SS t r).equivFin ⟨c, hc⟩)]
  · have : io t r ((SS t r).equivFin ⟨c, hc⟩) = c := (io_eq t r c hc _).2 rfl
    simp [this]
  · intro i _ hi
    have : io t r i ≠ c := fun h => hi ((io_eq t r c hc i).1 h)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- the status of a point: `true` when its colour is its own index -/
def mm (t r : ℕ) (w : Fin (2 ^ t + 2) → Option (Fin r)) (x : ℕ) (a : Fin (r + 1)) : Bool :=
  if x = 0 then false else if x = 2 ^ t + 1 then true
  else decide ((w (pos t x)).map (fun u : Fin r => (u : ℕ)) = some (a : ℕ))

def col (t r : ℕ) (w : Fin (2 ^ t + 2) → Option (Fin r)) (i : Fin (2 ^ t + 2))
    (a : Fin (r + 1)) : ℕ :=
  if (i : ℕ) = 0 then 1
  else if (i : ℕ) = 2 ^ t + 1 then 2 ^ t + 1
  else if (w i).map (fun u : Fin r => (u : ℕ)) = some (a : ℕ) then (i : ℕ) else (i : ℕ) + 1

theorem col_lo (t r : ℕ) (w : Fin (2 ^ t + 2) → Option (Fin r)) (x : ℕ) (a : Fin (r + 1))
    (hx : x ≤ 2 ^ t + 1) (hm : mm t r w x a = false) : col t r w (pos t x) a = x + 1 := by
  have e : min x (2 ^ t + 1) = x := by omega
  unfold col mm at *
  simp only [pos, e] at *
  split_ifs at hm ⊢ <;> simp_all

theorem col_hi (t r : ℕ) (w : Fin (2 ^ t + 2) → Option (Fin r)) (x : ℕ) (a : Fin (r + 1))
    (hx : x ≤ 2 ^ t + 1) (hm : mm t r w x a = true) : col t r w (pos t x) a = x := by
  have e : min x (2 ^ t + 1) = x := by omega
  unfold col mm at *
  simp only [pos, e] at *
  split_ifs at hm ⊢ <;> simp_all

theorem main (t r : ℕ) : ∃ (s d : ℕ) (v : Fin s → (Fin d → ZMod 2)) (τ : Fin d → ZMod 2)
    (ℓ : Fin s → (Fin (2 ^ t + 2) × Fin (r + 1)) × (Fin (2 ^ t + 2) × Fin (r + 1))),
  s ≤ (2 * (r + 1)) ^ (t + 1) ∧ τ ≠ 0 ∧
  (∀ j : Fin s, (ℓ j).1.1 ≠ (ℓ j).2.1) ∧
  (∀ p : Fin (2 ^ t + 2) → Fin (r + 1),
    (∀ i : Fin (2 ^ t + 2), ((i : ℕ) = 0 ∨ (i : ℕ) = 2 ^ t + 1) → (p i : ℕ) = 0) →
    τ ∈ Submodule.span (ZMod 2) (Set.image v {j : Fin s |
      p (ℓ j).1.1 = (ℓ j).1.2 ∧ p (ℓ j).2.1 = (ℓ j).2.2})) ∧
  (∀ w : Fin (2 ^ t + 2) → Option (Fin r),
    τ ∉ Submodule.span (ZMod 2) (Set.image v {j : Fin s |
      (if ((ℓ j).1.1 : ℕ) = 0 then 1
        else if ((ℓ j).1.1 : ℕ) = 2 ^ t + 1 then 2 ^ t + 1
        else if (w (ℓ j).1.1).map (fun u : Fin r => (u : ℕ)) = some ((ℓ j).1.2 : ℕ)
          then ((ℓ j).1.1 : ℕ) else ((ℓ j).1.1 : ℕ) + 1) ≠
      (if ((ℓ j).2.1 : ℕ) = 0 then 1
        else if ((ℓ j).2.1 : ℕ) = 2 ^ t + 1 then 2 ^ t + 1
        else if (w (ℓ j).2.1).map (fun u : Fin r => (u : ℕ)) = some ((ℓ j).2.2 : ℕ)
          then ((ℓ j).2.1 : ℕ) else ((ℓ j).2.1 : ℕ) + 1)})) := by
  refine ⟨(2 * (r + 1)) ^ (t + 1), (SS t r).card,
    fun j => EE t r (LL t r j).cl + EE t r (LL t r j).cr,
    EE t r (Sum.inl false) + EE t r (Sum.inl true),
    fun j => ((pos t (st (2 ^ t + 1) (LL t r j).pi).1, (LL t r j).al),
      (pos t (st (2 ^ t + 1) (LL t r j).pi).2, (LL t r j).be)),
    le_refl _, ?_, ?_, ?_, ?_⟩
  · -- τ ≠ 0
    intro h
    have h0 := congrFun h ((SS t r).equivFin ⟨Sum.inl false, mem_SS_0 t r⟩)
    have e1 : io t r ((SS t r).equivFin ⟨Sum.inl false, mem_SS_0 t r⟩) = Sum.inl false :=
      (io_eq t r _ (mem_SS_0 t r) _).2 rfl
    simp [EE, e1] at h0
  · -- the two end points of a label differ
    intro j h
    obtain ⟨h1, h2⟩ := ok_top t r j
    have h3 := congrArg Fin.val h
    simp only [pos] at h3
    omega
  · -- YES side
    intro p hp
    have h0 : p (pos t 0) = 0 := Fin.ext (hp _ (Or.inl (by simp [pos])))
    have hN : p (pos t (2 ^ t + 1)) = 0 := Fin.ext (hp _ (Or.inr (by simp [pos])))
    have key := yes_gad (2 ^ t + 1) (fun x => p (pos t x)) (EE t r) (t + 1) []
      (Sum.inl false) (Sum.inl true) 0 0 (by simp [st, h0]) (by simp [st, hN])
    refine Submodule.span_mono ?_ key
    rintro _ ⟨f, hf, rfl⟩
    have hL : LL t r (eqv t r f) =
        gad (2 ^ t + 1) [] (Sum.inl false) (Sum.inl true) 0 0 (List.ofFn f) := by
      simp [LL]
    refine ⟨eqv t r f, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      rw [hL]
      exact hf
    · simp only [vecE]
      rw [hL]
  · -- NO side
    intro w hmem
    have hgood : ∀ j, Good (2 ^ t + 1) (mm t r w) (LL t r j) := by
      intro j
      apply good_gad
      refine ⟨?_, ?_⟩
      · intro c hc
        simp [mode] at hc
      · intro _
        simp [yv, st, mm]
    let Yb : Crd r → ZMod 2 := fun c => if yv (2 ^ t + 1) (mm t r w) c then 1 else 0
    have H : ∀ {S : Set (Fin (SS t r).card → ZMod 2)},
        S ⊆ LinearMap.ker (phi (fun i => Yb (io t r i))) →
        EE t r (Sum.inl false) + EE t r (Sum.inl true) ∈ Submodule.span (ZMod 2) S → False := by
      intro S hS hin
      have := (Submodule.span_le.mpr hS) hin
      rw [LinearMap.mem_ker, map_add, phi_EE t r Yb _ (mem_SS_0 t r),
        phi_EE t r Yb _ (mem_SS_1 t r)] at this
      simp [Yb, yv] at this
    refine H ?_ hmem
    rintro _ ⟨j, hj, rfl⟩
    simp only [Set.mem_ofPred_eq] at hj
    change col t r w _ _ ≠ col t r w _ _ at hj
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add]
    rw [phi_EE t r Yb _ (mem_SS_l t r j), phi_EE t r Yb _ (mem_SS_r t r j)]
    obtain ⟨hs, hn⟩ := hgood j
    obtain ⟨hk1, hk2⟩ := ok_top t r j
    cases hm : mode (2 ^ t + 1) (mm t r w) (LL t r j).pi with
    | some c =>
      obtain ⟨hc1, hc2⟩ := hs c hm
      simp only [Yb, hc1, hc2]
      exact two_self _
    | none =>
      obtain ⟨_, _, h3, h4⟩ := hn hm
      exfalso
      apply hj
      rw [col_lo t r w _ _ (by omega) h3, col_hi t r w _ _ (by omega) h4]
      omega

end PEqualNP.Outside.L_clb_851_aux

theorem PEqualNP.Outside.L_clb_851 : ∀ t r : ℕ, ∃ (s d : ℕ) (v : Fin s → (Fin d → ZMod 2)) (τ : Fin d → ZMod 2)
    (ℓ : Fin s → (Fin (2 ^ t + 2) × Fin (r + 1)) × (Fin (2 ^ t + 2) × Fin (r + 1))),
  s ≤ (2 * (r + 1)) ^ (t + 1) ∧ τ ≠ 0 ∧
  (∀ j : Fin s, (ℓ j).1.1 ≠ (ℓ j).2.1) ∧
  (∀ p : Fin (2 ^ t + 2) → Fin (r + 1),
    (∀ i : Fin (2 ^ t + 2), ((i : ℕ) = 0 ∨ (i : ℕ) = 2 ^ t + 1) → (p i : ℕ) = 0) →
    τ ∈ Submodule.span (ZMod 2) (Set.image v {j : Fin s |
      p (ℓ j).1.1 = (ℓ j).1.2 ∧ p (ℓ j).2.1 = (ℓ j).2.2})) ∧
  (∀ w : Fin (2 ^ t + 2) → Option (Fin r),
    τ ∉ Submodule.span (ZMod 2) (Set.image v {j : Fin s |
      (if ((ℓ j).1.1 : ℕ) = 0 then 1
        else if ((ℓ j).1.1 : ℕ) = 2 ^ t + 1 then 2 ^ t + 1
        else if (w (ℓ j).1.1).map (fun u : Fin r => (u : ℕ)) = some ((ℓ j).1.2 : ℕ)
          then ((ℓ j).1.1 : ℕ) else ((ℓ j).1.1 : ℕ) + 1) ≠
      (if ((ℓ j).2.1 : ℕ) = 0 then 1
        else if ((ℓ j).2.1 : ℕ) = 2 ^ t + 1 then 2 ^ t + 1
        else if (w (ℓ j).2.1).map (fun u : Fin r => (u : ℕ)) = some ((ℓ j).2.2 : ℕ)
          then ((ℓ j).2.1 : ℕ) else ((ℓ j).2.1 : ℕ) + 1)})) :=
  fun t r => PEqualNP.Outside.L_clb_851_aux.main t r
