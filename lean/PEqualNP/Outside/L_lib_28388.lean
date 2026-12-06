import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28388_aux

open PEqualNP.Library

abbrev swapM (M : OracleTM2) : OracleTM2 := { M with yes := M.no, no := M.yes }

abbrev relabel (M : OracleTM2) (g : Bool → Bool) : OracleTM2 :=
  { M with queryBit := fun s => g (M.queryBit s) }

theorem step_swap (M : OracleTM2) (A : Language Bool) : (swapM M).step Aᶜ = M.step A := by
  refine funext (fun (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) => ?_)
  unfold OracleTM2.step
  by_cases h1 : c.l = some M.ask
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : (c.stk M.kq).reverse.map M.queryBit ∈ A
    · rw [ite_eq_right (fun h : (c.stk M.kq).reverse.map M.queryBit ∈ Aᶜ => h h2),
        ite_eq_left h2]
    · rw [ite_eq_left (show (c.stk M.kq).reverse.map M.queryBit ∈ Aᶜ from h2), ite_eq_right h2]
  · rw [ite_eq_right h1, ite_eq_right h1]

theorem step_relabel (M : OracleTM2) (g : Bool → Bool) (A : Language Bool) :
    (relabel M g).step A = M.step ({x : List Bool | x.map g ∈ A} : Language Bool) := by
  refine funext (fun (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) => ?_)
  unfold OracleTM2.step
  by_cases h1 : c.l = some M.ask
  · rw [ite_eq_left h1, ite_eq_left h1]
    have hq : ((c.stk M.kq).reverse.map (fun s => g (M.queryBit s)) ∈ A) ↔
        ((c.stk M.kq).reverse.map M.queryBit ∈ ({x : List Bool | x.map g ∈ A} : Language Bool)) := by
      show _ ↔ ((c.stk M.kq).reverse.map M.queryBit).map g ∈ A
      rw [List.map_map]
      rfl
    split_ifs with h3 h4 h5
    · rfl
    · exact absurd (hq.1 h3) h4
    · exact absurd (hq.2 h5) h3
    · rfl
  · rw [ite_eq_right h1, ite_eq_right h1]

theorem dec_swap {α αΓ : Type} {A : Language Bool} {ea : α → List αΓ} {S : Set α} {t : ℕ → ℕ}
    (h : OracleDecidableInTime A ea S t) : OracleDecidableInTime Aᶜ ea S t := by
  obtain ⟨f, M, ein, eout, hS, hrun⟩ := h
  refine ⟨f, swapM M, ein, eout, hS, ?_⟩
  rw [step_swap]
  exact hrun

theorem dec_relabel {α αΓ : Type} {A : Language Bool} (g : Bool → Bool) {ea : α → List αΓ}
    {S : Set α} {t : ℕ → ℕ}
    (h : OracleDecidableInTime ({x : List Bool | x.map g ∈ A} : Language Bool) ea S t) :
    OracleDecidableInTime A ea S t := by
  obtain ⟨f, M, ein, eout, hS, hrun⟩ := h
  refine ⟨f, relabel M g, ein, eout, hS, ?_⟩
  rw [step_relabel]
  exact hrun

def negE : Bool ≃ Bool where
  toFun := not
  invFun := not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

theorem dec_compl {α αΓ : Type} {A : Language Bool} {ea : α → List αΓ} {S : Set α} {t : ℕ → ℕ}
    (h : OracleDecidableInTime A ea S t) : OracleDecidableInTime A ea Sᶜ t := by
  obtain ⟨f, M, ein, eout, hS, hrun⟩ := h
  have hl : ∀ a, (Computability.encodeBool (!f a)).map (eout.trans negE).symm =
      (Computability.encodeBool (f a)).map eout.symm := by
    intro a
    show [(eout.trans negE).symm (!f a)] = [eout.symm (f a)]
    rw [Equiv.symm_trans_apply]
    show [eout.symm (!(!f a))] = [eout.symm (f a)]
    rw [Bool.not_not]
  refine ⟨fun a => !f a, M, ein, eout.trans negE, fun a => ?_, fun a => ?_⟩
  · rw [Set.mem_compl_iff, hS a]
    simp
  · rw [hl a]
    exact hrun a

theorem mono {A B : Language Bool}
    (h : ∀ {α αΓ : Type} (ea : α → List αΓ) (S : Set α) (t : ℕ → ℕ),
      OracleDecidableInTime B ea S t → OracleDecidableInTime A ea S t) :
    OracleP B ⊆ OracleP A ∧ OracleNP B ⊆ OracleNP A := by
  constructor
  · rintro L ⟨p, hp⟩
    exact ⟨p, h _ _ _ hp⟩
  · rintro L ⟨R, p, ⟨q, hq⟩, hL⟩
    exact ⟨R, p, ⟨q, h _ _ _ hq⟩, hL⟩

theorem swap_sub (A : Language Bool) : OracleP A ⊆ OracleP Aᶜ ∧ OracleNP A ⊆ OracleNP Aᶜ :=
  mono (fun _ _ _ h => dec_swap h)

theorem swap_eq (A : Language Bool) : OracleP Aᶜ = OracleP A ∧ OracleNP Aᶜ = OracleNP A := by
  have h1 := swap_sub A
  have h2 := swap_sub Aᶜ
  rw [compl_compl] at h2
  exact ⟨Set.Subset.antisymm h2.1 h1.1, Set.Subset.antisymm h2.2 h1.2⟩

theorem relabel_sub (A : Language Bool) (g : Bool → Bool) :
    OracleP ({x : List Bool | x.map g ∈ A} : Language Bool) ⊆ OracleP A ∧
      OracleNP ({x : List Bool | x.map g ∈ A} : Language Bool) ⊆ OracleNP A :=
  mono (fun _ _ _ h => dec_relabel g h)

theorem negneg (A B : Language Bool) (hB : B = ({y : List Bool | y.map not ∈ A} : Language Bool)) :
    ({x : List Bool | x.map not ∈ B} : Language Bool) = A := by
  subst hB
  refine Set.ext fun x => ?_
  show (x.map not).map not ∈ A ↔ x ∈ A
  rw [List.map_map]
  have hnn : (not ∘ not) = id := funext Bool.not_not
  rw [hnn, List.map_id]

theorem neg_eq (A : Language Bool) :
    OracleP ({x : List Bool | x.map not ∈ A} : Language Bool) = OracleP A ∧
      OracleNP ({x : List Bool | x.map not ∈ A} : Language Bool) = OracleNP A := by
  have h1 := relabel_sub A not
  have h2 := relabel_sub ({y : List Bool | y.map not ∈ A} : Language Bool) not
  rw [negneg A _ rfl] at h2
  exact ⟨Set.Subset.antisymm h1.1 h2.1, Set.Subset.antisymm h1.2 h2.2⟩

theorem P_compl {A L : Language Bool} (h : L ∈ OracleP A) : Lᶜ ∈ OracleP A := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, dec_compl hp⟩

end PEqualNP.Outside.L_lib_28388_aux

theorem PEqualNP.Outside.L_lib_28388 :
  ∀ A : Language Bool,
    PEqualNP.Library.OracleP Aᶜ = PEqualNP.Library.OracleP A ∧
    PEqualNP.Library.OracleNP Aᶜ = PEqualNP.Library.OracleNP A ∧
    (∀ g : Bool → Bool,
      PEqualNP.Library.OracleP ({y : List Bool | y.map g ∈ A} : Language Bool) ⊆ PEqualNP.Library.OracleP A ∧
      PEqualNP.Library.OracleNP ({y : List Bool | y.map g ∈ A} : Language Bool) ⊆ PEqualNP.Library.OracleNP A) ∧
    PEqualNP.Library.OracleP ({y : List Bool | y.map (fun b : Bool => !b) ∈ A} : Language Bool) =
      PEqualNP.Library.OracleP A ∧
    PEqualNP.Library.OracleNP ({y : List Bool | y.map (fun b : Bool => !b) ∈ A} : Language Bool) =
      PEqualNP.Library.OracleNP A ∧
    (∀ L : Language Bool, L ∈ PEqualNP.Library.OracleP A → Lᶜ ∈ PEqualNP.Library.OracleP A) ∧
    (PEqualNP.Library.OracleP A = PEqualNP.Library.OracleNP A →
      ∀ L : Language Bool, L ∈ PEqualNP.Library.OracleNP A → Lᶜ ∈ PEqualNP.Library.OracleNP A) := by
  intro A
  refine ⟨(PEqualNP.Outside.L_lib_28388_aux.swap_eq A).1,
    (PEqualNP.Outside.L_lib_28388_aux.swap_eq A).2,
    fun g => PEqualNP.Outside.L_lib_28388_aux.relabel_sub A g,
    (PEqualNP.Outside.L_lib_28388_aux.neg_eq A).1,
    (PEqualNP.Outside.L_lib_28388_aux.neg_eq A).2,
    fun L hL => PEqualNP.Outside.L_lib_28388_aux.P_compl hL,
    fun h L hL => ?_⟩
  rw [← h] at hL ⊢
  exact PEqualNP.Outside.L_lib_28388_aux.P_compl hL
