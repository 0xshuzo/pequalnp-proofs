import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace PEqualNP.Outside.L_lib_3012

open Classical

abbrev Edge (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

def deg {n : ℕ} (H : Finset (Edge n)) (v : Fin n) : ℕ :=
  (H.filter (fun e => e.val.1 = v ∨ e.val.2 = v)).card

def fit {n : ℕ} (H R : Finset (Edge n)) (g : Fin n → Fin 3) : Prop :=
  ∃ f : Fin n → Fin 3, (∀ v, 3 < deg H v → f v = g v) ∧
    ∀ e ∈ H, e ∉ R → f e.val.1 ≠ f e.val.2

def adj {n : ℕ} (E : Finset (Edge n)) (u v : Fin n) : Prop :=
  ∃ e ∈ E, (e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.1 = v ∧ e.val.2 = u)

theorem adj_symm {n : ℕ} {E : Finset (Edge n)} {u v : Fin n} (h : adj E u v) : adj E v u := by
  rcases h with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨e, he, Or.inr ⟨h1, h2⟩⟩
  · exact ⟨e, he, Or.inl ⟨h1, h2⟩⟩

theorem adj_ne {n : ℕ} {E : Finset (Edge n)} {u v : Fin n} (h : adj E u v) : u ≠ v := by
  rcases h with ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have := e.property; rw [h1, h2] at this; exact ne_of_lt this
  · have := e.property; rw [h1, h2] at this; exact ne_of_gt this

theorem adj_mono {n : ℕ} {E E' : Finset (Edge n)} (hsub : E ⊆ E') {u v : Fin n} (h : adj E u v) :
    adj E' u v := by
  rcases h with ⟨e, he, h2⟩
  exact ⟨e, hsub he, h2⟩

noncomputable def nbrs {n : ℕ} (E : Finset (Edge n)) (V : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  V.filter (fun u => adj E v u)

noncomputable def degV {n : ℕ} (E : Finset (Edge n)) (V : Finset (Fin n)) (v : Fin n) : ℕ :=
  (nbrs E V v).card

theorem degV_mono {n : ℕ} {E E' : Finset (Edge n)} {V V' : Finset (Fin n)} (v : Fin n)
    (hE : E ⊆ E') (hV : V ⊆ V') : degV E V v ≤ degV E' V' v := by
  apply Finset.card_le_card
  intro u hu
  simp only [nbrs, Finset.mem_filter] at hu ⊢
  exact ⟨hV hu.1, adj_mono hE hu.2⟩

theorem degV_univ_eq_deg {n : ℕ} (E : Finset (Edge n)) (v : Fin n) :
    degV E Finset.univ v = deg E v := by
  unfold degV nbrs deg
  symm
  apply Finset.card_bij (fun e _ => if e.val.1 = v then e.val.2 else e.val.1)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rcases he with ⟨heE, h1 | h2⟩
    · rw [if_pos h1]; exact ⟨e, heE, Or.inl ⟨h1, rfl⟩⟩
    · have hne : e.val.1 ≠ v := by have := e.property; intro h; rw [h, h2] at this; exact lt_irrefl _ this
      rw [if_neg hne]; exact ⟨e, heE, Or.inr ⟨rfl, h2⟩⟩
  · intro e1 he1 e2 he2 h
    simp only [Finset.mem_filter] at he1 he2
    split_ifs at h with h1 h2 h2
    · apply Subtype.ext; exact Prod.ext (h1.trans h2.symm) h
    · exfalso
      rcases he2.2 with h2a | h2b
      · exact h2 h2a
      · have p1 := e1.property; have p2 := e2.property
        rw [h1] at p1; rw [h2b, ← h] at p2; exact lt_asymm p1 p2
    · exfalso
      rcases he1.2 with h1a | h1b
      · exact h1 h1a
      · have p1 := e1.property; have p2 := e2.property
        rw [h2] at p2; rw [h1b, h] at p1; exact lt_asymm p1 p2
    · rcases he1.2 with h1a | h1b
      · exact absurd h1a h1
      · rcases he2.2 with h2a | h2b
        · exact absurd h2a h2
        · apply Subtype.ext; exact Prod.ext h (h1b.trans h2b.symm)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨e, Finset.mem_filter.mpr ⟨he, Or.inl h1⟩, ?_⟩
      rw [if_pos h1]; exact h2
    · have hne : e.val.1 ≠ v := by have := e.property; rw [h2] at this; exact ne_of_lt this
      refine ⟨e, Finset.mem_filter.mpr ⟨he, Or.inr h2⟩, ?_⟩
      rw [if_neg hne]; exact h1

def ReachIn {n : ℕ} (E : Finset (Edge n)) (V : Finset (Fin n)) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ V ∧ y ∈ V ∧ adj E x y) u v

theorem ReachIn_refl {n : ℕ} (E : Finset (Edge n)) (V : Finset (Fin n)) (u : Fin n) :
    ReachIn E V u u := Relation.ReflTransGen.refl

theorem ReachIn_trans {n : ℕ} {E : Finset (Edge n)} {V : Finset (Fin n)} {u v w : Fin n}
    (h1 : ReachIn E V u v) (h2 : ReachIn E V v w) : ReachIn E V u w :=
  Relation.ReflTransGen.trans h1 h2

theorem ReachIn_symm {n : ℕ} {E : Finset (Edge n)} {V : Finset (Fin n)} {u v : Fin n}
    (h : ReachIn E V u v) : ReachIn E V v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, adj_symm hstep.2.2⟩ ih

theorem ReachIn_mono {n : ℕ} {E E' : Finset (Edge n)} {V V' : Finset (Fin n)}
    (hE : E ⊆ E') (hV : V ⊆ V') {u v : Fin n} (h : ReachIn E V u v) : ReachIn E' V' u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih ⟨hV hstep.1, hV hstep.2.1, adj_mono hE hstep.2.2⟩

theorem ReachIn_step {n : ℕ} {E : Finset (Edge n)} {V : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ V) (hv : v ∈ V) (h : adj E u v) : ReachIn E V u v :=
  Relation.ReflTransGen.single ⟨hu, hv, h⟩

noncomputable def compOf {n : ℕ} (E : Finset (Edge n)) (V : Finset (Fin n)) (u : Fin n) : Finset (Fin n) :=
  V.filter (fun v => ReachIn E V u v)

def IsConn {n : ℕ} (E : Finset (Edge n)) (V : Finset (Fin n)) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, ReachIn E V u v

theorem compOf_subset {n : ℕ} (E : Finset (Edge n)) (V : Finset (Fin n)) (u : Fin n) :
    compOf E V u ⊆ V := Finset.filter_subset _ _

theorem mem_compOf_self {n : ℕ} {E : Finset (Edge n)} {V : Finset (Fin n)} {u : Fin n} (hu : u ∈ V) :
    u ∈ compOf E V u := Finset.mem_filter.mpr ⟨hu, ReachIn_refl E V u⟩

theorem compOf_eq_of_mem {n : ℕ} {E : Finset (Edge n)} {V : Finset (Fin n)} {u v : Fin n}
    (hv : v ∈ compOf E V u) : compOf E V v = compOf E V u := by
  have hru := (Finset.mem_filter.mp hv).2
  ext w
  simp only [compOf, Finset.mem_filter]
  constructor
  · rintro ⟨hw, hvw⟩; exact ⟨hw, ReachIn_trans hru hvw⟩
  · rintro ⟨hw, huw⟩; exact ⟨hw, ReachIn_trans (ReachIn_symm hru) huw⟩

theorem compOf_disjoint {n : ℕ} {E : Finset (Edge n)} {V : Finset (Fin n)} {u v : Fin n}
    (hne : compOf E V u ≠ compOf E V v) : Disjoint (compOf E V u) (compOf E V v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  exact hne ((compOf_eq_of_mem hwu).symm.trans (compOf_eq_of_mem hwv))

theorem compOf_closed {n : ℕ} {E : Finset (Edge n)} {V : Finset (Fin n)} {a u v : Fin n}
    (hu : u ∈ compOf E V a) (hv : v ∈ V) (hadj : adj E u v) : v ∈ compOf E V a := by
  have hu' := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨hv, ReachIn_trans hu'.2 (ReachIn_step hu'.1 hv hadj)⟩

theorem compOf_isConn {n : ℕ} (E : Finset (Edge n)) (V : Finset (Fin n)) (a : Fin n) :
    IsConn E (compOf E V a) := by
  intro u hu v hv
  have hru := (Finset.mem_filter.mp hu).2
  have hrv := (Finset.mem_filter.mp hv).2
  have hpath : ReachIn E V u v := ReachIn_trans (ReachIn_symm hru) hrv
  have aux : ∀ x y, ReachIn E V x y → x ∈ compOf E V a → ReachIn E (compOf E V a) x y := by
    intro x y hxy hx
    induction hxy with
    | refl => exact ReachIn_refl _ _ _
    | tail h1 hstep ih =>
      rename_i b c
      have hy1 : b ∈ compOf E V a := by
        have hx' := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hstep.1, ReachIn_trans hx'.2 h1⟩
      have hy2 : c ∈ compOf E V a := compOf_closed hy1 hstep.2.1 hstep.2.2
      exact Relation.ReflTransGen.tail ih ⟨hy1, hy2, hstep.2.2⟩
  exact aux u v hpath hu

theorem reachIn_exit {n : ℕ} {E : Finset (Edge n)} {V K : Finset (Fin n)} {u v : Fin n}
    (hpath : ReachIn E V u v) (hu : u ∈ K) (hv : v ∉ K) :
    ∃ x ∈ K, ∃ y ∈ V \ K, adj E x y := by
  induction hpath with
  | refl => exact absurd hu hv
  | tail h1 hstep ih =>
    rename_i y z
    by_cases hy : y ∈ K
    · exact ⟨y, hy, z, Finset.mem_sdiff.mpr ⟨hstep.2.1, hv⟩, hstep.2.2⟩
    · exact ih hy

theorem sub_conn_has_edge_out {n : ℕ} {E : Finset (Edge n)} {V K : Finset (Fin n)}
    (hconn : IsConn E V) (hsub : K ⊆ V) (hne : K.Nonempty) (hproper : (V \ K).Nonempty) :
    ∃ x ∈ K, ∃ y ∈ V \ K, adj E x y := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨v, hv⟩ := hproper
  have hv' := Finset.mem_sdiff.mp hv
  exact reachIn_exit (hconn u (hsub hu) v hv'.1) hu hv'.2

theorem greedy_list_color {n : ℕ} (E : Finset (Edge n)) :
    ∀ (k : ℕ) (V : Finset (Fin n)) (L : Fin n → Finset (Fin 3)),
      V.card = k → IsConn E V →
      (∀ v ∈ V, degV E V v ≤ (L v).card) →
      (∃ v0 ∈ V, degV E V v0 < (L v0).card) →
      ∃ f : Fin n → Fin 3, (∀ v ∈ V, f v ∈ L v) ∧
        ∀ e ∈ E, e.val.1 ∈ V → e.val.2 ∈ V → f e.val.1 ≠ f e.val.2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro V L hcard hconn hdeg ⟨v0, hv0, hstrict⟩
    let V' := V.erase v0
    have hcomp_color : ∀ u ∈ V', ∃ f : Fin n → Fin 3,
        (∀ v ∈ compOf E V' u, f v ∈ L v) ∧
        ∀ e ∈ E, e.val.1 ∈ compOf E V' u → e.val.2 ∈ compOf E V' u → f e.val.1 ≠ f e.val.2 := by
      intro u hu
      let K := compOf E V' u
      have hK_sub_V' : K ⊆ V' := compOf_subset E V' u
      have hK_sub_V : K ⊆ V := hK_sub_V'.trans (Finset.erase_subset v0 V)
      have hv0_not_K : v0 ∉ K := fun h => (Finset.mem_erase.mp (hK_sub_V' h)).1 rfl
      have hK_lt : K.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hK_sub_V, fun h => hv0_not_K (h ▸ hv0)⟩)
      have hK_conn : IsConn E K := compOf_isConn E V' u
      have hK_deg : ∀ v ∈ K, degV E K v ≤ (L v).card :=
        fun v hv => le_trans (degV_mono v (Finset.Subset.refl E) hK_sub_V) (hdeg v (hK_sub_V hv))
      have hK_strict : ∃ w ∈ K, degV E K w < (L w).card := by
        obtain ⟨w, hw, z, hz, hadj⟩ := sub_conn_has_edge_out hconn hK_sub_V
          ⟨u, mem_compOf_self hu⟩ ⟨v0, Finset.mem_sdiff.mpr ⟨hv0, hv0_not_K⟩⟩
        have hz_eq : z = v0 := by
          have hz' := Finset.mem_sdiff.mp hz
          by_contra hne
          have hzV' : z ∈ V' := Finset.mem_erase.mpr ⟨hne, hz'.1⟩
          exact hz'.2 (compOf_closed hw hzV' hadj)
        rw [hz_eq] at hadj
        have hlt_deg : degV E K w < degV E V w := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset_filter _ hK_sub_V, fun h => ?_⟩
          have hv0_in : v0 ∈ nbrs E V w := Finset.mem_filter.mpr ⟨hv0, hadj⟩
          rw [← h] at hv0_in
          exact hv0_not_K (Finset.mem_filter.mp hv0_in).1
        exact ⟨w, hw, lt_of_lt_of_le hlt_deg (hdeg w (hK_sub_V hw))⟩
      exact ih K.card hK_lt K L rfl hK_conn hK_deg hK_strict

    let pickC : Finset (Fin n) → (Fin n → Fin 3) := fun K =>
      if h : ∃ u ∈ V', K = compOf E V' u then
        Classical.choose (hcomp_color (Classical.choose h) (Classical.choose_spec h).1)
      else fun _ => 0
    have hpickC_spec : ∀ u ∈ V',
        (∀ v ∈ compOf E V' u, pickC (compOf E V' u) v ∈ L v) ∧
        ∀ e ∈ E, e.val.1 ∈ compOf E V' u → e.val.2 ∈ compOf E V' u →
          pickC (compOf E V' u) e.val.1 ≠ pickC (compOf E V' u) e.val.2 := by
      intro u hu
      have hex : ∃ w ∈ V', compOf E V' u = compOf E V' w := ⟨u, hu, rfl⟩
      dsimp [pickC]
      rw [dif_pos hex]
      have hspec := Classical.choose_spec (hcomp_color (Classical.choose hex) (Classical.choose_spec hex).1)
      have heq := (Classical.choose_spec hex).2
      exact ⟨fun v hv => hspec.1 v (heq ▸ hv), fun e he h1 h2 => hspec.2 e he (heq ▸ h1) (heq ▸ h2)⟩
    let f' : Fin n → Fin 3 := fun v => pickC (compOf E V' v) v
    have hf'_mem : ∀ v ∈ V', f' v ∈ L v := fun v hv =>
      (hpickC_spec v hv).1 v (mem_compOf_self hv)
    have hf'_edge : ∀ e ∈ E, e.val.1 ∈ V' → e.val.2 ∈ V' → f' e.val.1 ≠ f' e.val.2 := by
      intro e he h1 h2
      have hsame : compOf E V' e.val.2 = compOf E V' e.val.1 :=
        compOf_eq_of_mem (compOf_closed (mem_compOf_self h1) h2 ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)
      dsimp [f']
      rw [hsame]
      exact (hpickC_spec e.val.1 h1).2 e he (mem_compOf_self h1)
        (compOf_closed (mem_compOf_self h1) h2 ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)

    have hused_lt : ((nbrs E V v0).image f').card < (L v0).card :=
      lt_of_le_of_lt Finset.card_image_le hstrict
    have hrem_ne : (L v0 \ (nbrs E V v0).image f').Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : L v0 ⊆ (nbrs E V v0).image f' := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have := Finset.card_le_card hsub
      omega
    obtain ⟨c0, hc0⟩ := hrem_ne
    have hc0' := Finset.mem_sdiff.mp hc0
    let f : Fin n → Fin 3 := Function.update f' v0 c0
    refine ⟨f, ?_, ?_⟩
    · intro v hv
      by_cases hvv : v = v0
      · subst hvv; simp [f, hc0'.1]
      · simp [f, hvv, hf'_mem v (Finset.mem_erase.mpr ⟨hvv, hv⟩)]
    · intro e he h1 h2
      have hne_e : e.val.1 ≠ e.val.2 := ne_of_lt e.property
      by_cases h1v : e.val.1 = v0
      · have h2v : e.val.2 ≠ v0 := fun h => hne_e (h1v.trans h.symm)
        have hnbr : e.val.2 ∈ nbrs E V v0 :=
          Finset.mem_filter.mpr ⟨h2, ⟨e, he, Or.inl ⟨h1v, rfl⟩⟩⟩
        simp only [f, h1v, Function.update_self, Function.update_of_ne h2v]
        intro heq
        exact hc0'.2 (Finset.mem_image.mpr ⟨e.val.2, hnbr, heq.symm⟩)
      · by_cases h2v : e.val.2 = v0
        · have hnbr : e.val.1 ∈ nbrs E V v0 :=
            Finset.mem_filter.mpr ⟨h1, ⟨e, he, Or.inr ⟨rfl, h2v⟩⟩⟩
          simp only [f, h2v, Function.update_self, Function.update_of_ne h1v]
          intro heq
          exact hc0'.2 (Finset.mem_image.mpr ⟨e.val.1, hnbr, heq⟩)
        · simp only [f, Function.update_of_ne h1v, Function.update_of_ne h2v]
          exact hf'_edge e he (Finset.mem_erase.mpr ⟨h1v, h1⟩) (Finset.mem_erase.mpr ⟨h2v, h2⟩)

theorem color_via_cherry {n : ℕ} (E : Finset (Edge n)) (V : Finset (Fin n))
    (hdeg : ∀ v ∈ V, degV E V v ≤ 3)
    (a b c : Fin n) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hbc_ne : b ≠ c) (hbc_nadj : ¬ adj E b c) (hab : adj E a b) (hac : adj E a c)
    (hconn' : IsConn E ((V.erase b).erase c)) :
    ∃ f : Fin n → Fin 3, ∀ e ∈ E, e.val.1 ∈ V → e.val.2 ∈ V → f e.val.1 ≠ f e.val.2 := by
  let V' := (V.erase b).erase c
  have hab_ne : a ≠ b := adj_ne hab
  have hac_ne : a ≠ c := adj_ne hac
  have ha' : a ∈ V' := Finset.mem_erase.mpr ⟨hac_ne, Finset.mem_erase.mpr ⟨hab_ne, ha⟩⟩
  have hV'_sub : V' ⊆ V := (Finset.erase_subset c _).trans (Finset.erase_subset b V)
  let L : Fin n → Finset (Fin 3) := fun v =>
    if adj E v b ∨ adj E v c then ({1, 2} : Finset (Fin 3)) else Finset.univ
  have hL_card_12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have hL_card_u : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  have hdeg' : ∀ v ∈ V', degV E V' v ≤ (L v).card := by
    intro v hv
    dsimp [L]
    split_ifs with hbc
    · rw [hL_card_12]
      have hsub : nbrs E V' v ⊆ (nbrs E V v).erase (if adj E v b then b else c) := by
        intro u hu
        have hu' := Finset.mem_filter.mp hu
        have hu_bc := Finset.mem_erase.mp hu'.1
        have hu_b := Finset.mem_erase.mp hu_bc.2
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_filter.mpr ⟨hV'_sub hu'.1, hu'.2⟩⟩
        split_ifs
        · exact hu_b.1
        · exact hu_bc.1
      have hmem_er : (if adj E v b then b else c) ∈ nbrs E V v := by
        split_ifs with h1
        · exact Finset.mem_filter.mpr ⟨hb, h1⟩
        · exact Finset.mem_filter.mpr ⟨hc, hbc.resolve_left h1⟩
      have h1 : degV E V' v ≤ (nbrs E V v).card - 1 := by
        have := Finset.card_le_card hsub
        rwa [Finset.card_erase_of_mem hmem_er] at this
      have h2 : (nbrs E V v).card ≤ 3 := hdeg v (hV'_sub hv)
      change (nbrs E V' v).card ≤ (nbrs E V v).card - 1 at h1
      change (nbrs E V' v).card ≤ 2
      omega
    · rw [hL_card_u]
      exact le_trans (degV_mono v (Finset.Subset.refl E) hV'_sub) (hdeg v (hV'_sub hv))
  have hstrict' : degV E V' a < (L a).card := by
    have hLa : (L a).card = 2 := by dsimp [L]; rw [if_pos (Or.inl hab)]; exact hL_card_12
    rw [hLa]
    have hsub : nbrs E V' a ⊆ ((nbrs E V a).erase b).erase c := by
      intro u hu
      have hu' := Finset.mem_filter.mp hu
      have hu_c := Finset.mem_erase.mp hu'.1
      have hu_b := Finset.mem_erase.mp hu_c.2
      exact Finset.mem_erase.mpr ⟨hu_c.1, Finset.mem_erase.mpr ⟨hu_b.1,
        Finset.mem_filter.mpr ⟨hV'_sub hu'.1, hu'.2⟩⟩⟩
    have hb_in : b ∈ nbrs E V a := Finset.mem_filter.mpr ⟨hb, hab⟩
    have hc_in : c ∈ (nbrs E V a).erase b :=
      Finset.mem_erase.mpr ⟨hbc_ne.symm, Finset.mem_filter.mpr ⟨hc, hac⟩⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hc_in, Finset.card_erase_of_mem hb_in] at h1
    have h2 : (nbrs E V a).card ≤ 3 := hdeg a ha
    change (nbrs E V' a).card < 2
    omega
  obtain ⟨f', hf'L, hf'E⟩ := greedy_list_color E V'.card V' L rfl hconn' hdeg' ⟨a, ha', hstrict'⟩
  let f : Fin n → Fin 3 := fun v => if v = b ∨ v = c then 0 else f' v
  refine ⟨f, fun e he h1 h2 => ?_⟩
  by_cases h1bc : e.val.1 = b ∨ e.val.1 = c
  · by_cases h2bc : e.val.2 = b ∨ e.val.2 = c
    · exfalso
      have hne := ne_of_lt e.property
      have hadj : adj E e.val.1 e.val.2 := ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
      rcases h1bc with h1b | h1c <;> rcases h2bc with h2b | h2c
      · exact hne (h1b.trans h2b.symm)
      · rw [h1b, h2c] at hadj; exact hbc_nadj hadj
      · rw [h1c, h2b] at hadj; exact hbc_nadj (adj_symm hadj)
      · exact hne (h1c.trans h2c.symm)
    · have h2' : e.val.2 ∈ V' := by
        push Not at h2bc
        exact Finset.mem_erase.mpr ⟨h2bc.2, Finset.mem_erase.mpr ⟨h2bc.1, h2⟩⟩
      have hadj2 : adj E e.val.2 b ∨ adj E e.val.2 c := by
        rcases h1bc with rfl | rfl
        · exact Or.inl ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
      have hf2 := hf'L e.val.2 h2'
      dsimp [L] at hf2; rw [if_pos hadj2] at hf2
      dsimp [f]; rw [if_pos h1bc, if_neg h2bc]
      intro heq; rw [← heq] at hf2; simp at hf2
  · by_cases h2bc : e.val.2 = b ∨ e.val.2 = c
    · have h1' : e.val.1 ∈ V' := by
        push Not at h1bc
        exact Finset.mem_erase.mpr ⟨h1bc.2, Finset.mem_erase.mpr ⟨h1bc.1, h1⟩⟩
      have hadj1 : adj E e.val.1 b ∨ adj E e.val.1 c := by
        rcases h2bc with rfl | rfl
        · exact Or.inl ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
      have hf1 := hf'L e.val.1 h1'
      dsimp [L] at hf1; rw [if_pos hadj1] at hf1
      dsimp [f]; rw [if_neg h1bc, if_pos h2bc]
      intro heq; rw [heq] at hf1; simp at hf1
    · push Not at h1bc h2bc
      have h1' : e.val.1 ∈ V' := Finset.mem_erase.mpr ⟨h1bc.2, Finset.mem_erase.mpr ⟨h1bc.1, h1⟩⟩
      have h2' : e.val.2 ∈ V' := Finset.mem_erase.mpr ⟨h2bc.2, Finset.mem_erase.mpr ⟨h2bc.1, h2⟩⟩
      dsimp [f]
      rw [if_neg (by tauto), if_neg (by tauto)]
      exact hf'E e he h1' h2'

theorem shortcut_comp {n : ℕ} {E : Finset (Edge n)} {W K : Finset (Fin n)} {u : Fin n}
    (hu : u ∈ W) (hK_sub : K ⊆ W.erase u)
    (hK_closed : ∀ x ∈ K, ∀ y ∈ W.erase u, adj E x y → y ∈ K)
    {x y : Fin n} (hpath : ReachIn E W x y) (hx : x ∈ W \ K) (hy : y ∈ W \ K) :
    ReachIn E (W \ K) x y := by
  have hu_in : u ∈ W \ K := Finset.mem_sdiff.mpr ⟨hu, fun h => (Finset.mem_erase.mp (hK_sub h)).1 rfl⟩

  have aux : ∀ a b, ReachIn E W a b → a ∈ W \ K →
      (b ∈ W \ K → ReachIn E (W \ K) a b) ∧ (b ∈ K → ReachIn E (W \ K) a u) := by
    intro a b h
    induction h with
    | refl =>
      intro ha
      exact ⟨fun _ => ReachIn_refl _ _ _, fun hb => absurd hb (Finset.mem_sdiff.mp ha).2⟩
    | tail h1 hstep ih =>
      rename_i p q
      intro ha
      obtain ⟨ih_out, ih_in⟩ := ih ha
      constructor
      · intro hq
        by_cases hp : p ∈ K
        · have hqu : q = u := by
            by_contra hne
            have hq' : q ∈ W.erase u := Finset.mem_erase.mpr ⟨hne, hstep.2.1⟩
            exact (Finset.mem_sdiff.mp hq).2 (hK_closed p hp q hq' hstep.2.2)
          rw [hqu]; exact ih_in hp
        · have hp' : p ∈ W \ K := Finset.mem_sdiff.mpr ⟨hstep.1, hp⟩
          exact ReachIn_trans (ih_out hp') (ReachIn_step hp' hq hstep.2.2)
      · intro hq
        by_cases hp : p ∈ K
        · exact ih_in hp
        · have hpu : p = u := by
            by_contra hne
            have hp' : p ∈ W.erase u := Finset.mem_erase.mpr ⟨hne, hstep.1⟩
            exact hp (hK_closed q hq p hp' (adj_symm hstep.2.2))
          rw [← hpu]; exact ih_out (Finset.mem_sdiff.mpr ⟨hstep.1, hp⟩)
  exact (aux x y hpath hx).1 hy

theorem brooks3 {n : ℕ} (E : Finset (Edge n)) (V : Finset (Fin n))
    (hconn : IsConn E V) (hV : V.Nonempty)
    (hdeg : ∀ v ∈ V, degV E V v ≤ 3)
    (hnk4 : ¬ (V.card = 4 ∧ ∀ u ∈ V, ∀ v ∈ V, u ≠ v → adj E u v)) :
    ∃ f : Fin n → Fin 3, ∀ e ∈ E, e.val.1 ∈ V → e.val.2 ∈ V → f e.val.1 ≠ f e.val.2 := by
  by_cases hlow : ∃ v0 ∈ V, degV E V v0 < 3
  · obtain ⟨v0, hv0, hlt⟩ := hlow
    have hL : ∀ v ∈ V, degV E V v ≤ (Finset.univ : Finset (Fin 3)).card := fun v hv => by
      have : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
      rw [this]; exact hdeg v hv
    have hS : ∃ v0 ∈ V, degV E V v0 < (Finset.univ : Finset (Fin 3)).card :=
      ⟨v0, hv0, by
        have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
        omega⟩
    obtain ⟨f, _, hf⟩ := greedy_list_color E V.card V (fun _ => Finset.univ) rfl hconn hL hS
    exact ⟨f, hf⟩
  · push Not at hlow
    have hreg : ∀ v ∈ V, degV E V v = 3 := fun v hv => le_antisymm (hdeg v hv) (hlow v hv)
    have hcard5 : 5 ≤ V.card := by
      by_contra hle4
      obtain ⟨v0, hv0⟩ := hV
      have h3 : (nbrs E V v0).card = 3 := hreg v0 hv0
      have hsub : nbrs E V v0 ⊆ V.erase v0 := by
        intro u hu
        have hu' := Finset.mem_filter.mp hu
        exact Finset.mem_erase.mpr ⟨(adj_ne hu'.2).symm, hu'.1⟩
      have h4 : 4 ≤ V.card := by
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv0] at this; omega
      have hcard4 : V.card = 4 := by omega
      apply hnk4
      refine ⟨hcard4, fun u hu v hv huv => ?_⟩
      have hsub_u : nbrs E V u ⊆ V.erase u := by
        intro w hw; have hw' := Finset.mem_filter.mp hw
        exact Finset.mem_erase.mpr ⟨(adj_ne hw'.2).symm, hw'.1⟩
      have hcard_er : (V.erase u).card = 3 := by rw [Finset.card_erase_of_mem hu]; omega
      have heq_u : nbrs E V u = V.erase u :=
        Finset.eq_of_subset_of_card_le hsub_u (by rw [hcard_er]; exact le_of_eq (hreg u hu).symm)
      have hv_in : v ∈ nbrs E V u := by rw [heq_u]; exact Finset.mem_erase.mpr ⟨huv.symm, hv⟩
      exact (Finset.mem_filter.mp hv_in).2

    by_cases hcut : ∃ u ∈ V, ¬ IsConn E (V.erase u)
    · obtain ⟨u, hu, hdisc⟩ := hcut
      let V' := V.erase u
      have hcomp_col : ∀ w ∈ V', ∃ f : Fin n → Fin 3, f u = 0 ∧
          ∀ e ∈ E, e.val.1 ∈ insert u (compOf E V' w) → e.val.2 ∈ insert u (compOf E V' w) →
            f e.val.1 ≠ f e.val.2 := by
        intro w hw
        let K := compOf E V' w
        let Ku := insert u K
        have hK_sub_V' : K ⊆ V' := compOf_subset E V' w
        have hK_sub_V : K ⊆ V := hK_sub_V'.trans (Finset.erase_subset u V)
        have hKu_sub_V : Ku ⊆ V := Finset.insert_subset hu hK_sub_V
        have hu_not_K : u ∉ K := fun h => (Finset.mem_erase.mp (hK_sub_V' h)).1 rfl

        obtain ⟨x1, hx1, z1, hz1, hadj1⟩ := sub_conn_has_edge_out hconn hK_sub_V
          ⟨w, mem_compOf_self hw⟩ ⟨u, Finset.mem_sdiff.mpr ⟨hu, hu_not_K⟩⟩
        have hz1_eq : z1 = u := by
          have hz1' := Finset.mem_sdiff.mp hz1
          by_contra hne
          exact hz1'.2 (compOf_closed hx1 (Finset.mem_erase.mpr ⟨hne, hz1'.1⟩) hadj1)
        rw [hz1_eq] at hadj1

        have hrest_ne : (V' \ K).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          have hV'_eq : V' = K := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hempty) hK_sub_V'
          have hdisc' : ¬ IsConn E V' := hdisc
          exact hdisc' (hV'_eq ▸ compOf_isConn E V' w)

        have hV'_sdiff_sub : V' \ K ⊆ V := (Finset.sdiff_subset).trans (Finset.erase_subset u V)
        obtain ⟨x2, hx2, z2, hz2, hadj2⟩ := sub_conn_has_edge_out hconn hV'_sdiff_sub hrest_ne
          ⟨u, Finset.mem_sdiff.mpr ⟨hu, fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl⟩⟩
        have hz2_eq : z2 = u := by
          have hz2' := Finset.mem_sdiff.mp hz2
          have hx2' := Finset.mem_sdiff.mp hx2
          by_contra hne
          have hz2V' : z2 ∈ V' := Finset.mem_erase.mpr ⟨hne, hz2'.1⟩
          have hz2K : z2 ∈ K := by
            by_contra hnk; exact hz2'.2 (Finset.mem_sdiff.mpr ⟨hz2V', hnk⟩)
          exact hx2'.2 (compOf_closed hz2K hx2'.1 (adj_symm hadj2))
        rw [hz2_eq] at hadj2

        have hdeg_u_lt : degV E Ku u < 3 := by
          have hx2_not_Ku : x2 ∉ Ku := by
            have hx2' := Finset.mem_sdiff.mp hx2
            have hx2_ne : x2 ≠ u := (Finset.mem_erase.mp hx2'.1).1
            simp [Ku, hx2_ne, hx2'.2]
          have hlt : degV E Ku u < degV E V u := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.filter_subset_filter _ hKu_sub_V, fun h => ?_⟩
            have hx2_in : x2 ∈ nbrs E V u := Finset.mem_filter.mpr ⟨hV'_sdiff_sub hx2, adj_symm hadj2⟩
            rw [← h] at hx2_in
            exact hx2_not_Ku (Finset.mem_filter.mp hx2_in).1
          rw [hreg u hu] at hlt; exact hlt
        have hKu_conn : IsConn E Ku := by
          have hK_conn := compOf_isConn E V' w
          have hK_in_Ku : ∀ a ∈ K, ReachIn E Ku a u := fun a ha =>
            ReachIn_trans (ReachIn_mono (Finset.Subset.refl E) (Finset.subset_insert u K) (hK_conn a ha x1 hx1))
              (ReachIn_step (Finset.mem_insert_of_mem hx1) (Finset.mem_insert_self u K) hadj1)
          intro a ha b hb
          rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact ReachIn_refl _ _ _
          · exact ReachIn_symm (hK_in_Ku b hb')
          · exact hK_in_Ku a ha'
          · exact ReachIn_trans (hK_in_Ku a ha') (ReachIn_symm (hK_in_Ku b hb'))
        obtain ⟨f0, _, hf0⟩ := greedy_list_color E Ku.card Ku (fun _ => Finset.univ) rfl hKu_conn
          (fun v hv => by
            have : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
            rw [this]; exact le_trans (degV_mono v (Finset.Subset.refl E) hKu_sub_V) (hdeg v (hKu_sub_V hv)))
          ⟨u, Finset.mem_insert_self u K, by
            have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
            omega⟩

        let σ : Fin 3 → Fin 3 := fun c => c - f0 u
        refine ⟨fun v => σ (f0 v), by simp [σ], fun e he h1 h2 h => ?_⟩
        exact hf0 e he h1 h2 (by
          dsimp [σ] at h
          revert h
          generalize f0 e.val.1 = x; generalize f0 e.val.2 = y; generalize f0 u = z
          revert x y z; decide)
      let pickK : Finset (Fin n) → (Fin n → Fin 3) := fun K =>
        if h : ∃ w ∈ V', K = compOf E V' w then
          Classical.choose (hcomp_col (Classical.choose h) (Classical.choose_spec h).1)
        else fun _ => 0
      have hpickK_spec : ∀ w ∈ V', pickK (compOf E V' w) u = 0 ∧
          ∀ e ∈ E, e.val.1 ∈ insert u (compOf E V' w) → e.val.2 ∈ insert u (compOf E V' w) →
            pickK (compOf E V' w) e.val.1 ≠ pickK (compOf E V' w) e.val.2 := by
        intro w hw
        have hex : ∃ z ∈ V', compOf E V' w = compOf E V' z := ⟨w, hw, rfl⟩
        dsimp [pickK]; rw [dif_pos hex]
        have hsp := Classical.choose_spec (hcomp_col (Classical.choose hex) (Classical.choose_spec hex).1)
        have heq := (Classical.choose_spec hex).2
        exact ⟨hsp.1, fun e he h1 h2 => hsp.2 e he (heq ▸ h1) (heq ▸ h2)⟩
      let f : Fin n → Fin 3 := fun v => if v = u then 0 else pickK (compOf E V' v) v
      refine ⟨f, fun e he h1 h2 => ?_⟩
      have hne_e : e.val.1 ≠ e.val.2 := ne_of_lt e.property
      by_cases h1u : e.val.1 = u
      · have h2u : e.val.2 ≠ u := fun h => hne_e (h1u.trans h.symm)
        have h2' : e.val.2 ∈ V' := Finset.mem_erase.mpr ⟨h2u, h2⟩
        dsimp [f]; rw [if_pos h1u, if_neg h2u]
        have ⟨h0, hcol⟩ := hpickK_spec e.val.2 h2'
        rw [← h0, ← h1u]
        exact hcol e he (by rw [h1u]; exact Finset.mem_insert_self u _) (Finset.mem_insert_of_mem (mem_compOf_self h2'))
      · by_cases h2u : e.val.2 = u
        · have h1' : e.val.1 ∈ V' := Finset.mem_erase.mpr ⟨h1u, h1⟩
          dsimp [f]; rw [if_neg h1u, if_pos h2u]
          have ⟨h0, hcol⟩ := hpickK_spec e.val.1 h1'
          rw [← h0, ← h2u]
          exact hcol e he (Finset.mem_insert_of_mem (mem_compOf_self h1')) (by rw [h2u]; exact Finset.mem_insert_self u _)
        · have h1' : e.val.1 ∈ V' := Finset.mem_erase.mpr ⟨h1u, h1⟩
          have h2' : e.val.2 ∈ V' := Finset.mem_erase.mpr ⟨h2u, h2⟩
          have hsame : compOf E V' e.val.2 = compOf E V' e.val.1 :=
            compOf_eq_of_mem (compOf_closed (mem_compOf_self h1') h2' ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)
          dsimp [f]; rw [if_neg h1u, if_neg h2u, hsame]
          exact (hpickK_spec e.val.1 h1').2 e he (Finset.mem_insert_of_mem (mem_compOf_self h1'))
            (Finset.mem_insert_of_mem (compOf_closed (mem_compOf_self h1') h2' ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩))

    · push Not at hcut
      obtain ⟨a, ha⟩ := hV
      let Va := V.erase a
      have hVa_conn : IsConn E Va := hcut a ha

      by_cases hVa_2conn : ∀ u ∈ Va, IsConn E (Va.erase u)
      · let B0 := insert a (nbrs E V a)
        have hB0_sub : B0 ⊆ V := Finset.insert_subset ha (Finset.filter_subset _ _)
        have hB0_card : B0.card = 4 := by
          have ha_not : a ∉ nbrs E V a := fun h => adj_ne (Finset.mem_filter.mp h).2 rfl
          have h3 : (nbrs E V a).card = 3 := hreg a ha
          rw [Finset.card_insert_of_notMem ha_not, h3]
        have hrest_ne : (V \ B0).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h
          have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
          omega
        obtain ⟨x, hx, b, hb, hxb⟩ := sub_conn_has_edge_out hconn hB0_sub
          ⟨a, Finset.mem_insert_self a _⟩ hrest_ne
        have hb' := Finset.mem_sdiff.mp hb
        have hx_ne_a : x ≠ a := by
          intro h; subst h
          exact hb'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hb'.1, hxb⟩))
        have hx_nbr : x ∈ nbrs E V a := (Finset.mem_insert.mp hx).resolve_left hx_ne_a
        have hxa : adj E x a := adj_symm (Finset.mem_filter.mp hx_nbr).2
        have hba_ne : a ≠ b := fun h => hb'.2 (h ▸ Finset.mem_insert_self a _)
        have hab_nadj : ¬ adj E a b := fun h => hb'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hb'.1, h⟩))
        have hb_Va : b ∈ Va := Finset.mem_erase.mpr ⟨hba_ne.symm, hb'.1⟩
        exact color_via_cherry E V hdeg x a b (hB0_sub hx) ha hb'.1 hba_ne hab_nadj hxa hxb (hVa_2conn b hb_Va)

      · push Not at hVa_2conn
        let cutComps : Finset (Fin n × Finset (Fin n)) :=
          (Va ×ˢ Finset.univ).filter (fun p =>
            ¬ IsConn E (Va.erase p.1) ∧ ∃ w ∈ Va.erase p.1, p.2 = compOf E (Va.erase p.1) w)
        have hcutComps_ne : cutComps.Nonempty := by
          obtain ⟨u0, hu0, hdisc0⟩ := hVa_2conn
          have hne0 : (Va.erase u0).Nonempty := by
            have : (Va.erase u0).card = V.card - 2 := by
              rw [Finset.card_erase_of_mem hu0, Finset.card_erase_of_mem ha]; omega
            have : 0 < (Va.erase u0).card := by omega
            exact Finset.card_pos.mp this
          obtain ⟨w0, hw0⟩ := hne0
          exact ⟨(u0, compOf E (Va.erase u0) w0),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu0, Finset.mem_univ _⟩, hdisc0, w0, hw0, rfl⟩⟩

        obtain ⟨⟨u1, K1⟩, hp1, hmin1⟩ := cutComps.exists_min_image (fun p => p.2.card) hcutComps_ne
        have hp1' := Finset.mem_filter.mp hp1
        have hu1 : u1 ∈ Va := (Finset.mem_product.mp hp1'.1).1
        have hdisc1 : ¬ IsConn E (Va.erase u1) := hp1'.2.1
        obtain ⟨w1, hw1, hK1_eq⟩ := hp1'.2.2
        dsimp only at hw1 hK1_eq

        let cutComps2 := cutComps.filter (fun p => Disjoint p.2 K1)
        have hcutComps2_ne : cutComps2.Nonempty := by
          have hrest1 : ((Va.erase u1) \ K1).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro h
            have heq : Va.erase u1 = K1 :=
              Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h) (hK1_eq ▸ compOf_subset _ _ _)
            exact hdisc1 (heq ▸ hK1_eq ▸ compOf_isConn _ _ _)
          obtain ⟨w2, hw2⟩ := hrest1
          have hw2' := Finset.mem_sdiff.mp hw2
          have hne_comp : compOf E (Va.erase u1) w2 ≠ K1 := fun h => hw2'.2 (h ▸ mem_compOf_self hw2'.1)
          have hdisj : Disjoint (compOf E (Va.erase u1) w2) K1 :=
            hK1_eq ▸ compOf_disjoint (hK1_eq ▸ hne_comp)
          exact ⟨(u1, compOf E (Va.erase u1) w2), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu1, Finset.mem_univ _⟩, hdisc1, w2, hw2'.1, rfl⟩, hdisj⟩⟩
        obtain ⟨⟨u2, K2⟩, hp2, hmin2⟩ := cutComps2.exists_min_image (fun p => p.2.card) hcutComps2_ne
        have hp2_filt := Finset.mem_filter.mp hp2
        have hp2' := Finset.mem_filter.mp hp2_filt.1
        have hdisj21 : Disjoint K2 K1 := hp2_filt.2
        have hu2 : u2 ∈ Va := (Finset.mem_product.mp hp2'.1).1
        have hdisc2 : ¬ IsConn E (Va.erase u2) := hp2'.2.1
        obtain ⟨w2, hw2, hK2_eq⟩ := hp2'.2.2
        dsimp only at hw2 hK2_eq
        have hK1_sub_Va : K1 ⊆ Va.erase u1 := hK1_eq ▸ compOf_subset _ _ _
        have hK2_sub_Va : K2 ⊆ Va.erase u2 := hK2_eq ▸ compOf_subset _ _ _
        have hK1_sub_V : K1 ⊆ V := hK1_sub_Va.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
        have hK2_sub_V : K2 ⊆ V := hK2_sub_Va.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
        have hK1_ne : K1.Nonempty := ⟨w1, hK1_eq ▸ mem_compOf_self hw1⟩
        have hK2_ne : K2.Nonempty := ⟨w2, hK2_eq ▸ mem_compOf_self hw2⟩
        have ha_not_K1 : a ∉ K1 := fun h => (Finset.mem_erase.mp ((Finset.erase_subset _ _) (hK1_sub_Va h))).1 rfl
        have ha_not_K2 : a ∉ K2 := fun h => (Finset.mem_erase.mp ((Finset.erase_subset _ _) (hK2_sub_Va h))).1 rfl
        have hu1_not_K1 : u1 ∉ K1 := fun h => (Finset.mem_erase.mp (hK1_sub_Va h)).1 rfl
        have hu2_not_K2 : u2 ∉ K2 := fun h => (Finset.mem_erase.mp (hK2_sub_Va h)).1 rfl
        have hK1_closed : ∀ x ∈ K1, ∀ y ∈ Va.erase u1, adj E x y → y ∈ K1 :=
          fun x hx y hy hadj => hK1_eq ▸ compOf_closed (hK1_eq ▸ hx) hy hadj
        have hK2_closed : ∀ x ∈ K2, ∀ y ∈ Va.erase u2, adj E x y → y ∈ K2 :=
          fun x hx y hy hadj => hK2_eq ▸ compOf_closed (hK2_eq ▸ hx) hy hadj

        have hK1_reach_u1 : ∀ z ∈ K1, ∀ x ∈ K1.erase z, ReachIn E (insert u1 (K1.erase z)) x u1 := by
          intro z hz x hx
          let C := compOf E (K1.erase z) x
          have hC_sub : C ⊆ K1.erase z := compOf_subset _ _ _
          have hC_lt : C.card < K1.card := by
            have := Finset.card_le_card hC_sub
            rw [Finset.card_erase_of_mem hz] at this
            have := Finset.card_pos.mpr hK1_ne; omega

          by_cases hedge : ∃ p ∈ C, adj E p u1
          · obtain ⟨p, hp, hpu1⟩ := hedge
            have hp_in : p ∈ K1.erase z := hC_sub hp
            have hC_conn := compOf_isConn E (K1.erase z) x
            have h1 := ReachIn_mono (Finset.Subset.refl E) (hC_sub.trans (Finset.subset_insert u1 _))
              (hC_conn x (mem_compOf_self hx) p hp)
            exact ReachIn_trans h1 (ReachIn_step (Finset.mem_insert_of_mem hp_in) (Finset.mem_insert_self u1 _) hpu1)
          · exfalso
            push Not at hedge
            have hz_Va : z ∈ Va := (Finset.erase_subset u1 Va) (hK1_sub_Va hz)
            have hx_Va : x ∈ Va.erase z :=
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, (Finset.erase_subset u1 Va) (hK1_sub_Va (Finset.mem_erase.mp hx).2)⟩
            have hC_eq : C = compOf E (Va.erase z) x := by
              apply Finset.Subset.antisymm
              · intro y hy
                have hy' := Finset.mem_filter.mp hy
                have hsub_er : K1.erase z ⊆ Va.erase z := fun t ht =>
                  Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1, (Finset.erase_subset u1 Va) (hK1_sub_Va (Finset.mem_erase.mp ht).2)⟩
                exact Finset.mem_filter.mpr ⟨hsub_er hy'.1, ReachIn_mono (Finset.Subset.refl E) hsub_er hy'.2⟩
              · intro y hy
                have hpath := (Finset.mem_filter.mp hy).2
                have hxC : x ∈ C := mem_compOf_self hx
                by_contra hy_not
                obtain ⟨p, hp, q, hq, hpq⟩ := reachIn_exit hpath hxC hy_not
                have hq' := Finset.mem_sdiff.mp hq
                have hq_ne_u1 : q ≠ u1 := fun h => hedge p hp (h ▸ hpq)
                have hq_Va1 : q ∈ Va.erase u1 := Finset.mem_erase.mpr ⟨hq_ne_u1, (Finset.erase_subset z Va) hq'.1⟩
                have hq_K1 : q ∈ K1 := hK1_closed p ((Finset.erase_subset z K1) (hC_sub hp)) q hq_Va1 hpq
                have hq_er : q ∈ K1.erase z := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq'.1).1, hq_K1⟩
                exact hq'.2 (compOf_closed hp hq_er hpq)
            have hu1_not_C : u1 ∉ C := fun h => hu1_not_K1 ((Finset.erase_subset z K1) (hC_sub h))
            have hu1_er : u1 ∈ Va.erase z := Finset.mem_erase.mpr ⟨fun h => hu1_not_K1 (h ▸ hz), hu1⟩
            have hdisc_z : ¬ IsConn E (Va.erase z) := by
              intro hc
              have hu1_in : u1 ∈ compOf E (Va.erase z) x := Finset.mem_filter.mpr ⟨hu1_er, hc x hx_Va u1 hu1_er⟩
              rw [← hC_eq] at hu1_in
              exact hu1_not_C hu1_in
            have hmem_cc : (z, C) ∈ cutComps :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz_Va, Finset.mem_univ _⟩, hdisc_z, x, hx_Va, hC_eq⟩
            have hle := hmin1 (z, C) hmem_cc
            dsimp only at hle
            omega

        have hK2_reach_u2 : ∀ z ∈ K2, ∀ x ∈ K2.erase z, ReachIn E (insert u2 (K2.erase z)) x u2 := by
          intro z hz x hx
          let C := compOf E (K2.erase z) x
          have hC_sub : C ⊆ K2.erase z := compOf_subset _ _ _
          have hC_lt : C.card < K2.card := by
            have := Finset.card_le_card hC_sub
            rw [Finset.card_erase_of_mem hz] at this
            have := Finset.card_pos.mpr hK2_ne; omega
          by_cases hedge : ∃ p ∈ C, adj E p u2
          · obtain ⟨p, hp, hpu2⟩ := hedge
            have hp_in : p ∈ K2.erase z := hC_sub hp
            have hC_conn := compOf_isConn E (K2.erase z) x
            have h1 := ReachIn_mono (Finset.Subset.refl E) (hC_sub.trans (Finset.subset_insert u2 _))
              (hC_conn x (mem_compOf_self hx) p hp)
            exact ReachIn_trans h1 (ReachIn_step (Finset.mem_insert_of_mem hp_in) (Finset.mem_insert_self u2 _) hpu2)
          · exfalso
            push Not at hedge
            have hz_Va : z ∈ Va := (Finset.erase_subset u2 Va) (hK2_sub_Va hz)
            have hx_Va : x ∈ Va.erase z :=
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, (Finset.erase_subset u2 Va) (hK2_sub_Va (Finset.mem_erase.mp hx).2)⟩
            have hC_eq : C = compOf E (Va.erase z) x := by
              apply Finset.Subset.antisymm
              · intro y hy
                have hy' := Finset.mem_filter.mp hy
                have hsub_er : K2.erase z ⊆ Va.erase z := fun t ht =>
                  Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1, (Finset.erase_subset u2 Va) (hK2_sub_Va (Finset.mem_erase.mp ht).2)⟩
                exact Finset.mem_filter.mpr ⟨hsub_er hy'.1, ReachIn_mono (Finset.Subset.refl E) hsub_er hy'.2⟩
              · intro y hy
                have hpath := (Finset.mem_filter.mp hy).2
                have hxC : x ∈ C := mem_compOf_self hx
                by_contra hy_not
                obtain ⟨p, hp, q, hq, hpq⟩ := reachIn_exit hpath hxC hy_not
                have hq' := Finset.mem_sdiff.mp hq
                have hq_ne_u2 : q ≠ u2 := fun h => hedge p hp (h ▸ hpq)
                have hq_Va2 : q ∈ Va.erase u2 := Finset.mem_erase.mpr ⟨hq_ne_u2, (Finset.erase_subset z Va) hq'.1⟩
                have hq_K2 : q ∈ K2 := hK2_closed p ((Finset.erase_subset z K2) (hC_sub hp)) q hq_Va2 hpq
                have hq_er : q ∈ K2.erase z := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq'.1).1, hq_K2⟩
                exact hq'.2 (compOf_closed hp hq_er hpq)
            have hu2_not_C : u2 ∉ C := fun h => hu2_not_K2 ((Finset.erase_subset z K2) (hC_sub h))
            have hu2_er : u2 ∈ Va.erase z := Finset.mem_erase.mpr ⟨fun h => hu2_not_K2 (h ▸ hz), hu2⟩
            have hdisc_z : ¬ IsConn E (Va.erase z) := by
              intro hc
              have hu2_in : u2 ∈ compOf E (Va.erase z) x := Finset.mem_filter.mpr ⟨hu2_er, hc x hx_Va u2 hu2_er⟩
              rw [← hC_eq] at hu2_in
              exact hu2_not_C hu2_in
            have hC_disj : Disjoint C K1 := Finset.disjoint_of_subset_left (hC_sub.trans (Finset.erase_subset z K2)) hdisj21
            have hmem_cc2 : (z, C) ∈ cutComps2 := Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz_Va, Finset.mem_univ _⟩, hdisc_z, x, hx_Va, hC_eq⟩, hC_disj⟩
            have hle := hmin2 (z, C) hmem_cc2
            dsimp only at hle
            omega

        have hu2_not_K1 : u2 ∉ K1 := by
          intro hu2_in

          have hK2_sub_Va' : K2 ⊆ Va := hK2_sub_Va.trans (Finset.erase_subset _ _)
          obtain ⟨p, hp, q, hq, hpq⟩ := sub_conn_has_edge_out hVa_conn hK2_sub_Va' hK2_ne
            ⟨u2, Finset.mem_sdiff.mpr ⟨hu2, hu2_not_K2⟩⟩
          have hq_eq : q = u2 := by
            have hq' := Finset.mem_sdiff.mp hq
            by_contra hne
            exact hq'.2 (hK2_closed p hp q (Finset.mem_erase.mpr ⟨hne, hq'.1⟩) hpq)
          rw [hq_eq] at hpq

          have hp_ne_u1 : p ≠ u1 := by
            intro hp_u1
            rw [hp_u1] at hp

            exact False.elim (by
              have : ∃ x ∈ K1, adj E x u1 := by
                obtain ⟨x, hx, y, hy, hxy⟩ := sub_conn_has_edge_out hVa_conn (hK1_sub_Va.trans (Finset.erase_subset _ _)) hK1_ne
                  ⟨u1, Finset.mem_sdiff.mpr ⟨hu1, hu1_not_K1⟩⟩
                have hy_eq : y = u1 := by
                  have hy' := Finset.mem_sdiff.mp hy; by_contra hne
                  exact hy'.2 (hK1_closed x hx y (Finset.mem_erase.mpr ⟨hne, hy'.1⟩) hxy)
                exact ⟨x, hx, hy_eq ▸ hxy⟩

              have hK1_gt1 : 2 ≤ K1.card := by
                by_contra hlt2
                have h1 : K1.card = 1 := by have := Finset.card_pos.mpr hK1_ne; omega
                have hK1_eq_s : K1 = {u2} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hu2_in, fun y hy => by
                  have := Finset.card_eq_one.mp h1; obtain ⟨z, hz⟩ := this
                  rw [hz] at hu2_in hy; simp at hu2_in hy; rw [hy, hu2_in]⟩
                have hsub_nbr : nbrs E V u2 ⊆ {a, u1} := by
                  intro y hy
                  have hy' := Finset.mem_filter.mp hy
                  by_cases hya : y = a
                  · simp [hya]
                  · by_cases hyu1 : y = u1
                    · simp [hyu1]
                    · exfalso
                      have hy_K1 := hK1_closed u2 hu2_in y (Finset.mem_erase.mpr ⟨hyu1, Finset.mem_erase.mpr ⟨hya, hy'.1⟩⟩) hy'.2
                      rw [hK1_eq_s] at hy_K1; simp at hy_K1
                      exact adj_ne hy'.2 hy_K1.symm
                have hle2 : degV E V u2 ≤ 2 := le_trans (Finset.card_le_card hsub_nbr) Finset.card_le_two
                have := hreg u2 ((Finset.erase_subset a V) hu2); omega
              have hne_er : (K1.erase u2).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu2_in]; omega)
              obtain ⟨x0, hx0_er⟩ := hne_er
              have hx0_m := Finset.mem_erase.mp hx0_er
              have hreach : ReachIn E (insert u1 (K1.erase u2)) x0 u1 := hK1_reach_u1 u2 hu2_in x0 hx0_er
              have hsub_Va2 : insert u1 (K1.erase u2) ⊆ Va.erase u2 := by
                intro t ht
                rcases Finset.mem_insert.mp ht with rfl | ht'
                · exact Finset.mem_erase.mpr ⟨fun h => hu1_not_K1 (h ▸ hu2_in), hu1⟩
                · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht').1, (Finset.erase_subset u1 Va) (hK1_sub_Va (Finset.mem_erase.mp ht').2)⟩
              have hpath2 : ReachIn E (Va.erase u2) u1 x0 := ReachIn_symm (ReachIn_mono (Finset.Subset.refl E) hsub_Va2 hreach)
              have hx0_K2 : x0 ∈ K2 := by
                have h1 : compOf E (Va.erase u2) u1 = K2 := hK2_eq ▸ compOf_eq_of_mem (hK2_eq ▸ hp)
                rw [← h1]
                exact Finset.mem_filter.mpr ⟨hsub_Va2 (Finset.mem_insert_of_mem hx0_er), hpath2⟩
              exact Finset.disjoint_left.mp hdisj21 hx0_K2 hx0_m.2)
          have hp_K1 : p ∈ K1 := hK1_closed u2 hu2_in p (Finset.mem_erase.mpr ⟨hp_ne_u1, hK2_sub_Va' hp⟩) (adj_symm hpq)
          exact Finset.disjoint_left.mp hdisj21 hp hp_K1
        have hu1_not_K2 : u1 ∉ K2 := by
          intro hu1_in
          obtain ⟨x1, hx1, y1, hy1, hxy1⟩ := sub_conn_has_edge_out hVa_conn (hK1_sub_Va.trans (Finset.erase_subset _ _)) hK1_ne
            ⟨u1, Finset.mem_sdiff.mpr ⟨hu1, hu1_not_K1⟩⟩
          have hy1_eq : y1 = u1 := by
            have hy1' := Finset.mem_sdiff.mp hy1; by_contra hne
            exact hy1'.2 (hK1_closed x1 hx1 y1 (Finset.mem_erase.mpr ⟨hne, hy1'.1⟩) hxy1)
          rw [hy1_eq] at hxy1
          have hx1_ne_u2 : x1 ≠ u2 := fun h => hu2_not_K1 (h ▸ hx1)
          have hx1_K2 : x1 ∈ K2 := hK2_closed u1 hu1_in x1
            (Finset.mem_erase.mpr ⟨hx1_ne_u2, (Finset.erase_subset u1 Va) (hK1_sub_Va hx1)⟩) (adj_symm hxy1)
          exact Finset.disjoint_left.mp hdisj21 hx1_K2 hx1

        have hb_ex : ∃ b ∈ K1, adj E a b := by
          obtain ⟨b, hb, z, hz, hbz⟩ := sub_conn_has_edge_out (hcut u1 ((Finset.erase_subset a V) hu1))
            (by intro t ht; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hK1_sub_Va ht)).1, hK1_sub_V ht⟩)
            hK1_ne ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu1).1.symm, ha⟩, ha_not_K1⟩⟩
          have hz_eq : z = a := by
            have hz' := Finset.mem_sdiff.mp hz; by_contra hne
            have hz_Va1 : z ∈ Va.erase u1 := Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hz'.1).1, Finset.mem_erase.mpr ⟨hne, (Finset.erase_subset u1 V) hz'.1⟩⟩
            exact hz'.2 (hK1_closed b hb z hz_Va1 hbz)
          exact ⟨b, hb, hz_eq ▸ adj_symm hbz⟩
        have hc_ex : ∃ c ∈ K2, adj E a c := by
          obtain ⟨c, hc, z, hz, hcz⟩ := sub_conn_has_edge_out (hcut u2 ((Finset.erase_subset a V) hu2))
            (by intro t ht; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hK2_sub_Va ht)).1, hK2_sub_V ht⟩)
            hK2_ne ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu2).1.symm, ha⟩, ha_not_K2⟩⟩
          have hz_eq : z = a := by
            have hz' := Finset.mem_sdiff.mp hz; by_contra hne
            have hz_Va2 : z ∈ Va.erase u2 := Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hz'.1).1, Finset.mem_erase.mpr ⟨hne, (Finset.erase_subset u2 V) hz'.1⟩⟩
            exact hz'.2 (hK2_closed c hc z hz_Va2 hcz)
          exact ⟨c, hc, hz_eq ▸ adj_symm hcz⟩
        obtain ⟨b, hbK1, hab⟩ := hb_ex
        obtain ⟨c, hcK2, hac⟩ := hc_ex
        have hbc_ne : b ≠ c := fun h => Finset.disjoint_left.mp hdisj21 (h ▸ hcK2) hbK1
        have hbc_nadj : ¬ adj E b c := by
          intro hadj
          have hc_ne_u1 : c ≠ u1 := fun h => hu1_not_K2 (h ▸ hcK2)
          have hc_Va1 : c ∈ Va.erase u1 := Finset.mem_erase.mpr ⟨hc_ne_u1, (Finset.erase_subset u2 Va) (hK2_sub_Va hcK2)⟩
          exact Finset.disjoint_left.mp hdisj21 hcK2 (hK1_closed b hbK1 c hc_Va1 hadj)

        let V' := (V.erase b).erase c
        have hG0_sub : (Va \ K1) \ K2 ⊆ V' := by
          intro t ht
          have ht2 := Finset.mem_sdiff.mp ht
          have ht1 := Finset.mem_sdiff.mp ht2.1
          exact Finset.mem_erase.mpr ⟨fun h => ht2.2 (h ▸ hcK2),
            Finset.mem_erase.mpr ⟨fun h => ht1.2 (h ▸ hbK1), (Finset.erase_subset a V) ht1.1⟩⟩
        have hu1_G0 : u1 ∈ (Va \ K1) \ K2 :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hu1, hu1_not_K1⟩, hu1_not_K2⟩
        have hu2_G0 : u2 ∈ (Va \ K1) \ K2 :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hu2, hu2_not_K1⟩, hu2_not_K2⟩
        have hG0_conn : IsConn E ((Va \ K1) \ K2) := by
          have h1_conn : IsConn E (Va \ K1) := fun x hx y hy =>
            shortcut_comp hu1 hK1_sub_Va hK1_closed (hVa_conn x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1) hx hy
          intro x hx y hy
          have hu2_in1 : u2 ∈ Va \ K1 := Finset.mem_sdiff.mpr ⟨hu2, hu2_not_K1⟩
          have hK2_sub1 : K2 ⊆ (Va \ K1).erase u2 := fun t ht =>
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hK2_sub_Va ht)).1,
              Finset.mem_sdiff.mpr ⟨(Finset.erase_subset u2 Va) (hK2_sub_Va ht), Finset.disjoint_left.mp hdisj21 ht⟩⟩
          have hK2_cl1 : ∀ p ∈ K2, ∀ q ∈ (Va \ K1).erase u2, adj E p q → q ∈ K2 :=
            fun p hp q hq hpq => hK2_closed p hp q (Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hq).1, (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq).2).1⟩) hpq
          exact shortcut_comp hu2_in1 hK2_sub1 hK2_cl1
            (h1_conn x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1) hx hy

        have hVa'_reach_u1 : ∀ x ∈ V', x ≠ a → ReachIn E V' x u1 := by
          intro x hx hxa
          have hx_c := Finset.mem_erase.mp hx
          have hx_b := Finset.mem_erase.mp hx_c.2
          have hx_Va : x ∈ Va := Finset.mem_erase.mpr ⟨hxa, hx_b.2⟩
          by_cases hx1 : x ∈ K1
          · have h1 := hK1_reach_u1 b hbK1 x (Finset.mem_erase.mpr ⟨hx_b.1, hx1⟩)
            have hsub1 : insert u1 (K1.erase b) ⊆ V' := by
              intro t ht
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact hG0_sub hu1_G0
              · have ht'_b := Finset.mem_erase.mp ht'
                exact Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisj21 (h ▸ hcK2) ht'_b.2,
                  Finset.mem_erase.mpr ⟨ht'_b.1, hK1_sub_V ht'_b.2⟩⟩
            exact ReachIn_mono (Finset.Subset.refl E) hsub1 h1
          · by_cases hx2 : x ∈ K2
            · have h2 := hK2_reach_u2 c hcK2 x (Finset.mem_erase.mpr ⟨hx_c.1, hx2⟩)
              have hsub2 : insert u2 (K2.erase c) ⊆ V' := by
                intro t ht
                rcases Finset.mem_insert.mp ht with rfl | ht'
                · exact hG0_sub hu2_G0
                · have ht'_c := Finset.mem_erase.mp ht'
                  exact Finset.mem_erase.mpr ⟨ht'_c.1,
                    Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisj21 ht'_c.2 (h ▸ hbK1), hK2_sub_V ht'_c.2⟩⟩
              exact ReachIn_trans (ReachIn_mono (Finset.Subset.refl E) hsub2 h2)
                (ReachIn_mono (Finset.Subset.refl E) hG0_sub (hG0_conn u2 hu2_G0 u1 hu1_G0))
            · have hxG0 : x ∈ (Va \ K1) \ K2 :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hx_Va, hx1⟩, hx2⟩
              exact ReachIn_mono (Finset.Subset.refl E) hG0_sub (hG0_conn x hxG0 u1 hu1_G0)

        have ha_V' : a ∈ V' := Finset.mem_erase.mpr ⟨(adj_ne hac), Finset.mem_erase.mpr ⟨(adj_ne hab), ha⟩⟩
        have ha_reach_u1 : ReachIn E V' a u1 := by
          have hcard3 : (nbrs E V a).card = 3 := hreg a ha
          have hsub_ne : ((nbrs E V a).erase b).erase c |>.Nonempty := by
            have hb_in : b ∈ nbrs E V a := Finset.mem_filter.mpr ⟨hK1_sub_V hbK1, hab⟩
            have hc_in : c ∈ (nbrs E V a).erase b :=
              Finset.mem_erase.mpr ⟨hbc_ne.symm, Finset.mem_filter.mpr ⟨hK2_sub_V hcK2, hac⟩⟩
            have h1 : (((nbrs E V a).erase b).erase c).card = 1 := by
              rw [Finset.card_erase_of_mem hc_in, Finset.card_erase_of_mem hb_in, hcard3]
            exact Finset.card_pos.mp (by omega)
          obtain ⟨d, hd⟩ := hsub_ne
          have hd_c := Finset.mem_erase.mp hd
          have hd_b := Finset.mem_erase.mp hd_c.2
          have hd_nbr := Finset.mem_filter.mp hd_b.2
          have hd_V' : d ∈ V' := Finset.mem_erase.mpr ⟨hd_c.1, Finset.mem_erase.mpr ⟨hd_b.1, hd_nbr.1⟩⟩
          have hd_ne_a : d ≠ a := (adj_ne hd_nbr.2).symm
          exact ReachIn_trans (ReachIn_step ha_V' hd_V' hd_nbr.2) (hVa'_reach_u1 d hd_V' hd_ne_a)
        have hV'_conn : IsConn E V' := by
          intro x hx y hy
          have hxu : ReachIn E V' x u1 := by
            by_cases hxa : x = a
            · subst hxa; exact ha_reach_u1
            · exact hVa'_reach_u1 x hx hxa
          have hyu : ReachIn E V' y u1 := by
            by_cases hya : y = a
            · subst hya; exact ha_reach_u1
            · exact hVa'_reach_u1 y hy hya
          exact ReachIn_trans hxu (ReachIn_symm hyu)
        exact color_via_cherry E V hdeg a b c ha (hK1_sub_V hbK1) (hK2_sub_V hcK2) hbc_ne hbc_nadj hab hac hV'_conn

theorem part1 (n : ℕ) (H : Finset (Edge n)) :
    let p := ∑ v : Fin n, (deg H v - 3)
    ∃ (F B : Finset (Finset (Edge n))) (need : (Fin n → Fin 3) → Finset (Finset (Edge n))),
      Disjoint F B ∧ 4 * F.card ≤ n ∧ (∀ Q ∈ F, Q.card = 6) ∧ B.card ≤ 2 * p ∧
      (∀ Q ∈ F ∪ B, Q.Nonempty ∧ Q ⊆ H) ∧
      (∀ Q ∈ F ∪ B, ∀ U ∈ F ∪ B, Q ≠ U → Disjoint Q U) ∧
      (∀ g, need g ⊆ B) ∧
      (∀ g h, (∀ v, 3 < deg H v → g v = h v) → need g = need h) ∧
      ∀ R ⊆ H, ∀ g, fit H R g ↔ ∀ Q ∈ F ∪ need g, ¬ Disjoint Q R := by
  intro p
  let S : Finset (Fin n) := Finset.univ.filter (fun v => 3 < deg H v)
  let L : Finset (Fin n) := Finset.univ.filter (fun v => deg H v ≤ 3)
  have hSL_disj : Disjoint S L := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [S, L, Finset.mem_filter] at h1 h2; omega
  have hSL_mem : ∀ v : Fin n, v ∈ S ∨ v ∈ L := fun v => by
    simp only [S, L, Finset.mem_filter, Finset.mem_univ, true_and]; omega

  let comps : Finset (Finset (Fin n)) := L.image (fun u => compOf H L u)
  let EC : Finset (Fin n) → Finset (Edge n) := fun C => H.filter (fun e => e.val.1 ∈ C ∨ e.val.2 ∈ C)
  let Eout : Finset (Fin n) → Finset (Edge n) := fun C =>
    H.filter (fun e => (e.val.1 ∈ C ∧ e.val.2 ∈ S) ∨ (e.val.2 ∈ C ∧ e.val.1 ∈ S))
  let ESS : Finset (Edge n) := H.filter (fun e => e.val.1 ∈ S ∧ e.val.2 ∈ S)
  have hcomp_closed : ∀ C ∈ comps, ∀ e ∈ H, (e.val.1 ∈ C → e.val.2 ∈ L → e.val.2 ∈ C) ∧
      (e.val.2 ∈ C → e.val.1 ∈ L → e.val.1 ∈ C) := by
    intro C hC e he
    rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
    exact ⟨fun h1 h2 => compOf_closed h1 h2 ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩,
           fun h1 h2 => compOf_closed h1 h2 ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩
  have hcomp_disj : ∀ C1 ∈ comps, ∀ C2 ∈ comps, C1 ≠ C2 → Disjoint C1 C2 := by
    intro C1 h1 C2 h2 hne
    rcases Finset.mem_image.mp h1 with ⟨u1, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨u2, _, rfl⟩
    exact compOf_disjoint hne
  have hEC_disj : ∀ C1 ∈ comps, ∀ C2 ∈ comps, C1 ≠ C2 → Disjoint (EC C1) (EC C2) := by
    intro C1 h1 C2 h2 hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hC1_sub : C1 ⊆ L := by rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩; exact compOf_subset H L u
    have hC2_sub : C2 ⊆ L := by rcases Finset.mem_image.mp h2 with ⟨u, _, rfl⟩; exact compOf_subset H L u
    have hd := hcomp_disj C1 h1 C2 h2 hne
    have h1' := (Finset.mem_filter.mp he1)
    have h2' := (Finset.mem_filter.mp he2)
    rcases h1'.2 with ha | ha <;> rcases h2'.2 with hb | hb
    · exact Finset.disjoint_left.mp hd ha hb
    · exact Finset.disjoint_left.mp hd ((hcomp_closed C1 h1 e h1'.1).1 ha (hC2_sub hb)) hb
    · exact Finset.disjoint_left.mp hd ((hcomp_closed C1 h1 e h1'.1).2 ha (hC2_sub hb)) hb
    · exact Finset.disjoint_left.mp hd ha hb
  have hEC_disj_ESS : ∀ C ∈ comps, Disjoint (EC C) ESS := by
    intro C hC
    have hC_sub : C ⊆ L := by rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩; exact compOf_subset H L u
    rw [Finset.disjoint_left]; intro e h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rcases h1' with ha | ha
    · exact Finset.disjoint_left.mp hSL_disj h2'.1 (hC_sub ha)
    · exact Finset.disjoint_left.mp hSL_disj h2'.2 (hC_sub ha)

  let extC : Finset (Fin n) → (Fin n → Fin 3) → Prop := fun C g =>
    ∃ f : Fin n → Fin 3, (∀ v ∈ S, f v = g v) ∧ ∀ e ∈ EC C, f e.val.1 ≠ f e.val.2

  have hrelease_ext : ∀ C ∈ comps, ∀ R ⊆ H, ∀ (g : Fin n → Fin 3), ¬ Disjoint (EC C) R →
      ∃ f : Fin n → Fin 3, (∀ v ∈ S, f v = g v) ∧ ∀ e ∈ EC C, e ∉ R → f e.val.1 ≠ f e.val.2 := by
    intro C hC R _ g hnd
    have hC_sub : C ⊆ L := by rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩; exact compOf_subset H L u
    have hC_conn : IsConn H C := by rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩; exact compOf_isConn H L u
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨e0, he0C, he0R⟩ := hnd
    let E' := H \ R
    let Lcol : Fin n → Finset (Fin 3) := fun v =>
      Finset.univ \ ((S.filter (adj E' v)).image g)
    have hLcol_deg : ∀ v ∈ C, degV E' C v ≤ (Lcol v).card := by
      intro v hv
      have hdisj_nbr : Disjoint (nbrs E' C v) (S.filter (adj E' v)) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact Finset.disjoint_left.mp hSL_disj (Finset.mem_filter.mp h2).1 (hC_sub (Finset.mem_filter.mp h1).1)
      have hsub_u : nbrs E' C v ∪ S.filter (adj E' v) ⊆ nbrs H Finset.univ v := by
        intro w hw
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_mono Finset.sdiff_subset (Finset.mem_filter.mp h1).2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_mono Finset.sdiff_subset (Finset.mem_filter.mp h2).2⟩
      have hsum_le3 : degV E' C v + (S.filter (adj E' v)).card ≤ 3 := by
        calc degV E' C v + (S.filter (adj E' v)).card
            = (nbrs E' C v ∪ S.filter (adj E' v)).card := (Finset.card_union_of_disjoint hdisj_nbr).symm
          _ ≤ (nbrs H Finset.univ v).card := Finset.card_le_card hsub_u
          _ = deg H v := degV_univ_eq_deg H v
          _ ≤ 3 := (Finset.mem_filter.mp (hC_sub hv)).2
      have hcard_L : (Lcol v).card = 3 - ((S.filter (adj E' v)).image g).card := by
        dsimp [Lcol]; rw [Finset.card_sdiff, Finset.inter_univ]
        have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
        rw [h3]
      have himg : ((S.filter (adj E' v)).image g).card ≤ (S.filter (adj E' v)).card := Finset.card_image_le
      omega

    have hK_col : ∀ u ∈ C, ∃ f : Fin n → Fin 3,
        (∀ v ∈ compOf E' C u, f v ∈ Lcol v) ∧
        ∀ e ∈ E', e.val.1 ∈ compOf E' C u → e.val.2 ∈ compOf E' C u → f e.val.1 ≠ f e.val.2 := by
      intro u hu
      let K := compOf E' C u
      have hK_sub : K ⊆ C := compOf_subset E' C u
      have hK_strict : ∃ w ∈ K, degV E' K w < (Lcol w).card := by
        by_cases hKC : K = C
        ·
          have he0H := (Finset.mem_filter.mp he0C).1
          have he0_end : ∃ w ∈ C, ∃ z : Fin n, (e0.val.1 = w ∧ e0.val.2 = z) ∨ (e0.val.1 = z ∧ e0.val.2 = w) := by
            rcases (Finset.mem_filter.mp he0C).2 with h1 | h2
            · exact ⟨e0.val.1, h1, e0.val.2, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨e0.val.2, h2, e0.val.1, Or.inr ⟨rfl, rfl⟩⟩
          obtain ⟨w, hwC, z, hz⟩ := he0_end
          have hzw_nadj : ¬ adj E' w z := by
            intro ⟨e1, he1, h1⟩
            have he1_eq : e1 = e0 := by
              apply Subtype.ext
              rcases hz with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h1 with ⟨b1, b2⟩ | ⟨b1, b2⟩
              · exact Prod.ext (b1.trans a1.symm) (b2.trans a2.symm)
              · exfalso; have p0 := e0.property; have p1 := e1.property
                rw [a1, a2] at p0; rw [b1, b2] at p1; exact lt_asymm p0 p1
              · exfalso; have p0 := e0.property; have p1 := e1.property
                rw [a1, a2] at p0; rw [b1, b2] at p1; exact lt_asymm p0 p1
              · exact Prod.ext (b1.trans a1.symm) (b2.trans a2.symm)
            exact (Finset.mem_sdiff.mp he1).2 (he1_eq ▸ he0R)
          have hzw_adjH : adj H w z := by
            rcases hz with ⟨a1, a2⟩ | ⟨a1, a2⟩
            · exact ⟨e0, he0H, Or.inl ⟨a1, a2⟩⟩
            · exact ⟨e0, he0H, Or.inr ⟨a1, a2⟩⟩
          have hdisj_nbr : Disjoint (nbrs E' C w) (S.filter (adj E' w)) := by
            rw [Finset.disjoint_left]; intro t h1 h2
            exact Finset.disjoint_left.mp hSL_disj (Finset.mem_filter.mp h2).1 (hC_sub (Finset.mem_filter.mp h1).1)
          have hsub_u : nbrs E' C w ∪ S.filter (adj E' w) ⊆ (nbrs H Finset.univ w).erase z := by
            intro t ht
            have ht_adj : adj E' w t := by
              rcases Finset.mem_union.mp ht with h1 | h2
              · exact (Finset.mem_filter.mp h1).2
              · exact (Finset.mem_filter.mp h2).2
            exact Finset.mem_erase.mpr ⟨fun h => hzw_nadj (h ▸ ht_adj),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_mono Finset.sdiff_subset ht_adj⟩⟩
          have hz_in : z ∈ nbrs H Finset.univ w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw_adjH⟩
          have hsum_lt3 : degV E' C w + (S.filter (adj E' w)).card ≤ 2 := by
            have h1 := Finset.card_le_card hsub_u
            rw [Finset.card_union_of_disjoint hdisj_nbr, Finset.card_erase_of_mem hz_in] at h1
            have h2 : (nbrs H Finset.univ w).card = deg H w := degV_univ_eq_deg H w
            have h3 : deg H w ≤ 3 := (Finset.mem_filter.mp (hC_sub hwC)).2
            change (nbrs E' C w).card + (S.filter (adj E' w)).card ≤ 2
            omega
          have hcard_L : (Lcol w).card = 3 - ((S.filter (adj E' w)).image g).card := by
            dsimp [Lcol]; rw [Finset.card_sdiff, Finset.inter_univ]
            have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
            rw [h3]
          have himg : ((S.filter (adj E' w)).image g).card ≤ (S.filter (adj E' w)).card := Finset.card_image_le
          refine ⟨w, hKC ▸ hwC, ?_⟩
          have := degV_mono w (Finset.Subset.refl E') hK_sub
          omega
        ·
          have hrest : (C \ K).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro h
            exact hKC (Finset.Subset.antisymm hK_sub (Finset.sdiff_eq_empty_iff_subset.mp h))
          obtain ⟨w, hwK, z, hz, hzw_adjH⟩ := sub_conn_has_edge_out hC_conn hK_sub ⟨u, mem_compOf_self hu⟩ hrest
          have hz' := Finset.mem_sdiff.mp hz
          have hzw_nadj : ¬ adj E' w z := fun h => hz'.2 (compOf_closed hwK hz'.1 h)
          have hdisj_nbr : Disjoint (nbrs E' K w) (S.filter (adj E' w)) := by
            rw [Finset.disjoint_left]; intro t h1 h2
            exact Finset.disjoint_left.mp hSL_disj (Finset.mem_filter.mp h2).1 (hC_sub (hK_sub (Finset.mem_filter.mp h1).1))
          have hsub_u : nbrs E' K w ∪ S.filter (adj E' w) ⊆ (nbrs H Finset.univ w).erase z := by
            intro t ht
            have ht_adj : adj E' w t := by
              rcases Finset.mem_union.mp ht with h1 | h2
              · exact (Finset.mem_filter.mp h1).2
              · exact (Finset.mem_filter.mp h2).2
            exact Finset.mem_erase.mpr ⟨fun h => hzw_nadj (h ▸ ht_adj),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_mono Finset.sdiff_subset ht_adj⟩⟩
          have hz_in : z ∈ nbrs H Finset.univ w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw_adjH⟩
          have hsum_lt3 : degV E' K w + (S.filter (adj E' w)).card ≤ 2 := by
            have h1 := Finset.card_le_card hsub_u
            rw [Finset.card_union_of_disjoint hdisj_nbr, Finset.card_erase_of_mem hz_in] at h1
            have h2 : (nbrs H Finset.univ w).card = deg H w := degV_univ_eq_deg H w
            have h3 : deg H w ≤ 3 := (Finset.mem_filter.mp (hC_sub (hK_sub hwK))).2
            change (nbrs E' K w).card + (S.filter (adj E' w)).card ≤ 2
            omega
          have hcard_L : (Lcol w).card = 3 - ((S.filter (adj E' w)).image g).card := by
            dsimp [Lcol]; rw [Finset.card_sdiff, Finset.inter_univ]
            have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
            rw [h3]
          have himg : ((S.filter (adj E' w)).image g).card ≤ (S.filter (adj E' w)).card := Finset.card_image_le
          exact ⟨w, hwK, by omega⟩
      exact greedy_list_color E' K.card K Lcol rfl (compOf_isConn E' C u)
        (fun v hv => le_trans (degV_mono v (Finset.Subset.refl E') hK_sub) (hLcol_deg v (hK_sub hv)))
        hK_strict
    let pickK : Finset (Fin n) → (Fin n → Fin 3) := fun K =>
      if h : ∃ u ∈ C, K = compOf E' C u then
        Classical.choose (hK_col (Classical.choose h) (Classical.choose_spec h).1)
      else fun _ => 0
    have hpickK_spec : ∀ u ∈ C,
        (∀ v ∈ compOf E' C u, pickK (compOf E' C u) v ∈ Lcol v) ∧
        ∀ e ∈ E', e.val.1 ∈ compOf E' C u → e.val.2 ∈ compOf E' C u →
          pickK (compOf E' C u) e.val.1 ≠ pickK (compOf E' C u) e.val.2 := by
      intro u hu
      have hex : ∃ w ∈ C, compOf E' C u = compOf E' C w := ⟨u, hu, rfl⟩
      dsimp [pickK]; rw [dif_pos hex]
      have hsp := Classical.choose_spec (hK_col (Classical.choose hex) (Classical.choose_spec hex).1)
      have heq := (Classical.choose_spec hex).2
      exact ⟨fun v hv => hsp.1 v (heq ▸ hv), fun e he h1 h2 => hsp.2 e he (heq ▸ h1) (heq ▸ h2)⟩
    let f : Fin n → Fin 3 := fun v => if v ∈ S then g v else pickK (compOf E' C v) v
    refine ⟨f, fun v hv => if_pos hv, fun e heC heR => ?_⟩
    have heH := (Finset.mem_filter.mp heC).1
    have heE' : e ∈ E' := Finset.mem_sdiff.mpr ⟨heH, heR⟩
    rcases (Finset.mem_filter.mp heC).2 with h1C | h2C
    · have h1nS : e.val.1 ∉ S := fun h => Finset.disjoint_left.mp hSL_disj h (hC_sub h1C)
      rcases hSL_mem e.val.2 with h2S | h2L
      · dsimp [f]; rw [if_neg h1nS, if_pos h2S]
        have hf1 := (hpickK_spec e.val.1 h1C).1 e.val.1 (mem_compOf_self h1C)
        dsimp [Lcol] at hf1
        intro heq
        exact (Finset.mem_sdiff.mp hf1).2 (Finset.mem_image.mpr
          ⟨e.val.2, Finset.mem_filter.mpr ⟨h2S, ⟨e, heE', Or.inl ⟨rfl, rfl⟩⟩⟩, heq.symm⟩)
      · have h2C : e.val.2 ∈ C := (hcomp_closed C hC e heH).1 h1C h2L
        have h2nS : e.val.2 ∉ S := fun h => Finset.disjoint_left.mp hSL_disj h (hC_sub h2C)
        have hsame : compOf E' C e.val.2 = compOf E' C e.val.1 :=
          compOf_eq_of_mem (compOf_closed (mem_compOf_self h1C) h2C ⟨e, heE', Or.inl ⟨rfl, rfl⟩⟩)
        dsimp [f]; rw [if_neg h1nS, if_neg h2nS, hsame]
        exact (hpickK_spec e.val.1 h1C).2 e heE' (mem_compOf_self h1C)
          (compOf_closed (mem_compOf_self h1C) h2C ⟨e, heE', Or.inl ⟨rfl, rfl⟩⟩)
    · have h2nS : e.val.2 ∉ S := fun h => Finset.disjoint_left.mp hSL_disj h (hC_sub h2C)
      rcases hSL_mem e.val.1 with h1S | h1L
      · dsimp [f]; rw [if_pos h1S, if_neg h2nS]
        have hf2 := (hpickK_spec e.val.2 h2C).1 e.val.2 (mem_compOf_self h2C)
        dsimp [Lcol] at hf2
        intro heq
        exact (Finset.mem_sdiff.mp hf2).2 (Finset.mem_image.mpr
          ⟨e.val.1, Finset.mem_filter.mpr ⟨h1S, ⟨e, heE', Or.inr ⟨rfl, rfl⟩⟩⟩, heq⟩)
      · have h1C : e.val.1 ∈ C := (hcomp_closed C hC e heH).2 h2C h1L
        have h1nS : e.val.1 ∉ S := fun h => Finset.disjoint_left.mp hSL_disj h (hC_sub h1C)
        have hsame : compOf E' C e.val.2 = compOf E' C e.val.1 :=
          compOf_eq_of_mem (compOf_closed (mem_compOf_self h1C) h2C ⟨e, heE', Or.inl ⟨rfl, rfl⟩⟩)
        dsimp [f]; rw [if_neg h1nS, if_neg h2nS, hsame]
        exact (hpickK_spec e.val.1 h1C).2 e heE' (mem_compOf_self h1C)
          (compOf_closed (mem_compOf_self h1C) h2C ⟨e, heE', Or.inl ⟨rfl, rfl⟩⟩)

  have hisol_or_one_ext : ∀ C ∈ comps, (Eout C).card ≤ 1 →
      ¬ ((Eout C).card = 0 ∧ C.card = 4 ∧ (EC C).card = 6) → ∀ g, extC C g := by
    intro C hC hout hnotk4 g
    have hC_sub : C ⊆ L := by rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩; exact compOf_subset H L u
    have hC_conn : IsConn H C := by rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩; exact compOf_isConn H L u
    have hC_ne : C.Nonempty := by rcases Finset.mem_image.mp hC with ⟨u, hu, rfl⟩; exact ⟨u, mem_compOf_self hu⟩
    have hC_deg : ∀ v ∈ C, degV H C v ≤ 3 := fun v hv => by
      have h1 : degV H C v ≤ degV H Finset.univ v := degV_mono v (Finset.Subset.refl H) (Finset.subset_univ C)
      rw [degV_univ_eq_deg] at h1
      exact le_trans h1 (Finset.mem_filter.mp (hC_sub hv)).2
    have hnot_k4_brooks : ¬ (C.card = 4 ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → adj H u v) := by
      rintro ⟨hc4, hall⟩
      by_cases h0 : (Eout C).card = 0
      · apply hnotk4
        refine ⟨h0, hc4, ?_⟩

        have hEC_eq : (EC C).card = ((C ×ˢ C).filter (fun p => p.1 < p.2)).card := by
          apply Finset.card_bij (fun e _ => e.val)
          · intro e he
            have he' := Finset.mem_filter.mp he
            have h12 : e.val.1 ∈ C ∧ e.val.2 ∈ C := by
              rcases he'.2 with h1 | h2
              · rcases hSL_mem e.val.2 with h2S | h2L
                · exfalso
                  have hmem : e ∈ Eout C := Finset.mem_filter.mpr ⟨he'.1, Or.inl ⟨h1, h2S⟩⟩
                  have := Finset.card_pos.mpr ⟨e, hmem⟩; omega
                · exact ⟨h1, (hcomp_closed C hC e he'.1).1 h1 h2L⟩
              · rcases hSL_mem e.val.1 with h1S | h1L
                · exfalso
                  have hmem : e ∈ Eout C := Finset.mem_filter.mpr ⟨he'.1, Or.inr ⟨h2, h1S⟩⟩
                  have := Finset.card_pos.mpr ⟨e, hmem⟩; omega
                · exact ⟨(hcomp_closed C hC e he'.1).2 h2 h1L, h2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr h12, e.property⟩
          · intro e1 _ e2 _ h; exact Subtype.ext h
          · intro p hp
            have hp' := Finset.mem_filter.mp hp
            have h12 := Finset.mem_product.mp hp'.1
            obtain ⟨e, he, hdir⟩ := hall p.1 h12.1 p.2 h12.2 (ne_of_lt hp'.2)
            have heval : e.val = p := by
              rcases hdir with ⟨a1, a2⟩ | ⟨a1, a2⟩
              · exact Prod.ext a1 a2
              · exfalso; have := e.property; rw [a1, a2] at this; exact lt_asymm this hp'.2
            exact ⟨e, Finset.mem_filter.mpr ⟨he, Or.inl (heval.symm ▸ h12.1)⟩, heval⟩
        rw [hEC_eq]

        have hpair : 2 * ((C ×ˢ C).filter (fun p => p.1 < p.2)).card = C.card * (C.card - 1) := by
          let D1 := (C ×ˢ C).filter (fun p => p.1 < p.2)
          let D2 := (C ×ˢ C).filter (fun p => p.2 < p.1)
          let Diag := (C ×ˢ C).filter (fun p => p.1 = p.2)
          have h12 : D2.card = D1.card := by
            apply Finset.card_bij (fun p _ => (p.2, p.1))
            · intro p hp; simp only [D1, D2, Finset.mem_filter, Finset.mem_product] at hp ⊢
              exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
            · intro p1 _ p2 _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
            · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
              simp only [D1, D2, Finset.mem_filter, Finset.mem_product] at hp ⊢
              exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
          have hd12 : Disjoint D1 D2 := by
            rw [Finset.disjoint_left]; intro p h1 h2; simp only [D1, D2, Finset.mem_filter] at h1 h2
            exact lt_asymm h1.2 h2.2
          have hd123 : Disjoint (D1 ∪ D2) Diag := by
            rw [Finset.disjoint_left]; intro p h1 h2
            simp only [D1, D2, Diag, Finset.mem_union, Finset.mem_filter] at h1 h2
            rcases h1 with h1 | h1
            · exact ne_of_lt h1.2 h2.2
            · exact ne_of_gt h1.2 h2.2
          have hunion : D1 ∪ D2 ∪ Diag = C ×ˢ C := by
            ext ⟨a, b⟩; simp only [D1, D2, Diag, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
            constructor
            · rintro ((h | h) | h) <;> exact h.1
            · intro h; rcases lt_trichotomy a b with h1 | h2 | h3
              · exact Or.inl (Or.inl ⟨h, h1⟩)
              · exact Or.inr ⟨h, h2⟩
              · exact Or.inl (Or.inr ⟨h, h3⟩)
          have hdiag : Diag.card = C.card := by
            apply Finset.card_bij (fun p _ => p.1)
            · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
            · intro p1 h1 p2 h2 h; exact Prod.ext h ((Finset.mem_filter.mp h1).2.symm.trans (h.trans (Finset.mem_filter.mp h2).2))
            · intro a ha; exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
          have htot := congrArg Finset.card hunion
          rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
              h12, hdiag, Finset.card_product] at htot
          have hsub : C.card * (C.card - 1) + C.card = C.card * C.card := by
            cases hc : C.card with
            | zero => simp
            | succ k => simp [Nat.mul_succ, Nat.add_comm]
          change 2 * D1.card = C.card * (C.card - 1)
          omega
        rw [hc4] at hpair; omega
      ·

        obtain ⟨e0, he0⟩ := Finset.card_pos.mp (by omega : 0 < (Eout C).card)
        have he0' := Finset.mem_filter.mp he0
        have hex : ∃ v0 ∈ C, ∃ w0 ∈ S, adj H v0 w0 := by
          rcases he0'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨e0.val.1, h1, e0.val.2, h2, ⟨e0, he0'.1, Or.inl ⟨rfl, rfl⟩⟩⟩
          · exact ⟨e0.val.2, h1, e0.val.1, h2, ⟨e0, he0'.1, Or.inr ⟨rfl, rfl⟩⟩⟩
        obtain ⟨v0, hv0C, w0, hw0S, hadj0⟩ := hex
        have hv0_degC : degV H C v0 = 3 := by
          have hsub : nbrs H C v0 = C.erase v0 := by
            ext u; simp only [nbrs, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hu, h⟩; exact ⟨(adj_ne h).symm, hu⟩
            · rintro ⟨hne, hu⟩; exact ⟨hu, hall v0 hv0C u hu hne.symm⟩
          unfold degV; rw [hsub, Finset.card_erase_of_mem hv0C, hc4]
        have hw0_not_C : w0 ∉ C := fun h => Finset.disjoint_left.mp hSL_disj hw0S (hC_sub h)
        have h4 : 4 ≤ deg H v0 := by
          rw [← degV_univ_eq_deg]
          have hsub : insert w0 (nbrs H C v0) ⊆ nbrs H Finset.univ v0 :=
            Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj0⟩)
              (Finset.filter_subset_filter _ (Finset.subset_univ _))
          have hw0_not : w0 ∉ nbrs H C v0 := fun h => hw0_not_C (Finset.mem_filter.mp h).1
          have := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hw0_not] at this
          change (nbrs H C v0).card = 3 at hv0_degC
          unfold degV
          omega
        have := (Finset.mem_filter.mp (hC_sub hv0C)).2
        omega
    obtain ⟨f0, hf0⟩ := brooks3 H C hC_conn hC_ne hC_deg hnot_k4_brooks

    by_cases h0 : (Eout C).card = 0
    · refine ⟨fun v => if v ∈ S then g v else f0 v, fun v hv => if_pos hv, fun e he => ?_⟩
      have heH := (Finset.mem_filter.mp he).1
      rcases (Finset.mem_filter.mp he).2 with h1 | h2
      · rcases hSL_mem e.val.2 with h2S | h2L
        · exfalso
          have hmem : e ∈ Eout C := Finset.mem_filter.mpr ⟨heH, Or.inl ⟨h1, h2S⟩⟩
          have := Finset.card_pos.mpr ⟨e, hmem⟩; omega
        · have h2C := (hcomp_closed C hC e heH).1 h1 h2L
          dsimp only
          rw [if_neg (fun h => Finset.disjoint_left.mp hSL_disj h (hC_sub h1)),
              if_neg (fun h => Finset.disjoint_left.mp hSL_disj h (hC_sub h2C))]
          exact hf0 e heH h1 h2C
      · rcases hSL_mem e.val.1 with h1S | h1L
        · exfalso
          have hmem : e ∈ Eout C := Finset.mem_filter.mpr ⟨heH, Or.inr ⟨h2, h1S⟩⟩
          have := Finset.card_pos.mpr ⟨e, hmem⟩; omega
        · have h1C := (hcomp_closed C hC e heH).2 h2 h1L
          dsimp only
          rw [if_neg (fun h => Finset.disjoint_left.mp hSL_disj h (hC_sub h1C)),
              if_neg (fun h => Finset.disjoint_left.mp hSL_disj h (hC_sub h2))]
          exact hf0 e heH h1C h2
    · have h1 : (Eout C).card = 1 := by omega
      obtain ⟨e0, he0_eq⟩ := Finset.card_eq_one.mp h1
      have he0_mem : e0 ∈ Eout C := by rw [he0_eq]; exact Finset.mem_singleton_self e0
      have he0' := Finset.mem_filter.mp he0_mem
      have hex : ∃ v0 ∈ C, ∃ w0 ∈ S, (e0.val.1 = v0 ∧ e0.val.2 = w0) ∨ (e0.val.2 = v0 ∧ e0.val.1 = w0) := by
        rcases he0'.2 with ⟨a, b⟩ | ⟨a, b⟩
        · exact ⟨e0.val.1, a, e0.val.2, b, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨e0.val.2, a, e0.val.1, b, Or.inr ⟨rfl, rfl⟩⟩
      obtain ⟨v0, hv0C, w0, hw0S, hvw0⟩ := hex

      let δ : Fin 3 := g w0 + 1 - f0 v0
      let f : Fin n → Fin 3 := fun v => if v ∈ S then g v else f0 v + δ
      have hshift_ne : f0 v0 + δ ≠ g w0 := by
        dsimp [δ]
        generalize f0 v0 = x; generalize g w0 = y
        revert x y; decide
      refine ⟨f, fun v hv => if_pos hv, fun e he => ?_⟩
      have heH := (Finset.mem_filter.mp he).1
      rcases (Finset.mem_filter.mp he).2 with h1C | h2C
      · rcases hSL_mem e.val.2 with h2S | h2L
        · have he_out : e ∈ Eout C := Finset.mem_filter.mpr ⟨heH, Or.inl ⟨h1C, h2S⟩⟩
          rw [he0_eq, Finset.mem_singleton] at he_out; subst he_out
          have h1nS : e.val.1 ∉ S := fun h => Finset.disjoint_left.mp hSL_disj h (hC_sub h1C)
          dsimp [f]; rw [if_neg h1nS, if_pos h2S]
          rcases hvw0 with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · rw [a1, a2]; exact hshift_ne
          · exfalso; exact Finset.disjoint_left.mp hSL_disj (a2.symm ▸ hw0S) (hC_sub h1C)
        · have h2C := (hcomp_closed C hC e heH).1 h1C h2L
          dsimp [f]
          rw [if_neg (fun h => Finset.disjoint_left.mp hSL_disj h (hC_sub h1C)),
              if_neg (fun h => Finset.disjoint_left.mp hSL_disj h (hC_sub h2C))]
          intro h
          exact hf0 e heH h1C h2C (by
            revert h; generalize f0 e.val.1 = x; generalize f0 e.val.2 = y; generalize δ = d
            revert x y d; decide)
      · rcases hSL_mem e.val.1 with h1S | h1L
        · have he_out : e ∈ Eout C := Finset.mem_filter.mpr ⟨heH, Or.inr ⟨h2C, h1S⟩⟩
          rw [he0_eq, Finset.mem_singleton] at he_out; subst he_out
          have h2nS : e.val.2 ∉ S := fun h => Finset.disjoint_left.mp hSL_disj h (hC_sub h2C)
          dsimp [f]; rw [if_pos h1S, if_neg h2nS]
          rcases hvw0 with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · exfalso; exact Finset.disjoint_left.mp hSL_disj h1S (hC_sub (a1.symm ▸ hv0C))
          · rw [a1, a2]; exact hshift_ne.symm
        · have h1C := (hcomp_closed C hC e heH).2 h2C h1L
          dsimp [f]
          rw [if_neg (fun h => Finset.disjoint_left.mp hSL_disj h (hC_sub h1C)),
              if_neg (fun h => Finset.disjoint_left.mp hSL_disj h (hC_sub h2C))]
          intro h
          exact hf0 e heH h1C h2C (by
            revert h; generalize f0 e.val.1 = x; generalize f0 e.val.2 = y; generalize δ = d
            revert x y d; decide)

  let Fcomps := comps.filter (fun C => (Eout C).card = 0 ∧ C.card = 4 ∧ (EC C).card = 6)
  let Bcomps := comps.filter (fun C => 2 ≤ (Eout C).card ∧ ∃ g, ¬ extC C g)
  let F : Finset (Finset (Edge n)) := Fcomps.image EC
  let B_ss : Finset (Finset (Edge n)) := ESS.image (fun e => {e})
  let B_c : Finset (Finset (Edge n)) := Bcomps.image EC
  let B : Finset (Finset (Edge n)) := B_ss ∪ B_c
  let need : (Fin n → Fin 3) → Finset (Finset (Edge n)) := fun g =>
    (ESS.filter (fun e => g e.val.1 = g e.val.2)).image (fun e => {e}) ∪
    (Bcomps.filter (fun C => ¬ extC C g)).image EC

  have hEC_ne_FB : ∀ C ∈ Fcomps ∪ Bcomps, (EC C).Nonempty := by
    intro C hC
    rcases Finset.mem_union.mp hC with h1 | h2
    · have h6 := (Finset.mem_filter.mp h1).2.2.2
      exact Finset.card_pos.mp (by omega)
    · have h2e := (Finset.mem_filter.mp h2).2.1
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (Eout C).card)
      have he' := Finset.mem_filter.mp he
      exact ⟨e, Finset.mem_filter.mpr ⟨he'.1, by rcases he'.2 with ⟨a, _⟩ | ⟨a, _⟩; exact Or.inl a; exact Or.inr a⟩⟩
  have hFB_disj_comps : Disjoint Fcomps Bcomps := by
    rw [Finset.disjoint_left]; intro C h1 h2
    have a := (Finset.mem_filter.mp h1).2.1
    have b := (Finset.mem_filter.mp h2).2.1; omega
  have hEC_inj : Set.InjOn EC ((Fcomps ∪ Bcomps : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
    intro C1 h1 C2 h2 heq
    by_contra hne
    have hC1 : C1 ∈ comps := by
      rcases Finset.mem_union.mp h1 with ha | hb
      · exact (Finset.mem_filter.mp ha).1
      · exact (Finset.mem_filter.mp hb).1
    have hC2 : C2 ∈ comps := by
      rcases Finset.mem_union.mp h2 with ha | hb
      · exact (Finset.mem_filter.mp ha).1
      · exact (Finset.mem_filter.mp hb).1
    have hd := hEC_disj C1 hC1 C2 hC2 hne
    rw [heq] at hd
    obtain ⟨e, he⟩ := hEC_ne_FB C2 h2
    exact Finset.disjoint_left.mp hd he he
  refine ⟨F, B, need, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩

  · rw [Finset.disjoint_left]
    intro Q hQF hQB
    rcases Finset.mem_image.mp hQF with ⟨C1, hC1, rfl⟩
    rcases Finset.mem_union.mp hQB with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨e, he, heq⟩
      have h6 := (Finset.mem_filter.mp hC1).2.2.2
      rw [← heq] at h6; simp at h6
    · rcases Finset.mem_image.mp h2 with ⟨C2, hC2, heq⟩
      have heqc := hEC_inj (Finset.mem_union_right _ hC2) (Finset.mem_union_left _ hC1) heq
      subst heqc
      exact Finset.disjoint_left.mp hFB_disj_comps hC1 hC2

  · have hF_card : F.card = Fcomps.card :=
      Finset.card_image_of_injOn (hEC_inj.mono (by intro x hx; exact Finset.mem_union_left _ hx))
    rw [hF_card]
    have hsum : (Fcomps.biUnion id).card = ∑ C ∈ Fcomps, C.card := by
      apply Finset.card_biUnion
      intro C1 h1 C2 h2 hne
      exact hcomp_disj C1 (Finset.mem_filter.mp h1).1 C2 (Finset.mem_filter.mp h2).1 hne
    have h4 : ∑ C ∈ Fcomps, C.card = 4 * Fcomps.card := by
      rw [Finset.sum_const_nat (fun C hC => (Finset.mem_filter.mp hC).2.2.1), mul_comm]
    calc 4 * Fcomps.card = (Fcomps.biUnion id).card := by rw [hsum, h4]
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := Fintype.card_fin n

  · intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨C, hC, rfl⟩
    exact (Finset.mem_filter.mp hC).2.2.2

  · let incS : Finset (Edge n) → Finset (Edge n × Fin n) := fun Q =>
      (Q ×ˢ S).filter (fun ev => ev.1.val.1 = ev.2 ∨ ev.1.val.2 = ev.2)
    have hincS_ge2 : ∀ Q ∈ B, 2 ≤ (incS Q).card := by
      intro Q hQ
      rcases Finset.mem_union.mp hQ with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨e, he, rfl⟩
        have he' := (Finset.mem_filter.mp he).2
        have hsub : {(e, e.val.1), (e, e.val.2)} ⊆ incS {e} := by
          intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self e, he'.1⟩, Or.inl rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self e, he'.2⟩, Or.inr rfl⟩
        have hne : (e, e.val.1) ≠ (e, e.val.2) := fun h => ne_of_lt e.property (congrArg Prod.snd h)
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair hne] at this
      · rcases Finset.mem_image.mp h2 with ⟨C, hC, rfl⟩
        have hC_sub : C ⊆ L := by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨u, _, rfl⟩
          exact compOf_subset H L u
        have h2e : 2 ≤ (Eout C).card := (Finset.mem_filter.mp hC).2.1
        have hle : (Eout C).card ≤ (incS (EC C)).card := by
          have hinj : Set.InjOn (fun e : Edge n => (e, if e.val.1 ∈ S then e.val.1 else e.val.2)) (Eout C : Set (Edge n)) :=
            fun e1 _ e2 _ h => congrArg Prod.fst h
          calc (Eout C).card = ((Eout C).image (fun e => (e, if e.val.1 ∈ S then e.val.1 else e.val.2))).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (incS (EC C)).card := by
                apply Finset.card_le_card
                intro p hp
                rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
                have he' := Finset.mem_filter.mp he
                rcases he'.2 with ⟨h1C, h2S⟩ | ⟨h2C, h1S⟩
                · have h1nS : e.val.1 ∉ S := fun h => Finset.disjoint_left.mp hSL_disj h (hC_sub h1C)
                  rw [if_neg h1nS]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                    ⟨Finset.mem_filter.mpr ⟨he'.1, Or.inl h1C⟩, h2S⟩, Or.inr rfl⟩
                · rw [if_pos h1S]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                    ⟨Finset.mem_filter.mpr ⟨he'.1, Or.inr h2C⟩, h1S⟩, Or.inl rfl⟩
        omega
    have hB_disj : ∀ Q1 ∈ B, ∀ Q2 ∈ B, Q1 ≠ Q2 → Disjoint Q1 Q2 := by
      intro Q1 h1 Q2 h2 hne
      rcases Finset.mem_union.mp h1 with a1 | b1 <;> rcases Finset.mem_union.mp h2 with a2 | b2
      · rcases Finset.mem_image.mp a1 with ⟨e1, _, rfl⟩
        rcases Finset.mem_image.mp a2 with ⟨e2, _, rfl⟩
        rw [Finset.disjoint_singleton]; intro h; exact hne (by rw [h])
      · rcases Finset.mem_image.mp a1 with ⟨e1, he1, rfl⟩
        rcases Finset.mem_image.mp b2 with ⟨C2, hC2, rfl⟩
        rw [Finset.disjoint_singleton_left]
        exact fun h => Finset.disjoint_left.mp (hEC_disj_ESS C2 (Finset.mem_filter.mp hC2).1) h he1
      · rcases Finset.mem_image.mp b1 with ⟨C1, hC1, rfl⟩
        rcases Finset.mem_image.mp a2 with ⟨e2, he2, rfl⟩
        rw [Finset.disjoint_singleton_right]
        exact fun h => Finset.disjoint_left.mp (hEC_disj_ESS C1 (Finset.mem_filter.mp hC1).1) h he2
      · rcases Finset.mem_image.mp b1 with ⟨C1, hC1, rfl⟩
        rcases Finset.mem_image.mp b2 with ⟨C2, hC2, rfl⟩
        exact hEC_disj C1 (Finset.mem_filter.mp hC1).1 C2 (Finset.mem_filter.mp hC2).1 (fun h => hne (by rw [h]))
    have hinc_disj : Set.PairwiseDisjoint (B : Set (Finset (Edge n))) incS := by
      intro Q1 h1 Q2 h2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      exact Finset.disjoint_left.mp (hB_disj Q1 h1 Q2 h2 hne)
        (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
        (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1
    have hB_sub_H : ∀ Q ∈ B, Q ⊆ H := by
      intro Q hQ
      rcases Finset.mem_union.mp hQ with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨e, he, rfl⟩
        exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp he).1
      · rcases Finset.mem_image.mp h2 with ⟨C, _, rfl⟩
        exact Finset.filter_subset _ _
    have h2B_le : 2 * B.card ≤ (incS H).card := by
      calc 2 * B.card = ∑ _Q ∈ B, 2 := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_comm]
        _ ≤ ∑ Q ∈ B, (incS Q).card := Finset.sum_le_sum hincS_ge2
        _ = (B.biUnion incS).card := (Finset.card_biUnion hinc_disj).symm
        _ ≤ (incS H).card := by
            apply Finset.card_le_card
            intro p hp
            rcases Finset.mem_biUnion.mp hp with ⟨Q, hQ, hpQ⟩
            have hp' := Finset.mem_filter.mp hpQ
            have hp1 := Finset.mem_product.mp hp'.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hB_sub_H Q hQ hp1.1, hp1.2⟩, hp'.2⟩
    have hincH_eq : (incS H).card = ∑ v ∈ S, deg H v := by
      have hbi : incS H = S.biUnion (fun v => (H.filter (fun e => e.val.1 = v ∨ e.val.2 = v)).image (fun e => (e, v))) := by
        ext ⟨e, v⟩
        simp only [incS, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨he, hv⟩, h⟩; exact ⟨v, hv, e, ⟨he, h⟩, rfl, rfl⟩
        · rintro ⟨v', hv', e', ⟨he', h⟩, rfl, rfl⟩; exact ⟨⟨he', hv'⟩, h⟩
      rw [hbi, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro v _
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
        rfl
      · intro v1 _ v2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (congrArg Prod.snd heq).symm
    have hsum_le_4p : ∑ v ∈ S, deg H v ≤ 4 * p := by
      have h1 : ∑ v ∈ S, deg H v ≤ ∑ v ∈ S, 4 * (deg H v - 3) := by
        apply Finset.sum_le_sum; intro v hv
        have : 3 < deg H v := (Finset.mem_filter.mp hv).2; omega
      have h2 : ∑ v ∈ S, (deg H v - 3) = p := by
        dsimp [p]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => 3 < deg H v)]
        have hzero : ∑ v ∈ Finset.univ.filter (fun v => ¬ 3 < deg H v), (deg H v - 3) = 0 :=
          Finset.sum_eq_zero (fun v hv => by have := (Finset.mem_filter.mp hv).2; omega)
        rw [hzero, add_zero]
      rw [← Finset.mul_sum, h2] at h1
      exact h1
    omega

  · intro Q hQ
    rcases Finset.mem_union.mp hQ with hF | hB
    · rcases Finset.mem_image.mp hF with ⟨C, hC, rfl⟩
      exact ⟨hEC_ne_FB C (Finset.mem_union_left _ hC), Finset.filter_subset _ _⟩
    · rcases Finset.mem_union.mp hB with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨e, he, rfl⟩
        exact ⟨Finset.singleton_nonempty e, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp he).1⟩
      · rcases Finset.mem_image.mp h2 with ⟨C, hC, rfl⟩
        exact ⟨hEC_ne_FB C (Finset.mem_union_right _ hC), Finset.filter_subset _ _⟩

  · intro Q hQ U hU hne
    have hmem_case : ∀ X ∈ F ∪ B, (∃ e ∈ ESS, X = {e}) ∨ (∃ C ∈ comps, X = EC C) := by
      intro X hX
      rcases Finset.mem_union.mp hX with hF | hB
      · rcases Finset.mem_image.mp hF with ⟨C, hC, rfl⟩
        exact Or.inr ⟨C, (Finset.mem_filter.mp hC).1, rfl⟩
      · rcases Finset.mem_union.mp hB with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨e, he, rfl⟩; exact Or.inl ⟨e, he, rfl⟩
        · rcases Finset.mem_image.mp h2 with ⟨C, hC, rfl⟩
          exact Or.inr ⟨C, (Finset.mem_filter.mp hC).1, rfl⟩
    rcases hmem_case Q hQ with ⟨e1, he1, rfl⟩ | ⟨C1, hC1, rfl⟩ <;>
    rcases hmem_case U hU with ⟨e2, he2, rfl⟩ | ⟨C2, hC2, rfl⟩
    · rw [Finset.disjoint_singleton]; intro h; exact hne (by rw [h])
    · rw [Finset.disjoint_singleton_left]
      exact fun h => Finset.disjoint_left.mp (hEC_disj_ESS C2 hC2) h he1
    · rw [Finset.disjoint_singleton_right]
      exact fun h => Finset.disjoint_left.mp (hEC_disj_ESS C1 hC1) h he2
    · exact hEC_disj C1 hC1 C2 hC2 (fun h => hne (by rw [h]))

  · intro g Q hQ
    rcases Finset.mem_union.mp hQ with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨e, he, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, (Finset.mem_filter.mp he).1, rfl⟩)
    · rcases Finset.mem_image.mp h2 with ⟨C, hC, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨C, (Finset.mem_filter.mp hC).1, rfl⟩)

  · intro g h hgh
    have hS_eq : ∀ v ∈ S, g v = h v := fun v hv => hgh v (Finset.mem_filter.mp hv).2
    have hext_iff : ∀ C, extC C g ↔ extC C h := fun C =>
      ⟨fun ⟨f, h1, h2⟩ => ⟨f, fun v hv => (h1 v hv).trans (hS_eq v hv), h2⟩,
       fun ⟨f, h1, h2⟩ => ⟨f, fun v hv => (h1 v hv).trans (hS_eq v hv).symm, h2⟩⟩
    dsimp only [need]
    congr 1
    · congr 1; ext e; simp only [Finset.mem_filter]
      exact ⟨fun ⟨he, h1⟩ => ⟨he, by rw [← hS_eq _ (Finset.mem_filter.mp he).2.1, ← hS_eq _ (Finset.mem_filter.mp he).2.2]; exact h1⟩,
             fun ⟨he, h1⟩ => ⟨he, by rw [hS_eq _ (Finset.mem_filter.mp he).2.1, hS_eq _ (Finset.mem_filter.mp he).2.2]; exact h1⟩⟩
    · congr 1; ext C; simp only [Finset.mem_filter, hext_iff]

  · intro R hRH g
    constructor
    · rintro ⟨f, hfS, hfE⟩ Q hQ hdisj
      rcases Finset.mem_union.mp hQ with hF | hN
      · rcases Finset.mem_image.mp hF with ⟨C, hC, rfl⟩
        have hC' := Finset.mem_filter.mp hC
        have ⟨h0, hc4, h6⟩ := hC'.2

        have hnotinj : ¬ Set.InjOn f (C : Set (Fin n)) := by
          intro hinj
          have := Finset.card_le_card (Finset.subset_univ (C.image f))
          rw [Finset.card_image_of_injOn hinj, hc4] at this
          have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
          omega
        rw [Set.InjOn] at hnotinj; push Not at hnotinj
        obtain ⟨u, hu, v, hv, hfuv, huv⟩ := hnotinj

        have hEC_all : ∀ a ∈ C, ∀ b ∈ C, a < b → ∃ e ∈ EC C, e.val = (a, b) := by

          let pairs := (C ×ˢ C).filter (fun p => p.1 < p.2)
          have hsub_map : (EC C).image Subtype.val ⊆ pairs := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
            have he' := Finset.mem_filter.mp he
            have h12 : e.val.1 ∈ C ∧ e.val.2 ∈ C := by
              rcases he'.2 with h1 | h2
              · rcases hSL_mem e.val.2 with h2S | h2L
                · exfalso
                  have hmem : e ∈ Eout C := Finset.mem_filter.mpr ⟨he'.1, Or.inl ⟨h1, h2S⟩⟩
                  have := Finset.card_pos.mpr ⟨e, hmem⟩; omega
                · exact ⟨h1, (hcomp_closed C hC'.1 e he'.1).1 h1 h2L⟩
              · rcases hSL_mem e.val.1 with h1S | h1L
                · exfalso
                  have hmem : e ∈ Eout C := Finset.mem_filter.mpr ⟨he'.1, Or.inr ⟨h2, h1S⟩⟩
                  have := Finset.card_pos.mpr ⟨e, hmem⟩; omega
                · exact ⟨(hcomp_closed C hC'.1 e he'.1).2 h2 h1L, h2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr h12, e.property⟩
          have hpairs_card : pairs.card = 6 := by
            have hD2 : ((C ×ˢ C).filter (fun p => p.2 < p.1)).card = pairs.card := by
              apply Finset.card_bij (fun p _ => (p.2, p.1))
              · intro p hp; simp only [pairs, Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
              · intro p1 _ p2 _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
              · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
                simp only [pairs, Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
            let D2 := (C ×ˢ C).filter (fun p => p.2 < p.1)
            let Diag := (C ×ˢ C).filter (fun p => p.1 = p.2)
            have hd1 : Disjoint pairs D2 := by
              rw [Finset.disjoint_left]; intro p h1 h2; exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
            have hd2 : Disjoint (pairs ∪ D2) Diag := by
              rw [Finset.disjoint_left]; intro p h1 h2
              rcases Finset.mem_union.mp h1 with ha | hb
              · exact ne_of_lt (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp h2).2
              · exact ne_of_gt (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp h2).2
            have hun : pairs ∪ D2 ∪ Diag = C ×ˢ C := by
              ext ⟨a, b⟩; simp only [pairs, D2, Diag, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
              constructor
              · rintro ((h | h) | h) <;> exact h.1
              · intro h; rcases lt_trichotomy a b with h1 | h2 | h3
                · exact Or.inl (Or.inl ⟨h, h1⟩)
                · exact Or.inr ⟨h, h2⟩
                · exact Or.inl (Or.inr ⟨h, h3⟩)
            have hdg : Diag.card = 4 := by
              rw [← hc4]; apply Finset.card_bij (fun p _ => p.1)
              · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
              · intro p1 h1 p2 h2 h; exact Prod.ext h ((Finset.mem_filter.mp h1).2.symm.trans (h.trans (Finset.mem_filter.mp h2).2))
              · intro a ha; exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
            have htot := congrArg Finset.card hun
            rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hD2, hdg, Finset.card_product, hc4] at htot
            omega
          have heq_img : (EC C).image Subtype.val = pairs :=
            Finset.eq_of_subset_of_card_le hsub_map
              (by rw [Finset.card_image_of_injective _ Subtype.val_injective, h6, hpairs_card])
          intro a ha b hb hab
          have hmem : (a, b) ∈ (EC C).image Subtype.val := by
            rw [heq_img]; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
          exact Finset.mem_image.mp hmem
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · obtain ⟨e, heEC, hev⟩ := hEC_all u hu v hv hlt
          have heR : e ∉ R := Finset.disjoint_left.mp hdisj heEC
          have := hfE e (Finset.mem_filter.mp heEC).1 heR
          rw [show e.val.1 = u from congrArg Prod.fst hev, show e.val.2 = v from congrArg Prod.snd hev] at this
          exact this hfuv
        · obtain ⟨e, heEC, hev⟩ := hEC_all v hv u hu hgt
          have heR : e ∉ R := Finset.disjoint_left.mp hdisj heEC
          have := hfE e (Finset.mem_filter.mp heEC).1 heR
          rw [show e.val.1 = v from congrArg Prod.fst hev, show e.val.2 = u from congrArg Prod.snd hev] at this
          exact this hfuv.symm
      · rcases Finset.mem_union.mp hN with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨e, he, rfl⟩
          have he' := Finset.mem_filter.mp he
          have heSS := Finset.mem_filter.mp he'.1
          have heR : e ∉ R := Finset.disjoint_singleton_left.mp hdisj
          have h1S := hfS e.val.1 (Finset.mem_filter.mp heSS.2.1).2
          have h2S := hfS e.val.2 (Finset.mem_filter.mp heSS.2.2).2
          exact hfE e heSS.1 heR (by rw [h1S, h2S]; exact he'.2)
        · rcases Finset.mem_image.mp h2 with ⟨C, hC, rfl⟩
          have hnot := (Finset.mem_filter.mp hC).2
          apply hnot
          exact ⟨f, fun v hv => hfS v (Finset.mem_filter.mp hv).2,
            fun e heEC => hfE e (Finset.mem_filter.mp heEC).1 (Finset.disjoint_left.mp hdisj heEC)⟩
    ·
      intro hhit
      have hcomp_ok : ∀ C ∈ comps, ∃ f : Fin n → Fin 3,
          (∀ v ∈ S, f v = g v) ∧ ∀ e ∈ EC C, e ∉ R → f e.val.1 ≠ f e.val.2 := by
        intro C hC
        by_cases hdisj : Disjoint (EC C) R
        · by_cases hout : (Eout C).card ≤ 1
          · have hnotk4 : ¬ ((Eout C).card = 0 ∧ C.card = 4 ∧ (EC C).card = 6) := by
              intro hk4
              have hF : EC C ∈ F := Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hk4⟩, rfl⟩
              exact hhit (EC C) (Finset.mem_union_left _ hF) hdisj
            obtain ⟨f, h1, h2⟩ := hisol_or_one_ext C hC hout hnotk4 g
            exact ⟨f, h1, fun e he _ => h2 e he⟩
          · have hge2 : 2 ≤ (Eout C).card := by omega
            have hext : extC C g := by
              by_contra hnot
              have hBc : C ∈ Bcomps := Finset.mem_filter.mpr ⟨hC, hge2, g, hnot⟩
              have hN : EC C ∈ need g := Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hBc, hnot⟩, rfl⟩)
              exact hhit (EC C) (Finset.mem_union_right _ hN) hdisj
            obtain ⟨f, h1, h2⟩ := hext
            exact ⟨f, h1, fun e he _ => h2 e he⟩
        · exact hrelease_ext C hC R hRH g hdisj
      let pickC : Finset (Fin n) → (Fin n → Fin 3) := fun C =>
        if h : C ∈ comps then Classical.choose (hcomp_ok C h) else g
      have hpickC : ∀ C ∈ comps, (∀ v ∈ S, pickC C v = g v) ∧
          ∀ e ∈ EC C, e ∉ R → pickC C e.val.1 ≠ pickC C e.val.2 := by
        intro C hC; dsimp [pickC]; rw [dif_pos hC]; exact Classical.choose_spec (hcomp_ok C hC)
      let f : Fin n → Fin 3 := fun v => if v ∈ S then g v else pickC (compOf H L v) v
      refine ⟨f, fun v hv => if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩), fun e heH heR => ?_⟩
      rcases hSL_mem e.val.1 with h1S | h1L
      · rcases hSL_mem e.val.2 with h2S | h2L
        · dsimp [f]; rw [if_pos h1S, if_pos h2S]
          intro heq
          have heSS : e ∈ ESS := Finset.mem_filter.mpr ⟨heH, h1S, h2S⟩
          have hN : {e} ∈ need g := Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heSS, heq⟩, rfl⟩)
          exact hhit {e} (Finset.mem_union_right _ hN) (Finset.disjoint_singleton_left.mpr heR)
        · let C := compOf H L e.val.2
          have hC : C ∈ comps := Finset.mem_image.mpr ⟨e.val.2, h2L, rfl⟩
          have h2nS : e.val.2 ∉ S := fun h => Finset.disjoint_left.mp hSL_disj h h2L
          dsimp [f]; rw [if_pos h1S, if_neg h2nS]
          have ⟨hS, hE⟩ := hpickC C hC
          rw [← hS e.val.1 h1S]
          exact hE e (Finset.mem_filter.mpr ⟨heH, Or.inr (mem_compOf_self h2L)⟩) heR
      · let C := compOf H L e.val.1
        have hC : C ∈ comps := Finset.mem_image.mpr ⟨e.val.1, h1L, rfl⟩
        have h1nS : e.val.1 ∉ S := fun h => Finset.disjoint_left.mp hSL_disj h h1L
        rcases hSL_mem e.val.2 with h2S | h2L
        · dsimp [f]; rw [if_neg h1nS, if_pos h2S]
          have ⟨hS, hE⟩ := hpickC C hC
          rw [← hS e.val.2 h2S]
          exact hE e (Finset.mem_filter.mpr ⟨heH, Or.inl (mem_compOf_self h1L)⟩) heR
        · have h2nS : e.val.2 ∉ S := fun h => Finset.disjoint_left.mp hSL_disj h h2L
          have hsame : compOf H L e.val.2 = C :=
            compOf_eq_of_mem (compOf_closed (mem_compOf_self h1L) h2L ⟨e, heH, Or.inl ⟨rfl, rfl⟩⟩)
          dsimp [f]; rw [if_neg h1nS, if_neg h2nS, hsame]
          exact (hpickC C hC).2 e (Finset.mem_filter.mpr ⟨heH, Or.inl (mem_compOf_self h1L)⟩) heR

theorem part2 (p : ℕ) (hp : 5 ≤ p) :
    ∃ H : Finset (Edge p), (∀ v, deg H v = 4) ∧
      ∀ B : Finset (Finset (Edge p)),
        (∀ R ⊆ H, ∀ R' ⊆ H, (∀ Q ∈ B, Disjoint Q R ↔ Disjoint Q R') →
          ∀ g, fit H R g ↔ fit H R' g) → 2 * p ≤ B.card := by
  have mod_add_eq : ∀ (a k : ℕ), a < p → k < p →
      (a + k) % p = if a + k < p then a + k else a + k - p := by
    intro a k ha hk
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have mod_sub_eq : ∀ (a k : ℕ), a < p → k < p →
      (a + p - k) % p = if k ≤ a then a - k else a + p - k := by
    intro a k ha hk
    split_ifs with h
    · have : a + p - k = (a - k) + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  let isCirc (a b : Fin p) : Prop :=
    (a.val + 1) % p = b.val ∨ (a.val + 2) % p = b.val ∨
    (b.val + 1) % p = a.val ∨ (b.val + 2) % p = a.val
  let H : Finset (Edge p) := Finset.univ.filter (fun e => isCirc e.val.1 e.val.2)
  have hdeg4 : ∀ v : Fin p, deg H v = 4 := by
    intro v
    rw [← degV_univ_eq_deg]
    let n1 : Fin p := ⟨(v.val + 1) % p, Nat.mod_lt _ (by omega)⟩
    let n2 : Fin p := ⟨(v.val + 2) % p, Nat.mod_lt _ (by omega)⟩
    let n3 : Fin p := ⟨(v.val + p - 1) % p, Nat.mod_lt _ (by omega)⟩
    let n4 : Fin p := ⟨(v.val + p - 2) % p, Nat.mod_lt _ (by omega)⟩
    have hnbrs : nbrs H Finset.univ v = {n1, n2, n3, n4} := by
      ext u
      simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · have hc := (Finset.mem_filter.mp he).2
          rw [h1, h2] at hc
          rcases hc with h | h | h | h
          · left; exact Fin.ext h.symm
          · right; left; exact Fin.ext h.symm
          · right; right; left; apply Fin.ext; dsimp [n3]
            rw [mod_add_eq u.val 1 u.isLt (by omega)] at h
            rw [mod_sub_eq v.val 1 v.isLt (by omega)]
            split_ifs at h ⊢ <;> omega
          · right; right; right; apply Fin.ext; dsimp [n4]
            rw [mod_add_eq u.val 2 u.isLt (by omega)] at h
            rw [mod_sub_eq v.val 2 v.isLt (by omega)]
            split_ifs at h ⊢ <;> omega
        · have hc := (Finset.mem_filter.mp he).2
          rw [h1, h2] at hc
          rcases hc with h | h | h | h
          · right; right; left; apply Fin.ext; dsimp [n3]
            rw [mod_add_eq u.val 1 u.isLt (by omega)] at h
            rw [mod_sub_eq v.val 1 v.isLt (by omega)]
            split_ifs at h ⊢ <;> omega
          · right; right; right; apply Fin.ext; dsimp [n4]
            rw [mod_add_eq u.val 2 u.isLt (by omega)] at h
            rw [mod_sub_eq v.val 2 v.isLt (by omega)]
            split_ifs at h ⊢ <;> omega
          · left; exact Fin.ext h.symm
          · right; left; exact Fin.ext h.symm
      · intro hmem
        have hcirc_uv : isCirc v u := by
          rcases hmem with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · refine Or.inr (Or.inr (Or.inl ?_))
            dsimp [n3]
            rw [mod_add_eq _ 1 (Nat.mod_lt _ (by omega)) (by omega), mod_sub_eq v.val 1 v.isLt (by omega)]
            split_ifs <;> omega
          · refine Or.inr (Or.inr (Or.inr ?_))
            dsimp [n4]
            rw [mod_add_eq _ 2 (Nat.mod_lt _ (by omega)) (by omega), mod_sub_eq v.val 2 v.isLt (by omega)]
            split_ifs <;> omega
        have hne : v ≠ u := by
          intro heq; subst heq
          rcases hmem with h | h | h | h
          · have h' := congrArg Fin.val h; dsimp [n1] at h'
            rw [mod_add_eq v.val 1 v.isLt (by omega)] at h'; split_ifs at h' <;> omega
          · have h' := congrArg Fin.val h; dsimp [n2] at h'
            rw [mod_add_eq v.val 2 v.isLt (by omega)] at h'; split_ifs at h' <;> omega
          · have h' := congrArg Fin.val h; dsimp [n3] at h'
            rw [mod_sub_eq v.val 1 v.isLt (by omega)] at h'; split_ifs at h' <;> omega
          · have h' := congrArg Fin.val h; dsimp [n4] at h'
            rw [mod_sub_eq v.val 2 v.isLt (by omega)] at h'; split_ifs at h' <;> omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨⟨(v, u), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcirc_uv⟩, Or.inl ⟨rfl, rfl⟩⟩
        · have hcirc_vu : isCirc u v := by
            rcases hcirc_uv with h | h | h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          exact ⟨⟨(u, v), hgt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcirc_vu⟩, Or.inr ⟨rfl, rfl⟩⟩
    unfold degV; rw [hnbrs]
    have h12 : n1 ≠ n2 := by
      intro h; have h' := congrArg Fin.val h; dsimp [n1, n2] at h'
      rw [mod_add_eq v.val 1 v.isLt (by omega), mod_add_eq v.val 2 v.isLt (by omega)] at h'
      split_ifs at h' <;> omega
    have h13 : n1 ≠ n3 := by
      intro h; have h' := congrArg Fin.val h; dsimp [n1, n3] at h'
      rw [mod_add_eq v.val 1 v.isLt (by omega), mod_sub_eq v.val 1 v.isLt (by omega)] at h'
      split_ifs at h' <;> omega
    have h14 : n1 ≠ n4 := by
      intro h; have h' := congrArg Fin.val h; dsimp [n1, n4] at h'
      rw [mod_add_eq v.val 1 v.isLt (by omega), mod_sub_eq v.val 2 v.isLt (by omega)] at h'
      split_ifs at h' <;> omega
    have h23 : n2 ≠ n3 := by
      intro h; have h' := congrArg Fin.val h; dsimp [n2, n3] at h'
      rw [mod_add_eq v.val 2 v.isLt (by omega), mod_sub_eq v.val 1 v.isLt (by omega)] at h'
      split_ifs at h' <;> omega
    have h24 : n2 ≠ n4 := by
      intro h; have h' := congrArg Fin.val h; dsimp [n2, n4] at h'
      rw [mod_add_eq v.val 2 v.isLt (by omega), mod_sub_eq v.val 2 v.isLt (by omega)] at h'
      split_ifs at h' <;> omega
    have h34 : n3 ≠ n4 := by
      intro h; have h' := congrArg Fin.val h; dsimp [n3, n4] at h'
      rw [mod_sub_eq v.val 1 v.isLt (by omega), mod_sub_eq v.val 2 v.isLt (by omega)] at h'
      split_ifs at h' <;> omega
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_pair h34]
  have hH_card : H.card = 2 * p := by
    have hsum : ∑ v : Fin p, deg H v = 2 * H.card := by
      let inc := (H ×ˢ (Finset.univ : Finset (Fin p))).filter (fun ev => ev.1.val.1 = ev.2 ∨ ev.1.val.2 = ev.2)
      have h1 : inc.card = ∑ v : Fin p, deg H v := by
        have hbi : inc = Finset.univ.biUnion (fun v : Fin p => (H.filter (fun e => e.val.1 = v ∨ e.val.2 = v)).image (fun e => (e, v))) := by
          ext ⟨e, v⟩; simp only [inc, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            and_true, Finset.mem_biUnion, true_and, Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨he, h⟩ => ⟨v, e, ⟨he, h⟩, rfl, rfl⟩, fun ⟨v', e', ⟨he', h⟩, he1, he2⟩ => by subst he1; subst he2; exact ⟨he', h⟩⟩
        rw [hbi, Finset.card_biUnion]
        · apply Finset.sum_congr rfl; intro v _
          rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]; rfl
        · intro v1 _ v2 _ hne
          rw [Function.onFun, Finset.disjoint_left]; intro q h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
          exact hne (congrArg Prod.snd heq).symm
      have h2 : inc.card = 2 * H.card := by
        have hbi : inc = H.biUnion (fun e => {(e, e.val.1), (e, e.val.2)}) := by
          ext ⟨e, v⟩; simp only [inc, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            and_true, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨he, h1 | h2⟩
            · exact ⟨e, he, Or.inl ⟨rfl, h1.symm⟩⟩
            · exact ⟨e, he, Or.inr ⟨rfl, h2.symm⟩⟩
          · rintro ⟨e', he', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact ⟨he', Or.inl rfl⟩
            · exact ⟨he', Or.inr rfl⟩
        rw [hbi, Finset.card_biUnion]
        · have : ∀ e ∈ H, ({(e, e.val.1), (e, e.val.2)} : Finset (Edge p × Fin p)).card = 2 := fun e _ =>
            Finset.card_pair (fun h => ne_of_lt e.property (congrArg Prod.snd h))
          rw [Finset.sum_const_nat this, mul_comm]
        · intro e1 _ e2 _ hne
          rw [Function.onFun, Finset.disjoint_left]; intro q h1 h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact hne (congrArg Prod.fst h)
      omega
    have h4 : ∑ v : Fin p, deg H v = 4 * p := by
      rw [Finset.sum_const_nat (fun v _ => hdeg4 v), Finset.card_univ, Fintype.card_fin, mul_comm]
    omega
  refine ⟨H, hdeg4, fun B hB => ?_⟩
  have hexQ : ∀ e ∈ H, ∃ Q ∈ B, Q ∩ H = {e} := by
    intro e he
    let R := H.erase e
    have hfit_H : fit H H (fun _ => 0) := ⟨fun _ => 0, fun _ _ => rfl, fun _ heH h => absurd heH h⟩
    have hnfit_R : ¬ fit H R (fun _ => 0) := by
      rintro ⟨f, hf, hE⟩
      have h1 : f e.val.1 = 0 := hf e.val.1 (by rw [hdeg4]; decide)
      have h2 : f e.val.2 = 0 := hf e.val.2 (by rw [hdeg4]; decide)
      exact hE e he (Finset.notMem_erase e H) (h1.trans h2.symm)
    have hdiff : ¬ (∀ Q ∈ B, Disjoint Q R ↔ Disjoint Q H) := by
      intro hall
      exact hnfit_R ((hB R (Finset.erase_subset e H) H (Finset.Subset.refl H) hall (fun _ => 0)).mpr hfit_H)
    push Not at hdiff
    obtain ⟨Q, hQB, hiff⟩ := hdiff
    have hdisj_R : Disjoint Q R ∧ ¬ Disjoint Q H := by
      rcases hiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exact absurd (Finset.disjoint_of_subset_right (Finset.erase_subset e H) h2) h1
    refine ⟨Q, hQB, ?_⟩
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hxQ, hxH⟩
      by_contra hne
      exact Finset.disjoint_left.mp hdisj_R.1 hxQ (Finset.mem_erase.mpr ⟨hne, hxH⟩)
    · intro hxe
      rw [hxe]
      refine ⟨?_, he⟩
      rw [Finset.not_disjoint_iff] at hdisj_R
      obtain ⟨y, hyQ, hyH⟩ := hdisj_R.2
      have hye : y = e := by
        by_contra hne
        exact Finset.disjoint_left.mp hdisj_R.1 hyQ (Finset.mem_erase.mpr ⟨hne, hyH⟩)
      rwa [← hye]
  let φ : Edge p → Finset (Edge p) := fun e =>
    if h : e ∈ H then Classical.choose (hexQ e h) else ∅
  have hφ_mem : ∀ e ∈ H, φ e ∈ B ∧ φ e ∩ H = {e} := by
    intro e he; dsimp [φ]; rw [dif_pos he]; exact Classical.choose_spec (hexQ e he)
  have hφ_inj : Set.InjOn φ (H : Set (Edge p)) := by
    intro e1 h1 e2 h2 heq
    have h1' := (hφ_mem e1 h1).2
    have h2' := (hφ_mem e2 h2).2
    rw [heq] at h1'
    exact Finset.singleton_injective (h1'.symm.trans h2')
  calc 2 * p = H.card := hH_card.symm
    _ = (H.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
    _ ≤ B.card := Finset.card_le_card (fun Q hQ => by
        rcases Finset.mem_image.mp hQ with ⟨e, he, rfl⟩; exact (hφ_mem e he).1)

end PEqualNP.Outside.L_lib_3012

theorem PEqualNP.Outside.L_lib_3012 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let Edge := fun n : Nat => {ij : Fin n × Fin n // ij.1 < ij.2}
  let deg := fun {n : Nat} (H : Finset (Edge n)) (v : Fin n) =>
    (H.filter (fun e => e.val.1 = v ∨ e.val.2 = v)).card
  let fit := fun {n : Nat} (H R : Finset (Edge n)) (g : Fin n → Fin 3) =>
    ∃ f : Fin n → Fin 3, (∀ v, 3 < deg H v → f v = g v) ∧
      ∀ e ∈ H, e ∉ R → f e.val.1 ≠ f e.val.2
  (∀ (n : Nat) (H : Finset (Edge n)),
    let p := ∑ v : Fin n, (deg H v - 3)
    ∃ (F B : Finset (Finset (Edge n))) (need : (Fin n → Fin 3) → Finset (Finset (Edge n))),
      Disjoint F B ∧ 4*F.card ≤ n ∧ (∀ Q ∈ F, Q.card = 6) ∧ B.card ≤ 2*p ∧
      (∀ Q ∈ F ∪ B, Q.Nonempty ∧ Q ⊆ H) ∧
      (∀ Q ∈ F ∪ B, ∀ U ∈ F ∪ B, Q ≠ U → Disjoint Q U) ∧
      (∀ g, need g ⊆ B) ∧
      (∀ g h, (∀ v, 3 < deg H v → g v = h v) → need g = need h) ∧
      ∀ R ⊆ H, ∀ g, fit H R g ↔ ∀ Q ∈ F ∪ need g, ¬ Disjoint Q R) ∧
  (∀ p : Nat, 5 ≤ p → ∃ H : Finset (Edge p), (∀ v, deg H v = 4) ∧
    ∀ B : Finset (Finset (Edge p)),
      (∀ R ⊆ H, ∀ R' ⊆ H, (∀ Q ∈ B, Disjoint Q R ↔ Disjoint Q R') →
        ∀ g, fit H R g ↔ fit H R' g) → 2*p ≤ B.card)
  ) := by
  have hdeg_eq : ∀ {n : Nat} (H : Finset (PEqualNP.Outside.L_lib_3012.Edge n)) (v : Fin n),
      (@Finset.filter _ (fun e => e.val.1 = v ∨ e.val.2 = v) (fun _ => Classical.propDecidable _) H).card =
        PEqualNP.Outside.L_lib_3012.deg H v := fun H v =>
    congrArg Finset.card (Finset.ext fun e => by simp only [Finset.mem_filter])
  refine ⟨fun n H => ?_, fun p hp => ?_⟩
  · dsimp only
    simp only [hdeg_eq]
    obtain ⟨F, B, need, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := PEqualNP.Outside.L_lib_3012.part1 n H
    refine ⟨F, B, need, h1, h2, h3, h4, ?_, ?_, h7, h8, ?_⟩
    · intro Q hQ
      rw [@Finset.mem_union _ (fun a b => Classical.propDecidable (a = b))] at hQ
      exact h5 Q (Finset.mem_union.mpr hQ)
    · intro Q hQ U hU hne
      rw [@Finset.mem_union _ (fun a b => Classical.propDecidable (a = b))] at hQ hU
      exact h6 Q (Finset.mem_union.mpr hQ) U (Finset.mem_union.mpr hU) hne
    · intro R hRH g
      have h9' := h9 R hRH g
      rw [PEqualNP.Outside.L_lib_3012.fit] at h9'
      rw [h9']
      constructor <;> intro hall Q hQ
      · rw [@Finset.mem_union _ (fun a b => Classical.propDecidable (a = b))] at hQ
        exact hall Q (Finset.mem_union.mpr hQ)
      · rw [Finset.mem_union] at hQ
        exact hall Q ((@Finset.mem_union _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mpr hQ)
  · dsimp only
    simp only [hdeg_eq]
    exact PEqualNP.Outside.L_lib_3012.part2 p hp
