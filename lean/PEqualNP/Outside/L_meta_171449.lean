import PEqualNP.Defs
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

namespace PEqualNP.Outside.L_meta_171449_aux

open PEqualNP.MetaComplexity.SingleLevel

variable {n : ℕ}

def Ind (E : Edges n) (I : Finset (Fin n)) : Prop :=
  ∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)

def Adm (E : Edges n) (τ : Fin n × Fin n → Finset (Fin n) → Fin n) : Prop :=
  ∀ e ∈ E, ∀ I : Finset (Fin n), Ind E I → (τ e I = e.1 ∨ τ e I = e.2) ∧ τ e I ∉ I

abbrev Adj (E : Edges n) (a b : Fin n) : Prop := (a, b) ∈ E ∨ (b, a) ∈ E

def C4 (E : Edges n) : Prop :=
  ∀ a b c d : Fin n, a ≠ c → b ≠ d → ¬ (((a, b) ∈ E ∨ (b, a) ∈ E) ∧ ((b, c) ∈ E ∨ (c, b) ∈ E) ∧
    ((c, d) ∈ E ∨ (d, c) ∈ E) ∧ ((d, a) ∈ E ∨ (a, d) ∈ E))

def pt (E : Edges n) (τ : Fin n × Fin n → Finset (Fin n) → Fin n) (I : Finset (Fin n)) :
    Fin n × Fin n → ℚ :=
  fun e => if e ∈ E ∧ τ e I = e.2 then 1 else 0

def P (E : Edges n) (τ : Fin n × Fin n → Finset (Fin n) → Fin n) : Set (Fin n × Fin n → ℚ) :=
  {w | ∃ I : Finset (Fin n), Ind E I ∧ w = pt E τ I}

def Pv (E : Edges n) (τ : Fin n × Fin n → Finset (Fin n) → Fin n) (v : Fin n) :
    Set (Fin n × Fin n → ℚ) :=
  {w | ∃ I : Finset (Fin n), Ind E I ∧ v ∈ I ∧ w = pt E τ I}

noncomputable def D (E : Edges n) (τ : Fin n × Fin n → Finset (Fin n) → Fin n) : ℕ :=
  Module.finrank ℚ (vectorSpan ℚ (P E τ))

def nb (E : Edges n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => (v, u) ∈ E ∨ (u, v) ∈ E)

theorem mem_nb {E : Edges n} {v u : Fin n} : u ∈ nb E v ↔ (v, u) ∈ E ∨ (u, v) ∈ E := by
  simp [nb]

theorem adj_of_mem {E : Edges n} {v u : Fin n} (h : u ∈ nb E v) : Adj E v u := mem_nb.1 h

def yv (E : Edges n) (τ : Fin n × Fin n → Finset (Fin n) → Fin n) (v u : Fin n)
    (I : Finset (Fin n)) : ℚ :=
  pt E τ I (u, v) - pt E τ I (v, u) + (if (v, u) ∈ E then 1 else 0)

def phi (v u : Fin n) : (Fin n × Fin n → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj (R := ℚ) (φ := fun _ => ℚ) (u, v) - LinearMap.proj (R := ℚ) (φ := fun _ => ℚ) (v, u)

theorem phi_apply (v u : Fin n) (x : Fin n × Fin n → ℚ) : phi v u x = x (u, v) - x (v, u) := rfl

theorem yv_eq (E : Edges n) (τ : Fin n × Fin n → Finset (Fin n) → Fin n) (v u : Fin n)
    (I : Finset (Fin n)) : yv E τ v u I = phi v u (pt E τ I) + (if (v, u) ∈ E then 1 else 0) := rfl

theorem pw_mem {α : Type} {R : α → α → Prop} {l : List α} (hl : l.Pairwise R) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b ∨ R b a := by
  induction hl with
  | nil => simp at ha
  | @cons x l hx _ ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact Or.inl (hx _ hb)
    · exact Or.inr (hx _ ha)
    · exact ih ha hb

theorem wf_rev {E : Edges n} (hW : WF E) {a b : Fin n} (h : (a, b) ∈ E) : (b, a) ∉ E := by
  intro h'
  have hab : a ≠ b := hW.1 _ h
  have hne : (a, b) ≠ (b, a) := fun he => hab (congrArg Prod.fst he)
  rcases pw_mem hW.2 h h' hne with h1 | h1
  · exact h1 (Or.inr ⟨rfl, rfl⟩)
  · exact h1 (Or.inr ⟨rfl, rfl⟩)

theorem wf_nodup {E : Edges n} (hW : WF E) : E.Nodup := by
  refine hW.2.imp ?_
  intro a b h he
  subst he
  exact h (Or.inl ⟨rfl, rfl⟩)

theorem yv_zero {E : Edges n} (hW : WF E) {τ : Fin n × Fin n → Finset (Fin n) → Fin n}
    (hA : Adm E τ) {I : Finset (Fin n)} (hI : Ind E I) {v u : Fin n} (hvu : Adj E v u)
    (hv : v ∈ I) : yv E τ v u I = 0 := by
  rcases hvu with h | h
  · have h' : (u, v) ∉ E := wf_rev hW h
    have hτ1 : τ (v, u) I = v ∨ τ (v, u) I = u := (hA _ h I hI).1
    have hτ2 : τ (v, u) I ∉ I := (hA _ h I hI).2
    have hτ : τ (v, u) I = u := by
      rcases hτ1 with h1 | h1
      · rw [h1] at hτ2; exact absurd hv hτ2
      · exact h1
    simp [yv, pt, h, h', hτ]
  · have h' : (v, u) ∉ E := wf_rev hW h
    have hτ2 : τ (u, v) I ∉ I := (hA _ h I hI).2
    have hτ : τ (u, v) I ≠ v := fun h1 => hτ2 (by rw [h1]; exact hv)
    simp [yv, pt, h, h', hτ]

theorem yv_one {E : Edges n} (hW : WF E) {τ : Fin n × Fin n → Finset (Fin n) → Fin n}
    (hA : Adm E τ) {I : Finset (Fin n)} (hI : Ind E I) {v u : Fin n} (hvu : Adj E v u)
    (hu : u ∈ I) : yv E τ v u I = 1 := by
  rcases hvu with h | h
  · have h' : (u, v) ∉ E := wf_rev hW h
    have hτ2 : τ (v, u) I ∉ I := (hA _ h I hI).2
    have hτ : τ (v, u) I ≠ u := fun h1 => hτ2 (by rw [h1]; exact hu)
    simp [yv, pt, h, h', hτ]
  · have h' : (v, u) ∉ E := wf_rev hW h
    have hτ1 : τ (u, v) I = u ∨ τ (u, v) I = v := (hA _ h I hI).1
    have hτ2 : τ (u, v) I ∉ I := (hA _ h I hI).2
    have hτ : τ (u, v) I = v := by
      rcases hτ1 with h1 | h1
      · rw [h1] at hτ2; exact absurd hu hτ2
      · exact h1
    simp [yv, pt, h, h', hτ]

theorem yv_add {E : Edges n} (hW : WF E) (τ : Fin n × Fin n → Finset (Fin n) → Fin n)
    {v u : Fin n} (hvu : Adj E v u) (I : Finset (Fin n)) :
    yv E τ v u I + yv E τ u v I = 1 := by
  rcases hvu with h | h
  · have h' : (u, v) ∉ E := wf_rev hW h
    have e1 : (if (v, u) ∈ E then (1 : ℚ) else 0) = 1 := by simp [h]
    have e2 : (if (u, v) ∈ E then (1 : ℚ) else 0) = 0 := by simp [h']
    rw [yv, yv, e1, e2]
    ring
  · have h' : (v, u) ∉ E := wf_rev hW h
    have e1 : (if (u, v) ∈ E then (1 : ℚ) else 0) = 1 := by simp [h]
    have e2 : (if (v, u) ∈ E then (1 : ℚ) else 0) = 0 := by simp [h']
    rw [yv, yv, e1, e2]
    ring

theorem single_unknown {N : Finset (Fin n)} {c y1 y2 : Fin n → ℚ}
    (h1 : ∑ u ∈ N, c u * y1 u = 0) (hy1 : ∀ u ∈ N, y1 u = 1) (h2 : ∑ u ∈ N, c u * y2 u = 0)
    {u : Fin n} (hu : u ∈ N) (hc : c u ≠ 0) (hoth : ∀ x ∈ N, x ≠ u → y2 x = 1) : y2 u = 1 := by
  have hs : ∑ x ∈ N, c x * (1 - y2 x) = 0 := by
    have : ∑ x ∈ N, c x * (1 - y2 x) = ∑ x ∈ N, c x * y1 x - ∑ x ∈ N, c x * y2 x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [hy1 x hx]
      ring
    rw [this, h1, h2]
    ring
  rw [Finset.sum_eq_single u (fun x hx hxu => by rw [hoth x hx hxu]; ring)
    (fun h => absurd hu h)] at hs
  rcases mul_eq_zero.1 hs with h | h
  · exact absurd h hc
  · linarith

def cl (E : Edges n) (v : Fin n) : Finset (Fin n) := insert v (nb E v)

def cut (E : Edges n) (v : Fin n) : Edges n :=
  E.filter (fun e => e.1 ∉ cl E v ∧ e.2 ∉ cl E v)

def cutτ (E : Edges n) (τ : Fin n × Fin n → Finset (Fin n) → Fin n) (v : Fin n) :
    Fin n × Fin n → Finset (Fin n) → Fin n :=
  fun e J => τ e (insert v (J \ cl E v))

theorem mem_cut {E : Edges n} {v : Fin n} {e : Fin n × Fin n} :
    e ∈ cut E v ↔ e ∈ E ∧ e.1 ∉ cl E v ∧ e.2 ∉ cl E v := by
  simp [cut]

theorem cut_sub {E : Edges n} {v : Fin n} {e : Fin n × Fin n} (h : e ∈ cut E v) : e ∈ E :=
  (mem_cut.1 h).1

theorem wf_cut {E : Edges n} (hW : WF E) (v : Fin n) : WF (cut E v) :=
  ⟨fun e he => hW.1 e (cut_sub he), hW.2.sublist List.filter_sublist⟩

theorem c4_cut {E : Edges n} (hC : C4 E) (v : Fin n) : C4 (cut E v) :=
  fun a b c d hac hbd h => hC a b c d hac hbd
    ⟨h.1.imp cut_sub cut_sub, h.2.1.imp cut_sub cut_sub, h.2.2.1.imp cut_sub cut_sub,
      h.2.2.2.imp cut_sub cut_sub⟩

theorem cut_len {E : Edges n} {v : Fin n} (h : (nb E v).Nonempty) :
    (cut E v).length < E.length := by
  obtain ⟨u, hu⟩ := h
  rw [mem_nb] at hu
  rw [cut, List.length_filter_lt_length_iff_exists]
  rcases hu with hu | hu
  · exact ⟨_, hu, by simp [cl]⟩
  · exact ⟨_, hu, by simp [cl]⟩

theorem lift_ind {E : Edges n} (hW : WF E) {v : Fin n} {J : Finset (Fin n)}
    (hJ : Ind (cut E v) J) : Ind E (insert v (J \ cl E v)) := by
  rintro ⟨a, b⟩ hf ⟨h1, h2⟩
  simp only [Finset.mem_insert, Finset.mem_sdiff] at h1 h2
  rcases h1 with h1 | ⟨h1J, h1c⟩ <;> rcases h2 with h2 | ⟨h2J, h2c⟩
  · exact hW.1 _ hf (h1.trans h2.symm)
  · apply h2c
    subst h1
    exact Finset.mem_insert_of_mem (mem_nb.2 (Or.inl hf))
  · apply h1c
    subst h2
    exact Finset.mem_insert_of_mem (mem_nb.2 (Or.inr hf))
  · exact hJ _ (mem_cut.2 ⟨hf, h1c, h2c⟩) ⟨h1J, h2J⟩

theorem adm_cut {E : Edges n} (hW : WF E) {τ : Fin n × Fin n → Finset (Fin n) → Fin n}
    (hA : Adm E τ) (v : Fin n) : Adm (cut E v) (cutτ E τ v) := by
  intro e he J hJ
  have hm := mem_cut.1 he
  have h := hA e hm.1 _ (lift_ind hW hJ)
  refine ⟨h.1, fun hmem => h.2 (Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hmem, ?_⟩))⟩
  rcases h.1 with h1 | h1
  · change τ e (insert v (J \ cl E v)) = e.1 at h1
    rw [h1]; exact hm.2.1
  · change τ e (insert v (J \ cl E v)) = e.2 at h1
    rw [h1]; exact hm.2.2

theorem vc_cut (E : Edges n) (v : Fin n) : vc E ≤ vc (cut E v) + (nb E v).card := by
  classical
  obtain ⟨T, hT, hTc⟩ : ∃ T : Finset (Fin n), IsCover (cut E v) T ∧ T.card = vc (cut E v) :=
    Nat.sInf_mem (s := {k | ∃ T : Finset (Fin n), IsCover (cut E v) T ∧ T.card = k})
      ⟨_, Finset.univ, fun e _ => Or.inl (Finset.mem_univ _), rfl⟩
  have hcov : IsCover E (T ∪ nb E v) := by
    rintro ⟨a, b⟩ he
    show a ∈ T ∪ nb E v ∨ b ∈ T ∪ nb E v
    by_cases ha : a ∈ cl E v
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · exact Or.inr (Finset.mem_union_right _ (mem_nb.2 (Or.inl he)))
      · exact Or.inl (Finset.mem_union_right _ ha)
    · by_cases hb : b ∈ cl E v
      · rcases Finset.mem_insert.1 hb with rfl | hb
        · exact Or.inl (Finset.mem_union_right _ (mem_nb.2 (Or.inr he)))
        · exact Or.inr (Finset.mem_union_right _ hb)
      · rcases hT _ (mem_cut.2 ⟨he, ha, hb⟩) with h | h
        · exact Or.inl (Finset.mem_union_left _ h)
        · exact Or.inr (Finset.mem_union_left _ h)
  calc vc E ≤ (T ∪ nb E v).card := Nat.sInf_le ⟨_, hcov, rfl⟩
    _ ≤ T.card + (nb E v).card := Finset.card_union_le _ _
    _ = vc (cut E v) + (nb E v).card := by rw [hTc]

def proj (F : Edges n) : (Fin n × Fin n → ℚ) →ₗ[ℚ] (Fin n × Fin n → ℚ) where
  toFun x e := if e ∈ F then x e else 0
  map_add' x y := by
    funext e
    by_cases h : e ∈ F <;> simp [h]
  map_smul' c x := by
    funext e
    by_cases h : e ∈ F <;> simp [h]

theorem proj_apply (F : Edges n) (x : Fin n × Fin n → ℚ) (e : Fin n × Fin n) :
    proj F x e = if e ∈ F then x e else 0 := rfl

theorem pt_cut (E : Edges n) (τ : Fin n × Fin n → Finset (Fin n) → Fin n) (v : Fin n)
    (J : Finset (Fin n)) :
    pt (cut E v) (cutτ E τ v) J = proj (cut E v) (pt E τ (insert v (J \ cl E v))) := by
  funext e
  rw [proj_apply]
  by_cases h : e ∈ cut E v
  · simp [pt, cutτ, h, cut_sub h]
  · simp [pt, h]

theorem vs_le_map (f : (Fin n × Fin n → ℚ) →ₗ[ℚ] (Fin n × Fin n → ℚ))
    (A B : Set (Fin n × Fin n → ℚ)) (h : ∀ a ∈ A, ∃ b ∈ B, f b = a) :
    vectorSpan ℚ A ≤ (vectorSpan ℚ B).map f := by
  rw [vectorSpan_def]
  refine Submodule.span_le.2 ?_
  rintro x ⟨a1, ha1, a2, ha2, rfl⟩
  obtain ⟨b1, hb1, rfl⟩ := h a1 ha1
  obtain ⟨b2, hb2, rfl⟩ := h a2 ha2
  exact ⟨b1 -ᵥ b2, vsub_mem_vectorSpan ℚ hb1 hb2, by simp [vsub_eq_sub]⟩

theorem D_cut_le {E : Edges n} (hW : WF E) (τ : Fin n × Fin n → Finset (Fin n) → Fin n)
    (v : Fin n) :
    D (cut E v) (cutτ E τ v) ≤ Module.finrank ℚ (vectorSpan ℚ (Pv E τ v)) := by
  have hle : vectorSpan ℚ (P (cut E v) (cutτ E τ v)) ≤
      (vectorSpan ℚ (Pv E τ v)).map (proj (cut E v)) := by
    apply vs_le_map
    rintro a ⟨J, hJ, rfl⟩
    exact ⟨_, ⟨_, lift_ind hW hJ, Finset.mem_insert_self _ _, rfl⟩, (pt_cut E τ v J).symm⟩
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

def rr (E : Edges n) (v : Fin n) : (Fin n × Fin n → ℚ) →ₗ[ℚ] (↥(nb E v) → ℚ) :=
  LinearMap.pi (fun i : ↥(nb E v) => phi v (i : Fin n))

theorem rr_apply (E : Edges n) (v : Fin n) (x : Fin n × Fin n → ℚ) (i : ↥(nb E v)) :
    rr E v x i = x ((i : Fin n), v) - x (v, (i : Fin n)) := rfl

def Dep (E : Edges n) (τ : Fin n × Fin n → Finset (Fin n) → Fin n) (v : Fin n) : Prop :=
  ∃ c : Fin n → ℚ, (∃ u ∈ nb E v, c u ≠ 0) ∧
    ∀ I : Finset (Fin n), Ind E I → ∑ u ∈ nb E v, c u * yv E τ v u I = 0

theorem ind_single {E : Edges n} (hW : WF E) (v : Fin n) : Ind E {v} := by
  rintro ⟨a, b⟩ hf ⟨h1, h2⟩
  simp only [Finset.mem_singleton] at h1 h2
  exact hW.1 _ hf (h1.trans h2.symm)

theorem key {E : Edges n} (hW : WF E) {τ : Fin n × Fin n → Finset (Fin n) → Fin n}
    (hA : Adm E τ) (v : Fin n) :
    Dep E τ v ∨ (nb E v).card + D (cut E v) (cutτ E τ v) ≤ D E τ := by
  classical
  have hTS : vectorSpan ℚ (Pv E τ v) ≤ vectorSpan ℚ (P E τ) :=
    vectorSpan_mono ℚ (fun w ⟨I, hI, _, hw⟩ => ⟨I, hI, hw⟩)
  have hTr : vectorSpan ℚ (Pv E τ v) ≤ LinearMap.ker (rr E v) := by
    rw [vectorSpan_def]
    refine Submodule.span_le.2 ?_
    rintro x ⟨a, ⟨I, hI, hvI, rfl⟩, b, ⟨J, hJ, hvJ, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    funext i
    have h1 := yv_zero hW hA hI (adj_of_mem i.2) hvI
    have h2 := yv_zero hW hA hJ (adj_of_mem i.2) hvJ
    rw [yv_eq, phi_apply] at h1 h2
    rw [rr_apply]
    simp only [vsub_eq_sub, Pi.sub_apply, Pi.zero_apply]
    linarith
  have hcut := D_cut_le hW τ v
  by_cases htop : (vectorSpan ℚ (P E τ)).map (rr E v) = ⊤
  · right
    have rn := LinearMap.finrank_range_add_finrank_ker ((rr E v).domRestrict (vectorSpan ℚ (P E τ)))
    rw [LinearMap.range_domRestrict, htop, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, LinearMap.ker_domRestrict] at rn
    have h1 : Module.finrank ℚ (vectorSpan ℚ (Pv E τ v)) =
        Module.finrank ℚ ((vectorSpan ℚ (Pv E τ v)).comap (vectorSpan ℚ (P E τ)).subtype) :=
      (Submodule.comapSubtypeEquivOfLe hTS).finrank_eq.symm
    have h2 : Module.finrank ℚ ((vectorSpan ℚ (Pv E τ v)).comap (vectorSpan ℚ (P E τ)).subtype) ≤
        Module.finrank ℚ ((LinearMap.ker (rr E v)).comap (vectorSpan ℚ (P E τ)).subtype) :=
      Submodule.finrank_mono (Submodule.comap_mono hTr)
    show (nb E v).card + D (cut E v) (cutτ E τ v) ≤ Module.finrank ℚ (vectorSpan ℚ (P E τ))
    omega
  · left
    obtain ⟨f, hf0, hfS⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 htop)
    let c' : ↥(nb E v) → ℚ := fun i => f (fun j => if i = j then 1 else 0)
    have hfx : ∀ x, f x = ∑ i, x i * c' i := by
      intro x
      rw [LinearMap.pi_apply_eq_sum_univ f x]
      simp [c', smul_eq_mul]
    have hc'ne : ∃ i, c' i ≠ 0 := by
      by_contra h
      push Not at h
      apply hf0
      refine LinearMap.ext (fun x => ?_)
      rw [hfx]
      simp [h]
    obtain ⟨i0, hi0⟩ := hc'ne
    refine ⟨fun u => if h : u ∈ nb E v then c' ⟨u, h⟩ else 0, ⟨i0, i0.2, by simpa using hi0⟩, ?_⟩
    intro I hI
    have hv0 := ind_single hW v
    have hmem : pt E τ I - pt E τ {v} ∈ vectorSpan ℚ (P E τ) := by
      have hpI : pt E τ I ∈ P E τ := ⟨I, hI, rfl⟩
      have hp0 : pt E τ {v} ∈ P E τ := ⟨{v}, hv0, rfl⟩
      have := vsub_mem_vectorSpan ℚ hpI hp0
      simpa [vsub_eq_sub] using this
    have hker : f (rr E v (pt E τ I - pt E τ {v})) = 0 :=
      LinearMap.mem_ker.1 (hfS (Submodule.mem_map_of_mem hmem))
    rw [hfx] at hker
    have hterm : ∀ i : ↥(nb E v), rr E v (pt E τ I - pt E τ {v}) i = yv E τ v i I := by
      intro i
      have hy0 := yv_zero hW hA hv0 (adj_of_mem i.2) (Finset.mem_singleton_self v)
      rw [yv_eq, phi_apply] at hy0
      rw [yv_eq, phi_apply, rr_apply]
      simp only [Pi.sub_apply]
      linarith
    simp only [hterm] at hker
    rw [← Finset.sum_coe_sort (nb E v)]
    simpa [mul_comm] using hker

abbrev Thr (E : Edges n) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → ∃ a ∈ S, (S.filter (fun u => (a, u) ∈ E ∨ (u, a) ∈ E)).card ≤ 1 ∨
    ∃ b ∈ S, ((a, b) ∈ E ∨ (b, a) ∈ E) ∧ (S.filter (fun u => (a, u) ∈ E ∨ (u, a) ∈ E)).card ≤ 2 ∧
      (S.filter (fun u => (b, u) ∈ E ∨ (u, b) ∈ E)).card ≤ 2

def Vp (E : Edges n) : Finset (Fin n) := Finset.univ.filter (fun x => (nb E x).Nonempty)

theorem yv01 {E : Edges n} (hW : WF E) (τ : Fin n × Fin n → Finset (Fin n) → Fin n)
    {v u : Fin n} (hvu : Adj E v u) (I : Finset (Fin n)) :
    yv E τ v u I = 0 ∨ yv E τ v u I = 1 := by
  rcases hvu with h | h
  · have h' : (u, v) ∉ E := wf_rev hW h
    by_cases hτ : τ (v, u) I = u <;> simp [yv, pt, h, h', hτ]
  · have h' : (v, u) ∉ E := wf_rev hW h
    by_cases hτ : τ (u, v) I = v <;> simp [yv, pt, h, h', hτ]

theorem sum_one {s : Finset (Fin n)} {a : Fin n} (ha : a ∈ s) (hs : s.erase a = ∅)
    (f : Fin n → ℚ) : ∑ u ∈ s, f u = f a := by
  rw [← Finset.add_sum_erase s f ha, hs, Finset.sum_empty, add_zero]

theorem sum_two {s : Finset (Fin n)} {a x : Fin n} (ha : a ∈ s) (hs : s.erase a = {x})
    (f : Fin n → ℚ) : ∑ u ∈ s, f u = f a + f x := by
  rw [← Finset.add_sum_erase s f ha, hs, Finset.sum_singleton]

theorem erase_cases {s : Finset (Fin n)} {a : Fin n} (ha : a ∈ s) (h2 : s.card ≤ 2) :
    s.erase a = ∅ ∨ ∃ x, s.erase a = {x} := by
  have hc : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ha
  rcases Nat.lt_or_ge (s.erase a).card 1 with h | h
  · left
    exact Finset.card_eq_zero.1 (by omega)
  · right
    exact Finset.card_eq_one.1 (by omega)

theorem leaf {E : Edges n} (hW : WF E) {τ : Fin n × Fin n → Finset (Fin n) → Fin n}
    (hA : Adm E τ) {v a : Fin n} (ha : a ∈ nb E v) (hs : (nb E v).erase a = ∅)
    (hd : Dep E τ v) : False := by
  obtain ⟨c, ⟨u, hu, hcu⟩, hrel⟩ := hd
  have hua : u = a := by
    by_contra h
    have hmem : u ∈ (nb E v).erase a := Finset.mem_erase.2 ⟨h, hu⟩
    rw [hs] at hmem
    simp at hmem
  have h1 := hrel {a} (ind_single hW a)
  rw [sum_one ha hs, yv_one hW hA (ind_single hW a) (adj_of_mem ha)
    (Finset.mem_singleton_self a)] at h1
  rw [hua] at hcu
  exact hcu (by simpa using h1)

theorem rel2 {E : Edges n} (hW : WF E) {τ : Fin n × Fin n → Finset (Fin n) → Fin n}
    (hA : Adm E τ) {v a x : Fin n} (ha : a ∈ nb E v) (hs : (nb E v).erase a = {x})
    {c : Fin n → ℚ} (hc : ∃ u ∈ nb E v, c u ≠ 0)
    (hrel : ∀ I, Ind E I → ∑ u ∈ nb E v, c u * yv E τ v u I = 0) :
    c a ≠ 0 ∧ c a + c x = 0 := by
  have hx : x ∈ nb E v :=
    Finset.mem_of_mem_erase (by rw [hs]; exact Finset.mem_singleton_self x)
  have hc2 : c a ≠ 0 ∨ c x ≠ 0 := by
    obtain ⟨u, hu, hcu⟩ := hc
    by_cases hua : u = a
    · left
      rw [← hua]
      exact hcu
    · right
      have hmem : u ∈ (nb E v).erase a := Finset.mem_erase.2 ⟨hua, hu⟩
      rw [hs, Finset.mem_singleton] at hmem
      rw [← hmem]
      exact hcu
  have r1 := hrel {a} (ind_single hW a)
  have r2 := hrel {x} (ind_single hW x)
  rw [sum_two ha hs, yv_one hW hA (ind_single hW a) (adj_of_mem ha)
    (Finset.mem_singleton_self a)] at r1
  rw [sum_two ha hs, yv_one hW hA (ind_single hW x) (adj_of_mem hx)
    (Finset.mem_singleton_self x)] at r2
  rcases yv01 hW τ (adj_of_mem hx) {a} with h | h <;> rw [h] at r1
  · exfalso
    have hca : c a = 0 := by linarith
    rw [hca, zero_mul, zero_add, mul_one] at r2
    rcases hc2 with h' | h'
    · exact h' hca
    · exact h' r2
  · refine ⟨fun hca => ?_, by linarith⟩
    rw [hca, zero_mul, zero_add, mul_one] at r2
    rcases hc2 with h' | h'
    · exact h' hca
    · exact h' r2

theorem thread {E : Edges n} (hW : WF E) (hC : C4 E)
    {τ : Fin n × Fin n → Finset (Fin n) → Fin n} (hA : Adm E τ) {v a x z : Fin n}
    (hav : a ∈ nb E v) (hva : v ∈ nb E a) (hx : (nb E v).erase a = {x})
    (hz : (nb E a).erase v = {z}) (hdv : Dep E τ v) (hda : Dep E τ a) : False := by
  have hxm : x ∈ (nb E v).erase a := by
    rw [hx]
    exact Finset.mem_singleton_self x
  have hzm : z ∈ (nb E a).erase v := by
    rw [hz]
    exact Finset.mem_singleton_self z
  have hxa : x ≠ a := (Finset.mem_erase.1 hxm).1
  have hzv : z ≠ v := (Finset.mem_erase.1 hzm).1
  have hxn : x ∈ nb E v := (Finset.mem_erase.1 hxm).2
  have hzn : z ∈ nb E a := (Finset.mem_erase.1 hzm).2
  have hJ : Ind E {x, z} := by
    rintro ⟨p, q⟩ hf ⟨hp, hq⟩
    have hpq : p ≠ q := hW.1 _ hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [hp, hq] at hf hpq
    · exact hpq rfl
    · exact hC v a z x (Ne.symm hzv) (Ne.symm hxa)
        ⟨mem_nb.1 hav, mem_nb.1 hzn, Or.inr hf, (mem_nb.1 hxn).symm⟩
    · exact hC v a z x (Ne.symm hzv) (Ne.symm hxa)
        ⟨mem_nb.1 hav, mem_nb.1 hzn, Or.inl hf, (mem_nb.1 hxn).symm⟩
    · exact hpq rfl
  obtain ⟨c, hc, hrel⟩ := hdv
  obtain ⟨d, hd, hreld⟩ := hda
  obtain ⟨hca, hsum⟩ := rel2 hW hA hav hx hc hrel
  obtain ⟨hdv0, hsumd⟩ := rel2 hW hA hva hz hd hreld
  have e1 := hrel {x, z} hJ
  have e2 := hreld {x, z} hJ
  rw [sum_two hav hx, yv_one hW hA hJ (adj_of_mem hxn) (by simp)] at e1
  rw [sum_two hva hz, yv_one hW hA hJ (adj_of_mem hzn) (by simp)] at e2
  have f1 : c a * (yv E τ v a {x, z} - 1) = 0 := by
    rw [mul_sub, mul_one]
    linarith
  have f2 : d v * (yv E τ a v {x, z} - 1) = 0 := by
    rw [mul_sub, mul_one]
    linarith
  have g1 : yv E τ v a {x, z} = 1 := by
    rcases mul_eq_zero.1 f1 with h | h
    · exact absurd h hca
    · linarith
  have g2 : yv E τ a v {x, z} = 1 := by
    rcases mul_eq_zero.1 f2 with h | h
    · exact absurd h hdv0
    · linarith
  have h3 := yv_add hW τ (adj_of_mem hav) {x, z}
  linarith

theorem thr_contra {E : Edges n} (hW : WF E) (hC : C4 E) (hH : Thr E)
    {τ : Fin n × Fin n → Finset (Fin n) → Fin n} (hA : Adm E τ) (hne : (Vp E).Nonempty)
    (hall : ∀ v ∈ Vp E, Dep E τ v) : False := by
  have memVp : ∀ v u, u ∈ nb E v → v ∈ Vp E :=
    fun v u h => Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨u, h⟩⟩
  have hsub : ∀ a, nb E a ⊆ (Vp E).filter (fun u => (a, u) ∈ E ∨ (u, a) ∈ E) := by
    intro a u hu
    exact Finset.mem_filter.2 ⟨memVp u a (mem_nb.2 (mem_nb.1 hu).symm), mem_nb.1 hu⟩
  obtain ⟨a, haS, h⟩ := hH (Vp E) hne
  have hane : (nb E a).Nonempty := (Finset.mem_filter.1 haS).2
  rcases h with h1 | ⟨b, hbS, hab, ha2, hb2⟩
  · obtain ⟨u, hu⟩ := hane
    have hc1 : (nb E a).card ≤ 1 := (Finset.card_le_card (hsub a)).trans h1
    have hs : (nb E a).erase u = ∅ := by
      have hce := Finset.card_erase_of_mem hu
      exact Finset.card_eq_zero.1 (by omega)
    exact leaf hW hA hu hs (hall a haS)
  · have hba : b ∈ nb E a := mem_nb.2 hab
    have hab' : a ∈ nb E b := mem_nb.2 hab.symm
    have hca : (nb E a).card ≤ 2 := (Finset.card_le_card (hsub a)).trans ha2
    have hcb : (nb E b).card ≤ 2 := (Finset.card_le_card (hsub b)).trans hb2
    rcases erase_cases hba hca with hx | ⟨x, hx⟩
    · exact leaf hW hA hba hx (hall a haS)
    · rcases erase_cases hab' hcb with hz | ⟨z, hz⟩
      · exact leaf hW hA hab' hz (hall b hbS)
      · exact thread hW hC hA hba hab' hx hz (hall a haS) (hall b hbS)

theorem thr_cut {E : Edges n} (hH : Thr E) (v : Fin n) : Thr (cut E v) := by
  intro S hS
  obtain ⟨a, haS, h⟩ := hH S hS
  have mono : ∀ y : Fin n, S.filter (fun u => (y, u) ∈ cut E v ∨ (u, y) ∈ cut E v) ⊆
      S.filter (fun u => (y, u) ∈ E ∨ (u, y) ∈ E) := by
    intro y u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, hu.2.imp cut_sub cut_sub⟩
  refine ⟨a, haS, ?_⟩
  rcases h with h1 | ⟨b, hbS, hab, ha2, hb2⟩
  · exact Or.inl ((Finset.card_le_card (mono a)).trans h1)
  · by_cases hc : (a, b) ∈ cut E v ∨ (b, a) ∈ cut E v
    · exact Or.inr ⟨b, hbS, hc, (Finset.card_le_card (mono a)).trans ha2,
        (Finset.card_le_card (mono b)).trans hb2⟩
    · left
      have hsub : S.filter (fun u => (a, u) ∈ cut E v ∨ (u, a) ∈ cut E v) ⊆
          (S.filter (fun u => (a, u) ∈ E ∨ (u, a) ∈ E)).erase b := by
        intro u hu
        refine Finset.mem_erase.2 ⟨?_, mono a hu⟩
        intro hub
        rw [hub] at hu
        exact hc (Finset.mem_filter.1 hu).2
      have hbm : b ∈ S.filter (fun u => (a, u) ∈ E ∨ (u, a) ∈ E) :=
        Finset.mem_filter.2 ⟨hbS, hab⟩
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hbm] at h3
      omega

theorem main_thr : ∀ k : ℕ, ∀ E : Edges n, E.length = k → WF E → C4 E → Thr E →
    ∀ τ : Fin n × Fin n → Finset (Fin n) → Fin n, Adm E τ → vc E ≤ D E τ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro E hk hW hC hH τ hA
  classical
  by_cases hall : ∀ v ∈ Vp E, Dep E τ v
  · by_cases hne : (Vp E).Nonempty
    · exact (thr_contra hW hC hH hA hne hall).elim
    · have h0 : vc E ≤ 0 := by
        refine Nat.sInf_le ⟨∅, ?_, Finset.card_empty⟩
        intro e he
        exact absurd ⟨e.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨e.2, mem_nb.2 (Or.inl he)⟩⟩⟩ hne
      omega
  · push Not at hall
    obtain ⟨v, hv, hnd⟩ := hall
    have hne : (nb E v).Nonempty := (Finset.mem_filter.1 hv).2
    rcases key hW hA v with hd | hbig
    · exact absurd hd hnd
    · have hlt : (cut E v).length < k := hk ▸ cut_len hne
      have ih' := ih _ hlt (cut E v) rfl (wf_cut hW v) (c4_cut hC v) (thr_cut hH v)
        (cutτ E τ v) (adm_cut hW hA v)
      have := vc_cut E v
      omega

end PEqualNP.Outside.L_meta_171449_aux

theorem PEqualNP.Outside.L_meta_171449 :
    ∀ (n : ℕ) (E : PEqualNP.MetaComplexity.SingleLevel.Edges n), PEqualNP.MetaComplexity.SingleLevel.WF E → (∀ a b c d : Fin n, a ≠ c → b ≠ d → ¬ (((a, b) ∈ E ∨ (b, a) ∈ E) ∧ ((b, c) ∈ E ∨ (c, b) ∈ E) ∧ ((c, d) ∈ E ∨ (d, c) ∈ E) ∧ ((d, a) ∈ E ∨ (a, d) ∈ E))) → (∀ S : Finset (Fin n), S.Nonempty → (∃ a ∈ S, (S.filter (fun u => (a, u) ∈ E ∨ (u, a) ∈ E)).card ≤ 1) ∨ (∃ a ∈ S, ∃ b ∈ S, ((a, b) ∈ E ∨ (b, a) ∈ E) ∧ (S.filter (fun u => (a, u) ∈ E ∨ (u, a) ∈ E)).card ≤ 2 ∧ (S.filter (fun u => (b, u) ∈ E ∨ (u, b) ∈ E)).card ≤ 2)) → ∀ τ : Fin n × Fin n → Finset (Fin n) → Fin n, (∀ e ∈ E, ∀ I : Finset (Fin n), (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) → (τ e I = e.1 ∨ τ e I = e.2) ∧ τ e I ∉ I) → PEqualNP.MetaComplexity.SingleLevel.vc E ≤ Module.finrank ℚ (vectorSpan ℚ {w : Fin n × Fin n → ℚ | ∃ I : Finset (Fin n), (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) ∧ w = fun e => if e ∈ E ∧ τ e I = e.2 then 1 else 0}) :=
  fun _ E hW hC hH τ hA =>
  PEqualNP.Outside.L_meta_171449_aux.main_thr _ E rfl hW hC
    (fun S hS => by
      rcases hH S hS with ⟨a, ha, h1⟩ | ⟨a, ha, b, hb, h2⟩
      · exact ⟨a, ha, Or.inl h1⟩
      · exact ⟨a, ha, Or.inr ⟨b, hb, h2⟩⟩)
    τ hA
