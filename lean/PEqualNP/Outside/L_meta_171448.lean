import PEqualNP.Defs
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

namespace PEqualNP.Outside.L_meta_171448_aux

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

abbrev Tri (E : Edges n) : Prop :=
  ∀ a b c : Fin n, ¬ (((a, b) ∈ E ∨ (b, a) ∈ E) ∧ ((b, c) ∈ E ∨ (c, b) ∈ E) ∧
    ((c, a) ∈ E ∨ (a, c) ∈ E))

abbrev Mad (E : Edges n) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → 2 * (E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)).length < 4 * S.card

def Vp (E : Edges n) : Finset (Fin n) := Finset.univ.filter (fun x => (nb E x).Nonempty)

theorem nb_ind {E : Edges n} (hT : Tri E) (v : Fin n) : Ind E (nb E v) := by
  rintro ⟨a, b⟩ hf ⟨ha, hb⟩
  exact hT v a b ⟨mem_nb.1 ha, Or.inl hf, (mem_nb.1 hb).symm⟩

theorem no2 {E : Edges n} (hW : WF E) (hC : C4 E) (hT : Tri E)
    {τ : Fin n × Fin n → Finset (Fin n) → Fin n} (hA : Adm E τ) {u v : Fin n}
    (huv : v ∈ nb E u) (hvu : u ∈ nb E v) {cu cv : Fin n → ℚ}
    (hu : ∀ I, Ind E I → ∑ x ∈ nb E u, cu x * yv E τ u x I = 0)
    (hv : ∀ I, Ind E I → ∑ x ∈ nb E v, cv x * yv E τ v x I = 0)
    (hcu : cu v ≠ 0) (hcv : cv u ≠ 0) : False := by
  classical
  let J : Finset (Fin n) := (nb E u).erase v ∪ (nb E v).erase u
  have hJ : Ind E J := by
    rintro ⟨a, b⟩ hf ⟨ha, hb⟩
    simp only [J, Finset.mem_union, Finset.mem_erase] at ha hb
    rcases ha with ⟨hav, ha⟩ | ⟨hau, ha⟩ <;> rcases hb with ⟨hbv, hb⟩ | ⟨hbu, hb⟩
    · exact hT u a b ⟨mem_nb.1 ha, Or.inl hf, (mem_nb.1 hb).symm⟩
    · exact hC u a b v (Ne.symm hbu) hav
        ⟨mem_nb.1 ha, Or.inl hf, (mem_nb.1 hb).symm, mem_nb.1 hvu⟩
    · exact hC u b a v (Ne.symm hau) hbv
        ⟨mem_nb.1 hb, Or.inr hf, (mem_nb.1 ha).symm, mem_nb.1 hvu⟩
    · exact hT v a b ⟨mem_nb.1 ha, Or.inl hf, (mem_nb.1 hb).symm⟩
  have h1 : yv E τ u v J = 1 :=
    single_unknown (N := nb E u) (c := cu) (y1 := fun x => yv E τ u x (nb E u))
      (y2 := fun x => yv E τ u x J) (hu _ (nb_ind hT u))
      (fun x hx => yv_one hW hA (nb_ind hT u) (adj_of_mem hx) hx) (hu J hJ) huv hcu
      (fun x hx hxv => yv_one hW hA hJ (adj_of_mem hx)
        (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hxv, hx⟩)))
  have h2 : yv E τ v u J = 1 :=
    single_unknown (N := nb E v) (c := cv) (y1 := fun x => yv E τ v x (nb E v))
      (y2 := fun x => yv E τ v x J) (hv _ (nb_ind hT v))
      (fun x hx => yv_one hW hA (nb_ind hT v) (adj_of_mem hx) hx) (hv J hJ) hvu hcv
      (fun x hx hxu => yv_one hW hA hJ (adj_of_mem hx)
        (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hxu, hx⟩)))
  have h3 := yv_add hW τ (adj_of_mem huv) J
  linarith

theorem tf_contra {E : Edges n} (hW : WF E) (hC : C4 E) (hT : Tri E) (hM : Mad E)
    {τ : Fin n × Fin n → Finset (Fin n) → Fin n} (hA : Adm E τ) (hne : (Vp E).Nonempty)
    (hall : ∀ v ∈ Vp E, Dep E τ v) : False := by
  classical
  have hall' : ∀ v, ∃ c : Fin n → ℚ, v ∈ Vp E → ((∃ u ∈ nb E v, c u ≠ 0) ∧
      ∀ I, Ind E I → ∑ u ∈ nb E v, c u * yv E τ v u I = 0) := by
    intro v
    by_cases hv : v ∈ Vp E
    · obtain ⟨c, hc⟩ := hall v hv
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose c hc using hall'
  let T : Fin n → Finset (Fin n) := fun v => (nb E v).filter (fun u => c v u ≠ 0)
  have memVp : ∀ v u, u ∈ nb E v → v ∈ Vp E :=
    fun v u h => Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨u, h⟩⟩
  have hT2 : ∀ v ∈ Vp E, 2 ≤ (T v).card := by
    intro v hv
    obtain ⟨⟨u0, hu0, hc0⟩, hrel⟩ := hc v hv
    have hsum : ∑ x ∈ nb E v, c v x = 0 := by
      rw [← hrel _ (nb_ind hT v)]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [yv_one hW hA (nb_ind hT v) (adj_of_mem hx) hx]
      ring
    have hex : ∃ x ∈ nb E v, x ≠ u0 ∧ c v x ≠ 0 := by
      by_contra hno
      push Not at hno
      rw [Finset.sum_eq_single u0 (fun x hx hxu => hno x hx hxu) (fun h => absurd hu0 h)] at hsum
      exact hc0 hsum
    obtain ⟨x, hx, hxu, hcx⟩ := hex
    exact Finset.one_lt_card.2 ⟨u0, Finset.mem_filter.2 ⟨hu0, hc0⟩, x,
      Finset.mem_filter.2 ⟨hx, hcx⟩, hxu.symm⟩
  have hno2 : ∀ u v, u ∈ Vp E → v ∈ Vp E → v ∈ T u → u ∈ T v → False := by
    intro u v hu hv hvT huT
    have hvT' := Finset.mem_filter.1 hvT
    have huT' := Finset.mem_filter.1 huT
    exact no2 hW hC hT hA hvT'.1 huT'.1 (hc u hu).2 (hc v hv).2 hvT'.2 huT'.2
  let key : (Σ _ : Fin n, Fin n) → Fin n × Fin n :=
    fun p => if (p.1, p.2) ∈ E then (p.1, p.2) else (p.2, p.1)
  have hmaps : Set.MapsTo key ↑((Vp E).sigma T) ↑E.toFinset := by
    rintro ⟨a, b⟩ hp
    rw [Finset.mem_coe, Finset.mem_sigma] at hp
    rw [Finset.mem_coe, List.mem_toFinset]
    have hb := (Finset.mem_filter.1 hp.2).1
    by_cases h : (a, b) ∈ E
    · have hk : key ⟨a, b⟩ = (a, b) := by simp [key, h]
      rw [hk]
      exact h
    · have hk : key ⟨a, b⟩ = (b, a) := by simp [key, h]
      rw [hk]
      rcases mem_nb.1 hb with h' | h'
      · exact absurd h' h
      · exact h'
  have hinj : Set.InjOn key ↑((Vp E).sigma T) := by
    rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq hpq
    rw [Finset.mem_coe, Finset.mem_sigma] at hp hq
    simp only [key] at hpq
    split_ifs at hpq with h1 h2 h2
    · simp only [Prod.mk.injEq] at hpq
      obtain ⟨rfl, rfl⟩ := hpq
      rfl
    · simp only [Prod.mk.injEq] at hpq
      obtain ⟨rfl, rfl⟩ := hpq
      exact (hno2 _ _ hp.1 hq.1 hp.2 hq.2).elim
    · simp only [Prod.mk.injEq] at hpq
      obtain ⟨rfl, rfl⟩ := hpq
      exact (hno2 _ _ hp.1 hq.1 hp.2 hq.2).elim
    · simp only [Prod.mk.injEq] at hpq
      obtain ⟨rfl, rfl⟩ := hpq
      rfl
  have hcard := Finset.card_le_card_of_injOn key hmaps hinj
  rw [Finset.card_sigma, List.toFinset_card_of_nodup (wf_nodup hW)] at hcard
  have hsum : (Vp E).card * 2 ≤ ∑ v ∈ Vp E, (T v).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hT2
  have hfil : E.filter (fun e => e.1 ∈ Vp E ∧ e.2 ∈ Vp E) = E := by
    refine List.filter_eq_self.2 (fun e he => ?_)
    have h1 : e.2 ∈ nb E e.1 := mem_nb.2 (Or.inl he)
    have h2 : e.1 ∈ nb E e.2 := mem_nb.2 (Or.inr he)
    simp only [decide_eq_true_eq]
    exact ⟨memVp _ _ h1, memVp _ _ h2⟩
  have hmad := hM (Vp E) hne
  rw [hfil] at hmad
  omega

theorem tri_cut {E : Edges n} (hT : Tri E) (v : Fin n) : Tri (cut E v) :=
  fun a b c h => hT a b c ⟨h.1.imp cut_sub cut_sub, h.2.1.imp cut_sub cut_sub,
    h.2.2.imp cut_sub cut_sub⟩

theorem mad_cut {E : Edges n} (hM : Mad E) (v : Fin n) : Mad (cut E v) := by
  intro S hS
  have hle : ((cut E v).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)).length ≤
      (E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)).length :=
    ((List.filter_sublist).filter _).length_le
  have := hM S hS
  omega

theorem main_tf : ∀ k : ℕ, ∀ E : Edges n, E.length = k → WF E → C4 E → Tri E → Mad E →
    ∀ τ : Fin n × Fin n → Finset (Fin n) → Fin n, Adm E τ → vc E ≤ D E τ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro E hk hW hC hT hM τ hA
  classical
  by_cases hall : ∀ v ∈ Vp E, Dep E τ v
  · by_cases hne : (Vp E).Nonempty
    · exact (tf_contra hW hC hT hM hA hne hall).elim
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
      have ih' := ih _ hlt (cut E v) rfl (wf_cut hW v) (c4_cut hC v) (tri_cut hT v)
        (mad_cut hM v) (cutτ E τ v) (adm_cut hW hA v)
      have := vc_cut E v
      omega

end PEqualNP.Outside.L_meta_171448_aux

theorem PEqualNP.Outside.L_meta_171448 :
    ∀ (n : ℕ) (E : PEqualNP.MetaComplexity.SingleLevel.Edges n), PEqualNP.MetaComplexity.SingleLevel.WF E → (∀ a b c d : Fin n, a ≠ c → b ≠ d → ¬ (((a, b) ∈ E ∨ (b, a) ∈ E) ∧ ((b, c) ∈ E ∨ (c, b) ∈ E) ∧ ((c, d) ∈ E ∨ (d, c) ∈ E) ∧ ((d, a) ∈ E ∨ (a, d) ∈ E))) → (∀ a b c : Fin n, ¬ (((a, b) ∈ E ∨ (b, a) ∈ E) ∧ ((b, c) ∈ E ∨ (c, b) ∈ E) ∧ ((c, a) ∈ E ∨ (a, c) ∈ E))) → (∀ S : Finset (Fin n), S.Nonempty → (E.filter (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S))).length < 2 * S.card) → ∀ τ : Fin n × Fin n → Finset (Fin n) → Fin n, (∀ e ∈ E, ∀ I : Finset (Fin n), (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) → (τ e I = e.1 ∨ τ e I = e.2) ∧ τ e I ∉ I) → PEqualNP.MetaComplexity.SingleLevel.vc E ≤ Module.finrank ℚ (vectorSpan ℚ {w : Fin n × Fin n → ℚ | ∃ I : Finset (Fin n), (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) ∧ w = fun e => if e ∈ E ∧ τ e I = e.2 then 1 else 0}) :=
  fun _ E hW hC hT hM τ hA =>
  PEqualNP.Outside.L_meta_171448_aux.main_tf _ E rfl hW hC hT
    (fun S hS => by
      have h := hM S hS
      have hlen : (E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)).length =
          (E.filter (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S))).length := by
        congr 1
      omega)
    τ hA
