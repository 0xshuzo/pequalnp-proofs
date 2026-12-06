import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3188
open PEqualNP.Search PEqualNP.ProofComplexity

def bb (l t : ℕ) (b : Fin l) : Fin (l + 2*t) :=
  if 2 * b.val < l then ⟨b.val, by omega⟩ else ⟨b.val + t, by omega⟩

lemma bb_side (l t : ℕ) (b : Fin l) : (2 * (bb l t b).val < l + 2*t) ↔ (2 * b.val < l) := by
  unfold bb; split_ifs <;> simp <;> omega

lemma bb_inj (l t : ℕ) : Function.Injective (bb l t) := by
  intro a b h; unfold bb at h; split_ifs at h <;> simp [Fin.ext_iff] at h <;> ext <;> omega

def liftH (l t : ℕ) (α : Fin l → Bool) (c : Fin (l+2*t)) : Bool :=
  decide (∃ b, bb l t b = c ∧ α b = true)

lemma liftH_bb (l t : ℕ) (α : Fin l → Bool) (b : Fin l) : liftH l t α (bb l t b) = α b := by
  unfold liftH
  by_cases h : α b = true
  · simp only [h, decide_eq_true_eq]; exact ⟨b, rfl, h⟩
  · simp only [Bool.not_eq_true] at h
    simp only [h, decide_eq_false_iff_not, not_exists, not_and]
    intro b' hb'; rw [bb_inj l t hb']; simp [h]

lemma liftH_out (l t : ℕ) (α : Fin l → Bool) (c : Fin (l+2*t)) (hc : ∀ b, bb l t b ≠ c) :
    liftH l t α c = false := by
  unfold liftH; simp only [decide_eq_false_iff_not, not_exists, not_and]
  intro b hb; exact absurd hb (hc b)

lemma fal_iff {m w : ℕ} (a : Fin m × Fin w → Bool) (i i' : Fin m) (α : Fin w → Bool) :
    ¬ ClauseSat a (Finset.univ.image (fun b : Fin w => ((i, b), !α b)) ∪
        Finset.univ.image (fun b : Fin w => ((i', b), !α b))) ↔
      ∀ b, a (i, b) = α b ∧ a (i', b) = α b := by
  constructor
  · intro hf b
    constructor
    · by_contra hne; apply hf
      refine ⟨((i, b), !α b), by simp, ?_⟩
      cases h1 : a (i, b) <;> cases h2 : α b <;> simp_all
    · by_contra hne; apply hf
      refine ⟨((i', b), !α b), by simp, ?_⟩
      cases h1 : a (i', b) <;> cases h2 : α b <;> simp_all
  · rintro h ⟨lit, hl, hsat⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hl
    rcases hl with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · simp [(h b).1] at hsat
    · simp [(h b).2] at hsat


section emb
variable {l t m k N : ℕ} (τ : Fin m → Fin N ⊕ Fin k) (eO : Fin N → Fin (l+2*t) → Bool)

def emb (y : Fin k × Fin l → Bool) : Fin m × Fin (l+2*t) → Bool :=
  fun v => Sum.elim (fun a => eO a v.2) (fun i => liftH l t (fun b => y (i, b)) v.2) (τ v.1)

def restr (R : Set (Fin m × Fin (l+2*t) → Bool)) : Set (Fin k × Fin l → Bool) :=
  {y | emb τ eO y ∈ R}

lemma emb_mix (y y' : Fin k × Fin l → Bool) :
    emb τ eO (mix (fun v : Fin k × Fin l => decide (2*v.2.val < l)) y y') =
      mix (fun v : Fin m × Fin (l+2*t) => decide (2*v.2.val < l+2*t)) (emb τ eO y) (emb τ eO y') := by
  funext ⟨p, c⟩
  unfold emb mix
  rcases h : τ p with a | i
  · simp [h]
  · simp only [h, Sum.elim_inr]
    by_cases hc : ∃ b, bb l t b = c
    · obtain ⟨b, rfl⟩ := hc
      simp only [liftH_bb]
      have := bb_side l t b
      by_cases h2 : 2 * b.val < l
      · simp [h, h2, this.2 h2]
      · have h3 : ¬ 2 * (bb l t b).val < l + 2*t := fun h => h2 (this.1 h)
        simp [h, h2, h3]
    · push Not at hc
      simp [h, liftH_out l t _ c hc]

lemma restr_rect (R : Set (Fin m × Fin (l+2*t) → Bool))
    (hR : IsRect (fun v : Fin m × Fin (l+2*t) => decide (2*v.2.val < l+2*t)) R) :
    IsRect (fun v : Fin k × Fin l => decide (2*v.2.val < l)) (restr τ eO R) := by
  intro y hy y' hy'
  show emb τ eO _ ∈ R
  rw [emb_mix]; exact hR _ hy _ hy'

lemma emb_inl (y : Fin k × Fin l → Bool) (p : Fin m) (a : Fin N) (h : τ p = Sum.inl a) (c) :
    emb τ eO y (p, c) = eO a c := by simp [emb, h]

lemma emb_inr (y : Fin k × Fin l → Bool) (p : Fin m) (i : Fin k) (h : τ p = Sum.inr i) (b) :
    emb τ eO y (p, bb l t b) = y (i, b) := by simp [emb, h, liftH_bb]

lemma emb_inr' (y : Fin k × Fin l → Bool) (p : Fin m) (i : Fin k) (h : τ p = Sum.inr i) :
    (fun c => emb τ eO y (p, c)) = liftH l t (fun b => y (i, b)) := by
  funext c; simp [emb, h]

lemma restr_dag (hk : 1 < k) (hτ : Function.Injective τ) (heO : Function.Injective eO)
    (hout : ∀ a α, eO a ≠ liftH l t α) (nodes : List (Set (Fin m × Fin (l+2*t) → Bool)))
    (hd : IsRectDag (fun v : Fin m × Fin (l+2*t) => decide (2*v.2.val < l+2*t))
      (BPHP m (l+2*t)) nodes) :
    IsRectDag (fun v : Fin k × Fin l => decide (2*v.2.val < l)) (BPHP k l)
      (nodes.map (restr τ eO)) := by
  induction hd with
  | nil => exact .nil
  | @sink ρ R hρ hR hC ih =>
    refine .sink ih (restr_rect τ eO R hR) ?_
    obtain ⟨C, hCF, hfal⟩ := hC
    by_cases hne : ∃ y0, y0 ∈ restr τ eO R
    · obtain ⟨y0, hy0⟩ := hne
      obtain ⟨i, i', α, hii, rfl⟩ := hCF
      have h0 := (fal_iff _ i i' α).1 (hfal _ hy0)
      rcases hti : τ i with a | j <;> rcases hti' : τ i' with a' | j'
      · exfalso; apply hii; apply hτ; rw [hti, hti']; congr 1; apply heO
        funext c; rw [← emb_inl τ eO y0 i a hti c, ← emb_inl τ eO y0 i' a' hti' c,
          (h0 c).1, (h0 c).2]
      · exfalso; apply hout a (fun b => y0 (j', b))
        rw [← emb_inr' τ eO y0 i' j' hti']
        funext c; rw [← emb_inl τ eO y0 i a hti c, (h0 c).1, (h0 c).2]
      · exfalso; apply hout a' (fun b => y0 (j, b))
        rw [← emb_inr' τ eO y0 i j hti]
        funext c; rw [← emb_inl τ eO y0 i' a' hti' c, (h0 c).1, (h0 c).2]
      · have hjj : j ≠ j' := by
          intro h; apply hii; apply hτ; rw [hti, hti', h]
        refine ⟨_, ⟨j, j', fun b => α (bb l t b), hjj, rfl⟩, ?_⟩
        intro y hy
        rw [fal_iff]
        have h1 := (fal_iff _ i i' α).1 (hfal _ hy)
        intro b
        rw [← emb_inr τ eO y i j hti b, ← emb_inr τ eO y i' j' hti' b]
        exact h1 _
    · push Not at hne
      refine ⟨_, ⟨⟨0, by omega⟩, ⟨1, hk⟩, fun _ => false, by simp [Fin.ext_iff], rfl⟩, ?_⟩
      intro y hy; exact absurd hy (hne y)
  | @split ρ R R₁ R₂ hρ hR h1 h2 hsub ih =>
    refine .split ih (restr_rect τ eO R hR) (List.mem_map.2 ⟨_, h1, rfl⟩)
      (List.mem_map.2 ⟨_, h2, rfl⟩) ?_
    intro y hy
    exact hsub hy

end emb


section fix
variable {q : ℕ} {H P : Type} (ask : Fin q → (Fin q → H) → P)

open Classical in
noncomputable def pidx (s : Fin q → H) (p : P) : ℕ :=
  if h : ∃ m, ∃ hm : m < q, ask ⟨m, hm⟩ s = p then Nat.find h else 0

lemma pidx_spec (s : Fin q → H) (j : Fin q) :
    ∃ hm : pidx ask s (ask j s) < q, ask ⟨_, hm⟩ s = ask j s ∧ pidx ask s (ask j s) ≤ j.val := by
  classical
  have h : ∃ m, ∃ hm : m < q, ask ⟨m, hm⟩ s = ask j s := ⟨j, j.2, rfl⟩
  unfold pidx; rw [dif_pos h]
  obtain ⟨hm, he⟩ := Nat.find_spec h
  exact ⟨hm, he, Nat.find_min' h ⟨j.2, rfl⟩⟩

lemma pidx_le (s : Fin q → H) (j : Fin q) (a : ℕ) (ha : a < q) (he : ask ⟨a, ha⟩ s = ask j s) :
    pidx ask s (ask j s) ≤ a := by
  classical
  have h : ∃ m, ∃ hm : m < q, ask ⟨m, hm⟩ s = ask j s := ⟨j, j.2, rfl⟩
  unfold pidx; rw [dif_pos h]
  exact Nat.find_min' h ⟨ha, he⟩

lemma pidx_cong (hask : ∀ j u v, (∀ i, i < j → u i = v i) → ask j u = ask j v)
    (u v : Fin q → H) (k : ℕ) (huv : ∀ i : Fin q, i.val < k → u i = v i) (j : Fin q)
    (hj : j.val ≤ k) : pidx ask u (ask j u) = pidx ask v (ask j v) := by
  have agree : ∀ a (ha : a < q), a ≤ k → ask ⟨a, ha⟩ u = ask ⟨a, ha⟩ v := fun a ha hak =>
    hask _ u v (fun i hi => huv i (lt_of_lt_of_le (Fin.lt_def.1 hi) hak))
  have hp : ask j u = ask j v := agree j.val j.2 hj
  obtain ⟨hmu, heu, hlu⟩ := pidx_spec ask u j
  obtain ⟨hmv, hev, hlv⟩ := pidx_spec ask v j
  apply le_antisymm
  · apply pidx_le ask u j _ hmv
    rw [agree _ hmv (by omega), hev, hp]
  · apply pidx_le ask v j _ hmu
    rw [← agree _ hmu (by omega), heu, hp]

lemma fixpt (hask : ∀ j u v, (∀ i, i < j → u i = v i) → ask j u = ask j v) (code : ℕ → H) :
    ∃ s : Fin q → H, ∀ j, s j = code (pidx ask s (ask j s)) := by
  let F : (Fin q → H) → (Fin q → H) := fun s j => code (pidx ask s (ask j s))
  let s0 : Fin q → H := fun _ => code 0
  have key : ∀ k, ∀ i : Fin q, i.val < k → (F^[k] s0) i = F (F^[k] s0) i := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      show code _ = code _
      congr 1
      exact pidx_cong ask hask _ _ k ih i (by omega)
  exact ⟨F^[q] s0, fun j => key q j j.2⟩

end fix

theorem main (l t q : ℕ) (hq : q ≤ 2^(l+2*t) - 2^l)
    (ask : Fin q → (Fin q → Fin (l+2*t) → Bool) → Fin (2^(l+2*t)+1))
    (hask : ∀ j u v, (∀ i, i < j → u i = v i) → ask j u = ask j v)
    (leaf : (Fin q → Fin (l+2*t) → Bool) → Set (Fin (2^(l+2*t)+1) × Fin (l+2*t) → Bool))
    (hleaf : ∀ z s, (∀ j b, s j b = z (ask j s, b)) → z ∈ leaf s) :
    ∃ (answers : Fin q → Fin (l+2*t) → Bool) (input : Fin (2^(l+2*t)+1) × Fin (l+2*t) → Bool),
      (∀ j b, answers j b = input (ask j answers, b)) ∧
      ∀ nodes : List (Set (Fin (2^(l+2*t)+1) × Fin (l+2*t) → Bool)),
        IsRectDag (fun v : Fin (2^(l+2*t)+1) × Fin (l+2*t) => decide (2*v.2.val < l+2*t))
          (BPHP (2^(l+2*t)+1) (l+2*t)) nodes →
        (∃ R ∈ nodes, leaf answers ⊆ R) →
        ∃ small : List (Set (Fin (2^l+1) × Fin l → Bool)), small.length ≤ nodes.length ∧
          IsRectDagFor (fun v : Fin (2^l+1) × Fin l => decide (2*v.2.val < l))
            (BPHP (2^l+1) l) small := by
  classical
  have hpow : 2^l ≤ 2^(l+2*t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hO : 2^(l+2*t) - 2^l ≤ ((Finset.univ.image (liftH l t))ᶜ).card := by
    rw [Finset.card_compl]
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin l → Bool))) (f := liftH l t)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this ⊢
    omega
  obtain ⟨eO, heO⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin (2^(l+2*t) - 2^l)) (by simpa using hO)
  have hout : ∀ a α, eO a ≠ liftH l t α := by
    intro a α h
    have := heO ⟨a, rfl⟩
    simp only [Finset.coe_compl, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_compl_iff, Set.mem_range, not_exists] at this
    exact this α h.symm
  let code : ℕ → Fin (l+2*t) → Bool := fun m =>
    if h : m < 2^(l+2*t) - 2^l then eO ⟨m, h⟩ else fun _ => false
  obtain ⟨s, hs⟩ := fixpt ask hask code
  let f : Fin (2^(l+2*t)+1) → Fin (2^(l+2*t) - 2^l) ⊕ Fin (2^l+1) := fun p =>
    if h : pidx ask s p < 2^(l+2*t) - 2^l then Sum.inl ⟨_, h⟩ else Sum.inr 0
  let Q : Set (Fin (2^(l+2*t)+1)) := {p | ∃ j, ask j s = p}
  have hfQ : ∀ j, ∃ h : pidx ask s (ask j s) < 2^(l+2*t) - 2^l,
      f (ask j s) = Sum.inl ⟨_, h⟩ := by
    intro j
    obtain ⟨hm, -, -⟩ := pidx_spec ask s j
    have h1 : pidx ask s (ask j s) < 2^(l+2*t) - 2^l := by omega
    exact ⟨h1, by simp only [f, dif_pos h1]⟩
  have hinj : Set.InjOn f Q := by
    rintro _ ⟨j, rfl⟩ _ ⟨j', rfl⟩ hf
    obtain ⟨h1, e1⟩ := hfQ j
    obtain ⟨h2, e2⟩ := hfQ j'
    rw [e1, e2] at hf
    simp only [Sum.inl.injEq, Fin.mk.injEq] at hf
    obtain ⟨hm, he, -⟩ := pidx_spec ask s j
    obtain ⟨hm', he', -⟩ := pidx_spec ask s j'
    rw [← he, ← he']
    congr 1
    exact Fin.ext hf
  have hcard : Fintype.card (Fin (2^(l+2*t)+1)) =
      (Finset.univ : Finset (Fin (2^(l+2*t) - 2^l) ⊕ Fin (2^l+1))).card := by
    simp only [Fintype.card_fin, Finset.card_univ, Fintype.card_sum]
    omega
  obtain ⟨g, hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq hcard (s := Q) (f := f)
    (fun _ _ => by simp) hinj
  let τ : Fin (2^(l+2*t)+1) → Fin (2^(l+2*t) - 2^l) ⊕ Fin (2^l+1) := fun p => (g p : _)
  have hτ : Function.Injective τ := fun a b h => g.injective (Subtype.ext h)
  have hfol : ∀ y, ∀ j b, s j b = emb τ eO y (ask j s, b) := by
    intro y j b
    obtain ⟨h1, e1⟩ := hfQ j
    have ht : τ (ask j s) = Sum.inl ⟨_, h1⟩ := by
      simp only [τ]; rw [hg _ ⟨j, rfl⟩, e1]
    rw [emb_inl τ eO y _ _ ht, hs j]
    simp only [code, dif_pos h1]
  refine ⟨s, emb τ eO (fun _ => false), hfol _, ?_⟩
  rintro nodes hd ⟨R, hR, hsub⟩
  refine ⟨nodes.map (restr τ eO), by simp, restr_dag τ eO (by have := Nat.one_le_two_pow (n := l); omega)
    hτ eO.injective hout nodes hd, ?_⟩
  refine List.mem_map.2 ⟨R, hR, ?_⟩
  ext y
  simp only [Set.mem_univ, iff_true]
  exact hsub (hleaf _ _ (hfol y))

end PEqualNP.Outside.L_lib_3188

theorem PEqualNP.Outside.L_lib_3188 :
∀ l t q n : ℕ,
    let w := l + 2*t
    let P := Fin (2^w+1)
    let H := Fin w → Bool
    let V := P × Fin w
    let X := V → Bool
    let W := Fin (2^l+1) × Fin l
    let side := fun v : V => decide (2*v.2.val < w)
    let inner := fun v : W => decide (2*v.2.val < l)
    q ≤ 2^w - 2^l →
    ∀ (yes no : X → Fin 2 → Fin n),
      (∀ x y, yes (PEqualNP.Search.mix side x y) = yes x ∧
        no (PEqualNP.Search.mix side x y) = no y) →
      ∀ (ask : Fin q → (Fin q → H) → P) (axis : (Fin q → H) → Fin 2)
        (mark : (Fin q → H) → Set (Fin n)),
        (∀ j u v, (∀ i, i < j → u i = v i) → ask j u = ask j v) →
        let follows := fun (z : X) (s : Fin q → H) => ∀ j b, s j b = z (ask j s,b)
        let leaf := fun (s : Fin q → H) => {z : X |
          yes z (axis s) ∈ mark s ∧ no z (axis s) ∉ mark s}
        (∀ z s, follows z s → z ∈ leaf s) →
        ∃ (answers : Fin q → H) (input : X), follows input answers ∧
          ∀ nodes : List (Set X),
            PEqualNP.Search.IsRectDag side (PEqualNP.ProofComplexity.BPHP (2^w+1) w) nodes →
            (∃ R ∈ nodes, leaf answers ⊆ R) →
            ∃ small : List (Set (W → Bool)), small.length ≤ nodes.length ∧
              PEqualNP.Search.IsRectDagFor inner (PEqualNP.ProofComplexity.BPHP (2^l+1) l) small := by
  intro l t q n w P H V X W side inner hq yes no hmix ask axis mark hask follows leaf hleaf
  exact PEqualNP.Outside.L_lib_3188.main l t q hq ask hask leaf hleaf
