import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace PEqualNP.Outside.L_lib_25661

variable {V : Type}

abbrev Edge (V : Type) := V × V

def Closed (A : Finset (Edge V)) (U : Finset V) :=
  ∀ e ∈ A, e.1 ∈ U ↔ e.2 ∈ U

section

variable [Fintype V] [DecidableEq V]

noncomputable def cell (A : Finset (Edge V)) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ∀ U : Finset V, u ∈ U → Closed A U → v ∈ U

lemma mem_cell {A : Finset (Edge V)} {u v : V} :
    v ∈ cell A u ↔ ∀ U : Finset V, u ∈ U → Closed A U → v ∈ U := by
  classical
  simp [cell]

lemma self_cell (A : Finset (Edge V)) (u : V) : u ∈ cell A u :=
  mem_cell.mpr fun _ hu _ => hu

lemma complement_closed {A : Finset (Edge V)} {U : Finset V} (h : Closed A U) :
    Closed A Uᶜ := by
  intro e he
  simpa using not_congr (h e he)

lemma cell_eq {A : Finset (Edge V)} {u v : V} :
    v ∈ cell A u ↔ cell A v = cell A u := by
  constructor
  · intro h
    have hr : u ∈ cell A v := by
      apply mem_cell.mpr
      intro U hv hc
      by_contra hu
      exact (Finset.mem_compl.mp (mem_cell.mp h Uᶜ (Finset.mem_compl.mpr hu)
        (complement_closed hc))) hv
    ext z
    exact ⟨fun hz => mem_cell.mpr fun U hu hc => mem_cell.mp hz U (mem_cell.mp h U hu hc) hc,
      fun hz => mem_cell.mpr fun U hv hc => mem_cell.mp hz U (mem_cell.mp hr U hv hc) hc⟩
  · intro h
    rw [← h]
    exact self_cell _ _

lemma cell_closed (A : Finset (Edge V)) (u : V) : Closed A (cell A u) := by
  intro e he
  simp only [mem_cell]
  exact ⟨fun h U hu hc => (hc e he).mp (h U hu hc),
    fun h U hu hc => (hc e he).mpr (h U hu hc)⟩

end

def Own (M : Finset (Edge V)) (S : Finset V) (p : Edge V → V) :=
  (∀ e ∈ M, (p e = e.1 ∨ p e = e.2) ∧ p e ∉ S) ∧ Set.InjOn p (M : Set (Edge V))

lemma Own.restrict {D M : Finset (Edge V)} {S : Finset V} {p : Edge V → V}
    (h : Own M S p) (hd : D ⊆ M) : Own D S p :=
  ⟨fun e he => h.1 e (hd he), fun _ he _ hf => h.2 (hd he) (hd hf)⟩

section

variable [DecidableEq V]

lemma Own.addOwner {D : Finset (Edge V)} {S : Finset V} {p : Edge V → V}
    (h : Own D S p) {u : V} (hu : u ∉ S) (hf : u ∉ D.image p)
    {e : Edge V} (he : e ∉ D) (hend : u = e.1 ∨ u = e.2) :
    Own (insert e D) S (Function.update p e u) := by
  classical
  constructor
  · intro f hmem
    rcases Finset.mem_insert.mp hmem with rfl | hm
    · simpa using And.intro hend hu
    · have hn : f ≠ e := fun eq => he (eq ▸ hm)
      simpa [Function.update_of_ne hn] using h.1 f hm
  · intro a ha b hb eq
    change a ∈ insert e D at ha
    change b ∈ insert e D at hb
    by_cases h₁ : a = e <;> by_cases h₂ : b = e
    · exact h₁.trans h₂.symm
    · subst a
      simp [Function.update_of_ne h₂] at eq
      exact False.elim (hf (eq ▸ Finset.mem_image_of_mem p ((Finset.mem_insert.mp hb).resolve_left h₂)))
    · subst b
      simp [Function.update_of_ne h₁] at eq
      exact False.elim (hf (eq ▸ Finset.mem_image_of_mem p ((Finset.mem_insert.mp ha).resolve_left h₁)))
    · simp [Function.update_of_ne h₁, Function.update_of_ne h₂] at eq
      exact h.2 ((Finset.mem_insert.mp ha).resolve_left h₁) ((Finset.mem_insert.mp hb).resolve_left h₂) eq

lemma moveHole {D : Finset (Edge V)} {S : Finset V} {p : Edge V → V}
    (h : Own D S p) {u : V} (hu : u ∉ S) (hf : u ∉ D.image p)
    {e : Edge V} (he : e ∈ D) (hend : u = e.1 ∨ u = e.2) :
    ∃ p', Own D S p' ∧ p e ∉ D.image p' := by
  classical
  have hn : p e ≠ u := fun eq => hf (eq ▸ Finset.mem_image_of_mem p he)
  refine ⟨Function.update p e u, ?_, ?_⟩
  · have hh := (h.restrict (Finset.erase_subset e D)).addOwner hu
      (fun hm => hf (Finset.image_subset_image (Finset.erase_subset e D) hm))
      (Finset.notMem_erase e D) hend
    rwa [Finset.insert_erase he] at hh
  · rintro hm
    obtain ⟨f, hfm, eq⟩ := Finset.mem_image.mp hm
    by_cases hfe : f = e
    · subst f
      exact hn (by simpa using eq.symm)
    · exact hfe (h.2 hfm he (by simpa [Function.update_of_ne hfe] using eq))

end

def Optimal (E M : Finset (Edge V)) (S : Finset V) (w : Edge V → Nat) :=
  ∀ D ⊆ E, ∀ p, Own D S p → ∑ e ∈ D, w e ≤ ∑ e ∈ M, w e

lemma optimal_exists (E : Finset (Edge V)) (S : Finset V) (w : Edge V → Nat) :
    ∃ M ⊆ E, (∃ p, Own M S p) ∧ Optimal E M S w := by
  classical
  let F := E.powerset.filter fun M => ∃ p, Own M S p
  have hem : ∅ ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
    exact ⟨Prod.fst, by simp [Own, Set.InjOn]⟩
  obtain ⟨M, hm, hmax⟩ := F.exists_max_image (fun D => ∑ e ∈ D, w e) ⟨_, hem⟩
  obtain ⟨hsub, hp⟩ := Finset.mem_filter.mp hm
  exact ⟨M, Finset.mem_powerset.mp hsub, hp, fun D hD p h =>
    hmax D (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hD, p, h⟩)⟩

variable [DecidableEq V]

lemma dropLow {M : Finset (Edge V)} {S : Finset V} {w : Edge V → Nat}
    {t : Nat} {p : Edge V → V} (hp : Own M S p) {v : V}
    (hv : v ∉ (M.filter fun e => t < w e).image p) :
    ∃ D ⊆ M, v ∉ D.image p ∧ (∑ e ∈ M, w e) ≤ (∑ e ∈ D, w e) + t := by
  classical
  by_cases hm : v ∈ M.image p
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hm
    have hw : w f ≤ t := le_of_not_gt fun hh => hv
      (Finset.mem_image_of_mem p (Finset.mem_filter.mpr ⟨hf, hh⟩))
    refine ⟨M.erase f, Finset.erase_subset _ _, ?_, ?_⟩
    · intro h
      obtain ⟨e, he, eq⟩ := Finset.mem_image.mp h
      exact (Finset.mem_erase.mp he).1 (hp.2 (Finset.mem_erase.mp he).2 hf eq)
    · have hh := Finset.sum_erase_add M w hf
      omega
  · exact ⟨M, fun _ h => h, hm, Nat.le_add_right _ _⟩

variable [Fintype V]

lemma tight {E M : Finset (Edge V)} {S : Finset V} {w : Edge V → Nat}
    (hME : M ⊆ E) (opt : Optimal E M S w) {p : Edge V → V} (hp : Own M S p)
    (t : Nat) (u : V) :
    let A := E.filter fun e => t < w e
    let U := cell A u
    (∀ e ∈ A, e.1 ∈ U → e ∈ M) ∨
    ∀ v ∈ U, v ∉ S → v ∈ (M.filter fun e => t < w e).image p := by
  classical
  intro A U
  by_cases h : ∀ v ∈ U, v ∉ S → v ∈ (M.filter fun e => t < w e).image p
  · exact Or.inr h
  push Not at h
  obtain ⟨v, hv, hvs, hfree⟩ := h
  obtain ⟨D, hDM, hDfree, hcost⟩ := dropLow hp hfree
  let R := Finset.univ.filter fun z => z ∉ S ∧ ∃ q, Own D S q ∧ z ∉ D.image q
  have vr : v ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvs, p, hp.restrict hDM, hDfree⟩
  have advance : ∀ e ∈ A, ∀ z ∈ R, (z = e.1 ∨ z = e.2) →
      e ∈ D ∧ ∃ q, Own D S q ∧ q e ∈ R ∧ q e ≠ z := by
    intro e hea z hz hend
    obtain ⟨hzs, q, hq, hf⟩ := (Finset.mem_filter.mp hz).2
    have heD : e ∈ D := by
      by_contra hn
      have hbetter := opt (insert e D) (Finset.insert_subset (Finset.mem_filter.mp hea).1
        (hDM.trans hME)) _ (hq.addOwner hzs hf hn hend)
      rw [Finset.sum_insert hn] at hbetter
      have := (Finset.mem_filter.mp hea).2
      omega
    obtain ⟨q', hq', hfree'⟩ := moveHole hq hzs hf heD hend
    exact ⟨heD, q, hq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hq.1 _ heD).2, q', hq', hfree'⟩,
      fun eq => hf (eq ▸ Finset.mem_image_of_mem q heD)⟩
  have hc : Closed A R := by
    intro e he
    constructor
    · intro hz
      obtain ⟨hd, q, hq, hm, hn⟩ := advance e he _ hz (Or.inl rfl)
      rwa [((hq.1 e hd).1.resolve_left hn)] at hm
    · intro hz
      obtain ⟨hd, q, hq, hm, hn⟩ := advance e he _ hz (Or.inr rfl)
      rwa [((hq.1 e hd).1.resolve_right hn)] at hm
  left
  intro e he hU
  have same := cell_eq.mp hv
  change cell A v = U at same
  rw [← same] at hU
  exact hDM (advance e he _ (mem_cell.mp hU R vr hc) (Or.inl rfl)).1

end PEqualNP.Outside.L_lib_25661

namespace PEqualNP.Outside.L_lib_25661

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def deficit (A : Finset (Edge V)) (S : Finset V) :=
  ∑ U ∈ Finset.univ.image (cell A),
    ((A.filter (fun e => e.1 ∈ U)).card + (S ∩ U).card - U.card)

lemma localCount {A M : Finset (Edge V)} {S U : Finset V} {p : Edge V → V}
    (hp : Own M S p) (hc : Closed A U) :
    let C := A.filter fun e => e.1 ∈ U
    let B := C ∩ M
    (B.image p ⊆ U \ S) ∧ B.card = (B.image p).card ∧
    (C \ M).card = C.card - B.card := by
  classical
  intro C B
  have hinj : Set.InjOn p (B : Set _) := fun _ he _ hf =>
    hp.2 (Finset.mem_inter.mp he).2 (Finset.mem_inter.mp hf).2
  refine ⟨?_, (Finset.card_image_of_injOn hinj).symm, ?_⟩
  · intro v hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hC, hm⟩ := Finset.mem_inter.mp he
    obtain ⟨ha, hU⟩ := Finset.mem_filter.mp hC
    obtain ⟨hor, hn⟩ := hp.1 e hm
    exact Finset.mem_sdiff.mpr ⟨hor.elim (fun h => h ▸ hU) (fun h => h ▸ (hc e ha).mp hU), hn⟩
  · have hh : C \ M = C \ B := by ext; simp [B]
    rw [hh, Finset.card_sdiff_of_subset (Finset.inter_subset_left : B ⊆ C)]

lemma componentBound {A M : Finset (Edge V)} {S : Finset V} {p : Edge V → V}
    (hp : Own M S p) (u : V) :
    let U := cell A u
    let C := A.filter fun e => e.1 ∈ U
    let k := C.card + (S ∩ U).card - U.card
    k ≤ (C \ M).card ∧
    ((C ⊆ M ∨ U \ S ⊆ (C ∩ M).image p) → k = (C \ M).card) := by
  classical
  intro U C k
  obtain ⟨hsub, hcard, hloss⟩ := localCount hp (cell_closed A u)
  change (C ∩ M).image p ⊆ U \ S at hsub
  change (C ∩ M).card = _ at hcard
  change (C \ M).card = _ at hloss
  have hle := Finset.card_le_card hsub
  have hcap := Finset.card_sdiff_add_card_inter U S
  rw [Finset.inter_comm U S] at hcap
  change (C ∩ M).card = ((C ∩ M).image p).card at hcard
  change (C \ M).card = C.card - (C ∩ M).card at hloss
  dsimp only [k]
  constructor
  · omega
  · rintro (hs | hs)
    · have hh := Finset.inter_eq_left.mpr hs
      rw [hh] at hcard hloss hle
      omega
    · have hge := Finset.card_le_card hs
      omega

lemma sumLoss (A M : Finset (Edge V)) :
    (A \ M).card = ∑ U ∈ Finset.univ.image (cell A),
      ((A.filter fun e => e.1 ∈ U) \ M).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e : Edge V => cell A e.1)
    (t := Finset.univ.image (cell A)) (s := A \ M)
    (fun e _ => Finset.mem_image_of_mem _ (Finset.mem_univ e.1))]
  apply Finset.sum_congr rfl
  intro U hU
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hU
  congr 1
  ext e
  simp [cell_eq, and_assoc, and_left_comm, and_comm]

lemma deficit_le {A M : Finset (Edge V)} {S : Finset V} {p : Edge V → V}
    (hp : Own M S p) : deficit A S ≤ (A \ M).card := by
  classical
  rw [sumLoss]
  apply Finset.sum_le_sum
  intro U hU
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hU
  exact (componentBound (A := A) hp u).1

lemma deficit_eq {E M : Finset (Edge V)} {S : Finset V} {w : Edge V → Nat}
    (hME : M ⊆ E) (opt : Optimal E M S w) {p : Edge V → V} (hp : Own M S p)
    (t : Nat) :
    let A := E.filter fun e => t < w e
    deficit A S = (A \ M).card := by
  classical
  intro A
  rw [sumLoss]
  apply Finset.sum_congr rfl
  intro U hU
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hU
  apply (componentBound hp u).2
  rcases tight hME opt hp t u with hall | hfill
  · exact Or.inl fun e he => hall e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
  · right
    intro v hv
    obtain ⟨hU, hS⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (hfill v hU hS)
    obtain ⟨hm, hw⟩ := Finset.mem_filter.mp he
    have ha : e ∈ A := Finset.mem_filter.mpr ⟨hME hm, hw⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨ha,
      (hp.1 e hm).1.elim (fun eq => eq ▸ hU)
        (fun eq => (cell_closed A u e ha).mpr (eq ▸ hU))⟩, hm⟩)

end PEqualNP.Outside.L_lib_25661

namespace PEqualNP.Outside.L_lib_25661

variable {n : Nat}

noncomputable def edges (G : SimpleGraph (Fin n)) : Finset (Edge (Fin n)) := by
  classical
  exact Finset.univ.filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2

noncomputable def leaves (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u => (Finset.univ.filter fun v => G.Adj u v).card = 1

lemma edge_spec {G : SimpleGraph (Fin n)} {e : Edge (Fin n)} :
    e ∈ edges G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by classical simp [edges]

lemma leaf_unique {G : SimpleGraph (Fin n)} {u v z : Fin n} (hu : u ∈ leaves G)
    (hv : G.Adj u v) (hz : G.Adj u z) : v = z := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hu).2
  have aux : ∀ j, G.Adj u j → j = a := by
    intro j hj
    have hm := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    simpa [ha] using (show j ∈ Finset.univ.filter (fun v => G.Adj u v) from hm)
  exact (aux v hv).trans (aux z hz).symm

lemma not_leaf_pair {G : SimpleGraph (Fin n)} (hn : 3 ≤ n) (hg : G.Connected)
    {u v : Fin n} (ha : G.Adj u v) (hu : u ∈ leaves G) (hv : v ∈ leaves G) : False := by
  classical
  have all : ∀ z : Fin n, z = u ∨ z = v := by
    intro z
    have hr := (G.reachable_iff_reflTransGen u z).mp (hg u z)
    induction hr with
    | refl => exact Or.inl rfl
    | tail _ hab ih =>
      rcases ih with rfl | rfl
      · exact Or.inr (leaf_unique hu hab ha)
      · exact Or.inl (leaf_unique hv hab ha.symm)
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ {u,v} := fun z _ => by simpa using all z
  have hcard := Finset.card_le_card hsub
  have hne := ha.ne
  simp [hne] at hcard
  omega

def Legal (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n → Fin n → Nat) :=
  (∀ u v, G.Adj u v → x u v ≤ 1 ∧ 1 ≤ x u v + x v u) ∧
  (∀ u v z, G.Adj u v → G.Adj u z → v ≠ z → 1 ≤ x u v + x u z) ∧
  ∀ i ∈ leaves G, ∀ j, G.Adj i j → x i j = if i ∈ S then 1 else 0

noncomputable def single (G : SimpleGraph (Fin n)) (x : Fin n → Fin n → Nat) :=
  (edges G).filter fun e => x e.1 e.2 + x e.2 e.1 ≠ 2

def key (u v : Fin n) : Edge (Fin n) := (min u v, max u v)

lemma key_comm (u v : Fin n) : key u v = key v u := by simp [key, min_comm, max_comm]

lemma key_edge {G : SimpleGraph (Fin n)} {e : Edge (Fin n)} (he : e ∈ edges G) :
    key e.1 e.2 = e := by simp [key, min_eq_left (edge_spec.mp he).1.le,
      max_eq_right (edge_spec.mp he).1.le]

lemma single_owned {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (hs : S ⊆ leaves G)
    {x : Fin n → Fin n → Nat} (hx : Legal G S x) : ∃ p, Own (single G x) S p := by
  classical
  let p := fun e : Edge (Fin n) => if x e.1 e.2 = 0 then e.1 else e.2
  let q := fun e : Edge (Fin n) => if x e.1 e.2 = 0 then e.2 else e.1
  have aux : ∀ e ∈ single G x, G.Adj (p e) (q e) ∧ x (p e) (q e) = 0 ∧
      key (p e) (q e) = e := by
    intro e he
    obtain ⟨he, hne⟩ := Finset.mem_filter.mp he
    have ha := (edge_spec.mp he).2
    have h₁ := hx.1 _ _ ha
    have h₂ := hx.1 _ _ ha.symm
    have hk := key_edge he
    by_cases h : x e.1 e.2 = 0
    · simpa [p,q,h] using And.intro ha (And.intro h hk)
    · have h' : x e.2 e.1 = 0 := by omega
      simpa [p,q,h] using And.intro ha.symm (And.intro h' ((key_comm _ _).trans hk))
  refine ⟨p, ?_, ?_⟩
  · intro e he
    refine ⟨by simp only [p]; split <;> simp, ?_⟩
    intro h
    have hh := hx.2.2 _ (hs h) _ (aux e he).1
    simp [h, (aux e he).2.1] at hh
  · intro a ha b hb eq
    obtain ⟨h₁, z₁, k₁⟩ := aux a ha
    obtain ⟨h₂, z₂, k₂⟩ := aux b hb
    rw [← eq] at h₂ z₂ k₂
    by_cases hq : q a = q b
    · rw [← k₁, ← k₂, hq]
    · have bad := hx.2.1 _ _ _ h₁ h₂ hq
      omega

lemma key_inj (u : Fin n) : Function.Injective (key u) := by
  intro v z eq
  have h₁ := congrArg Prod.fst eq
  have h₂ := congrArg Prod.snd eq
  simp only [key, min_def, max_def] at h₁ h₂
  by_cases a : u ≤ v <;> by_cases b : u ≤ z <;> simp [a,b] at h₁ h₂ <;> omega

lemma realize {G : SimpleGraph (Fin n)} (hn : 3 ≤ n) (hg : G.Connected)
    {M : Finset (Edge (Fin n))} (hME : M ⊆ edges G) {S : Finset (Fin n)}
    {p : Edge (Fin n) → Fin n} (hp : Own M S p) :
    ∃ x, Legal G S x ∧ M ⊆ single G x := by
  classical
  let F := fun u => u ∈ leaves G ∧ u ∉ S
  let Z := fun u v => F u ∨ (¬ F v ∧ key u v ∈ M ∧ p (key u v) = u)
  let x := fun u v => if Z u v then 0 else 1
  have opposite : ∀ u v, G.Adj u v → Z u v → ¬Z v u := by
    intro u v ha h h'
    rcases h with hf | ⟨hnv, -, eq⟩ <;> rcases h' with hf' | ⟨hnu, -, eq'⟩
    · exact not_leaf_pair hn hg ha hf.1 hf'.1
    · exact hnu hf
    · exact hnv hf'
    · rw [key_comm v u] at eq'
      exact ha.ne (eq.symm.trans eq')
  refine ⟨x, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u v ha
    have h := opposite u v ha
    by_cases hz : Z u v
    · simp [x, hz, h hz]
    · simp [x, hz]
  · intro u v z hv hz hne
    have hnot : Z u v → ¬ Z u z := by
      intro h h'
      by_cases hf : F u
      · exact hne (leaf_unique hf.1 hv hz)
      · obtain ⟨-, hm, eq⟩ := h.resolve_left hf
        obtain ⟨-, hm', eq'⟩ := h'.resolve_left hf
        exact hne (key_inj u (hp.2 hm hm' (eq.trans eq'.symm)))
    by_cases h : Z u v
    · simp [x, h, hnot h]
    · simp [x, h]
  · intro u hu v _
    by_cases hs : u ∈ S
    · have h : ¬Z u v := by
        rintro (hf | ⟨-, hm, eq⟩)
        · exact hf.2 hs
        · exact (hp.1 _ hm).2 (by rw [eq]; exact hs)
      simp [x, h, hs]
    · have h : Z u v := Or.inl ⟨hu, hs⟩
      simp [x, h, hs]
  · intro e he
    have hk := key_edge (hME he)
    have hr := (key_comm e.2 e.1).trans hk
    have hor : Z e.1 e.2 ∨ Z e.2 e.1 := by
      by_cases hf : F e.1
      · exact Or.inl (Or.inl hf)
      by_cases hf' : F e.2
      · exact Or.inr (Or.inl hf')
      rcases (hp.1 _ he).1 with h | h
      · exact Or.inl (Or.inr ⟨hf', by rwa [hk], by rwa [hk]⟩)
      · exact Or.inr (Or.inr ⟨hf, by rwa [hr], by rwa [hr]⟩)
    apply Finset.mem_filter.mpr
    refine ⟨hME he, ?_⟩
    rcases hor with h | h
    · simp [x, h]; split <;> decide
    · simp [x, h]; split <;> decide

lemma layers {V : Type} [DecidableEq V] (E M : Finset (Edge V)) (w : Edge V → Nat) :
    (∑ t ∈ Finset.range (E.sup w), ((E.filter fun e => t < w e) \ M).card) =
    ∑ e ∈ E, if e ∈ M then 0 else w e := by
  classical
  let T := Finset.range (E.sup w)
  calc
    _ = ∑ t ∈ T, ∑ e ∈ E, if t < w e ∧ e ∉ M then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      have h : (E.filter fun e => t < w e) \ M = E.filter fun e => t < w e ∧ e ∉ M := by
        ext
        simp [and_assoc]
      rw [h, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ e ∈ E, ∑ t ∈ T, if t < w e ∧ e ∉ M then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases hm : e ∈ M
      · simp [hm]
      · simp only [hm, not_false_eq_true, and_true, ite_false]
        have h : T.filter (fun t => t < w e) = Finset.range (w e) := by
          ext t
          simp only [T, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
          exact fun ht => lt_of_lt_of_le ht (Finset.le_sup he)
        rw [← Finset.sum_filter, h]
        simp

noncomputable def cost (G : SimpleGraph (Fin n)) (w : Edge (Fin n) → Nat)
    (x : Fin n → Fin n → Nat) :=
  ∑ e ∈ edges G, w e * (x e.1 e.2 + x e.2 e.1)

lemma cost_layers {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {x : Fin n → Fin n → Nat}
    (hx : Legal G S x) (w : Edge (Fin n) → Nat) :
    cost G w x = (∑ e ∈ edges G, w e) + ∑ t ∈ Finset.range ((edges G).sup w),
      (((edges G).filter fun e => t < w e) \ single G x).card := by
  classical
  rw [layers, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  have ha := (edge_spec.mp he).2
  have h₁ := hx.1 _ _ ha
  have h₂ := hx.1 _ _ ha.symm
  by_cases hd : x e.1 e.2 + x e.2 e.1 = 2
  · simp [single, hd, mul_two]
  · have h : x e.1 e.2 + x e.2 e.1 = 1 := by omega
    simp [single, h, he]

lemma double_set (G : SimpleGraph (Fin n)) (w : Edge (Fin n) → Nat)
    (x : Fin n → Fin n → Nat) (t : Nat) :
    let A := (edges G).filter fun e => t < w e
    A.filter (fun e => x e.1 e.2 + x e.2 e.1 = 2) = A \ single G x := by
  classical
  ext e
  simp [single]
  tauto

lemma solution {G : SimpleGraph (Fin n)} (hn : 3 ≤ n) (hg : G.Connected)
    (w : Edge (Fin n) → Nat) (S : Finset (Fin n)) (hs : S ⊆ leaves G) :
    let W := ∑ e ∈ edges G, w e
    let active := fun t => (edges G).filter fun e => t < w e
    let levels := Finset.range ((edges G).sup w)
    let P := W + ∑ t ∈ levels, deficit (active t) S
    (∃ x, Legal G S x ∧ cost G w x = P) ∧
    ∀ x, Legal G S x → P ≤ cost G w x ∧ (cost G w x = P ↔
      ∀ t ∈ levels, ((active t).filter (fun e => x e.1 e.2 + x e.2 e.1 = 2)).card =
        deficit (active t) S) := by
  classical
  intro W active levels P
  have lower : ∀ x, Legal G S x → P ≤ cost G w x ∧ (cost G w x = P ↔
      ∀ t ∈ levels, ((active t).filter (fun e => x e.1 e.2 + x e.2 e.1 = 2)).card =
        deficit (active t) S) := by
    intro x hx
    obtain ⟨p, hp⟩ := single_owned hs hx
    have hle : ∀ t ∈ levels, deficit (active t) S ≤ (active t \ single G x).card :=
      fun _ _ => deficit_le hp
    rw [cost_layers hx]
    change W + _ ≤ W + (∑ t ∈ levels, (active t \ single G x).card) ∧
      (W + (∑ t ∈ levels, (active t \ single G x).card) = W + (∑ t ∈ levels, deficit (active t) S) ↔ _)
    refine ⟨Nat.add_le_add_left (Finset.sum_le_sum hle) _, ?_⟩
    rw [Nat.add_left_cancel_iff, eq_comm, Finset.sum_eq_sum_iff_of_le hle]
    apply forall_congr'
    intro t
    apply forall_congr'
    intro _
    rw [double_set G w x t, eq_comm]
  refine ⟨?_, lower⟩
  obtain ⟨M, hME, ⟨p, hp⟩, opt⟩ := optimal_exists (edges G) S w
  obtain ⟨x, hx, hMx⟩ := realize hn hg hME hp
  refine ⟨x, hx, le_antisymm ?_ (lower x hx).1⟩
  rw [cost_layers hx]
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro t _
  change (active t \ single G x).card ≤ deficit (active t) S
  rw [deficit_eq hME opt hp t]
  exact Finset.card_le_card (Finset.sdiff_subset_sdiff (by rfl) hMx)

end PEqualNP.Outside.L_lib_25661

open PEqualNP.Outside.L_lib_25661

theorem PEqualNP.Outside.L_lib_25661 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)), G.Connected →
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)
  let degree := fun u : Fin n => (Finset.univ.filter (fun v => G.Adj u v)).card
  let L := Finset.univ.filter (fun u => degree u = 1)
  ∀ (w : Fin n × Fin n → Nat), (∀ e ∈ E, 0 < w e) →
    let W := ∑ e ∈ E, w e
    let legal := fun (q : Nat) (h : Fin n → Nat) (x : Fin n → Fin n → Nat) =>
      (∀ u v, G.Adj u v → x u v ≤ q ∧ q ≤ x u v + x v u) ∧
      (∀ u v z, G.Adj u v → G.Adj u z → v ≠ z → q ≤ x u v + x u z) ∧
      ∀ i ∈ L, ∀ j, G.Adj i j → x i j = h i
    let fee := fun (x : Fin n → Fin n → Nat) => ∑ e ∈ E, w e * (x e.1 e.2 + x e.2 e.1)
    let deficit := fun (A : Finset (Fin n × Fin n)) (S : Finset (Fin n)) =>
      let cell := fun u : Fin n => (Finset.univ : Finset (Fin n)).filter (fun v =>
        ∀ U : Finset (Fin n), u ∈ U → (∀ f ∈ A, f.1 ∈ U ↔ f.2 ∈ U) → v ∈ U)
      ∑ U ∈ (Finset.univ : Finset (Fin n)).image cell,
        ((A.filter (fun e => e.1 ∈ U)).card + (S ∩ U).card - U.card)
    let active := fun (t : Nat) => E.filter (fun e => t < w e)
    let levels := Finset.range (E.sup w)
    ∀ S : Finset (Fin n), S ⊆ L →
      let h := fun i => if i ∈ S then 1 else 0
      let P := W + ∑ t ∈ levels, deficit (active t) S
      (∃ x, legal 1 h x ∧ fee x = P) ∧
      ∀ x, legal 1 h x → P ≤ fee x ∧ (fee x = P ↔
        ∀ t ∈ levels, ((active t).filter (fun e => x e.1 e.2 + x e.2 e.1 = 2)).card =
          deficit (active t) S)) := by
  classical
  intro n hn G hg E degree L w _ W legal fee d active levels S hs h P
  have hL : L = leaves G := by
    ext u
    simp only [L, degree, leaves, Finset.mem_filter, Finset.mem_univ, true_and]
  have hE : E = edges G := by
    ext e
    simp only [E, edges, Finset.mem_filter, Finset.mem_univ, true_and]
  have hd : d = deficit := by
    funext A S'
    simp only [d, deficit]
    congr!
    ext v
    simp [cell, Closed]
  have hleg : legal 1 h = Legal G S := by
    funext x
    dsimp only [legal, h, Legal]
    rw [hL]
    congr!
  have ha : active = fun t => (edges G).filter (fun e => t < w e) := by
    funext t
    ext e
    simp only [active, Finset.mem_filter, hE]
  have hf : fee = cost G w := by
    funext x
    simp only [fee, cost, hE]
  have hsol := solution hn hg w S (hL ▸ hs)
  dsimp only [P,W,levels]
  rw [hf, hleg, hd, ha, hE]
  convert hsol using 0
  congr!
