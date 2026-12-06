import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171532_aux

abbrev Fn (n : ℕ) := (Fin n → Bool) → Bool

def px {n : ℕ} (w : Fin n) : Fn n := fun x => x w

def Triv {n : ℕ} (h : Fn n) : Prop := (∃ b : Bool, h = fun _ => b) ∨ ∃ w : Fin n, h = px w

def Alw {n : ℕ} (f : ℕ → Fn n) (K : Finset ℕ) (j : ℕ) (h : Fn n) : Prop :=
  Triv h ∨ ∃ m ∈ K, m < j ∧ f m = h

def opA {n : ℕ} (t : Bool) (a b : Fn n) : Fn n := fun x => if t then (a x && b x) else (a x || b x)

def Valid {n : ℕ} (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ) : Prop :=
  ∀ j ∈ K, ∃ a b, Alw f K j a ∧ Alw f K j b ∧ f j = opA (o j) a b

def Top {n : ℕ} (f : ℕ → Fn n) (K : Finset ℕ) (F : Fn n) : Prop :=
  Triv F ∨ ∃ m ∈ K, f m = F

def Clean1 {n : ℕ} (f : ℕ → Fn n) (K : Finset ℕ) : Prop := ∀ i ∈ K, ¬ Alw f K i (f i)

def Clean2 {n : ℕ} (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ) (F : Fn n) : Prop :=
  ∀ i ∈ K, f i ≠ F → ∃ j ∈ K, i < j ∧ ∃ c, Alw f K j c ∧ f j = opA (o j) (f i) c

theorem opA_comm {n : ℕ} (t : Bool) (a b : Fn n) : opA t a b = opA t b a := by
  funext x; unfold opA; cases t <;> simp [Bool.and_comm, Bool.or_comm]

theorem alw_mono {n : ℕ} {f : ℕ → Fn n} {K : Finset ℕ} {j j' : ℕ} {h : Fn n} (hj : j ≤ j') :
    Alw f K j h → Alw f K j' h := by
  rintro (h1 | ⟨m, hm, hlt, he⟩)
  · exact Or.inl h1
  · exact Or.inr ⟨m, hm, by omega, he⟩

theorem kill_alw {n : ℕ} (f : ℕ → Fn n) (K D : Finset ℕ) (hD : ∀ i ∈ D, Alw f K i (f i)) :
    ∀ j h, Alw f K j h → Alw f (K \ D) j h := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rintro h (h1 | ⟨m, hm, hlt, rfl⟩)
    · exact Or.inl h1
    · by_cases hmD : m ∈ D
      · exact alw_mono (le_of_lt hlt) (ih m hlt (f m) (hD m hmD))
      · exact Or.inr ⟨m, Finset.mem_sdiff.2 ⟨hm, hmD⟩, hlt, rfl⟩

theorem kill_valid {n : ℕ} (f : ℕ → Fn n) (o : ℕ → Bool) (K D : Finset ℕ) (hv : Valid f o K)
    (hD : ∀ i ∈ D, Alw f K i (f i)) : Valid f o (K \ D) := by
  intro j hj
  obtain ⟨a, b, ha, hb, he⟩ := hv j (Finset.mem_sdiff.1 hj).1
  exact ⟨a, b, kill_alw f K D hD j a ha, kill_alw f K D hD j b hb, he⟩

theorem kill_top {n : ℕ} (f : ℕ → Fn n) (K D : Finset ℕ) (F : Fn n) (ht : Top f K F)
    (hD : ∀ i ∈ D, Alw f K i (f i)) : Top f (K \ D) F := by
  rcases ht with h1 | ⟨m, hm, rfl⟩
  · exact Or.inl h1
  · by_cases hmD : m ∈ D
    · rcases kill_alw f K D hD m (f m) (hD m hmD) with h2 | ⟨m', hm', _, he⟩
      · exact Or.inl h2
      · exact Or.inr ⟨m', hm', he⟩
    · exact Or.inr ⟨m, Finset.mem_sdiff.2 ⟨hm, hmD⟩, rfl⟩

theorem rm_useless {n : ℕ} (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ) (F : Fn n)
    (hv : Valid f o K) (ht : Top f K F) (i : ℕ) (hF : f i ≠ F)
    (hn : ¬ ∃ j ∈ K, i < j ∧ ∃ c, Alw f K j c ∧ f j = opA (o j) (f i) c) :
    Valid f o (K.erase i) ∧ Top f (K.erase i) F := by
  refine ⟨?_, ?_⟩
  · intro j hj
    have hjK := Finset.mem_of_mem_erase hj
    obtain ⟨a, b, ha, hb, he⟩ := hv j hjK
    have key : ∀ a' b', Alw f K j a' → Alw f K j b' → f j = opA (o j) a' b' →
        Alw f (K.erase i) j a' := by
      rintro a' b' (h1 | ⟨m, hm, hlt, rfl⟩) hb' he'
      · exact Or.inl h1
      · by_cases hmi : m = i
        · subst hmi
          exact absurd ⟨j, hjK, hlt, b', hb', he'⟩ hn
        · exact Or.inr ⟨m, Finset.mem_erase.2 ⟨hmi, hm⟩, hlt, rfl⟩
    exact ⟨a, b, key a b ha hb he, key b a hb ha (by rw [he, opA_comm]), he⟩
  · rcases ht with h1 | ⟨m, hm, rfl⟩
    · exact Or.inl h1
    · refine Or.inr ⟨m, Finset.mem_erase.2 ⟨fun h => hF (h ▸ rfl), hm⟩, rfl⟩

def rs {n : ℕ} (Z : Finset (Fin n)) (c : Fin n → Bool) (x : Fin n → Bool) : Fin n → Bool :=
  fun w => if w ∈ Z then c w else x w

def rf {n : ℕ} (f : ℕ → Fn n) (Z : Finset (Fin n)) (c : Fin n → Bool) : ℕ → Fn n :=
  fun i x => f i (rs Z c x)

theorem triv_rs {n : ℕ} (Z : Finset (Fin n)) (c : Fin n → Bool) (h : Fn n) (ht : Triv h) :
    Triv (fun x => h (rs Z c x)) := by
  rcases ht with ⟨b, rfl⟩ | ⟨w, rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · by_cases hw : w ∈ Z
    · exact Or.inl ⟨c w, by funext x; simp [px, rs, hw]⟩
    · exact Or.inr ⟨w, by funext x; simp [px, rs, hw]⟩

theorem alw_rs {n : ℕ} (f : ℕ → Fn n) (K : Finset ℕ) (Z : Finset (Fin n)) (c : Fin n → Bool)
    (j : ℕ) (h : Fn n) : Alw f K j h → Alw (rf f Z c) K j (fun x => h (rs Z c x)) := by
  rintro (h1 | ⟨m, hm, hlt, rfl⟩)
  · exact Or.inl (triv_rs Z c _ h1)
  · exact Or.inr ⟨m, hm, hlt, rfl⟩

theorem valid_rs {n : ℕ} (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ) (Z : Finset (Fin n))
    (c : Fin n → Bool) (hv : Valid f o K) : Valid (rf f Z c) o K := by
  intro j hj
  obtain ⟨a, b, ha, hb, he⟩ := hv j hj
  refine ⟨fun x => a (rs Z c x), fun x => b (rs Z c x), alw_rs f K Z c j a ha,
    alw_rs f K Z c j b hb, ?_⟩
  funext x
  simp only [rf, he, opA]

theorem top_rs {n : ℕ} (f : ℕ → Fn n) (K : Finset ℕ) (Z : Finset (Fin n)) (c : Fin n → Bool)
    (F : Fn n) (ht : Top f K F) : Top (rf f Z c) K (fun x => F (rs Z c x)) := by
  rcases ht with h1 | ⟨m, hm, rfl⟩
  · exact Or.inl (triv_rs Z c _ h1)
  · exact Or.inr ⟨m, hm, rfl⟩

def setF {n : ℕ} (t : Bool) (S : Finset (Fin n)) : Fn n :=
  fun x => if t then decide (∀ v ∈ S, x v = true) else decide (∃ v ∈ S, x v = true)

theorem setF_single {n : ℕ} (t : Bool) (w : Fin n) : setF t {w} = px w := by
  funext x; cases t <;> cases h : x w <;> simp [setF, px, h]

theorem opA_setF {n : ℕ} (t : Bool) (S T : Finset (Fin n)) :
    opA t (setF t S) (setF t T) = setF t (S ∪ T) := by
  funext x
  apply Bool.eq_iff_iff.2
  cases t
  · simp only [opA, setF, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
      Finset.mem_union]
    constructor
    · rintro (⟨v, hv, hx⟩ | ⟨v, hv, hx⟩)
      · exact ⟨v, Or.inl hv, hx⟩
      · exact ⟨v, Or.inr hv, hx⟩
    · rintro ⟨v, hv | hv, hx⟩
      · exact Or.inl ⟨v, hv, hx⟩
      · exact Or.inr ⟨v, hv, hx⟩
  · simp only [opA, setF, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ v (hv | hv)
      · exact h1 v hv
      · exact h2 v hv
    · intro h
      exact ⟨fun v hv => h v (Or.inl hv), fun v hv => h v (Or.inr hv)⟩

theorem nconst_op {n : ℕ} (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ) (hc : Clean1 f K)
    (j : ℕ) (hj : j ∈ K) (a b : Fn n) (hb : Alw f K j b) (he : f j = opA (o j) a b) :
    ¬ ∃ c : Bool, a = fun _ => c := by
  rintro ⟨c, rfl⟩
  apply hc j hj
  cases hoj : o j <;> cases c
  · have : f j = b := by funext x; rw [he]; simp [opA, hoj]
    rw [this]; exact hb
  · exact Or.inl (Or.inl ⟨true, by funext x; rw [he]; simp [opA, hoj]⟩)
  · exact Or.inl (Or.inl ⟨false, by funext x; rw [he]; simp [opA, hoj]⟩)
  · have : f j = b := by funext x; rw [he]; simp [opA, hoj]
    rw [this]; exact hb

theorem first_set {n : ℕ} (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ) (hv : Valid f o K)
    (hc : Clean1 f K) (t : Bool) :
    ∀ j ∈ K, (∀ i ∈ K, i ≤ j → o i = t) → ∃ S : Finset (Fin n), 2 ≤ S.card ∧ f j = setF t S := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj hall
  obtain ⟨a, b, ha, hb, he⟩ := hv j hj
  have hoj : o j = t := hall j hj le_rfl
  have opnd : ∀ a', Alw f K j a' → (¬ ∃ c : Bool, a' = fun _ => c) →
      ∃ S : Finset (Fin n), S.Nonempty ∧ a' = setF t S := by
    rintro a' ((⟨c, rfl⟩ | ⟨w, rfl⟩) | ⟨m, hm, hlt, rfl⟩) hnc
    · exact absurd ⟨c, rfl⟩ hnc
    · exact ⟨{w}, Finset.singleton_nonempty w, (setF_single t w).symm⟩
    · obtain ⟨S, hS, hfS⟩ := ih m hlt hm (fun i hi hle => hall i hi (le_trans hle (le_of_lt hlt)))
      exact ⟨S, Finset.card_pos.1 (by omega), hfS⟩
  obtain ⟨Sa, hSa, rfl⟩ := opnd a ha (nconst_op f o K hc j hj a b hb he)
  obtain ⟨Sb, hSb, rfl⟩ := opnd b hb (nconst_op f o K hc j hj b _ ha (by rw [he, opA_comm]))
  refine ⟨Sa ∪ Sb, ?_, by rw [he, hoj, opA_setF]⟩
  by_contra hlt
  have h1 : 0 < (Sa ∪ Sb).card := Finset.card_pos.2 (hSa.mono Finset.subset_union_left)
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (show (Sa ∪ Sb).card = 1 by omega)
  exact hc j hj (Or.inl (Or.inr ⟨w, by rw [he, hoj, opA_setF, hw, setF_single]⟩))

theorem chain {n : ℕ} (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ) (F : Fn n)
    (hc2 : Clean2 f o K F) (Z : Finset (Fin n)) (c : Fin n → Bool) (β : Bool)
    (e0 : ℕ) (he0 : e0 ∈ K) (hz : rf f Z c e0 = fun _ => β)
    (hF : (fun x => F (rs Z c x)) ≠ fun _ => β) :
    ∃ r ∈ K, e0 < r ∧ o r = β ∧ Alw (rf f Z c) K r (rf f Z c r) := by
  classical
  let Zs := K.filter (fun e => rf f Z c e = fun _ => β)
  have hne : Zs.Nonempty := ⟨e0, Finset.mem_filter.2 ⟨he0, hz⟩⟩
  let z := Zs.max' hne
  have hzm : z ∈ Zs := Finset.max'_mem Zs hne
  have hzK : z ∈ K := (Finset.mem_filter.1 hzm).1
  have hzc : rf f Z c z = fun _ => β := (Finset.mem_filter.1 hzm).2
  have he0z : e0 ≤ z := Finset.le_max' Zs e0 (Finset.mem_filter.2 ⟨he0, hz⟩)
  have hfz : f z ≠ F := by
    intro h; apply hF; rw [← hzc]; funext x; simp only [rf, h]
  obtain ⟨r, hr, hzr, cc, hcc, hre⟩ := hc2 z hzK hfz
  have hrv : rf f Z c r = opA (o r) (fun _ => β) (fun x => cc (rs Z c x)) := by
    funext x
    have h1 : f z (rs Z c x) = β := congrFun hzc x
    simp only [rf, hre, opA, h1]
  cases hor : (o r == β)
  · exfalso
    have hor' : o r = !β := by cases h : o r <;> cases β <;> simp_all
    have hmem : r ∈ Zs := by
      refine Finset.mem_filter.2 ⟨hr, ?_⟩
      rw [hrv, hor']; funext x; cases β <;> simp [opA]
    have := Finset.le_max' Zs r hmem
    omega
  · have hor' : o r = β := by simpa using hor
    refine ⟨r, hr, by omega, hor', ?_⟩
    have : rf f Z c r = fun x => cc (rs Z c x) := by
      rw [hrv, hor']; funext x; cases β <;> simp [opA]
    rw [this]
    exact alw_rs f K Z c r cc hcc

theorem c4 {n : ℕ} (G : SimpleGraph (Fin n))
    (hg : ∀ (v : Fin n) (c : G.Walk v v), c.IsCycle → 5 ≤ c.length)
    (a b c d : Fin n) (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have hab := G.ne_of_adj h1
  have hbc := G.ne_of_adj h2
  have hcd := G.ne_of_adj h3
  have hda := G.ne_of_adj h4
  let w : G.Walk a a := .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · simp only [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil]
      refine ⟨?_, ?_, ?_, ?_, List.nodup_nil⟩ <;> simp_all [eq_comm]
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
      simp_all [eq_comm]
  have := hg a w hw
  simp [w] at this

open Classical in
noncomputable def nb {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => G.Adj p u)

theorem mem_nb {n : ℕ} (G : SimpleGraph (Fin n)) (p u : Fin n) : u ∈ nb G p ↔ G.Adj p u := by
  unfold nb; simp

theorem nb_card {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) :
    (G.neighborSet p).ncard = (nb G p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u
  rw [Finset.mem_coe, mem_nb, SimpleGraph.mem_neighborSet]

def dl {n : ℕ} (G : SimpleGraph (Fin n)) (Z : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ u ∉ Z ∧ v ∉ Z
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.ne_of_adj h.1 rfl⟩

theorem dl_le {n : ℕ} (G : SimpleGraph (Fin n)) (Z : Finset (Fin n)) : dl G Z ≤ G :=
  fun _ _ h => h.1

theorem edge_count {n : ℕ} (G : SimpleGraph (Fin n)) (y : Fin n) :
    G.edgeSet.ncard ≤ (dl G {y}).edgeSet.ncard + (nb G y).card := by
  have hsub : G.edgeSet ⊆ (dl G {y}).edgeSet ∪ (((nb G y).image (fun u => s(y, u)) : Finset _) : Set (Sym2 (Fin n))) := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      by_cases ha : a = y
      · subst ha
        right
        rw [Finset.coe_image, Set.mem_image]
        exact ⟨b, (mem_nb G a b).2 he, rfl⟩
      · by_cases hb : b = y
        · subst hb
          right
          rw [Finset.coe_image, Set.mem_image]
          exact ⟨a, (mem_nb G b a).2 he.symm, Sym2.eq_swap⟩
        · left
          rw [SimpleGraph.mem_edgeSet]
          exact ⟨he, by simpa using ha, by simpa using hb⟩
  calc G.edgeSet.ncard ≤ ((dl G {y}).edgeSet ∪ (((nb G y).image (fun u => s(y, u)) : Finset _) : Set (Sym2 (Fin n)))).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (dl G {y}).edgeSet.ncard + (((nb G y).image (fun u => s(y, u)) : Finset _) : Set (Sym2 (Fin n))).ncard :=
        Set.ncard_union_le _ _
    _ ≤ (dl G {y}).edgeSet.ncard + (nb G y).card := by
        rw [Set.ncard_coe_finset]
        exact Nat.add_le_add_left Finset.card_image_le _

theorem girth_dl {n : ℕ} (G : SimpleGraph (Fin n)) (Z : Finset (Fin n))
    (hg : ∀ (v : Fin n) (c : G.Walk v v), c.IsCycle → 5 ≤ c.length) :
    ∀ (v : Fin n) (c : (dl G Z).Walk v v), c.IsCycle → 5 ≤ c.length := by
  intro v c hc
  have := hg v (c.mapLe (dl_le G Z)) (hc.mapLe (dl_le G Z))
  simpa using this

inductive Tn {n : ℕ} (f : ℕ → Fn n) (K : Finset ℕ) (d : ℕ) (y : Fin n) (ca cb : ℕ → Fn n) :
    ℕ → Prop
  | ap (e : ℕ) : e ∈ K → e ≠ d → ca e = px y → Tn f K d y ca cb e
  | am (e m : ℕ) : e ∈ K → e ≠ d → m < e → Tn f K d y ca cb m → f m = ca e → Tn f K d y ca cb e
  | bp (e : ℕ) : e ∈ K → e ≠ d → cb e = px y → Tn f K d y ca cb e
  | bm (e m : ℕ) : e ∈ K → e ≠ d → m < e → Tn f K d y ca cb m → f m = cb e → Tn f K d y ca cb e

theorem tn_iff {n : ℕ} (f : ℕ → Fn n) (K : Finset ℕ) (d : ℕ) (y : Fin n) (ca cb : ℕ → Fn n)
    (e : ℕ) : Tn f K d y ca cb e ↔ e ∈ K ∧ e ≠ d ∧
      ((ca e = px y ∨ ∃ m, m < e ∧ Tn f K d y ca cb m ∧ f m = ca e) ∨
        (cb e = px y ∨ ∃ m, m < e ∧ Tn f K d y ca cb m ∧ f m = cb e)) := by
  constructor
  · intro h
    cases h with
    | ap _ h1 h2 h3 => exact ⟨h1, h2, Or.inl (Or.inl h3)⟩
    | am _ m h1 h2 h3 h4 h5 => exact ⟨h1, h2, Or.inl (Or.inr ⟨m, h3, h4, h5⟩)⟩
    | bp _ h1 h2 h3 => exact ⟨h1, h2, Or.inr (Or.inl h3)⟩
    | bm _ m h1 h2 h3 h4 h5 => exact ⟨h1, h2, Or.inr (Or.inr ⟨m, h3, h4, h5⟩)⟩
  · rintro ⟨h1, h2, (h3 | ⟨m, h3, h4, h5⟩) | (h3 | ⟨m, h3, h4, h5⟩)⟩
    · exact Tn.ap e h1 h2 h3
    · exact Tn.am e m h1 h2 h3 h4 h5
    · exact Tn.bp e h1 h2 h3
    · exact Tn.bm e m h1 h2 h3 h4 h5

theorem choose_ex {n : ℕ} (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ) (hv : Valid f o K) :
    ∃ ca cb : ℕ → Fn n, ∀ j ∈ K, Alw f K j (ca j) ∧ Alw f K j (cb j) ∧
      f j = opA (o j) (ca j) (cb j) := by
  have h : ∀ j, ∃ a b : Fn n, j ∈ K → Alw f K j a ∧ Alw f K j b ∧ f j = opA (o j) a b := by
    intro j
    by_cases hj : j ∈ K
    · obtain ⟨a, b, h⟩ := hv j hj
      exact ⟨a, b, fun _ => h⟩
    · exact ⟨fun _ => false, fun _ => false, fun h => absurd h hj⟩
  choose ca cb hc using h
  exact ⟨ca, cb, hc⟩

theorem absorb (β a b : Bool) (h : a = β ∨ b = β) : (if (!β) = true then (a && b) else (a || b)) = β := by
  cases β <;> cases a <;> cases b <;> simp_all

theorem pass (β b : Bool) : (if β = true then (β && b) else (β || b)) = b := by
  cases β <;> cases b <;> rfl

theorem taint_val {n : ℕ} (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ) (d : ℕ) (y : Fin n)
    (ca cb : ℕ → Fn n)
    (hc : ∀ j ∈ K, Alw f K j (ca j) ∧ Alw f K j (cb j) ∧ f j = opA (o j) (ca j) (cb j))
    (β : Bool) (B : ℕ) (hB : ∀ e, e < B → Tn f K d y ca cb e → o e = !β) :
    ∀ e, e < B → Tn f K d y ca cb e → ∀ x : Fin n → Bool, x y = β → f e x = β := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro heB ht x hx
  have hoe := hB e heB ht
  obtain ⟨heK, _, hor⟩ := (tn_iff f K d y ca cb e).1 ht
  have hfe := (hc e heK).2.2
  have hval : ca e x = β ∨ cb e x = β := by
    rcases hor with (h1 | ⟨m, hm, htm, hfm⟩) | (h1 | ⟨m, hm, htm, hfm⟩)
    · left; rw [h1]; exact hx
    · left; rw [← hfm]; exact ih m hm (by omega) htm x hx
    · right; rw [h1]; exact hx
    · right; rw [← hfm]; exact ih m hm (by omega) htm x hx
  rw [hfe]
  simp only [opA, hoe]
  exact absorb β _ _ hval

theorem taint_kill {n : ℕ} (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ) (d : ℕ) (y : Fin n)
    (ca cb : ℕ → Fn n)
    (hc : ∀ j ∈ K, Alw f K j (ca j) ∧ Alw f K j (cb j) ∧ f j = opA (o j) (ca j) (cb j))
    (β : Bool) (Z : Finset (Fin n)) (c : Fin n → Bool) (hσ : ∀ x, rs Z c x y = β)
    (hex : ∃ e, Tn f K d y ca cb e ∧ o e = β) :
    ∃ e ∈ K, e ≠ d ∧ o e = β ∧ Alw (rf f Z c) K e (rf f Z c e) := by
  classical
  have hspec := Nat.find_spec hex
  have hmin : ∀ m, m < Nat.find hex → Tn f K d y ca cb m → o m = !β := by
    intro m hm ht
    have := Nat.find_min hex hm
    cases h : o m <;> cases β <;> simp_all
  have hval := taint_val f o K d y ca cb hc β (Nat.find hex) hmin
  obtain ⟨ht, hoe⟩ := hspec
  obtain ⟨heK, hed, hor⟩ := (tn_iff f K d y ca cb _).1 ht
  refine ⟨Nat.find hex, heK, hed, hoe, ?_⟩
  obtain ⟨hca, hcb, hfe⟩ := hc _ heK
  rcases hor with hA | hB
  · have hv : ∀ x, ca (Nat.find hex) (rs Z c x) = β := by
      intro x
      rcases hA with h1 | ⟨m, hm, htm, hfm⟩
      · rw [h1]; exact hσ x
      · rw [← hfm]; exact hval m hm htm _ (hσ x)
    have : rf f Z c (Nat.find hex) = fun x => cb (Nat.find hex) (rs Z c x) := by
      funext x
      simp only [rf, hfe, opA, hoe, hv x]
      exact pass β _
    rw [this]
    exact alw_rs f K Z c _ _ hcb
  · have hv : ∀ x, cb (Nat.find hex) (rs Z c x) = β := by
      intro x
      rcases hB with h1 | ⟨m, hm, htm, hfm⟩
      · rw [h1]; exact hσ x
      · rw [← hfm]; exact hval m hm htm _ (hσ x)
    have : rf f Z c (Nat.find hex) = fun x => ca (Nat.find hex) (rs Z c x) := by
      funext x
      simp only [rf, hfe, opA, hoe, hv x]
      cases β <;> cases ca (Nat.find hex) (rs Z c x) <;> rfl
    rw [this]
    exact alw_rs f K Z c _ _ hca

theorem taint_inv {n : ℕ} (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ) (d : ℕ) (y : Fin n)
    (ca cb : ℕ → Fn n)
    (hc : ∀ j ∈ K, Alw f K j (ca j) ∧ Alw f K j (cb j) ∧ f j = opA (o j) (ca j) (cb j)) :
    ∀ e ∈ K, ¬ Tn f K d y ca cb e → ∀ x x' : Fin n → Bool, (∀ w, w ≠ y → x w = x' w) →
      f d x = f d x' → f e x = f e x' := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro heK hnt x x' hxx hd
  by_cases hed : e = d
  · subst hed; exact hd
  obtain ⟨hca, hcb, hfe⟩ := hc e heK
  have hop : ∀ a, Alw f K e a → ¬ (a = px y ∨ ∃ m, m < e ∧ Tn f K d y ca cb m ∧ f m = a) →
      a x = a x' := by
    rintro a ((⟨b, rfl⟩ | ⟨w, rfl⟩) | ⟨m, hm, hlt, rfl⟩) hna
    · rfl
    · by_cases hw : w = y
      · subst hw; exact absurd (Or.inl rfl) hna
      · exact hxx w hw
    · have hnm : ¬ Tn f K d y ca cb m := fun ht => hna (Or.inr ⟨m, hlt, ht, rfl⟩)
      exact ih m hlt hm hnm x x' hxx hd
  have h1 := hop (ca e) hca (fun h => hnt ((tn_iff f K d y ca cb e).2 ⟨heK, hed, Or.inl h⟩))
  have h2 := hop (cb e) hcb (fun h => hnt ((tn_iff f K d y ca cb e).2 ⟨heK, hed, Or.inr h⟩))
  rw [hfe]
  simp only [opA, h1, h2]

noncomputable def fG {n : ℕ} (G : SimpleGraph (Fin n)) : Fn n :=
  fun x => @ite _ (∃ u v, G.Adj u v ∧ x u = true ∧ x v = true) (Classical.propDecidable _) true false

theorem fG_true {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Bool) :
    fG G x = true ↔ ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true := by
  unfold fG
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

def pt {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool := fun w => decide (w ∈ S)

theorem fG_pt {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    fG G (pt S) = true ↔ ∃ u ∈ S, ∃ v ∈ S, G.Adj u v := by
  rw [fG_true]
  simp only [pt, decide_eq_true_eq]
  constructor
  · rintro ⟨u, v, h, hu, hv⟩; exact ⟨u, hu, v, hv, h⟩
  · rintro ⟨u, hu, v, hv, h⟩; exact ⟨u, v, h, hu, hv⟩

theorem fG_single {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n) : fG G (pt {w}) = false := by
  rw [← Bool.not_eq_true, fG_pt]
  rintro ⟨u, hu, v, hv, h⟩
  rw [Finset.mem_singleton] at hu hv
  subst hu hv
  exact G.ne_of_adj h rfl

theorem fG_adj {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (u v : Fin n)
    (hu : u ∈ S) (hv : v ∈ S) (h : G.Adj u v) : fG G (pt S) = true :=
  (fG_pt G S).2 ⟨u, hu, v, hv, h⟩

theorem fG_pair {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) (h : fG G (pt {a, b}) = true) :
    G.Adj a b := by
  obtain ⟨u, hu, v, hv, huv⟩ := (fG_pt G _).1 h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl (G.ne_of_adj huv)
  · exact huv
  · exact huv.symm
  · exact absurd rfl (G.ne_of_adj huv)

theorem fG_ntriv {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n} (h : G.Adj u v) :
    ¬ Triv (fG G) := by
  rintro (⟨b, hb⟩ | ⟨w, hw⟩)
  · have h1 : fG G (pt {u, v}) = true := fG_adj G _ u v (by simp) (by simp) h
    have h2 := fG_single G u
    rw [hb] at h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  · have h2 := fG_single G w
    rw [hw] at h2
    simp [px, pt] at h2

theorem fG_rs {n : ℕ} (G : SimpleGraph (Fin n)) (Z : Finset (Fin n)) (c : Fin n → Bool)
    (hZ : ∀ u v, G.Adj u v → u ∈ Z → c u = true → v ∈ Z ∧ c v = false) (x : Fin n → Bool) :
    fG G (rs Z c x) = fG (dl G Z) x := by
  rw [Bool.eq_iff_iff, fG_true, fG_true]
  constructor
  · rintro ⟨u, v, h, hu, hv⟩
    have hu' : u ∉ Z := by
      intro huZ
      have hcu : c u = true := by simpa [rs, huZ] using hu
      obtain ⟨hvZ, hcv⟩ := hZ u v h huZ hcu
      simp [rs, hvZ, hcv] at hv
    have hv' : v ∉ Z := by
      intro hvZ
      have hcv : c v = true := by simpa [rs, hvZ] using hv
      obtain ⟨huZ, hcu⟩ := hZ v u h.symm hvZ hcv
      simp [rs, huZ, hcu] at hu
    refine ⟨u, v, ⟨h, hu', hv'⟩, ?_, ?_⟩
    · simpa [rs, hu'] using hu
    · simpa [rs, hv'] using hv
  · rintro ⟨u, v, ⟨h, hu', hv'⟩, hu, hv⟩
    refine ⟨u, v, h, ?_, ?_⟩
    · simpa [rs, hu'] using hu
    · simpa [rs, hv'] using hv

def Cov {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ i j, G.Adj i j → i ∈ T ∨ j ∈ T

def Girth5 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (v : Fin n) (c : G.Walk v v), c.IsCycle → 5 ≤ c.length

theorem cov_union {n : ℕ} (G : SimpleGraph (Fin n)) (Z W T : Finset (Fin n))
    (hW : ∀ i j, G.Adj i j → (i ∈ Z ∨ j ∈ Z) → i ∈ W ∨ j ∈ W) (hT : Cov (dl G Z) T) :
    Cov G (T ∪ W) := by
  intro i j h
  by_cases hz : i ∈ Z ∨ j ∈ Z
  · rcases hW i j h hz with h1 | h1
    · exact Or.inl (Finset.mem_union_right _ h1)
    · exact Or.inr (Finset.mem_union_right _ h1)
  · rw [not_or] at hz
    rcases hT i j ⟨h, hz.1, hz.2⟩ with h1 | h1
    · exact Or.inl (Finset.mem_union_left _ h1)
    · exact Or.inr (Finset.mem_union_left _ h1)

theorem nb_dl {n : ℕ} (G : SimpleGraph (Fin n)) (Z : Finset (Fin n)) (v : Fin n) :
    (nb (dl G Z) v).card ≤ (nb G v).card := by
  apply Finset.card_le_card
  intro u hu
  rw [mem_nb] at hu ⊢
  exact hu.1

theorem setF_pt_or {n : ℕ} (S T : Finset (Fin n)) :
    setF false S (pt T) = decide (∃ v ∈ S, v ∈ T) := by
  simp [setF, pt]

theorem setF_pt_and {n : ℕ} (S T : Finset (Fin n)) :
    setF true S (pt T) = decide (∀ v ∈ S, v ∈ T) := by
  simp [setF, pt]

theorem pt_ins {n : ℕ} (y : Fin n) (T : Finset (Fin n)) :
    ∀ w, w ≠ y → pt (insert y T) w = pt T w := by
  intro w hw
  simp [pt, hw]

theorem setF_rs_true {n : ℕ} (S Z : Finset (Fin n)) (c : Fin n → Bool) (p : Fin n) (hp : p ∈ S)
    (hpz : p ∈ Z) (hcp : c p = true) (x : Fin n → Bool) : setF false S (rs Z c x) = true := by
  simp only [setF, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  exact ⟨p, hp, by simp [rs, hpz, hcp]⟩

theorem setF_rs_false {n : ℕ} (S : Finset (Fin n)) (y : Fin n) (hy : y ∈ S)
    (x : Fin n → Bool) : setF true S (rs {y} (fun _ => false) x) = false := by
  simp only [setF, ↓reduceIte, decide_eq_false_iff_not, not_forall]
  exact ⟨y, hy, by simp [rs]⟩

theorem c3 {n : ℕ} (G : SimpleGraph (Fin n)) (hg : Girth5 G) (a b c : Fin n)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c a) : False := by
  have hab := G.ne_of_adj h1
  have hbc := G.ne_of_adj h2
  have hca := G.ne_of_adj h3
  let w : G.Walk a a := .cons h1 (.cons h2 (.cons h3 .nil))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · simp only [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil]
      refine ⟨?_, ?_, ?_, List.nodup_nil⟩ <;> simp_all [eq_comm]
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
      simp_all [eq_comm]
  have := hg a w hw
  simp [w] at this

theorem taint_or {n : ℕ} (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ) (hv : Valid f o K)
    (F : Fn n) (m : ℕ) (hm : m ∈ K) (hfm : f m = F) (d : ℕ) (y : Fin n) (β : Bool)
    (Z : Finset (Fin n)) (c : Fin n → Bool) (hσ : ∀ x, rs Z c x y = β)
    (x0 : Fin n → Bool) (hx0 : x0 y = β) (hF0 : F x0 ≠ β) :
    (∃ e ∈ K, e ≠ d ∧ o e = β ∧ Alw (rf f Z c) K e (rf f Z c e)) ∨
    (∀ x x' : Fin n → Bool, (∀ w, w ≠ y → x w = x' w) → f d x = f d x' → F x = F x') := by
  obtain ⟨ca, cb, hc⟩ := choose_ex f o K hv
  by_cases hex : ∃ e, Tn f K d y ca cb e ∧ o e = β
  · exact Or.inl (taint_kill f o K d y ca cb hc β Z c hσ hex)
  · right
    have hB : ∀ e, e < m + 1 → Tn f K d y ca cb e → o e = !β := by
      intro e _ hte
      have h2 : o e ≠ β := fun h => hex ⟨e, hte, h⟩
      cases β <;> simpa using h2
    have hnt : ¬ Tn f K d y ca cb m := by
      intro ht
      apply hF0
      rw [← hfm]
      exact taint_val f o K d y ca cb hc β (m + 1) hB m (Nat.lt_succ_self m) ht x0 hx0
    intro x x' hxx hd
    rw [← hfm]
    exact taint_inv f o K d y ca cb hc m hm hnt x x' hxx hd

theorem kill_pass {n : ℕ} (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ) (g : ℕ) (a b : Fn n)
    (hb : Alw f K g b) (he : f g = opA (o g) a b) (Z : Finset (Fin n)) (c : Fin n → Bool)
    (ha : ∀ x, a (rs Z c x) = o g) : Alw (rf f Z c) K g (rf f Z c g) := by
  have : rf f Z c g = fun x => b (rs Z c x) := by
    funext x
    simp only [rf, he, opA, ha x]
    exact pass (o g) _
  rw [this]
  exact alw_rs f K Z c g b hb

theorem kill_const {n : ℕ} (f : ℕ → Fn n) (K : Finset ℕ) (g : ℕ) (Z : Finset (Fin n))
    (c : Fin n → Bool) (β : Bool) (h : rf f Z c g = fun _ => β) :
    Alw (rf f Z c) K g (rf f Z c g) :=
  Or.inl (Or.inl ⟨β, h⟩)

theorem first_ops {n : ℕ} (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ) (hv : Valid f o K)
    (hc : Clean1 f K) (t : Bool) (g : ℕ) (hg : g ∈ K) (hog : o g = t)
    (hmin : ∀ i ∈ K, i < g → o i = !t) :
    ∃ A B : Finset (Fin n), A.Nonempty ∧ B.Nonempty ∧ Alw f K g (setF (!t) A) ∧
      Alw f K g (setF (!t) B) ∧ f g = opA t (setF (!t) A) (setF (!t) B) := by
  obtain ⟨a, b, ha, hb, he⟩ := hv g hg
  have opnd : ∀ a', Alw f K g a' → (¬ ∃ c : Bool, a' = fun _ => c) →
      ∃ S : Finset (Fin n), S.Nonempty ∧ a' = setF (!t) S := by
    rintro a' ((⟨c, rfl⟩ | ⟨w, rfl⟩) | ⟨m, hm, hlt, rfl⟩) hnc
    · exact absurd ⟨c, rfl⟩ hnc
    · exact ⟨{w}, Finset.singleton_nonempty w, (setF_single (!t) w).symm⟩
    · obtain ⟨S, hS, hfS⟩ := first_set f o K hv hc (!t) m hm
        (fun i hi hle => hmin i hi (lt_of_le_of_lt hle hlt))
      exact ⟨S, Finset.card_pos.1 (by omega), hfS⟩
  obtain ⟨A, hA, rfl⟩ := opnd a ha (nconst_op f o K hc g hg a b hb he)
  obtain ⟨B, hB, rfl⟩ := opnd b hb (nconst_op f o K hc g hg b _ ha (by rw [he, opA_comm]))
  exact ⟨A, B, hA, hB, ha, hb, by rw [he, hog]⟩

theorem exists_op {n : ℕ} (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ) (hv : Valid f o K)
    (hc : Clean1 f K) (F : Fn n) (ht : Top f K F) (hnt : ¬ Triv F) (t : Bool)
    (hF : ∀ S : Finset (Fin n), 2 ≤ S.card → F ≠ setF (!t) S) :
    (K.filter (fun i => o i = t)).Nonempty := by
  by_contra hne
  rcases ht with h1 | ⟨m, hm, hfm⟩
  · exact hnt h1
  · obtain ⟨S, hS, hfS⟩ := first_set f o K hv hc (!t) m hm (fun i hi _ => by
      have h2 : o i ≠ t := fun h => hne ⟨i, Finset.mem_filter.2 ⟨hi, h⟩⟩
      cases t <;> simpa using h2)
    exact hF S hS (by rw [← hfm, hfS])

theorem first_gate (o : ℕ → Bool) (K : Finset ℕ) (t : Bool)
    (hne : (K.filter (fun i => o i = t)).Nonempty) :
    ∃ g ∈ K, o g = t ∧ ∀ i ∈ K, i < g → o i = !t := by
  refine ⟨(K.filter (fun i => o i = t)).min' hne,
    (Finset.mem_filter.1 (Finset.min'_mem _ hne)).1,
    (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, ?_⟩
  intro i hi hlt
  have h2 : o i ≠ t := fun h =>
    absurd (Finset.min'_le _ i (Finset.mem_filter.2 ⟨hi, h⟩)) (not_le.2 hlt)
  cases t <;> simpa using h2

theorem fG_zero {n : ℕ} (G : SimpleGraph (Fin n)) : fG G (fun _ => false) = false := by
  rw [← Bool.not_eq_true, fG_true]
  rintro ⟨u, v, _, hu, _⟩
  exact Bool.false_ne_true hu

theorem fG_ne_or {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (hS : 2 ≤ S.card) :
    fG G ≠ setF false S := by
  intro h
  obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have h1 := fG_single G s
  rw [h, setF_pt_or, decide_eq_false_iff_not] at h1
  exact h1 ⟨s, hs, Finset.mem_singleton_self s⟩

theorem fG_ne_and {n : ℕ} (G : SimpleGraph (Fin n)) (hE : 2 ≤ G.edgeSet.ncard)
    (S : Finset (Fin n)) (hS : 2 ≤ S.card) : fG G ≠ setF true S := by
  intro h
  obtain ⟨s1, hs1, s2, hs2, h12⟩ := Finset.one_lt_card.1 (show 1 < S.card by omega)
  have hsub : G.edgeSet ⊆ {s(s1, s2)} := by
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      have h1 : fG G (pt {u, v}) = true := fG_adj G _ u v (by simp) (by simp) he
      rw [h, setF_pt_and, decide_eq_true_eq] at h1
      have a1 := h1 s1 hs1
      have a2 := h1 s2 hs2
      simp only [Finset.mem_insert, Finset.mem_singleton] at a1 a2
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl
      · exact absurd rfl h12
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl h12
  have := Set.ncard_le_ncard hsub (Set.finite_singleton _)
  rw [Set.ncard_singleton] at this
  omega

theorem pick2 {n : ℕ} (K : Finset ℕ) (o : ℕ → Bool) (t : Bool) (P : ℕ → Prop)
    (W : Finset (Fin n)) (hW : W.card ≤ 2) (g r : ℕ) (hg : g ∈ K) (hr : r ∈ K) (hog : o g = t)
    (hor : o r = t) (hgr : g ≠ r) (hPg : P g) (hPr : P r) :
    ∃ D : Finset ℕ, D ⊆ K.filter (fun i => o i = t) ∧ W.card ≤ D.card ∧ D.Nonempty ∧
      ∀ i ∈ D, P i := by
  refine ⟨{g, r}, ?_, ?_, ⟨g, Finset.mem_insert_self g _⟩, ?_⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Finset.mem_filter.2 ⟨hg, hog⟩
    · exact Finset.mem_filter.2 ⟨hr, hor⟩
  · rw [Finset.card_pair_eq_two_iff.2 hgr]; exact hW
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hPg
    · exact hPr

theorem pick1 {n : ℕ} (K : Finset ℕ) (o : ℕ → Bool) (t : Bool) (P : ℕ → Prop)
    (W : Finset (Fin n)) (hW : W.card ≤ 1) (g : ℕ) (hg : g ∈ K) (hog : o g = t) (hPg : P g) :
    ∃ D : Finset ℕ, D ⊆ K.filter (fun i => o i = t) ∧ W.card ≤ D.card ∧ D.Nonempty ∧
      ∀ i ∈ D, P i := by
  refine ⟨{g}, ?_, by rw [Finset.card_singleton]; exact hW, Finset.singleton_nonempty g, ?_⟩
  · intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    exact Finset.mem_filter.2 ⟨hg, hog⟩
  · intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    exact hPg

theorem rp_hZ {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) :
    ∀ u v, G.Adj u v → u ∈ insert p (nb G p) → (fun w => decide (w = p)) u = true →
      v ∈ insert p (nb G p) ∧ (fun w => decide (w = p)) v = false := by
  intro u v h _ hu
  simp only [decide_eq_true_eq] at hu
  subst hu
  refine ⟨Finset.mem_insert_of_mem ((mem_nb G _ v).2 h), ?_⟩
  simp only [decide_eq_false_iff_not]
  exact fun hv => G.ne_of_adj h hv.symm

theorem rp_hW {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) :
    ∀ i j, G.Adj i j → (i ∈ insert p (nb G p) ∨ j ∈ insert p (nb G p)) →
      i ∈ nb G p ∨ j ∈ nb G p := by
  intro i j h hz
  rcases hz with hi | hj
  · rcases Finset.mem_insert.1 hi with rfl | hi
    · exact Or.inr ((mem_nb G _ j).2 h)
    · exact Or.inl hi
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact Or.inl ((mem_nb G _ i).2 h.symm)
    · exact Or.inr hj

theorem setF_or_hit {n : ℕ} (S T : Finset (Fin n)) (v : Fin n) (hS : v ∈ S) (hT : v ∈ T) :
    setF false S (pt T) = true := by
  rw [setF_pt_or, decide_eq_true_eq]
  exact ⟨v, hS, hT⟩

theorem and_inv {n : ℕ} (G : SimpleGraph (Fin n)) (hg : Girth5 G) (A B : Finset (Fin n))
    (hAB : ∀ v ∈ A, v ∉ B) (p a' q1 q2 : Fin n) (hp : p ∈ A) (ha' : a' ∈ A) (hpa : p ≠ a')
    (hq1 : G.Adj p q1) (hq2 : G.Adj p q2) (hq : q1 ≠ q2)
    (hinv : ∀ x x' : Fin n → Bool, (∀ w, w ≠ p → x w = x' w) →
      (setF false A x && setF false B x) = (setF false A x' && setF false B x') →
      fG G x = fG G x') : False := by
  have inB : ∀ q, G.Adj p q → q ∈ B := by
    intro q hpq
    by_contra hqB
    have hb1 : setF false B (pt {p, q}) = false := by
      rw [setF_pt_or, decide_eq_false_iff_not]
      rintro ⟨v, hvB, hv⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hAB _ hp hvB
      · exact hqB hvB
    have hb2 : setF false B (pt {q}) = false := by
      rw [setF_pt_or, decide_eq_false_iff_not]
      rintro ⟨v, hvB, hv⟩
      rw [Finset.mem_singleton] at hv
      subst hv
      exact hqB hvB
    have h := hinv (pt {p, q}) (pt {q}) (pt_ins p {q})
      (by rw [hb1, hb2, Bool.and_false, Bool.and_false])
    rw [fG_adj G _ p q (by simp) (by simp) hpq, fG_single] at h
    exact absurd h (by decide)
  have adj : ∀ q, G.Adj p q → G.Adj q a' := by
    intro q hpq
    have hqB := inB q hpq
    have h := hinv (pt {p, q, a'}) (pt {q, a'}) (pt_ins p {q, a'})
      (by rw [setF_or_hit A {p, q, a'} p hp (by simp), setF_or_hit B {p, q, a'} q hqB (by simp),
        setF_or_hit A {q, a'} a' ha' (by simp), setF_or_hit B {q, a'} q hqB (by simp)])
    rw [fG_adj G {p, q, a'} p q (by simp) (by simp) hpq] at h
    exact fG_pair G q a' h.symm
  exact c4 G hg p q1 a' q2 hq1 (adj q1 hq1) (adj q2 hq2).symm hq2.symm hpa hq

theorem or_inv2 {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n))
    (y a' q : Fin n) (hy : y ∈ A) (hyB : y ∉ B) (ha' : a' ∈ A) (hya : y ≠ a')
    (hq : G.Adj y q) (hqa : q ≠ a')
    (hinv : ∀ x x' : Fin n → Bool, (∀ w, w ≠ y → x w = x' w) →
      (setF true A x || setF true B x) = (setF true A x' || setF true B x') →
      fG G x = fG G x') : False := by
  have hA1 : setF true A (pt {y, q}) = false := by
    rw [setF_pt_and, decide_eq_false_iff_not]
    intro h
    have := h a' ha'
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h1 | h1
    · exact hya h1.symm
    · exact hqa h1.symm
  have hA2 : setF true A (pt {q}) = false := by
    rw [setF_pt_and, decide_eq_false_iff_not]
    intro h
    have := h y hy
    rw [Finset.mem_singleton] at this
    exact G.ne_of_adj hq this
  have hB : setF true B (pt {y, q}) = setF true B (pt {q}) := by
    rw [setF_pt_and, setF_pt_and, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro h w hw
      have := h w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with h1 | h1
      · subst h1; exact absurd hw hyB
      · exact h1
    · intro h w hw
      exact Finset.mem_insert_of_mem (h w hw)
  have h := hinv (pt {y, q}) (pt {q}) (pt_ins y {q}) (by rw [hA1, hA2, hB])
  rw [fG_adj G {y, q} y q (by simp) (by simp) hq, fG_single] at h
  exact absurd h (by decide)

theorem or_inv3 {n : ℕ} (G : SimpleGraph (Fin n)) (hg : Girth5 G) (u v q1 q2 : Fin n)
    (huv : u ≠ v) (hq1 : G.Adj u q1) (hq2 : G.Adj u q2) (hq : q1 ≠ q2)
    (hinv : ∀ x x' : Fin n → Bool, (∀ w, w ≠ u → x w = x' w) →
      (px u x || px v x) = (px u x' || px v x') → fG G x = fG G x') : False := by
  have adj : ∀ q, G.Adj u q → q ≠ v → G.Adj q v := by
    intro q huq _
    have h := hinv (pt {u, q, v}) (pt {q, v}) (pt_ins u {q, v}) (by simp [px, pt])
    rw [fG_adj G {u, q, v} u q (by simp) (by simp) huq] at h
    exact fG_pair G q v h.symm
  by_cases h1 : q1 = v
  · have h2 : q2 ≠ v := fun h => hq (h1.trans h.symm)
    subst h1
    exact c3 G hg u q2 q1 hq2 (adj q2 hq2 h2) hq1.symm
  · by_cases h2 : q2 = v
    · subst h2
      exact c3 G hg u q1 q2 hq1 (adj q1 hq1 h1) hq2.symm
    · exact c4 G hg u q1 v q2 hq1 (adj q1 hq1 h1) (adj q2 hq2 h2).symm hq2.symm huv hq

theorem opA_t {n : ℕ} (a b : Fn n) (x : Fin n → Bool) : opA true a b x = (a x && b x) := rfl

theorem opA_f {n : ℕ} (a b : Fn n) (x : Fin n → Bool) : opA false a b x = (a x || b x) := rfl

theorem edge_of_ncard {n : ℕ} (G : SimpleGraph (Fin n)) (h : 1 ≤ G.edgeSet.ncard) :
    ∃ u v, G.Adj u v := by
  obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (show G.edgeSet.ncard ≠ 0 by omega)
  induction e using Sym2.ind with
  | h u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    exact ⟨u, v, he⟩

theorem and_step {n : ℕ} (G : SimpleGraph (Fin n)) (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ)
    (hv : Valid f o K) (ht : Top f K (fG G)) (hc : Clean1 f K) (hc2 : Clean2 f o K (fG G))
    (hd : ∀ v, (nb G v).card ≤ 2) (hg : Girth5 G) (u0 v0 : Fin n) (he0 : G.Adj u0 v0) :
    ∃ (Z : Finset (Fin n)) (c : Fin n → Bool) (D : Finset ℕ) (W : Finset (Fin n)),
      D ⊆ K.filter (fun i => o i = true) ∧ W.card ≤ D.card ∧ D.Nonempty ∧
      (∀ i ∈ D, Alw (rf f Z c) K i (rf f Z c i)) ∧
      (∀ u v, G.Adj u v → u ∈ Z → c u = true → v ∈ Z ∧ c v = false) ∧
      (∀ i j, G.Adj i j → (i ∈ Z ∨ j ∈ Z) → i ∈ W ∨ j ∈ W) := by
  have hnt := fG_ntriv G he0
  obtain ⟨m, hm, hfm⟩ : ∃ m ∈ K, f m = fG G := by
    rcases ht with h1 | h1
    · exact absurd h1 hnt
    · exact h1
  obtain ⟨g, hgK, hog, hmin⟩ := first_gate o K true
    (exists_op f o K hv hc (fG G) ht hnt true (fun S hS => fG_ne_or G S hS))
  obtain ⟨A, B, hA, hB, hAa, hBa, hfg⟩ := first_ops f o K hv hc true g hgK hog hmin
  have hfg' : f g = opA (o g) (setF false A) (setF false B) := by rw [hog]; exact hfg
  have hBa' : Alw f K g (setF false B) := hBa
  by_cases h1 : A.card = 1 ∨ B.card = 1
  · obtain ⟨v, hz⟩ : ∃ v, rf f {v} (fun _ => false) g = fun _ => false := by
      rcases h1 with h1 | h1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
        refine ⟨v, ?_⟩
        funext x
        simp [rf, hfg', hog, opA_t, setF_single, px, rs]
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
        refine ⟨v, ?_⟩
        funext x
        simp [rf, hfg', hog, opA_t, setF_single, px, rs]
    refine ⟨{v}, fun _ => false, {g}, {v}, ?_, ?_, Finset.singleton_nonempty g, ?_, ?_, ?_⟩
    · intro i hi
      rw [Finset.mem_singleton] at hi
      subst hi
      exact Finset.mem_filter.2 ⟨hgK, hog⟩
    · simp
    · intro i hi
      rw [Finset.mem_singleton] at hi
      subst hi
      exact kill_const f K i {v} _ false hz
    · intro u w _ _ hu
      exact absurd hu (by simp)
    · intro i j _ h
      exact h
  have hA2 : 2 ≤ A.card := by have := Finset.card_pos.2 hA; omega
  suffices hs : ∃ p : Fin n, ∃ D : Finset ℕ, D ⊆ K.filter (fun i => o i = true) ∧
      (nb G p).card ≤ D.card ∧ D.Nonempty ∧
      ∀ i ∈ D, Alw (rf f (insert p (nb G p)) (fun w => decide (w = p))) K i
        (rf f (insert p (nb G p)) (fun w => decide (w = p)) i) by
    obtain ⟨p, D, h1, h2, h3, h4⟩ := hs
    exact ⟨insert p (nb G p), fun w => decide (w = p), D, nb G p, h1, h2, h3, h4, rp_hZ G p,
      rp_hW G p⟩
  have hkg : ∀ p ∈ A, Alw (rf f (insert p (nb G p)) (fun w => decide (w = p))) K g
      (rf f (insert p (nb G p)) (fun w => decide (w = p)) g) := by
    intro p hp
    exact kill_pass f o K g (setF false A) (setF false B) hBa' hfg' _ _ (fun x => by
      rw [hog]
      exact setF_rs_true A _ _ p hp (Finset.mem_insert_self p (nb G p)) (by simp) x)
  by_cases h2a : ∃ p ∈ A, p ∈ B
  · obtain ⟨p, hpA, hpB⟩ := h2a
    have hz : rf f (insert p (nb G p)) (fun w => decide (w = p)) g = fun _ => true := by
      funext x
      have e1 := setF_rs_true A (insert p (nb G p)) (fun w => decide (w = p)) p hpA
        (Finset.mem_insert_self p (nb G p)) (by simp) x
      have e2 := setF_rs_true B (insert p (nb G p)) (fun w => decide (w = p)) p hpB
        (Finset.mem_insert_self p (nb G p)) (by simp) x
      simp only [rf, hfg', hog, opA_t, e1, e2, Bool.and_self]
    have hF : (fun x => fG G (rs (insert p (nb G p)) (fun w => decide (w = p)) x)) ≠
        fun _ => true := by
      intro h
      have h2 : fG G (rs (insert p (nb G p)) (fun w => decide (w = p)) (fun _ => false)) =
        true := congrFun h (fun _ => false)
      rw [fG_rs G _ _ (rp_hZ G p), fG_zero] at h2
      exact Bool.false_ne_true h2
    obtain ⟨r, hrK, hgr, hor, hkr⟩ := chain f o K (fG G) hc2 _ _ true g hgK hz hF
    exact ⟨p, pick2 K o true (fun i => Alw (rf f (insert p (nb G p)) (fun w => decide (w = p))) K i
      (rf f (insert p (nb G p)) (fun w => decide (w = p)) i)) (nb G p) (hd p) g r hgK hrK hog hor
      (Nat.ne_of_lt hgr) (kill_const f K g _ _ true hz) hkr⟩
  · have hAB : ∀ v ∈ A, v ∉ B := fun v hvA hvB => h2a ⟨v, hvA, hvB⟩
    obtain ⟨p, hp, a', ha', hpa⟩ := Finset.one_lt_card.1 (show 1 < A.card by omega)
    by_cases hdeg : (nb G p).card ≤ 1
    · exact ⟨p, pick1 K o true (fun i => Alw (rf f (insert p (nb G p)) (fun w => decide (w = p))) K i
        (rf f (insert p (nb G p)) (fun w => decide (w = p)) i)) (nb G p) hdeg g hgK hog (hkg p hp)⟩
    · have hσ : ∀ x, rs (insert p (nb G p)) (fun w => decide (w = p)) x p = true := by
        intro x
        simp [rs]
      rcases taint_or f o K hv (fG G) m hm hfm g p true _ _ hσ (pt {p}) (by simp [pt])
          (by rw [fG_single]; decide) with ⟨e, heK, heg, hoe, hke⟩ | hinv
      · exact ⟨p, pick2 K o true (fun i => Alw (rf f (insert p (nb G p))
          (fun w => decide (w = p))) K i (rf f (insert p (nb G p)) (fun w => decide (w = p)) i))
          (nb G p) (hd p) g e hgK heK hog hoe (Ne.symm heg) (hkg p hp) hke⟩
      · exfalso
        obtain ⟨q1, hq1, q2, hq2, hq⟩ := Finset.one_lt_card.1 (show 1 < (nb G p).card by omega)
        rw [mem_nb] at hq1 hq2
        exact and_inv G hg A B hAB p a' q1 q2 hp ha' hpa hq1 hq2 hq
          (fun x x' hxx h => hinv x x' hxx (by rw [hfg', hog, opA_t, opA_t]; exact h))

theorem or_case2 {n : ℕ} (G : SimpleGraph (Fin n)) (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ)
    (hv : Valid f o K) (m : ℕ) (hm : m ∈ K) (hfm : f m = fG G)
    (hd : ∀ v, (nb G v).card ≤ 2) (hE : ∀ y, ∃ u v, G.Adj u v ∧ u ≠ y ∧ v ≠ y)
    (h : ℕ) (hK : h ∈ K) (hoh : o h = false) (A B : Finset (Fin n)) (hA2 : 2 ≤ A.card)
    (hAB : ∀ v ∈ A, v ∉ B) (hBa : Alw f K h (setF true B))
    (hfh : f h = opA false (setF true A) (setF true B)) :
    ∃ (y : Fin n) (D : Finset ℕ), D ⊆ K.filter (fun i => o i = false) ∧
      (nb G y).card ≤ D.card ∧ D.Nonempty ∧
      ∀ i ∈ D, Alw (rf f {y} (fun _ => false)) K i (rf f {y} (fun _ => false) i) := by
  obtain ⟨y, hy, a', ha', hya⟩ := Finset.one_lt_card.1 (show 1 < A.card by omega)
  have hkh : Alw (rf f {y} (fun _ => false)) K h (rf f {y} (fun _ => false) h) :=
    kill_pass f o K h (setF true A) (setF true B) hBa (by rw [hoh]; exact hfh) _ _
      (fun x => by rw [hoh]; exact setF_rs_false A y hy x)
  refine ⟨y, ?_⟩
  by_cases hdeg : (nb G y).card ≤ 1
  · exact pick1 K o false (fun i => Alw (rf f {y} (fun _ => false)) K i
      (rf f {y} (fun _ => false) i)) (nb G y) hdeg h hK hoh hkh
  · obtain ⟨u, v, huv, hu, hv'⟩ := hE y
    have hσ : ∀ x, rs {y} (fun _ => false) x y = false := by
      intro x
      simp [rs]
    rcases taint_or f o K hv (fG G) m hm hfm h y false {y} (fun _ => false) hσ (pt {u, v})
        (by simp [pt, Ne.symm hu, Ne.symm hv'])
        (by rw [fG_adj G {u, v} u v (by simp) (by simp) huv]; decide)
      with ⟨e, heK, heh, hoe, hke⟩ | hinv
    · exact pick2 K o false (fun i => Alw (rf f {y} (fun _ => false)) K i
        (rf f {y} (fun _ => false) i)) (nb G y) (hd y) h e hK heK hoh hoe (Ne.symm heh) hkh hke
    · exfalso
      obtain ⟨q1, hq1, q2, hq2, hq⟩ := Finset.one_lt_card.1 (show 1 < (nb G y).card by omega)
      rw [mem_nb] at hq1 hq2
      have hinv' : ∀ x x' : Fin n → Bool, (∀ w, w ≠ y → x w = x' w) →
          (setF true A x || setF true B x) = (setF true A x' || setF true B x') →
          fG G x = fG G x' :=
        fun x x' hxx h' => hinv x x' hxx (by rw [hfh, opA_f, opA_f]; exact h')
      by_cases hq1a : q1 = a'
      · have hq2a : q2 ≠ a' := fun h' => hq (hq1a.trans h'.symm)
        exact or_inv2 G A B y a' q2 hy (hAB y hy) ha' hya hq2 hq2a hinv'
      · exact or_inv2 G A B y a' q1 hy (hAB y hy) ha' hya hq1 hq1a hinv'

theorem or_case3 {n : ℕ} (G : SimpleGraph (Fin n)) (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ)
    (hv : Valid f o K) (m : ℕ) (hm : m ∈ K) (hfm : f m = fG G)
    (hd : ∀ v, (nb G v).card ≤ 2) (hg : Girth5 G) (hE : ∀ y, ∃ u v, G.Adj u v ∧ u ≠ y ∧ v ≠ y)
    (h : ℕ) (hK : h ∈ K) (hoh : o h = false) (u v : Fin n) (huv : u ≠ v)
    (hBa : Alw f K h (px v)) (hfh : f h = opA false (px u) (px v)) :
    ∃ (y : Fin n) (D : Finset ℕ), D ⊆ K.filter (fun i => o i = false) ∧
      (nb G y).card ≤ D.card ∧ D.Nonempty ∧
      ∀ i ∈ D, Alw (rf f {y} (fun _ => false)) K i (rf f {y} (fun _ => false) i) := by
  have hkh : Alw (rf f {u} (fun _ => false)) K h (rf f {u} (fun _ => false) h) :=
    kill_pass f o K h (px u) (px v) hBa (by rw [hoh]; exact hfh) _ _
      (fun x => by rw [hoh]; simp [px, rs])
  refine ⟨u, ?_⟩
  by_cases hdeg : (nb G u).card ≤ 1
  · exact pick1 K o false (fun i => Alw (rf f {u} (fun _ => false)) K i
      (rf f {u} (fun _ => false) i)) (nb G u) hdeg h hK hoh hkh
  · obtain ⟨a, b, hab, ha, hb⟩ := hE u
    have hσ : ∀ x, rs {u} (fun _ => false) x u = false := by
      intro x
      simp [rs]
    rcases taint_or f o K hv (fG G) m hm hfm h u false {u} (fun _ => false) hσ (pt {a, b})
        (by simp [pt, Ne.symm ha, Ne.symm hb])
        (by rw [fG_adj G {a, b} a b (by simp) (by simp) hab]; decide)
      with ⟨e, heK, heh, hoe, hke⟩ | hinv
    · exact pick2 K o false (fun i => Alw (rf f {u} (fun _ => false)) K i
        (rf f {u} (fun _ => false) i)) (nb G u) (hd u) h e hK heK hoh hoe (Ne.symm heh) hkh hke
    · exfalso
      obtain ⟨q1, hq1, q2, hq2, hq⟩ := Finset.one_lt_card.1 (show 1 < (nb G u).card by omega)
      rw [mem_nb] at hq1 hq2
      exact or_inv3 G hg u v q1 q2 huv hq1 hq2 hq
        (fun x x' hxx h' => hinv x x' hxx (by rw [hfh, opA_f, opA_f]; exact h'))

theorem or_step {n : ℕ} (G : SimpleGraph (Fin n)) (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ)
    (hv : Valid f o K) (ht : Top f K (fG G)) (hc : Clean1 f K) (hc2 : Clean2 f o K (fG G))
    (hd : ∀ v, (nb G v).card ≤ 2) (hg : Girth5 G) (hE2 : 2 ≤ G.edgeSet.ncard)
    (hE : ∀ y, ∃ u v, G.Adj u v ∧ u ≠ y ∧ v ≠ y) :
    ∃ (y : Fin n) (D : Finset ℕ), D ⊆ K.filter (fun i => o i = false) ∧
      (nb G y).card ≤ D.card ∧ D.Nonempty ∧
      ∀ i ∈ D, Alw (rf f {y} (fun _ => false)) K i (rf f {y} (fun _ => false) i) := by
  obtain ⟨u0, v0, he0⟩ := edge_of_ncard G (by omega)
  have hnt := fG_ntriv G he0
  obtain ⟨m, hm, hfm⟩ : ∃ m ∈ K, f m = fG G := by
    rcases ht with h1 | h1
    · exact absurd h1 hnt
    · exact h1
  obtain ⟨h, hK, hoh, hmin⟩ := first_gate o K false
    (exists_op f o K hv hc (fG G) ht hnt false (fun S hS => fG_ne_and G hE2 S hS))
  obtain ⟨A, B, hA, hB, hAa, hBa, hfh⟩ := first_ops f o K hv hc false h hK hoh hmin
  have hfh' : f h = opA false (setF true A) (setF true B) := hfh
  have hAa' : Alw f K h (setF true A) := hAa
  have hBa' : Alw f K h (setF true B) := hBa
  by_cases h2a : ∃ y ∈ A, y ∈ B
  · obtain ⟨y, hyA, hyB⟩ := h2a
    have hz : rf f {y} (fun _ => false) h = fun _ => false := by
      funext x
      simp only [rf, hfh', opA_f, setF_rs_false A y hyA x, setF_rs_false B y hyB x, Bool.or_self]
    have hZ : ∀ u v, G.Adj u v → u ∈ ({y} : Finset (Fin n)) →
        (fun (_ : Fin n) => false) u = true →
        v ∈ ({y} : Finset (Fin n)) ∧ (fun (_ : Fin n) => false) v = false :=
      fun _ _ _ _ hc' => absurd hc' (by simp)
    have hF : (fun x => fG G (rs {y} (fun _ => false) x)) ≠ fun _ => false := by
      intro hh
      obtain ⟨u, v, huv, hu, hv'⟩ := hE y
      have h2 : fG G (rs {y} (fun _ => false) (pt {u, v})) = false := congrFun hh (pt {u, v})
      rw [fG_rs G {y} (fun _ => false) hZ, fG_adj (dl G {y}) {u, v} u v (by simp) (by simp)
        ⟨huv, by simpa using hu, by simpa using hv'⟩] at h2
      exact absurd h2 (by decide)
    obtain ⟨r, hrK, hhr, hor, hkr⟩ := chain f o K (fG G) hc2 {y} (fun _ => false) false h hK hz hF
    exact ⟨y, pick2 K o false (fun i => Alw (rf f {y} (fun _ => false)) K i
      (rf f {y} (fun _ => false) i)) (nb G y) (hd y) h r hK hrK hoh hor (Nat.ne_of_lt hhr)
      (kill_const f K h _ _ false hz) hkr⟩
  · have hAB : ∀ v ∈ A, v ∉ B := fun v hvA hvB => h2a ⟨v, hvA, hvB⟩
    by_cases hA2 : 2 ≤ A.card
    · exact or_case2 G f o K hv m hm hfm hd hE h hK hoh A B hA2 hAB hBa' hfh'
    · by_cases hB2 : 2 ≤ B.card
      · exact or_case2 G f o K hv m hm hfm hd hE h hK hoh B A hB2
          (fun v hvB hvA => hAB v hvA hvB) hAa' (by rw [hfh', opA_comm])
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.1
          (show A.card = 1 by have := Finset.card_pos.2 hA; omega)
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.1
          (show B.card = 1 by have := Finset.card_pos.2 hB; omega)
        have huv : u ≠ v := fun h' =>
          hAB u (Finset.mem_singleton_self u) (by rw [h']; exact Finset.mem_singleton_self v)
        simp only [setF_single] at hBa' hfh'
        exact or_case3 G f o K hv m hm hfm hd hg hE h hK hoh u v huv hBa' hfh'

theorem card_kill (K D : Finset ℕ) (o : ℕ → Bool) (b : Bool)
    (hD : D ⊆ K.filter (fun i => o i = b)) :
    (K.filter (fun i => o i = b)).card = ((K \ D).filter (fun i => o i = b)).card + D.card := by
  have h1 : (K \ D).filter (fun i => o i = b) = K.filter (fun i => o i = b) \ D := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [h1, Finset.card_sdiff_add_card_eq_card hD]

theorem card_lt_kill (K D : Finset ℕ) (o : ℕ → Bool) (b : Bool)
    (hD : D ⊆ K.filter (fun i => o i = b)) (hne : D.Nonempty) : (K \ D).card < K.card := by
  have hDK : D ⊆ K := fun i hi => (Finset.mem_filter.1 (hD hi)).1
  have h1 := Finset.card_sdiff_add_card_eq_card hDK
  have h2 := Finset.card_pos.2 hne
  omega

theorem clean1_or {n : ℕ} (f : ℕ → Fn n) (K : Finset ℕ) (hc : ¬ Clean1 f K) :
    ∃ i ∈ K, Alw f K i (f i) := by
  by_contra hno
  exact hc (fun i hi hal => hno ⟨i, hi, hal⟩)

theorem clean2_or {n : ℕ} (f : ℕ → Fn n) (o : ℕ → Bool) (K : Finset ℕ) (F : Fn n)
    (hc : ¬ Clean2 f o K F) :
    ∃ i ∈ K, f i ≠ F ∧ ¬ ∃ j ∈ K, i < j ∧ ∃ c, Alw f K j c ∧ f j = opA (o j) (f i) c := by
  by_contra hno
  apply hc
  intro i hi hfi
  by_contra hj
  exact hno ⟨i, hi, hfi, hj⟩

theorem kill1 {n : ℕ} (f : ℕ → Fn n) (K : Finset ℕ) (i : ℕ) (hal : Alw f K i (f i)) :
    ∀ j ∈ ({i} : Finset ℕ), Alw f K j (f j) := by
  intro j hj
  rw [Finset.mem_singleton] at hj
  subst hj
  exact hal

theorem card_sd1 (K : Finset ℕ) (i : ℕ) (hi : i ∈ K) : (K \ {i}).card + 1 = K.card := by
  have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.2 hi)
  rw [Finset.card_singleton] at this
  exact this

theorem and_half {n : ℕ} (N : ℕ) : ∀ (K : Finset ℕ) (f : ℕ → Fn n) (o : ℕ → Bool)
    (G : SimpleGraph (Fin n)) (k : ℕ), K.card ≤ N → Valid f o K → Top f K (fG G) →
    (∀ v, (nb G v).card ≤ 2) → Girth5 G → (∀ T, Cov G T → k ≤ T.card) →
    k ≤ (K.filter (fun i => o i = true)).card := by
  induction N with
  | zero =>
    intro K f o G k hK hv ht hd hg hk
    by_cases hE : ∃ u v, G.Adj u v
    · obtain ⟨u, v, huv⟩ := hE
      exfalso
      rcases ht with h1 | ⟨m, hm, _⟩
      · exact fG_ntriv G huv h1
      · have := Finset.card_pos.2 ⟨m, hm⟩
        omega
    · have := hk ∅ (fun i j h => absurd ⟨i, j, h⟩ hE)
      rw [Finset.card_empty] at this
      omega
  | succ N ih =>
    intro K f o G k hK hv ht hd hg hk
    by_cases hE : ∃ u v, G.Adj u v
    swap
    · have := hk ∅ (fun i j h => absurd ⟨i, j, h⟩ hE)
      rw [Finset.card_empty] at this
      omega
    obtain ⟨u0, v0, he0⟩ := hE
    by_cases hc1 : Clean1 f K
    swap
    · obtain ⟨i, hi, hal⟩ := clean1_or f K hc1
      have h1 := ih (K \ {i}) f o G k (by have := card_sd1 K i hi; omega)
        (kill_valid f o K {i} hv (kill1 f K i hal)) (kill_top f K {i} _ ht (kill1 f K i hal))
        hd hg hk
      exact le_trans h1 (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
    by_cases hc2 : Clean2 f o K (fG G)
    swap
    · obtain ⟨i, hi, hfi, hn⟩ := clean2_or f o K (fG G) hc2
      obtain ⟨hv', ht'⟩ := rm_useless f o K (fG G) hv ht i hfi hn
      have h1 := ih (K.erase i) f o G k (by have := Finset.card_erase_of_mem hi; omega)
        hv' ht' hd hg hk
      exact le_trans h1
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _)))
    obtain ⟨Z, c, D, W, hDs, hWD, hDn, hDk, hZ, hW⟩ := and_step G f o K hv ht hc1 hc2 hd hg u0 v0 he0
    have hv' := kill_valid (rf f Z c) o K D (valid_rs f o K Z c hv) hDk
    have ht' : Top (rf f Z c) (K \ D) (fG (dl G Z)) := by
      have h1 := top_rs f K Z c (fG G) ht
      have h2 : (fun x => fG G (rs Z c x)) = fG (dl G Z) := funext (fG_rs G Z c hZ)
      rw [h2] at h1
      exact kill_top _ K D _ h1 hDk
    have hd' : ∀ v, (nb (dl G Z) v).card ≤ 2 := fun v => le_trans (nb_dl G Z v) (hd v)
    have hg' : Girth5 (dl G Z) := girth_dl G Z hg
    have hk' : ∀ T, Cov (dl G Z) T → k - D.card ≤ T.card := by
      intro T hT
      have h1 := hk (T ∪ W) (cov_union G Z W T hW hT)
      have h2 := Finset.card_union_le T W
      omega
    have h1 := ih (K \ D) (rf f Z c) o (dl G Z) (k - D.card)
      (by have := card_lt_kill K D o true hDs hDn; omega) hv' ht' hd' hg' hk'
    have h2 := card_kill K D o true hDs
    omega

theorem or_half {n : ℕ} (N : ℕ) : ∀ (K : Finset ℕ) (f : ℕ → Fn n) (o : ℕ → Bool)
    (G : SimpleGraph (Fin n)), K.card ≤ N → Valid f o K → Top f K (fG G) →
    (∀ v, (nb G v).card ≤ 2) → Girth5 G →
    G.edgeSet.ncard ≤ (K.filter (fun i => o i = false)).card + 1 := by
  induction N with
  | zero =>
    intro K f o G hK hv ht hd hg
    by_contra hlt
    obtain ⟨u, v, huv⟩ := edge_of_ncard G (by omega)
    rcases ht with h1 | ⟨m, hm, _⟩
    · exact fG_ntriv G huv h1
    · have := Finset.card_pos.2 ⟨m, hm⟩
      omega
  | succ N ih =>
    intro K f o G hK hv ht hd hg
    by_cases hE1 : G.edgeSet.ncard ≤ 1
    · omega
    obtain ⟨u0, v0, he0⟩ := edge_of_ncard G (by omega)
    by_cases hc1 : Clean1 f K
    swap
    · obtain ⟨i, hi, hal⟩ := clean1_or f K hc1
      have h1 := ih (K \ {i}) f o G (by have := card_sd1 K i hi; omega)
        (kill_valid f o K {i} hv (kill1 f K i hal)) (kill_top f K {i} _ ht (kill1 f K i hal))
        hd hg
      have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun i => o i = false)
        (Finset.sdiff_subset (s := K) (t := {i})))
      omega
    by_cases hc2 : Clean2 f o K (fG G)
    swap
    · obtain ⟨i, hi, hfi, hn⟩ := clean2_or f o K (fG G) hc2
      obtain ⟨hv', ht'⟩ := rm_useless f o K (fG G) hv ht i hfi hn
      have h1 := ih (K.erase i) f o G (by have := Finset.card_erase_of_mem hi; omega)
        hv' ht' hd hg
      have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun i => o i = false)
        (Finset.erase_subset i K))
      omega
    by_cases hE2 : G.edgeSet.ncard = 2
    · have hne := exists_op f o K hv hc1 (fG G) ht (fG_ntriv G he0) false
        (fun S hS => fG_ne_and G (by omega) S hS)
      have := Finset.card_pos.2 hne
      omega
    have hE : ∀ y, ∃ u v, G.Adj u v ∧ u ≠ y ∧ v ≠ y := by
      intro y
      have h1 := edge_count G y
      have h2 := hd y
      obtain ⟨u, v, huv⟩ := edge_of_ncard (dl G {y}) (by omega)
      exact ⟨u, v, huv.1, by simpa using huv.2.1, by simpa using huv.2.2⟩
    obtain ⟨y, D, hDs, hWD, hDn, hDk⟩ := or_step G f o K hv ht hc1 hc2 hd hg (by omega) hE
    have hZ : ∀ u v, G.Adj u v → u ∈ ({y} : Finset (Fin n)) →
        (fun (_ : Fin n) => false) u = true →
        v ∈ ({y} : Finset (Fin n)) ∧ (fun (_ : Fin n) => false) v = false :=
      fun _ _ _ _ hc' => absurd hc' (by simp)
    have hv' := kill_valid _ o K D (valid_rs f o K {y} (fun _ => false) hv) hDk
    have ht' : Top (rf f {y} (fun _ => false)) (K \ D) (fG (dl G {y})) := by
      have h1 := top_rs f K {y} (fun _ => false) (fG G) ht
      have h2 : (fun x => fG G (rs {y} (fun _ => false) x)) = fG (dl G {y}) :=
        funext (fG_rs G {y} (fun _ => false) hZ)
      rw [h2] at h1
      exact kill_top _ K D _ h1 hDk
    have h1 := ih (K \ D) (rf f {y} (fun _ => false)) o (dl G {y})
      (by have := card_lt_kill K D o false hDs hDn; omega) hv' ht'
      (fun v => le_trans (nb_dl G {y} v) (hd v)) (girth_dl G {y} hg)
    have h2 := card_kill K D o false hDs
    have h3 := edge_count G y
    omega

open PEqualNP.CircuitLowerBounds (Circuit Gate GateOp)

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stp x := rfl

theorem getD_app {α : Type} (l l' : List α) (d : α) (i : ℕ) (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem stp_len (w : List Bool) (g : Gate) : (stp w g).length = w.length + 1 := by
  simp [stp]

theorem stp_last (w : List Bool) (g : Gate) :
    (stp w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [stp, List.getD_eq_getElem?_getD]

theorem fold_len (gs : List Gate) (w : List Bool) :
    (gs.foldl stp w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih, stp_len]
    simp only [List.length_cons]
    omega

theorem fold_pre (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stp w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (by rw [stp_len]; omega), stp, getD_app _ _ _ _ hi]

theorem ofFn_getD {n : ℕ} (x : Fin n → Bool) (k : Fin n) :
    (List.ofFn x).getD k.val false = x k := by
  simp [List.getD_eq_getElem?_getD]

theorem fold_gate (gs : List Gate) (w0 : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stp w0).getD (w0.length + j) false =
      gs[j].op.eval (gs[j].inputs.map
        (fun i => if i < w0.length + j then (gs.foldl stp w0).getD i false else false)) := by
  have hsplit : gs = gs.take j ++ ([gs[j]] ++ gs.drop (j + 1)) := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have e1 : gs.foldl stp w0 =
      (gs.drop (j + 1)).foldl stp (stp ((gs.take j).foldl stp w0) gs[j]) := by
    have := congrArg (fun l => l.foldl stp w0) hsplit
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at this
    exact this
  have hWl : ((gs.take j).foldl stp w0).length = w0.length + j := by
    rw [fold_len, List.length_take, Nat.min_eq_left hj.le]
  have e2 : ∀ i, i < w0.length + j + 1 → (gs.foldl stp w0).getD i false =
      (stp ((gs.take j).foldl stp w0) gs[j]).getD i false := by
    intro i hi
    rw [e1, fold_pre _ _ _ (by rw [stp_len, hWl]; exact hi)]
  rw [e2 _ (by omega)]
  have e3 := stp_last ((gs.take j).foldl stp w0) gs[j]
  rw [hWl] at e3
  rw [e3]
  congr 1
  apply List.map_congr_left
  intro i _
  split
  · rename_i hi
    rw [e2 i (by omega), stp, getD_app _ _ _ _ (by rw [hWl]; exact hi)]
  · rename_i hi
    exact List.getD_eq_default _ _ (by rw [hWl]; omega)

def isAnd : GateOp → Bool
  | GateOp.and => true
  | _ => false

def gf (C : Circuit) (n : ℕ) : ℕ → Fn n :=
  fun j x => (C.wires (List.ofFn x)).getD (n + j) false

def go (C : Circuit) : ℕ → Bool :=
  fun j => isAnd (C.gates.getD j (Gate.mk GateOp.and [])).op

theorem gate_rep {n : ℕ} (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (ins : List ℕ)
    (hl : ins.length ≤ 2) (val : ℕ → Fn n) (P : Fn n → Prop) (hP : ∀ i ∈ ins, P (val i))
    (hc : P (fun _ => isAnd op)) :
    ∃ a b, P a ∧ P b ∧ (fun x => op.eval (ins.map (fun i => val i x))) = opA (isAnd op) a b := by
  rcases ins with _ | ⟨i, _ | ⟨k, _ | ⟨r, rest⟩⟩⟩
  · refine ⟨_, _, hc, hc, ?_⟩
    funext x
    rcases hop with rfl | rfl <;> simp [GateOp.eval, opA, isAnd]
  · refine ⟨val i, val i, hP i (by simp), hP i (by simp), ?_⟩
    funext x
    rcases hop with rfl | rfl <;> simp [GateOp.eval, opA, isAnd]
  · refine ⟨val i, val k, hP i (by simp), hP k (by simp), ?_⟩
    funext x
    rcases hop with rfl | rfl <;> simp [GateOp.eval, opA, isAnd]
  · simp at hl

theorem val_alw (C : Circuit) (n j : ℕ) (i : ℕ) :
    Alw (gf C n) (Finset.range C.gates.length) j
      (fun x => if i < n + j then (C.wires (List.ofFn x)).getD i false else false) ∨
    ¬ j < C.gates.length := by
  by_cases hj : j < C.gates.length
  swap
  · exact Or.inr hj
  left
  by_cases h1 : i < n
  · refine Or.inl (Or.inr ⟨⟨i, h1⟩, ?_⟩)
    funext x
    have h2 : i < n + j := by omega
    simp only [h2, ↓reduceIte, px]
    rw [wires_eq, fold_pre _ _ _ (by rw [List.length_ofFn]; exact h1)]
    exact ofFn_getD x ⟨i, h1⟩
  · by_cases h2 : i < n + j
    · refine Or.inr ⟨i - n, Finset.mem_range.2 (by omega), by omega, ?_⟩
      funext x
      simp only [gf, h2, ↓reduceIte]
      rw [show n + (i - n) = i by omega]
    · refine Or.inl (Or.inl ⟨false, ?_⟩)
      funext x
      simp only [h2, ↓reduceIte]

theorem valid_circ (C : Circuit) (n : ℕ) (hm : PEqualNP.MetaComplexity.Monotone2 C) :
    Valid (gf C n) (go C) (Finset.range C.gates.length) := by
  intro j hjK
  have hj := Finset.mem_range.1 hjK
  have hmem : C.gates[j] ∈ C.gates := List.getElem_mem hj
  obtain ⟨hop, hl⟩ := hm _ hmem
  have hop' : C.gates[j].op = GateOp.and ∨ C.gates[j].op = GateOp.or := by simpa using hop
  have hgo : go C j = isAnd C.gates[j].op := by
    simp [go, List.getD_eq_getElem?_getD, hj]
  have hf : gf C n j = fun x => C.gates[j].op.eval (C.gates[j].inputs.map
      (fun i => if i < n + j then (C.wires (List.ofFn x)).getD i false else false)) := by
    funext x
    have := fold_gate C.gates (List.ofFn x) j hj
    rw [List.length_ofFn] at this
    exact this
  obtain ⟨a, b, ha, hb, he⟩ := gate_rep C.gates[j].op hop' C.gates[j].inputs hl
    (fun i x => if i < n + j then (C.wires (List.ofFn x)).getD i false else false)
    (Alw (gf C n) (Finset.range C.gates.length) j)
    (fun i _ => by
      rcases val_alw C n j i with h | h
      · exact h
      · exact absurd hj h)
    (Or.inl (Or.inl ⟨_, rfl⟩))
  refine ⟨a, b, ha, hb, ?_⟩
  rw [hgo, hf]
  exact he

theorem top_circ (C : Circuit) (n : ℕ) :
    Top (gf C n) (Finset.range C.gates.length) (fun x => C.eval (List.ofFn x)) := by
  by_cases h1 : C.output < n
  · refine Or.inl (Or.inr ⟨⟨C.output, h1⟩, ?_⟩)
    funext x
    simp only [Circuit.eval, px]
    rw [wires_eq, fold_pre _ _ _ (by rw [List.length_ofFn]; exact h1)]
    exact ofFn_getD x ⟨C.output, h1⟩
  · by_cases h2 : C.output < n + C.gates.length
    · refine Or.inr ⟨C.output - n, Finset.mem_range.2 (by omega), ?_⟩
      funext x
      simp only [gf, Circuit.eval]
      rw [show n + (C.output - n) = C.output by omega]
    · refine Or.inl (Or.inl ⟨false, ?_⟩)
      funext x
      simp only [Circuit.eval]
      rw [wires_eq]
      exact List.getD_eq_default _ _ (by rw [fold_len, List.length_ofFn]; omega)

theorem main (n k : ℕ) (G : SimpleGraph (Fin n)) (C : Circuit)
    (hd2 : ∀ v : Fin n, (G.neighborSet v).ncard ≤ 2) (hg : Girth5 G)
    (hk : ∀ T : Finset (Fin n), (∀ i j : Fin n, G.Adj i j → i ∈ T ∨ j ∈ T) → k ≤ T.card)
    (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hev : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = true ↔
      ∃ u v : Fin n, G.Adj u v ∧ x u = true ∧ x v = true) :
    G.edgeSet.ncard + k ≤ C.size + 1 := by
  have hF : (fun x : Fin n → Bool => C.eval (List.ofFn x)) = fG G := by
    funext x
    rw [Bool.eq_iff_iff, fG_true]
    exact hev x
  have hv := valid_circ C n hm
  have ht := top_circ C n
  rw [hF] at ht
  have hd : ∀ v, (nb G v).card ≤ 2 := fun v => by rw [← nb_card]; exact hd2 v
  have h1 := and_half C.gates.length (Finset.range C.gates.length) (gf C n) (go C) G k
    (by rw [Finset.card_range]) hv ht hd hg hk
  have h2 := or_half C.gates.length (Finset.range C.gates.length) (gf C n) (go C) G
    (by rw [Finset.card_range]) hv ht hd hg
  have h4 := Finset.card_filter_add_card_filter_not (s := Finset.range C.gates.length)
    (fun i => go C i = true)
  have h5 : (Finset.range C.gates.length).filter (fun i => ¬ go C i = true) =
      (Finset.range C.gates.length).filter (fun i => go C i = false) :=
    Finset.filter_congr (fun x _ => by simp)
  rw [h5, Finset.card_range] at h4
  have h6 : C.size = C.gates.length := rfl
  omega

end PEqualNP.Outside.L_meta_171532_aux

theorem PEqualNP.Outside.L_meta_171532 :
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit), (∀ v : Fin n, (G.neighborSet v).ncard ≤ 3) → (∀ v : Fin n, (G.neighborSet v).ncard ≤ 2) → (∀ (v : Fin n) (c : G.Walk v v), c.IsCycle → 5 ≤ c.length) → (∀ T : Finset (Fin n), (∀ i j : Fin n, G.Adj i j → i ∈ T ∨ j ∈ T) → k ≤ T.card) → PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = true ↔ ∃ u v : Fin n, G.Adj u v ∧ x u = true ∧ x v = true) → G.edgeSet.ncard + k ≤ C.size + 1 :=
  fun n k G C _ hd2 hg hk hm hev => PEqualNP.Outside.L_meta_171532_aux.main n k G C hd2 hg hk hm hev
