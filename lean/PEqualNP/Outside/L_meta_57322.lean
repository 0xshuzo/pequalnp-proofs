import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57322
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

lemma map_getD_lt {α β : Type} (l : List α) (f : α → β) (j : Nat) (hj : j < l.length) (d : β) :
    (l.map f).getD j d = f l[j] := by
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map]

lemma foldl_wires_len (gs : List Gate) (xs : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) xs).length =
      xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp
    omega

lemma wires_len (C : Circuit) (xs : List Bool) :
    (C.wires xs).length = xs.length + C.size :=
  foldl_wires_len C.gates xs

lemma foldl_wires_prefix (gs : List Gate) (xs : List Bool) (j : Nat) (hj : j < xs.length) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) xs).getD j false =
      xs.getD j false := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (xs ++ [g.op.eval (g.inputs.map fun i => xs.getD i false)]) (by simp; omega)]
    rw [List.getD_append _ _ _ _ hj]

lemma wires_input (C : Circuit) (xs : List Bool) (j : Nat) (hj : j < xs.length) :
    (C.wires xs).getD j false = xs.getD j false :=
  foldl_wires_prefix C.gates xs j hj

lemma wires_snoc_getD (C : Circuit) (g : Gate) (xs : List Bool) (j : Nat) :
    (({ gates := C.gates ++ [g], output := C.output } : Circuit).wires xs).getD j false =
      if j < xs.length + C.size then (C.wires xs).getD j false
      else if j = xs.length + C.size then g.op.eval (g.inputs.map fun i => (C.wires xs).getD i false)
      else false := by
  have h1 : ({ gates := C.gates ++ [g], output := C.output } : Circuit).wires xs =
      C.wires xs ++ [g.op.eval (g.inputs.map fun i => (C.wires xs).getD i false)] := by
    simp [Circuit.wires, List.foldl_append]
  rw [h1]
  have hlen : (C.wires xs).length = xs.length + C.size := wires_len C xs
  by_cases hlt : j < xs.length + C.size
  · simp only [hlt, ↓reduceIte]
    rw [List.getD_append _ _ _ _ (by omega)]
  · by_cases heq : j = xs.length + C.size
    · simp only [hlt, heq, ↓reduceIte]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [hlen]
    · simp only [hlt, heq, ↓reduceIte]
      rw [List.getD_eq_default _ _ (by simp [hlen]; omega)]

lemma foldl_wires_mono (gs : List Gate)
    (hmono : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    ∀ xs ys : List Bool, xs.length = ys.length →
      (∀ i, xs.getD i false = true → ys.getD i false = true) →
      ∀ j, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) xs).getD j false = true →
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) ys).getD j false = true := by
  induction gs with
  | nil => intro xs ys _ hle j hj; exact hle j hj
  | cons g gs ih =>
    intro xs ys hlen hle
    have hg := hmono g (by simp)
    have hgs : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
      fun g' hg' => hmono g' (by simp [hg'])
    simp only [List.foldl_cons]
    apply ih hgs
    · simp [hlen]
    · intro i hi
      by_cases hilt : i < xs.length
      · rw [List.getD_append _ _ _ _ hilt] at hi
        rw [List.getD_append _ _ _ _ (by omega)]
        exact hle i hi
      · by_cases hieq : i = xs.length
        · subst hieq
          rw [List.getD_append_right _ _ _ _ le_rfl] at hi
          rw [List.getD_append_right _ _ _ _ (by omega)]
          simp only [Nat.sub_self, List.getD_cons_zero, hlen] at hi ⊢
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
          rcases hg with hop | hop
          · simp only [hop, GateOp.eval, List.all_eq_true, id_eq, List.mem_map] at hi ⊢
            rintro b ⟨k, hk, rfl⟩
            exact hle k (hi _ ⟨k, hk, rfl⟩)
          · simp only [hop, GateOp.eval, List.any_eq_true, id_eq, List.mem_map] at hi ⊢
            obtain ⟨_, ⟨k, hk, rfl⟩, htrue⟩ := hi
            exact ⟨ys.getD k false, ⟨k, hk, rfl⟩, hle k htrue⟩
        · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
          cases hi

lemma wires_mono (C : Circuit) (hm : Monotone2 C) (xs ys : List Bool)
    (hlen : xs.length = ys.length) (hle : ∀ i, xs.getD i false = true → ys.getD i false = true) :
    ∀ j, (C.wires xs).getD j false = true → (C.wires ys).getD j false = true :=
  foldl_wires_mono C.gates (fun g hg => (hm g hg).1) xs ys hlen hle

lemma readsBack_snoc {w : Nat} {C : Circuit} (hr : NestedCover.ReadsBack w C)
    (g : Gate) (hg : ∀ i ∈ g.inputs, i < w + C.size) :
    NestedCover.ReadsBack w { gates := C.gates ++ [g], output := C.output } := by
  intro j hj i hi
  simp only [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < C.gates.length
  · have hga : NestedCover.gateAt { gates := C.gates ++ [g], output := C.output } j =
        NestedCover.gateAt C j := by
      unfold NestedCover.gateAt
      exact List.getD_append _ _ _ _ hlt
    rw [hga] at hi
    exact hr j hlt i hi
  · have heq : j = C.gates.length := by omega
    subst heq
    have hga : NestedCover.gateAt { gates := C.gates ++ [g], output := C.output } C.gates.length = g := by
      unfold NestedCover.gateAt
      rw [List.getD_append_right _ _ _ _ le_rfl]
      simp
    rw [hga] at hi
    exact hg i hi

lemma monotone2_snoc {C : Circuit} (hm : Monotone2 C) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) (hfin : g.inputs.length ≤ 2) :
    Monotone2 { gates := C.gates ++ [g], output := C.output } := by
  intro g' hg'
  simp only [List.mem_append, List.mem_singleton] at hg'
  rcases hg' with h1 | rfl
  · exact hm g' h1
  · exact ⟨hop, hfin⟩

section
variable {m n : ℕ}

abbrev Wd (m n : ℕ) := Finset (Fin m × Fin n)
abbrev bitF (v : Fin m × Fin n) : Wd m n → Bool := fun x => decide (v ∈ x)
abbrev negF (v : Fin m × Fin n) : Wd m n → Bool := fun x => !(decide (v ∈ x))
abbrev sameF (i : Fin m) (e : Fin n × Fin n) : Wd m n → Bool :=
  fun x => decide ((i, e.1) ∈ x) == decide ((i, e.2) ∈ x)
abbrev nsameF (i : Fin m) (e : Fin n × Fin n) : Wd m n → Bool :=
  fun x => !(decide ((i, e.1) ∈ x) == decide ((i, e.2) ∈ x))
abbrev nnF (i : Fin m) (e : Fin n × Fin n) : Wd m n → Bool :=
  fun x => !(decide ((i, e.1) ∈ x)) && !(decide ((i, e.2) ∈ x))
abbrev arcF (i : Fin m) (e : Fin n × Fin n) (d : Bool) : Wd m n → Bool :=
  fun x => if d then (decide ((i, e.1) ∈ x) && !(decide ((i, e.2) ∈ x)))
    else (!(decide ((i, e.1) ∈ x)) && decide ((i, e.2) ∈ x))

def Avail (L : List (Wd m n → Bool)) (C : Circuit) (f : Wd m n → Bool) : Prop :=
  ∃ j < L.length + C.size, ∀ x, (C.wires (L.map (fun g => g x))).getD j false = f x

lemma avail_input (L : List (Wd m n → Bool)) (C : Circuit) (g : Wd m n → Bool) (hg : g ∈ L) :
    Avail L C g := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
  refine ⟨k, by omega, fun x => ?_⟩
  rw [wires_input _ _ _ (by simpa using hk), map_getD_lt _ _ _ hk]

lemma gate_step (L : List (Wd m n → Bool)) (C : Circuit) (hm : Monotone2 C)
    (hr : NestedCover.ReadsBack L.length C) (op : GateOp)
    (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) (g1 g2 : Wd m n → Bool)
    (h1 : Avail L C g1) (h2 : Avail L C g2) :
    ∃ C' : Circuit, Monotone2 C' ∧ NestedCover.ReadsBack L.length C' ∧ C'.size = C.size + 1 ∧
      (∀ f, Avail L C f → Avail L C' f) ∧ Avail L C' (fun x => op.eval [g1 x, g2 x]) := by
  obtain ⟨a, ha, hav⟩ := h1
  obtain ⟨b, hb, hbv⟩ := h2
  let g : Gate := ⟨op, [a, b]⟩
  refine ⟨⟨C.gates ++ [g], C.output⟩, monotone2_snoc hm g hop (by simp [g]), ?_,
    by simp [Circuit.size], ?_, ?_⟩
  · apply readsBack_snoc hr g
    intro i hi
    simp only [g, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> assumption
  · rintro f ⟨j, hj, hjv⟩
    refine ⟨j, by simp [Circuit.size] at hj ⊢; omega, fun x => ?_⟩
    rw [wires_snoc_getD]
    simp only [List.length_map, hj, ↓reduceIte]
    exact hjv x
  · refine ⟨L.length + C.size, by simp [Circuit.size], fun x => ?_⟩
    rw [wires_snoc_getD]
    simp only [List.length_map, lt_irrefl, ↓reduceIte]
    simp only [g, List.map_cons, List.map_nil]
    rw [hav x, hbv x]

lemma and_step (L : List (Wd m n → Bool)) (C : Circuit) (hm : Monotone2 C)
    (hr : NestedCover.ReadsBack L.length C) (g1 g2 f : Wd m n → Bool)
    (h1 : Avail L C g1) (h2 : Avail L C g2) (hf : ∀ x, f x = (g1 x && g2 x)) :
    ∃ C' : Circuit, Monotone2 C' ∧ NestedCover.ReadsBack L.length C' ∧ C'.size = C.size + 1 ∧
      (∀ f, Avail L C f → Avail L C' f) ∧ Avail L C' f := by
  obtain ⟨C', a, b, c, d, e⟩ := gate_step L C hm hr GateOp.and (by simp) g1 g2 h1 h2
  refine ⟨C', a, b, c, d, ?_⟩
  obtain ⟨j, hj, hv⟩ := e
  exact ⟨j, hj, fun x => by rw [hv x, hf x]; simp [GateOp.eval]⟩

lemma or_step (L : List (Wd m n → Bool)) (C : Circuit) (hm : Monotone2 C)
    (hr : NestedCover.ReadsBack L.length C) (g1 g2 f : Wd m n → Bool)
    (h1 : Avail L C g1) (h2 : Avail L C g2) (hf : ∀ x, f x = (g1 x || g2 x)) :
    ∃ C' : Circuit, Monotone2 C' ∧ NestedCover.ReadsBack L.length C' ∧ C'.size = C.size + 1 ∧
      (∀ f, Avail L C f → Avail L C' f) ∧ Avail L C' f := by
  obtain ⟨C', a, b, c, d, e⟩ := gate_step L C hm hr GateOp.or (by simp) g1 g2 h1 h2
  refine ⟨C', a, b, c, d, ?_⟩
  obtain ⟨j, hj, hv⟩ := e
  exact ⟨j, hj, fun x => by rw [hv x, hf x]; simp [GateOp.eval]⟩

def Inv (L : List (Wd m n → Bool)) (E : Finset (Fin n × Fin n)) (S K : Wd m n)
    (D : Finset (Fin m × (Fin n × Fin n))) (C : Circuit) : Prop :=
  S ⊆ K ∧ D ⊆ Finset.univ ×ˢ E ∧ (∀ d ∈ D, (d.1, d.2.1) ∈ K ∨ (d.1, d.2.2) ∈ K) ∧
  Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧ C.size + S.card = K.card + 3 * D.card ∧
  (∀ v ∈ K, Avail L C (negF v)) ∧
  ∀ d ∈ D, Avail L C (nnF d.1 d.2) ∧ Avail L C (arcF d.1 d.2 true) ∧ Avail L C (arcF d.1 d.2 false)

lemma step_edge (L : List (Wd m n → Bool)) (E : Finset (Fin n × Fin n)) (S K : Wd m n)
    (D : Finset (Fin m × (Fin n × Fin n))) (C : Circuit) (hI : Inv L E S K D C)
    (hbit : ∀ v, bitF v ∈ L) (hsame : ∀ i, ∀ e ∈ E, sameF i e ∈ L ∧ nsameF i e ∈ L)
    (d : Fin m × (Fin n × Fin n)) (hdE : d ∈ Finset.univ ×ˢ E) (hdD : d ∉ D)
    (hK : (d.1, d.2.1) ∈ K ∨ (d.1, d.2.2) ∈ K) :
    ∃ C', Inv L E S K (insert d D) C' := by
  obtain ⟨hSK, hDE, hDK, hm, hr, hsz, hneg, hD⟩ := hI
  have he : d.2 ∈ E := (Finset.mem_product.mp hdE).2
  have hs := avail_input L C _ (hsame d.1 d.2 he).1
  have hns := avail_input L C _ (hsame d.1 d.2 he).2

  have key : ∀ (g1 g2 g3 h1 h2 h3 : Wd m n → Bool), Avail L C g1 → Avail L C g2 → Avail L C g3 →
      Avail L C h1 → Avail L C h2 → Avail L C h3 →
      (∀ x, nnF d.1 d.2 x = (g1 x && h1 x)) → (∀ x, arcF d.1 d.2 true x = (g2 x && h2 x)) →
      (∀ x, arcF d.1 d.2 false x = (g3 x && h3 x)) → ∃ C', Inv L E S K (insert d D) C' := by
    intro g1 g2 g3 h1 h2 h3 a1 a2 a3 b1 b2 b3 e1 e2 e3
    obtain ⟨C1, m1, r1, s1, p1, q1⟩ := and_step L C hm hr g1 h1 _ a1 b1 e1
    obtain ⟨C2, m2, r2, s2, p2, q2⟩ := and_step L C1 m1 r1 g2 h2 _ (p1 _ a2) (p1 _ b2) e2
    obtain ⟨C3, m3, r3, s3, p3, q3⟩ := and_step L C2 m2 r2 g3 h3 _ (p2 _ (p1 _ a3)) (p2 _ (p1 _ b3)) e3
    refine ⟨C3, hSK, ?_, ?_, m3, r3, ?_, ?_, ?_⟩
    · intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hdE
      · exact hDE hz
    · intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hK
      · exact hDK z hz
    · rw [Finset.card_insert_of_notMem hdD]; omega
    · intro v hv; exact p3 _ (p2 _ (p1 _ (hneg v hv)))
    · intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨p3 _ (p2 _ q1), p3 _ q2, q3⟩
      · obtain ⟨c1, c2, c3⟩ := hD z hz
        exact ⟨p3 _ (p2 _ (p1 _ c1)), p3 _ (p2 _ (p1 _ c2)), p3 _ (p2 _ (p1 _ c3))⟩
  rcases hK with hK | hK
  · have hb := avail_input L C _ (hbit (d.1, d.2.1))
    have hn := hneg _ hK
    refine key _ _ _ _ _ _ hn hb hn hs hns hns ?_ ?_ ?_ <;> intro x <;>
      simp only [nnF, arcF, negF, bitF, sameF, nsameF] <;>
      generalize decide ((d.1, d.2.1) ∈ x) = a <;> generalize decide ((d.1, d.2.2) ∈ x) = b <;>
      cases a <;> cases b <;> rfl
  · have hb := avail_input L C _ (hbit (d.1, d.2.2))
    have hn := hneg _ hK
    refine key _ _ _ _ _ _ hn hn hb hs hns hns ?_ ?_ ?_ <;> intro x <;>
      simp only [nnF, arcF, negF, bitF, sameF, nsameF] <;>
      generalize decide ((d.1, d.2.1) ∈ x) = a <;> generalize decide ((d.1, d.2.2) ∈ x) = b <;>
      cases a <;> cases b <;> rfl

lemma step_vertex (L : List (Wd m n → Bool)) (E : Finset (Fin n × Fin n)) (S K : Wd m n)
    (D : Finset (Fin m × (Fin n × Fin n))) (C : Circuit) (hI : Inv L E S K D C)
    (d : Fin m × (Fin n × Fin n)) (hdD : d ∈ D) (v : Fin m × Fin n) (hvK : v ∉ K)
    (hv : v = (d.1, d.2.1) ∨ v = (d.1, d.2.2)) :
    ∃ C', Inv L E S (insert v K) D C' := by
  obtain ⟨hSK, hDE, hDK, hm, hr, hsz, hneg, hD⟩ := hI
  obtain ⟨c1, c2, c3⟩ := hD d hdD
  have key : ∀ g1 g2 : Wd m n → Bool, Avail L C g1 → Avail L C g2 →
      (∀ x, negF v x = (g1 x || g2 x)) → ∃ C', Inv L E S (insert v K) D C' := by
    intro g1 g2 a1 a2 e1
    obtain ⟨C1, m1, r1, s1, p1, q1⟩ := or_step L C hm hr g1 g2 _ a1 a2 e1
    refine ⟨C1, hSK.trans (Finset.subset_insert _ _), hDE, ?_, m1, r1, ?_, ?_, ?_⟩
    · intro z hz; rcases hDK z hz with h | h
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · exact Or.inr (Finset.mem_insert_of_mem h)
    · rw [Finset.card_insert_of_notMem hvK]; omega
    · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact q1
      · exact p1 _ (hneg w hw)
    · intro z hz; obtain ⟨e1, e2, e3⟩ := hD z hz; exact ⟨p1 _ e1, p1 _ e2, p1 _ e3⟩
  rcases hv with rfl | rfl
  · refine key _ _ c1 c3 ?_; intro x
    simp only [nnF, arcF, negF]
    generalize decide ((d.1, d.2.1) ∈ x) = a; generalize decide ((d.1, d.2.2) ∈ x) = b
    cases a <;> cases b <;> rfl
  · refine key _ _ c1 c2 ?_; intro x
    simp only [nnF, arcF, negF]
    generalize decide ((d.1, d.2.1) ∈ x) = a; generalize decide ((d.1, d.2.2) ∈ x) = b
    cases a <;> cases b <;> rfl

lemma reach (L : List (Wd m n → Bool)) (E : Finset (Fin n × Fin n)) (S : Wd m n)
    (hbit : ∀ v, bitF v ∈ L) (hsame : ∀ i, ∀ e ∈ E, sameF i e ∈ L ∧ nsameF i e ∈ L)
    (hconn : ∀ K : Wd m n, S ⊆ K → (∀ i, ∀ e ∈ E, ((i, e.1) ∈ K ↔ (i, e.2) ∈ K)) →
      K = Finset.univ) :
    ∀ μ : ℕ, ∀ K D C, Inv L E S K D C →
      (Finset.univ : Wd m n).card - K.card + (((Finset.univ : Finset (Fin m)) ×ˢ E).card - D.card) ≤ μ →
      ∃ C', Inv L E S Finset.univ ((Finset.univ : Finset (Fin m)) ×ˢ E) C' := by
  intro μ
  induction μ with
  | zero =>
    intro K D C hI hμ
    have hK : K = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _); omega
    have hD : D = Finset.univ ×ˢ E := by
      apply Finset.eq_of_subset_of_card_le hI.2.1; omega
    subst hK hD; exact ⟨C, hI⟩
  | succ μ ih =>
    intro K D C hI hμ
    by_cases ha : ∃ d ∈ Finset.univ ×ˢ E, d ∉ D ∧ ((d.1, d.2.1) ∈ K ∨ (d.1, d.2.2) ∈ K)
    · obtain ⟨d, hdE, hdD, hK⟩ := ha
      obtain ⟨C', hI'⟩ := step_edge L E S K D C hI hbit hsame d hdE hdD hK
      apply ih _ _ _ hI'
      have h1 : (insert d D).card = D.card + 1 := Finset.card_insert_of_notMem hdD
      have h2 : (insert d D).card ≤ (Finset.univ ×ˢ E).card := Finset.card_le_card hI'.2.1
      omega
    · push Not at ha
      by_cases hKu : K = Finset.univ
      · have hD : D = Finset.univ ×ˢ E := by
          apply Finset.Subset.antisymm hI.2.1
          intro d hd
          by_contra hc
          exact ha d hd hc |>.1 (by rw [hKu]; exact Finset.mem_univ _)
        subst hKu hD; exact ⟨C, hI⟩
      · have : ∃ i, ∃ e ∈ E, ¬ ((i, e.1) ∈ K ↔ (i, e.2) ∈ K) := by
          by_contra hc
          push Not at hc
          exact hKu (hconn K hI.1 hc)
        obtain ⟨i, e, he, hie⟩ := this
        have hdE : (i, e) ∈ Finset.univ ×ˢ E := by simp [he]
        have hdD : (i, e) ∈ D := by
          by_contra hc
          have := ha (i, e) hdE hc
          tauto
        have hex : ∃ v, v ∉ K ∧ (v = (i, e.1) ∨ v = (i, e.2)) := by
          by_cases h1 : (i, e.1) ∈ K
          · exact ⟨(i, e.2), by tauto, Or.inr rfl⟩
          · exact ⟨(i, e.1), h1, Or.inl rfl⟩
        obtain ⟨v, hvK, hv⟩ := hex
        obtain ⟨C', hI'⟩ := step_vertex L E S K D C hI (i, e) hdD v hvK hv
        apply ih _ _ _ hI'
        have h1 : (insert v K).card = K.card + 1 := Finset.card_insert_of_notMem hvK
        have h2 : (insert v K).card ≤ (Finset.univ : Wd m n).card := Finset.card_le_card (Finset.subset_univ _)
        omega

lemma upper (L : List (Wd m n → Bool)) (E : Finset (Fin n × Fin n)) (S : Wd m n)
    (hbit : ∀ v, bitF v ∈ L) (hsame : ∀ i, ∀ e ∈ E, sameF i e ∈ L ∧ nsameF i e ∈ L)
    (hnegS : ∀ s ∈ S, negF s ∈ L)
    (hconn : ∀ K : Wd m n, S ⊆ K → (∀ i, ∀ e ∈ E, ((i, e.1) ∈ K ↔ (i, e.2) ∈ K)) →
      K = Finset.univ) :
    ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
      C.size + S.card = m * n + 3 * (m * E.card) ∧ (∀ v, Avail L C (negF v)) ∧
      ∀ i, ∀ e ∈ E, Avail L C (nnF i e) ∧ Avail L C (arcF i e true) ∧ Avail L C (arcF i e false) := by
  have h0 : Inv L E S S ∅ ⟨[], 0⟩ := by
    refine ⟨subset_rfl, by simp, by simp, by simp [Monotone2], ?_, by simp [Circuit.size], ?_, by simp⟩
    · intro j hj; simp at hj
    · intro v hv; exact avail_input L _ _ (hnegS v hv)
  obtain ⟨C, hI⟩ := reach L E S hbit hsame hconn _ S ∅ ⟨[], 0⟩ h0 le_rfl
  obtain ⟨-, -, -, hm, hr, hsz, hneg, hD⟩ := hI
  refine ⟨C, hm, hr, ?_, fun v => hneg v (Finset.mem_univ _), fun i e he => hD (i, e) (by simp [he])⟩
  rw [hsz, Finset.card_univ, Finset.card_product, Finset.card_univ]
  simp [Fintype.card_prod]

lemma count_lb {ι : Type} [Fintype ι] (gf : ι → Wd m n → Bool) (A : Finset (Wd m n))
    (L : List (Wd m n → Bool)) (C : Circuit)
    (hcomp : ∀ a, ∃ j < L.length + C.size, ∀ x ∈ A,
      (C.wires (L.map (fun g => g x))).getD j false = gf a x)
    (h1 : ∀ a b, a ≠ b → ∃ x ∈ A, gf a x ≠ gf b x)
    (h2 : ∀ a, ∀ g ∈ L, ∃ x ∈ A, gf a x ≠ g x) : Fintype.card ι ≤ C.size := by
  choose J hJ hJv using hcomp
  have hge : ∀ a, L.length ≤ J a := by
    intro a
    by_contra hc
    push Not at hc
    obtain ⟨x, hx, hne⟩ := h2 a L[J a] (List.getElem_mem hc)
    apply hne
    rw [← hJv a x hx, wires_input _ _ _ (by simpa using hc), map_getD_lt _ _ _ hc]
  let φ : ι → Fin C.size := fun a => ⟨J a - L.length, by have := hJ a; have := hge a; omega⟩
  have hφ : Function.Injective φ := by
    intro a b hab
    simp only [φ, Fin.mk.injEq] at hab
    have hJab : J a = J b := by have := hge a; have := hge b; omega
    by_contra hne
    obtain ⟨x, hx, hxne⟩ := h1 a b hne
    apply hxne
    rw [← hJv a x hx, ← hJv b x hx, hJab]
  simpa using Fintype.card_le_of_injective φ hφ

lemma mono_contra (L : List (Wd m n → Bool)) (C : Circuit) (hm : Monotone2 C) (x y : Wd m n)
    (hxy : ∀ g ∈ L, g x = true → g y = true) (j : ℕ) (f : Wd m n → Bool)
    (hx : (C.wires (L.map (fun g => g x))).getD j false = f x)
    (hy : (C.wires (L.map (fun g => g y))).getD j false = f y)
    (hfx : f x = true) (hfy : f y = false) : False := by
  have := wires_mono C hm (L.map (fun g => g x)) (L.map (fun g => g y)) (by simp) (by
    intro i hi
    by_cases hil : i < L.length
    · rw [map_getD_lt _ _ _ hil] at hi ⊢
      exact hxy _ (List.getElem_mem hil) hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
      cases hi) j (by rw [hx, hfx])
  rw [hy, hfy] at this
  cases this

def orow {t : ℕ} (base : Fin t → Finset (Fin n)) (r : Fin t) : Wd m n :=
  Finset.univ.filter (fun v => v.2 ∈ base r)
def xrow {q : ℕ} (T : Fin q → Finset (Fin n)) (perm : Fin m → Equiv.Perm (Fin q)) (s : Fin q) :
    Wd m n := Finset.univ.filter (fun v => v.2 ∈ T (perm v.1 s))
def crow (i : Fin m) : Wd m n := Finset.univ.filter (fun v => v.1 = i)

abbrev arcP {n q : ℕ} (T : Fin q → Finset (Fin n)) (r : Fin q) (e : Fin n × Fin n) (d : Bool) : Prop :=
  (d = true ∧ e.1 ∈ T r ∧ e.2 ∉ T r) ∨ (d = false ∧ e.2 ∈ T r ∧ e.1 ∉ T r)

lemma arcF_eq (i : Fin m) (e : Fin n × Fin n) (d : Bool) (x : Wd m n) :
    arcF i e d x = decide ((d = true ∧ (i, e.1) ∈ x ∧ (i, e.2) ∉ x) ∨
      (d = false ∧ (i, e.2) ∈ x ∧ (i, e.1) ∉ x)) := by
  cases d <;> simp [arcF] <;> by_cases h1 : (i, e.1) ∈ x <;> by_cases h2 : (i, e.2) ∈ x <;> simp [h1, h2]

lemma dne {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬(P ↔ Q)) : decide P ≠ decide Q := by
  intro h'; exact h (decide_eq_decide.mp h')

lemma negF_eq (v : Fin m × Fin n) (x : Wd m n) : negF v x = decide (v ∉ x) := by
  simp [negF]
lemma nnF_eq (i : Fin m) (e : Fin n × Fin n) (x : Wd m n) :
    nnF i e x = decide ((i, e.1) ∉ x ∧ (i, e.2) ∉ x) := by
  simp [nnF]
lemma nsameF_eq (i : Fin m) (e : Fin n × Fin n) (x : Wd m n) :
    nsameF i e x = decide (¬((i, e.1) ∈ x ↔ (i, e.2) ∈ x)) := by
  by_cases h1 : (i, e.1) ∈ x <;> by_cases h2 : (i, e.2) ∈ x <;> simp [nsameF, h1, h2]

abbrev Iota (m n : ℕ) (E : Finset (Fin n × Fin n)) (S : Wd m n) :=
  {v : Fin m × Fin n // v ∉ S} ⊕ (Fin m × {e // e ∈ E} × Option Bool)

def gf (E : Finset (Fin n × Fin n)) (S : Wd m n) : Iota m n E S → Wd m n → Bool
  | Sum.inl v => negF v.1
  | Sum.inr (i, e, none) => nnF i e.1
  | Sum.inr (i, e, some d) => arcF i e.1 d

lemma card_iota (E : Finset (Fin n × Fin n)) (S : Wd m n) :
    Fintype.card (Iota m n E S) = (m * n - S.card) + m * (E.card * 3) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, Fintype.card_option, Fintype.card_bool, Fintype.card_subtype]
  have : Finset.univ.filter (fun v : Fin m × Fin n => v ∉ S) = Sᶜ := by ext; simp
  rw [this, Finset.card_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

lemma seps {t q : ℕ} (E : Finset (Fin n × Fin n)) (S : Wd m n) (A : Finset (Wd m n))
    (L : List (Wd m n → Bool)) (base : Fin t → Finset (Fin n)) (T : Fin q → Finset (Fin n))
    (perm : Fin m → Equiv.Perm (Fin q)) (r0 : Fin t) (hr0 : base r0 = ∅)
    (hoA : ∀ r, orow (m := m) base r ∈ A) (hxA : ∀ s, xrow T perm s ∈ A) (hcA : ∀ i, crow (n := n) i ∈ A)
    (hL : ∀ g ∈ L, (g = fun _ => false) ∨ (g = fun _ => true) ∨ (∃ v, g = bitF v) ∨
      (∃ i, ∃ e ∈ E, g = sameF i e ∨ g = nsameF i e) ∨ ∃ s ∈ S, g = negF s)
    (L1 : ∀ a b : Fin n, a ≠ b → ∃ r, ¬(a ∈ base r ↔ b ∈ base r))
    (L2 : ∀ v : Fin n, ∀ e ∈ E, ∃ r, ¬(v ∈ base r ↔ (e.1 ∈ base r ∨ e.2 ∈ base r)))
    (L3 : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∃ r,
      ¬((e.1 ∈ base r ∨ e.2 ∈ base r) ↔ (f.1 ∈ base r ∨ f.2 ∈ base r)))
    (L4 : ∀ e ∈ E, ∀ f ∈ E, ∀ d d' : Bool, (e, d) ≠ (f, d') → ∃ r,
      ¬(arcP base r e d ↔ arcP base r f d'))
    (L5 : ∀ e ∈ E, ∀ d : Bool, ∃ r, arcP base r e d)
    (L6 : ∀ e ∈ E, ∀ d : Bool, ∀ f ∈ E, ∃ r,
      ¬(arcP base r e d ↔ ¬(f.1 ∈ base r ↔ f.2 ∈ base r)))
    (hperm : ∀ i j : Fin m, i ≠ j → ∀ e ∈ E, ∀ d : Bool,
      ∃ s, ¬(arcP T (perm i s) e d ↔ arcP T (perm j s) e d)) :
    (∀ a b, a ≠ b → ∃ x ∈ A, gf E S a x ≠ gf E S b x) ∧
      (∀ a, ∀ g ∈ L, ∃ x ∈ A, gf E S a x ≠ g x) := by
  have hP0 : ∀ v : Fin m × Fin n, v ∉ orow base r0 := by simp [orow, hr0]
  have hc : ∀ i (v : Fin m × Fin n), v ∈ crow i ↔ v.1 = i := by simp [crow]
  have ho : ∀ r (v : Fin m × Fin n), v ∈ orow base r ↔ v.2 ∈ base r := by simp [orow]
  have hx : ∀ s (v : Fin m × Fin n), v ∈ xrow T perm s ↔ v.2 ∈ T (perm v.1 s) := by simp [xrow]
  have hP0A := hoA r0

  have hnn : ∀ v w : Fin m × Fin n, v ≠ w → ∃ x ∈ A, negF v x ≠ negF w x := by
    intro v w hvw
    by_cases h1 : v.1 = w.1
    · have h2 : v.2 ≠ w.2 := fun h => hvw (Prod.ext h1 h)
      obtain ⟨r, hr⟩ := L1 _ _ h2
      refine ⟨orow base r, hoA r, ?_⟩
      rw [negF_eq, negF_eq]; apply dne; simp only [ho]; tauto
    · refine ⟨crow v.1, hcA _, ?_⟩
      simp [hc, Ne.symm h1]

  have hvn : ∀ v : Fin m × Fin n, ∀ i, ∀ e ∈ E, ∃ x ∈ A, negF v x ≠ nnF i e x := by
    intro v i e he
    by_cases h1 : v.1 = i
    · obtain ⟨r, hr⟩ := L2 v.2 e he
      refine ⟨orow base r, hoA r, ?_⟩
      rw [negF_eq, nnF_eq]; apply dne; simp only [ho, h1]; tauto
    · refine ⟨crow v.1, hcA _, ?_⟩
      simp [hc, Ne.symm h1]

  have hnnnn : ∀ i j, ∀ e ∈ E, ∀ f ∈ E, (i, e) ≠ (j, f) → ∃ x ∈ A, nnF i e x ≠ nnF j f x := by
    intro i j e he f hf hne
    by_cases h1 : i = j
    · subst h1
      have h2 : e ≠ f := fun h => hne (by rw [h])
      obtain ⟨r, hr⟩ := L3 e he f hf h2
      refine ⟨orow base r, hoA r, ?_⟩
      rw [nnF_eq, nnF_eq]; apply dne; simp only [ho]; tauto
    · refine ⟨crow i, hcA _, ?_⟩
      rw [nnF_eq, nnF_eq]; apply dne; simp [hc, h1, Ne.symm h1]

  have haa : ∀ i j, ∀ e ∈ E, ∀ f ∈ E, ∀ d d' : Bool, (i, e, d) ≠ (j, f, d') →
      ∃ x ∈ A, arcF i e d x ≠ arcF j f d' x := by
    intro i j e he f hf d d' hne
    by_cases h1 : (e, d) = (f, d')
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      have hij : i ≠ j := fun h => hne (by rw [h])
      obtain ⟨s, hs⟩ := hperm i j hij e he d
      refine ⟨xrow T perm s, hxA s, ?_⟩
      rw [arcF_eq, arcF_eq]
      simp only [hx, ne_eq, decide_eq_decide]
      exact hs
    · obtain ⟨r, hr⟩ := L4 e he f hf d d' h1
      refine ⟨orow base r, hoA r, ?_⟩
      rw [arcF_eq, arcF_eq]
      simp only [ho, ne_eq, decide_eq_decide]
      exact hr
  have hP0v : ∀ (i : Fin m) (e : Fin n × Fin n) d, arcF i e d (orow base r0) = false := by
    intro i e d; rw [arcF_eq]; simp [hP0]
  have hcv : ∀ (i j : Fin m) (e : Fin n × Fin n) d, arcF i e d (crow (n := n) j) = false := by
    intro i j e d; rw [arcF_eq]; simp [hc]
  constructor
  · rintro (⟨v, hv⟩ | ⟨i, ⟨e, he⟩, _ | d⟩) (⟨w, hw⟩ | ⟨j, ⟨f, hf⟩, _ | d'⟩) hab
    · exact hnn v w (fun h => hab (by subst h; rfl))
    · exact hvn v j f hf
    · exact ⟨_, hP0A, by simp [gf, hP0, hP0v]⟩
    · obtain ⟨x, hx, h⟩ := hvn w i e he; exact ⟨x, hx, fun h' => h h'.symm⟩
    · exact hnnnn i j e he f hf (fun h => hab (by simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl))
    · exact ⟨_, hP0A, by simp [gf, hP0, hP0v]⟩
    · exact ⟨_, hP0A, by simp [gf, hP0, hP0v]⟩
    · exact ⟨_, hP0A, by simp [gf, hP0, hP0v]⟩
    · exact haa i j e he f hf d d' (fun h => hab (by
        simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl))
  · intro a g hg
    rcases hL g hg with rfl | rfl | ⟨w, rfl⟩ | ⟨j, f, hf, rfl | rfl⟩ | ⟨s, hs, rfl⟩
    · rcases a with ⟨v, hv⟩ | ⟨i, ⟨e, he⟩, _ | d⟩
      · exact ⟨_, hP0A, by simp [gf, hP0]⟩
      · exact ⟨_, hP0A, by simp [gf, hP0]⟩
      · obtain ⟨r, hr⟩ := L5 e he d
        refine ⟨orow base r, hoA r, ?_⟩
        show arcF i e d (orow base r) ≠ false
        rw [arcF_eq]; intro h; rw [decide_eq_false_iff_not] at h; apply h; simpa [ho] using hr
    · rcases a with ⟨v, hv⟩ | ⟨i, ⟨e, he⟩, _ | d⟩
      · exact ⟨crow v.1, hcA _, by simp [gf, hc]⟩
      · exact ⟨crow i, hcA _, by simp [gf, hc]⟩
      · exact ⟨_, hP0A, by simp [gf, hP0v]⟩
    · rcases a with ⟨v, hv⟩ | ⟨i, ⟨e, he⟩, _ | d⟩
      · exact ⟨_, hP0A, by simp [gf, hP0]⟩
      · exact ⟨_, hP0A, by simp only [gf]; rw [nnF_eq]; simp [hP0]⟩
      · exact ⟨crow w.1, hcA _, by simp only [gf, hcv]; simp [hc]⟩
    · rcases a with ⟨v, hv⟩ | ⟨i, ⟨e, he⟩, _ | d⟩
      · exact ⟨crow v.1, hcA _, by simp [gf, hc] <;> tauto⟩
      · exact ⟨crow i, hcA _, by simp only [gf]; rw [nnF_eq]; simp [hc, sameF]⟩
      · exact ⟨_, hP0A, by simp [gf, hP0v, hP0]⟩
    · rcases a with ⟨v, hv⟩ | ⟨i, ⟨e, he⟩, _ | d⟩
      · exact ⟨_, hP0A, by simp [gf, hP0]⟩
      · exact ⟨_, hP0A, by simp [gf, hP0]⟩
      · obtain ⟨r, hr⟩ := L6 e he d f hf
        refine ⟨orow base r, hoA r, ?_⟩
        simp only [gf]; rw [arcF_eq, nsameF_eq]; apply dne; simp only [ho]; tauto
    · rcases a with ⟨v, hv⟩ | ⟨i, ⟨e, he⟩, _ | d⟩
      · exact hnn v s (fun h => hv (h ▸ hs))
      · obtain ⟨x, hx, h⟩ := hvn s i e he; exact ⟨x, hx, fun h' => h h'.symm⟩
      · exact ⟨_, hP0A, by simp [gf, hP0, hP0v]⟩

lemma main_iff {t q : ℕ} (E : Finset (Fin n × Fin n)) (S : Wd m n) (A : Finset (Wd m n))
    (L : List (Wd m n → Bool)) (need : Finset (Wd m n → Bool)) (p : ℕ)
    (base : Fin t → Finset (Fin n)) (T : Fin q → Finset (Fin n))
    (perm : Fin m → Equiv.Perm (Fin q)) (r0 : Fin t) (hr0 : base r0 = ∅)
    (hoA : ∀ r, orow (m := m) base r ∈ A) (hxA : ∀ s, xrow T perm s ∈ A) (hcA : ∀ i, crow (n := n) i ∈ A)
    (hLiff : ∀ g, g ∈ L ↔ ((g = fun _ => false) ∨ (g = fun _ => true) ∨ (∃ v, g = bitF v) ∨
      (∃ i, ∃ e ∈ E, g = sameF i e ∨ g = nsameF i e) ∨ ∃ s ∈ S, g = negF s))
    (hneed : ∀ f, f ∈ need ↔ ((∃ v, f = negF v) ∨
      ∃ i, ∃ e ∈ E, f = nnF i e ∨ f = arcF i e true ∨ f = arcF i e false))
    (hEne : E.Nonempty)
    (hconnE : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) → Z = ∅ ∨ Z = Finset.univ)
    (L1 : ∀ a b : Fin n, a ≠ b → ∃ r, ¬(a ∈ base r ↔ b ∈ base r))
    (L2 : ∀ v : Fin n, ∀ e ∈ E, ∃ r, ¬(v ∈ base r ↔ (e.1 ∈ base r ∨ e.2 ∈ base r)))
    (L3 : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∃ r,
      ¬((e.1 ∈ base r ∨ e.2 ∈ base r) ↔ (f.1 ∈ base r ∨ f.2 ∈ base r)))
    (L4 : ∀ e ∈ E, ∀ f ∈ E, ∀ d d' : Bool, (e, d) ≠ (f, d') → ∃ r,
      ¬(arcP base r e d ↔ arcP base r f d'))
    (L5 : ∀ e ∈ E, ∀ d : Bool, ∃ r, arcP base r e d)
    (L6 : ∀ e ∈ E, ∀ d : Bool, ∀ f ∈ E, ∃ r,
      ¬(arcP base r e d ↔ ¬(f.1 ∈ base r ↔ f.2 ∈ base r)))
    (hperm : ∀ i j : Fin m, i ≠ j → ∀ e ∈ E, ∀ d : Bool,
      ∃ s, ¬(arcP T (perm i s) e d ↔ arcP T (perm j s) e d)) :
    (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
      C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i, ∃ v ∈ S, v.1 = i) ∧ n * m + 3 * (m * E.card) - S.card ≤ p := by
  have hScard : S.card ≤ m * n := by
    have := Finset.card_le_univ S; simpa [Fintype.card_prod] using this
  have e1 : m * (E.card * 3) = 3 * (m * E.card) := by ring
  have e2 : n * m = m * n := by ring
  constructor
  · rintro ⟨C, hm, hr, -, hp, hf⟩
    refine ⟨?_, ?_⟩
    · by_contra hcov
      push Not at hcov
      obtain ⟨i, hi⟩ := hcov
      obtain ⟨e0, he0⟩ := hEne
      obtain ⟨j, -, hj⟩ := hf (negF (i, e0.1)) ((hneed _).2 (Or.inl ⟨_, rfl⟩))
      refine mono_contra L C hm (orow base r0) (crow i) ?_ j _ (hj _ (hoA r0)) (hj _ (hcA i))
        (by simp [orow, hr0]) (by simp [crow])
      intro g hg hgx
      rcases (hLiff g).1 hg with rfl | rfl | ⟨w, rfl⟩ | ⟨j', f, hf', rfl | rfl⟩ | ⟨s, hs, rfl⟩
      · cases hgx
      · rfl
      · simp [orow, hr0] at hgx
      · simp [crow]
      · simp [orow, hr0] at hgx
      · have := hi s hs; simp [crow, this]
    · have hsep := seps E S A L base T perm r0 hr0 hoA hxA hcA (fun g hg => (hLiff g).1 hg)
        L1 L2 L3 L4 L5 L6 hperm
      have hcnt := count_lb (gf E S) A L C (by
        intro a
        apply hf
        rw [hneed]
        rcases a with ⟨v, hv⟩ | ⟨i, ⟨e, he⟩, _ | d⟩
        · exact Or.inl ⟨v, rfl⟩
        · exact Or.inr ⟨i, e, he, Or.inl rfl⟩
        · cases d
          · exact Or.inr ⟨i, e, he, Or.inr (Or.inr rfl)⟩
          · exact Or.inr ⟨i, e, he, Or.inr (Or.inl rfl)⟩) hsep.1 hsep.2
      rw [card_iota] at hcnt
      omega
  · rintro ⟨hcov, hp⟩
    have hconn : ∀ K : Wd m n, S ⊆ K → (∀ i, ∀ e ∈ E, ((i, e.1) ∈ K ↔ (i, e.2) ∈ K)) →
        K = Finset.univ := by
      intro K hSK hK
      apply Finset.eq_univ_of_forall
      intro v
      rcases hconnE (Finset.univ.filter (fun u => (v.1, u) ∈ K)) (by
          intro e he; simpa using hK v.1 e he) with h | h
      · exfalso
        obtain ⟨s, hs, hs1⟩ := hcov v.1
        have : s.2 ∈ Finset.univ.filter (fun u => (v.1, u) ∈ K) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hs1]; exact hSK hs
        rw [h] at this; simp at this
      · have : v.2 ∈ Finset.univ.filter (fun u => (v.1, u) ∈ K) := by rw [h]; simp
        simpa using this
    obtain ⟨C, hm, hr, hsz, hneg, hD⟩ := upper L E S
      (fun v => (hLiff _).2 (Or.inr (Or.inr (Or.inl ⟨v, rfl⟩))))
      (fun i e he => ⟨(hLiff _).2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, e, he, Or.inl rfl⟩)))),
        (hLiff _).2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, e, he, Or.inr rfl⟩))))⟩)
      (fun s hs => (hLiff _).2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hs, rfl⟩))))) hconn
    have hL0 : 0 < L.length := by
      have : (fun _ => false) ∈ L := (hLiff _).2 (Or.inl rfl)
      exact List.length_pos_of_mem this
    refine ⟨⟨C.gates, 0⟩, hm, hr, by simp [Circuit.size]; omega, ?_, ?_⟩
    · simp only [Circuit.size] at hsz ⊢; omega
    · intro f hfn
      have hav : Avail L C f := by
        rcases (hneed f).1 hfn with ⟨v, rfl⟩ | ⟨i, e, he, rfl | rfl | rfl⟩
        · exact hneg v
        · exact (hD i e he).1
        · exact (hD i e he).2.1
        · exact (hD i e he).2.2
      obtain ⟨j, hj, hjv⟩ := hav
      exact ⟨j, hj, fun x _ => hjv x⟩

end

section

lemma fiber_card {q : ℕ} (P : Fin q → Prop) [DecidablePred P] (τ : Equiv.Perm (Fin q)) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin q) => ∀ s, (P (σ s) ↔ P (τ s)))).card *
      Nat.choose q (Finset.univ.filter P).card ≤ q.factorial := by
  classical
  set f : Fin q → Bool := fun a => decide (P a) with hf
  have h1 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin q) => ∀ s, (P (σ s) ↔ P (τ s)))).card =
      Fintype.card {g : Equiv.Perm (Fin q) // f ∘ g = f} := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr ?_
    refine (Equiv.mulRight τ⁻¹).subtypeEquiv ?_
    intro σ
    constructor
    · intro h
      funext x
      have := h (τ⁻¹ x)
      simp only [Function.comp, hf, Equiv.coe_mulRight, Equiv.Perm.coe_mul] at this ⊢
      simp only [Equiv.apply_symm_apply, Equiv.Perm.inv_def] at this
      exact decide_eq_decide.mpr this
    · intro h s
      have := congrFun h (τ s)
      simp only [Function.comp, hf, Equiv.coe_mulRight, Equiv.Perm.coe_mul] at this
      simp only [Equiv.symm_apply_apply, Equiv.Perm.inv_def] at this
      exact decide_eq_decide.mp this
  rw [h1, DomMulAct.stabilizer_card]
  simp only [Fintype.prod_bool]
  have ht : Fintype.card {a // f a = true} = (Finset.univ.filter P).card := by
    rw [Fintype.card_subtype]; congr 1
  have hfl : Fintype.card {a // f a = false} = q - (Finset.univ.filter P).card := by
    have := Fintype.card_subtype_compl (fun a => f a = true)
    rw [← ht]
    simp only [Fintype.card_fin, Bool.not_eq_true] at this
    rw [this]
  rw [ht, hfl]
  have hle : (Finset.univ.filter P).card ≤ q := by
    calc _ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_filter_le _ _
      _ = q := by simp
  have := Nat.choose_mul_factorial_mul_factorial hle
  nlinarith [this]

lemma perm_step {n q k : ℕ} (E : Finset (Fin n × Fin n)) (T : Fin q → Finset (Fin n))
    (hlay : ∀ e ∈ E, ∀ d : Bool, k * (2 * E.card) <
      Nat.choose q (Finset.univ.filter (fun r => arcP T r e d)).card)
    (P : ℕ → Equiv.Perm (Fin q)) :
    ∃ σ : Equiv.Perm (Fin q), ∀ j < k, ∀ e ∈ E, ∀ d : Bool,
      ∃ s, ¬ (arcP T (σ s) e d ↔ arcP T (P j s) e d) := by
  classical
  set N0 := k * (2 * E.card) with hN0
  let fib : ℕ × (Fin n × Fin n) × Bool → Finset (Equiv.Perm (Fin q)) := fun z =>
    Finset.univ.filter (fun σ : Equiv.Perm (Fin q) => ∀ s, (arcP T (σ s) z.2.1 z.2.2 ↔ arcP T (P z.1 s) z.2.1 z.2.2))
  let I := Finset.range k ×ˢ (E ×ˢ (Finset.univ : Finset Bool))
  have hI : I.card = N0 := by
    simp only [I, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool, hN0]
    ring
  have hfib : ∀ z ∈ I, (fib z).card * (N0 + 1) ≤ q.factorial := by
    intro z hz
    simp only [I, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hz
    have h1 := fiber_card (fun r => arcP T r z.2.1 z.2.2) (P z.1)
    have h2 := hlay z.2.1 hz.2 z.2.2
    calc (fib z).card * (N0 + 1) ≤ (fib z).card *
          Nat.choose q (Finset.univ.filter (fun r => arcP T r z.2.1 z.2.2)).card :=
          Nat.mul_le_mul_left _ h2
      _ ≤ _ := h1
  have hsum : (∑ z ∈ I, (fib z).card) * (N0 + 1) ≤ N0 * q.factorial := by
    rw [Finset.sum_mul]
    calc ∑ z ∈ I, (fib z).card * (N0 + 1) ≤ ∑ z ∈ I, q.factorial := Finset.sum_le_sum hfib
      _ = N0 * q.factorial := by rw [Finset.sum_const, hI, smul_eq_mul]
  have hlt : (I.biUnion fib).card < (Finset.univ : Finset (Equiv.Perm (Fin q))).card := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have h3 := Finset.card_biUnion_le (s := I) (t := fib)
    have hpos := Nat.factorial_pos q
    by_contra hc
    push Not at hc
    have : q.factorial * (N0 + 1) ≤ N0 * q.factorial :=
      le_trans (Nat.mul_le_mul_right _ (le_trans hc h3)) hsum
    nlinarith
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨σ, fun j hj e he d => ?_⟩
  by_contra hc
  push Not at hc
  apply hσ
  rw [Finset.mem_biUnion]
  refine ⟨(j, e, d), ?_, ?_⟩
  · simp [I, hj, he]
  · simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
    intro s
    by_contra h
    exact h (by simpa using hc s)

lemma perm_exists {n q m : ℕ} (E : Finset (Fin n × Fin n)) (T : Fin q → Finset (Fin n))
    (hlay : ∀ e ∈ E, ∀ d : Bool, (m - 1) * (2 * E.card) <
      Nat.choose q (Finset.univ.filter (fun r => arcP T r e d)).card) :
    ∃ perm : Fin m → Equiv.Perm (Fin q), ∀ i j : Fin m, i ≠ j → ∀ e ∈ E, ∀ d : Bool,
      ∃ s, ¬ (arcP T (perm i s) e d ↔ arcP T (perm j s) e d) := by
  have key : ∀ k ≤ m, ∃ P : ℕ → Equiv.Perm (Fin q), ∀ i < k, ∀ j < k, i ≠ j → ∀ e ∈ E, ∀ d : Bool,
      ∃ s, ¬ (arcP T (P i s) e d ↔ arcP T (P j s) e d) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun _ => 1, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨P, hP⟩ := ih (by omega)
      have hlay' : ∀ e ∈ E, ∀ d : Bool, k * (2 * E.card) <
          Nat.choose q (Finset.univ.filter (fun r => arcP T r e d)).card := by
        intro e he d
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) (hlay e he d)
      obtain ⟨σ, hσ⟩ := perm_step E T hlay' P
      refine ⟨fun i => if i = k then σ else P i, ?_⟩
      intro i hi j hj hij e he d
      by_cases hik : i = k
      · have hjk : j ≠ k := by omega
        simp only [hik, hjk, ite_true, ite_false]
        exact hσ j (by omega) e he d
      · by_cases hjk : j = k
        · simp only [hik, hjk, ite_true, ite_false]
          obtain ⟨s, hs⟩ := hσ i (by omega) e he d
          exact ⟨s, fun h => hs h.symm⟩
        · simp only [hik, hjk, ite_false]
          exact hP i (by omega) j (by omega) hij e he d
  obtain ⟨P, hP⟩ := key m le_rfl
  refine ⟨fun i => P i, fun i j hij e he d => hP i i.2 j j.2 (fun h => hij (Fin.ext h)) e he d⟩

end

lemma arith3 {a b c d N M : ℕ} (h1 : a ≤ N) (h2 : b ≤ M) (h3 : c = N + M) (h4 : c + d = a + b) :
    a = N ∧ b = M ∧ d = 0 := by omega

lemma add3 {u a b c t q m : ℕ} (h : u ≤ a + b + c) (ha : a ≤ t) (hb : b ≤ q) (hc : c ≤ m) :
    u ≤ m + t + q := by omega

end PEqualNP.Outside.L_meta_57322

theorem PEqualNP.Outside.L_meta_57322 :
∀ (n t q : Nat) (E : Finset (Fin n × Fin n)) (base : Fin t → Finset (Fin n)),
  E.Nonempty → 0 < q → (∀ e ∈ E, e.1 < e.2) →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) → Z = ∅ ∨ Z = Finset.univ) →
  (∃ r, base r = ∅) → (∀ r, base r ≠ Finset.univ) →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let label := fun i : Fin n => Finset.univ.filter (fun r => i ∈ base r)
  let ends := E.image (fun e => label e.1 ∪ label e.2)
  let arcs := E.image (fun e => label e.1 \ label e.2) ∪ E.image (fun e => label e.2 \ label e.1)
  ((Finset.univ.image label ∪ ends).card = n + E.card) →
  arcs.card = 2*E.card →
  (∀ d ∈ arcs, d.Nonempty ∧ ∀ e ∈ E,
    let u := (label e.1 \ label e.2) ∪ (label e.2 \ label e.1)
    d ≠ u ∧ d ≠ Finset.univ \ u) →
  let works := fun (m : Nat) (extra : Fin q → Finset (Fin m × Fin n)) =>
    let X := Fin m × Fin n
    let W := Finset X
    let comp := fun i : Fin m => (Finset.univ : Finset X).filter (fun v => v.1 = i)
    let norm := fun z : W => z.filter (fun v => ¬ comp v.1 ⊆ z)
    let original := (Finset.univ : Finset (Fin t)).image (fun r =>
      (Finset.univ : Finset X).filter (fun v => v.2 ∈ base r))
    let patterns := (original ∪ Finset.univ.image extra).image norm
    let edges : Finset (X × X) := (Finset.univ ×ˢ E).image
      (fun p : Fin m × (Fin n × Fin n) => ((p.1,p.2.1),(p.1,p.2.2)))
    let bit := fun (i : X) (x : W) => decide (i ∈ x)
    let neg := fun (i : X) (x : W) => !(bit i x)
    let same := fun (e : X × X) (x : W) => bit e.1 x == bit e.2 x
    let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
      edges.image same ∪ edges.image (fun e x => !(same e x))
    let need := Finset.univ.image neg ∪ edges.image (fun e x => neg e.1 x && neg e.2 x) ∪
      edges.image (fun e x => bit e.1 x && neg e.2 x) ∪
      edges.image (fun e x => neg e.1 x && bit e.2 x)
    ∃ A : Finset W, A.image norm = patterns ∧ A.card ≤ m+t+q ∧
      ∀ (S : W) (p : Nat),
        let L := (raw ∪ S.image neg).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
          C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
            ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (∀ i, ∃ v ∈ S, v.1 = i) ∧ n*m+3*edges.card-S.card ≤ p
  ∀ (template : Fin q → Finset (Fin n)) (m : Nat), 0 < m →
    let layer := fun (u v : Fin n) => Nat.choose q
      ((Finset.univ : Finset (Fin q)).filter (fun r => u ∈ template r ∧ v ∉ template r)).card
    (∀ e ∈ E, (m-1)*(2*E.card) < layer e.1 e.2 ∧ (m-1)*(2*E.card) < layer e.2 e.1) →
    ∃ perm : Fin m → Equiv.Perm (Fin q),
      works m (fun r => (Finset.univ : Finset (Fin m × Fin n)).filter
        (fun v => v.2 ∈ template (perm v.1 r))) := by
  open PEqualNP.Outside.L_meta_57322 in
  intro n t q E base hEne hq hlt hconnE hr0 hfull label ends arcs hcard harcs hdiff works
    template m hm layer hlayer
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hlab : ∀ v r, r ∈ label v ↔ v ∈ base r := by intro v r; simp [label]
  obtain ⟨r0, hr0⟩ := hr0

  have hs1 : (Finset.univ.image label).card ≤ n := Finset.card_image_le.trans (by simp)
  have ht1 : ends.card ≤ E.card := Finset.card_image_le
  have hu := Finset.card_union_add_card_inter (Finset.univ.image label) ends
  obtain ⟨hs1eq', ht1eq, hd0⟩ := arith3 hs1 ht1 hcard hu
  have hs1eq : (Finset.univ.image label).card = (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hs1eq'
  have hinter : Finset.univ.image label ∩ ends = ∅ := Finset.card_eq_zero.mp hd0
  have hinjl := Finset.card_image_iff.mp hs1eq
  have hinje := Finset.card_image_iff.mp ht1eq
  have L1 : ∀ a b : Fin n, a ≠ b → ∃ r, ¬(a ∈ base r ↔ b ∈ base r) := by
    intro a b hab
    by_contra h
    push Not at h
    apply hab
    apply hinjl (Finset.mem_coe.mpr (Finset.mem_univ a)) (Finset.mem_coe.mpr (Finset.mem_univ b))
    ext r; rw [hlab, hlab]; exact h r
  have L2 : ∀ v : Fin n, ∀ e ∈ E, ∃ r, ¬(v ∈ base r ↔ (e.1 ∈ base r ∨ e.2 ∈ base r)) := by
    intro v e he
    by_contra h
    push Not at h
    have heq : label v = label e.1 ∪ label e.2 := by
      ext r; rw [Finset.mem_union, hlab, hlab, hlab]; exact h r
    have hmem : label v ∈ Finset.univ.image label ∩ ends := by
      rw [Finset.mem_inter]
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image.mpr ⟨e, he, heq.symm⟩⟩
    rw [hinter] at hmem; simp at hmem
  have L3 : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∃ r,
      ¬((e.1 ∈ base r ∨ e.2 ∈ base r) ↔ (f.1 ∈ base r ∨ f.2 ∈ base r)) := by
    intro e he f hf hef
    by_contra h
    push Not at h
    apply hef
    apply hinje (Finset.mem_coe.mpr he) (Finset.mem_coe.mpr hf)
    ext r; simp only [Finset.mem_union, hlab]; exact h r

  set I1 := E.image (fun e => label e.1 \ label e.2) with hI1
  set I2 := E.image (fun e => label e.2 \ label e.1) with hI2
  have hu2 := Finset.card_union_add_card_inter I1 I2
  obtain ⟨hI1c, hI2c, hd2⟩ := arith3 (Finset.card_image_le (s := E)) (Finset.card_image_le (s := E))
    (harcs.trans (two_mul _)) hu2
  have hI12 : I1 ∩ I2 = ∅ := Finset.card_eq_zero.mp hd2
  have hinj1 := Finset.card_image_iff.mp hI1c
  have hinj2 := Finset.card_image_iff.mp hI2c
  let dset : (Fin n × Fin n) → Bool → Finset (Fin t) := fun e d =>
    cond d (label e.1 \ label e.2) (label e.2 \ label e.1)
  have harcP : ∀ r e d, arcP base r e d ↔ r ∈ dset e d := by
    intro r e d; cases d <;> simp [dset, hlab, arcP]
  have hdmem : ∀ e ∈ E, ∀ d, dset e d ∈ arcs := by
    intro e he d; cases d
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
  have L4 : ∀ e ∈ E, ∀ f ∈ E, ∀ d d' : Bool, (e, d) ≠ (f, d') → ∃ r,
      ¬(arcP base r e d ↔ arcP base r f d') := by
    intro e he f hf d d' hne
    by_contra h
    push Not at h
    have heq : dset e d = dset f d' := by
      ext r; rw [← harcP, ← harcP]; exact h r
    cases d <;> cases d'
    · apply hne; congr 1
      exact hinj2 (Finset.mem_coe.mpr he) (Finset.mem_coe.mpr hf) heq
    · have : dset e false ∈ I1 ∩ I2 := Finset.mem_inter.mpr
        ⟨heq ▸ Finset.mem_image_of_mem _ hf, Finset.mem_image_of_mem _ he⟩
      rw [hI12] at this; simp at this
    · have : dset e true ∈ I1 ∩ I2 := Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem _ he, heq ▸ Finset.mem_image_of_mem _ hf⟩
      rw [hI12] at this; simp at this
    · apply hne; congr 1
      exact hinj1 (Finset.mem_coe.mpr he) (Finset.mem_coe.mpr hf) heq
  have L5 : ∀ e ∈ E, ∀ d : Bool, ∃ r, arcP base r e d := by
    intro e he d
    obtain ⟨r, hr⟩ := (hdiff _ (hdmem e he d)).1
    exact ⟨r, (harcP r e d).2 hr⟩
  have L6 : ∀ e ∈ E, ∀ d : Bool, ∀ f ∈ E, ∃ r,
      ¬(arcP base r e d ↔ ¬(f.1 ∈ base r ↔ f.2 ∈ base r)) := by
    intro e he d f hf
    have h1 := ((hdiff _ (hdmem e he d)).2 f hf).1
    by_contra h
    push Not at h
    apply h1
    ext r
    rw [← harcP, h r]
    simp only [Finset.mem_union, Finset.mem_sdiff, hlab]
    tauto
  obtain ⟨perm, hperm⟩ := perm_exists (m := m) E template (by
    intro e he d
    have h := hlayer e he
    cases d
    · convert h.2 using 3
      ext r; simp [arcP]
    · convert h.1 using 3
      ext r; simp [arcP])
  refine ⟨perm, ?_⟩
  simp only [works]
  let extra : Fin q → Finset (Fin m × Fin n) := fun r =>
    Finset.univ.filter (fun v => v.2 ∈ template (perm v.1 r))
  let comp' : Fin m → Finset (Fin m × Fin n) := fun i => Finset.univ.filter (fun v => v.1 = i)
  let orig : Fin t → Finset (Fin m × Fin n) := fun r => Finset.univ.filter (fun v => v.2 ∈ base r)
  have hed : (Finset.image (fun p : Fin m × (Fin n × Fin n) => ((p.1, p.2.1), (p.1, p.2.2)))
      (Finset.univ ×ˢ E)).card = m * E.card := by
    rw [Finset.card_image_of_injective, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    obtain ⟨⟨h1, h2⟩, -, h3⟩ := hab
    exact Prod.ext h1 (Prod.ext h2 h3)
  refine ⟨Finset.univ.image orig ∪ Finset.univ.image extra ∪ Finset.univ.image comp', ?_, ?_, ?_⟩
  · rw [Finset.image_union]
    apply Finset.union_eq_left.mpr
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [Finset.mem_image] at hw
    obtain ⟨i, -, rfl⟩ := hw
    refine Finset.mem_image.mpr ⟨orig r0, Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
    ext v
    simp [orig, comp', hr0]
    intro h1
    rw [Finset.subset_iff]
    simp [h1]
  · exact add3 (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))
      (Finset.card_image_le.trans (by simp))
  · intro S p
    rw [hed]
    refine main_iff E S _ _ _ p base template perm r0 hr0 ?_ ?_ ?_ ?_ ?_ hEne hconnE
      L1 L2 L3 L4 L5 L6 hperm
    · intro r
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨r, Finset.mem_univ _, by ext v; simp [orow, orig]⟩))
    · intro r
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨r, Finset.mem_univ _, by ext v; simp [xrow, extra]⟩))
    · intro i
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_univ _, by ext v; simp [crow, comp']⟩)
    · intro g
      rw [Finset.mem_toList]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_product]
      constructor
      · rintro (((((h | h) | ⟨a, rfl⟩) | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨a, ha, rfl⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨a, by funext x; (try dsimp only); congr <;> exact Subsingleton.elim _ _⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p.1, p.2, hp, Or.inl (by funext x; (try dsimp only); congr <;> exact Subsingleton.elim _ _)⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p.1, p.2, hp, Or.inr (by funext x; (try dsimp only); congr <;> exact Subsingleton.elim _ _)⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, by funext x; (try dsimp only); congr <;> exact Subsingleton.elim _ _⟩)))
      · rintro (h | h | ⟨a, rfl⟩ | ⟨i, e, he, rfl | rfl⟩ | ⟨a, ha, rfl⟩)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a, by funext x; (try dsimp only); congr <;> exact Subsingleton.elim _ _⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨_, ⟨(i, e), he, rfl⟩, by funext x; (try dsimp only); congr <;> exact Subsingleton.elim _ _⟩))
        · exact Or.inl (Or.inr ⟨_, ⟨(i, e), he, rfl⟩, by funext x; (try dsimp only); congr <;> exact Subsingleton.elim _ _⟩)
        · exact Or.inr ⟨a, ha, by funext x; (try dsimp only); congr <;> exact Subsingleton.elim _ _⟩
    · intro f
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product]
      constructor
      · rintro (((⟨a, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
        · exact Or.inl ⟨a, by funext x; (try dsimp only); congr <;> exact Subsingleton.elim _ _⟩
        · exact Or.inr ⟨p.1, p.2, hp, Or.inl (by funext x; (try dsimp only); congr <;> exact Subsingleton.elim _ _)⟩
        · exact Or.inr ⟨p.1, p.2, hp, Or.inr (Or.inl (by
            funext x; simp only [arcF, if_true]; congr <;> exact Subsingleton.elim _ _))⟩
        · exact Or.inr ⟨p.1, p.2, hp, Or.inr (Or.inr (by
            funext x; simp only [arcF, Bool.false_eq_true, if_false]; congr <;> exact Subsingleton.elim _ _))⟩
      · rintro (⟨a, rfl⟩ | ⟨i, e, he, rfl | rfl | rfl⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨a, by funext x; (try dsimp only); congr <;> exact Subsingleton.elim _ _⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨_, ⟨(i, e), he, rfl⟩, by
            funext x; (try dsimp only); congr <;> exact Subsingleton.elim _ _⟩))
        · exact Or.inl (Or.inr ⟨_, ⟨(i, e), he, rfl⟩, by
            funext x; simp only [arcF, if_true]; congr <;> exact Subsingleton.elim _ _⟩)
        · exact Or.inr ⟨_, ⟨(i, e), he, rfl⟩, by
            funext x; simp only [arcF, Bool.false_eq_true, if_false]; congr <;> exact Subsingleton.elim _ _⟩
