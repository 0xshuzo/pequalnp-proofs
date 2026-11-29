import PEqualNP.Outside.L_meta_971
namespace LegalOwners
open PEqualNP.Outside.L_meta_971_aux
variable {n : Nat} {G : Fin n → Fin n → Prop} {D : Dag}
theorem factorFull (hS : Strict n D) (i : Fin n) (w : ℕ) (hch : sem_Chain n D i.val w)
    (Bs N : Finset (Fin n)) (hN : N ⊆ Bs)
    (h0 : val D (sem_ins i (sem_ind (Bs \ N))) w = false)
    (h1 : ∀ a ∈ N, val D (sem_ins i (sem_ind {a})) w = true)
    (hz : ∀ a ∈ N, val D (sem_ind {a}) w = false) :
    ∃ j s, j < D.length ∧ tag D j = true ∧ n + j ≤ w ∧
      sem_Chain n D i.val (src D (j, !s)) ∧ val D (sem_ind (Bs \ N)) (src D (j,s)) = false ∧ supp n D (src D (j, s)) ∩ Bs = N := by
  have hJ : ∀ c, sem_Chain n D i.val c → (val D (sem_ins i (sem_ind (Bs \ N))) c = true ∨
      ∃ j s, j < D.length ∧ tag D j = true ∧ n + j ≤ c ∧ sem_Chain n D i.val (src D (j, !s)) ∧
        fanout D (src D (j, !s)) = 1 ∧ val D (sem_ind (Bs \ N)) (src D (j, s)) = false) := by
    intro c hc
    induction hc with
    | refl => left; rw [val_input D _ _ i.isLt]; exact sem_ins_self i _
    | tail hab hbc ih =>
      obtain ⟨j, s, hj, rfl, rfl⟩ := sem_step_iff.mp hbc.1
      have hlt := sem_src_lt hS hj s
      rcases ih with hy | ⟨j', s', hj', ht', hle, hc', hf', hv'⟩
      · cases ht : tag D j
        · left
          rw [sem_val_gate_src hS _ hj s, ht, gop_false, hy]
          rfl
        · by_cases hq : val D (sem_ins i (sem_ind (Bs \ N))) (src D (j, !s)) = true
          · left
            rw [sem_val_gate_src hS _ hj s, ht, gop_true, hy, hq]
            rfl
          · right
            refine ⟨j, !s, hj, ht, le_refl _, by rw [Bool.not_not]; exact hab,
              by rw [Bool.not_not]; exact hbc.2, ?_⟩
            by_contra hc2
            rw [Bool.not_eq_false] at hc2
            exact hq (val_mono hS _ _ (sem_ins_ge i _) _ hc2)
      · right
        exact ⟨j', s', hj', ht', by omega, hc', hf', hv'⟩
  rcases hJ w hch with hy | ⟨j, s, hj, ht, hle, hc, hf, hv⟩
  · rw [h0] at hy
    exact absurd hy Bool.false_ne_true
  · refine ⟨j, s, hj, ht, hle, hc, hv, ?_⟩
    have hchg : sem_Chain n D i.val (n + j) :=
      Relation.ReflTransGen.tail hc ⟨sem_step_src hj (!s), hf⟩
    ext a
    rw [Finset.mem_inter]
    constructor
    · rintro ⟨ha1, ha2⟩
      by_contra haN
      have := sem_val_of_supp hS ha1 (x := sem_ind (Bs \ N))
        (by simp [sem_ind, ha2, haN])
      rw [hv] at this
      exact Bool.false_ne_true this
    · intro haN
      refine ⟨?_, hN haN⟩
      have hgne : val D (sem_ind {a}) (n + j) ≠ val D (sem_ins i (sem_ind {a})) (n + j) := by
        intro heq
        have h2 := sem_dom_eq_at hS _ _ i (sem_ins_agree i (sem_ind {a})) (n + j) w
          (sem_chain_dom_at hS hchg hle) heq
        rw [hz a haN, h1 a haN] at h2
        exact Bool.false_ne_true h2
      have hgy : val D (sem_ins i (sem_ind {a})) (n + j) = true := by
        by_contra hc2
        rw [Bool.not_eq_true] at hc2
        apply hgne
        rw [hc2]
        by_contra hc3
        rw [Bool.not_eq_false] at hc3
        rw [val_mono hS _ _ (sem_ins_ge i _) _ hc3] at hc2
        exact Bool.noConfusion hc2
      rw [sem_val_gate_src hS _ hj s, ht, gop_true, Bool.and_eq_true] at hgy
      have hind := sem_sibling_indep hS i hj s hc hf _ _ (sem_ins_agree i (sem_ind {a}))
      rw [hgy.1, sem_ind_single] at hind
      exact mem_supp.mpr hind

variable [DecidableRel G]

theorem exactFullAt (hS : Strict n D) (i : Fin n) (w : ℕ) (hch : sem_Chain n D i.val w)
    (Bs : Finset (Fin n))
    (h0 : ∀ S : Finset (Fin n), S ⊆ Bs → (∀ a ∈ S, ¬ G i a) →
      val D (sem_ins i (sem_ind S)) w = false)
    (h1 : ∀ a ∈ Bs, G i a →
      val D (sem_ins i (sem_ind {a})) w = true ∧ val D (sem_ind {a}) w = false) :
    ∃ j s, j < D.length ∧ tag D j = true ∧ n + j ≤ w ∧
      sem_Chain n D i.val (src D (j, !s)) ∧
      val D (sem_ind (Bs \ Bs.filter (fun a => G i a))) (src D (j,s)) = false ∧
      ∀ a ∈ Bs, (a ∈ supp n D (src D (j, s)) ↔ G i a) := by
  classical
  obtain ⟨j, s, hj, ht, hle, hc, hdark, hsupp⟩ := factorFull hS i w hch Bs (Bs.filter (fun a => G i a))
    (Finset.filter_subset _ _)
    (h0 _ Finset.sdiff_subset (fun a ha hia => by
      rw [Finset.mem_sdiff, Finset.mem_filter] at ha
      exact ha.2 ⟨ha.1, hia⟩))
    (fun a ha => (h1 a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2).1)
    (fun a ha => (h1 a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2).2)
  refine ⟨j, s, hj, ht, hle, hc, hdark, fun a ha => ?_⟩
  constructor
  · intro has
    have : a ∈ supp n D (src D (j, s)) ∩ Bs := Finset.mem_inter.mpr ⟨has, ha⟩
    rw [hsupp, Finset.mem_filter] at this
    exact this.2
  · intro hia
    have : a ∈ Bs.filter (fun a => G i a) := Finset.mem_filter.mpr ⟨ha, hia⟩
    rw [← hsupp] at this
    exact (Finset.mem_inter.mp this).1

theorem pathFull (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D)
    (Bs : Finset (Fin n)) (hBs : ∀ a ∈ Bs, ∀ b ∈ Bs, ¬ G a b) {i : Fin n}
    (hch : sem_Chain n D i.val (outW n D)) :
    ∃ j s, j < D.length ∧ tag D j = true ∧ sem_Chain n D i.val (src D (j, !s)) ∧
      val D (sem_ind (Bs \ Bs.filter (fun a => G i a))) (src D (j,s)) = false ∧
      ∀ a ∈ Bs, (a ∈ supp n D (src D (j, s)) ↔ G i a) := by
  obtain ⟨j, s, hj, ht, -, hc, hdark, hsupp⟩ := exactFullAt (G := G) hS i (outW n D) hch Bs
    (fun S hS1 hS2 => by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      rcases sem_ins_ind_edge hG ((hC _).mp hc) with ⟨a, ha, hia⟩ | ⟨a, ha, b, hb, hab⟩
      · exact hS2 a ha hia
      · exact hBs a (hS1 ha) b (hS1 hb) hab)
    (fun a _ hia => by
      constructor
      · exact (hC _).mpr ⟨i, a, hia, sem_ins_self i _, by simp [sem_ins, sem_ind]⟩
      · by_contra hc
        rw [Bool.not_eq_false, sem_ind_single] at hc
        exact sem_single_no_edge hG a ((hC _).mp hc))
  exact ⟨j, s, hj, ht, hc, hdark, hsupp⟩


theorem sharedFull (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D)
    (Bs : Finset (Fin n)) (hBs : ∀ a ∈ Bs, ∀ b ∈ Bs, ¬ G a b) {i j : Fin n} {w : ℕ}
    (hch : sem_Chain n D i.val w) (hdj : sem_Dom n D w j.val)
    (hnsub : ∃ a ∈ Bs, G j a ∧ ¬ G i a) :
    ∃ k s, k < D.length ∧ tag D k = true ∧ n + k ≤ w ∧
      sem_Chain n D i.val (src D (k, !s)) ∧
      val D (sem_ind (Bs \ Bs.filter (fun a => G i a))) (src D (k,s)) = false ∧
      ∀ a ∈ Bs, (a ∈ supp n D (src D (k, s)) ↔ G i a) := by
  classical
  have hX0 : ¬ sem_Edge G (sem_ins i (sem_ind (Bs.filter (fun a => ¬ G i a)))) := by
    intro hc
    rcases sem_ins_ind_edge hG hc with ⟨a, ha, hia⟩ | ⟨a, ha, b, hb, hab⟩
    · exact (Finset.mem_filter.mp ha).2 hia
    · exact hBs a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
  obtain ⟨a0, ha0, hja0, hia0⟩ := hnsub
  have hX1 : sem_Edge G (sem_ins j (sem_ins i (sem_ind (Bs.filter (fun a => ¬ G i a))))) :=
    ⟨j, a0, hja0, sem_ins_self j _, by simp [sem_ins, sem_ind, ha0, hia0]⟩
  have hwX := (sem_dom_split hS hC _ j w hdj hX0 hX1).1
  refine exactFullAt hS i w hch Bs (fun S hS1 hS2 => ?_) (fun a _ hia => ?_)
  · by_contra hc
    rw [Bool.not_eq_false] at hc
    have hmono := val_mono hS (sem_ins i (sem_ind S))
      (sem_ins i (sem_ind (Bs.filter (fun a => ¬ G i a)))) (fun k hk => by
        simp only [sem_ins, sem_ind, Bool.or_eq_true, decide_eq_true_eq] at hk ⊢
        rcases hk with hk | hk
        · exact Or.inl hk
        · exact Or.inr (Finset.mem_filter.mpr ⟨hS1 hk, hS2 k hk⟩)) w hc
    rw [hwX] at hmono
    exact Bool.false_ne_true hmono
  · have h2 := sem_dom_split hS hC (sem_ind {a}) i w (sem_chain_dom hS hch)
      (by rw [sem_ind_single]; exact sem_single_no_edge hG a)
      ⟨i, a, hia, sem_ins_self i _, by simp [sem_ins, sem_ind]⟩
    exact ⟨h2.2, h2.1⟩


def okay (D : Dag) (B : Finset (Fin n)) (G : Fin n → Fin n → Prop) [DecidableRel G] (i : Fin n) :=
  ∃ (j : Nat) (s : Bool), j<D.length ∧ tag D j=true ∧ sem_Chain n D i.val (src D (j,!s)) ∧
    val D (sem_ind (B \ B.filter (G i))) (src D (j,s))=false ∧
    ∀ a∈B, (a∈supp n D (src D (j,s)) ↔ G i a)

theorem missing (graph : sem_Gr G) (live : StrictLive n D) (sem : sem_Comp n G D)
    (B J : Finset (Fin n)) (stable : ∀a∈B,∀b∈B,¬G a b)
    (inc : J⊆ineligSet n D) (different : ∀i∈J,∀j∈J,i≠j → ∃a∈B,G j a ∧ ¬G i a) :
    ∃ K ⊆ J, (J \ K).card ≤ Bzero n D ∧ ∀i∈K, okay D B G i := by
  classical
  let K := J.filter (okay D B G)
  let Z := J \ K
  have bad {i} (hi : i∈Z) : ¬okay D B G i := by
    intro yes
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,yes⟩)
  have owner (i) (hi : i∈Z) :
      ∃ b, sem_Chain n D i.val b ∧ 2≤fanout D b ∧ supp n D b=∅ := by
    rcases sem_inelig_reach graph live sem (inc (Finset.mem_sdiff.mp hi).1) with path | has
    · obtain ⟨j,s,hj,tag,chain,dark,atS⟩ := pathFull graph live.1 sem B stable path
      exact (bad hi ⟨j,s,hj,tag,chain,dark,atS⟩).elim
    · exact has
  let w (i : Fin n) := if h : i∈Z then (owner i h).choose else 0
  have spec (i) (hi : i∈Z) : sem_Chain n D i.val (w i) ∧ 2≤fanout D (w i) ∧ supp n D (w i)=∅ := by
    simpa [w,hi] using (owner i hi).choose_spec
  have unique : Set.InjOn w (↑Z) := by
    intro i hi j hj same
    by_contra ne
    have di := (spec i hi).1
    have dj := (spec j hj).1
    rw [←same] at dj
    obtain ⟨k,s,hk,tag,_,chain,dark,atS⟩ := sharedFull graph live.1 sem B stable
      di (sem_chain_dom live.1 dj) (different i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).1 ne)
    exact bad hi ⟨k,s,hk,tag,chain,dark,atS⟩
  have subset : Z.image w ⊆ (inner n D).filter (fun v => ¬(supp n D v).Nonempty) := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    exact sem_bzero_mem live.1 (spec i hi).2.1 (spec i hi).2.2
  have upper := Finset.sum_le_sum_of_subset (f:=fun v=>fanout D v-1) subset
  have lower : (Z.image w).card ≤ ∑ v∈Z.image w, (fanout D v-1) := by
    calc
      _ = ∑ _v∈Z.image w, (1:Nat) := by simp
      _ ≤ _ := Finset.sum_le_sum (by
        intro v hv
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
        have pos := (spec i hi).2.1
        omega)
  rw [Finset.card_image_of_injOn unique] at lower
  exact ⟨K,Finset.filter_subset _ _,lower.trans upper,fun _ h => (Finset.mem_filter.mp h).2⟩
theorem clampFamily {J : Type} (hG : sem_Gr G) (hs : Strict n D) (hc : sem_Comp n G D)
    (B : Finset (Fin n)) (stable : ∀ a ∈ B, ∀ b ∈ B, ¬ G a b)
    (label : J → Fin n) (one : Function.Injective label) (p : Fin n)
    (near : ∀ i, G (label i) p) (inside : ∀ i a, G (label i) a → a ∈ B)
    (road : ∀ i, okay D B G (label i)) :
    ∃ (j : J → Nat) (s : J → Bool),
      Function.Injective j ∧ Function.Injective (fun i => src D (j i,s i)) ∧
      (∀ i, j i < D.length ∧ tag D (j i) = true ∧ n ≤ src D (j i,s i)) ∧
      (∀ i k, n+j i ≠ src D (j k,s k)) ∧
      ∀ i (x : Fin n → Bool), x p = true →
        val D x (src D (j i,s i)) = true ∧
        val D x (n+j i) = val D x (src D (j i,!s i)) := by
  classical
  choose j s hj ht chain shadow sigs using road
  have get (i : J) (a : Fin n) (ha : a ∈ B) :
      val D (single a) (src D (j i,s i)) = true ↔ G (label i) a := by
    exact mem_supp.symm.trans (sigs i a ha)
  have light (i : J) := (get i p (inside i p (near i))).mpr (near i)
  have dark (i : J) : val D (single p) (src D (j i,!s i)) = false := by
    apply (sem_dom_split hs hc (single p) (label i) _ (sem_chain_dom hs (chain i))
      (sem_single_no_edge hG p) ?_).1
    exact ⟨label i,p,near i,sem_ins_self _ _,by simp [sem_ins,single]⟩
  have wi : Function.Injective (fun i => src D (j i,s i)) := by
    intro i k e
    by_contra d
    obtain ⟨a,edge,off⟩ := hG.2.2.1 _ _ (fun u => d (one u))
    have y := (get i a (inside i a edge)).mpr edge
    change src D (j i,s i) = src D (j k,s k) at e
    rw [e] at y
    exact off ((get k a (inside i a edge)).mp y)
  have ji : Function.Injective j := by
    intro i k e
    by_cases b : s i = s k
    · apply wi
      simp only [e,b]
    · have b' : s i = !s k := by cases l : s i <;> cases r : s k <;> simp_all
      have y := light i
      rw [e,b',dark] at y
      contradiction
  refine ⟨j,s,ji,wi,?_,?_,?_⟩
  · intro i
    refine ⟨hj i,ht i,?_⟩
    by_contra! w
    let v : Fin n := ⟨src D (j i,s i),w⟩
    obtain ⟨a,ha,d⟩ := hG.2.2.2 (label i) v
    have z := (get i a (inside i a ha)).mpr ha
    rw [val_input D _ _ w] at z
    exact d ((of_decide_eq_true z).symm)
  · intro i k eq
    have y := light k
    rw [← eq,sem_val_gate_src hs _ (hj i) (s i),ht i,gop_true,dark] at y
    simp at y
  · intro i x on
    have bright := val_mono hs (single p) x (fun q v => by
      have eq : q = p := of_decide_eq_true v
      simpa only [eq] using on) _ (light i)
    refine ⟨bright,?_⟩
    rw [sem_val_gate_src hs _ (hj i) (s i),ht i,gop_true,bright]
    simp

end LegalOwners
