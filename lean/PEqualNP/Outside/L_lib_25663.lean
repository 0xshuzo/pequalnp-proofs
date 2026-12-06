import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace PEqualNP.Outside.L_lib_25663

open Classical
open scoped Sym2

private theorem geometry {n : Nat} (T : SimpleGraph (Fin n)) (ht : T.IsTree)
    (a b : Fin n) (hab : T.Adj a b) (hlt : a < b) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let D := Finset.univ.filter (fun i => T.dist i a < T.dist i b)
    let L := Finset.univ.filter (fun u => (Finset.univ.filter (fun v => T.Adj u v)).card = 1)
    a ∈ D ∧ b ∉ D ∧ (∀ i, i ∉ D ↔ T.dist i b < T.dist i a) ∧
      (∀ f : Fin n × Fin n, f.1 < f.2 → T.Adj f.1 f.2 → f ≠ (a,b) →
        (f.1 ∈ D ↔ f.2 ∈ D)) ∧
      (L.filter (· ∈ D)).Nonempty ∧ (L.filter (· ∉ D)).Nonempty := by
  classical
  dsimp only
  have avoid {i r s : Fin n} (hi : T.dist i r < T.dist i s) :
      (T.deleteEdges {s(r,s)}).Reachable i r := by
    obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist i r
    refine SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨p, fun he => ?_⟩
    have hs := p.snd_mem_support_of_mem_edges he
    have hd := T.dist_le (p.takeUntil s hs)
    have hl := p.length_takeUntil_le_length hs
    omega

  have cross {r s x y : Fin n} (hrs : T.Adj r s) (hxy : T.Adj x y)
      (hx : T.dist x r < T.dist x s) (hy : T.dist y s < T.dist y r) :
      s(x,y) = s(r,s) := by
    by_contra h
    have hxy' : (T.deleteEdges {s(r,s)}).Adj x y :=
      SimpleGraph.deleteEdges_adj.mpr ⟨hxy, by simpa using h⟩
    have hy' := avoid hy
    rw [Sym2.eq_swap (a := s) (b := r)] at hy'
    exact SimpleGraph.isBridge_iff.mp
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic hrs)
      (((avoid hx).symm.trans hxy'.reachable).trans hy')
  have leaf {r s : Fin n} (hrs : T.Adj r s) :
      ∃ x, T.dist x r < T.dist x s ∧ (Finset.univ.filter (fun v => T.Adj x v)).card = 1 := by
    let side := Finset.univ.filter (fun x => T.dist x r < T.dist x s)
    have hr : r ∈ side := by simp [side, T.dist_eq_one_iff_adj.mpr hrs]
    obtain ⟨x, hx, hmax⟩ := side.exists_max_image (fun v => T.dist v s) ⟨r, hr⟩
    have hx' := (Finset.mem_filter.mp hx).2
    obtain ⟨p, hp, hlen⟩ := ht.connected.exists_path_of_dist x s
    have hxs : x ≠ s := by
      rintro rfl
      simp at hx'
    have hsnd := p.adj_snd (p.not_nil_of_ne hxs)
    refine ⟨x, hx', Finset.card_eq_one.mpr ⟨p.snd, ?_⟩⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hxy => ?_, fun he => he ▸ hsnd⟩
    have hle : T.dist y s ≤ T.dist x s := by
      by_cases hy : T.dist y r < T.dist y s
      · exact hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
      · have htie := ht.dist_ne_of_adj y hrs
        have he := Sym2.eq_iff.mp (cross hrs hxy hx' (by omega))
        rcases he with ⟨_, rfl⟩ | ⟨h, _⟩
        · simp
        · exact (hxs h).elim
    have hstep := ht.dist_eq_dist_add_one_of_adj s hxy
    rw [T.dist_comm (u := s) (v := x), T.dist_comm (u := s) (v := y)] at hstep
    obtain ⟨q, hq⟩ := ht.connected.exists_walk_length_eq_dist y s
    have hshort : (q.cons hxy).length = T.dist x s := by
      rw [SimpleGraph.Walk.length_cons, hq]
      omega
    have he := Subtype.mk.inj (ht.isAcyclic.subsingleton_path x s |>.elim
      ⟨q.cons hxy, (q.cons hxy).isPath_of_length_eq_dist hshort⟩ ⟨p, hp⟩)
    simpa [SimpleGraph.Walk.snd_cons] using congrArg SimpleGraph.Walk.snd he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hn (i : Fin n) : ¬ T.dist i a < T.dist i b ↔ T.dist i b < T.dist i a := by
    have := ht.dist_ne_of_adj i hab
    omega
  refine ⟨by simp [T.dist_eq_one_iff_adj.mpr hab], by simp, hn, ?_, ?_, ?_⟩
  · rintro ⟨x,y⟩ hxy hadj hne
    dsimp only at *
    have hdiff : s(x,y) ≠ s(a,b) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hne rfl
      · exact (not_lt_of_gt hlt) hxy
    constructor
    · intro hx
      by_contra hy
      exact hdiff (cross hab hadj hx ((hn y).mp hy))
    · intro hy
      by_contra hx
      exact hdiff (Sym2.eq_swap.trans (cross hab hadj.symm hy ((hn x).mp hx)))
  · obtain ⟨x, hx, h⟩ := leaf hab
    exact ⟨x, by simp [h, hx]⟩
  · obtain ⟨x, hx, h⟩ := leaf hab.symm
    exact ⟨x, by simp [h, hx.le]⟩

end PEqualNP.Outside.L_lib_25663

namespace PEqualNP.Outside.L_lib_25663

open Classical

private theorem direction {V : Type} [DecidableEq V] (P : Nat → V → Finset V → Nat)
    (x y : V) (X Y L : Finset V) (k : Nat) (hk : 0 < k) (hX : X.Nonempty)
    (sat : ∀ i ∈ X, ∀ S : Finset V, S ⊆ L.erase i → S.card < k →
      ∀ C, min (P 0 x {i}) (P 0 y (S ∩ Y)) ≤ C → ∀ c, P c i S = P (min c C) i S)
    (exactCut : ∀ i ∈ X, ∀ S : Finset V, S ⊆ Y → S.card < k →
      ∀ c, P c i S = min c (min (P 0 x {i}) (P 0 y S))) :
    let m := min (X.sup (fun i => P 0 x {i}))
      ((Y.powerset.filter (fun S => S.card < k)).sup (P 0 y))
    (∀ i ∈ X, ∀ S : Finset V, S ⊆ L.erase i → S.card < k →
      ∀ C, m ≤ C → ∀ c, P c i S = P (min c C) i S) ∧
    ∃ i ∈ X, ∃ S : Finset V, S ⊆ Y ∧ S.card < k ∧ ∀ c, P c i S = min c m := by
  classical
  dsimp only
  let F := Y.powerset.filter (fun S => S.card < k)
  have hF (S : Finset V) : S ∈ F ↔ S ⊆ Y ∧ S.card < k := by simp [F]
  constructor
  · intro i hi S hs hcard C hC c
    apply sat i hi S hs hcard C _ c
    exact (min_le_min (Finset.le_sup (f := fun j => P 0 x {j}) hi)
      (Finset.le_sup (f := P 0 y) ((hF _).2 ⟨Finset.inter_subset_right,
        lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left) hcard⟩))).trans hC
  · obtain ⟨i,hi,hei⟩ := Finset.exists_mem_eq_sup X hX (fun j => P 0 x {j})
    have hne : F.Nonempty := ⟨∅, (hF _).2 ⟨by simp, by simpa using hk⟩⟩
    obtain ⟨S,hS,heS⟩ := Finset.exists_mem_eq_sup F hne (P 0 y)
    obtain ⟨hs,hc⟩ := (hF S).1 hS
    exact ⟨i, hi, S, hs, hc, fun c => by
      rw [exactCut i hi S hs hc, hei, ← heS]⟩

private theorem sideDirection {V : Type} [DecidableEq V]
    (P : Nat → V → Finset V → Nat) (x y : V) (D L X Y : Finset V)
    (hx : x ∉ L) (hy : y ∉ L)
    (hX : ∀ i, i ∈ X ↔ i ∈ L ∧ i ∈ D) (hY : ∀ i, i ∈ Y ↔ i ∈ L ∧ i ∉ D)
    (k : Nat) (hk : 0 < k) (hne : X.Nonempty)
    (cut : ∀ i ∈ D, i ≠ x → ∀ S : Finset V, i ∉ S → y ∉ S →
      let m := min (P 0 x {i}) (P 0 y (S.filter (· ∉ D)))
      (∀ C, m ≤ C → ∀ c, P c i S = P (min c C) i S) ∧
      ((∀ j ∈ S, j ∉ D) → ∀ c, P c i S = min c m)) :
    let m := min (X.sup (fun i => P 0 x {i}))
      ((Y.powerset.filter (fun S => S.card < k)).sup (P 0 y))
    (∀ i ∈ X, ∀ S : Finset V, S ⊆ L.erase i → S.card < k →
      ∀ C, m ≤ C → ∀ c, P c i S = P (min c C) i S) ∧
    ∃ i ∈ X, ∃ S : Finset V, S ⊆ Y ∧ S.card < k ∧ ∀ c, P c i S = min c m := by
  classical
  apply direction P x y X Y L k hk hne
  · intro i hi S hs _ C hm
    obtain ⟨hil,hid⟩ := (hX i).mp hi
    have sl : S ⊆ L := hs.trans (Finset.erase_subset ..)
    have eqs : S.filter (· ∉ D) = S ∩ Y := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_inter,hY]
      exact ⟨fun h => ⟨h.1, sl h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    apply (cut i hid (fun h => hx (h ▸ hil)) S
      (fun h => (Finset.mem_erase.mp (hs h)).1 rfl) (fun h => hy (sl h))).1 C
    simpa only [eqs] using hm
  · intro i hi S hs _
    obtain ⟨hil,hid⟩ := (hX i).mp hi
    have out (j) (hj : j ∈ S) := ((hY j).mp (hs hj)).2
    have eqs : S.filter (· ∉ D) = S := Finset.filter_true_of_mem out
    simpa only [eqs] using (cut i hid (fun h => hx (h ▸ hil)) S
      (fun h => out i h hid) (fun h => hy (((hY y).mp (hs h)).1))).2 out

end PEqualNP.Outside.L_lib_25663

namespace PEqualNP.Outside.L_lib_25663

open Classical

variable {V : Type*}

private def cr (U : Finset V) (e : V × V) : Prop :=
  (e.1 ∈ U ∧ e.2 ∉ U) ∨ (e.2 ∈ U ∧ e.1 ∉ U)

private noncomputable def cost (E : Finset (V × V)) (w : V × V → Nat) (U : Finset V) :=
  ∑ e ∈ E, if cr U e then w e else 0

private noncomputable def rate (w : V × V → Nat) (edge : V × V) (c : Nat) (f : V × V) :=
  if f = edge then c else w f

private noncomputable def iso (E : Finset (V × V)) (w : V × V → Nat) (v : V) (S : Finset V) :=
  sInf {B : Nat | ∃ U : Finset V, v ∈ U ∧ Disjoint U S ∧ B = cost E w U}

private theorem iso_le (E : Finset (V × V)) (w : V × V → Nat) {v : V} {S U : Finset V}
    (hv : v ∈ U) (hd : Disjoint U S) : iso E w v S ≤ cost E w U :=
  Nat.sInf_le ⟨U, hv, hd, rfl⟩

private theorem attained (E : Finset (V × V)) (w : V × V → Nat) {v : V} {S : Finset V}
    (hv : v ∉ S) : ∃ U : Finset V, v ∈ U ∧ Disjoint U S ∧ iso E w v S = cost E w U :=
  Nat.sInf_mem (s := {B : Nat | ∃ U : Finset V, v ∈ U ∧ Disjoint U S ∧ B = cost E w U})
    ⟨_, {v}, by simp, by simpa using hv, rfl⟩

variable [DecidableEq V]

private theorem cost_rate (E : Finset (V × V)) (w : V × V → Nat) (edge : V × V)
    (he : edge ∈ E) (c : Nat) (U : Finset V) :
    cost E (rate w edge c) U = cost E (rate w edge 0) U + (if cr U edge then c else 0) := by
  classical
  unfold cost
  rw [← Finset.sum_erase_add _ _ he, ← Finset.sum_erase_add _ _ he]
  have eq : (∑ f ∈ E.erase edge, if cr U f then rate w edge c f else 0) =
      ∑ f ∈ E.erase edge, if cr U f then rate w edge 0 f else 0 := by
    apply Finset.sum_congr rfl
    intro f hf
    simp [rate, (Finset.mem_erase.mp hf).1]
  by_cases h : cr U edge <;> simp [rate, h] at eq ⊢ <;> omega

private theorem repair_bound (E : Finset (V × V)) (w : V × V → Nat) (edge : V × V)
    (c : Nat) (U W Z : Finset V) (hZ : ¬ cr Z edge)
    (hc : ∀ f ∈ E, f ≠ edge → cr Z f → cr U f ∨ cr W f) :
    cost E (rate w edge c) Z ≤ cost E (rate w edge 0) U + cost E (rate w edge 0) W := by
  classical
  unfold cost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro f hf
  by_cases he : f = edge
  · subst f
    simp [hZ]
  by_cases hz : cr Z f
  · rcases hc f hf he hz with h | h <;> simp [hz, h, rate, he]
  · simp [hz]

private theorem not_cr_iff (Z : Finset V) (f : V × V) : ¬ cr Z f ↔ (f.1 ∈ Z ↔ f.2 ∈ Z) := by
  unfold cr
  tauto

private theorem repaired (E : Finset (V × V)) (w : V × V → Nat) (edge : V × V)
    (D : Finset V) (x y i : V) (S : Finset V)
    (hxy : edge = (x,y) ∨ edge = (y,x)) (hx : x ∈ D) (hy : y ∉ D)
    (hs : ∀ f ∈ E, f ≠ edge → (f.1 ∈ D ↔ f.2 ∈ D)) (hi : i ∈ D)
    (hix : i ≠ x) (hyS : y ∉ S) (c : Nat) (U : Finset V) (hiU : i ∈ U)
    (hdU : Disjoint U S) :
    iso E (rate w edge c) i S ≤ cost E (rate w edge 0) U +
      min (iso E (rate w edge 0) x {i}) (iso E (rate w edge 0) y (S.filter (· ∉ D))) := by
  classical
  rw [← min_add_add_left]
  apply le_min
  · obtain ⟨W, hxW, hdW, hw⟩ := attained E (rate w edge 0) (v := x) (S := {i})
      (by simpa using hix.symm)
    have hiW : i ∉ W := by simpa using hdW
    rw [hw]
    let Z := (U ∩ D) \ W
    apply (iso_le E _ (U := Z) (by simp [Z, hiU, hi, hiW])
      (hdU.mono_left (fun j hj => (Finset.mem_inter.mp (Finset.mem_sdiff.mp hj).1).1))).trans
    apply repair_bound
    · rcases hxy with rfl | rfl <;> simp [Z, cr, hxW, hy]
    · intro f hf hn hz
      by_contra! hh
      refine (not_cr_iff Z f).mpr ?_ hz
      simp only [Z, Finset.mem_sdiff, Finset.mem_inter, (not_cr_iff U f).mp hh.1,
        hs f hf hn, (not_cr_iff W f).mp hh.2]
  · obtain ⟨W, hyW, hdW, hw⟩ := attained E (rate w edge 0) (v := y)
      (S := S.filter (· ∉ D)) (by simp [hyS])
    rw [hw]
    let Z := (U ∩ D) ∪ (if x ∈ U then W \ D else ∅)
    have hZ : i ∈ Z := Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hiU, hi⟩)
    apply (iso_le E _ hZ ?_).trans
    · apply repair_bound
      · rcases hxy with rfl | rfl <;> by_cases h : x ∈ U <;> simp [Z, cr, h, hx, hy, hyW]
      · intro f hf hn hz
        by_contra! hh
        refine (not_cr_iff Z f).mpr ?_ hz
        by_cases hu : x ∈ U <;> simp [Z, hu, (not_cr_iff U f).mp hh.1, hs f hf hn,
          (not_cr_iff W f).mp hh.2]
    · apply Finset.disjoint_left.mpr
      intro j hj hjS
      rcases Finset.mem_union.mp hj with hj | hj
      · exact Finset.disjoint_left.mp hdU (Finset.mem_inter.mp hj).1 hjS
      · by_cases hu : x ∈ U
        · simp [hu] at hj
          exact Finset.disjoint_left.mp hdW hj.1 (Finset.mem_filter.mpr ⟨hjS, hj.2⟩)
        · simp [hu] at hj

private theorem cut_stable (E : Finset (V × V)) (w : V × V → Nat) (edge : V × V)
    (D : Finset V) (x y i : V) (S : Finset V) (he : edge ∈ E)
    (hxy : edge = (x,y) ∨ edge = (y,x)) (hx : x ∈ D) (hy : y ∉ D)
    (hs : ∀ f ∈ E, f ≠ edge → (f.1 ∈ D ↔ f.2 ∈ D)) (hi : i ∈ D)
    (hix : i ≠ x) (hiS : i ∉ S) (hyS : y ∉ S) (c cap : Nat)
    (hcap : min (iso E (rate w edge 0) x {i}) (iso E (rate w edge 0) y (S.filter (· ∉ D))) ≤ cap) :
    iso E (rate w edge c) i S = iso E (rate w edge (min c cap)) i S := by
  classical
  apply le_antisymm
  · obtain ⟨U, hiU, hdU, eq⟩ := attained E (rate w edge (min c cap)) hiS
    rw [eq, cost_rate E w edge he]
    have h := iso_le E (rate w edge c) hiU hdU
    rw [cost_rate E w edge he] at h
    have hb := repaired E w edge D x y i S hxy hx hy hs hi hix hyS c U hiU hdU
    by_cases hc : cr U edge <;> simp only [hc, ite_true, ite_false] at * <;> omega
  · obtain ⟨U, hiU, hdU, eq⟩ := attained E (rate w edge c) hiS
    rw [eq, cost_rate E w edge he]
    have h := iso_le E (rate w edge (min c cap)) hiU hdU
    rw [cost_rate E w edge he] at h
    by_cases hc : cr U edge <;> simp only [hc, ite_true, ite_false] at * <;> omega

private theorem cut_exact [Fintype V] (E : Finset (V × V)) (w : V × V → Nat) (edge : V × V)
    (D : Finset V) (x y i : V) (S : Finset V) (he : edge ∈ E)
    (hxy : edge = (x,y) ∨ edge = (y,x)) (hx : x ∈ D) (hy : y ∉ D)
    (hs : ∀ f ∈ E, f ≠ edge → (f.1 ∈ D ↔ f.2 ∈ D)) (hi : i ∈ D)
    (hix : i ≠ x) (hiS : i ∉ S) (hyS : y ∉ S) (hout : ∀ j ∈ S, j ∉ D) (c : Nat) :
    iso E (rate w edge c) i S = min c (min (iso E (rate w edge 0) x {i})
      (iso E (rate w edge 0) y (S.filter (· ∉ D)))) := by
  classical
  apply le_antisymm
  · have hd : Disjoint D S := Finset.disjoint_left.mpr (fun j hj hjs => hout j hjs hj)
    have hc : cr D edge := by rcases hxy with rfl | rfl <;> simp [cr, hx, hy]
    have hz : cost E (rate w edge 0) D = 0 := by
      apply Finset.sum_eq_zero
      intro f hf
      by_cases h : f = edge
      · subst f
        simp [rate]
      · simp [cr, hs f hf h]
    apply le_min
    · have h := iso_le E (rate w edge c) hi hd
      rw [cost_rate E w edge he, hz] at h
      simpa [hc] using h
    · simpa only [hz, zero_add] using repaired E w edge D x y i S hxy hx hy hs hi hix hyS c D hi hd
  · obtain ⟨U, hiU, hdU, eq⟩ := attained E (rate w edge c) hiS
    rw [eq, cost_rate E w edge he]
    by_cases hc : cr U edge
    · simp [hc]
    simp only [hc, ite_false, Nat.add_zero]
    apply le_trans (min_le_right _ _)
    by_cases hxU : x ∈ U
    · have hyU : y ∈ U := by
        rcases hxy with rfl | rfl <;> simp [cr, hxU] at hc <;> tauto
      exact (min_le_right _ _).trans (iso_le E _ hyU (hdU.mono_right (Finset.filter_subset _ _)))
    · have h := iso_le E (rate w edge 0) (U := Uᶜ) (v := x) (S := {i}) (by simpa using hxU)
          (by simpa using hiU)
      have eqc : cost E (rate w edge 0) Uᶜ = cost E (rate w edge 0) U := by
        apply Finset.sum_congr rfl
        intro f _
        have hh : cr Uᶜ f ↔ cr U f := by simp [cr]; tauto
        simp [hh]
      exact (min_le_left _ _).trans (h.trans_eq eqc)

private theorem cutProfile [Fintype V] (E : Finset (V × V)) (w : V × V → Nat) (edge : V × V)
    (D : Finset V) (x y i : V) (S : Finset V) (he : edge ∈ E)
    (hxy : edge = (x,y) ∨ edge = (y,x)) (hx : x ∈ D) (hy : y ∉ D)
    (hs : ∀ f ∈ E, f ≠ edge → (f.1 ∈ D ↔ f.2 ∈ D)) (hi : i ∈ D)
    (hix : i ≠ x) (hiS : i ∉ S) (hyS : y ∉ S) :
    let m := min (iso E (rate w edge 0) x {i}) (iso E (rate w edge 0) y (S.filter (· ∉ D)))
    (∀ cap, m ≤ cap → ∀ c, iso E (rate w edge c) i S = iso E (rate w edge (min c cap)) i S) ∧
      ((∀ j ∈ S, j ∉ D) → ∀ c, iso E (rate w edge c) i S = min c m) :=
  ⟨fun cap hc c => cut_stable E w edge D x y i S he hxy hx hy hs hi hix hiS hyS c cap hc,
    cut_exact E w edge D x y i S he hxy hx hy hs hi hix hiS hyS⟩

end PEqualNP.Outside.L_lib_25663

open PEqualNP.Outside.L_lib_25663

theorem PEqualNP.Outside.L_lib_25663 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (T : SimpleGraph (Fin n)) (_tree : T.IsTree),
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2)
  let degree := fun u : Fin n => (Finset.univ.filter (fun v => T.Adj u v)).card
  let L := Finset.univ.filter (fun u => degree u = 1)
  let crosses := fun (U : Finset (Fin n)) (e : Fin n × Fin n) =>
    (e.1 ∈ U ∧ e.2 ∉ U) ∨ (e.2 ∈ U ∧ e.1 ∉ U)
  let iso := fun (weights : Fin n × Fin n → Nat) (v : Fin n) (S : Finset (Fin n)) =>
    sInf {B : Nat | ∃ U : Finset (Fin n), v ∈ U ∧ Disjoint U S ∧
      B = ∑ e ∈ E, if crosses U e then weights e else 0}
  ∀ (w : Fin n × Fin n → Nat) (edge : Fin n × Fin n), edge ∈ E →
    edge.1 ∉ L → edge.2 ∉ L → ∀ (k : Nat), 2 ≤ k →
    let rate := fun (c : Nat) (f : Fin n × Fin n) => if f = edge then c else w f
    let A := L.filter (fun i => T.dist i edge.1 < T.dist i edge.2)
    let B := L.filter (fun i => T.dist i edge.2 < T.dist i edge.1)
    let reach := fun (root : Fin n) (side : Finset (Fin n)) =>
      side.sup (fun i => iso (rate 0) root {i})
    let fan := fun (root : Fin n) (side : Finset (Fin n)) =>
      (side.powerset.filter (fun S => S.card < k)).sup (fun S => iso (rate 0) root S)
    let cap := max (min (reach edge.1 A) (fan edge.2 B)) (min (reach edge.2 B) (fan edge.1 A))
    (∀ (c : Nat), ∀ i ∈ L, ∀ S : Finset (Fin n), S ⊆ L.erase i → S.card < k →
      iso (rate c) i S = iso (rate (min c cap)) i S) ∧
    ∃ i ∈ L, ∃ S : Finset (Fin n), S.card < k ∧ ((i ∈ A ∧ S ⊆ B) ∨ (i ∈ B ∧ S ⊆ A)) ∧
      ∀ c : Nat, iso (rate c) i S = min c cap) := by
  classical
  intro n T ht E deg L crosses iso0 w e he ha hb k hk r0 A B reach fan cap
  let D := @Finset.filter (Fin n) (fun i => T.dist i e.1 < T.dist i e.2)
    (fun _ => Classical.propDecidable _) Finset.univ
  let P := fun c => iso0 (r0 c)
  have hed (f) (hf : f ∈ E) : f.1 < f.2 ∧ T.Adj f.1 f.2 := by
    letI (p : Prop) : Decidable p := Classical.propDecidable p
    exact (Finset.mem_filter.mp hf).2
  obtain ⟨h1,h2,distSide,noncross,na,nb⟩ := geometry T ht e.1 e.2 (hed e he).2 (hed e he).1
  have memA (i) : i ∈ A ↔ i ∈ L ∧ i ∈ D := by simp [A,D]
  have memB (i) : i ∈ B ↔ i ∈ L ∧ i ∉ D := by
    letI (p : Prop) : Decidable p := Classical.propDecidable p
    rw [show (i ∉ D) ↔ _ from distSide i]
    exact Finset.mem_filter
  have neA : A.Nonempty := by
    letI (p : Prop) : Decidable p := Classical.propDecidable p
    obtain ⟨i, hi⟩ := na
    exact ⟨i, (memA i).2 (Finset.mem_filter.mp hi)⟩
  have neB : B.Nonempty := by
    letI (p : Prop) : Decidable p := Classical.propDecidable p
    obtain ⟨i, hi⟩ := nb
    exact ⟨i, (memB i).2 (Finset.mem_filter.mp hi)⟩
  have same (f) (hf : f ∈ E) (hne : f ≠ e) : f.1 ∈ D ↔ f.2 ∈ D :=
    noncross f (hed f hf).1 (hed f hf).2 hne
  have priceEq (c i S) : P c i S = iso E (rate w e c) i S := by
    unfold P iso0 iso cost cr crosses r0 rate
    congr!
  have cuts (x y : Fin n) (H : Finset (Fin n)) (ori : e = (x,y) ∨ e = (y,x))
      (hx : x ∈ H) (hy : y ∉ H)
      (hsame : ∀ f ∈ E, f ≠ e → (f.1 ∈ H ↔ f.2 ∈ H))
      (i : Fin n) (hi : i ∈ H) (hix : i ≠ x) (S : Finset (Fin n)) (his : i ∉ S) (hys : y ∉ S) :
      let m := min (P 0 x {i}) (P 0 y (S.filter (· ∉ H)))
      (∀ C, m ≤ C → ∀ c, P c i S = P (min c C) i S) ∧
      ((∀ j ∈ S, j ∉ H) → ∀ c, P c i S = min c m) := by
    simp only [priceEq]
    exact cutProfile E w e H x y i S he ori hx hy hsame hi hix his hys
  have leftSide := sideDirection P e.1 e.2 D L A B ha hb memA memB k (by omega) neA
    (cuts _ _ D (Or.inl rfl) h1 h2 same)
  have rightSide := sideDirection P e.2 e.1 Dᶜ L B A hb ha
    (fun i => by simpa only [Finset.mem_compl] using memB i)
    (fun i => by simpa only [Finset.mem_compl, not_not] using memA i) k (by omega) neB
    (cuts _ _ Dᶜ (Or.inr rfl) (Finset.mem_compl.mpr h2)
      (fun h => Finset.mem_compl.mp h h1) (fun f hf hn => by
        simpa only [Finset.mem_compl] using (same f hf hn).not))
  let mA := min (reach e.1 A) (fan e.2 B)
  let mB := min (reach e.2 B) (fan e.1 A)
  have fanEq (x) (Y : Finset (Fin n)) :
      (Y.powerset.filter (fun S => S.card < k)).sup (P 0 x) = fan x Y := by
    unfold fan
    congr!
  dsimp only at leftSide rightSide
  rw [fanEq] at leftSide rightSide
  constructor
  · intro c i hi S hs hc
    have hs' : S ⊆ L.erase i := by
      intro j hj
      apply Finset.mem_erase.mpr
      letI (p : Prop) : Decidable p := Classical.propDecidable p
      exact Finset.mem_erase.mp (hs hj)
    by_cases h : i ∈ D
    · exact leftSide.1 i ((memA i).2 ⟨hi,h⟩) S hs' hc cap (le_max_left mA mB) c
    · exact rightSide.1 i ((memB i).2 ⟨hi,h⟩) S hs' hc cap (le_max_right mA mB) c
  · rcases le_total mA mB with h | h
    · obtain ⟨i,hi,S,hs,hc,eqn⟩ := rightSide.2
      exact ⟨i, ((memB i).1 hi).1, S, hc, Or.inr ⟨hi,hs⟩, fun c => by
        change P c i S = min c (max mA mB)
        rw [max_eq_right h]
        exact eqn c⟩
    · obtain ⟨i,hi,S,hs,hc,eqn⟩ := leftSide.2
      exact ⟨i, ((memA i).1 hi).1, S, hc, Or.inl ⟨hi,hs⟩, fun c => by
        change P c i S = min c (max mA mB)
        rw [max_eq_left h]
        exact eqn c⟩
