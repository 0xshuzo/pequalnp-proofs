import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1609

open Finset

private theorem isolated (d b n s : Nat) :
    let A := Fin (d+b) → Fin (d*n+(b+s))
    let score := fun (w : Fin (d+b) → Fin 2) =>
      if ∀ j : Fin (d+b), j.val < d → w j = 1 then (1 : Int) else 0
    ∃ B : Finset A, B.card = n^d * Nat.choose (s+b) b ∧
      ∀ t ∈ B, ∃ (c : Fin (d*n+(b+s)) → Fin 2) (D : Finset (Fin (d*n+(b+s)))),
        D.card ≤ s ∧ ∀ u ∈ B, ((∀ j, u j ∉ D) ∧ score (fun j => c (u j)) ≠ 0) ↔ u = t := by
  classical
  dsimp only
  let V := Fin (b+s)
  let T := (univ : Finset V).powersetCard b
  let K := Fin (d*n+(b+s))
  let left (i : Fin d) (v : Fin n) : K := Fin.castAdd (b+s) (finProdFinEquiv (i,v))
  let right : V ↪ K := Fin.natAddEmb (d*n)
  have hl {i j : Fin d} {v w : Fin n} : left i v = left j w ↔ i = j ∧ v = w := by
    change Fin.castAddEmb _ (finProdFinEquiv (i,v)) = Fin.castAddEmb _ (finProdFinEquiv (j,w)) ↔ _
    rw [Function.Embedding.apply_eq_iff_eq, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  have hne (i : Fin d) (v : Fin n) (x : V) : left i v ≠ right x := by
    intro he
    have hh := congrArg Fin.val he
    change (finProdFinEquiv (i,v)).val = d*n+x.val at hh
    have := (finProdFinEquiv (i,v)).isLt
    omega
  let emb (z : (Fin d → Fin n) × T) : Fin (d+b) → K :=
    Fin.addCases (fun i => left i (z.1 i))
      (fun j => right (z.2.val.orderEmbOfFin (mem_powersetCard.mp z.2.prop).2 j))
  let B := univ.image emb
  have sep (z : (Fin d → Fin n) × T) :
      ∃ (c : K → Fin 2) (D : Finset K), D.card ≤ s ∧
        ∀ y, ((∀ j, emb y j ∉ D) ∧
          (if ∀ j : Fin (d+b), j.val < d → c (emb y j) = 1 then (1:Int) else 0) ≠ 0) ↔ y = z := by
    let c (x : K) : Fin 2 := if ∃ i, x = left i (z.1 i) then 1 else 0
    let D := (univ \ z.2.val).map right
    have hz := (mem_powersetCard.mp z.2.prop).2
    refine ⟨c, D, ?_, fun y => ?_⟩
    · simp [D, card_sdiff_of_subset (subset_univ _), hz, V]
    · constructor
      · rintro ⟨avoid, on⟩
        have hon : ∀ j : Fin (d+b), j.val < d → c (emb y j) = 1 := by
          by_contra hn
          simp [hn] at on
        apply Prod.ext
        · funext i
          have h := hon (Fin.castAdd b i) i.isLt
          simp only [emb, Fin.addCases_left, c, ite_eq_left_iff, zero_ne_one,
            imp_false, not_not] at h
          obtain ⟨j,hj⟩ := h
          obtain ⟨rfl, hv⟩ := hl.mp hj
          exact hv
        · apply Subtype.ext
          apply eq_of_subset_of_card_le _ (by rw [hz, (mem_powersetCard.mp y.2.prop).2])
          intro x hx
          obtain ⟨j,hj⟩ := (y.2.val.orderIsoOfFin (mem_powersetCard.mp y.2.prop).2).surjective ⟨x,hx⟩
          have he := congrArg Subtype.val hj
          change y.2.val.orderEmbOfFin (mem_powersetCard.mp y.2.prop).2 j = x at he
          have hh := avoid (Fin.natAdd d j)
          simpa [emb, he, D] using hh
      · intro hy
        subst y
        constructor
        · intro j
          refine Fin.addCases (fun i => ?_) (fun i => ?_) j
          · simpa [emb, D] using fun (v : V) (_ : v ∉ z.2.val) => (hne i (z.1 i) v).symm
          · simp [emb, D, orderEmbOfFin_mem]
        · have on (j : Fin (d+b)) : j.val < d → c (emb z j) = 1 := by
            refine Fin.addCases (fun i _ => ?_) (fun i h => ?_) j
            · simp [emb, c, hl]
            · simp at h
          rw [ite_eq_left on]
          decide
  have inj : Function.Injective emb := by
    intro y z h
    obtain ⟨c,D,_,hs⟩ := sep z
    exact (hs y).mp (h ▸ (hs z).mpr rfl)
  refine ⟨B, ?_, ?_⟩
  · simp [B, card_image_of_injective _ inj, Fintype.card_prod,
      T, V, Nat.add_comm b s]
  · intro t ht
    obtain ⟨z,_,rfl⟩ := mem_image.mp ht
    obtain ⟨c,D,hD,hs⟩ := sep z
    refine ⟨c,D,hD,?_⟩
    intro u hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp hu
    rw [hs, inj.eq_iff]

private theorem selectRows {X I : Type} [Fintype X] [Fintype I] (v : X → I → ℚ) :
    ∃ G : Finset X, G.card ≤ Fintype.card I ∧ ∀ w : I → ℚ,
      (∃ x, (∑ i, w i * v x i) ≠ 0) → ∃ x ∈ G, (∑ i, w i * v x i) ≠ 0 := by
  classical
  obtain ⟨J, f, hf, hspan, hli⟩ := exists_linearIndependent' ℚ v
  let _ := Fintype.ofInjective f hf
  refine ⟨univ.image f, ?_, ?_⟩
  · simpa [card_image_of_injective _ hf, Module.finrank_fintype_fun_eq_card] using
      hli.fintype_card_le_finrank
  · rintro w ⟨x,hx⟩
    by_contra! hn
    let l : (I → ℚ) →ₗ[ℚ] ℚ := ∑ i, w i • LinearMap.proj i
    have he (u : I → ℚ) : l u = ∑ i, w i * u i := by simp [l]
    have hs : Submodule.span ℚ (Set.range (v ∘ f)) ≤ l.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (he _).trans (hn _ (mem_image_of_mem _ (mem_univ j)))
    rw [hspan] at hs
    exact hx ((he _).symm.trans (hs (Submodule.subset_span (Set.mem_range_self x))))

private theorem erasePoly {k r : Nat} (D : Finset (Fin k)) (hD : D.card < r) :
    ∃ w : Fin r → ℚ, ∀ x : Fin k, (∑ i, w i * (x.val : ℚ)^i.val) ≠ 0 ↔ x ∉ D := by
  classical
  let p : Polynomial ℚ := ∏ x ∈ D, (Polynomial.X - Polynomial.C (x.val : ℚ))
  have hd : p.natDegree < r := by
    apply lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _)
    simp only [Polynomial.natDegree_X_sub_C]
    simpa using hD
  refine ⟨fun i => p.coeff i.val, fun x => ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i * (x.val : ℚ)^i),
    ← Polynomial.eval_eq_sum_range' hd]
  simp only [p, Polynomial.eval_prod, prod_ne_zero_iff, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
  constructor
  · exact fun h hx => h x hx rfl
  · intro hx y hy he
    exact hx ((Fin.ext (by exact_mod_cast he) : x = y) ▸ hy)

private noncomputable def Hits {A : Type} {m : Nat} (p : A → Prop) (E : Finset (Fin m))
    (B : Fin m → Finset A) : Finset (Fin m) := by
  classical
  exact univ.filter (fun i => i ∉ E ∧ ∃ t ∈ B i, p t)

private theorem memHits {A : Type} {m : Nat} (p : A → Prop) (E : Finset (Fin m))
    (B : Fin m → Finset A) (i : Fin m) :
    i ∈ Hits p E B ↔ i ∉ E ∧ ∃ t ∈ B i, p t := by
  classical
  simp [Hits]

private theorem compress {A Q I : Type} [Fintype A] [Fintype I] {m : Nat}
    (p : Q → A → Prop) (v : A → I → ℚ)
    (hw : ∀ q, ∃ w : I → ℚ, ∀ t, (∑ j, w j * v t j) ≠ 0 ↔ p q t)
    (L : Nat) (B : Fin m → Finset A) :
    ∃ K : Fin m → Finset A, (∀ i, K i ⊆ B i) ∧
      (∀ q E, min (L-E.card) (Hits (p q) E B).card = min (L-E.card) (Hits (p q) E K).card) ∧
      ∑ i, (K i).card ≤ L * Fintype.card I := by
  classical
  let X := (i : Fin m) × B i
  let vec (x : X) (u : Fin L × I) := (x.1.val : ℚ)^u.1.val * v x.2.val u.2
  obtain ⟨G, hG, hsel⟩ := selectRows vec
  let K (i : Fin m) := (B i).filter fun t => ∃ h : t ∈ B i, (⟨i,⟨t,h⟩⟩ : X) ∈ G
  have hK i : K i ⊆ B i := filter_subset ..
  refine ⟨K,hK,?_,?_⟩
  · intro q E
    let T := Hits (p q) E K
    let S := Hits (p q) E B
    have sub : T ⊆ S := by
      intro i hi
      obtain ⟨_,he,t,ht,hp⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_univ _,he,t,hK _ ht,hp⟩
    change min _ S.card = min _ T.card
    by_contra h
    have hc := card_le_card sub
    have ht : T.card < L-E.card := by omega
    have hst : T.card < S.card := by omega
    obtain ⟨i,hi,hi'⟩ := not_subset.mp (fun h => (Nat.not_le_of_lt hst) (card_le_card h))
    obtain ⟨_,hiE,t,htB,hp⟩ := mem_filter.mp (show i ∈ Hits (p q) E B from hi)
    have hd : (E ∪ T).card < L := by have := card_union_le E T; omega
    obtain ⟨z,hz⟩ := erasePoly (E ∪ T) hd
    obtain ⟨w,hw'⟩ := hw q
    let wt (u : Fin L × I) := z u.1 * w u.2
    have test (x : X) : (∑ u, wt u * vec x u) ≠ 0 ↔ x.1 ∉ E ∪ T ∧ p q x.2.val := by
      rw [Fintype.sum_prod_type, ← hz, ← hw', ← mul_ne_zero_iff, sum_mul]
      apply iff_of_eq
      congr 2
      funext j
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      dsimp [wt,vec]
      ring
    obtain ⟨x,hx,hx'⟩ := hsel wt ⟨⟨i,⟨t,htB⟩⟩,(test _).mpr ⟨by simpa using And.intro hiE hi',hp⟩⟩
    obtain ⟨hout, hp'⟩ := (test x).mp hx'
    rw [mem_union, not_or] at hout
    apply hout.2
    exact mem_filter.mpr ⟨mem_univ _,hout.1,x.2.val,
      mem_filter.mpr ⟨x.2.prop,x.2.prop,hx⟩,hp'⟩
  · let f (x : X) : (i : Fin m) × A := ⟨x.1,x.2.val⟩
    have hs : univ.sigma K ⊆ G.image f := by
      rintro ⟨i,t⟩ h
      obtain ⟨_,ht⟩ := mem_sigma.mp h
      obtain ⟨_,hh,hg⟩ := mem_filter.mp ht
      exact mem_image.mpr ⟨⟨i,⟨t,hh⟩⟩,hg,rfl⟩
    rw [← card_sigma]
    exact (card_le_card hs).trans (card_image_le.trans (by simpa using hG))

private def diff {A : Type} (F : Finset A → ℤ) (S : Finset A) :=
  ∑ U ∈ S.powerset, (-1 : ℤ)^(S.card-U.card) * F U

private theorem invert {A : Type} (S : Finset A) (F : Finset A → ℤ) :
    ∑ U ∈ S.powerset, diff F U = F S := by
  classical
  induction S using Finset.induction_on generalizing F with
  | empty => simp [diff]
  | @insert x S hx ih =>
    rw [sum_powerset_insert hx]
    have h (T : Finset A) (hT : T ∈ S.powerset) :
        diff F (insert x T) = diff (fun U => F (insert x U)) T - diff F T := by
      have hxt : x ∉ T := fun h => hx (mem_powerset.mp hT h)
      simp only [diff, sum_powerset_insert hxt, card_insert_of_notMem hxt]
      rw [← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro U hU
      have hxu : x ∉ U := fun h => hxt (mem_powerset.mp hU h)
      have hle := card_le_card (mem_powerset.mp hU)
      rw [card_insert_of_notMem hxu, show T.card+1-U.card = (T.card-U.card)+1 by omega,
        show T.card+1-(U.card+1) = T.card-U.card by omega, pow_succ]
      ring
    rw [sum_congr rfl h, sum_sub_distrib, ih, ih]
    ring

private abbrev Blocks (a d : Nat) := ↥((univ : Finset (Fin a)).powersetCard d)

private theorem decompose {a d q : Nat} (had : d ≤ a) (base : Fin q)
    (score : (Fin a → Fin q) → ℤ)
    (hd : ∀ (w : Fin a → Fin q) (S : Finset (Fin a)), d < S.card →
      diff (fun U => score (fun j => if j ∈ U then w j else base)) S = 0) :
    ∃ g : (J : Blocks a d) → (J.val → Fin q) → ℤ, ∀ w,
      ∑ J, g J (fun j => w j.val) = score w := by
  classical
  let P := (univ : Finset (Finset (Fin a))).filter (fun S => S.card ≤ d)
  have ext (S : P) : ∃ J : Blocks a d, S.val ⊆ J.val := by
    obtain ⟨T,hT,_,hcard⟩ := exists_subsuperset_card_eq (subset_univ S.val)
      (mem_filter.mp S.prop).2 (by simpa using had)
    exact ⟨⟨T,mem_powersetCard.mpr ⟨subset_univ _,hcard⟩⟩,hT⟩
  choose pad hpad using ext
  let g (J : Blocks a d) (v : J.val → Fin q) :=
    ∑ S : P with pad S = J, diff (fun U => score (fun j =>
      if hj : j ∈ J.val then if j ∈ U then v ⟨j,hj⟩ else base else base)) S.val
  refine ⟨g, fun w => ?_⟩
  let F (U : Finset (Fin a)) := score (fun j => if j ∈ U then w j else base)
  calc
    _ = ∑ J, ∑ S : P with pad S = J, diff F S.val := by
      apply sum_congr rfl
      intro J _
      apply sum_congr rfl
      intro S hS
      have sub : S.val ⊆ J.val := (mem_filter.mp hS).2 ▸ hpad S
      apply sum_congr rfl
      intro U hU
      congr 2
      apply congrArg score
      funext j
      by_cases hj : j ∈ J.val
      · simp [hj]
      · have hnot : j ∉ U := fun h => hj (sub (mem_powerset.mp hU h))
        simp [hj,hnot]
    _ = ∑ S : P, diff F S.val := sum_fiberwise univ pad _
    _ = ∑ S ∈ P, diff F S := by rw [sum_subtype P (fun _ => Iff.rfl)]
    _ = ∑ S ∈ (univ : Finset (Fin a)).powerset, diff F S := by
      apply sum_subset (by simp)
      intro S _ hn
      exact hd w S (by simpa [P] using hn)
    _ = score w := by simpa [F] using invert (univ : Finset (Fin a)) F

private def shape {C : Type} [Fintype C] {b s : Nat} (hc : Fintype.card C = b)
    (e : C → Fin (s+1)) : Sym (Fin (s+1)) b :=
  ⟨univ.val.map e, by simp [hc]⟩

private noncomputable def tailVec {C : Type} [Fintype C] {b s : Nat} (hc : Fintype.card C = b)
    (x : C → ℚ) (M : Sym (Fin (s+1)) b) : ℚ := by
  classical
  exact ∑ e : C → Fin (s+1) with shape hc e = M, ∏ j, x j ^ (e j).val

private def mon {b s : Nat} (z : Fin (s+1) → ℚ) (M : Sym (Fin (s+1)) b) : ℚ :=
  (M.val.map z).prod

private theorem tailSum {C : Type} [Fintype C] {b s : Nat} (hc : Fintype.card C = b)
    (x : C → ℚ) (z : Fin (s+1) → ℚ) :
    ∑ M, mon z M * tailVec hc x M = ∏ j, ∑ i, z i * x j ^ i.val := by
  classical
  calc
    _ = ∑ M, ∑ e : C → Fin (s+1) with shape hc e = M, ∏ j, z (e j) * x j ^ (e j).val := by
      apply sum_congr rfl
      intro M _
      rw [tailVec,mul_sum]
      apply sum_congr rfl
      intro e he
      rw [← (mem_filter.mp he).2, prod_mul_distrib]
      simp only [mon,shape,Multiset.map_map,prod_eq_multiset_prod,Function.comp_def]
    _ = ∑ e : C → Fin (s+1), ∏ j, z (e j) * x j ^ (e j).val := sum_fiberwise ..
    _ = _ := by simp [prod_univ_sum]

private abbrev Features (a d k s : Nat) :=
  (J : Blocks a d) × (J.val → Fin k) × Sym (Fin (s+1)) (a-d)

private theorem outCard {a d : Nat} (J : Blocks a d) :
    Fintype.card {j : Fin a // j ∉ J.val} = a-d := by
  simp [Fintype.card_subtype_compl,(mem_powersetCard.mp J.prop).2]

private noncomputable def feature {a d k s : Nat} (t : Fin a → Fin k) (u : Features a d k s) : ℚ :=
  if u.2.1 = (fun j => t j.val) then
    tailVec (outCard u.1) (fun j => ((t j.val).val : ℚ)) u.2.2 else 0

private theorem featureCard (a d k s : Nat) :
    Fintype.card (Features a d k s) = Nat.choose a d * k^d * Nat.choose (s+(a-d)) (a-d) := by
  classical
  have hc (J : Blocks a d) : J.val.card = d := (mem_powersetCard.mp J.prop).2
  simp [Features, Fintype.card_sigma, Sym.card_sym_eq_choose, hc, Blocks,
    show s+1+(a-d)-1 = s+(a-d) by omega, Nat.mul_assoc]

private theorem featureRep {a d k q s : Nat} (g : (J : Blocks a d) → (J.val → Fin q) → ℤ)
    (score : (Fin a → Fin q) → ℤ) (hg : ∀ w, ∑ J, g J (fun j => w j.val) = score w)
    (c : Fin k → Fin q) (D : Finset (Fin k)) (hD : D.card ≤ s) :
    ∃ w : Features a d k s → ℚ, ∀ t, (∑ u, w u * feature t u) ≠ 0 ↔
      (∀ j, t j ∉ D) ∧ score (fun j => c (t j)) ≠ 0 := by
  classical
  obtain ⟨z,hz⟩ := erasePoly D (Nat.lt_succ_of_le hD)
  let P (x : Fin k) := ∑ i, z i * (x.val : ℚ)^i.val
  let A (J : Blocks a d) (r : J.val → Fin k) : ℚ :=
    (g J (fun j => c (r j)) : ℚ) * ∏ j, P (r j)
  refine ⟨fun u => A u.1 u.2.1 * mon z u.2.2, fun t => ?_⟩
  have hJ (J : Blocks a d) :
      (∑ u : (J.val → Fin k) × Sym (Fin (s+1)) (a-d),
        A J u.1 * mon z u.2 * feature t ⟨J,u⟩) =
      (g J (fun j => c (t j.val)) : ℚ) * ∏ j, P (t j) := by
    rw [Fintype.sum_prod_type, sum_eq_single (fun j : J.val => t j.val)]
    · simp only [feature, mul_assoc, ← mul_sum]
      change A J _ * (∑ M, mon z M * tailVec (outCard J) (fun j => ((t j.val).val : ℚ)) M) = _
      rw [tailSum]
      dsimp only [A]
      rw [mul_assoc, ← Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ J.val) (fun j => P (t j))]
      congr!
    · intro r _ hr
      simp [feature,hr]
    · simp
  rw [Fintype.sum_sigma, sum_congr rfl (fun J _ => hJ J), ← sum_mul, ← Int.cast_sum, hg (fun j => c (t j)),
    mul_ne_zero_iff, prod_ne_zero_iff]
  simp only [mem_univ, true_implies, P, hz, Int.cast_ne_zero]
  exact and_comm

end PEqualNP.Outside.L_lib_1609

open Finset PEqualNP.Outside.L_lib_1609

theorem PEqualNP.Outside.L_lib_1609 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let faithful := fun {a q k m : Nat} (score : (Fin a → Fin q) → Int) (s L : Nat)
    (bank kept : Fin m → Finset (Fin a → Fin k)) =>
  (∀ i, kept i ⊆ bank i) ∧
  ∀ (c : Fin k → Fin q) (D : Finset (Fin k)) (E : Finset (Fin m)), D.card ≤ s →
    let hits := fun (B : Fin m → Finset (Fin a → Fin k)) =>
      (Finset.univ.filter (fun i : Fin m => i ∉ E ∧
        ∃ t ∈ B i, (∀ j, t j ∉ D) ∧ score (fun j => c (t j)) ≠ 0)).card
    min (L-E.card) (hits bank) = min (L-E.card) (hits kept)
∀ a d : Nat, d ≤ a →
(∀ (q k m s L : Nat) (base : Fin q) (score : (Fin a → Fin q) → Int),
  (∀ (w : Fin a → Fin q) (S : Finset (Fin a)), d < S.card →
    (∑ U ∈ S.powerset, (-1 : Int)^(S.card-U.card) *
      score (fun j => if j ∈ U then w j else base)) = 0) →
  ∀ bank : Fin m → Finset (Fin a → Fin k), ∃ kept : Fin m → Finset (Fin a → Fin k),
    faithful score s L bank kept ∧
    (∑ i, (kept i).card) ≤ L * min (k^a)
      (Nat.choose a d * k^d * Nat.choose (s+(a-d)) (a-d))) ∧
∀ n s L : Nat,
  let b := a-d
  let k := d*n+b+s
  let score := fun (w : Fin a → Fin 2) =>
    if ∀ j : Fin a, j.val < d → w j = 1 then (1 : Int) else 0
  ∃ bank : Fin L → Finset (Fin a → Fin k),
    ∀ kept : Fin L → Finset (Fin a → Fin k), faithful score s L bank kept →
      L * n^d * Nat.choose (s+b) b ≤ ∑ i, (kept i).card) := by
  classical
  dsimp only
  intro a d had
  constructor
  · intro q k m s L base score hd B
    let A := Fin a → Fin k
    let Q := (Fin k → Fin q) × {D : Finset (Fin k) // D.card ≤ s}
    let p (u : Q) (t : A) := (∀ j, t j ∉ u.2.val) ∧ score (fun j => u.1 (t j)) ≠ 0
    have finish {I : Type} [Fintype I] (v : A → I → ℚ)
        (hw : ∀ u, ∃ w : I → ℚ, ∀ t, (∑ j, w j * v t j) ≠ 0 ↔ p u t)
        (hc : Fintype.card I = min (k^a) (Nat.choose a d * k^d * Nat.choose (s+(a-d)) (a-d))) :
        ∃ K, ((∀ i, K i ⊆ B i) ∧ ∀ (c : Fin k → Fin q) (D : Finset (Fin k)) (E : Finset (Fin m)), D.card ≤ s →
          min (L-E.card) (Hits (fun t => (∀ j, t j ∉ D) ∧ score (fun j => c (t j)) ≠ 0) E B).card =
          min (L-E.card) (Hits (fun t => (∀ j, t j ∉ D) ∧ score (fun j => c (t j)) ≠ 0) E K).card) ∧
          ∑ i, (K i).card ≤ L * min (k^a) (Nat.choose a d * k^d * Nat.choose (s+(a-d)) (a-d)) := by
      obtain ⟨K,hs,he,hc'⟩ := compress p v hw L B
      exact ⟨K,⟨hs,fun c D E h => he (c,⟨D,h⟩) E⟩,hc ▸ hc'⟩
    suffices hf : ∃ K, ((∀ i, K i ⊆ B i) ∧ ∀ (c : Fin k → Fin q) (D : Finset (Fin k)) (E : Finset (Fin m)), D.card ≤ s →
        min (L-E.card) (Hits (fun t => (∀ j, t j ∉ D) ∧ score (fun j => c (t j)) ≠ 0) E B).card =
        min (L-E.card) (Hits (fun t => (∀ j, t j ∉ D) ∧ score (fun j => c (t j)) ≠ 0) E K).card) ∧
        ∑ i, (K i).card ≤ L * min (k^a) (Nat.choose a d * k^d * Nat.choose (s+(a-d)) (a-d)) by
      unfold Hits at hf
      convert! hf
    by_cases h : k^a ≤ Nat.choose a d * k^d * Nat.choose (s+(a-d)) (a-d)
    · apply finish (I := A) (fun t r => if r = t then 1 else 0) _ (by simp [A,min_eq_left h])
      intro u
      refine ⟨fun r => if p u r then 1 else 0, fun t => ?_⟩
      simp
    · obtain ⟨g,hg⟩ := decompose had base score (by
        intro w S hS
        unfold diff
        convert! hd w S hS)
      apply finish (I := Features a d k s) feature _ (by rw [featureCard,min_eq_right (by omega)])
      intro u
      exact featureRep g score hg u.1 u.2.val u.2.prop
  · intro n s L
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le had
    rw [show d+b-d = b by omega, Nat.add_assoc (d*n) b s]
    obtain ⟨B,hB,his⟩ := isolated d b n s
    refine ⟨fun _ => B,?_⟩
    intro K hK
    have eqB (i : Fin L) : K i = B := by
      apply Subset.antisymm (hK.1 i)
      intro t ht
      obtain ⟨c,D,hD,hu⟩ := his t ht
      let p (u : Fin (d+b) → Fin (d*n+(b+s))) := (∀ j, u j ∉ D) ∧
        (if ∀ j : Fin (d+b), j.val < d → c (u j) = 1 then (1:Int) else 0) ≠ 0
      have he : min (L-(∅ : Finset (Fin L)).card) (Hits p ∅ (fun _ : Fin L => B)).card =
          min (L-(∅ : Finset (Fin L)).card) (Hits p ∅ K).card := by
        unfold Hits p
        convert! hK.2 c D ∅ hD
      have hall : Hits p ∅ (fun _ : Fin L => B) = univ := by
        apply eq_univ_of_forall
        intro j
        exact (memHits ..).mpr ⟨notMem_empty _,t,ht,(hu t ht).mpr rfl⟩
      have hc := card_le_univ (Hits p ∅ K)
      simp only [Fintype.card_fin] at hc
      simp only [hall,card_empty,Nat.sub_zero,card_univ,Fintype.card_fin,min_self,min_eq_right hc] at he
      have hfull := (Hits p ∅ K).card_eq_iff_eq_univ.mp (by simpa using he.symm)
      have hi : i ∈ Hits p ∅ K := hfull ▸ mem_univ i
      obtain ⟨_,u,huK,hp⟩ := (memHits ..).mp hi
      exact (hu u (hK.1 i huK)).mp hp ▸ huK
    simp [eqB,hB,Nat.mul_assoc]
