import PEqualNP.Outside.L_meta_971

namespace PEqualNP.Outside.L_meta_9792.Rebate
open PEqualNP.Outside.L_meta_971_aux
abbrev FunB (n : Nat) := (Fin n → Bool) → Bool
def Avail {n : Nat} (D : Dag) (f : FunB n) : Prop :=
  ∃ r : Ref, na_ok (n+D.length) r ∧ ∀ x, refVal (wl D (List.ofFn x)) r = f x

theorem raw {n : Nat} (D : Dag) (i : Fin n) : Avail D (fun x => x i) := by
  refine ⟨.inr i.val,?_,fun x => val_input D x _ i.isLt⟩
  change i.val < n+D.length
  omega
theorem literal {n : Nat} (D : Dag) (b : Bool) : Avail (n:=n) D (fun _ => b) :=
  ⟨.inl b,trivial,fun _=>rfl⟩

theorem carry {n : Nat} {D : Dag} {f : FunB n} (g : Bool × Nat × Nat) (h : Avail D f) :
    Avail (D++[g]) f := by
  obtain ⟨r,ok,ev⟩ := h
  refine ⟨r,na_ok_mono (by simp) r ok,?_⟩
  intro x
  change refVal (wl (D++[g]) (List.ofFn x)) r = _
  rw [wl_append]
  change refVal (wstep (wl D (List.ofFn x)) g) r = _
  have hlen : (wl D (List.ofFn x)).length = n+D.length := by simp only [wl_length,List.length_ofFn]
  rw [na_refVal_wstep _ _ _ (hlen.symm ▸ ok),ev]

theorem binary {n : Nat} {D : Dag} (hs : Strict n D) (t : Bool) {a b : FunB n}
    (ha : Avail D a) (hb : Avail D b) :
    ∃ D' : Dag, Strict n D' ∧ D'.length ≤ D.length+1 ∧
      (∀ f : FunB n, Avail D f → Avail D' f) ∧ Avail D' (fun x => gop t (a x) (b x)) := by
  obtain ⟨u,ou,eu⟩ := ha
  obtain ⟨v,ov,ev⟩ := hb
  cases h : na_comb t u v with
  | inl r =>
    refine ⟨D,hs,by omega,fun _ w=>w,r,na_comb_ok _ _ _ _ _ ou ov h,?_⟩
    intro x
    rw [na_comb_inl t _ u v r h,eu,ev]
  | inr ij =>
    obtain ⟨hu,hv,diff⟩ := na_comb_inr _ _ _ _ h
    subst u; subst v
    let g : Bool × Nat × Nat := (t,ij.1,ij.2)
    refine ⟨D++[g],na_strict_snoc hs _ _ _ ou ov diff,by simp,fun _ w => carry g w,
      .inr (n+D.length),?_,?_⟩
    · change n+D.length < n+(D++[g]).length
      simp
    · intro x
      change (wl (D++[g]) (List.ofFn x)).getD (n+D.length) false = _
      rw [wl_append]
      have hlen : (wl D (List.ofFn x)).length=n+D.length := by simp only [wl_length,List.length_ofFn]
      change (wstep (wl D (List.ofFn x)) g).getD (n+D.length) false = _
      rw [←hlen, wstep_getD_last]
      exact congrArg₂ (gop t) (eu x) (ev x)

def Cheap {n : Nat} (F : Nat → FunB n) (w : Nat) : Prop :=
  (∃ b : Bool, ∀ x,F w x=b) ∨ ∃ v < w, ∀ x,F w x=F v x

theorem vacant {n : Nat} {F : Nat → FunB n} {D : Dag} {w : Nat}
    (cost : Cheap F w) (past : ∀ v<w,Avail D (F v)) : Avail D (F w) := by
  rcases cost with ⟨b,eq⟩|⟨v,lt,eq⟩
  · rw [show F w = (fun _=>b) from funext eq]
    exact literal D b
  · rw [show F w = F v from funext eq]
    exact past v lt

theorem compile {n m : Nat} (F : Nat → FunB n) (D : Dag) (hs : Strict m D)
    (initial : ∀ w<m, Avail ([] : Dag) (F w)) (free : Finset Nat)
    (cheap : ∀ j∈free, Cheap F (m+j))
    (step : ∀ j<D.length,∀ x, F (m+j) x = gop (tag D j) (F (opA D j) x) (F (opB D j) x)) :
    ∀ k≤D.length, ∃ D' : Dag, Strict n D' ∧ D'.length + ((Finset.range k) ∩ free).card ≤ k ∧
      ∀ w<m+k, Avail D' (F w) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[],by intro j hj; simp at hj,by simp,by simpa using initial⟩
  | succ k ih =>
    intro len
    have small : k < D.length := by omega
    obtain ⟨P,ps,paid,past⟩ := ih (by omega)
    by_cases special : k∈free
    · have now := vacant (cheap k special) past
      refine ⟨P,ps,?_,?_⟩
      · have stepSet : Finset.range (k+1) ∩ free = insert k (Finset.range k ∩ free) := by
          ext i
          simp only [Finset.mem_inter,Finset.mem_range,Finset.mem_insert]
          constructor
          · rintro ⟨hi,mem⟩
            by_cases eq : i=k
            · exact Or.inl eq
            · exact Or.inr ⟨by omega,mem⟩
          · rintro (rfl|⟨hi,mem⟩)
            · exact ⟨by omega,special⟩
            · exact ⟨by omega,mem⟩
        rw [stepSet,Finset.card_insert_of_notMem (by simp)]
        omega
      · intro w ww
        by_cases h : w=m+k
        · subst w; exact now
        · exact past w (by omega)
    · obtain ⟨a,b,-⟩ := hs k small
      obtain ⟨Q,qs,fee,keep,on⟩ := binary ps (tag D k) (past _ a) (past _ b)
      refine ⟨Q,qs,?_,?_⟩
      · have stepSet : Finset.range (k+1) ∩ free = Finset.range k ∩ free := by
          ext i
          simp only [Finset.mem_inter,Finset.mem_range]
          constructor
          · rintro ⟨hi,mem⟩
            have ne : i≠k := fun eq => special (eq ▸ mem)
            exact ⟨by omega,mem⟩
          · rintro ⟨hi,mem⟩
            exact ⟨by omega,mem⟩
        rw [stepSet]
        omega
      · intro w ww
        by_cases h : w=m+k
        · subst w
          rw [show F (m+k) = _ from funext (step k small)]
          exact on
        · exact keep _ (past w (by omega))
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


theorem pathDisjunction (hG : sem_Gr G) (hs : Strict n D) (hc : sem_Comp n G D)
    (B : Finset (Fin n)) (empty : ∀ a ∈ B, ∀ b ∈ B, ¬ G a b)
    {i : Fin n} (path : sem_Chain n D i.val (outW n D)) :
    ∃ j s, j < D.length ∧ tag D j = true ∧ sem_Chain n D i.val (src D (j,!s)) ∧
      ∀ S ⊆ B, (val D (sem_ind S) (src D (j,s)) = true ↔ ∃ a ∈ S, G i a) := by
  classical
  obtain ⟨j,s,hj,ht,chain,dark,support⟩ := pathFull hG hs hc B empty path
  refine ⟨j,s,hj,ht,chain,?_⟩
  intro S sub
  constructor
  · intro on
    by_contra h
    have le : ∀ q, sem_ind S q = true → sem_ind (B \ B.filter (fun a => G i a)) q = true := by
      intro q v
      have hq : q ∈ S := by simpa [sem_ind] using v
      have hn : ¬G i q := fun e => h ⟨q,hq,e⟩
      simp [sem_ind, sub hq, hn]
    have z := val_mono hs _ _ le _ on
    rw [dark] at z
    contradiction
  · rintro ⟨a,ha,edge⟩
    apply sem_val_of_supp hs ((support a (sub ha)).mpr edge)
    simp [sem_ind,ha]


/-- Distinct internal constants and distinct bypass products obtained when a common
neighbour of a family of unique-path selectors is set true. -/
theorem clampFamily {J : Type} (hG : sem_Gr G) (hs : Strict n D) (hc : sem_Comp n G D)
    (B : Finset (Fin n)) (stable : ∀ a ∈ B, ∀ b ∈ B, ¬ G a b)
    (label : J → Fin n) (one : Function.Injective label) (p : Fin n)
    (near : ∀ i, G (label i) p) (inside : ∀ i a, G (label i) a → a ∈ B)
    (roads : ∀ i, sem_Chain n D (label i).val (outW n D)) :
    ∃ (j : J → Nat) (s : J → Bool),
      Function.Injective j ∧ Function.Injective (fun i => src D (j i,s i)) ∧
      (∀ i, j i < D.length ∧ tag D (j i) = true ∧ n ≤ src D (j i,s i)) ∧
      (∀ i k, n+j i ≠ src D (j k,s k)) ∧
      ∀ i (x : Fin n → Bool), x p = true →
        val D x (src D (j i,s i)) = true ∧
        val D x (n+j i) = val D x (src D (j i,!s i)) := by
  classical
  choose j s hj ht chain row using fun i => pathDisjunction hG hs hc B stable (roads i)
  have get (i : J) (a : Fin n) (ha : a ∈ B) :
      val D (single a) (src D (j i,s i)) = true ↔ G (label i) a := by
    have h := row i {a} (Finset.singleton_subset_iff.mpr ha)
    simpa [sem_ind_single] using h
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

theorem twoFamilies {m n d : Nat} {D : Dag} (hs : Strict m D) (F : Nat → FunB n)
    (inputs : ∀ w<m, Avail ([] : Dag) (F w))
    (step : ∀ j<D.length, ∀ x,F (m+j) x=gop (tag D j) (F (opA D j) x) (F (opB D j) x))
    (j w : Fin d → Nat) (ij : Function.Injective j) (iw : Function.Injective w)
    (jr : ∀ i, j i < D.length) (wr : ∀ i, m≤w i ∧ w i<m+D.length)
    (apart : ∀ i k, m+j i≠w k) (cw : ∀ i,Cheap F (w i)) (cj : ∀ i,Cheap F (m+j i)) :
    ∃ R : Dag, Strict n R ∧ R.length + 2*d ≤ D.length ∧ ∀ v<m+D.length, Avail R (F v) := by
  classical
  let A := Finset.univ.image j
  let B := Finset.univ.image (fun i => w i-m)
  have addback (i : Fin d) : m + (w i-m) = w i := by have := (wr i).1; omega
  have mon : Function.Injective (fun i=>w i-m) := by
    intro a b eq
    change w a-m = w b-m at eq
    apply iw
    rw [←addback a,←addback b,eq]
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v va vb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp va
    obtain ⟨k,_,e⟩ := Finset.mem_image.mp vb
    exact apart i k (by rw [←e,addback])
  have good : ∀ a∈A∪B, Cheap F (m+a) := by
    intro a mem
    rcases Finset.mem_union.mp mem with ax|bx
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ax
      exact cj i
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp bx
      rw [addback]
      exact cw i
  have rng : A∪B ⊆ Finset.range D.length := by
    intro a mem
    rcases Finset.mem_union.mp mem with ax|bx
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ax
      exact Finset.mem_range.mpr (jr i)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp bx
      show w i-m ∈ Finset.range D.length
      apply Finset.mem_range.mpr
      have := (wr i).2
      have := (wr i).1
      omega
  have ca : A.card=d := by simp [A,Finset.card_image_of_injective _ ij]
  have cb : B.card=d := by simp [B,Finset.card_image_of_injective _ mon]
  obtain ⟨R,sr,price,ev⟩ := compile F D hs inputs (A∪B) good step D.length (le_refl _)
  rw [Finset.inter_eq_right.mpr rng,Finset.card_union_of_disjoint dis,ca,cb] at price
  exact ⟨R,sr,by omega,ev⟩

theorem clampPaid {m n d : Nat} {D : Dag} {G : Fin m → Fin m → Prop} [DecidableRel G]
    (gr : sem_Gr G) (live : StrictLive m D) (sem : sem_Comp m G D)
    (B : Finset (Fin m)) (stable : ∀ a∈B,∀ b∈B,¬G a b)
    (v : Fin d → Fin m) (inj : Function.Injective v) (p : Fin m)
    (near : ∀ i,G (v i) p) (inB : ∀ i a,G (v i) a → a∈B)
    (path : ∀ i,sem_Chain m D (v i).val (outW m D))
    (chart : (Fin n→Bool) → Fin m→Bool) (pin : ∀ x,chart x p=true)
    (inputs : ∀ i : Fin m,Avail ([] : Dag) (fun x=>chart x i)) :
    ∃ R : Dag, Strict n R ∧ R.length + 2*d ≤ D.length ∧
      Avail R (fun x => val D (chart x) (outW m D)) := by
  obtain ⟨j,s,ij,iw,loc,apart,yes⟩ := clampFamily gr live.1 sem B stable v inj p near inB path
  let F : Nat → FunB n := fun w x => val D (chart x) w
  have rawOK (w : Nat) (hw : w<m) : Avail ([] : Dag) (F w) := by
    have eq : F w = (fun x => chart x ⟨w,hw⟩) := funext (fun x => val_input D _ w hw)
    rw [eq]
    exact inputs _
  have st (k : Nat) (hk : k<D.length) (x) :
      F (m+k) x = gop (tag D k) (F (opA D k) x) (F (opB D k) x) := val_gate live.1 _ k hk
  obtain ⟨R,hs,price,ev⟩ := twoFamilies live.1 F rawOK st j (fun i=>src D (j i,s i)) ij iw
    (fun i=>(loc i).1) (fun i=>⟨(loc i).2.2,lt_of_lt_of_le (sem_src_lt live.1 (loc i).1 (s i)) (Nat.add_le_add_left (loc i).1.le _)⟩)
    apart (fun i=>Or.inl ⟨true,fun x=>(yes i (chart x) (pin x)).1⟩)
    (fun i=>Or.inr ⟨src D (j i,!(s i)),sem_src_lt live.1 (loc i).1 _,fun x=>(yes i (chart x) (pin x)).2⟩)
  have pos := List.length_pos_iff.mpr live.2.2
  exact ⟨R,hs,price,ev _ (by unfold outW; omega)⟩

def Essential {n : Nat} (f : FunB n) :=
  ∀ i : Fin n,∃ x y : Fin n → Bool,(∀ k,k≠i → x k=y k) ∧ f x≠f y

theorem realize {n : Nat} (mn : 2 ≤ n) {D : Dag} (hs : Strict n D)
    (f : FunB n) (ess : Essential f) (here : Avail D f) :
    ∃ Q : Dag, StrictLive n Q ∧ Q.length ≤ D.length ∧ ∀ x, val Q x (outW n Q)=f x := by
  obtain ⟨r,ok,ev⟩ := here
  cases r with
  | inl b =>
    obtain ⟨x,y,-,ne⟩ := ess ⟨0,by omega⟩
    exact False.elim (ne ((ev x).symm.trans (ev y)))
  | inr w =>
    have small : w < n+D.length := ok
    change ∀ x,val D x w=f x at ev
    by_cases h : w<n
    · let j : Fin n := if w=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
      have different : (⟨w,h⟩ : Fin n) ≠ j := by
        intro eq
        have eqv := congrArg Fin.val eq
        by_cases z : w=0 <;> simp [j,z] at eqv <;> omega
      obtain ⟨x,y,fix,ne⟩ := ess j
      apply False.elim
      apply ne
      rw [←ev x,←ev y,val_input D x w h,val_input D y w h]
      exact fix _ different
    · let k := w-n+1
      have le : k ≤ D.length := by dsimp [k]; omega
      have len : (D.take k).length=k := by rw [List.length_take]; omega
      have last : outW n (D.take k)=w := by unfold outW; rw [len]; dsimp [k]; omega
      have ne : D.take k≠[] := by
        intro eq
        rw [eq] at len
        simp [k] at len
      obtain ⟨Q,sq,price,correct⟩ := na_live_aux f ess _ (D.take k) len
        (na_strict_take hs k) ne (fun x => by
          rw [last,val_take D x k w (by dsimp [k]; omega) le,ev])
      exact ⟨Q,sq,price.trans le,correct⟩

theorem falsePin {m n : Nat} {D : Dag} (live : StrictLive m D) (p : Fin m)
    (chart : (Fin n → Bool) → Fin m → Bool) (off : ∀ x,chart x p=false)
    (ins : ∀ i : Fin m,Avail ([] : Dag) (fun x=>chart x i)) :
    ∃ R : Dag,Strict n R ∧ R.length+1 ≤ D.length ∧
      Avail R (fun x => val D (chart x) (outW m D)) := by
  classical
  have pos := List.length_pos_iff.mpr live.2.2
  have use := live.2.1 p.val (by have := p.isLt; omega)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (readers D p.val).card from use)
  obtain ⟨bound,side⟩ := Finset.mem_filter.mp hj
  have lj := Finset.mem_range.mp bound
  let F : Nat → FunB n := fun w x=>val D (chart x) w
  have e (x) : F p.val x=false := (val_input D (chart x) _ p.isLt).trans (off x)
  have st (k : Nat) (hk : k < D.length) (x) :
      F (m+k) x = gop (tag D k) (F (opA D k) x) (F (opB D k) x) := val_gate live.1 _ k hk
  have cj : Cheap F (m+j) := by
    obtain ⟨a,b,-⟩ := live.1 j lj
    rcases side with left|right
    · cases t : tag D j with
      | false => exact Or.inr ⟨_,b,fun x => by rw [st j lj,t,left,e]; simp⟩
      | true => exact Or.inl ⟨false,fun x => by rw [st j lj,t,left,e]; simp⟩
    · cases t : tag D j with
      | false => exact Or.inr ⟨_,a,fun x => by rw [st j lj,t,right,e]; simp⟩
      | true => exact Or.inl ⟨false,fun x => by rw [st j lj,t,right,e]; simp⟩
  have rs (w : Nat) (hw : w<m) : Avail ([] : Dag) (F w) := by
    rw [show F w = (fun x => chart x ⟨w,hw⟩) from funext (fun x => val_input D _ w hw)]
    exact ins _
  obtain ⟨Q,sq,price,all⟩ := compile F D live.1 rs {j} (by
    intro k mem; have eq := Finset.mem_singleton.mp mem; subst k; exact cj) st D.length le_rfl
  have inter : Finset.range D.length ∩ {j} = {j} := Finset.inter_eq_right.mpr (by simpa using lj)
  rw [inter,Finset.card_singleton] at price
  exact ⟨Q,sq,price,all _ (by unfold outW; omega)⟩

structure Board where
  n : Nat
  eval : FunB n
def Admissible (b : Board) := 2 ≤ b.n ∧ Essential b.eval
inductive Erasures : Board → Nat → Board → Prop where
  | stop (a : Board) : Erasures a 0 a
  | pin {a b c : Board} {r : Nat} (p : Fin a.n)
    (chart : (Fin b.n → Bool) → Fin a.n → Bool) (off : ∀ x,chart x p=false)
    (inputs : ∀ i : Fin a.n,Avail ([] : Dag) (fun x=>chart x i))
    (eqv : ∀ x,a.eval (chart x)=b.eval x) (hb : Admissible b)
    (rest : Erasures b r c) : Erasures a (r+1) c

theorem eraseMany {a c : Board} {r : Nat} (path : Erasures a r c) :
    ∀ {D : Dag}, StrictLive a.n D → (∀ x,val D x (outW a.n D)=a.eval x) →
      ∃ Q : Dag,StrictLive c.n Q ∧ Q.length+r ≤ D.length ∧
        ∀ x,val Q x (outW c.n Q)=c.eval x := by
  induction path with
  | stop a =>
    intro D live correct
    exact ⟨D,live,by omega,correct⟩
  | @pin a b c r p chart off inputs eqv hb rest ih =>
    intro D live correct
    obtain ⟨S,ss,save,sa⟩ := falsePin live p chart off inputs
    have eq : (fun x=>val D (chart x) (outW a.n D))=b.eval := funext (fun x=>(correct _).trans (eqv x))
    rw [eq] at sa
    obtain ⟨P,pl,lp,pc⟩ := realize hb.1 ss b.eval hb.2 sa
    obtain ⟨Q,ql,lq,qc⟩ := ih pl pc
    exact ⟨Q,ql,by omega,qc⟩
theorem clampThenErase {m d : Nat} {D : Dag} {G : Fin m → Fin m → Prop} [DecidableRel G]
    (gr : sem_Gr G) (live : StrictLive m D) (sem : sem_Comp m G D)
    (B : Finset (Fin m)) (stable : ∀ a∈B,∀ b∈B,¬G a b)
    (v : Fin d → Fin m) (inj : Function.Injective v) (p : Fin m)
    (near : ∀ i,G (v i) p) (inB : ∀ i a,G (v i) a → a∈B)
    (path : ∀ i,sem_Chain m D (v i).val (outW m D))
    {a c : Board} (chart : (Fin a.n→Bool) → Fin m→Bool) (pin : ∀ x,chart x p=true)
    (inputs : ∀ i : Fin m,Avail ([] : Dag) (fun x=>chart x i))
    (eqv : ∀ x,val D (chart x) (outW m D)=a.eval x) (ad : Admissible a)
    (tail : Erasures a d c) :
    ∃ Q : Dag,StrictLive c.n Q ∧ Q.length+3*d ≤ D.length ∧
      ∀ x,val Q x (outW c.n Q)=c.eval x := by
  obtain ⟨R,sr,lR,evR⟩ := clampPaid gr live sem B stable v inj p near inB path chart pin inputs
  rw [show (fun x=>val D (chart x) (outW m D))=a.eval from funext eqv] at evR
  obtain ⟨P,pl,lP,evP⟩ := realize ad.1 sr a.eval ad.2 evR
  obtain ⟨Q,ql,lQ,evQ⟩ := eraseMany tail pl evP
  exact ⟨Q,ql,by omega,evQ⟩

open PEqualNP.Outside.L_meta_971_aux
abbrev Atom (n : Nat) := Bool ⊕ Fin n
abbrev Term (n : Nat) := Atom n × Atom n
def evalAtom (x : Fin n→Bool) : Atom n → Bool
  | .inl b => b
  | .inr i => x i
def holds (x : Fin n→Bool) (t : Term n) := evalAtom x t.1=true ∧ evalAtom x t.2=true
def active (K : List (Term n)) (x : Fin n→Bool) : Prop := ∃ t∈K,holds x t
def ev (K : List (Term n)) (x : Fin n→Bool) :=
  K.any fun t=>evalAtom x t.1 && evalAtom x t.2
theorem ev_true (K : List (Term n)) (x : Fin n→Bool) : ev K x=true ↔ active K x := by
  simp only [ev,List.any_eq_true,Bool.and_eq_true_iff,active,holds]
def subsTerm (p q : Term n) : Bool :=
  (p.1 == Sum.inl false) || (p.2 == Sum.inl false) ||
    [q.1,q.2].all (fun a=> (a == Sum.inl true) || (a == p.1) || (a == p.2))
theorem subHolds {p q : Term n} (h : subsTerm p q=true) {x : Fin n→Bool} (on : holds x p) :
    holds x q := by
  unfold subsTerm at h
  simp only [Bool.or_eq_true,beq_iff_eq,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff] at h
  rcases h with ((e|e)|⟨a,b⟩)
  · have z := on.1; rw [e] at z; contradiction
  · have z := on.2; rw [e] at z; contradiction
  · have f (i : Atom n) (hi : (i=Sum.inl true ∨ i=p.1) ∨ i=p.2) : evalAtom x i=true := by
      rcases hi with ((a|b)|c)
      · subst i; rfl
      · rw [b]; exact on.1
      · rw [c]; exact on.2
    exact ⟨f _ a,f _ b⟩

def contains (K J : List (Term n)) := K.all (fun t=> J.any (fun q=>subsTerm t q))
theorem implies {K J : List (Term n)} (c : contains K J=true) (x : Fin n→Bool)
    (h : active K x) : active J x := by
  obtain ⟨t,mem,on⟩ := h
  obtain ⟨q,inq,sub⟩ := List.any_eq_true.mp (List.all_eq_true.mp c _ mem)
  exact ⟨q,inq,subHolds sub on⟩
def onChart (P : Fin m → Atom n) : Atom m → Atom n
  | .inl b => .inl b
  | .inr i => P i
def chartList (K : List (Term m)) (P : Fin m → Atom n) :=
  K.map fun t=>(onChart P t.1,onChart P t.2)
def plug (P : Fin m → Atom n) (x : Fin n→Bool) (i : Fin m) := evalAtom x (P i)
theorem evalPlug (P : Fin m → Atom n) (x : Fin n→Bool) (a : Atom m) :
    evalAtom (plug P x) a=evalAtom x (onChart P a) := by cases a <;> rfl
theorem plugList (K : List (Term m)) (P : Fin m → Atom n) (x : Fin n→Bool) :
    ev K (plug P x)=ev (chartList K P) x := by
  induction K with
  | nil => rfl
  | cons a tail ih =>
    change (evalAtom (plug P x) a.1 && evalAtom (plug P x) a.2 || ev tail (plug P x)) = _
    rw [evalPlug,evalPlug,ih]
    rfl
theorem semanticChart {K : List (Term m)} {J : List (Term n)} (P : Fin m → Atom n)
    (a : contains (chartList K P) J=true) (b : contains J (chartList K P)=true) (x) :
    ev K (plug P x)=ev J x := by
  rw [plugList,Bool.eq_iff_iff]
  exact (ev_true _ _).trans (Iff.trans ⟨implies a x,implies b x⟩ (ev_true _ _).symm)
theorem plugRaw (P : Fin m → Atom n) (i : Fin m) : Avail ([] : Dag) (fun x=>plug P x i) := by
  cases e : P i with
  | inl b => simpa only [plug,e,evalAtom] using (literal (n:=n) [] b)
  | inr v => simpa only [plug,e,evalAtom] using (raw [] v)

def termBoard (K : List (Term n)) : Board := ⟨n,ev K⟩
/-- A private positive pair containing each input certifies essentiality for the whole DNF. -/
theorem termGood (K : List (Term n)) (hn : 2≤n) (w : Fin n→Fin n)
    (contrast : ∀ i : Fin n, ev K (fun j=>decide (j=i ∨ j=w i)) ≠
      ev K (fun j=>decide (j=w i ∧ j≠i))) : Admissible (termBoard K) := by
  refine ⟨hn,?_⟩
  intro i
  refine ⟨_,_,?_,contrast i⟩
  intro k ne
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro (eq|eq)
    · exact False.elim (ne eq)
    · exact ⟨eq,ne⟩
  · intro h
    exact Or.inr h.1
theorem termPin (K : List (Term m)) (J : List (Term n)) (P : Fin m→Atom n)
    (p : Fin m) (no : P p=Sum.inl false) (ad : Admissible (termBoard J))
    (a : contains (chartList K P) J=true) (b : contains J (chartList K P)=true)
    {r : Nat} {c : Board} (future : Erasures (termBoard J) r c) :
    Erasures (termBoard K) (r+1) c :=
  Erasures.pin (a:=termBoard K) (b:=termBoard J) (c:=c) p (plug P) (fun x=>by simp [plug,no,evalAtom]) (plugRaw P)
    (semanticChart P a b) ad future

namespace ActualCharts
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
def neighbors : Array Nat := #[10518528,4259840,8527872,286720,573440,1155072,2310144,4620288,9240576,1703936,3407872,6823936,13647872,2092,4184,177,354,708,1416,2832,5664,3137,6274,4357]
def board (i j : Fin 24) := neighbors[i.val]!.testBit j.val=true
instance (i j : Fin 24) : Decidable (board i j) := by unfold board; infer_instance
theorem geo : sem_Gr board := by unfold sem_Gr; decide +kernel
def mainList : List (Term 24) := [((.inr 0),(.inr 15)),((.inr 0),(.inr 21)),((.inr 0),(.inr 23)),((.inr 1),(.inr 16)),((.inr 1),(.inr 22)),((.inr 2),(.inr 13)),((.inr 2),(.inr 17)),((.inr 2),(.inr 23)),((.inr 3),(.inr 13)),((.inr 3),(.inr 14)),((.inr 3),(.inr 18)),((.inr 4),(.inr 14)),((.inr 4),(.inr 15)),((.inr 4),(.inr 19)),((.inr 5),(.inr 13)),((.inr 5),(.inr 15)),((.inr 5),(.inr 16)),((.inr 5),(.inr 20)),((.inr 6),(.inr 14)),((.inr 6),(.inr 16)),((.inr 6),(.inr 17)),((.inr 6),(.inr 21)),((.inr 7),(.inr 15)),((.inr 7),(.inr 17)),((.inr 7),(.inr 18)),((.inr 7),(.inr 22)),((.inr 8),(.inr 16)),((.inr 8),(.inr 18)),((.inr 8),(.inr 19)),((.inr 8),(.inr 23)),((.inr 9),(.inr 17)),((.inr 9),(.inr 19)),((.inr 9),(.inr 20)),((.inr 10),(.inr 18)),((.inr 10),(.inr 20)),((.inr 10),(.inr 21)),((.inr 11),(.inr 13)),((.inr 11),(.inr 19)),((.inr 11),(.inr 21)),((.inr 11),(.inr 22)),((.inr 12),(.inr 14)),((.inr 12),(.inr 20)),((.inr 12),(.inr 22)),((.inr 12),(.inr 23))]

def actualVar {n : Nat} : Atom n → Bool
  | .inl _ => false
  | .inr _ => true
theorem vars_ok {n : Nat} {K : List (Term n)}
    (h : K.all (fun t=>actualVar t.1 && actualVar t.2)=true) :
    ∀ t∈K,∃ i j : Fin n,t=(Sum.inr i,Sum.inr j) := by
  rintro ⟨a,b⟩ m
  have ok := List.all_eq_true.mp h _ m
  cases a <;> cases b <;> simp_all [actualVar]
theorem pairSem (K : List (Term n)) (G : Fin n→Fin n→Prop)
    (pairs : ∀ i j,G i j ↔ (Sum.inr i,Sum.inr j)∈K ∨ (Sum.inr j,Sum.inr i)∈K)
    (vars : ∀ t∈K,∃ i j : Fin n,t=(Sum.inr i,Sum.inr j)) (x) :
    ev K x=true ↔ sem_Edge G x := by
  rw [ev_true]
  constructor
  · rintro ⟨t,mt,on⟩
    obtain ⟨i,j,rfl⟩ := vars t mt
    exact ⟨i,j,(pairs _ _).mpr (Or.inl mt),on.1,on.2⟩
  · rintro ⟨i,j,ed,hi,hj⟩
    rcases (pairs _ _).mp ed with m|m
    · exact ⟨_,m,hi,hj⟩
    · exact ⟨_,m,hj,hi⟩

theorem mainListPairs : ∀ i j : Fin 24, board i j ↔
    (Sum.inr i,Sum.inr j)∈mainList ∨ (Sum.inr j,Sum.inr i)∈mainList := by
  have check : ∀ i j : Fin 24, (neighbors[i.val]!.testBit j.val ==
    (mainList.contains ((Sum.inr i,Sum.inr j) : Term 24) ||
     mainList.contains ((Sum.inr j,Sum.inr i) : Term 24)))=true := by decide +kernel
  intro i j
  change neighbors[i.val]!.testBit j.val = true ↔ _
  rw [beq_iff_eq.mp (check i j)]
  simp only [Bool.or_eq_true,List.contains_iff_mem]
theorem mainListVars : ∀ t ∈ mainList, ∃ i j : Fin 24,t=(Sum.inr i,Sum.inr j) := by
  exact vars_ok (K:=mainList) (by decide +kernel)
theorem mainListAgree (x : Fin 24 → Bool) : ev mainList x=true ↔ sem_Edge board x :=
  pairSem mainList board mainListPairs mainListVars x
namespace Pin1
def residualN : Array Nat := #[1589248,1085440,77824,155648,282624,565248,114688,1245184,425984,851968,659456,1318912,1046,2092,89,354,708,1416,2832,1569,2179]
def residual (i j : Fin 21) := residualN[i.val]!.testBit j.val=true
instance (i j : Fin 21) : Decidable (residual i j) := by unfold residual; infer_instance
def terms0 : List (Term 21) := [((.inr 0),(.inr 14)),((.inr 0),(.inr 19)),((.inr 0),(.inr 20)),((.inr 1),(.inr 12)),((.inr 1),(.inr 15)),((.inr 1),(.inr 20)),((.inr 2),(.inr 12)),((.inr 2),(.inr 13)),((.inr 2),(.inr 16)),((.inr 3),(.inr 13)),((.inr 3),(.inr 14)),((.inr 3),(.inr 17)),((.inr 4),(.inr 12)),((.inr 4),(.inr 14)),((.inr 4),(.inr 18)),((.inr 5),(.inr 13)),((.inr 5),(.inr 15)),((.inr 5),(.inr 19)),((.inr 6),(.inr 14)),((.inr 6),(.inr 15)),((.inr 6),(.inr 16)),((.inr 7),(.inr 16)),((.inr 7),(.inr 17)),((.inr 7),(.inr 20)),((.inr 8),(.inr 15)),((.inr 8),(.inr 17)),((.inr 8),(.inr 18)),((.inr 9),(.inr 16)),((.inr 9),(.inr 18)),((.inr 9),(.inr 19)),((.inr 10),(.inr 12)),((.inr 10),(.inr 17)),((.inr 10),(.inr 19)),((.inr 11),(.inr 13)),((.inr 11),(.inr 18)),((.inr 11),(.inr 20))]
def witness0 (i : Fin 21) : Fin 21 := Fin.ofNat 21 ((#[14,12,12,13,12,13,14,16,15,16,12,13,1,2,0,1,2,3,4,0,0] : Array Nat)[i.val]!)
theorem good0 : Admissible (termBoard terms0) := termGood terms0 (by decide) witness0 (by decide +kernel)
def terms1 : List (Term 22) := [((.inr 0),(.inr 14)),((.inr 0),(.inr 19)),((.inr 0),(.inr 20)),((.inr 1),(.inr 12)),((.inr 1),(.inr 15)),((.inr 1),(.inr 20)),((.inr 2),(.inr 12)),((.inr 2),(.inr 13)),((.inr 2),(.inr 16)),((.inr 3),(.inr 13)),((.inr 3),(.inr 14)),((.inr 3),(.inr 17)),((.inr 4),(.inr 12)),((.inr 4),(.inr 14)),((.inr 4),(.inr 18)),((.inr 5),(.inr 13)),((.inr 5),(.inr 15)),((.inr 5),(.inr 19)),((.inr 6),(.inr 14)),((.inr 6),(.inr 15)),((.inr 6),(.inr 16)),((.inr 7),(.inr 16)),((.inr 7),(.inr 17)),((.inr 7),(.inr 20)),((.inr 8),(.inr 15)),((.inr 8),(.inr 17)),((.inr 8),(.inr 18)),((.inr 9),(.inr 16)),((.inr 9),(.inr 18)),((.inr 9),(.inr 19)),((.inr 10),(.inr 12)),((.inr 10),(.inr 17)),((.inr 10),(.inr 19)),((.inr 11),(.inr 13)),((.inr 11),(.inr 18)),((.inr 11),(.inr 20)),((.inr 21),(.inr 21))]
def witness1 (i : Fin 22) : Fin 22 := Fin.ofNat 22 ((#[14,12,12,13,12,13,14,16,15,16,12,13,1,2,0,1,2,3,4,0,0,21] : Array Nat)[i.val]!)
theorem good1 : Admissible (termBoard terms1) := termGood terms1 (by decide) witness1 (by decide +kernel)
def off1 (i : Fin 22) : Atom 21 := if h : i.val<21 then .inr ⟨i.val,h⟩ else .inl false
theorem tail1 : Erasures (termBoard terms1) 1 (termBoard terms0) :=
  termPin terms1 terms0 off1 21 (by decide +kernel) good0 (by decide +kernel) (by decide +kernel) (.stop _)
def terms2 : List (Term 23) := [((.inr 0),(.inr 14)),((.inr 0),(.inr 19)),((.inr 0),(.inr 20)),((.inr 1),(.inr 12)),((.inr 1),(.inr 15)),((.inr 1),(.inr 20)),((.inr 2),(.inr 12)),((.inr 2),(.inr 13)),((.inr 2),(.inr 16)),((.inr 3),(.inr 13)),((.inr 3),(.inr 14)),((.inr 3),(.inr 17)),((.inr 4),(.inr 12)),((.inr 4),(.inr 14)),((.inr 4),(.inr 18)),((.inr 5),(.inr 13)),((.inr 5),(.inr 15)),((.inr 5),(.inr 19)),((.inr 6),(.inr 14)),((.inr 6),(.inr 15)),((.inr 6),(.inr 16)),((.inr 7),(.inr 16)),((.inr 7),(.inr 17)),((.inr 7),(.inr 20)),((.inr 8),(.inr 15)),((.inr 8),(.inr 17)),((.inr 8),(.inr 18)),((.inr 9),(.inr 16)),((.inr 9),(.inr 18)),((.inr 9),(.inr 19)),((.inr 10),(.inr 12)),((.inr 10),(.inr 17)),((.inr 10),(.inr 19)),((.inr 11),(.inr 13)),((.inr 11),(.inr 18)),((.inr 11),(.inr 20)),((.inr 21),(.inr 21)),((.inr 22),(.inr 22))]
def witness2 (i : Fin 23) : Fin 23 := Fin.ofNat 23 ((#[14,12,12,13,12,13,14,16,15,16,12,13,1,2,0,1,2,3,4,0,0,21,22] : Array Nat)[i.val]!)
theorem good2 : Admissible (termBoard terms2) := termGood terms2 (by decide) witness2 (by decide +kernel)
def off2 (i : Fin 23) : Atom 22 := if h : i.val<22 then .inr ⟨i.val,h⟩ else .inl false
theorem tail2 : Erasures (termBoard terms2) 2 (termBoard terms0) :=
  termPin terms2 terms1 off2 22 (by decide +kernel) good1 (by decide +kernel) (by decide +kernel) tail1

theorem terms0Pairs : ∀ i j : Fin 21, residual i j ↔
    (Sum.inr i,Sum.inr j)∈terms0 ∨ (Sum.inr j,Sum.inr i)∈terms0 := by
  have check : ∀ i j : Fin 21, (residualN[i.val]!.testBit j.val ==
    (terms0.contains ((Sum.inr i,Sum.inr j) : Term 21) ||
     terms0.contains ((Sum.inr j,Sum.inr i) : Term 21)))=true := by decide +kernel
  intro i j
  change residualN[i.val]!.testBit j.val = true ↔ _
  rw [beq_iff_eq.mp (check i j)]
  simp only [Bool.or_eq_true,List.contains_iff_mem]
theorem terms0Vars : ∀ t ∈ terms0, ∃ i j : Fin 21,t=(Sum.inr i,Sum.inr j) := by
  exact vars_ok (K:=terms0) (by decide +kernel)
theorem terms0Agree (x : Fin 21 → Bool) : ev terms0 x=true ↔ sem_Edge residual x :=
  pairSem terms0 residual terms0Pairs terms0Vars x
def initial (i : Fin 24) : Atom 23 := if i.val=1 then .inl true else .inr (Fin.ofNat 23 ((#[0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,15,16,17,18,19,22,20] : Array Nat)[i.val]!))
def line (i : Fin 2) : Fin 24 := Fin.ofNat 24 ((#[16,22] : Array Nat)[i.val]!)
def shore : Finset (Fin 24) := Finset.univ.filter (fun i=>i.val<13)

theorem physical {D : Dag} (live : StrictLive 24 D) (correct : sem_Comp 24 board D)
    (zero : Bzero 24 D=0) (hard : ∀ i,line i ∈ ineligSet 24 D) :
    ∃ Q : Dag, StrictLive 21 Q ∧ Q.length+6≤D.length ∧ sem_Comp 21 residual Q := by
  have inject : Function.Injective line := by decide +kernel
  have goodChart (x : Fin 23→Bool) : val D (plug initial x) (outW 24 D)=ev terms2 x := by
    have eq : val D (plug initial x) (outW 24 D)=ev mainList (plug initial x) := by
      rw [Bool.eq_iff_iff]
      exact (correct _).trans (mainListAgree _).symm
    exact eq.trans (semanticChart initial (by decide +kernel : contains (chartList mainList initial) terms2=true)
      (by decide +kernel : contains terms2 (chartList mainList initial)=true) x)
  obtain ⟨Q,hs,fee,evQ⟩ := clampThenErase geo live correct shore (by decide +kernel)
    line inject 1 (by decide +kernel) (by decide +kernel)
    (fun i=>sem_noempty_chain_out geo live correct zero (hard i)) (a:=termBoard terms2) (c:=termBoard terms0)
    (plug initial) (fun x=>rfl) (plugRaw initial) goodChart good2 tail2
  change ∀ x : Fin 21→Bool,val Q x (outW 21 Q)=ev terms0 x at evQ
  exact ⟨Q,hs,fee,fun x=>by rw [evQ x]; exact terms0Agree x⟩
end Pin1
namespace Pin3
def residualN : Array Nat := #[659456,270336,540672,36864,77824,155648,282624,565248,114688,196608,425984,851968,89,178,356,1416,2832,1569,3138,2181]
def residual (i j : Fin 20) := residualN[i.val]!.testBit j.val=true
instance (i j : Fin 20) : Decidable (residual i j) := by unfold residual; infer_instance
def terms0 : List (Term 20) := [((.inr 0),(.inr 12)),((.inr 0),(.inr 17)),((.inr 0),(.inr 19)),((.inr 1),(.inr 13)),((.inr 1),(.inr 18)),((.inr 2),(.inr 14)),((.inr 2),(.inr 19)),((.inr 3),(.inr 12)),((.inr 3),(.inr 15)),((.inr 4),(.inr 12)),((.inr 4),(.inr 13)),((.inr 4),(.inr 16)),((.inr 5),(.inr 13)),((.inr 5),(.inr 14)),((.inr 5),(.inr 17)),((.inr 6),(.inr 12)),((.inr 6),(.inr 14)),((.inr 6),(.inr 18)),((.inr 7),(.inr 13)),((.inr 7),(.inr 15)),((.inr 7),(.inr 19)),((.inr 8),(.inr 14)),((.inr 8),(.inr 15)),((.inr 8),(.inr 16)),((.inr 9),(.inr 16)),((.inr 9),(.inr 17)),((.inr 10),(.inr 15)),((.inr 10),(.inr 17)),((.inr 10),(.inr 18)),((.inr 11),(.inr 16)),((.inr 11),(.inr 18)),((.inr 11),(.inr 19))]
def witness0 (i : Fin 20) : Fin 20 := Fin.ofNat 20 ((#[12,13,14,12,12,13,12,13,14,16,15,16,0,1,2,3,4,0,1,0] : Array Nat)[i.val]!)
theorem good0 : Admissible (termBoard terms0) := termGood terms0 (by decide) witness0 (by decide +kernel)
def terms1 : List (Term 21) := [((.inr 0),(.inr 12)),((.inr 0),(.inr 17)),((.inr 0),(.inr 19)),((.inr 1),(.inr 13)),((.inr 1),(.inr 18)),((.inr 2),(.inr 14)),((.inr 2),(.inr 19)),((.inr 3),(.inr 12)),((.inr 3),(.inr 15)),((.inr 4),(.inr 12)),((.inr 4),(.inr 13)),((.inr 4),(.inr 16)),((.inr 5),(.inr 13)),((.inr 5),(.inr 14)),((.inr 5),(.inr 17)),((.inr 6),(.inr 12)),((.inr 6),(.inr 14)),((.inr 6),(.inr 18)),((.inr 7),(.inr 13)),((.inr 7),(.inr 15)),((.inr 7),(.inr 19)),((.inr 8),(.inr 14)),((.inr 8),(.inr 15)),((.inr 8),(.inr 16)),((.inr 9),(.inr 16)),((.inr 9),(.inr 17)),((.inr 10),(.inr 15)),((.inr 10),(.inr 17)),((.inr 10),(.inr 18)),((.inr 11),(.inr 16)),((.inr 11),(.inr 18)),((.inr 11),(.inr 19)),((.inr 20),(.inr 20))]
def witness1 (i : Fin 21) : Fin 21 := Fin.ofNat 21 ((#[12,13,14,12,12,13,12,13,14,16,15,16,0,1,2,3,4,0,1,0,20] : Array Nat)[i.val]!)
theorem good1 : Admissible (termBoard terms1) := termGood terms1 (by decide) witness1 (by decide +kernel)
def off1 (i : Fin 21) : Atom 20 := if h : i.val<20 then .inr ⟨i.val,h⟩ else .inl false
theorem tail1 : Erasures (termBoard terms1) 1 (termBoard terms0) :=
  termPin terms1 terms0 off1 20 (by decide +kernel) good0 (by decide +kernel) (by decide +kernel) (.stop _)
def terms2 : List (Term 22) := [((.inr 0),(.inr 12)),((.inr 0),(.inr 17)),((.inr 0),(.inr 19)),((.inr 1),(.inr 13)),((.inr 1),(.inr 18)),((.inr 2),(.inr 14)),((.inr 2),(.inr 19)),((.inr 3),(.inr 12)),((.inr 3),(.inr 15)),((.inr 4),(.inr 12)),((.inr 4),(.inr 13)),((.inr 4),(.inr 16)),((.inr 5),(.inr 13)),((.inr 5),(.inr 14)),((.inr 5),(.inr 17)),((.inr 6),(.inr 12)),((.inr 6),(.inr 14)),((.inr 6),(.inr 18)),((.inr 7),(.inr 13)),((.inr 7),(.inr 15)),((.inr 7),(.inr 19)),((.inr 8),(.inr 14)),((.inr 8),(.inr 15)),((.inr 8),(.inr 16)),((.inr 9),(.inr 16)),((.inr 9),(.inr 17)),((.inr 10),(.inr 15)),((.inr 10),(.inr 17)),((.inr 10),(.inr 18)),((.inr 11),(.inr 16)),((.inr 11),(.inr 18)),((.inr 11),(.inr 19)),((.inr 20),(.inr 20)),((.inr 21),(.inr 21))]
def witness2 (i : Fin 22) : Fin 22 := Fin.ofNat 22 ((#[12,13,14,12,12,13,12,13,14,16,15,16,0,1,2,3,4,0,1,0,20,21] : Array Nat)[i.val]!)
theorem good2 : Admissible (termBoard terms2) := termGood terms2 (by decide) witness2 (by decide +kernel)
def off2 (i : Fin 22) : Atom 21 := if h : i.val<21 then .inr ⟨i.val,h⟩ else .inl false
theorem tail2 : Erasures (termBoard terms2) 2 (termBoard terms0) :=
  termPin terms2 terms1 off2 21 (by decide +kernel) good1 (by decide +kernel) (by decide +kernel) tail1
def terms3 : List (Term 23) := [((.inr 0),(.inr 12)),((.inr 0),(.inr 17)),((.inr 0),(.inr 19)),((.inr 1),(.inr 13)),((.inr 1),(.inr 18)),((.inr 2),(.inr 14)),((.inr 2),(.inr 19)),((.inr 3),(.inr 12)),((.inr 3),(.inr 15)),((.inr 4),(.inr 12)),((.inr 4),(.inr 13)),((.inr 4),(.inr 16)),((.inr 5),(.inr 13)),((.inr 5),(.inr 14)),((.inr 5),(.inr 17)),((.inr 6),(.inr 12)),((.inr 6),(.inr 14)),((.inr 6),(.inr 18)),((.inr 7),(.inr 13)),((.inr 7),(.inr 15)),((.inr 7),(.inr 19)),((.inr 8),(.inr 14)),((.inr 8),(.inr 15)),((.inr 8),(.inr 16)),((.inr 9),(.inr 16)),((.inr 9),(.inr 17)),((.inr 10),(.inr 15)),((.inr 10),(.inr 17)),((.inr 10),(.inr 18)),((.inr 11),(.inr 16)),((.inr 11),(.inr 18)),((.inr 11),(.inr 19)),((.inr 20),(.inr 20)),((.inr 21),(.inr 21)),((.inr 22),(.inr 22))]
def witness3 (i : Fin 23) : Fin 23 := Fin.ofNat 23 ((#[12,13,14,12,12,13,12,13,14,16,15,16,0,1,2,3,4,0,1,0,20,21,22] : Array Nat)[i.val]!)
theorem good3 : Admissible (termBoard terms3) := termGood terms3 (by decide) witness3 (by decide +kernel)
def off3 (i : Fin 23) : Atom 22 := if h : i.val<22 then .inr ⟨i.val,h⟩ else .inl false
theorem tail3 : Erasures (termBoard terms3) 3 (termBoard terms0) :=
  termPin terms3 terms2 off3 22 (by decide +kernel) good2 (by decide +kernel) (by decide +kernel) tail2

theorem terms0Pairs : ∀ i j : Fin 20, residual i j ↔
    (Sum.inr i,Sum.inr j)∈terms0 ∨ (Sum.inr j,Sum.inr i)∈terms0 := by
  have check : ∀ i j : Fin 20, (residualN[i.val]!.testBit j.val ==
    (terms0.contains ((Sum.inr i,Sum.inr j) : Term 20) ||
     terms0.contains ((Sum.inr j,Sum.inr i) : Term 20)))=true := by decide +kernel
  intro i j
  change residualN[i.val]!.testBit j.val = true ↔ _
  rw [beq_iff_eq.mp (check i j)]
  simp only [Bool.or_eq_true,List.contains_iff_mem]
theorem terms0Vars : ∀ t ∈ terms0, ∃ i j : Fin 20,t=(Sum.inr i,Sum.inr j) := by
  exact vars_ok (K:=terms0) (by decide +kernel)
theorem terms0Agree (x : Fin 20 → Bool) : ev terms0 x=true ↔ sem_Edge residual x :=
  pairSem terms0 residual terms0Pairs terms0Vars x
def initial (i : Fin 24) : Atom 23 := if i.val=3 then .inl true else .inr (Fin.ofNat 23 ((#[0,1,2,0,3,4,5,6,7,8,9,10,11,20,21,12,13,14,22,15,16,17,18,19] : Array Nat)[i.val]!))
def line (i : Fin 3) : Fin 24 := Fin.ofNat 24 ((#[13,14,18] : Array Nat)[i.val]!)
def shore : Finset (Fin 24) := Finset.univ.filter (fun i=>i.val<13)

theorem physical {D : Dag} (live : StrictLive 24 D) (correct : sem_Comp 24 board D)
    (zero : Bzero 24 D=0) (hard : ∀ i,line i ∈ ineligSet 24 D) :
    ∃ Q : Dag, StrictLive 20 Q ∧ Q.length+9≤D.length ∧ sem_Comp 20 residual Q := by
  have inject : Function.Injective line := by decide +kernel
  have goodChart (x : Fin 23→Bool) : val D (plug initial x) (outW 24 D)=ev terms3 x := by
    have eq : val D (plug initial x) (outW 24 D)=ev mainList (plug initial x) := by
      rw [Bool.eq_iff_iff]
      exact (correct _).trans (mainListAgree _).symm
    exact eq.trans (semanticChart initial (by decide +kernel : contains (chartList mainList initial) terms3=true)
      (by decide +kernel : contains terms3 (chartList mainList initial)=true) x)
  obtain ⟨Q,hs,fee,evQ⟩ := clampThenErase geo live correct shore (by decide +kernel)
    line inject 3 (by decide +kernel) (by decide +kernel)
    (fun i=>sem_noempty_chain_out geo live correct zero (hard i)) (a:=termBoard terms3) (c:=termBoard terms0)
    (plug initial) (fun x=>rfl) (plugRaw initial) goodChart good3 tail3
  change ∀ x : Fin 20→Bool,val Q x (outW 20 Q)=ev terms0 x at evQ
  exact ⟨Q,hs,fee,fun x=>by rw [evQ x]; exact terms0Agree x⟩
end Pin3
end ActualCharts

end PEqualNP.Outside.L_meta_9792.Rebate
