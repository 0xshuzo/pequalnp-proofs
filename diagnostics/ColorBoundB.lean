import PEqualNP.Defs

namespace SmallDeletion
abbrev Lit (n : ℕ) := Fin n × Bool

def Colored (H X : Finset (Fin n)) (p : Lit n) : Prop :=
  if p.2 then p.1 ∈ H ∧ p.1 ∈ X else p.1 ∉ H

theorem lift {C : Fin B → Finset (Lit n)} {H y : Finset (Fin n)}
    (allb : ∀ b, ∃ p ∈ C b, Colored H y p) :
    ∃ z ⊆ y, y.card ≤ z.card + B ∧ ∀ b, ∃ p ∈ C b, (p.1 ∈ z ↔ p.2 = true) := by
  classical
  choose p hp ok using allb
  let N := (Finset.univ.image (fun b : Fin B => (p b).1)).filter (fun i => i ∉ H)
  have nc : N.card ≤ B := by
    calc N.card ≤ (Finset.univ.image (fun b : Fin B => (p b).1)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
         _ ≤ (Finset.univ : Finset (Fin B)).card := Finset.card_image_le
         _ = B := by simp
  refine ⟨y \ N,Finset.sdiff_subset,?_,?_⟩
  · have sub : y ⊆ (y \ N) ∪ N := by
      intro i hi
      by_cases h : i ∈ N
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
    have u := Finset.card_le_card sub
    have v := Finset.card_union_le (y \ N) N
    omega
  · intro b
    refine ⟨p b,hp b,?_⟩
    have h := ok b
    cases e : (p b).2 with
    | true =>
      simp [Colored,e] at h
      have hn : (p b).1 ∉ N := fun v => (Finset.mem_filter.mp v).2 h.1
      exact iff_of_true (Finset.mem_sdiff.mpr ⟨h.2,hn⟩) (by simp [e])
    | false =>
      simp [Colored,e] at h
      have hn : (p b).1 ∈ N := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩,h⟩
      exact iff_of_false (fun v => (Finset.mem_sdiff.mp v).2 hn) (by simp [e])

theorem blocked (cl : Fin A → Fin B → Finset (Lit n)) (f : Finset (Fin n) → Prop)
    (mono : ∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l+g → f s → f s')
    (formula : ∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l+g →
      (f S ↔ ∃ a, ∀ b, ∃ p ∈ cl a b, (p.1 ∈ S ↔ p.2=true)))
    (gb : B ≤ g) (y : Finset (Fin n)) (hy : y.card=l+g) (fy : ¬f y)
    (a : Fin A) (H : Finset (Fin n)) :
    ∃ b : Fin B, ¬ ∃ p ∈ cl a b, Colored H y p := by
  classical
  by_contra! allb
  obtain ⟨z,zy,near,sat⟩ := lift allb
  have up : z.card ≤ l+g := (Finset.card_le_card zy).trans hy.le
  have lo : l ≤ z.card := by omega
  exact fy (mono z y zy lo hy.le ((formula z lo up).mpr ⟨a,sat⟩))

theorem findMissing {C : Finset (Lit n)} {H x y : Finset (Fin n)}
    {p : Lit n} (hp : p ∈ C) (hit : Colored H x p)
    (fails : ¬ ∃ q ∈ C, Colored H y q) : p.1 ∈ x ∧ p.1 ∉ y := by
  have hy : ¬ Colored H y p := fun h => fails ⟨p,hp,h⟩
  cases e : p.2 <;> simp_all [Colored]

end SmallDeletion


namespace SmallDeletionProtocol

universe u v
variable {X : Type u} {Z : Type v}

private def Owned (f : X → X → Bool) :=
  (∀ x y y', f x y = f x y') ∨ (∀ x x' y, f x y = f x' y)

private def Game (W : X → X → Z → Prop) : ℕ → (X → X → Prop) → Prop
  | 0, G => ∃ z, ∀ x y, G x y → W x y z
  | k+1, G => ∃ f, Owned f ∧ ∀ b, Game W k (fun x y => G x y ∧ f x y = b)

private theorem weaken {W : X → X → Z → Prop} {k : ℕ} {G G' : X → X → Prop}
    (h : ∀ x y, G' x y → G x y) (p : Game W k G) : Game W k G' := by
  induction k generalizing G G' with
  | zero =>
    obtain ⟨z, hz⟩ := p
    exact ⟨z, fun x y h' => hz x y (h x y h')⟩
  | succ k ih =>
    obtain ⟨f, hf, p⟩ := p
    exact ⟨f, hf, fun b => ih (fun x y hx => ⟨h x y hx.1, hx.2⟩) (p b)⟩

private theorem bitQuery {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (f : X → X → Bool) (hf : Owned f)
    (cont : ∀ b, Game W k (fun x y => G x y ∧ f x y = b)) :
    Game W (k+1) G := ⟨f, hf, cont⟩

private theorem numQuery {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (a : ℕ) (f : X → X → ℕ)
    (hf : (∀ x y y', f x y = f x y') ∨ (∀ x x' y, f x y = f x' y))
    (bound : ∀ x y, G x y → f x y < 2^a)
    (cont : ∀ r, Game W k (fun x y => G x y ∧ f x y = r)) : Game W (k+a) G := by
  induction a generalizing G f with
  | zero =>
    exact weaken (fun x y h => ⟨h, by have := bound x y h; simpa using this⟩) (cont 0)
  | succ a ih =>
    apply bitQuery (fun x y => decide (f x y % 2 = 1))
    · rcases hf with h | h
      · left; intro x y y'; dsimp only; rw [h x y y']
      · right; intro x x' y; dsimp only; rw [h x x' y]
    intro b
    apply ih (f := fun x y => f x y / 2)
    · rcases hf with h | h
      · left; intro x y y'; rw [h x y y']
      · right; intro x x' y; rw [h x x' y]
    · intro x y hx
      have hh := bound x y hx.1
      rw [pow_succ] at hh
      omega
    · intro r
      apply weaken _ (cont (2*r + (if b then 1 else 0)))
      rintro x y ⟨⟨hg, hb⟩, hr⟩
      refine ⟨hg, ?_⟩
      change f x y / 2 = r at hr
      cases b <;> simp_all <;> omega

private def Local {d : ℕ} (τ : X → X → Fin d → Bool) :=
  ∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y', (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
    (∀ x x' y, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)

private theorem realize {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (p : Game W k G) : ∃ (τ : X → X → Fin k → Bool) (o : (Fin k → Bool) → Z),
      Local τ ∧ ∀ x y, G x y → W x y (o (τ x y)) := by
  classical
  induction k generalizing G with
  | zero =>
    obtain ⟨z, hz⟩ := p
    exact ⟨fun _ _ => Fin.elim0, fun _ => z, fun t => t.elim0, hz⟩
  | succ k ih =>
    obtain ⟨f, hf, hp⟩ := p
    choose τ o hloc hw using fun b => ih (hp b)
    let tr : X → X → Fin (k+1) → Bool := fun x y => Fin.cons (f x y) (τ (f x y) x y)
    refine ⟨tr, fun w => o (w 0) (Fin.tail w), ?_, ?_⟩
    · intro t
      refine Fin.cases ?_ (fun i => ?_) t
      · intro w
        rcases hf with h | h
        · exact Or.inl (fun x y y' _ _ => h x y y')
        · exact Or.inr (fun x x' y _ _ => h x x' y)
      · intro w
        have past {x y : X} (h : ∀ u < i.succ, tr x y u = w u) :
            f x y = w 0 ∧ ∀ u < i, τ (w 0) x y u = Fin.tail w u := by
          have he := h 0 (by simp)
          change f x y = w 0 at he
          refine ⟨he, fun u hu => ?_⟩
          simpa [tr, he, Fin.tail] using h u.succ (Fin.succ_lt_succ_iff.mpr hu)
        rcases hloc (w 0) i (Fin.tail w) with h | h
        · left
          intro x y y' h₁ h₂
          simpa [tr, (past h₁).1, (past h₂).1] using h x y y' (past h₁).2 (past h₂).2
        · right
          intro x x' y h₁ h₂
          simpa [tr, (past h₁).1, (past h₂).1] using h x x' y (past h₁).2 (past h₂).2
    · intro x y hg
      simpa [tr, Fin.tail] using hw (f x y) x y ⟨hg, rfl⟩





theorem certificateProtocol (n l g T B : ℕ) (f : Finset (Fin n) → Prop) (hn : 1≤n)
    (test : Finset (Fin n) → Fin T → Fin B → (Fin n × Bool) → Prop)
    (pos : ∀ x, x.card=l → f x → ∃ t, ∀ b, ∃ p, test x t b p)
    (neg : ∀ y, y.card=l+g → ¬f y → ∀ t, ¬∀ b, ∃ p, test y t b p)
    (which : ∀ x y t b p, test x t b p → ¬test y t b p → p.1∈x ∧ p.1∉y) :
    ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool)
      (o : (Fin d → Bool) → Fin n), d ≤ Nat.clog 2 T + Nat.clog 2 B + Nat.clog 2 n ∧
      Local τ ∧ ∀ x y, x.card=l → y.card=l+g → f x → ¬f y →
       o (τ x y)∈x ∧ o (τ x y)∉y := by
  classical
  let G := fun (x y : Finset (Fin n)) => x.card=l ∧ y.card=l+g ∧ f x ∧ ¬f y
  let W := fun (x y : Finset (Fin n)) (i : Fin n) => i∈x ∧ i∉y
  let Ok := fun x t => ∀ b, ∃ p, test x t b p
  let J := fun x => if h : ∃ t, Ok x t then h.choose.val else 0
  have ja {x y} (h : G x y) : ∃ t : Fin T, J x=t.val ∧ Ok x t := by
    have e : ∃ t, Ok x t := pos x h.1 h.2.2.1
    exact ⟨e.choose,dite_eq_left e,e.choose_spec⟩
  let L := fun y v => if h : ∃ b : Fin B, ∃ t : Fin T, t.val=v ∧
      ¬ ∃ p, test y t b p then h.choose.val else 0
  have lb {x y} (h : G x y) {a : Fin T} (av : J x=a.val) :
      ∃ b : Fin B, L y (J x)=b.val ∧ ¬∃ p, test y a b p := by
    obtain ⟨b,hb⟩ := Classical.not_forall.mp (neg y h.2.1 h.2.2.2 a)
    have ex : ∃ b : Fin B, ∃ t : Fin T, t.val=J x ∧ ¬ ∃ p, test y t b p :=
      ⟨b,a,av.symm,hb⟩
    obtain ⟨a',eq,v⟩ := ex.choose_spec
    have eqa : a'=a := Fin.ext (eq.trans av)
    exact ⟨ex.choose,dite_eq_left ex,eqa ▸ v⟩
  let d := (0+Nat.clog 2 n)+Nat.clog 2 B+Nat.clog 2 T
  have game : Game W d G := by
    apply numQuery _ (fun x _ => J x) (Or.inl (by intros; rfl))
    · intro x y h
      obtain ⟨a,eq,_⟩ := ja h
      exact eq ▸ a.isLt.trans_le (Nat.le_pow_clog (by decide) _)
    intro t
    apply numQuery _ (fun _ y => L y t) (Or.inr (by intros; rfl))
    · rintro x y ⟨h,ht⟩
      obtain ⟨a,eq,_⟩ := ja h
      obtain ⟨b,eb,_⟩ := lb h eq
      rw [←ht,eb]; exact b.isLt.trans_le (Nat.le_pow_clog (by decide) _)
    intro u
    let Hit := fun x (p : Fin n × Bool) => ∃ a : Fin T, ∃ b : Fin B, a.val=t ∧ b.val=u ∧ test x a b p
    let coord := fun x => if h : ∃ p, Hit x p then h.choose.1 else (⟨0,hn⟩ : Fin n)
    apply numQuery _ (fun x _ => (coord x).val) (Or.inl (by intros; rfl))
    · exact fun x _ _ => (coord x).isLt.trans_le (Nat.le_pow_clog (by decide) _)
    intro j
    refine ⟨if h : j<n then ⟨j,h⟩ else ⟨0,hn⟩,?_⟩
    rintro x y ⟨⟨⟨h,ht⟩,hu⟩,hj⟩
    obtain ⟨a,ea,ok⟩ := ja h
    obtain ⟨b,eb,bad⟩ := lb h ea
    have av : a.val=t := ea.symm.trans ht
    have bv : b.val=u := eb.symm.trans (by rw [ht]; exact hu)
    obtain ⟨p,ps⟩ := ok b
    have ex : ∃ q, Hit x q := ⟨p,a,b,av,bv,ps⟩
    obtain ⟨aa,bb,aa',bb',qs⟩ := ex.choose_spec
    have eaa : aa=a := Fin.ext (aa'.trans av.symm)
    have ebb : bb=b := Fin.ext (bb'.trans bv.symm)
    subst aa; subst bb
    have win := which x y a b ex.choose qs (fun hy => bad ⟨_,hy⟩)
    have cj : coord x=ex.choose.1 := by simp only [coord,dite_eq_left ex]
    have ji : j<n := hj ▸ (coord x).isLt
    have eq : (⟨j,ji⟩ : Fin n) = ex.choose.1 := (Fin.ext hj.symm).trans cj
    simpa only [dite_eq_left ji,eq,W] using win
  obtain ⟨τ,o,hl,hw⟩ := realize game
  exact ⟨d,τ,o,by dsimp [d]; omega,hl,fun x y a b c e => hw x y ⟨a,b,c,e⟩⟩

theorem band (n l g A B K : ℕ) (f : Finset (Fin n) → Prop)
    (cl : Fin A → Fin B → Finset (SmallDeletion.Lit n)) (hn : 1≤n)
    (mono : ∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l+g → f s → f s')
    (formula : ∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l+g →
      (f S ↔ ∃ a, ∀ b, ∃ p ∈ cl a b, (p.1 ∈ S ↔ p.2=true)))
    (gb : B ≤ g) (bank : Fin K → Finset (Fin n))
    (cover : ∀ (v : Fin B → Fin n) (x : Finset (Fin n)), ∃ k : Fin K,
      ∀ b, v b ∈ bank k ↔ v b ∈ x) :
    ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool)
      (o : (Fin d → Bool) → Fin n), d ≤ Nat.clog 2 (A*K) + Nat.clog 2 B + Nat.clog 2 n ∧
      Local τ ∧ ∀ x y, x.card=l → y.card=l+g → f x → ¬f y →
       o (τ x y)∈x ∧ o (τ x y)∉y := by
  classical
  let E : Fin A × Fin K ≃ Fin (A*K) := finProdFinEquiv
  let test := fun (x : Finset (Fin n)) (t : Fin (A*K)) (b : Fin B) (p : Fin n × Bool) =>
    p ∈ cl (E.symm t).1 b ∧ SmallDeletion.Colored (bank (E.symm t).2) x p
  apply certificateProtocol n l g (A*K) B f hn test
  · intro x hx fx
    obtain ⟨a,h⟩ := (formula x hx.ge (by omega)).mp fx
    choose p hp ps using h
    obtain ⟨k,hk⟩ := cover (fun b => (p b).1) x
    refine ⟨E (a,k),?_⟩
    intro b
    refine ⟨p b,?_⟩
    simp only [test,Equiv.symm_apply_apply]
    refine ⟨hp b,?_⟩
    have hit := ps b
    have eq := hk b
    cases e : (p b).2 <;> simp_all [SmallDeletion.Colored]
  · intro y hy fy t allb
    obtain ⟨b,hb⟩ := SmallDeletion.blocked cl f mono formula gb y hy fy (E.symm t).1 (bank (E.symm t).2)
    exact hb (allb b)
  · intro x y t b p good bad
    have neg : ¬ SmallDeletion.Colored (bank (E.symm t).2) y p := fun z => bad ⟨good.1,z⟩
    have hx := good.2
    cases e : p.2 <;> simp_all [SmallDeletion.Colored]

end SmallDeletionProtocol



namespace GreedyBank
open Finset

variable {R H : Type*} [DecidableEq R] (hit : H → R → Prop)
noncomputable def leftOver (D : Finset R) (row : H) := by
  classical
  exact D.filter (fun r => ¬hit row r)

theorem halves {q : ℕ} (hq : 0 < q) (U : Finset R)
    (step : ∀ D ⊆ U, ∃ row : H, D.card ≤ q * (D.card - (leftOver hit D row).card)) :
    ∃ (rows : List H) (E : Finset R), rows.length = q ∧ E ⊆ U ∧
      2*E.card ≤ U.card ∧ ∀ r ∈ U, r ∉ E → ∃ h ∈ rows, hit h r := by
  classical
  have stage (k : ℕ) : ∃ (rows : List H) (D : Finset R), rows.length=k ∧ D ⊆ U ∧
      k*D.card ≤ q*(U.card-D.card) ∧ ∀ r ∈ U, r ∉ D → ∃ h ∈ rows, hit h r := by
    induction k with
    | zero => exact ⟨[],U,rfl,Finset.Subset.rfl, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨rows,D,hlen,hsub,price,hits⟩ := ih
      obtain ⟨h,drop⟩ := step D hsub
      let E := leftOver hit D h
      have ed : E ⊆ D := Finset.filter_subset _ _
      have ne := Finset.card_le_card ed
      have du := Finset.card_le_card hsub
      have gap : U.card-E.card = (U.card-D.card)+(D.card-E.card) := by omega
      refine ⟨h::rows,E,by simp [hlen],ed.trans hsub,?_,?_⟩
      · rw [Nat.succ_mul,gap,Nat.mul_add]
        exact Nat.add_le_add ((Nat.mul_le_mul_left k ne).trans price) (ne.trans drop)
      · intro r ru re
        by_cases rd : r ∈ D
        · have ok : hit h r := by
            by_contra hn
            exact re (Finset.mem_filter.mpr ⟨rd,hn⟩)
          exact ⟨h,List.mem_cons_self,ok⟩
        · obtain ⟨c,hc,hcr⟩ := hits r ru rd
          exact ⟨c,List.mem_cons_of_mem _ hc,hcr⟩
  obtain ⟨rows,E,sz,sub,price,hits⟩ := stage q
  have ee : E.card ≤ U.card-E.card := by
    by_contra! hh
    exact (Nat.not_lt_of_ge price) (Nat.mul_lt_mul_of_pos_left hh hq)
  exact ⟨rows,E,sz,sub,by omega,hits⟩

theorem covers {q : ℕ} (hq : 0 < q) (U : Finset R)
    (step : ∀ D ⊆ U, ∃ row : H, D.card ≤ q * (D.card - (leftOver hit D row).card))
    (k : ℕ) (enough : U.card < 2^k) :
    ∃ rows : List H, rows.length=q*k ∧ ∀ r ∈ U, ∃ h ∈ rows, hit h r := by
  classical
  induction k generalizing U with
  | zero =>
    have e : U = ∅ := Finset.card_eq_zero.mp (by simpa using enough)
    exact ⟨[],by simp,by simp [e]⟩
  | succ k ih =>
    obtain ⟨rows,E,len,sub,half,first⟩ := halves hit hq U step
    have ek : E.card < 2^k := by rw [pow_succ] at enough; omega
    obtain ⟨rest,len2,second⟩ := ih E (fun D ds => step D (ds.trans sub)) ek
    refine ⟨rows++rest,by simp [len,len2,Nat.mul_succ,Nat.add_comm],?_⟩
    intro r hr
    by_cases he : r ∈ E
    · obtain ⟨h,hm,ok⟩ := second r he
      exact ⟨h,List.mem_append_right _ hm,ok⟩
    · obtain ⟨h,hm,ok⟩ := first r hr he
      exact ⟨h,List.mem_append_left _ hm,ok⟩

end GreedyBank

namespace UniversalBank
open Finset
abbrev Assignment (n B : ℕ) := Fin B → Fin n × Bool

def hit (row : Finset (Fin n)) (r : Assignment n B) : Prop :=
  ∀ b, (r b).1 ∈ row ↔ (r b).2 = true

noncomputable def requests (n B : ℕ) : Finset (Assignment n B) := by
  classical
  exact Finset.univ.filter (fun r => ∃ row, hit row r)

theorem popularity (r : Assignment n B) (real : ∃ row, hit row r) :
    Fintype.card (Finset (Fin n)) ≤ 2^B * (Finset.univ.filter (fun H => @decide (hit H r) (Classical.propDecidable _))).card := by
  classical
  obtain ⟨z,hz⟩ := real
  let D := Finset.univ.image (fun b : Fin B => (r b).1)
  have inD (b : Fin B) : (r b).1 ∈ D := Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩
  let fix := fun H : Finset (Fin n) => (H \ D) ∪ (z ∩ D)
  let F := Finset.univ.filter (fun H => @decide (hit H r) (Classical.propDecidable _))
  have mem (H : Finset (Fin n)) : fix H ∈ F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    apply decide_eq_true
    intro b
    simpa [fix,inD b] using hz b
  let code (H : Finset (Fin n)) : (Fin B → Bool) × ↥F :=
    ⟨fun b => decide ((r b).1 ∈ H),⟨fix H,mem H⟩⟩
  have inj : Function.Injective code := by
    intro x y e
    have h1 := congrArg Prod.fst e
    have h2 := congrArg (fun z : (Fin B → Bool) × ↥F => z.2.val) e
    change fix x = fix y at h2
    ext u
    by_cases hu : u ∈ D
    · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hu
      have vals := congrFun h1 b
      change decide ((r b).1 ∈ x) = decide ((r b).1 ∈ y) at vals
      simpa using vals
    · have same : u ∈ fix x ↔ u ∈ fix y := by rw [h2]
      simpa [fix,hu] using same
  have H := Fintype.card_le_of_injective code inj
  change Fintype.card (Finset (Fin n)) ≤ 2^B * F.card
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe] using H



theorem someRow (D : Finset (Assignment n B)) (sub : D ⊆ requests n B) :
    ∃ H : Finset (Fin n), D.card ≤ 2^B *
      (D.card - (GreedyBank.leftOver hit D H).card) := by
  classical
  let C : Finset (Finset (Fin n)) := Finset.univ
  let w (H : Finset (Fin n)) (r : Assignment n B) : ℕ := if hit H r then 1 else 0
  have mass (r : Assignment n B) (hr : r ∈ D) : C.card ≤ 2^B * ∑ H ∈ C, w H r := by
    have pop := popularity r (Finset.mem_filter.mp (sub hr)).2
    have summ : ∑ H ∈ C, w H r = (C.filter fun H => hit H r).card := by
      simp [w,Finset.sum_boole]
    rw [summ]
    simpa [C] using pop
  have residual (H : Finset (Fin n)) :
      (D.card - (GreedyBank.leftOver hit D H).card) = ∑ r ∈ D, w H r := by
    have eq := Finset.card_sdiff_of_subset
      (show GreedyBank.leftOver hit D H ⊆ D from Finset.filter_subset _ _)
    have sets : D \ GreedyBank.leftOver hit D H = D.filter (hit H) := by
      ext r; by_cases h : hit H r <;> simp [GreedyBank.leftOver,h]
    rw [←eq,sets]
    simp [w,Finset.sum_boole]
  by_contra! allsmall
  have strict : ∑ H ∈ C, (2^B * ∑ r ∈ D, w H r) < ∑ _H ∈ C, D.card := by
    have tiny (H : Finset (Fin n)) : 2^B * (∑ r ∈ D, w H r) < D.card := by
      simpa only [residual] using allsmall H
    exact Finset.sum_lt_sum (fun H _ => (tiny H).le) ⟨∅,Finset.mem_univ _,tiny ∅⟩
  have low := Finset.sum_le_sum mass
  have rearr : ∑ r ∈ D, 2^B * ∑ H ∈ C, w H r =
      ∑ H ∈ C, (2^B * ∑ r ∈ D, w H r) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [←rearr] at strict
  have count : ∑ _r ∈ D, C.card = ∑ _H ∈ C, D.card := by simp [Nat.mul_comm]
  exact (Nat.not_lt_of_ge low) (strict.trans_eq count.symm)

end UniversalBank

namespace UniversalBank
def rounds (n B : ℕ) := (2*n)*B+1

theorem small (n B : ℕ) : ∃ bank : Fin (2^B*rounds n B) → Finset (Fin n),
    ∀ (v : Fin B → Fin n) (x : Finset (Fin n)), ∃ k, ∀ b, v b ∈ bank k ↔ v b ∈ x := by
  classical
  have card : (requests n B).card ≤ (2*n)^B := by
    refine (Finset.card_le_univ _).trans_eq ?_
    simp [Assignment,Fintype.card_fun,Fintype.card_prod,Nat.mul_comm]
  have ceiling : (requests n B).card < 2^rounds n B := by
    have h : 2*n ≤ 2^(2*n) := Nat.lt_two_pow_self.le
    have pp := Nat.pow_le_pow_left h B
    rw [←pow_mul] at pp
    exact (card.trans pp).trans_lt (by
      have z : 0 < 2^((2*n)*B) := by positivity
      simp only [rounds,pow_succ]; omega)
  obtain ⟨L,len,allr⟩ := GreedyBank.covers hit (by positivity : 0 < 2^B)
    (requests n B) (fun D ds => someRow D ds) (rounds n B) ceiling
  let bank := fun j : Fin (2^B*rounds n B) => L.get (Fin.cast len.symm j)
  refine ⟨bank,?_⟩
  intro v x
  let r : Assignment n B := fun b => (v b,decide (v b ∈ x))
  have rr : r ∈ requests n B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,?_⟩
    intro b; simp [r]
  obtain ⟨H,memh,ok⟩ := allr r rr
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp memh
  refine ⟨Fin.cast len j,?_⟩
  intro b
  have o := ok b
  change v b ∈ L.get (Fin.cast len.symm (Fin.cast len j)) ↔ v b ∈ x
  simpa [r] using o

theorem price (n B : ℕ) (hn : 1≤n) :
    2^B * rounds n B ≤ 2^(2*B + Nat.clog 2 n + 1) := by
  have bn : B+1 ≤ 2^B := Nat.lt_two_pow_self
  have nn : n ≤ 2^Nat.clog 2 n := Nat.le_pow_clog (by decide) _
  have rr : rounds n B ≤ 2*n*(B+1) := by unfold rounds; nlinarith
  calc
    2^B * rounds n B ≤ 2^B*(2*n*(B+1)) := Nat.mul_le_mul_left _ rr
    _ ≤ 2^B*(2*(2^Nat.clog 2 n)*(2^B)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 nn) bn)
    _ = 2^(2*B + Nat.clog 2 n + 1) := by
      rw [show 2*B = B+B by omega]
      simp only [pow_add,pow_one]
      ring

end UniversalBank

namespace SmallDeletionProtocol
theorem boundedClauseCount (n l g A B : ℕ) (f : Finset (Fin n) → Prop)
    (cl : Fin A → Fin B → Finset (SmallDeletion.Lit n)) (hn : 1≤n) (hg : 1≤g)
    (mono : ∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l+g → f s → f s')
    (formula : ∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l+g →
      (f S ↔ ∃ a, ∀ b, ∃ p ∈ cl a b, (p.1 ∈ S ↔ p.2=true)))
    (gb : B ≤ g) :
    ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool)
      (o : (Fin d → Bool) → Fin n),
      d ≤ Nat.clog 2 A + Nat.clog 2 B + 5*(g + Nat.log 2 n) ∧
      Local τ ∧ ∀ x y, x.card=l → y.card=l+g → f x → ¬f y →
       o (τ x y)∈x ∧ o (τ x y)∉y := by
  obtain ⟨config,hit⟩ := UniversalBank.small n B
  obtain ⟨d,τ,o,hd,hl,hw⟩ := band n l g A B _ f cl hn mono formula gb config hit
  have num : A * (2^B * UniversalBank.rounds n B) ≤
      2^(Nat.clog 2 A+(2*B+Nat.clog 2 n+1)) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (UniversalBank.price n B hn)
  have lg := (Nat.clog_le_iff_le_pow (by decide : 1<2)).2 num
  have lgN : Nat.clog 2 n ≤ Nat.log 2 n+1 :=
    (Nat.clog_le_iff_le_pow (by decide)).2 (Nat.lt_pow_succ_log_self (by decide) n).le
  exact ⟨d,τ,o,by omega,hl,hw⟩

end SmallDeletionProtocol
