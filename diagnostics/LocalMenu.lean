import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_754_aux

open scoped Classical
open Finset

private theorem wordBound {A : Type*} [Fintype A] {k : ℕ} (B : Finset A) :
    (univ.filter (fun f : Fin k → A => ∀ i, f i ∈ B)).card ≤ B.card ^ k := by
  classical
  let embed (w : Fin k → B) : Fin k → A := fun i => w i
  have sub : univ.filter (fun f : Fin k → A => ∀i, f i ∈ B) ⊆ univ.image embed := by
    intro f hf
    exact mem_image.mpr ⟨(fun i => ⟨f i,(mem_filter.mp hf).2 i⟩),mem_univ _,rfl⟩
  exact (card_le_card sub).trans ((card_image_le).trans (by simp))

theorem shortMenu {A J : Type*} [Fintype A] [Nonempty A] (R : Finset J) (bad : J → Finset A)
    (N M : ℕ) (positive : 0<N) (few : R.card < 2^N) (half : 2*M ≤ Fintype.card A)
    (cap : ∀ j∈R, (bad j).card≤M) :
    ∃ menu : Fin N → A, ∀ j∈R, ∃ i, menu i ∉ bad j := by
  classical
  let fail (j : J) := univ.filter (fun f : Fin N → A => ∀i, f i ∈ bad j)
  have mass : (R.biUnion fail).card ≤ R.card*M^N := calc
    _ ≤ ∑ j∈R,(fail j).card := card_biUnion_le
    _ ≤ ∑ _j∈R,M^N := sum_le_sum (fun j hj => (wordBound (bad j)).trans (Nat.pow_le_pow_left (cap j hj) N))
    _ = _ := by simp
  have gap : R.card*M^N < (Fintype.card A)^N := by
    by_cases z : M=0
    · subst M
      have hp : 0 < Fintype.card A ^ N := Nat.pow_pos Fintype.card_pos
      simpa [Nat.zero_pow (by omega : N≠0)] using hp
    · calc
        R.card*M^N < 2^N*M^N := Nat.mul_lt_mul_of_pos_right few (Nat.pow_pos (by omega))
        _ = (2*M)^N := (Nat.mul_pow _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_left half N
  obtain ⟨menu,_,h⟩ := exists_mem_notMem_of_card_lt_card
    (t:=(univ : Finset (Fin N → A))) (by simpa using mass.trans_lt gap)
  refine ⟨menu,?_⟩
  intro j hj
  by_contra! hall
  exact h (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,hall⟩⟩)

private theorem collisionCap {A K : Type*} [Fintype A] [Fintype K] (a b : A) (ab : a ≠ b) :
    (univ.filter (fun f : A → K => f a=f b)).card ≤
      Fintype.card K ^ (Fintype.card A-1) := by
  classical
  let H := univ.filter (fun f : A → K => f a=f b)
  let cut (f : A → K) : {x : A // x≠a} → K := fun x=> f x
  have inj : Set.InjOn cut (↑H) := by
    intro f hf g hg eq
    have fc : f a=f b := (mem_filter.mp hf).2
    have gc : g a=g b := (mem_filter.mp hg).2
    funext x
    by_cases e : x=a
    · subst x
      exact fc.trans ((congrFun eq ⟨b,Ne.symm ab⟩).trans gc.symm)
    · exact congrFun eq ⟨x,e⟩
  calc
    H.card = (H.image cut).card := (card_image_of_injOn inj).symm
    _ ≤ Fintype.card ({x : A // x≠a} → K) := card_le_univ _
    _ = _ := by simp [Fintype.card_subtype_compl]

theorem colorMenu {A J : Type*} [Fintype A] [Nonempty A] (R : Finset J)
    (conf : J → Finset (A×A)) (N T k : ℕ) (positive : 0<N) (few : R.card<2^N)
    (colors : 0<k) (rich : 2*T≤k) (cap : ∀j∈R,(conf j).card ≤ T)
    (off : ∀j∈R,∀ p∈conf j,p.1≠p.2) :
    ∃ menu : Fin N → A → Fin k, ∀j∈R,∃i,∀ p∈conf j,menu i p.1≠menu i p.2 := by
  classical
  letI : NeZero k := ⟨by omega⟩
  let bad (p : A×A) := univ.filter (fun f : A→Fin k => f p.1=f p.2)
  let M := k^(Fintype.card A-1)
  have price (j) (hj:j∈R) : ((conf j).biUnion bad).card ≤ T*M := calc
    _ ≤ ∑p∈conf j,(bad p).card := card_biUnion_le
    _ ≤ ∑_p∈conf j,M := sum_le_sum (fun p hp=>by simpa only [M,Fintype.card_fin] using collisionCap (K:=Fin k) p.1 p.2 (off j hj p hp))
    _ = (conf j).card*M := by simp
    _ ≤ _ := Nat.mul_le_mul_right M (cap j hj)
  have cA : 0<Fintype.card A := Fintype.card_pos
  have total : 2*(T*M) ≤ Fintype.card (A→Fin k) := by
    rw [Fintype.card_fun,Fintype.card_fin,←Nat.mul_assoc]
    calc
      2*T*M ≤ k*M := Nat.mul_le_mul_right _ rich
      _ = k^(Fintype.card A-1+1) := by simp [M,pow_succ,Nat.mul_comm]
      _ = _ := by rw [Nat.sub_add_cancel (by omega)]
  obtain ⟨menu,h⟩ := shortMenu R (fun j=>(conf j).biUnion bad) N (T*M) positive few total price
  refine ⟨menu,?_⟩
  intro j hj
  obtain ⟨i,no⟩:=h j hj
  exact ⟨i,fun p hp eq=>no (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_univ _,eq⟩⟩)⟩

end PEqualNP.Outside.L_clb_754_aux

namespace PEqualNP.Outside.L_clb_754_aux
open Finset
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

def Local {d : ℕ} (τ : X → X → Fin d → Bool) :=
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

private theorem valueQuery {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    {A : Type*} [Fintype A] [Inhabited A] (a : ℕ) (hA : Fintype.card A ≤ 2^a)
    (f : X → X → A)
    (hf : (∀ x y y', f x y = f x y') ∨ (∀ x x' y, f x y = f x' y))
    (cont : ∀ r, Game W k (fun x y => G x y ∧ f x y = r)) : Game W (k+a) G := by
  classical
  let enc := Fintype.equivFin A
  let dec (i : ℕ) := if h : i < Fintype.card A then enc.symm ⟨i,h⟩ else default
  have inv (z : A) : dec (enc z).val = z := by simp [dec, (enc z).isLt]
  apply numQuery a (fun x y => (enc (f x y)).val)
  · rcases hf with hl | hr
    · left; intro x y y'; rw [hl x y y']
    · right; intro x x' y; rw [hr x x' y]
  · intro x y _; exact (enc (f x y)).isLt.trans_le hA
  · intro r
    apply weaken _ (cont (dec r))
    rintro x y ⟨hg, he⟩
    exact ⟨hg, (inv _).symm.trans (congrArg dec he)⟩



private noncomputable def uniqueOut {n : ℕ} (hn : 0<n) (x y : Finset (Fin n)) : Fin n :=
  if h : (x\y).Nonempty then h.choose else ⟨0,hn⟩

theorem localMenu {n a b : ℕ} (hn : 0<n) (capA : n+1≤2^a) (capB : n≤2^a)
    (Xset Yset : Finset (Finset (Fin n))) {A : Type*} [Fintype A] [Nonempty A]
    (key : Finset (Fin n) → A) (conf : Finset (Fin n) → Finset (A×A)) (T : ℕ)
    (rich : 2*T≤2^b) (small : ∀y∈Yset,(conf y).card≤T)
    (off : ∀y∈Yset,∀p∈conf y,p.1≠p.2)
    (disagree : ∀ y∈Yset,∀x∈Xset,∀z∈Xset,(x\y).card=1 → (z\y).card=1 →
       uniqueOut hn x y ≠ uniqueOut hn z y → (key x,key z)∈conf y ∨ (key z,key x)∈conf y) :
    ∃(τ : Finset (Fin n) → Finset (Fin n) → Fin (a+b+a) → Bool)
      (o : (Fin (a+b+a) → Bool) → Fin n), Local τ ∧
        ∀x∈Xset,∀y∈Yset,(x\y).card=1 → o (τ x y)∈x ∧ o (τ x y)∉y := by
  classical
  have sz : Yset.card < 2^(n+1) := calc
    _ ≤ Fintype.card (Finset (Fin n)) := card_le_univ _
    _ = 2^n := by simp
    _ < _ := by rw [pow_succ]; have : 0<2^n := Nat.pow_pos (by decide); omega
  obtain ⟨menu,good⟩:=colorMenu Yset conf (n+1) T (2^b) (by omega) sz (Nat.pow_pos (by decide)) rich small off
  let ix (y : Finset (Fin n)) : Fin (n+1) := if h:y∈Yset then (good y h).choose else 0
  have sep {y} (hy:y∈Yset) : ∀p∈conf y,menu (ix y) p.1≠menu (ix y) p.2 := by
    simpa only [ix,dif_pos hy] using (good y hy).choose_spec
  let G (x y : Finset (Fin n)) := x∈Xset ∧ y∈Yset ∧ (x\y).card=1
  let ans (y : Finset (Fin n)) (v : Fin (2^b)) : Fin n :=
    if h : ∃z,G z y ∧ menu (ix y) (key z)=v then uniqueOut hn h.choose y else ⟨0,hn⟩
  have correct {x y} (hg:G x y) : ans y (menu (ix y) (key x))=uniqueOut hn x y := by
    have ok : ∃z,G z y ∧ menu (ix y) (key z)=menu (ix y) (key x) := ⟨x,hg,rfl⟩
    simp only [ans,dif_pos ok]
    by_contra ne
    have hz:=ok.choose_spec
    rcases disagree y hg.2.1 _ hz.1.1 _ hg.1 hz.1.2.2 hg.2.2 ne with h|h
    · exact sep hg.2.1 _ h hz.2
    · exact sep hg.2.1 _ h hz.2.symm
  let W (x y : Finset (Fin n)) (i : Fin n) := i∈x ∧ i∉y
  letI : NeZero n := ⟨by omega⟩
  have game : Game W (a+b+a) G := by
    apply valueQuery a (by simpa using capA) (fun _ y=>ix y) (Or.inr (by intros;rfl))
    intro i
    apply valueQuery b (by simp) (fun x _=>menu i (key x)) (Or.inl (by intros;rfl))
    intro v
    rw [←Nat.zero_add a]
    apply valueQuery (k:=0) a (by simpa using capB) (fun _ y=>ans y v) (Or.inr (by intros;rfl))
    intro j
    refine ⟨j,?_⟩
    rintro x y ⟨⟨⟨hg,hi⟩,hv⟩,hj⟩
    change ix y=i at hi
    change menu i (key x)=v at hv
    change ans y v=j at hj
    change j∈x ∧ j∉y
    rw [←hj,←hv,←hi,correct hg]
    have hnz : (x\y).Nonempty := card_pos.mp (by rw [hg.2.2];decide)
    simpa only [uniqueOut,dif_pos hnz] using mem_sdiff.mp hnz.choose_spec
  obtain ⟨tr,output,loc,h⟩:=realize game
  exact ⟨tr,output,loc,fun x hx y hy one=>h x y ⟨hx,hy,one⟩⟩

end PEqualNP.Outside.L_clb_754_aux
