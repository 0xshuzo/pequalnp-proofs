import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_772_aux.Hash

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



private noncomputable def codePoly (F : Type*) [Field F] {v : ℕ} (C : Finset (Fin v)) : Polynomial F :=
  ∑ i ∈ C, Polynomial.X ^ i.val

private theorem code_inj (F : Type*) [Field F] {v : ℕ} : Function.Injective (codePoly F (v := v)) := by
  intro C D he
  have coeff (A : Finset (Fin v)) (i : Fin v) :
      (codePoly F A).coeff i.val = if i ∈ A then 1 else 0 := by
    simp only [codePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Fin.val_inj]
    simp
  ext i
  have h := congrArg (fun p : Polynomial F => p.coeff i.val) he
  change (codePoly F C).coeff _ = (codePoly F D).coeff _ at h
  rw [coeff, coeff] at h
  by_cases hc : i ∈ C <;> by_cases hd : i ∈ D <;> simp_all

private theorem code_degree (F : Type*) [Field F] {v : ℕ} (C : Finset (Fin v)) :
    (codePoly F C).natDegree ≤ v := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  simpa only [Polynomial.natDegree_X_pow] using i.isLt.le

private theorem goodHash (F : Type*) [Field F] [Fintype F] {v : ℕ} (s : Finset (Finset (Fin v)))
    (hs : s.card * s.card * v < Fintype.card F) :
    ∃ a : F, Set.InjOn (fun C : Finset (Fin v) => (codePoly F C).eval a) (↑s) := by
  classical
  let bad (p : Finset (Fin v) × Finset (Fin v)) :=
    (codePoly F p.1 - codePoly F p.2).roots.toFinset
  let allBad := (s ×ˢ s).biUnion bad
  have hb (p : Finset (Fin v) × Finset (Fin v)) : (bad p).card ≤ v := by
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      ((Polynomial.natDegree_sub_le _ _).trans (max_le (code_degree F _) (code_degree F _))))
  have hall : allBad.card ≤ s.card * s.card * v := calc
    _ ≤ ∑ p ∈ s ×ˢ s, (bad p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ s ×ˢ s, v := Finset.sum_le_sum (fun p _ => hb p)
    _ = _ := by simp
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := (Finset.univ : Finset F)) (by simpa using hall.trans_lt hs)
  refine ⟨a, ?_⟩
  intro C hC D hD he
  by_contra hne
  apply ha
  refine Finset.mem_biUnion.mpr ⟨(C,D), Finset.mem_product.mpr ⟨hC,hD⟩, ?_⟩
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots (sub_ne_zero.mpr ((code_inj F).ne hne))).mpr
  simpa only [Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero] using he

open Finset

def mask {n : Nat} (x y : Finset (Fin n)) := (x \ y) ∪ (y \ x)

private theorem xorCode {n : Nat} (F : Type) [Field F] [CharP F 2] (x y : Finset (Fin n)) :
    codePoly F x + codePoly F y = codePoly F (mask x y) := by
  classical
  have disx : Disjoint (x\y) (x∩y) := disjoint_left.mpr fun i h k => (mem_sdiff.mp h).2 (mem_inter.mp k).2
  have disy : Disjoint (y\x) (x∩y) := disjoint_left.mpr fun i h k => (mem_sdiff.mp h).2 (mem_inter.mp k).1
  have dis : Disjoint (x\y) (y\x) := disjoint_left.mpr fun i h k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1
  have xeq : (x\y)∪(x∩y)=x := by ext i; simp
  have yeq : (y\x)∪(x∩y)=y := by ext i; simp <;> tauto
  have add (A B : Finset (Fin n)) (h : Disjoint A B) :
      codePoly F (A∪B)=codePoly F A + codePoly F B := sum_union h
  have cx := add _ _ disx
  have cy := add _ _ disy
  rw [xeq] at cx
  rw [yeq] at cy
  rw [cx,cy,mask,add _ _ dis]
  have zz := CharP.cast_eq_zero (Polynomial F) 2
  linear_combination (codePoly F (x∩y))*zz

theorem catalogProtocol {n s b : Nat} (hn : 0<n) (E : Finset (Finset (Fin n)))
    (hs : 0<s) (size : E.card*E.card*n < 2^s) (bits : n≤2^b) :
    ∃ (τ : Finset (Fin n)→Finset (Fin n)→Fin (b+s)→Bool)
      (o : (Fin (b+s)→Bool)→Fin n), Local τ ∧
      ∀ x y, mask x y∈E → (x\y).card=1 → o (τ x y)∈x ∧ o (τ x y)∉y := by
  classical
  let F := GaloisField 2 s
  letI : Fintype F := Fintype.ofFinite F
  letI : NeZero n := ⟨by omega⟩
  have fc : Fintype.card F = 2^s := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 s (by omega)
  obtain ⟨a,uniq⟩ := goodHash F E (by simpa [fc] using size)
  let sig (x : Finset (Fin n)) := (codePoly F x).eval a
  have xs (x y : Finset (Fin n)) : sig (mask x y)=sig x+sig y := by
    simp only [sig,←xorCode,Polynomial.eval_add]
  let recov (r : F) := if h : ∃ T∈E,sig T=r then h.choose else ∅
  have recovered (T : Finset (Fin n)) (hT : T∈E) : recov (sig T)=T := by
    have ok : ∃ V∈E,sig V=sig T := ⟨T,hT,rfl⟩
    simp only [recov,dif_pos ok]
    exact uniq ok.choose_spec.1 hT ok.choose_spec.2
  let ans (r : F) (y : Finset (Fin n)) : Fin n :=
    if h : (recov (r+sig y) \ y).Nonempty then h.choose else 0
  have right (x y : Finset (Fin n)) (mem : mask x y∈E) (one : (x\y).card=1) :
      ans (sig x) y∈x ∧ ans (sig x) y∉y := by
    obtain ⟨i,hi⟩ := card_eq_one.mp one
    have diff : mask x y \ y=x\y := by ext u; simp [mask] <;> tauto
    have ne : (recov (sig x+sig y) \ y).Nonempty := by
      rw [←xs,recovered _ mem,diff,hi]
      exact singleton_nonempty _
    simp only [ans,dif_pos ne]
    have ok := ne.choose_spec
    rw [←xs,recovered _ mem,diff] at ok
    exact mem_sdiff.mp ok
  let W (x y : Finset (Fin n)) (i : Fin n) := i∈x ∧ i∉y
  let G (x y : Finset (Fin n)) := mask x y∈E ∧ (x\y).card=1
  have p : Game W (b+s) G := by
    apply valueQuery s (le_of_eq fc) (fun x _=>sig x) (Or.inl (by intros;rfl))
    intro r
    rw [←Nat.zero_add b]
    apply valueQuery (k:=0) b (by simpa using bits) (fun _ y=>ans r y) (Or.inr (by intros;rfl))
    intro i
    refine ⟨i,?_⟩
    rintro x y ⟨⟨hp,hr⟩,hi⟩
    change sig x=r at hr
    change ans r y=i at hi
    rw [←hi,←hr]
    exact right x y hp.1 hp.2
  obtain ⟨τ,o,loc,ok⟩ := realize p
  exact ⟨τ,o,loc,fun x y he one=>ok x y ⟨he,one⟩⟩

end PEqualNP.Outside.L_clb_772_aux.Hash
