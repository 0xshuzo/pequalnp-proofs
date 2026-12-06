import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_705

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

private theorem pad {W : X → X → Z → Prop} {G : X → X → Prop} {d k : ℕ}
    (h : d ≤ k) (p : Game W d G) : Game W k G := by
  induction h with
  | refl => exact p
  | step _ ih =>
    exact ⟨fun _ _ => false, Or.inl (by intros; rfl),
      fun _ => weaken (fun _ _ hx => hx.1) ih⟩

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

private noncomputable def code {T : Type*} (s : Finset T) (t : T) : ℕ := by
  classical
  exact if h : t∈s then ((Fintype.equivFin (↥s)) ⟨t,h⟩).val else 0

private theorem code_lt {T : Type*} {s : Finset T} {t : T} (h : t∈s) : code s t<s.card := by
  classical
  unfold code
  rw [dif_pos h]
  simpa using ((Fintype.equivFin (↥s)) ⟨t,h⟩).isLt

private noncomputable def pick {T : Type*} (fallback : T) (s : Finset T) (q : ℕ) : T := by
  classical
  exact if h : q<Fintype.card (↥s) then ((Fintype.equivFin (↥s)).symm ⟨q,h⟩).val else fallback

private theorem pick_code {T : Type*} (fallback : T) {s : Finset T} {t : T} (h : t∈s) :
    pick fallback s (code s t)=t := by
  classical
  simp only [pick,code,dif_pos h,dif_pos (Fin.isLt _),Equiv.symm_apply_apply]

theorem rowProtocol {X Z : Type*} (x0 : X) (z0 : Z) (G : X → X → Prop) (W : X → X → Z → Prop)
    (rows : Finset X) (outs : X → Finset Z) (a b : ℕ)
    (rowCount : rows.card ≤ 2^a) (outCount : ∀ x∈rows,(outs x).card ≤ 2^b)
    (rowOk : ∀ x y,G x y → x∈rows)
    (answer : ∀ x y,G x y → ∃z∈outs x,W x y z) :
    ∃ (τ : X → X → Fin (a+b) → Bool) (o : (Fin (a+b) → Bool) → Z),
      Local τ ∧ ∀ x y,G x y → W x y (o (τ x y)) := by
  classical
  have plan : Game W (b+a) G := by
    apply numQuery a (fun x _ => code rows x) (Or.inl (by intros;rfl))
    · exact fun x y h => lt_of_lt_of_le (code_lt (rowOk x y h)) rowCount
    intro r
    let x' := pick x0 rows r
    let v (y : X) := if h : ∃ z∈outs x',W x' y z then Classical.choose h else z0
    have good {x y : X} (cond : G x y ∧ code rows x=r) :
        x'=x ∧ v y ∈ outs x' ∧ W x y (v y) := by
      have eq : x'=x := by simpa [x',← cond.2] using pick_code x0 (rowOk x y cond.1)
      have h : ∃ z∈outs x', W x' y z := by rw [eq]; exact answer x y cond.1
      have a := Classical.choose_spec h
      simp only [v,dif_pos h]
      exact ⟨eq,a.1,by simpa only [eq] using a.2⟩
    have rest : Game W (0+b) (fun x y => G x y ∧ code rows x=r) := by
      apply numQuery b (fun _ y => code (outs x') (v y)) (Or.inr (by intros;rfl))
      · intro x y h
        obtain ⟨eq,mem,_⟩ := good h
        have inc : x'∈rows := by rw [eq]; exact rowOk x y h.1
        exact lt_of_lt_of_le (code_lt mem) (outCount x' inc)
      · intro j
        refine ⟨pick z0 (outs x') j,?_⟩
        rintro x y ⟨h,hj⟩
        obtain ⟨_,mem,aw⟩ := good h
        change code (outs x') (v y)=j at hj
        rwa [←hj,pick_code z0 mem]
    simpa using rest
  exact realize (by simpa [Nat.add_comm] using plan : Game W (a+b) G)

theorem pairBudget {n l g D a b : ℕ} (hn : 1≤n) (hsize : n.choose l ≤ 2^a)
    (hl : l ≤ 2^b) (hd : a+b ≤ D) :
    ∃ (τ : Finset (Fin n) → Finset (Fin n) → Fin D → Bool) (o : (Fin D→Bool) → Fin n),
      Local τ ∧ ∀ x y : Finset (Fin n), x.card=l → y.card=l+g → (x\y).card=1 →
        o (τ x y)∈x ∧ o (τ x y)∉y := by
  classical
  let R := (Finset.univ : Finset (Fin n)).powersetCard l
  let G (x y : Finset (Fin n)) := x.card=l ∧ y.card=l+g ∧ (x\y).card=1
  let W (x y : Finset (Fin n)) (z : Fin n) := z∈x ∧ z∉y
  have size : R.card ≤ 2^a := by simpa [R,Finset.card_powersetCard] using hsize
  have inc (x y : Finset (Fin n)) (h : G x y) : x∈R := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h.1⟩
  have points (x : Finset (Fin n)) (h : x∈R) : x.card ≤ 2^b := by
    rw [(Finset.mem_powersetCard.mp h).2];exact hl
  have get (x y : Finset (Fin n)) (h : G x y) : ∃ z∈x,W x y z := by
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (x\y).card by rw [h.2.2];decide)
    have v := Finset.mem_sdiff.mp hz
    exact ⟨z,v.1,v⟩
  obtain ⟨τ,o,loc,win⟩ := rowProtocol (∅ : Finset (Fin n)) (⟨0,by omega⟩ : Fin n) G W R id
    (a+(D-(a+b))) b (le_trans size (Nat.pow_le_pow_right (by decide) (by omega))) points inc get
  have eq : a+(D-(a+b))+b=D := by omega
  rw [←eq]
  exact ⟨τ,o,loc,fun x y h j k => win x y ⟨h,j,k⟩⟩
end PEqualNP.Outside.L_clb_705
