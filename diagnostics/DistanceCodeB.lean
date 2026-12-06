import PEqualNP.Defs
namespace PEqualNP.Outside.L_clb_691.Distance
universe u v
variable {X : Type u} {Z : Type v}

def Owned (f : X → X → Bool) :=
  (∀ x y y', f x y = f x y') ∨ (∀ x x' y, f x y = f x' y)

def Game (W : X → X → Z → Prop) : ℕ → (X → X → Prop) → Prop
  | 0, G => ∃ z, ∀ x y, G x y → W x y z
  | k+1, G => ∃ f, Owned f ∧ ∀ b, Game W k (fun x y => G x y ∧ f x y = b)

theorem weaken {W : X → X → Z → Prop} {k : ℕ} {G G' : X → X → Prop}
    (h : ∀ x y, G' x y → G x y) (p : Game W k G) : Game W k G' := by
  induction k generalizing G G' with
  | zero =>
    obtain ⟨z, hz⟩ := p
    exact ⟨z, fun x y h' => hz x y (h x y h')⟩
  | succ k ih =>
    obtain ⟨f, hf, p⟩ := p
    exact ⟨f, hf, fun b => ih (fun x y hx => ⟨h x y hx.1, hx.2⟩) (p b)⟩

theorem bitQuery {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (f : X → X → Bool) (hf : Owned f)
    (cont : ∀ b, Game W k (fun x y => G x y ∧ f x y = b)) :
    Game W (k+1) G := ⟨f, hf, cont⟩

theorem numQuery {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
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

theorem realize {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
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






theorem relay {X M Z : Type*} [Fintype M] [Fintype Z] [Inhabited M] [Inhabited Z]
    (a b : Nat) (cm : Fintype.card M ≤ 2^a) (cz : Fintype.card Z ≤ 2^b)
    (W : X → X → Z → Prop) (G : X → X → Prop) (send : X → M) (answer : X → M → Z)
    (works : ∀ x y, G x y → W x y (answer x (send y))) :
    ∃ (τ : X → X → Fin ((0+b)+a) → Bool) (o : (Fin ((0+b)+a) → Bool) → Z),
      Local τ ∧ ∀ x y, G x y → W x y (o (τ x y)) := by
  classical
  let e := Fintype.equivFin M
  let f := Fintype.equivFin Z
  apply realize
  apply numQuery a (fun _ y => (e (send y)).val) (Or.inr (by intros; rfl))
  · exact fun _ y _ => (e (send y)).isLt.trans_le cm
  intro r
  let c := if h : r<Fintype.card M then e.symm ⟨r,h⟩ else default
  apply numQuery b (fun x _ => (f (answer x c)).val) (Or.inl (by intros; rfl))
  · exact fun x _ _ => (f (answer x c)).isLt.trans_le cz
  intro j
  refine ⟨if h : j < Fintype.card Z then f.symm ⟨j,h⟩ else default,?_⟩
  rintro x y ⟨⟨h,hr⟩,hj⟩
  have rr : r < Fintype.card M := hr ▸ (e (send y)).isLt
  have cc : c = send y := by
    unfold c
    rw [dif_pos rr]
    exact e.injective (by simpa using (Fin.ext hr.symm : (⟨r,rr⟩ : Fin (Fintype.card M)) = e (send y)))
  have jj : j < Fintype.card Z := hj ▸ (f (answer x c)).isLt
  rw [dif_pos jj]
  have oo : f.symm ⟨j,jj⟩ = answer x c :=
    f.injective (by simpa using (Fin.ext hj.symm : (⟨j,jj⟩ : Fin (Fintype.card Z)) = f (answer x c)))
  rw [oo,cc]
  exact works x y h

section code
variable {A : Type*} [Fintype A] [DecidableEq A]
noncomputable def pad (k : Nat) (S : Finset A) (i : Fin k) : Option A :=
  if h : i.val < S.card then some ((Fintype.equivFin (↥S)).symm ⟨i.val, by simpa using h⟩).val else none

theorem readPad {k : Nat} {S : Finset A} (sk : S.card ≤ k) (z : A) :
    z ∈ S ↔ ∃ i : Fin k, pad k S i = some z := by
  classical
  constructor
  · intro hz
    let t : ↥S := ⟨z,hz⟩
    let j := Fintype.equivFin (↥S) t
    have jj : j.val < S.card := by simpa using j.isLt
    refine ⟨⟨j.val,jj.trans_le sk⟩,?_⟩
    simp only [pad,dif_pos jj]
    have h : (Fintype.equivFin (↥S)).symm j=t := Equiv.symm_apply_apply _ _
    exact congrArg (fun u : ↥S => some u.val) h
  · rintro ⟨i,h⟩
    by_cases hi : i.val<S.card
    · simp only [pad,dif_pos hi,Option.some.injEq] at h
      exact h ▸ ((Fintype.equivFin (↥S)).symm ⟨i.val, by simpa using hi⟩).property
    · simp [pad,hi] at h

def near (k : Nat) (x y : Finset A) : Prop := (x \ y).card ≤ k ∧ (y \ x).card ≤ k

theorem palette (k : Nat) :
    ∃ col : Finset A → Fin ((Fintype.card A + 1)^(2*k)+1),
      ∀ x y, near k x y → col x=col y → x=y := by
  classical
  let B := (Fintype.card A + 1)^(2*k)
  let N := fun x : Finset A => Finset.univ.filter (near k x)
  have deg (x : Finset A) : (N x).card ≤ B := by
    let enc := fun y : Finset A => (pad k (x \ y),pad k (y \ x))
    have inj : Set.InjOn enc (N x : Set (Finset A)) := by
      intro y hy z hz eq
      have p := (Finset.mem_filter.mp hy).2
      have q := (Finset.mem_filter.mp hz).2
      have h₁ : x \ y = x \ z := by
        ext v
        rw [readPad p.1,readPad q.1]
        exact Iff.of_eq (by rw [show pad k (x \ y) = pad k (x \ z) from congrArg Prod.fst eq])
      have h₂ : y \ x = z \ x := by
        ext v
        rw [readPad p.2,readPad q.2]
        exact Iff.of_eq (by rw [show pad k (y \ x) = pad k (z \ x) from congrArg Prod.snd eq])
      ext v
      by_cases vx : v∈x
      · have h := Finset.ext_iff.mp h₁ v
        simpa [vx] using not_congr h
      · have h := Finset.ext_iff.mp h₂ v
        simpa [vx] using h
    calc
      (N x).card = ((N x).image enc).card := (Finset.card_image_of_injOn inj).symm
      _ ≤ Fintype.card ((Fin k → Option A) × (Fin k → Option A)) := Finset.card_le_univ _
      _ = B := by simp [B,two_mul,pow_add,Nat.add_comm]
  have core (D : Finset (Finset A)) :
      ∃ c : Finset A → Fin (B+1), ∀ x∈D, ∀ y∈D, near k x y → c x=c y → x=y := by
    induction D using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp⟩
    | @insert s D hs ih =>
      obtain ⟨c,hc⟩ := ih
      let used := (N s).image c
      have uc : used.card ≤ B := Finset.card_image_le.trans (deg s)
      have ex : ∃ t : Fin (B+1), t∉used := by
        by_contra! h
        have su : Finset.univ ⊆ used := fun t _ => h t
        have u := Finset.card_le_card su
        simp only [Finset.card_univ,Fintype.card_fin] at u
        omega
      obtain ⟨t,ht⟩ := ex
      refine ⟨fun x => if x=s then t else c x,?_⟩
      intro x hx y hy hxy same
      by_cases xs : x=s
      · subst x
        by_cases ys : y=s
        · exact ys.symm
        · exfalso
          have mem : c y ∈ used := Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy⟩,rfl⟩
          have eq : t=c y := by simpa [ys] using same
          exact ht (eq.symm ▸ mem)
      · have xx := (Finset.mem_insert.mp hx).resolve_left xs
        by_cases ys : y=s
        · subst y
          exfalso
          have mem : c x ∈ used := Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy.2,hxy.1⟩,rfl⟩
          have eq : c x=t := by simpa [xs] using same
          exact ht (eq ▸ mem)
        · exact hc x xx y ((Finset.mem_insert.mp hy).resolve_left ys) hxy (by simpa [xs,ys] using same)
  obtain ⟨c,h⟩ := core Finset.univ
  exact ⟨c,fun x y => h x (Finset.mem_univ _) y (Finset.mem_univ _)⟩
end code
theorem nearCommon {A : Type*} [Fintype A] [DecidableEq A] {x y z : Finset A} {l g : Nat}
    (hx : x.card=l) (hy : y.card=l+g) (hz : z.card=l+g)
    (dxy : (x\y).card=1) (dxz : (x\z).card=1) : near (g+2) y z := by
  classical
  have one (Y Z : Finset A) (cy : Y.card=l+g) (dY : (x\Y).card=1) (dZ : (x\Z).card=1) :
      (Y\Z).card ≤ g+2 := by
    have sub : Y\Z ⊆ (Y\x) ∪ (x\Z) := by
      intro e he
      obtain ⟨ey,ez⟩ := Finset.mem_sdiff.mp he
      by_cases ex : e∈x
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ex,ez⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ey,ex⟩)
    have c := Finset.card_le_card sub
    have u := Finset.card_union_le (Y\x) (x\Z)
    have v := Finset.card_sdiff_add_card_inter Y x
    have w := Finset.card_sdiff_add_card_inter x Y
    rw [Finset.inter_comm Y x] at v
    omega
  exact ⟨one _ _ hy dxy dxz,one _ _ hz dxz dxy⟩

theorem distanceProtocol {A : Type*} [DecidableEq A] [Fintype A] [Inhabited A] (l g : Nat) :
    ∃ (d : Nat) (τ : Finset A → Finset A → Fin d → Bool) (o : (Fin d → Bool) → A),
      d ≤ Nat.clog 2 ((Fintype.card A+1)^(2*(g+2))+1) + Nat.clog 2 (Fintype.card A) ∧
      Local τ ∧ ∀ x y, x.card=l → y.card=l+g → (x\y).card=1 → o (τ x y)∈x ∧ o (τ x y)∉y := by
  classical
  let K := (Fintype.card A+1)^(2*(g+2))+1
  obtain ⟨c,hc⟩ := palette (A:=A) (g+2)
  let G := fun (x y : Finset A) => x.card=l ∧ y.card=l+g ∧ (x\y).card=1
  let W := fun (x y : Finset A) (z : A) => z∈x ∧ z∉y
  let pick := fun (x : Finset A) (k : Fin K) =>
    if h : ∃ Y, G x Y ∧ c Y = k then h.choose else ∅
  let answer := fun (x : Finset A) (k : Fin K) =>
    if h : ∃ a ∈ x, a ∉ pick x k then h.choose else default
  have works : ∀ x y, G x y → W x y (answer x (c y)) := by
    intro x y hg
    have ex : ∃ Y, G x Y ∧ c Y=c y := ⟨y,hg,rfl⟩
    obtain ⟨hY,ce⟩ := ex.choose_spec
    have ne := nearCommon hg.1 hY.2.1 hg.2.1 hY.2.2 hg.2.2
    have py : pick x (c y)=y := by
      simp only [pick,dif_pos ex]
      exact hc _ _ ne ce
    obtain ⟨a,eq⟩ := Finset.card_eq_one.mp hg.2.2
    have aa : a∈x\y := by rw [eq]; exact Finset.mem_singleton_self _
    have hit : ∃ a∈x, a ∉ pick x (c y) := by
      rw [py]
      exact ⟨a,Finset.mem_sdiff.mp aa⟩
    change answer x (c y) ∈ x ∧ answer x (c y) ∉ y
    simp only [answer,dif_pos hit]
    refine ⟨hit.choose_spec.1,fun hy => hit.choose_spec.2 ?_⟩
    exact (congrArg (fun Y : Finset A => hit.choose ∈ Y) py).mpr hy
  have cm : Fintype.card (Fin K) ≤ 2^Nat.clog 2 K := by simpa using (Nat.le_pow_clog (by decide : 1<2) K)
  have co : Fintype.card A ≤ 2^Nat.clog 2 (Fintype.card A) := Nat.le_pow_clog (by decide) _
  obtain ⟨τ,o,loc,ok⟩ := relay (Nat.clog 2 K) (Nat.clog 2 (Fintype.card A)) cm co W G c answer works
  exact ⟨_,τ,o,by dsimp [K]; omega,loc,fun x y hx hy hd => ok x y ⟨hx,hy,hd⟩⟩
end PEqualNP.Outside.L_clb_691.Distance
