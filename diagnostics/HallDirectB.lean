import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_clb_691.Direct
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






abbrev Perfect {m : ℕ} (R : Fin m → Fin m → Prop) := ∃ σ : Equiv.Perm (Fin m), ∀ i, R i (σ i)

theorem rectangle {R : Fin m → Fin m → Prop} (bad : ¬Perfect R) :
    ∃ S T : Finset (Fin m), S.card+T.card=m+1 ∧ ∀ i∈S, ∀ j∈T, ¬R i j := by
  classical
  let N := fun i => Finset.univ.filter (R i)
  have fail : ¬∀ S : Finset (Fin m), S.card ≤ (S.biUnion N).card := by
    intro h
    obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp h
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩
    exact bad ⟨σ,fun i => (Finset.mem_filter.mp (mem i)).2⟩
  push_neg at fail
  obtain ⟨S,hs⟩ := fail
  have cap : S.card ≤ m := by simpa using Finset.card_le_univ S
  have u : m+1-S.card ≤ (Finset.univ \ S.biUnion N).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨T,subset,ct⟩ := Finset.exists_subset_card_eq u
  refine ⟨S,T,by omega,?_⟩
  intro i si j tj e
  exact (Finset.mem_sdiff.mp (subset tj)).2
    (Finset.mem_biUnion.mpr ⟨i,si,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩)

theorem crosses {m : Nat} {S T : Finset (Fin m)} (hs : m < S.card + T.card)
    (σ : Equiv.Perm (Fin m)) : ∃ i ∈ S, σ i ∈ T := by
  classical
  by_contra! no
  have sub : S.map σ.toEmbedding ⊆ Finset.univ \ T := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,no i hi⟩
  have k := Finset.card_le_card sub
  rw [Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at k
  have t : T.card ≤ m := by simpa using Finset.card_le_univ T
  omega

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

theorem hallProtocol (m : Nat) (hm : 2≤m) :
    ∃ (d : Nat) (τ : Finset (Fin m × Fin m) → Finset (Fin m × Fin m) → Fin d → Bool)
      (o : (Fin d → Bool) → Fin m × Fin m),
      d ≤ 2*m + 2*Nat.clog 2 m ∧ Local τ ∧
      ∀ x y, (∃ σ : Equiv.Perm (Fin m), ∀ i, (i,σ i)∈x) →
      (¬∃ σ : Equiv.Perm (Fin m), ∀ i, (i,σ i)∈y) → o (τ x y)∈x ∧ o (τ x y)∉y := by
  classical
  letI : Inhabited (Fin m) := ⟨⟨0,by omega⟩⟩
  let Z := Fin m × Fin m
  let M := Finset (Fin m) × Finset (Fin m)
  let W := fun (x y : Finset Z) (e : Z) => e∈x ∧ e∉y
  let G := fun (x y : Finset Z) => Perfect (fun i j => (i,j)∈x) ∧ ¬Perfect (fun i j => (i,j)∈y)
  let ok := fun (y : Finset Z) (p : M) => m < p.1.card+p.2.card ∧ ∀ i∈p.1, ∀ j∈p.2, (i,j)∉y
  let send := fun y => if h : ∃ p, ok y p then h.choose else default
  let answer := fun (x : Finset Z) (p : M) =>
    if h : ∃ e : Z, e∈x ∧ e.1∈p.1 ∧ e.2∈p.2 then h.choose else default
  have works : ∀ x y, G x y → W x y (answer x (send y)) := by
    rintro x y ⟨⟨σ,good⟩,bad⟩
    obtain ⟨S,T,st,none⟩ := rectangle bad
    have hh : ∃ p, ok y p := ⟨⟨S,T⟩,by simpa [ok] using And.intro (show m < S.card+T.card by omega) none⟩
    have chosen : ok y (send y) := by simpa only [send,dif_pos hh] using hh.choose_spec
    obtain ⟨i,ii,ij⟩ := crosses chosen.1 σ
    have ex : ∃ e : Z, e∈x ∧ e.1∈(send y).1 ∧ e.2∈(send y).2 := ⟨(i,σ i),good i,ii,ij⟩
    have zz := ex.choose_spec
    change answer x (send y) ∈ x ∧ answer x (send y) ∉ y
    simp only [answer,dif_pos ex]
    exact ⟨zz.1,chosen.2 _ zz.2.1 _ zz.2.2⟩
  have cm : Fintype.card M ≤ 2^(2*m) := by simp [M,two_mul,pow_add]
  have cc : m ≤ 2^Nat.clog 2 m := Nat.le_pow_clog (by decide) _
  have cz : Fintype.card Z ≤ 2^(2*Nat.clog 2 m) := by
    simpa [Z,two_mul,pow_add] using Nat.mul_le_mul cc cc
  obtain ⟨τ,o,loc,done⟩ := relay (2*m) (2*Nat.clog 2 m) cm cz W G send answer works
  exact ⟨_,τ,o,by omega,loc,fun x y a b => done x y ⟨a,b⟩⟩
end PEqualNP.Outside.L_clb_691.Direct
