import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_754_aux.Anchor
open Finset
open scoped Classical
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

private theorem one_eq {n : ℕ} (hn : 0<n) {x y : Finset (Fin n)} (one:(x\y).card=1) :
    x\y={uniqueOut hn x y} := by
  classical
  obtain ⟨i,eq⟩:=card_eq_one.mp one
  have ne : (x\y).Nonempty := by rw [eq];exact singleton_nonempty _
  have hi : ne.choose=i := mem_singleton.mp (eq ▸ ne.choose_spec : ne.choose∈({i}:Finset (Fin n)))
  simpa only [uniqueOut,dif_pos ne,hi] using eq

private def subword {n} (H x : Finset (Fin n)) : ↥(H.powerset) :=
  ⟨x∩H,mem_powerset.mpr inter_subset_right⟩
private noncomputable def mark {n} (H x : Finset (Fin n)) :=
  ((Fintype.equivFin ↥(H.powerset)) (subword H x)).val
private theorem markLt {n} (H x : Finset (Fin n)) : mark H x < 2^H.card := by
  calc
    mark H x < Fintype.card ↥(H.powerset) := ((Fintype.equivFin ↥(H.powerset)) (subword H x)).isLt
    _ = 2^H.card := by rw [Fintype.card_coe,card_powerset]
private theorem equalMark {n} {H x z : Finset (Fin n)} (eq:mark H x=mark H z) : x∩H=z∩H :=
  congrArg Subtype.val ((Fintype.equivFin ↥(H.powerset)).injective (Fin.ext eq))

private theorem force {n} {x z y P Q : Finset (Fin n)} (hx:(x\y).card=1) (hz:(z\y).card=1)
    (hp:(P\y).card=1) (left : x\Q=z\Q) (extra:x∩(Q\P)=z∩(Q\P)) :
    x\y=z\y := by
  classical
  obtain ⟨i,hi⟩:=card_eq_one.mp hx
  obtain ⟨j,hj⟩:=card_eq_one.mp hz
  obtain ⟨k,hk⟩:=card_eq_one.mp hp
  by_contra ne
  have ij : i≠j := by rintro rfl;exact ne (hi.trans hj.symm)
  have outside {a} (hP:a∉P) : a∈x ↔ a∈z := by
    by_cases hQ:a∈Q
    · have he : a∈Q\P := mem_sdiff.mpr ⟨hQ,hP⟩
      simpa only [mem_inter,he,and_true] using (show a∈x∩(Q\P) ↔ a∈z∩(Q\P) by rw [extra])
    · simpa only [mem_sdiff,hQ,not_false_eq_true,and_true] using (show a∈x\Q ↔ a∈z\Q by rw [left])
  have ix : i∈x ∧ i∉y := mem_sdiff.mp (hi.symm ▸ mem_singleton_self i)
  have jz : j∈z ∧ j∉y := mem_sdiff.mp (hj.symm ▸ mem_singleton_self j)
  have iP : i∈P := by
    by_contra h
    have v := mem_sdiff.mpr ⟨(outside h).mp ix.1,ix.2⟩
    rw [hj] at v
    exact ij (mem_singleton.mp v)
  have jP : j∈P := by
    by_contra h
    have v := mem_sdiff.mpr ⟨(outside h).mpr jz.1,jz.2⟩
    rw [hi] at v
    exact ij (mem_singleton.mp v).symm
  have ik : i∈P\y := mem_sdiff.mpr ⟨iP,ix.2⟩
  have jk : j∈P\y := mem_sdiff.mpr ⟨jP,jz.2⟩
  rw [hk] at ik jk
  exact ij ((mem_singleton.mp ik).trans (mem_singleton.mp jk).symm)

theorem aligned {n a e : ℕ} (hn:0<n) (cap:n≤2^a) {J : Type*}
    (good : Finset (Fin n) → Finset (Fin n) → Prop) (L R : Finset (Fin n) → J)
    (P Q : J → Finset (Fin n))
    (agree : ∀x y,good x y → L x=R y)
    (actual : ∀x y,good x y → (x\y).card=1)
    (lc : ∀x y,good x y → (x\Q (L x)).card=1)
    (rc : ∀x y,good x y → (P (R y)\y).card=1)
    (width : ∀x y,good x y → (Q (L x)\P (L x)).card≤e) :
    ∃(tr : Finset (Fin n) → Finset (Fin n) → Fin (a+(a+e)) → Bool)
      (o : (Fin (a+(a+e)) → Bool) → Fin n), Local tr ∧
      ∀x y,good x y → o (tr x y)∈x ∧ o (tr x y)∉y := by
  classical
  letI : NeZero n := ⟨by omega⟩
  let code (x : Finset (Fin n)) : Fin n × Fin (2^e) :=
    (uniqueOut hn x (Q (L x)),⟨mark (Q (L x)\P (L x)) x % 2^e,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
  have fixed {x z y} (hx:good x y) (hz:good z y) (same:code x=code z) : uniqueOut hn x y=uniqueOut hn z y := by
    have t:L x=L z := (agree _ _ hx).trans (agree _ _ hz).symm
    have one := congrArg Prod.fst same
    change uniqueOut hn x (Q (L x))=uniqueOut hn z (Q (L z)) at one
    have first : x\Q (L x)=z\Q (L x) := by simpa only [t] using ((one_eq hn (lc _ _ hx)).trans ((congrArg singleton one).trans (one_eq hn (lc _ _ hz)).symm))
    have m1:mark (Q (L x)\P (L x)) x<2^e := (markLt _ _).trans_le (Nat.pow_le_pow_right (by decide) (width _ _ hx))
    have m2:mark (Q (L z)\P (L z)) z<2^e := (markLt _ _).trans_le (Nat.pow_le_pow_right (by decide) (width _ _ hz))
    have ord := congrArg (fun v : Fin n × Fin (2^e)=>v.2.val) same
    change mark _ x % 2^e = mark _ z % 2^e at ord
    rw [Nat.mod_eq_of_lt m1,Nat.mod_eq_of_lt m2,←t] at ord
    have rr : (P (L x)\y).card=1 := by simpa only [agree _ _ hx] using rc _ _ hx
    have out := force (actual _ _ hx) (actual _ _ hz) rr first (equalMark ord)
    exact singleton_injective ((one_eq hn (actual _ _ hx)).symm.trans (out.trans (one_eq hn (actual _ _ hz))))
  let ans (y) (v : Fin n×Fin (2^e)) : Fin n :=
    if h : ∃z,good z y ∧ code z=v then uniqueOut hn h.choose y else 0
  have decode {x y} (h:good x y) : ans y (code x)=uniqueOut hn x y := by
    have ex : ∃z,good z y ∧ code z=code x := ⟨x,h,rfl⟩
    simp only [ans,dif_pos ex]
    exact fixed ex.choose_spec.1 h ex.choose_spec.2
  let W (x y : Finset (Fin n)) (i : Fin n) := i∈x ∧ i∉y
  have cg : Fintype.card (Fin n×Fin (2^e)) ≤ 2^(a+e) := by
    simpa only [Fintype.card_prod,Fintype.card_fin,pow_add] using Nat.mul_le_mul_right (2^e) cap
  have game : Game W (a+(a+e)) good := by
    apply valueQuery _ cg (fun x _=>code x) (Or.inl (by intros;rfl))
    intro v
    rw [←Nat.zero_add a]
    apply valueQuery (k:=0) a (by simpa using cap) (fun _ y=>ans y v) (Or.inr (by intros;rfl))
    intro j
    refine ⟨j,?_⟩
    rintro x y ⟨⟨hg,hv⟩,hj⟩
    change code x=v at hv
    change ans y v=j at hj
    change j∈x ∧ j∉y
    rw [←hj,←hv,decode hg]
    exact mem_sdiff.mp ((one_eq hn (actual _ _ hg)).symm ▸ mem_singleton_self _)
  exact realize game
end PEqualNP.Outside.L_clb_754_aux.Anchor
