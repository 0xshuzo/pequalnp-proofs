import PEqualNP.Defs

namespace CriticalSwaps
open Finset

abbrev Lit (n : ℕ) := Fin n × Bool
def on (x : Finset (Fin n)) (p : Lit n) : Prop := p.1 ∈ x ↔ p.2 = true
instance (x : Finset (Fin n)) (p : Lit n) : Decidable (on x p) := by unfold on; infer_instance
def sat (x : Finset (Fin n)) (C : Finset (Lit n)) : Prop := ∃ p ∈ C, on x p
def live (x : Finset (Fin n)) (C : Finset (Lit n)) := C.filter (on x)

theorem lost {x : Finset (Fin n)} {i j : Fin n} (ix : i∈x) (jx : j∉x)
    {C : Finset (Lit n)} (h : ¬sat (insert j (x.erase i)) C) :
    live x C ⊆ {(i,true),(j,false)} := by
  intro p hp
  obtain ⟨hc,hx⟩ := Finset.mem_filter.mp hp
  obtain ⟨p,b⟩ := p
  cases b with
  | true =>
    have px : p ∈ x := hx.mpr rfl
    by_cases e : p=i
    · simp [e]
    · have hmem : p ∈ insert j (x.erase i) := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e,px⟩)
      exact False.elim (h ⟨(p,true),hc,by simpa [on] using hmem⟩)
  | false =>
    have px : p ∉ x := fun hp => Bool.noConfusion (hx.mp hp)
    by_cases e : p=j
    · simp [e]
    · have hmem : p ∉ insert j (x.erase i) := by
        intro hh
        rcases Finset.mem_insert.mp hh with z|z
        · exact e z
        · exact px (Finset.mem_erase.mp z).2
      exact False.elim (h ⟨(p,false),hc,by simpa [on] using hmem⟩)

theorem obstruction (cl : Fin A → Fin B → Finset (Lit n)) (f : Finset (Fin n) → Prop)
    (mono : ∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l+g → f s → f s')
    (formula : ∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l+g → (f S ↔ ∃ a, ∀ b, sat S (cl a b)))
    (x y : Finset (Fin n)) (hx : x.card=l) (hy : y.card=l+g) (fy : ¬f y)
    {i : Fin n} (diff : x \ y = {i}) (a : Fin A) (K : Finset (Lit n))
    (hit : ∀ b, (live x (cl a b)).card ≤ 2 → ∃ p ∈ K, p ∈ live x (cl a b)) :
    (i,true) ∈ K ∨ ∀ j ∈ y \ x, (j,false) ∈ K := by
  classical
  have ii : i ∈ x \ y := by rw [diff]; exact Finset.mem_singleton_self _
  have ix := (Finset.mem_sdiff.mp ii).1
  by_cases hp : (i,true) ∈ K
  · exact Or.inl hp
  right; intro j hj
  have jx := (Finset.mem_sdiff.mp hj).2
  let z := insert j (x.erase i)
  have zc : z.card=l := by
    rw [show z = insert j (x.erase i) from rfl,Finset.card_insert_of_notMem (fun h => jx (Finset.mem_erase.mp h).2),
      Finset.card_erase_of_mem ix]
    have := Finset.card_pos.mpr ⟨i,ix⟩; omega
  have zy : z ⊆ y := by
    intro u hu
    rcases Finset.mem_insert.mp hu with e|e
    · exact e.symm ▸ (Finset.mem_sdiff.mp hj).1
    · obtain ⟨neq,ux⟩ := Finset.mem_erase.mp e
      by_contra uy
      have hh := Finset.mem_sdiff.mpr ⟨ux,uy⟩
      rw [diff,Finset.mem_singleton] at hh
      exact neq hh
  have bad : ¬∀ b, sat z (cl a b) := fun allb =>
    fy (mono z y zy zc.ge hy.le ((formula _ zc.ge (by omega)).mpr ⟨a,allb⟩))
  push_neg at bad
  obtain ⟨b,hb⟩ := bad
  have sub := lost ix jx hb
  have two : (live x (cl a b)).card ≤ 2 := (Finset.card_le_card sub).trans (by simp)
  obtain ⟨p,pk,pc⟩ := hit b two
  have hh := sub pc
  rcases Finset.mem_insert.mp hh with e|e
  · exact False.elim (hp (e ▸ pk))
  · exact (Finset.mem_singleton.mp e) ▸ pk
end CriticalSwaps

namespace PEqualNP.Outside.L_clb_737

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

private def checksum {n : ℕ} (x : Finset (Fin n)) : Fin (n+1) :=
  ∑ i ∈ x, i.castSucc

private theorem splitSum {n : ℕ} {x y : Finset (Fin n)} {a : Fin n}
    (h : x \ y = {a}) : checksum x = a.castSucc + checksum (x ∩ y) := by
  unfold checksum
  conv_lhs => rw [← Finset.sdiff_union_inter x y, Finset.sum_union (Finset.disjoint_sdiff_inter x y)]
  simp [h]

private def Fits {n : ℕ} (T : Finset (Fin n × Bool)) (x : Finset (Fin n)) :=
  ∀ p ∈ T, (p.1 ∈ x ↔ p.2 = true)


private theorem swapPoint {K : Finset (Fin n × Bool)} {x z y : Finset (Fin n)} {i j : Fin n}
    (fx : Fits K x) (fz : Fits K z) (hx : x \ y = {i}) (hz : z \ y = {j})
    (ax : (i,true)∈K ∨ ∀ t∈y\x, (t,false)∈K)
    (az : (j,true)∈K ∨ ∀ t∈y\z, (t,false)∈K) (hs : checksum x = checksum z) : i = j := by
  have xi : i∈x\y := hx ▸ Finset.mem_singleton_self i
  have zj : j∈z\y := hz ▸ Finset.mem_singleton_self j
  rcases ax with p|p
  · have ii : i∈z := (fz _ p).mpr rfl
    have he := Finset.mem_sdiff.mpr ⟨ii,(Finset.mem_sdiff.mp xi).2⟩
    simpa only [hz,Finset.mem_singleton] using he
  rcases az with q|q
  · have jj : j∈x := (fx _ q).mpr rfl
    have he := Finset.mem_sdiff.mpr ⟨jj,(Finset.mem_sdiff.mp zj).2⟩
    exact (show j=i by simpa only [hx,Finset.mem_singleton] using he).symm
  have e : x ∩ y = z ∩ y := by
    ext t
    constructor
    · rintro ht
      obtain ⟨tx,ty⟩ := Finset.mem_inter.mp ht
      apply Finset.mem_inter.mpr; refine ⟨?_,ty⟩
      by_contra tz
      exact Bool.noConfusion ((fx _ (q _ (Finset.mem_sdiff.mpr ⟨ty,tz⟩))).mp tx)
    · rintro ht
      obtain ⟨tz,ty⟩ := Finset.mem_inter.mp ht
      apply Finset.mem_inter.mpr; refine ⟨?_,ty⟩
      by_contra tx
      exact Bool.noConfusion ((fz _ (p _ (Finset.mem_sdiff.mpr ⟨ty,tx⟩))).mp tz)
  rw [splitSum hx,splitSum hz,e] at hs
  exact Fin.castSucc_injective _ (add_right_cancel hs)

theorem criticalProtocol (n l g A B M : ℕ) (f : Finset (Fin n) → Prop)
    (cl : Fin A → Fin B → Finset (Fin n × Bool)) (tm : Fin M → Finset (Fin n × Bool))
    (hn : 1≤n)
    (hm : ∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l+g → f s → f s')
    (hf : ∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l+g →
      (f S ↔ ∃ a, ∀ b, CriticalSwaps.sat S (cl a b)))
    (cover : ∀ x : Finset (Fin n), x.card=l → f x → ∃ i : Fin M,
      (∀ p ∈ tm i, CriticalSwaps.on x p) ∧ ∃ a : Fin A, ∀ b,
        (CriticalSwaps.live x (cl a b)).card ≤ 2 → ∃ p∈tm i, p∈CriticalSwaps.live x (cl a b)) :
  ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ Nat.clog 2 M + 1 + 2 * Nat.clog 2 (n + 1) ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ x y : Finset (Fin n), x.card = l → y.card = l + g → f x → ¬ f y → (x \ y).card = 1 →
      o (τ x y) ∈ x ∧ o (τ x y) ∉ y := by
  classical
  let G := fun (x y : Finset (Fin n)) =>
    x.card = l ∧ y.card = l+g ∧ f x ∧ ¬ f y ∧ (x \ y).card = 1
  let W := fun (x y : Finset (Fin n)) (a : Fin n) => a ∈ x ∧ a ∉ y
  let Have := fun (x : Finset (Fin n)) (i : Fin M) => Fits (tm i) x ∧ ∃ a : Fin A, ∀ b,
    (CriticalSwaps.live x (cl a b)).card ≤ 2 → ∃ p∈tm i, p∈CriticalSwaps.live x (cl a b)
  let term := fun x => if h : ∃ i, Have x i then h.choose.val else 0
  have termOK {x y} (h : G x y) : ∃ a : Fin M, term x = a.val ∧ Have x a := by
    have ex : ∃ a, Have x a := cover x h.1 h.2.2.1
    exact ⟨ex.choose,dite_eq_left ex,ex.choose_spec⟩
  let k := Nat.clog 2 (n+1)
  have bits := Nat.le_pow_clog (b := 2) (by decide) (n+1)
  have game : L_clb_737.Game W (0+k+k+Nat.clog 2 M) G := by
    apply L_clb_737.numQuery _ (fun x _ => term x) (Or.inl (by intros; rfl))
    · intro x y hg
      obtain ⟨a, he, _⟩ := termOK hg
      exact he ▸ a.isLt.trans_le (Nat.le_pow_clog (by decide) M)
    intro t
    apply L_clb_737.numQuery _ (fun x _ => (L_clb_737.checksum x).val) (Or.inl (by intros; rfl))
    · exact fun x _ _ => (L_clb_737.checksum x).isLt.trans_le bits
    intro s
    let C := fun (y : Finset (Fin n)) (a : Fin n) => ∃ x, G x y ∧ term x = t ∧
      (L_clb_737.checksum x).val = s ∧ x \ y = {a}
    let out := fun y => if h : ∃ a, C y a then h.choose else (⟨0, by omega⟩ : Fin n)
    apply L_clb_737.numQuery _ (fun _ y => (out y).val) (Or.inr (by intros; rfl))
    · exact fun _ y _ => (out y).isLt.trans_le ((Nat.le_succ n).trans bits)
    intro v
    refine ⟨if h : v < n then ⟨v, h⟩ else ⟨0, by omega⟩, ?_⟩
    rintro x y ⟨⟨⟨hg, ht⟩, hs⟩, hv⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hg.2.2.2.2
    have ex : ∃ a, C y a := ⟨a, x, hg, ht, hs, ha⟩
    have hc : C y (out y) := by simpa only [out, dite_eq_left ex] using ex.choose_spec
    obtain ⟨z, hzg, hzt, hzs, hz⟩ := hc
    obtain ⟨i, hi, hix⟩ := termOK hg
    obtain ⟨j, hj, hjz⟩ := termOK hzg
    have hij : i = j := Fin.ext (hi.symm.trans (ht.trans (hzt.symm.trans hj)))
    subst j
    obtain ⟨fx,ax,px⟩ := hix
    obtain ⟨fz,az,pz⟩ := hjz
    have wx := CriticalSwaps.obstruction cl f hm hf x y hg.1 hg.2.1 hg.2.2.2.1 ha ax (tm i) px
    have wz := CriticalSwaps.obstruction cl f hm hf z y hzg.1 hzg.2.1 hzg.2.2.2.1 hz az (tm i) pz
    have he := swapPoint fx fz ha hz wx wz (Fin.ext (hs.trans hzs.symm))
    have hval : v < n := hv ▸ (out y).isLt
    have he' : (⟨v, hval⟩ : Fin n) = a := (Fin.ext hv.symm).trans he.symm
    simp only [dite_eq_left hval, he']
    exact Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)
  obtain ⟨τ, o, ht, ho⟩ := L_clb_737.realize game
  exact ⟨_, τ, o, by dsimp [k]; omega, ht, fun x y h₁ h₂ h₃ h₄ h₅ =>
    ho x y ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

end PEqualNP.Outside.L_clb_737
