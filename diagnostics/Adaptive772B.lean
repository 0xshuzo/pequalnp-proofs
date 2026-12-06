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



noncomputable def checksum {n : ℕ} (x : Finset (Fin n)) : ZMod (n+1) :=
  ∑ i ∈ x, (i.val : ZMod (n+1))

theorem checksum_recover {n : ℕ} (x y : Finset (Fin n)) (a : Fin n)
    (ha : x \ y = {a}) : checksum x - checksum (x ∩ y) = (a.val : ZMod (n+1)) := by
  classical
  have h : Disjoint (x \ y) (x ∩ y) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hj).2
  have hu : (x \ y) ∪ (x ∩ y) = x := by ext i; simp
  have he := Finset.sum_union h (f := fun i : Fin n => (i.val : ZMod (n+1)))
  rw [hu, ha] at he
  simp only [Finset.sum_singleton] at he
  unfold checksum
  exact sub_eq_iff_eq_add.mpr he

noncomputable def asFin {n : ℕ} (hn : 1 ≤ n) (z : ZMod (n+1)) : Fin n :=
  if h : z.val < n then ⟨z.val,h⟩ else ⟨0,by omega⟩

theorem asFin_cast {n : ℕ} (hn : 1 ≤ n) (a : Fin n) : asFin hn (a.val : ZMod (n+1)) = a := by
  have h : a.val < n+1 := by omega
  simp [asFin, ZMod.val_natCast_of_lt h, a.isLt]


end PEqualNP.Outside.L_clb_772_aux.Hash
namespace PEqualNP.Outside.L_clb_772_aux.Hash
open Finset

private theorem poolGame {n : Nat} (hn : 1≤n) (H : Finset (Fin n)) (h : Nat) (hh : H.card≤h) :
    let b:=Nat.log 2 n+1
    Game (fun (x y : Finset (Fin n)) (i : Fin n) => i∈x ∧ i∉y) (b+b+h)
      (fun x y => (x\y).card=1 ∧ ∀ i∈x\y,∀ j∈y\x,i∈H ∨ j∈H) := by
  classical
  let b := Nat.log 2 n+1
  letI : NeZero n := ⟨by omega⟩
  have bn : n<2^b := Nat.lt_pow_succ_log_self (by decide) _
  let U := {i : Fin n // i∈H}
  let key (x : Finset (Fin n)) (i : U) := decide (i.val∈x)
  let part (u : U→Bool) := H.filter (fun i=>∃ p : i∈H,u ⟨i,p⟩=true)
  have pk (x : Finset (Fin n)) : part (key x)=x∩H := by
    ext i
    by_cases hi : i∈H <;> simp [part,key,hi, and_comm]
  let ans (u : U→Bool) (s : ZMod (n+1)) (y : Finset (Fin n)) :=
    if h : (part u\y).Nonempty then h.choose
    else asFin hn (s-checksum ((y\H)∪part u))
  let G (x y : Finset (Fin n)) := (x\y).card=1 ∧ ∀ i∈x\y,∀ j∈y\x,i∈H ∨ j∈H
  let W (x y : Finset (Fin n)) (i : Fin n) := i∈x ∧ i∉y
  have valid (x y : Finset (Fin n)) (hG : G x y) : W x y (ans (key x) (checksum x) y) := by
    unfold ans
    split
    · rename_i h
      have read (a : Fin n) (e : a∈part (key x) \ y) : W x y a := by
        rw [pk] at e
        exact ⟨(mem_inter.mp (mem_sdiff.mp e).1).1,(mem_sdiff.mp e).2⟩
      exact read _ h.choose_spec
    · rename_i h
      obtain ⟨i,eq⟩ := card_eq_one.mp hG.1
      have inI : i∈x\y := by rw [eq];simp
      have notH : i∉H := by
        intro im
        apply h
        refine ⟨i,?_⟩
        rw [pk]
        exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_sdiff.mp inI).1,im⟩,(mem_sdiff.mp inI).2⟩
      have clean : (y\H)∪part (key x)=x∩y := by
        rw [pk]
        ext j
        by_cases jx : j∈x <;> by_cases jy : j∈y <;> by_cases jh : j∈H <;> simp [jx,jy,jh]
        all_goals first
          | exact h ⟨j,mem_sdiff.mpr ⟨(pk x).symm ▸ mem_inter.mpr ⟨jx,jh⟩,jy⟩⟩
          | exact jh ((hG.2 i inI j (mem_sdiff.mpr ⟨jy,jx⟩)).resolve_left notH)
      rw [clean,checksum_recover x y i eq,asFin_cast]
      exact mem_sdiff.mp inI
  have game : Game W (b+b+h) G := by
    apply valueQuery h (by simpa [U] using Nat.pow_le_pow_right (by decide : 0<2) hh) (fun x _=>key x) (Or.inl (by intros;rfl))
    intro u
    apply valueQuery b (by simpa using (show n+1≤2^b by omega)) (fun x _=>checksum x) (Or.inl (by intros;rfl))
    intro s
    rw [←Nat.zero_add b]
    apply valueQuery (k:=0) b (by simpa using bn.le) (fun _ y=>ans u s y) (Or.inr (by intros;rfl))
    intro i
    refine ⟨i,?_⟩
    rintro x y ⟨⟨⟨hg,hu⟩,hs⟩,hi⟩
    change key x=u at hu
    change checksum x=s at hs
    change ans u s y=i at hi
    rw [←hi,←hu,←hs]
    exact valid x y hg
  exact game
end PEqualNP.Outside.L_clb_772_aux.Hash
namespace PEqualNP.Outside.L_clb_772_aux.Hash
open Finset

theorem adaptiveCover {n a h : Nat} (hn : 1≤n) {A : Type} [Fintype A] [Inhabited A]
    (count : Fintype.card A≤2^a) (index : Finset (Fin n)→A) (pool : A→Finset (Fin n))
    (capacity : ∀ t,(pool t).card≤h) (G : Finset (Fin n)→Finset (Fin n)→Prop)
    (covered : ∀ x y,G x y → (x\y).card=1 ∧ ∀ i∈x\y,∀ j∈y\x,i∈pool (index x) ∨ j∈pool (index x)) :
    let b := Nat.log 2 n+1
    ∃ (τ : Finset (Fin n)→Finset (Fin n)→Fin (b+b+h+a)→Bool)
      (o : (Fin (b+b+h+a)→Bool)→Fin n),
      Local τ ∧ ∀ x y,G x y → o (τ x y)∈x ∧ o (τ x y)∉y := by
  classical
  let b:=Nat.log 2 n+1
  let W (x y : Finset (Fin n)) (i : Fin n) := i∈x ∧ i∉y
  have game : Game W (b+b+h+a) G := by
    apply valueQuery a count (fun x _=>index x) (Or.inl (by intros;rfl))
    intro t
    refine weaken ?_ (poolGame hn (pool t) h (capacity t))
    rintro x y ⟨xy,eq⟩
    change index x=t at eq
    simpa only [←eq] using covered _ _ xy
  exact realize game

end PEqualNP.Outside.L_clb_772_aux.Hash
