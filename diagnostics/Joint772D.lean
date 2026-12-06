import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_772_aux

open Finset

def Band {n : Nat} (l g : Nat) (f : Finset (Fin n) → Prop) :=
  ∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l+g → f s → f s'

theorem dictator {n l g : Nat} {f : Finset (Fin n) → Prop} (mono : Band l g f)
    {x y : Finset (Fin n)} {i : Fin n} (hx : x.card=l) (hy : y.card=l+g)
    (fx : f x) (fy : ¬f y) (diff : x \ y={i})
    {z : Finset (Fin n)} (low : x∩y⊆z) (high : z⊆x∪y)
    (sz : l≤z.card) (tz : z.card≤l+g) : f z ↔ i∈z := by
  have outside {a : Fin n} (ax : a∈x) (ay : a∉y) : a=i := by
    have h : a∈x\y := mem_sdiff.mpr ⟨ax,ay⟩
    rwa [diff,mem_singleton] at h
  constructor
  · intro fz
    by_contra iz
    apply fy
    apply mono z y _ sz (le_of_eq hy) fz
    intro a az
    by_contra ay
    have ax := (mem_union.mp (high az)).resolve_right ay
    exact iz (outside ax ay ▸ az)
  · intro iz
    apply mono x z _ (le_of_eq hx.symm) tz fx
    intro a ax
    by_cases ay : a∈y
    · exact low (mem_inter.mpr ⟨ax,ay⟩)
    · exact outside ax ay ▸ iz

theorem swapAt {n l g : Nat} {f : Finset (Fin n) → Prop} (mono : Band l g f)
    {x y : Finset (Fin n)} {i j : Fin n} (hx : x.card=l) (hy : y.card=l+g)
    (fx : f x) (fy : ¬f y) (diff : x \ y={i}) (jmem : j∈y\x)
    (k : Nat) (hk : k≤g) :
    ∃ R : Finset (Fin n), i∉R ∧ j∉R ∧ (insert i R).card=l+k ∧
      (insert j R).card=l+k ∧ f (insert i R) ∧ ¬ f (insert j R) := by
  have ii : i∈ x \ y := by rw [diff]; simp
  obtain ⟨ix,iy⟩ := mem_sdiff.mp ii
  obtain ⟨jy,jx⟩ := mem_sdiff.mp jmem
  have c1 := card_sdiff_add_card_eq_card (inter_subset_left : x∩y⊆x)
  have c2 := card_sdiff_add_card_eq_card (inter_subset_right : x∩y⊆y)
  have e1 : x \ (x∩y)=x\y := by ext a; simp
  have e2 : y \ (x∩y)=y\x := by ext a; simp
  rw [e1,diff,card_singleton] at c1
  rw [e2] at c2
  have cb : k ≤ ((y\x).erase j).card := by rw [card_erase_of_mem jmem];omega
  obtain ⟨T,sub,st⟩ := exists_subset_card_eq cb
  let R := (x∩y) ∪ T
  have sm {a} (h : a∈T) := mem_erase.mp (sub h)
  have ds : Disjoint (x∩y) T := disjoint_left.mpr fun a h t =>
    (mem_sdiff.mp (sm t).2).2 (mem_inter.mp h).1
  have cr : R.card=(x∩y).card+k := by dsimp only [R]; rw [card_union_of_disjoint ds,st]
  have inot : i∉R := by
    intro e
    rcases mem_union.mp e with h|h
    · exact iy (mem_inter.mp h).2
    · exact iy (mem_sdiff.mp (sm h).2).1
  have jnot : j∉R := by
    intro e
    rcases mem_union.mp e with h|h
    · exact jx (mem_inter.mp h).1
    · exact (sm h).1 rfl
  have size (a) (ha : a∉R) : (insert a R).card=l+k := by rw [card_insert_of_notMem ha,cr];omega
  have ry : R⊆y := union_subset inter_subset_right (fun _ t => (mem_sdiff.mp (sm t).2).1)
  have xup : x⊆insert i R := by
    intro a ax
    by_cases ay : a∈y
    · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨ax,ay⟩))
    · have diffmem : a∈x\y := mem_sdiff.mpr ⟨ax,ay⟩
      rw [diff,mem_singleton] at diffmem
      exact mem_insert.mpr (Or.inl diffmem)
  have jdown : insert j R ⊆y := insert_subset jy ry
  have si := size i inot
  have sj := size j jnot
  exact ⟨R,inot,jnot,si,sj,mono _ _ xup (by omega) (by omega) fx,
    fun fz=>fy (mono _ _ jdown (by omega) (by omega) fz)⟩

end PEqualNP.Outside.L_clb_772_aux

namespace PEqualNP.Outside.L_clb_772_aux
open Finset

theorem differentLeaf {n D : Nat} (op sgn : Nat→Prop) (lit : Nat→Fin n)
    (val : Finset (Fin n)→Nat→Prop)
    (gates : ∀ S j, 1≤j → j<2^D →
      (val S j ↔ ((op j ∧ val S (2*j) ∧ val S (2*j+1)) ∨
        (¬op j ∧ (val S (2*j) ∨ val S (2*j+1))))))
    (leaves : ∀ S j, 2^D≤j → j<2^(D+1) → (val S j ↔ (lit j∈S ↔ sgn j)))
    (A B : Finset (Fin n)) (yes : val A 1) (no : ¬val B 1) :
    ∃ j, 2^D≤j ∧ j<2^(D+1) ∧
      ((sgn j ∧ lit j∈A ∧ lit j∉B) ∨ (¬sgn j ∧ lit j∈B ∧ lit j∉A)) := by
  classical
  let Outcome := ∃ j, 2^D≤j ∧ j<2^(D+1) ∧
      ((sgn j ∧ lit j∈A ∧ lit j∉B) ∨ (¬sgn j ∧ lit j∈B ∧ lit j∉A))
  have go : ∀ r u : Nat, 2^(D+1)-u=r → 1≤u → u<2^(D+1) → val A u → ¬val B u → Outcome := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro u eq pos bound ha hb
      by_cases leaf : 2^D≤u
      · refine ⟨u,leaf,bound,?_⟩
        rw [leaves A u leaf bound] at ha
        rw [leaves B u leaf bound] at hb
        tauto
      · have small : u<2^D := by omega
        have step : (val A (2*u) ∧ ¬ val B (2*u)) ∨ (val A (2*u+1) ∧ ¬ val B (2*u+1)) := by
          rw [gates A u pos small] at ha
          rw [gates B u pos small] at hb
          tauto
        have endEq : 2^(D+1)=2^D*2 := pow_succ _ _
        rcases step with h|h
        · exact ih _ (by omega) (2*u) rfl (by omega) (by omega) h.1 h.2
        · exact ih _ (by omega) (2*u+1) rfl (by omega) (by omega) h.1 h.2
  apply go _ 1 rfl (by omega) _ yes no
  rw [pow_succ]
  have : 0<(2:Nat)^D := by positivity
  omega

theorem signedSwap {n D : Nat} (op sgn : Nat→Prop) (lit : Nat→Fin n)
    (val : Finset (Fin n)→Nat→Prop)
    (gates : ∀ S j, 1≤j → j<2^D →
      (val S j ↔ ((op j ∧ val S (2*j) ∧ val S (2*j+1)) ∨
        (¬op j ∧ (val S (2*j) ∨ val S (2*j+1))))))
    (leaves : ∀ S j, 2^D≤j → j<2^(D+1) → (val S j ↔ (lit j∈S ↔ sgn j)))
    (R : Finset (Fin n)) (i j : Fin n)
    (yes : val (insert i R) 1) (no : ¬val (insert j R) 1) :
    (∃ b,2^D≤b ∧ b<2^(D+1) ∧ sgn b ∧ lit b=i) ∨
    (∃ b,2^D≤b ∧ b<2^(D+1) ∧ ¬sgn b ∧ lit b=j) := by
  obtain ⟨b,lo,hi,yes|no⟩ := differentLeaf op sgn lit val gates leaves _ _ yes no
  · left
    exact ⟨b,lo,hi,yes.1,(mem_insert.mp yes.2.1).resolve_right (fun h=>yes.2.2 (mem_insert_of_mem h))⟩
  · right
    exact ⟨b,lo,hi,no.1,(mem_insert.mp no.2.1).resolve_right (fun h=>no.2.2 (mem_insert_of_mem h))⟩
end PEqualNP.Outside.L_clb_772_aux

namespace PEqualNP.Outside.L_clb_772_aux
open Finset

def Pos {n : Nat} (D : Nat) (sgn : Nat→Nat→Prop) (lit : Nat→Nat→Fin n) (k : Nat) (i : Fin n) :=
  ∃ b, 2^D≤b ∧ b<2^(D+1) ∧ sgn k b ∧ lit k b=i

def NegLit {n : Nat} (D : Nat) (sgn : Nat→Nat→Prop) (lit : Nat→Nat→Fin n) (k : Nat) (i : Fin n) :=
  ∃ b, 2^D≤b ∧ b<2^(D+1) ∧ ¬sgn k b ∧ lit k b=i

noncomputable def neighbors {n : Nat} (D g : Nat) (sgn : Nat→Nat→Prop) (lit : Nat→Nat→Fin n)
    (i : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun j => i≠j ∧ ∀ k, k≤g → Pos D sgn lit k i ∨ NegLit D sgn lit k j)

def catalog {n : Nat} (g : Nat) (N : Fin n → Finset (Fin n)) :=
  (univ : Finset (Fin n)).biUnion fun i => ((N i).powersetCard (g+1)).image (insert i)

theorem memNeighbors {n l D g : Nat} (f : Finset (Fin n)→Prop) (op sgn : Nat→Nat→Prop)
    (lit : Nat→Nat→Fin n) (val : Nat→Finset (Fin n)→Nat→Prop)
    (hm : Band l g f) (hg : ∀ k S j,k≤g → 1≤j → j<2^D →
       (val k S j ↔ ((op k j ∧ val k S (2*j) ∧ val k S (2*j+1)) ∨
       (¬op k j ∧ (val k S (2*j) ∨ val k S (2*j+1))))))
    (hl : ∀ k S j,k≤g → 2^D≤j → j<2^(D+1) →
      (val k S j ↔ (lit k j∈S ↔ sgn k j)))
    (hf : ∀ k S,k≤g → S.card=l+k → (val k S 1 ↔ f S))
    {x y : Finset (Fin n)} {i j : Fin n} (hx : x.card=l) (hy : y.card=l+g)
    (fx : f x) (fy : ¬f y) (diff : x\y={i}) (jmem : j∈y\x) :
    j∈neighbors D g sgn lit i := by
  classical
  have hi : i∈x\y := by rw [diff];simp
  refine mem_filter.mpr ⟨mem_univ _, fun eq => (mem_sdiff.mp hi).2 (eq ▸ (mem_sdiff.mp jmem).1),?_⟩
  intro k hk
  obtain ⟨R,_,_,si,sj,fi,fj⟩ := swapAt hm hx hy fx fy diff jmem k hk
  exact signedSwap (op k) (sgn k) (lit k) (val k) (fun S t=>hg k S t hk)
    (fun S t=>hl k S t hk) R i j ((hf k _ hk si).2 fi) (fun h=>fj ((hf k _ hk sj).1 h))

theorem cover {n l g : Nat} (N : Fin n → Finset (Fin n)) (x y : Finset (Fin n))
    (hx : x.card=l) (hy : y.card=l+g) (one : (x\y).card=1)
    (h : ∀ i, x\y={i} → y\x ⊆ N i) :
    (x\y)∪(y\x)∈catalog g N := by
  classical
  obtain ⟨i,hi⟩ := card_eq_one.mp one
  have c1 := card_sdiff_add_card_eq_card (inter_subset_left : x∩y⊆x)
  have c2 := card_sdiff_add_card_eq_card (inter_subset_right : x∩y⊆y)
  have e1 : x \ (x∩y)=x\y := by ext a; simp
  have e2 : y \ (x∩y)=y\x := by ext a; simp
  rw [e1,one] at c1
  rw [e2] at c2
  apply mem_biUnion.mpr
  refine ⟨i,mem_univ _,mem_image.mpr ⟨y\x,mem_powersetCard.mpr ⟨h i hi,by omega⟩,?_⟩⟩
  rw [hi,singleton_union]

theorem countCatalog {n g : Nat} (N : Fin n → Finset (Fin n)) :
    (catalog g N).card ≤ ∑ i : Fin n,(N i).card.choose (g+1) := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i _
  exact (card_image_le).trans (le_of_eq (card_powersetCard ..))

theorem widthCatalog {n g r : Nat} (N : Fin n → Finset (Fin n)) (width : ∀ i,(N i).card≤r) :
    (catalog g N).card ≤ n*2^r := by
  refine (countCatalog N).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, 2^r := by
      apply sum_le_sum
      intro i _
      have a : (N i).card.choose (g+1) ≤ 2^(N i).card := by
        rw [←card_powersetCard,←card_powerset]
        exact card_le_card (fun x hx => mem_powerset.mpr (mem_powersetCard.mp hx).1)
      exact a.trans (Nat.pow_le_pow_right (by decide) (width i))
    _ = _ := by simp

end PEqualNP.Outside.L_clb_772_aux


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
    have read (a : Fin n) (ok : a∈recov (sig x+sig y) \ y) : a∈x ∧ a∉y := by
      rw [←xs,recovered _ mem,diff] at ok
      exact mem_sdiff.mp ok
    exact read _ ne.choose_spec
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

namespace PEqualNP.Outside.L_clb_772_aux.Hash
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

theorem coverProtocol {n : Nat} (hn : 1≤n) (H : Finset (Fin n)) :
    let b := Nat.log 2 n+1
    ∃ (τ : Finset (Fin n) → Finset (Fin n) → Fin (b+b+H.card) → Bool)
      (o : (Fin (b+b+H.card)→Bool)→Fin n), Local τ ∧ ∀ x y,
      (x\y).card=1 → (∀ i∈x\y,∀ j∈y\x,i∈H ∨ j∈H) → o (τ x y)∈x ∧ o (τ x y)∉y := by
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
  have game : Game W (b+b+H.card) G := by
    apply valueQuery H.card (by simp [U]) (fun x _=>key x) (Or.inl (by intros;rfl))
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
  obtain ⟨τ,o,loc,ok⟩ := realize game
  exact ⟨τ,o,loc,fun x y one h=>ok x y ⟨one,h⟩⟩

end PEqualNP.Outside.L_clb_772_aux.Hash

namespace PEqualNP.Outside.L_clb_772_aux
open Finset

theorem fewMasks {n g D : Nat} (hn : 1≤n) (hg : 1≤g) (r : Nat) (hr : 2*r≤D+2*(g+Nat.log 2 n))
    (E : Finset (Finset (Fin n))) (he : E.card≤n*2^r) :
    ∃ (d : Nat) (τ : Finset (Fin n)→Finset (Fin n)→Fin d→Bool) (o : (Fin d→Bool)→Fin n),
      d≤D+7*(g+Nat.log 2 n) ∧ Hash.Local τ ∧
      ∀ x y, Hash.mask x y∈E → (x\y).card=1 → o (τ x y)∈x ∧ o (τ x y)∉y := by
  let b := Nat.log 2 n+1
  let s := b+(r+b)+(r+b)+1
  have bn : n<2^b := Nat.lt_pow_succ_log_self (by decide) _
  have eh : E.card≤2^(r+b) := by
    rw [pow_add,Nat.mul_comm]
    exact he.trans (Nat.mul_le_mul_right _ bn.le)
  have volume : E.card*E.card*n < 2^s := calc
    _ ≤ 2^(r+b)*2^(r+b)*2^b := Nat.mul_le_mul (Nat.mul_le_mul eh eh) bn.le
    _ < (2^(r+b)*2^(r+b)*2^b)*2 := by
      have pos : 0<(2:Nat)^(r+b)*2^(r+b)*2^b := by positivity
      omega
    _ = 2^s := by
      dsimp only [s]
      rw [pow_succ (2:Nat) (b+(r+b)+(r+b)),pow_add (2:Nat) (b+(r+b)) (r+b),pow_add (2:Nat) b (r+b)]
      ring
  obtain ⟨τ,o,loc,ok⟩ := Hash.catalogProtocol hn E (show 0<s by dsimp [s];omega) volume bn.le
  exact ⟨b+s,τ,o,by dsimp [s,b];omega,loc,ok⟩

theorem widthProtocol {n l g D r : Nat} (f : Finset (Fin n)→Prop) (op sgn : Nat→Nat→Prop)
    (lit : Nat→Nat→Fin n) (val : Nat→Finset (Fin n)→Nat→Prop) (hn : 1≤n) (hgap : 1≤g)
    (hm : Band l g f) (hg : ∀ k S j,k≤g → 1≤j → j<2^D →
       (val k S j ↔ ((op k j ∧ val k S (2*j) ∧ val k S (2*j+1)) ∨
       (¬op k j ∧ (val k S (2*j) ∨ val k S (2*j+1))))))
    (hl : ∀ k S j,k≤g → 2^D≤j → j<2^(D+1) →
      (val k S j ↔ (lit k j∈S ↔ sgn k j)))
    (hf : ∀ k S,k≤g → S.card=l+k → (val k S 1 ↔ f S))
    (width : ∀ i,(neighbors D g sgn lit i).card≤r) (hr : 2*r≤D+2*(g+Nat.log 2 n)) :
    ∃ (d : Nat) (τ : Finset (Fin n)→Finset (Fin n)→Fin d→Bool) (o : (Fin d→Bool)→Fin n),
      d≤D+7*(g+Nat.log 2 n) ∧ Hash.Local τ ∧
      ∀ x y, x.card=l → y.card=l+g → f x → ¬f y → (x\y).card=1 → o (τ x y)∈x ∧ o (τ x y)∉y := by
  let N:=neighbors D g sgn lit
  obtain ⟨d,τ,o,bd,loc,good⟩ := fewMasks hn hgap r hr (catalog g N) (widthCatalog N width)
  refine ⟨d,τ,o,bd,loc,?_⟩
  intro x y hx hy fx fy one
  apply good _ _ _ one
  exact cover N x y hx hy one (fun i eq j hj => memNeighbors f op sgn lit val hm hg hl hf hx hy fx fy eq hj)

end PEqualNP.Outside.L_clb_772_aux

namespace PEqualNP.Outside.L_clb_772_aux
open Finset

def footprint {n : Nat} (D : Nat) (lit : Nat → Nat → Fin n) (k : Nat) :=
  (Ico (2^D) (2^(D+1))).image (lit k)

theorem feet {n : Nat} (D : Nat) (lit : Nat → Nat → Fin n) (k : Nat) :
    (footprint D lit k).card≤2^D := by
  apply card_image_le.trans
  rw [Nat.card_Ico,pow_succ]
  omega

theorem fromLevel {n l g D : Nat} (f : Finset (Fin n)→Prop) (op sgn : Nat→Nat→Prop)
    (lit : Nat→Nat→Fin n) (val : Nat→Finset (Fin n)→Nat→Prop) (hn : 1≤n)
    (hm : Band l g f) (hg : ∀ k S j,k≤g → 1≤j → j<2^D →
       (val k S j ↔ ((op k j ∧ val k S (2*j) ∧ val k S (2*j+1)) ∨
       (¬op k j ∧ (val k S (2*j) ∨ val k S (2*j+1))))))
    (hl : ∀ k S j,k≤g → 2^D≤j → j<2^(D+1) →
      (val k S j ↔ (lit k j∈S ↔ sgn k j)))
    (hf : ∀ k S,k≤g → S.card=l+k → (val k S 1 ↔ f S)) (k : Nat) (hk : k≤g) :
    ∃ (d : Nat) (τ : Finset (Fin n)→Finset (Fin n)→Fin d→Bool) (o : (Fin d→Bool)→Fin n),
      d=(footprint D lit k).card+2*(Nat.log 2 n+1) ∧ d≤2^D+2*(Nat.log 2 n+1) ∧ Hash.Local τ ∧
      ∀ x y, x.card=l → y.card=l+g → f x → ¬f y → (x\y).card=1 → o (τ x y)∈x ∧ o (τ x y)∉y := by
  classical
  let H:=footprint D lit k
  obtain ⟨τ,o,loc,ok⟩:=Hash.coverProtocol hn H
  refine ⟨_,τ,o,by dsimp [H];omega,by have h:=feet D lit k;dsimp [H];omega,loc,?_⟩
  intro x y hx hy fx fy one
  apply ok x y one
  intro i hi j hj
  obtain ⟨a,ha⟩:=card_eq_one.mp one
  rw [ha,mem_singleton] at hi
  subst i
  have jj := memNeighbors f op sgn lit val hm hg hl hf hx hy fx fy ha hj
  simp only [neighbors,mem_filter,mem_univ,true_and] at jj
  obtain pos|neg := jj.2 k hk
  · obtain ⟨v,lo,up,_,eq⟩ := pos
    exact Or.inl (mem_image.mpr ⟨v,mem_Ico.mpr ⟨lo,up⟩,eq⟩)
  · obtain ⟨v,lo,up,_,eq⟩ := neg
    exact Or.inr (mem_image.mpr ⟨v,mem_Ico.mpr ⟨lo,up⟩,eq⟩)

theorem universal {n l g : Nat} (hn : 1≤n) :
    ∃ (d : Nat) (τ : Finset (Fin n)→Finset (Fin n)→Fin d→Bool) (o : (Fin d→Bool)→Fin n),
      d≤(2*g+6)*(Nat.log 2 n+1)+1 ∧ Hash.Local τ ∧
      ∀ x y, x.card=l → y.card=l+g → (x\y).card=1 → o (τ x y)∈x ∧ o (τ x y)∉y := by
  let E := (univ : Finset (Fin n)).powersetCard (g+2)
  let b:=Nat.log 2 n+1
  let q:=b*(g+2)
  let s:=q+q+b+1
  have bn : n<2^b := Nat.lt_pow_succ_log_self (by decide) _
  have eh : E.card≤2^q := by
    dsimp only [E,q]
    rw [card_powersetCard,card_univ,Fintype.card_fin,pow_mul]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left bn.le _)
  have volume : E.card*E.card*n<2^s := calc
    _ ≤ 2^q*2^q*2^b := Nat.mul_le_mul (Nat.mul_le_mul eh eh) bn.le
    _ < (2^q*2^q*2^b)*2 := by
      have pos : 0<(2:Nat)^q*2^q*2^b := by positivity
      omega
    _ = 2^s := by
      dsimp only [s]
      rw [pow_succ (2:Nat) (q+q+b),pow_add (2:Nat) (q+q) b,pow_add (2:Nat) q q]
  obtain ⟨τ,o,loc,ok⟩:=Hash.catalogProtocol hn E (show 0<s by dsimp [s];omega) volume bn.le
  refine ⟨b+s,τ,o,by dsimp [s,q,b];nlinarith,loc,?_⟩
  intro x y hx hy one
  apply ok _ _ _ one
  have h1 := card_sdiff_add_card_inter x y
  have h2 := card_sdiff_add_card_inter y x
  rw [inter_comm y x] at h2
  have dis : Disjoint (x\y) (y\x) := disjoint_left.mpr fun _ h k=>(mem_sdiff.mp h).2 (mem_sdiff.mp k).1
  apply mem_powersetCard.mpr
  exact ⟨subset_univ _,by change ((x\y)∪(y\x)).card=g+2;rw [card_union_of_disjoint dis];omega⟩

end PEqualNP.Outside.L_clb_772_aux

namespace PEqualNP.Outside.L_clb_772_aux
theorem envelope {n l g D : Nat} (f : Finset (Fin n)→Prop) (op sgn : Nat→Nat→Prop)
    (lit : Nat→Nat→Fin n) (val : Nat→Finset (Fin n)→Nat→Prop) (hn : 1≤n)
    (hm : Band l g f) (hg : ∀ k S j,k≤g → 1≤j → j<2^D →
       (val k S j ↔ ((op k j ∧ val k S (2*j) ∧ val k S (2*j+1)) ∨
       (¬op k j ∧ (val k S (2*j) ∨ val k S (2*j+1))))))
    (hl : ∀ k S j,k≤g → 2^D≤j → j<2^(D+1) →
      (val k S j ↔ (lit k j∈S ↔ sgn k j)))
    (hf : ∀ k S,k≤g → S.card=l+k → (val k S 1 ↔ f S)) (k : Nat) (hk : k≤g) :
    ∃ (d : Nat) (τ : Finset (Fin n)→Finset (Fin n)→Fin d→Bool) (o : (Fin d→Bool)→Fin n),
      d≤min ((footprint D lit k).card+2*(Nat.log 2 n+1)) ((2*g+6)*(Nat.log 2 n+1)+1) ∧ Hash.Local τ ∧
      ∀ x y, x.card=l → y.card=l+g → f x → ¬f y → (x\y).card=1 → o (τ x y)∈x ∧ o (τ x y)∉y := by
  by_cases h : (footprint D lit k).card+2*(Nat.log 2 n+1) ≤ (2*g+6)*(Nat.log 2 n+1)+1
  · obtain ⟨d,τ,o,eq,_,loc,ok⟩:=fromLevel f op sgn lit val hn hm hg hl hf k hk
    exact ⟨d,τ,o,by rw [min_eq_left h,eq],loc,ok⟩
  · obtain ⟨d,τ,o,bd,loc,ok⟩:=universal (l:=l) (g:=g) hn
    exact ⟨d,τ,o,by rw [min_eq_right (by omega)];exact bd,loc,fun x y hx hy _ _ one=>ok x y hx hy one⟩
end PEqualNP.Outside.L_clb_772_aux
