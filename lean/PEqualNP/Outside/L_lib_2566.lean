import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2566

open Finset
open scoped Classical
noncomputable section

private abbrev Pair (n : Nat) := Equiv.Perm (Fin n) × Equiv.Perm (Fin n)

private abbrev isPiece {n : Nat} (w : Pair n) : Prop :=
  ∀ x y : Fin n, Relation.ReflTransGen
    (fun v z => w.1 v = z ∨ w.1 z = v ∨ w.2 v = z ∨ w.2 z = v) x y

private def symSet {n : Nat} (w : Pair n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun g : Equiv.Perm (Fin n) =>
    ∀ x, g (w.1 x) = w.1 (g x) ∧ g (w.2 x) = w.2 (g x))

private abbrev abelSet {n : Nat} (F : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ g ∈ F, ∀ h ∈ F, g * h = h * g

private def torsionCard {n : Nat} (F : Finset (Equiv.Perm (Fin n))) (p e : Nat) : Nat :=
  (F.filter (fun g => g ^ (p ^ e) = 1)).card

private lemma perm_apply_inv {α : Type*} (a : Equiv.Perm α) (x : α) : a (a⁻¹ x) = x :=
  Equiv.apply_symm_apply a x

private lemma perm_inv_apply {α : Type*} (a : Equiv.Perm α) (x : α) : a⁻¹ (a x) = x :=
  Equiv.symm_apply_apply a x

private lemma one_mem_symSet {n : Nat} (w : Pair n) : (1 : Equiv.Perm (Fin n)) ∈ symSet w := by
  simp [symSet]

private lemma mul_mem_symSet {n : Nat} {w : Pair n} {a b : Equiv.Perm (Fin n)}
    (ha : a ∈ symSet w) (hb : b ∈ symSet w) : a * b ∈ symSet w := by
  simp only [symSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
  intro x
  exact ⟨by simp [Equiv.Perm.mul_apply, (hb x).1, (ha _).1],
         by simp [Equiv.Perm.mul_apply, (hb x).2, (ha _).2]⟩

private lemma inv_mem_symSet {n : Nat} {w : Pair n} {a : Equiv.Perm (Fin n)}
    (ha : a ∈ symSet w) : a⁻¹ ∈ symSet w := by
  simp only [symSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  intro x
  constructor
  · apply a.injective; rw [perm_apply_inv, (ha (a⁻¹ x)).1, perm_apply_inv]
  · apply a.injective; rw [perm_apply_inv, (ha (a⁻¹ x)).2, perm_apply_inv]

private lemma sym_card_pos {n : Nat} (w : Pair n) : 0 < (symSet w).card :=
  Finset.card_pos.mpr ⟨1, one_mem_symSet w⟩

private lemma sym_free_of_piece {n : Nat} {w : Pair n} (hw : isPiece w)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ symSet w) {x0 : Fin n} (hfix : g x0 = x0) :
    g = 1 := by
  have hcomm := (Finset.mem_filter.mp hg).2
  refine Equiv.ext (fun y => ?_)
  change g y = y
  have hreach := hw x0 y
  induction hreach with
  | refl => exact hfix
  | tail _ hstep ih =>
    rcases hstep with h1 | h1 | h2 | h2
    · rw [← h1, (hcomm _).1, ih]
    · apply w.1.injective; rw [← (hcomm _).1, h1, ih]
    · rw [← h2, (hcomm _).2, ih]
    · apply w.2.injective; rw [← (hcomm _).2, h2, ih]

private def symSubgroup {n : Nat} (w : Pair n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := (symSet w : Set (Equiv.Perm (Fin n)))
  one_mem' := one_mem_symSet w
  mul_mem' ha hb := mul_mem_symSet ha hb
  inv_mem' ha := inv_mem_symSet ha

private instance symSubgroupFintype {n : Nat} (w : Pair n) : Fintype (symSubgroup w) :=
  Finset.Subtype.fintype (symSet w)

private lemma card_symSubgroup {n : Nat} (w : Pair n) :
    Fintype.card (symSubgroup w) = (symSet w).card := by
  change Fintype.card {g // g ∈ symSet w} = (symSet w).card
  exact Fintype.card_coe (symSet w)

private lemma realize_trivial {n : Nat} (hn : 3 ≤ n) :
    ∃ z : Pair n, isPiece z ∧ (symSet z).card = 1 ∧ (∃ g ∈ symSet z, orderOf g = (symSet z).card) := by
  have hn0 : 0 < n := by omega
  let i0 : Fin n := ⟨0, hn0⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let w1 : Equiv.Perm (Fin n) := Equiv.swap i0 i1
  let w2 : Equiv.Perm (Fin n) :=
    { toFun := fun x => ⟨(x.val + 1) % n, Nat.mod_lt _ hn0⟩
      invFun := fun x => ⟨(x.val + n - 1) % n, Nat.mod_lt _ hn0⟩
      left_inv := fun x => by
        apply Fin.ext; dsimp only
        have hx := x.isLt
        by_cases h : x.val + 1 < n
        · rw [Nat.mod_eq_of_lt h]
          have h1 : x.val + 1 + n - 1 = x.val + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        · have hx1 : x.val = n - 1 := by omega
          have h1 : x.val + 1 = n := by omega
          rw [h1, Nat.mod_self]
          have h2 : 0 + n - 1 = n - 1 := by omega
          rw [h2, Nat.mod_eq_of_lt (by omega), hx1]
      right_inv := fun x => by
        apply Fin.ext; dsimp only
        have hx := x.isLt
        by_cases h0 : x.val = 0
        · rw [h0]
          have h1 : (0 + n - 1) % n = n - 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have h2 : n - 1 + 1 = n := by omega
          rw [h2, Nat.mod_self]
        · have h1 : (x.val + n - 1) % n = x.val - 1 := by
            rw [show x.val + n - 1 = (x.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show x.val - 1 + 1 = x.val by omega, Nat.mod_eq_of_lt hx] }
  let z : Pair n := (w1, w2)
  have hw2_pow : ∀ k : Nat, (w2^[k]) i0 = ⟨k % n, Nat.mod_lt _ hn0⟩ := fun k => by
    induction k with
    | zero => apply Fin.ext; simp [i0]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      apply Fin.ext
      change (k % n + 1) % n = (k + 1) % n
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hpiece : isPiece z := by
    let R : Fin n → Fin n → Prop := fun v u => z.1 v = u ∨ z.1 u = v ∨ z.2 v = u ∨ z.2 u = v
    have hreach : ∀ k : Nat, Relation.ReflTransGen R i0 ((w2^[k]) i0) := fun k => by
      induction k with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.tail (Or.inr (Or.inr (Or.inl rfl)))
    have hfrom0 : ∀ y : Fin n, Relation.ReflTransGen R i0 y := fun y => by
      have h1 := hreach y.val
      rw [hw2_pow, show (⟨y.val % n, Nat.mod_lt _ hn0⟩ : Fin n) = y from Fin.ext (Nat.mod_eq_of_lt y.isLt)] at h1
      exact h1
    have hsym : ∀ x y : Fin n, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := fun x y h => by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hstep ih =>
        have hstep' : R c b := by
          rcases hstep with h1 | h1 | h2 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inr h2))
          · exact Or.inr (Or.inr (Or.inl h2))
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep') ih
    intro x y
    exact Relation.ReflTransGen.trans (hsym i0 x (hfrom0 x)) (hfrom0 y)
  have hsym_eq : symSet z = {1} := by
    ext g
    simp only [Finset.mem_singleton]
    constructor
    · intro hg
      have hcomm := (Finset.mem_filter.mp hg).2
      have hpow : ∀ k : Nat, g ((w2^[k]) i0) = (w2^[k]) (g i0) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', (hcomm _).2, ih]
      have hg_shift : ∀ x : Fin n, (g x).val = ((g i0).val + x.val) % n := by
        intro x
        have h1 := hpow x.val
        rw [hw2_pow, show (⟨x.val % n, Nat.mod_lt _ hn0⟩ : Fin n) = x from Fin.ext (Nat.mod_eq_of_lt x.isLt)] at h1
        have hw2_any : ∀ (k : Nat) (u : Fin n), ((w2^[k]) u).val = (u.val + k) % n := fun k u => by
          induction k with
          | zero => simp [Nat.mod_eq_of_lt u.isLt]
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            change (((w2^[k]) u).val + 1) % n = (u.val + (k + 1)) % n
            rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [h1, hw2_any]
      set c := (g i0).val
      have hc_lt : c < n := (g i0).isLt
      have hc0 : c = 0 := by
        by_contra hc_ne
        have hsw0 : w1 (g i0) = g i1 := by
          have := (hcomm i0).1
          simpa [z, w1] using this.symm
        have hgi1 : (g i1).val = (c + 1) % n := by simpa [i1] using hg_shift i1
        have hgi0_ne_i0 : g i0 ≠ i0 := fun h => hc_ne (congrArg Fin.val h)
        by_cases hgi0_i1 : g i0 = i1
        · have hc1 : c = 1 := congrArg Fin.val hgi0_i1
          have hL : w1 (g i0) = i0 := by rw [hgi0_i1]; simp [w1]
          have hR : (g i1).val = 2 := by rw [hgi1, hc1, Nat.mod_eq_of_lt (by omega)]
          have h02 := congrArg Fin.val (hL.symm.trans hsw0)
          simp only [i0, hR] at h02
          omega
        · have hL : w1 (g i0) = g i0 := Equiv.swap_apply_of_ne_of_ne hgi0_ne_i0 hgi0_i1
          have hgi_eq : g i0 = g i1 := hL.symm.trans hsw0
          have hi01 : i0 = i1 := g.injective hgi_eq
          have := congrArg Fin.val hi01
          simp [i0, i1] at this
      have hfix0 : g i0 = i0 := Fin.ext hc0
      exact sym_free_of_piece hpiece hg hfix0
    · rintro rfl; exact one_mem_symSet z
  refine ⟨z, hpiece, by rw [hsym_eq, Finset.card_singleton], 1, one_mem_symSet z, ?_⟩
  rw [hsym_eq, Finset.card_singleton, orderOf_one]

private lemma realize_prod_zmod {n a b : Nat} (ha : 2 ≤ a) (hb : 1 ≤ b) (hdvd : a * b ∣ n)
    (hn : 0 < n) :
    ∃ w : Pair n, isPiece w ∧ abelSet (symSet w) ∧
      Nonempty (symSubgroup w ≃* Multiplicative (ZMod a × ZMod b)) := by
  haveI : NeZero a := ⟨by omega⟩
  haveI : NeZero b := ⟨by omega⟩
  let q := n / (a * b)
  have hqmul : q * (a * b) = n := Nat.div_mul_cancel hdvd
  have hqpos : 0 < q :=
    Nat.pos_of_ne_zero (fun hq0 => by rw [hq0, Nat.zero_mul] at hqmul; omega)
  let T := Fin q × (ZMod a × ZMod b)
  have hcardT : Fintype.card T = Fintype.card (Fin n) := by
    simp only [T, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    exact hqmul
  let e : T ≃ Fin n := Fintype.equivOfCardEq hcardT
  let w1' : Equiv.Perm T :=
    { toFun := fun p => if p.1.val = 0 then (p.1, (p.2.1 + 1, p.2.2)) else p
      invFun := fun p => if p.1.val = 0 then (p.1, (p.2.1 - 1, p.2.2)) else p
      left_inv := fun ⟨r, x, y⟩ => by by_cases h : r.val = 0 <;> simp [h]
      right_inv := fun ⟨r, x, y⟩ => by by_cases h : r.val = 0 <;> simp [h] }
  let w2' : Equiv.Perm T :=
    { toFun := fun p =>
        if h : p.1.val + 1 < q then (⟨p.1.val + 1, h⟩, p.2)
        else (⟨0, hqpos⟩, (p.2.1, p.2.2 + 1))
      invFun := fun p =>
        if h : 0 < p.1.val then (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2)
        else (⟨q - 1, by omega⟩, (p.2.1, p.2.2 - 1))
      left_inv := fun ⟨r, x, y⟩ => by
        dsimp only
        by_cases h : r.val + 1 < q
        · simp only [h, ↓reduceDIte]
          have hpos : 0 < r.val + 1 := by omega
          simp only [hpos, ↓reduceDIte]
          exact Prod.ext (Fin.ext (by simp)) rfl
        · simp only [h, ↓reduceDIte]
          have h0 : ¬ (0 < (⟨0, hqpos⟩ : Fin q).val) := by simp
          simp only [h0, ↓reduceDIte]
          have hr : r.val = q - 1 := by have := r.isLt; omega
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext rfl (by simp))
      right_inv := fun ⟨r, x, y⟩ => by
        dsimp only
        by_cases h : 0 < r.val
        · simp only [h, ↓reduceDIte]
          have hlt : (⟨r.val - 1, by have := r.isLt; omega⟩ : Fin q).val + 1 < q := by dsimp; have := r.isLt; omega
          simp only [hlt, ↓reduceDIte]
          exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
        · simp only [h, ↓reduceDIte]
          have hge : ¬ ((⟨q - 1, by omega⟩ : Fin q).val + 1 < q) := by dsimp; omega
          simp only [hge, ↓reduceDIte]
          have hr : r.val = 0 := by omega
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext rfl (by simp)) }
  let w : Pair n := (e.symm.trans (w1'.trans e), e.symm.trans (w2'.trans e))
  have hpiece' : ∀ p1 p2 : T, Relation.ReflTransGen
      (fun u v => w1' u = v ∨ w1' v = u ∨ w2' u = v ∨ w2' v = u) p1 p2 := by
    let R : T → T → Prop := fun u v => w1' u = v ∨ w1' v = u ∨ w2' u = v ∨ w2' v = u
    let o0 : T := (⟨0, hqpos⟩, (0, 0))
    have hsym : ∀ u v : T, Relation.ReflTransGen R u v → Relation.ReflTransGen R v u := fun u v h => by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hstep ih =>
        have hs : R c b := by
          rcases hstep with h1 | h1 | h2 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inr h2))
          · exact Or.inr (Or.inr (Or.inl h2))
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hs) ih
    have hstep1 : ∀ (i : Nat) (x : ZMod a) (y : ZMod b),
        Relation.ReflTransGen R (⟨0, hqpos⟩, (x, y)) (⟨0, hqpos⟩, (x + (i : ZMod a), y)) := fun i x y => by
      induction i with
      | zero => simp; exact Relation.ReflTransGen.refl
      | succ i ih =>
        have hs : R (⟨0, hqpos⟩, (x + (i : ZMod a), y)) (⟨0, hqpos⟩, (x + (i : ZMod a) + 1, y)) :=
          Or.inl (by simp [w1'])
        have hadd : x + ((i + 1 : Nat) : ZMod a) = x + (i : ZMod a) + 1 := by push_cast; ring
        rw [hadd]; exact ih.tail hs
    have hstep2r : ∀ (s : Nat) (hs : s < q) (x : ZMod a) (y : ZMod b),
        Relation.ReflTransGen R (⟨0, hqpos⟩, (x, y)) (⟨s, hs⟩, (x, y)) := fun s hs x y => by
      induction s with
      | zero => exact Relation.ReflTransGen.refl
      | succ s ih =>
        have hst : R (⟨s, by omega⟩, (x, y)) (⟨s + 1, hs⟩, (x, y)) :=
          Or.inr (Or.inr (Or.inl (by dsimp [w2']; rw [dif_pos hs])))
        exact (ih (by omega)).tail hst
    have hstep2y1 : ∀ (x : ZMod a) (y : ZMod b),
        Relation.ReflTransGen R (⟨0, hqpos⟩, (x, y)) (⟨0, hqpos⟩, (x, y + 1)) := fun x y => by
      have h1 := hstep2r (q - 1) (by omega) x y
      have h2 : R (⟨q - 1, by omega⟩, (x, y)) (⟨0, hqpos⟩, (x, y + 1)) :=
        Or.inr (Or.inr (Or.inl (by dsimp [w2']; rw [dif_neg (by omega)])))
      exact h1.tail h2
    have hstep2y : ∀ (j : Nat) (x : ZMod a) (y : ZMod b),
        Relation.ReflTransGen R (⟨0, hqpos⟩, (x, y)) (⟨0, hqpos⟩, (x, y + (j : ZMod b))) := fun j x y => by
      induction j with
      | zero => simp; exact Relation.ReflTransGen.refl
      | succ j ih =>
        have hadd : y + ((j + 1 : Nat) : ZMod b) = y + (j : ZMod b) + 1 := by push_cast; ring
        rw [hadd]; exact Relation.ReflTransGen.trans ih (hstep2y1 x (y + (j : ZMod b)))
    have hfrom0 : ∀ p : T, Relation.ReflTransGen R o0 p := fun ⟨r, x, y⟩ => by
      have h1 := hstep1 x.val 0 0
      rw [zero_add, ZMod.natCast_zmod_val] at h1
      have h2 := hstep2y y.val x 0
      rw [zero_add, ZMod.natCast_zmod_val] at h2
      have h3 := hstep2r r.val r.isLt x y
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.trans h1 h2) h3
    intro p1 p2
    exact Relation.ReflTransGen.trans (hsym o0 p1 (hfrom0 p1)) (hfrom0 p2)
  have hpiece : isPiece w := by
    intro x y
    have h := hpiece' (e.symm x) (e.symm y)
    have hmap : ∀ u v : T, Relation.ReflTransGen
        (fun a b => w1' a = b ∨ w1' b = a ∨ w2' a = b ∨ w2' b = a) u v →
        Relation.ReflTransGen
        (fun a b => w.1 a = b ∨ w.1 b = a ∨ w.2 a = b ∨ w.2 b = a) (e u) (e v) := by
      intro u v hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        refine ih.tail ?_
        rcases hstep with h1 | h1 | h2 | h2
        · exact Or.inl (by simp [w, h1])
        · exact Or.inr (Or.inl (by simp [w, h1]))
        · exact Or.inr (Or.inr (Or.inl (by simp [w, h2])))
        · exact Or.inr (Or.inr (Or.inr (by simp [w, h2])))
    simpa using hmap (e.symm x) (e.symm y) h
  let α : (ZMod a × ZMod b) → Equiv.Perm T := fun c =>
    { toFun := fun p => (p.1, p.2 + c)
      invFun := fun p => (p.1, p.2 - c)
      left_inv := fun ⟨r, z⟩ => by simp
      right_inv := fun ⟨r, z⟩ => by simp }
  let β : Multiplicative (ZMod a × ZMod b) → Equiv.Perm (Fin n) := fun c =>
    e.symm.trans ((α (Multiplicative.toAdd c)).trans e)
  have hβ_mem : ∀ c : Multiplicative (ZMod a × ZMod b), β c ∈ symSet w := by
    intro c
    simp only [symSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro x
    set p := e.symm x
    have hx : x = e p := (e.apply_symm_apply x).symm
    rw [hx]
    constructor
    · simp only [β, w, Equiv.trans_apply, Equiv.symm_apply_apply]
      congr 1; dsimp only [α, w1']
      by_cases h0 : p.1.val = 0 <;> simp [h0, Prod.add_def, add_right_comm]
    · simp only [β, w, Equiv.trans_apply, Equiv.symm_apply_apply]
      congr 1; dsimp only [α, w2']
      by_cases hlt : p.1.val + 1 < q <;> simp [hlt, Prod.add_def, add_right_comm]
  have hβ_mul : ∀ c1 c2, β (c1 * c2) = β c1 * β c2 := fun c1 c2 => by
    refine Equiv.ext (fun x => ?_)
    simp only [β, α, Equiv.Perm.mul_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_fn_mk, toAdd_mul]
    congr 1; exact Prod.ext rfl (by abel)
  have hβ_inj : Function.Injective β := fun c1 c2 hEq => by
    have h1 := Equiv.congr_fun hEq (e (⟨0, hqpos⟩, (0, 0)))
    simp only [β, Equiv.trans_apply, Equiv.symm_apply_apply] at h1
    have h2 := congrArg Prod.snd (e.injective h1)
    simp only [α, Equiv.coe_fn_mk] at h2
    change 0 + Multiplicative.toAdd c1 = 0 + Multiplicative.toAdd c2 at h2
    rw [zero_add, zero_add] at h2
    exact Multiplicative.toAdd.injective h2
  have hβ_surj : ∀ g ∈ symSet w, ∃ c : Multiplicative (ZMod a × ZMod b), β c = g := by
    intro g hg
    let g' : Equiv.Perm T := e.trans (g.trans e.symm)
    have hg'_w1 : ∀ p : T, g' (w1' p) = w1' (g' p) := fun p => by
      have hc := ((Finset.mem_filter.mp hg).2 (e p)).1
      apply e.injective
      simpa [g', w] using hc
    have hone_ne : (1 : ZMod a) ≠ 0 := by
      haveI : Fact (1 < a) := ⟨by omega⟩
      exact one_ne_zero
    have hw1_ne : w1' (⟨0, hqpos⟩, (0, 0)) ≠ (⟨0, hqpos⟩, (0, 0)) := by
      intro heq
      have h1 := congrArg (fun p : T => p.2.1) heq
      simp only [w1', Equiv.coe_fn_mk, ↓reduceIte, zero_add] at h1
      exact hone_ne h1
    have hg0_ne : w1' (g' (⟨0, hqpos⟩, (0, 0))) ≠ g' (⟨0, hqpos⟩, (0, 0)) := by
      rw [← hg'_w1]
      exact fun h => hw1_ne (g'.injective h)
    have hg0_fst : (g' (⟨0, hqpos⟩, (0, 0))).1.val = 0 := by
      by_contra hne0
      apply hg0_ne
      simp [w1', hne0]
    let c0 : ZMod a × ZMod b := (g' (⟨0, hqpos⟩, (0, 0))).2
    let c : Multiplicative (ZMod a × ZMod b) := Multiplicative.ofAdd c0
    refine ⟨c, ?_⟩
    have hfix : ((β c)⁻¹ * g) (e (⟨0, hqpos⟩, (0, 0))) = e (⟨0, hqpos⟩, (0, 0)) := by
      rw [Equiv.Perm.mul_apply]
      apply (β c).injective
      rw [perm_apply_inv]
      have h1 : g (e (⟨0, hqpos⟩, (0, 0))) = e (g' (⟨0, hqpos⟩, (0, 0))) := by simp [g']
      rw [h1]
      simp only [β, Equiv.trans_apply, Equiv.symm_apply_apply]
      congr 1
      apply Prod.ext
      · exact Fin.ext hg0_fst
      · simp [α, c, c0]
    have hmem : (β c)⁻¹ * g ∈ symSet w := mul_mem_symSet (inv_mem_symSet (hβ_mem c)) hg
    have h1 : (β c)⁻¹ * g = 1 := sym_free_of_piece hpiece hmem hfix
    have h2 := congrArg (β c * ·) h1
    simpa [← mul_assoc] using h2.symm
  let toSub : Multiplicative (ZMod a × ZMod b) →* symSubgroup w :=
    { toFun := fun c => ⟨β c, hβ_mem c⟩
      map_one' := Subtype.ext (by
        have h := hβ_mul 1 1; rw [mul_one] at h
        exact mul_left_cancel (a := β 1) (by change β 1 * β 1 = β 1 * 1; rw [mul_one]; exact h.symm))
      map_mul' := fun c1 c2 => Subtype.ext (hβ_mul c1 c2) }
  have hbij : Function.Bijective toSub :=
    ⟨fun c1 c2 h => hβ_inj (congrArg Subtype.val h),
     fun g => let ⟨c, hc⟩ := hβ_surj g.1 g.2; ⟨c, Subtype.ext hc⟩⟩
  let iso : symSubgroup w ≃* Multiplicative (ZMod a × ZMod b) := (MulEquiv.ofBijective toSub hbij).symm
  have habel : abelSet (symSet w) := fun g1 hg1 g2 hg2 => by
    obtain ⟨c1, rfl⟩ := hβ_surj g1 hg1
    obtain ⟨c2, rfl⟩ := hβ_surj g2 hg2
    rw [← hβ_mul, ← hβ_mul, mul_comm]
  exact ⟨w, hpiece, habel, ⟨iso⟩⟩

private lemma commuting_action_model {n : Nat} (w : Pair n) (hw : isPiece w)
    (G : Type*) [CommGroup G] (rho : G →* Equiv.Perm (Fin n)) (o : Fin n)
    (comm : ∀ a, rho a ∈ symSet w)
    (free : ∀ a, rho a o = o → a = 1)
    (cover : ∀ h ∈ symSet w, ∃ a, rho a o = h o) :
    abelSet (symSet w) ∧ Nonempty (symSubgroup w ≃* G) := by
  classical
  have inj : Function.Injective rho := by
    intro a b eq
    have hf : rho (b⁻¹ * a) o = o := by
      rw [map_mul, map_inv, eq, inv_mul_cancel, Equiv.Perm.one_apply]
    exact (inv_mul_eq_one.mp (free _ hf)).symm
  let lift : G →* symSubgroup w :=
    { toFun := fun a => ⟨rho a, comm a⟩
      map_one' := Subtype.ext rho.map_one
      map_mul' := fun a b => Subtype.ext (rho.map_mul a b) }
  have surj : Function.Surjective lift := by
    intro h
    obtain ⟨a, ha⟩ := cover h.val h.property
    have hf : ((rho a)⁻¹ * h.val) o = o := by
      rw [Equiv.Perm.mul_apply, ← ha, perm_inv_apply]
    have hm : (rho a)⁻¹ * h.val ∈ symSet w :=
      mul_mem_symSet (inv_mem_symSet (comm a)) h.property
    have he : rho a = h.val := inv_mul_eq_one.mp (sym_free_of_piece hw hm hf)
    exact ⟨a, Subtype.ext he⟩
  have bij : Function.Bijective lift :=
    ⟨fun a b eq => inj (congrArg Subtype.val eq),surj⟩
  let iso : symSubgroup w ≃* G := (MulEquiv.ofBijective lift bij).symm
  refine ⟨?_,⟨iso⟩⟩
  intro a ha b hb
  have eq : (⟨a,ha⟩ : symSubgroup w) * ⟨b,hb⟩ = ⟨b,hb⟩ * ⟨a,ha⟩ := by
    apply iso.injective
    simp only [map_mul, mul_comm]
  exact congrArg Subtype.val eq

end
end PEqualNP.Outside.L_lib_2566


namespace PEqualNP.Outside.L_lib_2566.Realization

lemma finite_cycle (I : Type*) [Fintype I] [Nonempty I] :
    ∃ sigma : Equiv.Perm I, ∀ x y : I, ∃ k : Nat, sigma^[k] x = y := by
  classical
  letI : NeZero (Fintype.card I) := ⟨Nat.ne_of_gt (Fintype.card_pos_iff.mpr inferInstance)⟩
  let e := Fintype.equivFin I
  let sigma : Equiv.Perm I := e.trans ((finRotate _).trans e.symm)
  have step (x : I) : e (sigma x) = finRotate _ (e x) := by simp [sigma]
  have iter (k : Nat) (x : I) : e (sigma^[k] x) = (finRotate _)^[k] (e x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', step, Function.iterate_succ_apply', ih]
  refine ⟨sigma, ?_⟩
  intro x y
  let d : Fin (Fintype.card I) := e y - e x
  refine ⟨d.val, e.injective ?_⟩
  rw [iter, ← finCycle_eq_finRotate_iterate]
  simp [d, finCycle_apply, add_comm]

abbrev Axis (r padding : Nat) := Option (Fin r × Bool) ⊕ Fin padding

def marker {r padding : Nat} : Axis r padding := Sum.inl none

def twisted {A : Type*} [AddCommGroup A] {r padding : Nat}
    (g : Fin (r+1) → A) : Equiv.Perm (Axis r padding × A) where
  toFun
    | (.inl none,a) => (.inl none,a+g 0)
    | (.inl (some (j,false)),a) => (.inl (some (j,true)),a+g j.succ)
    | (.inl (some (j,true)),a) => (.inl (some (j,false)),a-g j.succ)
    | (.inr j,a) => (.inr j,a)
  invFun
    | (.inl none,a) => (.inl none,a-g 0)
    | (.inl (some (j,false)),a) => (.inl (some (j,true)),a+g j.succ)
    | (.inl (some (j,true)),a) => (.inl (some (j,false)),a-g j.succ)
    | (.inr j,a) => (.inr j,a)
  left_inv := by
    rintro ⟨i,a⟩
    cases i with
    | inr j => rfl
    | inl o =>
      cases o with
      | none => simp
      | some jb => rcases jb with ⟨j,b⟩; cases b <;> simp
  right_inv := by
    rintro ⟨i,a⟩
    cases i with
    | inr j => rfl
    | inl o =>
      cases o with
      | none => simp
      | some jb => rcases jb with ⟨j,b⟩; cases b <;> simp

lemma twisted_translate {A : Type*} [AddCommGroup A] {r padding : Nat}
    (g : Fin (r+1) → A) (i : Axis r padding) (a c : A) :
    twisted g (i,a+c) = ((twisted g (i,a)).1,(twisted g (i,a)).2+c) := by
  cases i with
  | inr j => rfl
  | inl o =>
    cases o with
    | none => simp [twisted, add_assoc, add_comm, add_left_comm]
    | some jb =>
      rcases jb with ⟨j,b⟩
      cases b <;> simp [twisted, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

lemma twisted_square_fixed {A : Type*} [AddCommGroup A] {r padding : Nat}
    (g : Fin (r+1) → A) (hg : g 0 + g 0 ≠ 0) (i : Axis r padding) (a : A) :
    twisted g (twisted g (i,a)) = (i,a) ↔ i ≠ marker := by
  cases i with
  | inr j => simp [twisted, marker]
  | inl o =>
    cases o with
    | none => simp [twisted, marker, add_assoc, hg]
    | some jb => rcases jb with ⟨j,b⟩; cases b <;> simp [twisted, marker]

def shifted {I A : Type*} (sigma : Equiv.Perm I) : Equiv.Perm (I × A) :=
  Equiv.prodCongr sigma (Equiv.refl A)

lemma twisted_connected {A : Type*} [AddCommGroup A] {r padding : Nat}
    (g : Fin (r+1) → A) (sigma : Equiv.Perm (Axis r padding))
    (cyclic : ∀ x y, ∃ k : Nat, sigma^[k] x = y)
    (spans : ∀ a : A, ∃ c : Fin (r+1) → Nat, ∑ j, c j • g j = a) :
    ∀ x y : Axis r padding × A, Relation.ReflTransGen
      (fun v z => twisted g v = z ∨ twisted g z = v ∨
        shifted sigma v = z ∨ shifted sigma z = v) x y := by
  let R := fun v z : Axis r padding × A =>
    twisted g v = z ∨ twisted g z = v ∨ shifted sigma v = z ∨ shifted sigma z = v
  have travel (i j : Axis r padding) (a : A) : Relation.ReflTransGen R (i,a) (j,a) := by
    obtain ⟨k,hk⟩ := cyclic i j
    have walk (k : Nat) : Relation.ReflTransGen R (i,a) (sigma^[k] i,a) := by
      induction k with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.tail (Or.inr (Or.inr (Or.inl rfl)))
    simpa only [hk] using walk k
  have gen (j : Fin (r+1)) (a : A) :
      Relation.ReflTransGen R (marker,a) (marker,a+g j) := by
    refine Fin.cases ?_ (fun j => ?_) j
    · exact Relation.ReflTransGen.single (Or.inl rfl)
    · have step : Relation.ReflTransGen R (.inl (some (j,false)),a)
          (.inl (some (j,true)),a+g j.succ) :=
        Relation.ReflTransGen.single (Or.inl rfl)
      exact (travel marker (.inl (some (j,false))) a).trans
        (step.trans (travel (.inl (some (j,true))) marker (a+g j.succ)))
  have mult (j : Fin (r+1)) (k : Nat) (a : A) :
      Relation.ReflTransGen R (marker,a) (marker,a+k • g j) := by
    induction k with
    | zero => simpa using (Relation.ReflTransGen.refl (a := (marker,a)))
    | succ k ih =>
      simpa only [succ_nsmul, add_assoc] using ih.trans (gen j (a+k • g j))
  have sumPath (c : Fin (r+1) → Nat) (S : Finset (Fin (r+1))) :
      ∀ a : A, Relation.ReflTransGen R (marker,a) (marker,a+∑ j ∈ S,c j • g j) := by
    induction S using Finset.induction_on with
    | empty => intro a; simpa using (Relation.ReflTransGen.refl (a := (marker,a)))
    | @insert j S hj ih =>
      intro a
      rw [Finset.sum_insert hj]
      simpa only [add_assoc] using (mult j (c j) a).trans (ih (a+c j • g j))
  have groupTravel (a b : A) : Relation.ReflTransGen R (marker,a) (marker,b) := by
    obtain ⟨c,hc⟩ := spans (b-a)
    have h := sumPath c Finset.univ a
    have hab : a+(b-a)=b := by abel
    simpa only [hc, hab] using h
  rintro ⟨i,a⟩ ⟨j,b⟩
  exact (travel i marker a).trans ((groupTravel a b).trans (travel marker j b))

lemma marker_preserved {A : Type*} [AddCommGroup A] {r padding : Nat}
    (g : Fin (r+1) → A) (hg : g 0 + g 0 ≠ 0)
    (h : Equiv.Perm (Axis r padding × A))
    (comm : ∀ x, h (twisted g x) = twisted g (h x)) (a : A) :
    (h (marker,a)).1 = marker := by
  by_contra ne
  have fix := (twisted_square_fixed g hg (h (marker,a)).1 (h (marker,a)).2).mpr ne
  change twisted g (twisted g (h (marker,a))) = h (marker,a) at fix
  rw [← comm, ← comm] at fix
  have bad := (twisted_square_fixed g hg marker a).mp (h.injective fix)
  exact bad rfl

end PEqualNP.Outside.L_lib_2566.Realization

namespace PEqualNP.Outside.L_lib_2566
open Realization
noncomputable section

private lemma realize_generators {n r padding : Nat} (A : Type) [Fintype A] [AddCommGroup A]
    (g : Fin (r+1) → A) (marker_nonzero : g 0 + g 0 ≠ 0)
    (spans : ∀ a : A, ∃ c : Fin (r+1) → Nat, ∑ j, c j • g j = a)
    (size : Fintype.card (Axis r padding × A) = n) :
    ∃ w : Pair n, isPiece w ∧ abelSet (symSet w) ∧
      Nonempty (symSubgroup w ≃* Multiplicative A) := by
  classical
  let T := Axis r padding × A
  let e : T ≃ Fin n := Fintype.equivOfCardEq (size.trans (Fintype.card_fin n).symm)
  obtain ⟨sigma,cycle⟩ := finite_cycle (Axis r padding)
  let w : Pair n := (e.symm.trans ((twisted g).trans e),
    e.symm.trans ((shifted sigma).trans e))
  have hp : isPiece w := by
    intro x y
    have conn := twisted_connected g sigma cycle spans (e.symm x) (e.symm y)
    have liftPath : ∀ u v : T, Relation.ReflTransGen
        (fun a b => twisted g a = b ∨ twisted g b = a ∨
          shifted sigma a = b ∨ shifted sigma b = a) u v →
        Relation.ReflTransGen
          (fun a b => w.1 a = b ∨ w.1 b = a ∨ w.2 a = b ∨ w.2 b = a) (e u) (e v) := by
      intro u v path
      induction path with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ step ih =>
        apply ih.tail
        rcases step with h | h | h | h
        · exact Or.inl (by simp [w,h])
        · exact Or.inr (Or.inl (by simp [w,h]))
        · exact Or.inr (Or.inr (Or.inl (by simp [w,h])))
        · exact Or.inr (Or.inr (Or.inr (by simp [w,h])))
    simpa using liftPath _ _ conn
  let trans (a : A) : Equiv.Perm T :=
    { toFun := fun p => (p.1,p.2+a)
      invFun := fun p => (p.1,p.2-a)
      left_inv := fun ⟨i,b⟩ => by simp
      right_inv := fun ⟨i,b⟩ => by simp }
  let beta : Multiplicative A → Equiv.Perm (Fin n) := fun a =>
    e.symm.trans ((trans (Multiplicative.toAdd a)).trans e)
  have mul (a b : Multiplicative A) : beta (a*b) = beta a * beta b := by
    apply Equiv.ext
    intro x
    simp only [beta,trans,Equiv.Perm.mul_apply,Equiv.trans_apply,
      Equiv.symm_apply_apply,Equiv.coe_fn_mk,toAdd_mul]
    apply congrArg e
    exact Prod.ext rfl (by abel)
  let rho : Multiplicative A →* Equiv.Perm (Fin n) := MonoidHom.mk' beta mul
  let o : Fin n := e (marker,0)
  have comm (a : Multiplicative A) : rho a ∈ symSet w := by
    simp only [symSet,Finset.mem_filter,Finset.mem_univ,true_and]
    intro x
    have hx : x = e (e.symm x) := (e.apply_symm_apply x).symm
    rw [hx]
    constructor
    · change beta a (w.1 (e (e.symm x))) = w.1 (beta a (e (e.symm x)))
      simp only [beta,w,Equiv.trans_apply,Equiv.symm_apply_apply]
      apply congrArg e
      exact (twisted_translate g (e.symm x).1 (e.symm x).2 (Multiplicative.toAdd a)).symm
    · change beta a (w.2 (e (e.symm x))) = w.2 (beta a (e (e.symm x)))
      simp only [beta,w,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
  have free (a : Multiplicative A) (fix : rho a o = o) : a=1 := by
    change beta a (e (marker,0)) = e (marker,0) at fix
    have eq := congrArg Prod.snd (e.injective (by
      simpa only [beta,Equiv.trans_apply,Equiv.symm_apply_apply] using fix))
    apply Multiplicative.toAdd.injective
    simpa [trans] using eq
  have cover (h : Equiv.Perm (Fin n)) (hh : h ∈ symSet w) : ∃ a, rho a o = h o := by
    let h' : Equiv.Perm T := e.trans (h.trans e.symm)
    have comm' (p : T) : h' (twisted g p) = twisted g (h' p) := by
      apply e.injective
      have h := ((Finset.mem_filter.mp hh).2 (e p)).1
      simpa [h',w] using h
    have first := marker_preserved g marker_nonzero h' comm' (0 : A)
    let a : Multiplicative A := Multiplicative.ofAdd (h' (marker,0)).2
    refine ⟨a, ?_⟩
    change beta a (e (marker,0)) = h (e (marker,0))
    have he : h (e (marker,0)) = e (h' (marker,0)) := by simp [h']
    rw [he]
    simp only [beta,Equiv.trans_apply,Equiv.symm_apply_apply]
    apply congrArg e
    apply Prod.ext
    · exact first.symm
    · simp [trans,a]
  obtain ⟨abelian,iso⟩ := commuting_action_model w hp (Multiplicative A) rho o comm free cover
  exact ⟨w,hp,abelian,iso⟩

end
end PEqualNP.Outside.L_lib_2566


namespace PEqualNP.Outside.L_lib_2566.Cyclic

lemma torsion_card (N k : Nat) [NeZero N] :
    (Finset.univ.filter (fun x : ZMod N => k • x = 0)).card = Nat.gcd N k := by
  classical
  rw [← Nat.card_eq_finsetCard]
  calc
    Nat.card {x : ZMod N // x ∈ Finset.univ.filter (fun x : ZMod N => k • x = 0)} =
        Nat.card (nsmulAddMonoidHom k : ZMod N →+ ZMod N).ker := by
      apply Nat.card_congr
      exact Equiv.subtypeEquivRight (fun x => by simp)
    _ = (Nat.card (ZMod N)).gcd k := IsAddCyclic.card_nsmulAddMonoidHom_ker _ _
    _ = N.gcd k := by rw [Nat.card_eq_fintype_card, ZMod.card]

lemma torsion_pi_card {I : Type*} [Fintype I] [DecidableEq I]
    (N : I → Nat) [∀ i, NeZero (N i)] (k : Nat) :
    (Finset.univ.filter (fun x : (i : I) → ZMod (N i) => k • x = 0)).card =
      ∏ i, Nat.gcd (N i) k := by
  classical
  have eq : Finset.univ.filter (fun x : (i : I) → ZMod (N i) => k • x = 0) =
      Fintype.piFinset (fun i => Finset.univ.filter (fun x : ZMod (N i) => k • x = 0)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  rw [eq, Fintype.card_piFinset]
  exact Finset.prod_congr rfl (fun i _ => torsion_card (N i) k)

end PEqualNP.Outside.L_lib_2566.Cyclic


namespace PEqualNP.Outside.L_lib_2566.Cyclic

def basis {I : Type*} [DecidableEq I] (N : I → Nat) [∀ i, NeZero (N i)]
    (j : I) : (i : I) → ZMod (N i) := Pi.single j 1

lemma basis_spans {I : Type*} [Fintype I] [DecidableEq I]
    (N : I → Nat) [∀ i, NeZero (N i)] (a : (i : I) → ZMod (N i)) :
    ∃ c : I → Nat, ∑ j, c j • basis N j = a := by
  classical
  refine ⟨fun j => (a j).val, ?_⟩
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single i]
  · simp [basis, nsmul_eq_mul]
  · intro j _ ne
    simp [basis, Pi.single_apply, ne, Ne.symm ne]
  · simp

lemma basis_marker {I : Type*} [DecidableEq I] (N : I → Nat)
    [∀ i, NeZero (N i)] (j : I) (large : 3 ≤ N j) :
    basis N j + basis N j ≠ 0 := by
  intro eq
  have evalEq := congrFun eq j
  have evalEq1 : (1 : ZMod (N j)) + 1 = 0 := by simpa [basis] using evalEq
  have cast : (2 : ZMod (N j)) = 0 := by
    convert evalEq1 using 1 <;> norm_num
  have dvd : N j ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (N j)).mp cast
  have le := Nat.le_of_dvd (by decide : 0 < 2) dvd
  omega

end PEqualNP.Outside.L_lib_2566.Cyclic

namespace PEqualNP.Outside.L_lib_2566
open Realization
noncomputable section

private lemma realize_coordinates {n r : Nat} {I : Type} [Fintype I] [DecidableEq I]
    (N : I → Nat) [∀ i, NeZero (N i)]
    (rank : Fintype.card I = r+1) (marker : I) (large : 3 ≤ N marker)
    (divides : (∏ i, N i) ∣ n) (room : 2*r+1 ≤ n / (∏ i, N i)) :
    ∃ w : Pair n, isPiece w ∧ abelSet (symSet w) ∧
      Nonempty (symSubgroup w ≃* Multiplicative ((i : I) → ZMod (N i))) := by
  classical
  let A := (i : I) → ZMod (N i)
  let e0 : Fin (r+1) ≃ I := Fintype.equivOfCardEq (by simpa using rank.symm)
  let e : Fin (r+1) ≃ I := e0.trans (Equiv.swap (e0 0) marker)
  have ez : e 0 = marker := by simp [e]
  let g : Fin (r+1) → A := fun j => Cyclic.basis N (e j)
  have hmarker : g 0 + g 0 ≠ 0 := by
    simpa [g,ez] using Cyclic.basis_marker N marker large
  have spans (a : A) : ∃ c : Fin (r+1) → Nat, ∑ j, c j • g j = a := by
    obtain ⟨c,hc⟩ := Cyclic.basis_spans N a
    refine ⟨fun j => c (e j), ?_⟩
    exact (Equiv.sum_comp e (fun j => c j • Cyclic.basis N j)).trans hc
  let padding := n / (∏ i, N i) - (2*r+1)
  have size : Fintype.card (Axis r padding × A) = n := by
    have hc : Fintype.card A = ∏ i, N i := by simp [A, Fintype.card_pi]
    have ha : Fintype.card (Axis r padding) = n / (∏ i, N i) := by
      simp only [Axis, Fintype.card_sum, Fintype.card_option, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool]
      dsimp only [padding]
      omega
    rw [Fintype.card_prod, ha, hc]
    exact Nat.div_mul_cancel divides
  exact realize_generators A g hmarker spans size

private lemma torsionCard_of_coordinates {n : Nat} {I : Type} [Fintype I] [DecidableEq I]
    (N : I → Nat) [∀ i, NeZero (N i)] {w : Pair n}
    (iso : symSubgroup w ≃* Multiplicative ((i : I) → ZMod (N i))) (p e : Nat) :
    torsionCard (symSet w) p e = ∏ i, Nat.gcd (N i) (p^e) := by
  classical
  rw [← Cyclic.torsion_pi_card N (p^e)]
  unfold torsionCard
  refine Finset.card_bij (fun g hg => Multiplicative.toAdd (iso ⟨g, (Finset.mem_filter.mp hg).1⟩)) ?_ ?_ ?_
  · intro g hg
    obtain ⟨hgW, hgpow⟩ := Finset.mem_filter.mp hg
    have hsub : (⟨g,hgW⟩ : symSubgroup w) ^ (p^e) = 1 := Subtype.ext hgpow
    have him : (iso ⟨g,hgW⟩) ^ (p^e) = 1 := by rw [← map_pow,hsub,map_one]
    have hadd := congrArg Multiplicative.toAdd him
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,toAdd_pow,toAdd_one] using hadd
  · intro g1 hg1 g2 hg2 hEq
    exact congrArg Subtype.val (iso.injective (Multiplicative.toAdd.injective hEq))
  · intro a ha
    have ha' : (p^e) • a = 0 := (Finset.mem_filter.mp ha).2
    let gsub : symSubgroup w := iso.symm (Multiplicative.ofAdd a)
    refine ⟨gsub.1, Finset.mem_filter.mpr ⟨gsub.2, ?_⟩, ?_⟩
    · have h1 : (Multiplicative.ofAdd a) ^ (p^e) = 1 := by
        apply Multiplicative.toAdd.injective
        simpa only [toAdd_pow,toAdd_ofAdd,toAdd_one] using ha'
      have h2 : gsub ^ (p^e) = 1 := by
        dsimp only [gsub]; rw [← map_pow,h1,map_one]
      exact congrArg Subtype.val h2
    · change Multiplicative.toAdd (iso gsub) = a
      simp [gsub]

end
end PEqualNP.Outside.L_lib_2566
namespace PEqualNP.Outside.L_lib_2566.Profiles

lemma gcd_prime_power {m p : Nat} (hm : m ≠ 0) (hp : p.Prime) (e : Nat) :
    Nat.gcd m (p^e) = p ^ min (m.factorization p) e := by
  apply Nat.eq_of_factorization_eq
    (by intro hz; exact hm (Nat.gcd_eq_zero_iff.mp hz).1)
    (pow_ne_zero _ hp.ne_zero)
  intro q
  rw [Nat.factorization_gcd hm (pow_ne_zero _ hp.ne_zero),
    hp.factorization_pow, hp.factorization_pow, Finsupp.inf_apply]
  by_cases eq : q=p
  · subst q; simp
  · simp [Finsupp.single_apply,eq,Ne.symm eq]

lemma prime_product_factorization (P : Finset Nat)
    (primes : ∀ p ∈ P, p.Prime) (exponent : Nat → Nat) (q : Nat) :
    (∏ p ∈ P, p ^ exponent p).factorization q = if q ∈ P then exponent q else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (primes p hp).ne_zero)]
  calc
    ∑ p ∈ P, (p ^ exponent p).factorization q =
        ∑ p ∈ P, if p=q then exponent p else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(primes p hp).factorization_pow]
      simp [Finsupp.single_apply]
    _ = if q ∈ P then exponent q else 0 := by simp

end PEqualNP.Outside.L_lib_2566.Profiles

namespace PEqualNP.Outside.L_lib_2566
open Finset
open scoped Classical
noncomputable section

private abbrev width (n p : Nat) := (n.factorization p).sqrt
private abbrev Bits (n : Nat) := (p : {q // q ∈ n.primeFactors}) × Fin (width n p.val)
private def slots (n : Nat) := max 2 (n.primeFactors.sup (width n))
private abbrev Idx (n : Nat) := Fin (slots n)

private def expo {n} (B : Finset (Bits n)) (p j : Nat) :=
  if h : p ∈ n.primeFactors ∧ j < width n p then
    if (⟨⟨p,h.1⟩,⟨j,h.2⟩⟩ : Bits n) ∈ B then j+1 else 0
  else 0

private def coord {n} (B : Finset (Bits n)) (i : Idx n) :=
  ∏ p ∈ n.primeFactors, p ^ expo B p i

private instance coordNZ {n} (B : Finset (Bits n)) (i : Idx n) : NeZero (coord B i) :=
  ⟨Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero⟩

private def total {n} (B : Finset (Bits n)) := ∏ i : Idx n, coord B i

private lemma fac_total {n} (B : Finset (Bits n)) (p : Nat) :
    (total B).factorization p = if p ∈ n.primeFactors then ∑ i : Idx n, expo B p i else 0 := by
  unfold total coord
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum]
  apply Profiles.prime_product_factorization
  exact fun _ => Nat.prime_of_mem_primeFactors

private lemma budget {n} (B : Finset (Bits n)) (p : Nat) :
    2*(∑ i : Idx n, expo B p i) ≤ width n p * (width n p + 1) := by
  let s := width n p
  have h : (∑ i : Idx n, expo B p i) ≤ ∑ j ∈ range s, (j+1) := by
    rw [Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ j ∈ (range (slots n)).filter (· < s), expo B p j := by
        rw [sum_filter]
        apply sum_congr rfl
        intro j hj
        by_cases h : j < s
        · simp [h]
        · simp [expo,h,s] at *
      _ ≤ ∑ j ∈ (range (slots n)).filter (· < s), (j+1) := by
        apply sum_le_sum
        intro j _
        unfold expo
        split_ifs <;> omega
      _ ≤ _ := sum_le_sum_of_subset (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
  have hs (k : Nat) : 2*(∑ j ∈ range k, (j+1)) = k*(k+1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,Nat.mul_add,ih]; ring
  exact (Nat.mul_le_mul_left 2 h).trans_eq (hs s)

private lemma dvd_total {n} (hn : n ≠ 0) (B : Finset (Bits n)) : total B ∣ n := by
  apply (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne (coord B i)) hn).mp
  intro p
  change (total B).factorization p ≤ _
  rw [fac_total]
  split_ifs
  · have b := budget B p
    have h : width n p * width n p ≤ n.factorization p := Nat.sqrt_le _
    have h' : width n p ≤ width n p * width n p := Nat.le_mul_self _
    nlinarith
  · exact Nat.zero_le _

private lemma space {n} (hn : n ≠ 0) (B : Finset (Bits n)) (hs : 3 ≤ slots n) :
    2 * slots n - 1 ≤ n / total B := by
  have hnon : n.primeFactors.Nonempty := by
    by_contra h
    simp [slots,Finset.not_nonempty_iff_eq_empty.mp h] at hs
  obtain ⟨p,hp,hm⟩ := Finset.exists_mem_eq_sup _ hnon (width n)
  have heq : slots n = width n p := by
    unfold slots at hs ⊢
    rw [hm] at hs ⊢
    exact max_eq_right (by omega)
  let s := width n p
  have hs' : 3 ≤ s := hs.trans_eq heq
  have hd := dvd_total hn B
  have hq : n / total B ≠ 0 := by
    intro hz
    exact hn (by simpa [hz] using (Nat.div_mul_cancel hd).symm)
  have hf : s ≤ (n / total B).factorization p := by
    rw [Nat.factorization_div hd,Finsupp.tsub_apply,fac_total,if_pos hp]
    have sq : s*s ≤ n.factorization p := Nat.sqrt_le _
    have hb := budget B p
    change 2*_ ≤ s*(s+1) at hb
    have hh' : 3*s ≤ s*s := Nat.mul_le_mul_right s hs'
    have hle : s + (∑ i : Idx n, expo B p i) ≤ n.factorization p := by nlinarith
    omega
  have hpow := Nat.le_of_dvd (Nat.pos_of_ne_zero hq)
    (((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hq).mpr hf)
  have dbl (k : Nat) : 2*k ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      cases k with
      | zero => decide
      | succ k => rw [pow_succ]; omega
  rw [heq]
  exact (Nat.sub_le _ _).trans ((dbl s).trans
    ((Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _).trans hpow))

private lemma signature {n p} (B : Finset (Bits n)) (hp : p ∈ n.primeFactors) (e : Nat) :
    (∏ i : Idx n, Nat.gcd (coord B i) (p^e)) =
      p^(∑ i : Idx n, min (expo B p i) e) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i hi
  rw [Profiles.gcd_prime_power (NeZero.ne _) (Nat.prime_of_mem_primeFactors hp)]
  congr 2
  exact (Profiles.prime_product_factorization _ (fun _ => Nat.prime_of_mem_primeFactors) _ p).trans (if_pos hp)

private lemma read_bit {n} (B : Finset (Bits n)) (a : Bits n) :
    (∑ i : Idx n, if expo B a.1 i = a.2.val+1 then 1 else 0) =
      if a ∈ B then 1 else 0 := by
  obtain ⟨⟨p,hp⟩,⟨j,hj⟩⟩ := a
  let k : Idx n := ⟨j,hj.trans_le ((Finset.le_sup hp).trans (Nat.le_max_right _ _))⟩
  rw [sum_eq_single k]
  · simp [k,expo,hp,hj]
  · intro i _ hi
    have hne : i.val ≠ j := fun h => hi (Fin.ext h)
    simp only [expo]; split_ifs <;> omega
  · simp

private lemma distinct_profiles {n} {B C : Finset (Bits n)}
    (h : ∀ p ∈ n.primeFactors, ∀ e : Nat, (∏ i : Idx n, Nat.gcd (coord B i) (p^e)) =
      ∏ i : Idx n, Nat.gcd (coord C i) (p^e)) : B=C := by
  ext a
  let p := a.1.val
  have hp : p ∈ n.primeFactors := a.1.property
  let j := a.2.val
  have eqs (e : Nat) : (∑ i : Idx n, min (expo B p i) e) = ∑ i : Idx n, min (expo C p i) e := by
    exact (Nat.pow_right_injective (Nat.prime_of_mem_primeFactors hp).two_le)
      ((signature B hp e).symm.trans ((h p hp e).trans (signature C hp e)))
  have extract (D : Finset (Bits n)) :
      (∑ i : Idx n, min (expo D p i) j) + (∑ i : Idx n, min (expo D p i) (j+2)) +
        (if a ∈ D then 1 else 0) = 2 * ∑ i : Idx n, min (expo D p i) (j+1) := by
    rw [← read_bit D a, ← sum_add_distrib, ← sum_add_distrib, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    change min _ j + min _ (j+2) + (if expo D p i = j+1 then 1 else 0) = _
    split_ifs <;> omega
  have hB := extract B
  rw [eqs,eqs,eqs] at hB
  have hC := extract C
  split_ifs at * <;> simp_all

private lemma two_model {n} (hn : n ≠ 0) {I : Type} [Fintype I] [DecidableEq I]
    (N : I → Nat) [∀ i, NeZero (N i)] (u v : I) (hne : u ≠ v) (hu : 2 ≤ N u)
    (rest : ∀ i, i ≠ u → i ≠ v → N i = 1) (hd : (∏ i, N i) ∣ n) :
    ∃ w : Pair n, isPiece w ∧ abelSet (symSet w) ∧
      Nonempty (symSubgroup w ≃* Multiplicative ((i : I) → ZMod (N i))) := by
  let f : ((i : I) → ZMod (N i)) →+ ZMod (N u) × ZMod (N v) :=
    { toFun := fun x => (x u,x v), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro x y eq
    funext i
    by_cases hi : i = u
    · subst i; exact congrArg Prod.fst eq
    by_cases hj : i = v
    · subst i; exact congrArg Prod.snd eq
    haveI : Subsingleton (ZMod (N i)) := by rw [rest i hi hj]; infer_instance
    exact Subsingleton.elim _ _
  have sur : Function.Surjective f := by
    rintro ⟨a,b⟩
    refine ⟨Pi.single u a + Pi.single v b,?_⟩
    apply Prod.ext <;> simp [f,Pi.single_apply,hne,hne.symm]
  have prodEq : (∏ i, N i) = N u * N v := by
    calc
      _ = ∏ i ∈ {u,v}, N i := (Finset.prod_subset (Finset.subset_univ _) (by
        intro i _ hi
        simp only [mem_insert,mem_singleton,not_or] at hi
        exact rest _ hi.1 hi.2)).symm
      _ = _ := by simp [hne]
  obtain ⟨w,hp,ha,⟨iso⟩⟩ := realize_prod_zmod hu (Nat.pos_of_ne_zero (NeZero.ne _))
    (prodEq ▸ hd) (Nat.pos_of_ne_zero hn)
  exact ⟨w,hp,ha,⟨iso.trans (AddEquiv.toMultiplicative (AddEquiv.ofBijective f ⟨inj,sur⟩).symm)⟩⟩

private lemma family {n} (hn : 3 ≤ n) (B : Finset (Bits n)) :
    ∃ w : Pair n, isPiece w ∧ abelSet (symSet w) ∧ ∀ p e : Nat,
      torsionCard (symSet w) p e = ∏ i : Idx n, Nat.gcd (coord B i) (p^e) := by
  have hn0 : n ≠ 0 := by omega
  let N := coord B
  have hd : (∏ i, N i) ∣ n := dvd_total hn0 B
  have hsize : 2 ≤ slots n := Nat.le_max_left _ _
  let u : Idx n := ⟨0,by omega⟩
  let v : Idx n := ⟨1,by omega⟩
  have huv : u ≠ v := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  by_cases trivial : ∀ i, N i = 1
  · obtain ⟨w,hp,hc,_⟩ := realize_trivial hn
    have eq : symSet w = {1} := by
      obtain ⟨g,hg⟩ := Finset.card_eq_one.mp hc
      have h := one_mem_symSet w
      rw [hg, Finset.mem_singleton] at h
      rwa [← h] at hg
    refine ⟨w,hp,?_,?_⟩
    · simp [abelSet,eq]
    · intro p e
      change _ = ∏ i, Nat.gcd (N i) (p^e)
      simp [torsionCard,eq,trivial,Finset.filter_singleton]
  suffices iso : ∃ w : Pair n, isPiece w ∧ abelSet (symSet w) ∧
      Nonempty (symSubgroup w ≃* Multiplicative ((i : Idx n) → ZMod (N i))) by
    obtain ⟨w,hp,ha,⟨f⟩⟩ := iso
    exact ⟨w,hp,ha,torsionCard_of_coordinates N f⟩
  by_cases rest : ∀ i, i ≠ u → i ≠ v → N i = 1
  · by_cases hu : 2 ≤ N u
    · exact two_model hn0 N u v huv hu rest hd
    have hv : 2 ≤ N v := by
      by_contra! h
      apply trivial
      intro i
      rcases eq_or_ne i u with rfl | h1
      · have := NeZero.ne (N u); omega
      rcases eq_or_ne i v with rfl | h2
      · have := NeZero.ne (N v); omega
      exact rest i h1 h2
    exact two_model hn0 N v u huv.symm hv (fun i a b => rest i b a) hd
  push_neg at rest
  obtain ⟨i,hi,hj,hN⟩ := rest
  have hidx : 2 ≤ i.val := by
    have h0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have h1 : i.val ≠ 1 := fun h => hj (Fin.ext h)
    omega
  have hex : ∃ p ∈ n.primeFactors, expo B p i ≠ 0 := by
    by_contra! bad
    apply hN
    change (∏ p ∈ n.primeFactors, p ^ expo B p i) = 1
    exact Finset.prod_eq_one fun p hp => by rw [bad p hp,pow_zero]
  obtain ⟨p,hp,hpos⟩ := hex
  have he : expo B p i = i.val+1 := by unfold expo at *; split_ifs at * <;> omega
  have hlarge : 3 ≤ N i := by
    have hh : p^(expo B p i) ∣ N i := Finset.dvd_prod_of_mem _ hp
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) hh
    rw [he] at le
    have h2 := Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le (i.val+1)
    have h3 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ i.val+1 by omega)
    norm_num at h3
    omega
  have hs : 3 ≤ slots n := by have := i.isLt; omega
  apply realize_coordinates N (r := slots n - 1) (by simp; omega) i hlarge hd
  have h := space hn0 B hs
  change 2*(slots n-1)+1 ≤ n / total B
  omega

private def accepts {n} (w z : Pair n) :=
  ∃ f : Equiv.Perm (Fin n), ∀ b ∈ symSet z, ∃ a ∈ symSet w, ∀ x, b (f x) = f (a x)

private lemma refl_accepts {n} (w : Pair n) : accepts w w :=
  ⟨1, fun b hb => ⟨b,hb,fun _ => rfl⟩⟩

private lemma torsion_le {n} {w z : Pair n} (h : accepts w z) (p e : Nat) :
    torsionCard (symSet z) p e ≤ torsionCard (symSet w) p e := by
  obtain ⟨f,hf⟩ := h
  let F := MulAut.conj f⁻¹
  apply Finset.card_le_card_of_injOn F _ F.injective.injOn
  intro b hb
  obtain ⟨hb,hpow⟩ := Finset.mem_filter.mp hb
  obtain ⟨a,ha,he⟩ := hf b hb
  have hba : F b = a := by
    apply Equiv.ext
    intro x
    change (f⁻¹ * b * (f⁻¹)⁻¹) x = a x
    rw [inv_inv,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,he,perm_inv_apply]
  exact Finset.mem_filter.mpr ⟨hba ▸ ha,by rw [← map_pow,hpow,map_one]⟩

private lemma bound {n} (hn : 3 ≤ n) [DecidableEq (Finset (Pair n))]
    (A : Finset (Pair n)) (ans : Pair n → Finset (Pair n))
    (ha : ∀ w, w ∈ A ↔ isPiece w ∧ abelSet (symSet w))
    (hr : ∀ w z, z ∈ ans w ↔ z ∈ A ∧ accepts w z) :
    2^(∑ p ∈ n.primeFactors, width n p) ≤ (A.image ans).card := by
  choose w good abel prof using family hn
  have hw (B : Finset (Bits n)) : w B ∈ A := (ha _).mpr ⟨good B,abel B⟩
  have self (B : Finset (Bits n)) : w B ∈ ans (w B) :=
    (hr _ _).mpr ⟨hw B,refl_accepts _⟩
  have inj : Function.Injective (fun B => ans (w B)) := by
    intro B C eq
    change ans (w B) = ans (w C) at eq
    have h1 := ((hr _ _).mp (show w B ∈ ans (w C) by rw [← eq]; exact self B)).2
    have h2 := ((hr _ _).mp (show w C ∈ ans (w B) by rw [eq]; exact self C)).2
    apply distinct_profiles
    intro p hp e
    rw [← prof B p e, ← prof C p e]
    exact le_antisymm (torsion_le h1 p e) (torsion_le h2 p e)
  have hc : Fintype.card (Bits n) = ∑ p ∈ n.primeFactors, width n p := by
    simp only [Bits,Fintype.card_sigma,Fintype.card_fin]
    exact Finset.sum_coe_sort _ _
  rw [← hc, ← Fintype.card_finset, ← Finset.card_univ]
  exact Finset.card_le_card_of_injOn (fun B => ans (w B))
    (fun B _ => Finset.mem_image_of_mem _ (hw B)) inj.injOn

end
end PEqualNP.Outside.L_lib_2566

open PEqualNP.Outside.L_lib_2566 in
theorem PEqualNP.Outside.L_lib_2566 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 3 ≤ n →
  let S := Fin n
  let P := Equiv.Perm S × Equiv.Perm S
  let pieces := Finset.univ.filter (fun w : P => ∀ x y, Relation.ReflTransGen
    (fun v z => w.1 v = z ∨ w.1 z = v ∨ w.2 v = z ∨ w.2 z = v) x y)
  let sym := fun w : P => Finset.univ.filter (fun g : Equiv.Perm S =>
    ∀ x, g (w.1 x) = w.1 (g x) ∧ g (w.2 x) = w.2 (g x))
  let abelianPieces := pieces.filter (fun w => ∀ g ∈ sym w, ∀ h ∈ sym w, g*h = h*g)
  let answers := fun w : P => abelianPieces.filter (fun z =>
    ∃ f : Equiv.Perm S, ∀ b ∈ sym z, ∃ leftPerm ∈ sym w, ∀ x, b (f x) = f (leftPerm x))
  2 ^ (∑ p ∈ n.primeFactors, Nat.sqrt (n.factorization p)) ≤
    (abelianPieces.image answers).card) := by
  classical
  intro n hn
  dsimp only
  apply @bound _ hn (fun a b => Classical.propDecidable (a=b)) _ _
  · intro w
    simp only [abelSet,symSet,Finset.mem_filter,Finset.mem_univ,true_and,isPiece]
  · intro w z
    simp only [accepts,symSet,Finset.mem_filter,Finset.mem_univ,true_and]
