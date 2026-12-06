import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_405

open Finset

private noncomputable def split {I K N : Type} (p : I × K → N) (hp : Function.Injective p) :
    (N → Bool) ≃ (I → K → Bool) × ({x // x ∉ Set.range p} → Bool) := by
  classical
  let e := ((Equiv.ofInjective p hp).sumCongr (Equiv.refl {x // x ∉ Set.range p})).trans
    (Equiv.sumCompl (· ∈ Set.range p))
  exact ((e.symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.sumPiEquivProdPi _)).trans ((Equiv.curry I K Bool).prodCongr (Equiv.refl _))

private theorem split_fst {I K N : Type} (p : I × K → N) (hp : Function.Injective p)
    (z : N → Bool) : (split p hp z).1 = fun i j => z (p (i,j)) := rfl

private theorem prod_delta {I A : Type} [Fintype I] [DecidableEq A]
    (p q : I → A) : (∏ i, (if p i = q i then (1:ℚ) else 0)) =
      if p = q then 1 else 0 := by
  classical
  by_cases h : p = q
  · simp [h]
  · obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := by simpa [funext_iff] using h
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private def avoid {A : Type} [DecidableEq A] (x y : A) : ℚ := if x = y then 0 else 1

private def invAvoid {A : Type} [Fintype A] [DecidableEq A] (y z : A) : ℚ :=
  1 - (Fintype.card A - 1 : ℚ) * (if y = z then 1 else 0)

private theorem avoid_pair {A : Type} [Fintype A] [DecidableEq A] (x z : A) :
    (∑ y, avoid x y * invAvoid y z) =
      (Fintype.card A - 1 : ℚ) * (if x = z then 1 else 0) := by
  classical
  have h (y : A) : avoid x y = 1 - (if y = x then 1 else 0) := by
    by_cases e : y = x <;> simp_all [avoid, eq_comm]
  simp_rw [invAvoid, mul_sub, mul_one, sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp [h, sum_sub_distrib]
  by_cases e : x = z <;> simp [Ne.symm, *]

private theorem invert {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (ha : 1 < Fintype.card A) (w : (I → A) → ℚ)
    (hw : ∀ q : I → A, ∑ p, w p * ∏ i, avoid (p i) (q i) = 0) (z : I → A) : w z = 0 := by
  classical
  have h : (∑ p, w p * ∏ i, (∑ y, avoid (p i) y * invAvoid y (z i))) = 0 := by
    simp_rw [Fintype.prod_sum, mul_sum, prod_mul_distrib]
    rw [sum_comm]
    apply sum_eq_zero
    intro q _
    simp only [← mul_assoc, ← sum_mul, hw, zero_mul]
  simp_rw [avoid_pair, prod_mul_distrib, prod_delta] at h
  have hn : (Fintype.card A : ℚ) - 1 ≠ 0 := by exact_mod_cast (by omega : (Fintype.card A : ℤ) - 1 ≠ 0)
  simpa [mul_ite, hn] using h

private theorem summass {W P : Type} [Fintype P] [DecidableEq P]
    (l : List W) (f : W → P) (v : P → ℚ) :
    (∑ p, ((l.filter (fun z => decide (f z = p))).length : ℚ) * v p) =
      (l.map (fun z => v (f z))).sum := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    have step (p : P) : ((if decide (f z = p) then z :: l.filter (fun x => decide (f x = p))
        else l.filter (fun x => decide (f x = p))).length : ℚ) =
        (if p = f z then 1 else 0) + (l.filter (fun x => decide (f x = p))).length := by
      by_cases e : f z = p <;> simp_all [eq_comm, add_comm]
    simp_rw [step, add_mul, sum_add_distrib, ih]
    simp [ite_mul]

private theorem sumind {W : Type} (l : List W) (b : W → Bool) :
    (l.map (fun x => if b x then (1:ℚ) else 0)).sum = (l.filter b).length := by
  induction l with
  | nil => simp
  | cons x l ih => cases h : b x <;> simp [h, ih, add_comm]

private theorem avoid_prod {I A : Type} [Fintype I] [DecidableEq A]
    (x q : I → A) : ∏ i, avoid (x i) (q i) = if ∀ i, x i ≠ q i then 1 else 0 := by
  classical
  split_ifs with h
  · simp [avoid, h]
  · obtain ⟨i,hi⟩ : ∃ i, x i = q i := by simpa using h
    exact prod_eq_zero (mem_univ i) (by simp [avoid,hi])

private theorem neq_card {A : Type} [Fintype A] [DecidableEq A] (q : A) :
    Fintype.card {x : A // x ≠ q} = Fintype.card A - 1 := by
  rw [Fintype.card_subtype_compl (· = q)]
  simp

private theorem dense_down {R a t s : ℕ} (hr : 1 < R) (hs : s ≤ t)
    (h : R ^ t ≤ a * (R - 1) ^ t) : R ^ s ≤ a * (R - 1) ^ s := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [pow_add, pow_add, ← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show R - 1 ≤ R by omega) v)).trans h) (pow_pos (by omega) _)

private theorem uniform {n k t a : ℕ} (hk : 0 < k)
    (pos : Fin n → Fin k → Fin n)
    (hd : (2^k)^t ≤ 2^a * (2^k-1)^t) (l : List (Fin n → Bool))
    (he : ∀ tab : Fin n → (Fin k → Bool) → Bool,
      let test := fun z : Fin n → Bool => ∀ r, tab r (fun j => z (pos r j)) = true
      let N := (univ.filter test).card
      2^n ≤ 2^a * N → (l.filter (fun z => decide (test z))).length * 2^n = N * l.length)
    {I : Type} [Fintype I] [DecidableEq I] (hs : Fintype.card I ≤ t)
    (r : I → Fin n) (hp : Function.Injective (fun h : I × Fin k => pos (r h.1) h.2))
    (p : I → Fin k → Bool) :
    (l.filter (fun z => decide ((fun i j => z (pos (r i) j)) = p))).length *
      (2^k)^Fintype.card I = l.length := by
  classical
  let A := Fin k → Bool
  let R := 2^k
  let s := Fintype.card I
  let f := fun h : I × Fin k => pos (r h.1) h.2
  let x := fun (z : Fin n → Bool) (i : I) (j : Fin k) => z (f (i,j))
  let C := {v : Fin n // v ∉ Set.range f} → Bool
  let c := Fintype.card C
  have hc : 0 < c := Fintype.card_pos
  have hA : Fintype.card A = R := by simp [A,R]
  have hr : 1 < R := Nat.one_lt_pow (by omega) (by decide)
  have hn : 2^n = R^s * c := by
    simpa [s,c,C,hA,A,R] using Fintype.card_congr (split f hp)
  let w := fun q : I → A => ((l.filter (fun z => decide (x z = q))).length : ℚ) * (R^s : ℕ) - l.length
  have hz := invert (I := I) (A := A) (by omega) w (z := p)
  have ans : w p = 0 := by
    apply hz
    intro q
    let ok := fun z : Fin n → Bool => ∀ i, x z i ≠ q i
    let N := (univ.filter ok).card
    have hN : N = (R-1)^s * c := by
      let e : {z // ok z} ≃ {v : (I → A) × C // (∀ i, v.1 i ≠ q i) ∧ True} :=
        (split f hp).subtypeEquiv (fun z => by simp [ok,x,split_fst])
      rw [show N = Fintype.card {z // ok z} from (Fintype.card_subtype _).symm,
        Fintype.card_congr (e.trans (Equiv.subtypeProdEquivProd
          (p := fun v : I → A => ∀ i, v i ≠ q i) (q := fun _ : C => True))), Fintype.card_prod,
        Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun i v => v ≠ q i)), Fintype.card_pi]
      simp [hA,s,c]
    let tab := fun (u : Fin n) (b : A) => decide (∀ i, r i = u → b ≠ q i)
    have ht (z : Fin n → Bool) : (∀ u, tab u (fun j => z (pos u j)) = true) ↔ ok z := by
      simp only [tab,decide_eq_true_eq]
      constructor
      · exact fun h i => h _ i rfl
      · intro h u i hi
        subst u
        exact h i
    have hE := he tab
    simp only [ht] at hE
    have hd' : 2^n ≤ 2^a * N := by
      rw [hn,hN,← mul_assoc]
      exact Nat.mul_le_mul_right _ (dense_down hr hs hd)
    have hcount := hE hd'
    change (l.filter (fun z => decide (ok z))).length * 2^n = N * l.length at hcount
    rw [hn,hN] at hcount
    have natc : (l.filter (fun z => decide (ok z))).length * R^s = l.length * (R-1)^s :=
      Nat.eq_of_mul_eq_mul_right hc (by simpa [mul_comm,mul_left_comm,mul_assoc] using hcount)
    have hsum : (∑ u : I → A, ∏ i, avoid (u i) (q i)) = ((R-1)^s : ℕ) := by
      rw [← Fintype.prod_sum (fun (i : I) (b : A) => avoid b (q i))]
      have hrow (i : I) : (∑ b : A, avoid b (q i)) = ((R-1 : ℕ) : ℚ) := by
        have hh (b : A) : avoid b (q i) = if b ≠ q i then (1:ℚ) else 0 := by
          by_cases hb : b = q i <;> simp [avoid,hb]
        simp_rw [hh]
        have hc' := Fintype.card_subtype (fun b : A => b ≠ q i)
        rw [neq_card,hA,Finset.card_filter] at hc'
        exact_mod_cast hc'.symm
      simp [hrow,s]
    simp only [w,sub_mul,sum_sub_distrib,← mul_sum,hsum]
    have reorder (u : I → A) : ((l.filter (fun z => decide (x z = u))).length : ℚ) *
        (R^s : ℕ) * (∏ i, avoid (u i) (q i)) =
        ((l.filter (fun z => decide (x z = u))).length * (∏ i, avoid (u i) (q i))) * (R^s : ℕ) := by ring
    simp_rw [reorder, ← sum_mul, summass, avoid_prod]
    have hh := sumind l (fun z => decide (ok z))
    simp only [decide_eq_true_eq] at hh
    rw [hh, sub_eq_zero]
    exact_mod_cast natc
  exact_mod_cast (sub_eq_zero.mp ans : ((l.filter (fun z => decide (x z = p))).length : ℚ) *
    (R^s : ℕ) = l.length)

private abbrev Code (m d : ℕ) (B : Type) :=
  Σ j : Fin (d+1), Σ S : ↥((univ : Finset (Fin m)).powersetCard j), (↥S.val → B)

private def supp {m d : ℕ} {B : Type} (u : Code m d B) := u.2.1.val

private def enc {m d : ℕ} {B : Type} (u : Code m d B) (i : Fin m) : Option B :=
  if hi : i ∈ supp u then some (u.2.2 ⟨i,hi⟩) else none

private theorem supp_card {m d : ℕ} {B : Type} (u : Code m d B) : (supp u).card = u.1 :=
  (mem_powersetCard.mp u.2.1.property).2

private theorem enc_inj {m d : ℕ} {B : Type} : Function.Injective (@enc m d B) := by
  intro u v h
  have memiff (i : Fin m) : i ∈ supp u ↔ i ∈ supp v := by
    have hh := congrFun h i
    by_cases hu : i ∈ supp u <;> by_cases hv : i ∈ supp v <;> simp_all [enc]
  have S : supp u = supp v := Finset.ext memiff
  have J : u.1 = v.1 := Fin.ext (by rw [← supp_card,← supp_card,S])
  rcases u with ⟨j,⟨⟨s,hs⟩,f⟩⟩
  rcases v with ⟨j',⟨⟨s',hs'⟩,g⟩⟩
  change j = j' at J
  subst j'
  change s = s' at S
  subst s'
  have eq : f = g := by
    funext i
    have hh := congrFun h i.val
    simpa [enc,supp,i.property] using hh
  subst g
  rfl

private theorem card_code (m d : ℕ) (B : Type) [Fintype B] :
    Fintype.card (Code m d B) =
      ∑ j ∈ range (d+1), m.choose j * (Fintype.card B)^j := by
  classical
  rw [← Fin.sum_univ_eq_sum_range]
  unfold Code
  simp only [Fintype.card_sigma,Fintype.card_fun,Fintype.card_coe]
  apply sum_congr rfl
  intro j _
  have h (S : ↥((univ : Finset (Fin m)).powersetCard j)) : S.val.card = j :=
    (mem_powersetCard.mp S.property).2
  simp [h,card_powersetCard]

private def leftF {A : Type} [Fintype A] [DecidableEq A] (o : A) :
    Option {x : A // x ≠ o} → A → ℚ
  | none, _ => 1
  | some b, x => (if x = b.val then (Fintype.card A : ℚ) else 0) - 1

private def rightF {A : Type} [DecidableEq A] (o : A) :
    Option {x : A // x ≠ o} → A → ℚ
  | none, _ => 1
  | some b, x => (if x = b.val then 1 else 0) - (if x = o then 1 else 0)

private theorem row_pair {A : Type} [Fintype A] [DecidableEq A] (o : A)
    (b c : Option {x : A // x ≠ o}) :
    (∑ x, leftF o b x * rightF o c x) = (Fintype.card A : ℚ) *
      (if b = c then 1 else 0) := by
  classical
  cases b with
  | none => cases c <;> simp [leftF,rightF,sum_sub_distrib]
  | some b =>
    cases c with
    | none => simp [leftF,rightF,sum_sub_distrib]
    | some c =>
      simp only [leftF,rightF,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib]
      by_cases h : b = c <;> simp_all [Ne.symm b.property, Ne.symm c.property, ← Subtype.ext_iff,eq_comm]

private theorem sparse_bound {W A : Type} [DecidableEq W] [Fintype A] [DecidableEq A]
    (o : A) (m d t : ℕ) (hd : 2*d ≤ t) (l : List W) (hl : 0 < l.length)
    (x : W → Fin m → A)
    (hu : ∀ (S : Finset (Fin m)), S.card ≤ t → ∀ p : S → A,
      (l.filter (fun z => decide ((fun i : S => x z i.val) = p))).length *
        Fintype.card A ^ S.card = l.length) :
    (∑ j ∈ range (d+1), m.choose j * (Fintype.card A-1)^j) ≤ l.toFinset.card := by
  classical
  let B := {b : A // b ≠ o}
  let D := Code m d B
  let L := fun (u : D) (z : W) => ∏ i, leftF o (enc u i) (x z i)
  let H := fun (u : D) (z : W) => ∏ i, rightF o (enc u i) (x z i)
  have pair (u v : D) : (l.map (fun z => L u z * H v z)).sum =
      if u = v then (l.length : ℚ) else 0 := by
    let S := supp u ∪ supp v
    have hS : S.card ≤ t := (card_union_le _ _).trans (by
      rw [supp_card,supp_card]; have := u.1.isLt; have := v.1.isLt; omega)
    let F := fun (i : Fin m) (a : A) => leftF o (enc u i) a * rightF o (enc v i) a
    let proj := fun (z : W) (i : S) => x z i.val
    let V := fun (p : S → A) => ∏ i : S, F i.val (p i)
    have ev (z : W) : V (proj z) = L u z * H v z := by
      change (∏ i : S, F i.val (x z i.val)) = _
      rw [Finset.prod_coe_sort S (fun i => F i (x z i))]
      change _ = (∏ i, leftF o (enc u i) (x z i)) * ∏ i, rightF o (enc v i) (x z i)
      rw [← prod_mul_distrib]
      apply prod_subset (subset_univ _)
      intro i _ hi
      have hh : i ∉ supp u ∧ i ∉ supp v := by simpa [S] using hi
      simp [F,enc,hh.1,hh.2,leftF,rightF]
    let M : ℚ := (Fintype.card A : ℚ)^S.card
    have hm : M ≠ 0 := by
      have : 0 < Fintype.card A := @Fintype.card_pos _ _ ⟨o⟩
      dsimp [M]; positivity
    have flat (p : S → A) : ((l.filter (fun z => decide (proj z = p))).length : ℚ) * M =
        l.length := by dsimp [proj,M]; exact_mod_cast hu S hS p
    have sums : (l.map (fun z => L u z * H v z)).sum * M = l.length * ∑ p, V p := by
      simp_rw [← ev, ← summass, Finset.sum_mul]
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      rw [mul_right_comm,flat]
    have hprod : (∑ p, V p) = M * (if u = v then 1 else 0) := by
      unfold V F
      rw [← Fintype.prod_sum (fun (i : S) (a : A) => leftF o (enc u i.val) a * rightF o (enc v i.val) a)]
      simp_rw [row_pair,prod_mul_distrib,prod_delta]
      have iffuv : (fun i : S => enc u i.val) = (fun i : S => enc v i.val) ↔ u = v := by
        constructor
        · intro h; apply enc_inj; funext i
          by_cases hi : i ∈ S
          · exact congrFun h ⟨i,hi⟩
          · have hh : i ∉ supp u ∧ i ∉ supp v := by simpa [S] using hi
            simp [enc,hh.1,hh.2]
        · rintro rfl; rfl
      simp [iffuv,M]
    rw [hprod] at sums
    apply mul_right_cancel₀ hm
    by_cases h : u = v <;> simpa [h] using sums
  let vec := fun (u : D) (z : ↥l.toFinset) => L u z.val
  have li : LinearIndependent ℚ vec := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg v
    have pt (z : W) (hz : z ∈ l) : ∑ u, g u * L u z = 0 := by
      simpa [vec,Finset.sum_apply] using congrFun hg ⟨z,by simpa using hz⟩
    have comb : (∑ u, g u * (l.map (fun z => L u z * H v z)).sum) = 0 := by
      simp_rw [Finset.sum_list_map_count,Finset.mul_sum]
      rw [sum_comm]
      apply sum_eq_zero
      intro z hz
      have e (u : D) : g u * (l.count z • (L u z * H v z)) =
          g u * L u z * ((l.count z : ℚ) * H v z) := by simp [nsmul_eq_mul]; ring
      simp_rw [e,← sum_mul,pt z (by simpa using hz),zero_mul]
    simpa [pair,mul_ite, Nat.ne_of_gt hl] using comb
  have bound := li.fintype_card_le_finrank
  change Fintype.card (Code m d B) ≤ Module.finrank ℚ (↥l.toFinset → ℚ) at bound
  rw [card_code, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at bound
  simpa only [B,neq_card] using bound

end PEqualNP.Outside.L_lib_405

theorem PEqualNP.Outside.L_lib_405 : (∀ (n k a t : ℕ) (hn : 0 < n), 0 < k → k ≤ n →
  let W := Fin n → Bool
  let Row := (Fin k → Bool) → Bool
  let R := 2 ^ k
  let pos := fun (row : Fin n) (offset : Fin k) =>
    (⟨(row.val + offset.val) % n, Nat.mod_lt _ hn⟩ : Fin n)
  let pass := fun (tab : Fin n → Row) (x : W) =>
    ∀ i : Fin n, tab i (fun j => x (pos i j)) = true
  R ^ t ≤ 2 ^ a * (R - 1) ^ t →
  ∀ sample : List W, 0 < sample.length →
    (∀ tab : Fin n → Row,
      let N := (Finset.univ.filter (pass tab)).card
      2 ^ n ≤ 2 ^ a * N →
        (sample.filter (fun word => decide (pass tab word))).length * 2 ^ n = N * sample.length) →
    (∀ s : ℕ, s ≤ t → ∀ start : Fin s → Fin n,
      Function.Injective (fun h : Fin s × Fin k => pos (start h.1) h.2) →
      ∀ pat : Fin s → Fin k → Bool,
        (sample.filter (fun z => decide (∀ i j, z (pos (start i) j) = pat i j))).length *
          R ^ s = sample.length) ∧
    (∑ j ∈ Finset.range (min (n / k) (t / 2) + 1), Nat.choose (n / k) j * (R - 1) ^ j) ≤
      sample.toFinset.card) := by
  intro n k a t hn hk _ W Row R pos pass hd l hl he
  classical
  constructor
  · intro s hs start hinj pat
    have h := L_lib_405.uniform hk pos hd l he (I := Fin s) (by simpa using hs)
      start hinj pat
    simpa only [funext_iff,Fintype.card_fin,R] using h
  · let m := n / k
    let d := min m (t/2)
    have inside (i : Fin m) (j : Fin k) : k*i.val+j.val < n := by
      have h1 : k*(i.val+1) ≤ k*m := Nat.mul_le_mul_left k i.isLt
      have h2 := Nat.mul_div_le n k
      rw [Nat.mul_add_one] at h1
      dsimp [m] at h1
      omega
    let r := fun (i : Fin m) => (⟨k*i.val,by have := inside i ⟨0,hk⟩; simpa using this⟩ : Fin n)
    have hv (i : Fin m) (j : Fin k) : (pos (r i) j).val = k*i.val+j.val :=
      Nat.mod_eq_of_lt (inside i j)
    have hi : Function.Injective (fun h : Fin m × Fin k => pos (r h.1) h.2) := by
      rintro ⟨i,j⟩ ⟨i',j'⟩ h
      have eq := congrArg Fin.val h
      change (pos (r i) j).val = (pos (r i') j').val at eq
      rw [hv,hv] at eq
      have e1 := congrArg (· / k) eq
      have e2 := congrArg (· % k) eq
      simp only [Nat.mul_add_div hk,Nat.div_eq_of_lt j.isLt,Nat.div_eq_of_lt j'.isLt,
        Nat.add_zero] at e1
      simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt j'.isLt] at e2
      exact Prod.ext (Fin.ext e1) (Fin.ext e2)
    let x := fun (z : W) (i : Fin m) (j : Fin k) => z (pos (r i) j)
    have h := L_lib_405.sparse_bound (fun _ : Fin k => false) m d t (by dsimp [d]; omega) l hl x
    apply (by simpa [Fintype.card_fun,R,d,m] using h : _)
    intro S hs p
    have hsub : Function.Injective (fun h : ↥S × Fin k => pos (r h.1.val) h.2) := by
      intro u v e
      have eq := hi (a₁ := (u.1.val,u.2)) (a₂ := (v.1.val,v.2)) e
      exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (congrArg (Prod.snd (α := Fin m)) eq)
    simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,x] using
      L_lib_405.uniform hk pos hd l he (I := ↥S) (by simpa only [Fintype.card_coe] using hs)
        (fun i => r i.val) hsub p
