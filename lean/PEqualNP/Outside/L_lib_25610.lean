import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25610_aux

private def period (m r n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun j => j % m = r)

private def support (y : ℕ → ℤ) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun j => y j ≠ 0)

private lemma residue_mem {m r n j : ℕ} :
    j ∈ period m r n ↔ j < n ∧ j % m = r := by simp [period]

private lemma support_mem {y : ℕ → ℤ} {n j : ℕ} :
    j ∈ support y n ↔ j < n ∧ y j ≠ 0 := by simp [support]

private lemma shift_sum {M : Type*} [AddCommMonoid M] {n : ℕ}
    (hn : 0 < n) (b : ℕ) (f : ℕ → M) :
    (∑ j ∈ Finset.range n, f ((j+b)%n)) = ∑ j ∈ Finset.range n, f j := by
  have hb : (b+(n-b%n)) ≡ 0 [MOD n] := by
    have he : b%n+(n-b%n) = n := Nat.add_sub_of_le (Nat.mod_lt b hn).le
    apply ((Nat.mod_modEq b n).symm.add_right _).trans
    rw [he]
    exact (dvd_refl n).modEq_zero_nat
  refine Finset.sum_bij' (fun j _ => (j+b)%n) (fun j _ => (j+(n-b%n))%n)
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hn))
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hn)) ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    have hh := (Nat.mod_modEq (j+b) n).add_right (n-b%n)
    change (((j+b)%n)+(n-b%n))%n = (j+b+(n-b%n))%n at hh
    rw [hh, add_assoc]
    have eq := hb.add_left j
    change (j+(b+(n-b%n)))%n = (j+0)%n at eq
    simpa [Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using eq
  · intro j hj
    have hh := (Nat.mod_modEq (j+(n-b%n)) n).add_right b
    change ((j+(n-b%n))%n+b)%n = (j+(n-b%n)+b)%n at hh
    rw [hh, add_assoc, add_comm (n-b%n) b]
    have eq := hb.add_left j
    change (j+(b+(n-b%n)))%n = (j+0)%n at eq
    simpa [Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using eq

private lemma rot_residue {m n j b r : ℕ} (hmn : m ∣ n) (hr : r < m) :
    ((j+b)%n)%m = (r+b)%m ↔ j%m = r := by
  rw [Nat.mod_mod_of_dvd _ hmn]
  change j+b ≡ r+b [MOD m] ↔ _
  rw [Nat.ModEq.add_iff_right (Nat.ModEq.refl b)]
  simp [Nat.ModEq, Nat.mod_eq_of_lt hr]

private lemma row_sum {m n h : ℕ} (hn : 0 < n) (hm : m ∣ n)
    (f : ℕ → ℤ) (W : ℕ → ℤ) {r : ℕ} (hr : r < m) :
    (∑ j ∈ period m r n, ∑ b ∈ Finset.range h, W b * f ((j+b)%n)) =
      ∑ a ∈ Finset.range n, f a * ∑ b ∈ (Finset.range h).filter
        (fun b => (r+b)%m = a%m), W b := by
  classical
  calc
    _ = ∑ b ∈ Finset.range h, W b * ∑ j ∈ period m r n, f ((j+b)%n) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = ∑ b ∈ Finset.range h, W b * ∑ a ∈ period m ((r+b)%m) n, f a := by
      apply Finset.sum_congr rfl
      intro b hb
      congr 1
      simp only [period, Finset.sum_filter]
      rw [← shift_sum hn b (fun a => if a%m = (r+b)%m then f a else 0)]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [rot_residue hm hr]
    _ = _ := by
      simp only [period, Finset.sum_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      by_cases e : (r+b)%m = a%m
      · simp only [e, ite_true, mul_comm]
      · have e' : a%m ≠ (r+b)%m := Ne.symm e
        simp [e,e']

private lemma square_mul_iff {K : Type*} [Field K] {x : K} (hx : x ≠ 0) (y : K) :
    IsSquare (x^2*y) ↔ IsSquare y := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z/x, ?_⟩
    apply (mul_right_cancel₀ (pow_ne_zero 2 hx) : _ → _)
    calc
      y*x^2 = z*z := by rw [mul_comm, hz]
      _ = (z/x)*(z/x)*x^2 := by field_simp
  · rintro ⟨z, rfl⟩
    exact ⟨x*z, by ring⟩

private lemma pow_frob {K : Type*} [Field K] [Fintype K] {s : ℕ}
    (hv : Fintype.card K = s^2) :
    ∃ F : K →+* K, ∀ x, F x = x^s := by
  obtain ⟨p, hpK, e, hp, he⟩ := FiniteField.card' K
  letI : CharP K p := hpK
  letI : Fact p.Prime := ⟨hp⟩
  have hd : s ∣ p^(e : ℕ) := by rw [← he, hv, pow_two]; exact dvd_mul_right _ _
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).mp hd
  exact ⟨iterateFrobenius K p a, fun x => by rw [iterateFrobenius_def, ha]⟩

private lemma pow_period {K : Type*} [Field K] [Fintype K] {g : K} (hg : g ≠ 0)
    (hg' : ∀ x : K, x ≠ 0 → ∃ e < Fintype.card K-1, g^e = x) {u v : ℕ} :
    g^u = g^v ↔ u ≡ v [MOD Fintype.card K-1] := by
  classical
  let G := Units.mk0 g hg
  have order : orderOf G = Fintype.card K-1 := by
    rw [← Fintype.card_units, ← Nat.card_eq_fintype_card]
    apply orderOf_eq_card_of_forall_mem_powers
    intro x
    obtain ⟨e, -, he⟩ := hg' x x.ne_zero
    exact ⟨e, Units.ext he⟩
  rw [← order, ← IsOfFinOrder.pow_eq_pow_iff_modEq (isOfFinOrder_of_finite G)]
  exact ⟨fun h => Units.ext (by exact h), fun h => congrArg Units.val h⟩

private lemma residue_count {m n r : ℕ} (hm : 0 < m) (hr : r < m) :
    (period m r (m*n)).card = n := by
  classical
  refine (Finset.card_bij (t := Finset.range n) (fun j _ => j/m) ?_ ?_ ?_).trans
    (Finset.card_range n)
  · intro j hj
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).2
      (by simpa [mul_comm] using (residue_mem.mp hj).1))
  · intro a ha b hb e
    have ra := (residue_mem.mp ha).2
    have rb := (residue_mem.mp hb).2
    have hpa := Nat.mod_add_div a m
    have hpb := Nat.mod_add_div b m
    rw [ra,rb,e] at *
    omega
  · intro q hq
    have hqn := Finset.mem_range.mp hq
    have hh : m*q+m ≤ m*n := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left m (by omega)
    have hlt : r+m*q < m*n := by omega
    refine ⟨r+m*q, residue_mem.mpr ⟨hlt, by simp [Nat.mod_eq_of_lt hr]⟩, ?_⟩
    rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hr, zero_add]

private noncomputable def winWeight {K : Type*} [Field K] (g : K) (b : ℕ) : ℤ :=
  @ite ℤ (¬ IsSquare (1-g^(2*b))) (Classical.propDecidable _) 1 0

private lemma pow_twice {K : Type*} [Field K] {g : K} {n : ℕ}
    (hg : g^(2*n)=1) {a b : ℕ} (e : a ≡ b [MOD n]) :
    g^(2*a)=g^(2*b) := pow_eq_pow_of_modEq (e.mul_left' 2) hg

private lemma square_pow {K : Type*} [Field K] [Fintype K] {g : K} (hg : g ≠ 0)
    (gen : ∀ x : K, x ≠ 0 → ∃ e < Fintype.card K-1, g^e = x)
    {h : ℕ} (hh : Fintype.card K-1=2*h) (e : ℕ) :
    IsSquare (g^e) ↔ 2 ∣ e := by
  constructor
  · rintro ⟨x, hx⟩
    have hxn : x ≠ 0 := by
      rintro rfl
      exact pow_ne_zero e hg (by simpa using hx)
    obtain ⟨a,-,ha⟩ := gen x hxn
    rw [← ha, ← pow_add] at hx
    exact Nat.modEq_zero_iff_dvd.mp
      (((pow_period hg gen).mp hx).of_dvd (by rw [hh]; exact dvd_mul_right _ _) |>.trans
        ((even_iff_two_dvd.mp ⟨a,rfl⟩ : 2 ∣ a+a).modEq_zero_nat))
  · rintro ⟨a,rfl⟩
    exact ⟨g^a, by rw [two_mul, pow_add]⟩

private lemma projective {K : Type*} [Field K] [Fintype K] {g : K} (hg : g ≠ 0)
    (gen : ∀ x : K, x ≠ 0 → ∃ e < Fintype.card K-1, g^e = x)
    {s l : ℕ} (hs : 1 < s) (hc : Fintype.card K-1=(2*l)*(s-1))
    (F : K →+* K) (hf : ∀ x, F x=x^s) (a b : ℕ) :
    F (g^a)*g^b=F (g^b)*g^a ↔ a % (2*l)=b % (2*l) := by
  wlog hab : a ≤ b generalizing a b
  · have e := this b a (by omega)
    constructor
    · intro h
      exact (e.mp h.symm).symm
    · intro h
      exact (e.mpr h.symm).symm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [hf, hf, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, pow_period hg gen, hc]
  have r₁ : a*s+(a+k) = (a*s+a)+k := by omega
  have r₂ : (a+k)*s+a = (a*s+a)+(k*s) := by rw [Nat.add_mul]; ac_rfl
  rw [r₁,r₂,Nat.ModEq.add_iff_left (Nat.ModEq.refl _)]
  change k ≡ k*s [MOD (2*l)*(s-1)] ↔ a ≡ a+k [MOD 2*l]
  have eq : (a ≡ a+k [MOD 2*l]) ↔ 0 ≡ k [MOD 2*l] := by
    simpa only [Nat.add_zero] using
      (Nat.ModEq.add_iff_left (n:=2*l) (c:=0) (d:=k) (Nat.ModEq.refl a))
  rw [eq]
  have hk : k ≤ k*s := by simpa using Nat.mul_le_mul_left k (show 1 ≤ s by omega)
  rw [Nat.modEq_iff_dvd' hk, Nat.modEq_iff_dvd' (Nat.zero_le k), Nat.sub_zero,
    ← Nat.mul_sub_one, mul_comm (2*l) (s-1), mul_comm k (s-1),
    Nat.mul_dvd_mul_iff_left (by omega : 0 < s-1)]

private lemma fixed_square {K : Type*} [Field K] [Fintype K] {g : K} (hg : g ≠ 0)
    (gen : ∀ x : K, x ≠ 0 → ∃ e < Fintype.card K-1, g^e = x)
    {s l h : ℕ} (hs : 1 < s) (hc : Fintype.card K-1=(2*l)*(s-1))
    (hh : Fintype.card K-1=2*h) (F : K →+* K) (hf : ∀ x, F x=x^s)
    {x : K} (hx : F x=x) : IsSquare x := by
  by_cases hxn : x = 0
  · simp [hxn]
  obtain ⟨e,-,rfl⟩ := gen x hxn
  apply (square_pow hg gen hh _).2
  apply (dvd_mul_right 2 l).trans
  apply Nat.dvd_of_mod_eq_zero
  apply (projective hg gen hs hc F hf e 0).1
  simpa using hx

private lemma weight_rot {K : Type*} [Field K] {g : K} (hg : g ≠ 0)
    {h : ℕ} (hh : 0 < h) (hpow : g^(2*h)=1) (f : ℕ → ℤ) {j : ℕ} :
    letI : ∀ q : Prop, Decidable q := Classical.propDecidable
    (∑ a ∈ (Finset.range h).filter (fun a => ¬ IsSquare (g^(2*j)-g^(2*a))), f a) =
    ∑ b ∈ Finset.range h, winWeight g b * f ((j+b)%h) := by
  classical
  rw [Finset.sum_filter, ← shift_sum hh j]
  apply Finset.sum_congr rfl
  intro b hb
  change @ite ℤ (¬IsSquare (g^(2*j)-g^(2*((b+j)%h)))) (Classical.propDecidable _)
    (f ((b+j)%h)) 0 = _
  have hp : g^(2*((b+j)%h))=g^(2*(j+b)) :=
    pow_twice hpow (by simpa only [Nat.add_comm] using Nat.mod_modEq (b+j) h)
  simp only [hp, Nat.mul_add, pow_add]
  have eq : g^(2*j)-g^(2*j)*g^(2*b) = (g^j)^2*(1-g^(2*b)) := by
    rw [← pow_mul, Nat.mul_comm j 2, mul_sub, mul_one]
  by_cases hs : IsSquare (1-g^(2*b))
  · have ht : IsSquare (g^(2*j)-g^(2*j)*g^(2*b)) :=
      eq ▸ (square_mul_iff (pow_ne_zero _ hg) _).2 hs
    simp [winWeight, hs, ht, Nat.add_comm]
  · have ht : ¬IsSquare (g^(2*j)-g^(2*j)*g^(2*b)) := by
      rw [eq, square_mul_iff (pow_ne_zero _ hg)]
      exact hs
    simp [winWeight, hs, ht, Nat.add_comm]

private lemma even_weight {K : Type*} [Field K] [Fintype K] {g : K} (hg : g ≠ 0)
    (gen : ∀ x : K, x ≠ 0 → ∃ e < Fintype.card K-1, g^e = x)
    {s l h d r : ℕ} (hs : 1 < s) (hpos : 0 < h) (hdh : d ∣ h) (hds : d ∣ s-1)
    (hc : Fintype.card K-1=(2*l)*(s-1)) (hh : Fintype.card K-1=2*h)
    (hv : Fintype.card K=s^2) (F : K →+* K) (hf : ∀ x, F x=x^s) :
    (2 : ℤ) ∣ ∑ b ∈ period d r h, winWeight g b := by
  classical
  have hpow : g^(2*h)=1 := hh ▸ FiniteField.pow_card_sub_one_eq_one g hg
  have F2 (x : K) : F (F x)=x := by
    rw [hf, hf, ← pow_mul, ← pow_two, ← hv]
    exact FiniteField.pow_card x
  let rot := fun b : ℕ => (s*b)%h
  have rp (b : ℕ) : g^(2*rot b)=F (g^(2*b)) := by
    rw [hf, ← pow_mul, show (2*b)*s=2*(s*b) by ac_rfl]
    exact pow_twice hpow (Nat.mod_modEq _ _)
  have rotrot (b : ℕ) (hb : b < h) : rot (rot b)=b := by
    have eq := (pow_period hg gen).mp ((rp _).trans ((congrArg F (rp b)).trans (F2 _)))
    rw [hh] at eq
    have e' := Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) eq
    change rot (rot b)%h=b%h at e'
    rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ hpos),Nat.mod_eq_of_lt hb] at e'
  have rot_mem (b : ℕ) (hb : b ∈ period d r h) : rot b ∈ period d r h := by
    have ds : s ≡ 1 [MOD d] := (Nat.modEq_iff_dvd' (by omega : 1 ≤ s)).2 hds |>.symm
    have es := (((Nat.mod_modEq (s*b) h).of_dvd hdh).trans (ds.mul_right b))
    change rot b%d=(1*b)%d at es
    exact residue_mem.mpr ⟨Nat.mod_lt _ hpos, by simpa [es] using (residue_mem.mp hb).2⟩
  have eqw (b : ℕ) : winWeight g (rot b)=winWeight g b := by
    have eqF : 1-g^(2*rot b)=F (1-g^(2*b)) := by rw [rp, map_sub, map_one]
    have sq (x : K) : IsSquare (F x) ↔ IsSquare x := by
      constructor
      · rintro ⟨y,hy⟩
        exact ⟨F y, by rw [← map_mul, ← hy, F2]⟩
      · rintro ⟨y,rfl⟩
        exact ⟨F y,map_mul F _ _⟩
    have e := sq (1-g^(2*b))
    rw [← eqF] at e
    simp [winWeight, e]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  push_cast
  refine Finset.sum_involution (fun b _ => rot b) ?_ ?_ rot_mem
    (fun b hb => rotrot b (residue_mem.mp hb).1)
  · intro b hb
    simp only [eqw]
    by_cases hsq : IsSquare (1-g^(2*b))
    · simp [winWeight,hsq]
    · simpa [winWeight,hsq] using (show (1 : ZMod 2)+1=0 by decide)
  · intro b hb hn eq
    have hf' : F (1-g^(2*b))=1-g^(2*b) := by
      rw [map_sub, map_one, ← rp, eq]
    have hsq := fixed_square hg gen hs hc hh F hf hf'
    exact hn (by simp [winWeight,hsq])

private lemma column_weight {K : Type*} [Field K] [Fintype K] {g : K} (hg : g ≠ 0)
    (gen : ∀ x : K, x ≠ 0 → ∃ e < Fintype.card K-1, g^e = x)
    {s l h c : ℕ} (hs : 1 < s) (hl : 0 < l) (hc : c < l)
    (hm : Fintype.card K-1=(2*l)*(s-1)) (hh : Fintype.card K-1=2*h)
    (hlh : h=l*(s-1)) (hls : s+1=2*l) (F : K →+* K) (hf : ∀ x, F x=x^s) :
    (l : ℤ) ∣ ∑ b ∈ period l c h, winWeight g b := by
  classical
  let A := fun b : ℕ => g^(2*b)
  have align (a b : ℕ) : F (A a)*A b=F (A b)*A a ↔ a%l=b%l := by
    rw [show A a=g^(2*a) by rfl,show A b=g^(2*b) by rfl,
      projective hg gen hs hm F hf, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
    omega
  have fixed (b : ℕ) : F (A b)=A b ↔ b%l=0 := by
    simpa only [A, mul_zero, pow_zero, map_one, mul_one, one_mul, Nat.zero_mod] using align b 0
  by_cases hcz : c=0
  · suffices eq : (∑ b ∈ period l c h, winWeight g b)=0 by rw [eq]; exact dvd_zero _
    apply Finset.sum_eq_zero
    intro b hb
    have hx : F (1-A b)=1-A b := by
      rw [map_sub, map_one, (fixed b).2 ((residue_mem.mp hb).2.trans hcz)]
    have hsq := fixed_square hg gen hs hm hh F hf hx
    simpa [winWeight,A] using hsq
  let S := period l c h
  have nz (b : ℕ) (hb : b ∈ S) : 1-A b ≠ 0 := by
    rintro eq
    have e : A b = 1 := (sub_eq_zero.mp eq).symm
    exact hcz ((residue_mem.mp hb).2.symm.trans ((fixed b).1 (by simp [e])))
  let exponent : (b : ℕ) → b ∈ S → ℕ := fun b hb => (gen (1-A b) (nz b hb)).choose
  have exp_spec (b : ℕ) (hb : b ∈ S) : g^(exponent b hb)=1-A b :=
    (gen (1-A b) (nz b hb)).choose_spec.2
  let dir := fun b hb => exponent b hb % (2*l)
  let R := ((Finset.range (2*l)).erase 0).erase (2*c)
  have diff (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S) :
      F (A a)*A b=F (A b)*A a :=
    (align _ _).2 ((residue_mem.mp ha).2.trans (residue_mem.mp hb).2.symm)
  have same_dir (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S) (eq : dir a ha=dir b hb) : a=b := by
    have e₁ := (projective hg gen hs hm F hf _ _).2 eq
    rw [exp_spec a ha, exp_spec b hb, map_sub, map_sub, map_one] at e₁
    have e₂ := diff a b ha hb
    have e₃ : F (A a)-A a=F (A b)-A b := by linear_combination e₂-e₁
    have e₄ : (F (A a)-A a)*(A b-A a)=0 := by linear_combination e₂-A a*e₃
    obtain h' | h' := mul_eq_zero.mp e₄
    · exact False.elim (hcz ((residue_mem.mp ha).2.symm.trans ((fixed a).1 (sub_eq_zero.mp h'))))
    · have eq := (pow_period hg gen).mp (sub_eq_zero.mp h')
      rw [hh] at eq
      have eq' := Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) eq
      change b%h=a%h at eq'
      rw [Nat.mod_eq_of_lt (residue_mem.mp hb).1,Nat.mod_eq_of_lt (residue_mem.mp ha).1] at eq'
      exact eq'.symm
  have lands (b : ℕ) (hb : b ∈ S) : dir b hb ∈ R := by
    have lt : dir b hb < 2*l := Nat.mod_lt _ (by omega)
    have nzero : dir b hb ≠ 0 := by
      intro eq
      have eq' := (projective hg gen hs hm F hf (exponent b hb) 0).2 (by simpa [dir] using eq)
      rw [exp_spec b hb, pow_zero, map_one, mul_one, one_mul, map_sub, map_one] at eq'
      have hf' : F (A b)=A b := by linear_combination -eq'
      exact hcz ((residue_mem.mp hb).2.symm.trans ((fixed b).1 hf'))
    have not_c : dir b hb ≠ 2*c := by
      intro eq
      have eqc : (2*b)%(2*l)=2*c := by
        rw [Nat.mul_mod_mul_left, (residue_mem.mp hb).2]
      have eq' := (projective hg gen hs hm F hf (exponent b hb) (2*b)).2 (eq.trans eqc.symm)
      rw [exp_spec b hb] at eq'
      change F (1-A b)*A b=F (A b)*(1-A b) at eq'
      rw [map_sub, map_one] at eq'
      have hf' : F (A b)=A b := by linear_combination -eq'
      exact hcz ((residue_mem.mp hb).2.symm.trans ((fixed b).1 hf'))
    exact Finset.mem_erase.mpr ⟨not_c,Finset.mem_erase.mpr ⟨nzero,Finset.mem_range.mpr lt⟩⟩
  have card_eq : S.card=R.card := by
    have hm0 : 0 ∈ Finset.range (2*l) := Finset.mem_range.mpr (by omega)
    have hmc : 2*c ∈ (Finset.range (2*l)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega,Finset.mem_range.mpr (by omega)⟩
    change (period l c h).card=((Finset.range (2*l)).erase 0 |>.erase (2*c)).card
    rw [hlh, residue_count hl hc, Finset.card_erase_of_mem hmc,
      Finset.card_erase_of_mem hm0, Finset.card_range]
    omega
  have onto (e : ℕ) (he : e ∈ R) : ∃ b, ∃ hb : b ∈ S, dir b hb=e := by
    let f : S → R := fun b => ⟨dir b b.prop,lands b b.prop⟩
    have hfi : Function.Injective f := fun a b eq =>
      Subtype.ext (same_dir a b a.prop b.prop (congrArg Subtype.val eq))
    have hfc : Nat.card R ≤ Nat.card S := by simpa [Nat.card_eq_fintype_card] using card_eq.ge
    obtain ⟨⟨b,hb⟩,heq⟩ := (hfi.bijective_of_nat_card_le hfc).2 ⟨e,he⟩
    exact ⟨b,hb,congrArg Subtype.val heq⟩
  have match_weight (b : ℕ) (hb : b ∈ S) :
      winWeight g b=(if 2 ∣ dir b hb then 0 else 1) := by
    have ee : 2 ∣ dir b hb ↔ 2 ∣ exponent b hb := by
      have eq := (Nat.mod_modEq (exponent b hb) (2*l)).of_dvd (dvd_mul_right 2 l)
      change (dir b hb)%2=(exponent b hb)%2 at eq
      simp only [Nat.dvd_iff_mod_eq_zero,eq]
    have sq : IsSquare (1-A b) ↔ 2 ∣ exponent b hb :=
      exp_spec b hb ▸ square_pow hg gen hh _
    by_cases hd : 2 ∣ exponent b hb
    · have hh' := sq.mpr hd
      simp [winWeight, ← show A b=g^(2*b) by rfl, hh',ee.mpr hd]
    · have hh' : ¬ IsSquare (1-A b) := fun h => hd (sq.mp h)
      simp [winWeight, ← show A b=g^(2*b) by rfl, hh', mt ee.mp hd]
  have sum_eq : (∑ b ∈ S, winWeight g b)=∑ e ∈ R, if 2 ∣ e then (0 : ℤ) else 1 :=
    Finset.sum_bij dir lands (fun a ha b hb => same_dir a b ha hb) onto match_weight
  have weights : (∑ e ∈ R, if 2 ∣ e then (0 : ℤ) else 1) =
      ∑ e ∈ Finset.range (2*l), if 2 ∣ e then (0 : ℤ) else 1 := by
    apply Finset.sum_subset
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    intro e he hn
    have e0 : e=0 ∨ e=2*c := by
      by_contra! hh'
      exact hn (Finset.mem_erase.mpr ⟨hh'.2, Finset.mem_erase.mpr ⟨hh'.1,he⟩⟩)
    rcases e0 with rfl | rfl <;> simp
  rw [sum_eq,weights]
  have eq (q : ℕ) : (∑ e ∈ Finset.range (2*q), if 2 ∣ e then (0 : ℤ) else 1) = q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 2*(q+1)=2*q+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih]
      have me : ¬ 2 ∣ (2*q+1) := by omega
      simp [me]
  rw [eq]

private lemma parity_sum {n m : ℕ} (y : ℕ → ℤ) (hy : ∀ j < n, (y j).natAbs ≤ 1)
    {r : ℕ} (h : (2 : ℤ) ∣ ∑ j ∈ period m r n, y j) :
    Even (((support y n).filter (fun j => j%m = r)).card) := by
  classical
  apply ZMod.natCast_eq_zero_iff_even.mp
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ j ∈ period m r n, y j) 2).mpr h
  push_cast at hz
  have hoc : ((support y n).filter (fun j => j%m = r)) =
      (period m r n).filter (fun j => y j ≠ 0) := by
    ext j
    simp only [Finset.mem_filter, support_mem, residue_mem]
    tauto
  rw [hoc, Finset.card_filter, Nat.cast_sum]
  convert hz using 1
  apply Finset.sum_congr rfl
  intro j hj
  have hbound := hy j (residue_mem.mp hj).1
  have hs : y j = -1 ∨ y j = 0 ∨ y j = 1 := by omega
  obtain he | he | he := hs
  · rw [he]
    norm_num
    decide
  · simp [he]
  · simp [he]

private lemma independent_grid {n d l : ℕ} (hd : 0 < d) (hl : 0 < l)
    (inj : ∀ a < n, ∀ b < n, a%d=b%d → a%l=b%l → a=b)
    (y : ℕ → ℤ) (he : ∀ r < d,
      Even (((support y n).filter (fun j => j%d=r)).card))
    (hz : ∀ r < l, (∑ j ∈ period l r n, y j) = 0) :
    ((support y n).Nonempty → 4 ≤ (support y n).card) ∧
      ((support y n).card = 4 → ∃ i < d, ∃ i' < d, ∃ z < l, ∃ z' < l,
        i ≠ i' ∧ z ≠ z' ∧ ∀ j < n, j ∈ support y n ↔
          (j%d=i ∨ j%d=i') ∧ (j%l=z ∨ j%l=z')) := by
  classical
  let U := support y n
  have data (a : ℕ) (ha : a ∈ U) := support_mem.mp ha
  have row (a : ℕ) (ha : a ∈ U) : ∃ b ∈ U, a ≠ b ∧ a%d=b%d := by
    let R := U.filter (fun j => j%d=a%d)
    have hm : a ∈ R := Finset.mem_filter.mpr ⟨ha,rfl⟩
    have hp := Finset.card_pos.mpr ⟨a,hm⟩
    obtain ⟨q,hq⟩ := he _ (Nat.mod_lt a hd)
    change R.card = q+q at hq
    obtain ⟨b,hb⟩ : (R.erase a).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hm]
      omega
    obtain ⟨hb',hbR⟩ := Finset.mem_erase.mp hb
    obtain ⟨hbU, eq⟩ := Finset.mem_filter.mp hbR
    exact ⟨b,hbU,hb'.symm,eq.symm⟩
  have col (a : ℕ) (ha : a ∈ U) : ∃ b ∈ U, a ≠ b ∧ a%l=b%l := by
    by_contra! hn
    have hz' := hz _ (Nat.mod_lt a hl)
    have hsub : {a} ⊆ period l (a%l) n := Finset.singleton_subset_iff.mpr
      (residue_mem.mpr ⟨(data a ha).1,rfl⟩)
    have eq : (∑ j ∈ {a}, y j) = ∑ j ∈ period l (a%l) n, y j := by
      refine Finset.sum_subset hsub (fun b hb hba => ?_)
      obtain ⟨hbn,hh⟩ := residue_mem.mp hb
      by_contra hne
      have ne : a ≠ b := fun h => hba (Finset.mem_singleton.mpr h.symm)
      exact hn b (support_mem.mpr ⟨hbn,hne⟩) ne hh.symm
    rw [hz', Finset.sum_singleton] at eq
    exact (data a ha).2 eq
  have four (a : ℕ) (ha : a ∈ U) :
      ∃ b ∈ U, ∃ c ∈ U, ∃ e ∈ U, a%d=b%d ∧ a%l=c%l ∧ c%d=e%d ∧
        a%d≠c%d ∧ a%l≠b%l ∧ c%l≠e%l ∧
        ({a,b,c,e} : Finset ℕ).card = 4 ∧ ({a,b,c,e} : Finset ℕ) ⊆ U := by
    obtain ⟨b,hb,hab,hrab⟩ := row a ha
    obtain ⟨c,hc,hac,hcac⟩ := col a ha
    obtain ⟨e,he,hce,hrce⟩ := row c hc
    have hrac : a%d≠c%d := fun hh => hac (inj a (data a ha).1 c (data c hc).1 hh hcac)
    have hcab : a%l≠b%l := fun hh => hab (inj a (data a ha).1 b (data b hb).1 hrab hh)
    have hcce : c%l≠e%l := fun hh => hce (inj c (data c hc).1 e (data e he).1 hrce hh)
    have hae : a ≠ e := fun h => hrac ((congrArg (·%d) h).trans hrce.symm)
    have hbc : b ≠ c := fun h => hrac (hrab.trans (congrArg (·%d) h))
    have hbe : b ≠ e := fun h => hrac (hrab.trans ((congrArg (·%d) h).trans hrce.symm))
    exact ⟨b,hb,c,hc,e,he,hrab,hcac,hrce,hrac,hcab,hcce,
      by simp [hab,hac,hae,hbc,hbe,hce], by simp [Finset.insert_subset_iff,ha,hb,hc,he]⟩
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,c,_,e,_,_,_,_,_,_,_,hcard,hsub⟩ := four a ha
    exact hcard ▸ Finset.card_le_card hsub
  · intro hu
    change U.card = 4 at hu
    obtain ⟨a,ha⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b,hb,c,hc,e,hee,hrab,hcac,hrce,hrac,hcab,hcce,hcard,hsub⟩ := four a ha
    have exactU : ({a,b,c,e} : Finset ℕ) = U :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard,hu])
    obtain ⟨e',he',hbe',hcol⟩ := col b hb
    have hem := he'
    rw [← exactU] at hem
    have hee' : e'=e := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hem
      rcases hem with ea | eb | ec | ee
      · exact False.elim (hcab (ea ▸ hcol.symm))
      · exact False.elim (hbe' eb.symm)
      · exact False.elim (hcab (hcac.trans (ec ▸ hcol.symm)))
      · exact ee
    have hcbe : b%l=e%l := hee' ▸ hcol
    refine ⟨a%d,Nat.mod_lt _ hd,c%d,Nat.mod_lt _ hd,a%l,Nat.mod_lt _ hl,
      b%l,Nat.mod_lt _ hl,hrac,hcab,?_⟩
    intro j hj
    change j ∈ U ↔ _
    constructor
    · rw [← exactU]
      intro hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl
      · exact ⟨Or.inl rfl,Or.inl rfl⟩
      · exact ⟨Or.inl hrab.symm,Or.inr rfl⟩
      · exact ⟨Or.inr rfl,Or.inl hcac.symm⟩
      · exact ⟨Or.inr hrce.symm,Or.inr hcbe.symm⟩
    · rintro ⟨hrow,hcol'⟩
      rcases hrow with hr | hr <;> rcases hcol' with hz | hz
      · exact inj j hj a (data a ha).1 hr hz ▸ ha
      · exact inj j hj b (data b hb).1 (hr.trans hrab) hz ▸ hb
      · exact inj j hj c (data c hc).1 hr (hz.trans hcac) ▸ hc
      · exact inj j hj e (data e hee).1 (hr.trans hrce) (hz.trans hcbe) ▸ hee

end PEqualNP.Outside.L_lib_25610_aux

theorem PEqualNP.Outside.L_lib_25610 :
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
let v := Fintype.card K
  ∀ s : Nat, 5 ≤ s → Odd s → v = s^2 →
∀ g : K, g ≠ 0 → (∀ t : K, t ≠ 0 → ∃ e < v-1, g^e = t) →
letI : ∀ q : Prop, Decidable q := Classical.propDecidable
  let h := (v-1)/2
  let win := fun (j : Nat) => (Finset.range h).filter (fun a =>
  ¬IsSquare (g^(2*j)-g^(2*a)))
  let A := fun (f : Nat → ℤ) (j : Nat) => ∑ a ∈ win j, f a
  let lines := (s+1)/2
  ∀ t : Nat, 0 < t → t ∣ s-1 → Nat.gcd (s-1) lines ∣ t →
 let N := h/t
 let d := Nat.gcd N (s-1)
 ∀ f : Nat → ℤ, (∀ j < h, f j = f (j % N)) →
 let y := A f
 let U := (Finset.range N).filter (fun j => y j ≠ 0)
 (∀ j < h, (y j).natAbs ≤ 1) →
 (∀ r < d, Even ((U.filter (fun j => j % d = r)).card)) ∧
 (U.card < lines / Nat.gcd t lines →
   (∀ r < lines, (∑ j ∈ (Finset.range N).filter (fun j => j % lines = r), y j) = 0) ∧
   (U.Nonempty → 4 ≤ U.card) ∧
   (U.card = 4 → ∃ i < d, ∃ i' < d, ∃ z < lines, ∃ z' < lines,
     i ≠ i' ∧ z ≠ z' ∧ ∀ j < N, j ∈ U ↔
       (j % d = i ∨ j % d = i') ∧ (j % lines = z ∨ j % lines = z'))) := by
  open PEqualNP.Outside.L_lib_25610_aux in
  intro K _ _ _ v s hs ho hv g hg gen h win A l t ht htd hgt N d f hf y U hy
  classical
  have hls : s+1=2*l := by
    obtain ⟨k,hk⟩ := ho
    dsimp only [l]
    omega
  have hl : 0 < l := by omega
  have hc : Fintype.card K-1=(2*l)*(s-1) := by
    rw [← hls]
    dsimp only [v] at hv
    rw [hv]
    have e : s^2 = (s+1)*(s-1)+1 := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1 ≤ s by omega)
      rw [hj, show 1+j-1=j by omega]
      ring
    omega
  have hh : Fintype.card K-1=2*h := by
    change Fintype.card K-1=2*((Fintype.card K-1)/2)
    rw [hc, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hhl : h=l*(s-1) := by
    rw [hc,mul_assoc] at hh
    omega
  have hpos : 0 < h := by rw [hhl]; exact Nat.mul_pos hl (by omega)
  have htd' := htd
  obtain ⟨a,ha⟩ := htd
  have hap : 0 < a := by
    by_contra! hn
    have hz : a=0 := by omega
    simp [hz] at ha
    omega
  have hhta : h=t*(l*a) := by rw [hhl,ha]; ac_rfl
  have hNa : N=l*a := by
    change h/t=l*a
    rw [hhta,Nat.mul_div_cancel_left _ ht]
  have hN : 0 < N := by rw [hNa]; positivity
  have hlN : l ∣ N := ⟨a,hNa⟩
  have hNh : N ∣ h := by
    refine ⟨t,?_⟩
    rw [hNa,hhta,mul_comm t]
  have hNle : N ≤ h := Nat.le_of_dvd hpos hNh
  have hdN : d ∣ N := Nat.gcd_dvd_left _ _
  have hds : d ∣ s-1 := Nat.gcd_dvd_right _ _
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hN
  have hd' : d=a*Nat.gcd l t := by
    change Nat.gcd N (s-1)=_
    rw [hNa,ha,mul_comm l a,mul_comm t a,Nat.gcd_mul_left]
  have hdL : N ∣ Nat.lcm d l := by
    change Nat.gcd (s-1) l ∣ t at hgt
    have core : Nat.lcm d l = N := by
      have e : Nat.gcd (s-1) l = Nat.gcd d l := by
        change Nat.gcd (s-1) l=Nat.gcd (Nat.gcd N (s-1)) l
        rw [Nat.gcd_comm N, Nat.gcd_assoc, Nat.gcd_eq_right hlN]
      have gt : Nat.gcd (s-1) l = Nat.gcd t l := by
        apply Nat.dvd_antisymm
        · apply Nat.dvd_gcd hgt (Nat.gcd_dvd_right _ _)
        · apply Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans htd') (Nat.gcd_dvd_right _ _)
      have eq : Nat.gcd d l * Nat.lcm d l = Nat.gcd d l * N := by
        rw [Nat.gcd_mul_lcm,← e,gt,hd',hNa,Nat.gcd_comm l t]
        ac_rfl
      exact Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left l hd) eq
    rw [core]
  have grid (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < N)
      (hr : i%d=j%d) (hc' : i%l=j%l) : i=j := by
    have h := (Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨hr,hc'⟩).of_dvd hdL
    change i%N=j%N at h
    rwa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at h
  obtain ⟨F,hF⟩ := pow_frob hv
  have hpow : g^(2*h)=1 := hh ▸ FiniteField.pow_card_sub_one_eq_one g hg
  have form (j : ℕ) :
      y j = ∑ b ∈ Finset.range h, winWeight g b * f ((j+b)%N) := by
    have eq := weight_rot hg hpos hpow f (j:=j)
    have he : (win j)=@Finset.filter ℕ (fun a => ¬IsSquare (g^(2*j)-g^(2*a)))
        (fun _ => Classical.propDecidable _) (Finset.range h) := by
      ext b
      simp only [win,Finset.mem_filter]
    change (∑ a ∈ win j, f a)=_
    rw [he,eq]
    apply Finset.sum_congr rfl
    intro b hb
    rw [hf _ (Nat.mod_lt _ hpos),Nat.mod_mod_of_dvd _ hNh]
  have aggregated {m r : ℕ} (hm : m ∣ N) (hr : r < m) (B : ℤ)
      (hB : ∀ c < m, B ∣ ∑ b ∈ period m c h, winWeight g b) :
      B ∣ ∑ j ∈ period m r N, y j := by
    have hmpos : 0 < m := by omega
    simp_rw [form]
    rw [row_sum hN hm f (winWeight g) hr]
    apply Finset.dvd_sum
    intro j hj
    have eq : (Finset.range h).filter (fun b => (r+b)%m=j%m) =
        period m ((j+m-r)%m) h := by
      have ht' : r+(j+m-r)=j+m := Nat.add_sub_of_le (by omega)
      ext b
      simp only [Finset.mem_filter,residue_mem,Finset.mem_range]
      apply and_congr_right
      intro _
      change r+b ≡ j [MOD m] ↔ _
      have eq : r+(j+m-r) ≡ j [MOD m] := by
        rw [ht']
        exact Nat.add_modulus_modEq_iff.mpr (Nat.ModEq.refl j)
      trans r+b ≡ r+(j+m-r) [MOD m]
      · exact ⟨fun h => h.trans eq.symm, fun h => h.trans eq⟩
      · exact Nat.ModEq.add_iff_left (Nat.ModEq.refl r)
    rw [eq]
    exact dvd_mul_of_dvd_right (hB _ (Nat.mod_lt _ hmpos)) _
  have parity (r : ℕ) (hr : r < d) :
      Even (((support y N).filter (fun j => j%d=r)).card) :=
    parity_sum y (fun j hj => hy j (hj.trans_le hNle))
      (aggregated hdN hr 2 (fun _ _ => even_weight hg gen (by omega) hpos (hdN.trans hNh)
        hds hc hh hv F hF))
  have supp_eq : U=support y N := by ext j; simp only [U,support,Finset.mem_filter]
  rw [supp_eq]
  refine ⟨fun r hr => by
    have eq : @Finset.filter ℕ (fun j => j%d=r) (fun _ => Classical.propDecidable _)
        (support y N) = (support y N).filter (fun j => j%d=r) := by
      ext j
      simp only [Finset.mem_filter]
    rw [eq]
    exact parity r hr, ?_⟩
  intro small
  have hsmall : (support y N).card < l := small.trans_le (Nat.div_le_self _ _)
  have cols (r : ℕ) (hr : r < l) : ∑ j ∈ period l r N, y j = 0 := by
    have divs := aggregated hlN hr (l : ℤ) (fun c hc' =>
      column_weight hg gen (by omega) hl hc' hc hh hhl hls F hF)
    let S := (period l r N).filter (fun j => y j ≠ 0)
    have hsub : S ⊆ support y N := by
      intro j hj
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hj
      exact support_mem.mpr ⟨(residue_mem.mp h₁).1,h₂⟩
    have eq : (∑ j ∈ S, y j) = ∑ j ∈ period l r N, y j := Finset.sum_subset
      (Finset.filter_subset _ _) (fun j hj hne => by
        by_contra hn
        exact hne (Finset.mem_filter.mpr ⟨hj,hn⟩))
    have abs_lt : (∑ j ∈ period l r N, y j).natAbs < l := by
      rw [← eq]
      apply (Int.natAbs_sum_le _ _).trans_lt
      calc
        _ ≤ ∑ j ∈ S, (1 : ℕ) := Finset.sum_le_sum (fun j hj => hy j
            ((support_mem.mp (hsub hj)).1.trans_le hNle))
        _ = S.card := by simp
        _ ≤ (support y N).card := Finset.card_le_card hsub
        _ < l := hsmall
    obtain ⟨b,hb⟩ := divs
    rw [hb,Int.natAbs_mul,Int.natAbs_natCast] at abs_lt
    have hb0 : b=0 := by
      by_contra hn
      have pos : 1 ≤ b.natAbs := by omega
      have bad := Nat.mul_le_mul_left l pos
      omega
    simp [hb,hb0]
  refine ⟨fun r hr => ?_, independent_grid hd hl grid y parity cols⟩
  have eq : @Finset.filter ℕ (fun j => j%l=r) (fun _ => Classical.propDecidable _)
      (Finset.range N)=period l r N := by
    ext j; simp only [Finset.mem_filter,residue_mem,Finset.mem_range]
  rw [eq]
  exact cols r hr

