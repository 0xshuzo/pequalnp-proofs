import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25600_aux

abbrev Rows := Nat → Nat → Bool
abbrev D (w : Nat) := 2^w
abbrev H (w h : Nat) := 2^(w+h)
abbrev State (w : Nat) := Fin (D w)

theorem dpos (w : Nat) : 0 < D w := by positivity
theorem hist_pos (w h : Nat) : 0 < H w h := by positivity
theorem H_split (w h : Nat) : H w h=2^h*D w := by
  change 2^(w+h)=2^h*2^w
  rw [Nat.add_comm w h,pow_add]
theorem D_even {w : Nat} (hw : 0<w) : D w=2*(D w/2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  change 2^(k+1)=2*(2^(k+1)/2)
  rw [pow_succ,Nat.mul_div_cancel _ (by decide : 0<2),Nat.mul_comm]

theorem H_succ (w h : Nat) : H w (h+1)=H w h*2 := by
  change 2^(w+(h+1))=2^(w+h)*2
  rw [← Nat.add_assoc,pow_succ]

def prefix_ok (R : Rows) (w h a : Nat) :=
  (List.range h).all (fun i => R i ((a >>> i) % (2*D w)))=true

def hist_ok (R : Rows) (w h : Nat) (s z : State w) (a : Fin (H w h)) :=
  a.val % D w=s.val ∧ (a.val >>> h) % D w=z.val ∧ prefix_ok R w h a.val

noncomputable def M (R : Rows) (w h : Nat) : Matrix (State w) (State w) Nat :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  fun s z => (Finset.univ.filter (hist_ok R w h s z)).card

def mass_raw (R : Rows) (w h s z : Nat) :=
  ((List.range (H w h)).filter (fun bits =>
    bits % D w == s && (bits >>> h) % D w == z &&
    (List.range h).all (fun i => R i ((bits >>> i) % (2*D w))))).length

theorem range_count (n : Nat) (p : Nat → Bool) :
    ((List.range n).filter p).length=∑ i ∈ Finset.range n, if p i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,Finset.sum_range_succ,ih]
    cases h : p n <;> simp [h]

theorem M_raw (R : Rows) (w h : Nat) (s z : State w) : M R w h s z=mass_raw R w h s.val z.val := by
  classical
  unfold M mass_raw
  rw [Finset.card_filter,range_count]
  let f (a : Nat) := (a % D w == s.val && (a >>> h) % D w == z.val &&
    (List.range h).all (fun i => R i ((a >>> i) % (2*D w))))
  change _ = ∑ a ∈ Finset.range (H w h), if f a then 1 else 0
  rw [← Fin.sum_univ_eq_sum_range (fun i : Nat => if f i then (1:Nat) else 0)]
  exact Finset.sum_congr rfl (fun a _ => by simp [f,hist_ok,prefix_ok,Bool.and_eq_true,and_assoc])

theorem M_zero (R : Rows) (w : Nat) : M R w 0=1 := by
  classical
  ext s z
  have he : (Finset.univ.filter (hist_ok R w 0 s z))=(if s=z then {s} else ∅) := by
    ext a
    have ha : a.val < D w := a.isLt
    have hh : hist_ok R w 0 s z a ↔ a=s ∧ a=z := by
      simp [hist_ok,prefix_ok,Nat.mod_eq_of_lt ha,Fin.ext_iff]
    rw [Finset.mem_filter,hh]
    by_cases h : s=z
    · subst z; simp
    · rw [ite_eq_right h]
      exact ⟨fun hh => (h (hh.2.1.symm.trans hh.2.2)).elim,fun he => (Finset.notMem_empty _ he).elim⟩
  change (Finset.univ.filter (hist_ok R w 0 s z)).card = _
  rw [he,Matrix.one_apply]
  split <;> simp_all

def lastwindow {w h : Nat} (a : Fin (H w h)) : State w :=
  ⟨a.val/2^h,(Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (lt_of_lt_of_eq a.isLt ((H_split w h).trans (Nat.mul_comm _ _)))⟩

theorem lastwindow_val {w h : Nat} (a : Fin (H w h)) :
    (a.val >>> h) % D w = (lastwindow a).val := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (lastwindow a).isLt

def append_bit {w h : Nat} (a : Fin (H w h)) (b : Fin 2) : Fin (H w (h+1)) :=
  ⟨a.val+H w h*b.val,by
    have ha := a.isLt
    have hb := Nat.le_of_lt_succ b.isLt
    rw [H_succ]
    calc
      a.val+H w h*b.val < H w h+H w h*b.val := Nat.add_lt_add_right ha _
      _ ≤ _ := by
        have hb' := Nat.mul_le_mul_left (H w h) (show b.val≤1 from hb)
        omega⟩

theorem digit_equiv (w h : Nat) :
    ∃ e : (Fin (H w h) × Fin 2) ≃ Fin (H w (h+1)),
      ∀ a b, e (a,b)=append_bit a b := by
  let f (z : Fin (H w h) × Fin 2) := append_bit z.1 z.2
  have he (a : Fin (H w h)) (b : Fin 2) :
      (f (a,b)).val / H w h=b.val ∧ (f (a,b)).val % H w h=a.val := by
    have hP := hist_pos w h
    change (a.val+H w h*b.val)/H w h=b.val ∧ (a.val+H w h*b.val) % H w h=a.val
    rw [Nat.add_mul_div_left _ _ hP,Nat.div_eq_of_lt a.isLt,zero_add]
    simp [Nat.mul_comm (H w h) b.val,Nat.mod_eq_of_lt a.isLt]
  have hi : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ hEq
    have hv := congrArg Fin.val hEq
    exact Prod.ext (Fin.ext ((he a b).2.symm.trans ((congrArg (· % H w h) hv).trans (he c d).2)))
      (Fin.ext ((he a b).1.symm.trans ((congrArg (· / H w h) hv).trans (he c d).1)))
  have hc : Fintype.card (Fin (H w h) × Fin 2)=Fintype.card (Fin (H w (h+1))) := by
    simp [Fintype.card_prod,H_succ]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,hc⟩),fun _ _ => rfl⟩

def next_val (w : Nat) (u : State w) (b : Fin 2) := u.val/2 + (D w/2)*b.val

theorem next_bound {w : Nat} (hw : 0<w) (u : State w) (b : Fin 2) : next_val w u b < D w := by
  have hu := u.isLt
  have he := D_even hw
  have hb : b.val=0 ∨ b.val=1 := by have := b.isLt; omega
  rcases hb with hb|hb <;> simp [next_val,hb] <;> omega

theorem tower_fac {w h i : Nat} (hi : i≤h) :
    H w h=2^i*2^(w+h-i) := by
  change 2^(w+h)=_
  rw [← pow_add,Nat.add_sub_of_le (by omega)]

theorem digit_shift {w h : Nat} (a : Fin (H w h)) (b : Fin 2) (i : Nat) (hi : i≤h) :
    ((append_bit a b).val >>> i)= (a.val >>> i)+ (2^(w+h-i))*b.val := by
  simp only [Nat.shiftRight_eq_div_pow,append_bit]
  have he : H w h*b.val=2^i*(2^(w+h-i)*b.val) := (congrArg (· * b.val) (tower_fac (w:=w) hi)).trans (Nat.mul_assoc _ _ _)
  rw [he,Nat.add_mul_div_left _ _ (by positivity)]

theorem digit_keep {w h i : Nat} (a : Fin (H w h)) (b : Fin 2) (hi : i<h) :
    ((append_bit a b).val >>> i) % (2*D w) = (a.val >>> i) % (2*D w) := by
  have he : 2^(w+h-i)=2*D w*2^(h-i-1) := by
    change 2^(w+h-i)=2^1*2^w*2^(h-i-1)
    rw [← pow_add,← pow_add]
    congr 1
    omega
  rw [digit_shift a b i hi.le,he,Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem digit_seed {w h : Nat} (a : Fin (H w h)) (b : Fin 2) :
    (append_bit a b).val % D w=a.val % D w := by
  change (a.val+H w h*b.val) % D w=_
  have he : H w h*b.val=D w*(2^h*b.val) := (congrArg (· * b.val) ((H_split w h).trans (Nat.mul_comm _ _))).trans (Nat.mul_assoc _ _ _)
  rw [he,Nat.add_mul_mod_self_left]

theorem digit_step {w h : Nat} (a : Fin (H w h)) (b : Fin 2) :
    ((append_bit a b).val >>> h) % (2*D w) = (lastwindow a).val + D w*b.val := by
  rw [digit_shift _ _ _ le_rfl,Nat.add_sub_cancel,Nat.shiftRight_eq_div_pow]
  change ((lastwindow a).val + D w*b.val) % (2*D w) = _
  apply Nat.mod_eq_of_lt
  have hu := (lastwindow a).isLt
  have hb : b.val=0 ∨ b.val=1 := by have := b.isLt; omega
  rcases hb with hb|hb <;> rw [hb] <;> simp <;> omega

theorem digit_tail {w h : Nat} (hw : 0<w) (a : Fin (H w h)) (b : Fin 2) :
    ((append_bit a b).val >>> (h+1)) % D w = next_val w (lastwindow a) b := by
  simp only [Nat.shiftRight_eq_div_pow]
  rw [pow_succ,← Nat.div_div_eq_div_mul]
  have he := digit_shift a b h le_rfl
  simp only [Nat.shiftRight_eq_div_pow,Nat.add_sub_cancel] at he
  rw [he]
  have hn : (lastwindow a).val=a.val / 2^h := rfl
  have hh : 2^w*b.val=2*((D w/2)*b.val) := (congrArg (· * b.val) (D_even hw)).trans (Nat.mul_assoc _ _ _)
  rw [← hn,hh,Nat.add_mul_div_left _ _ (by decide : 0<2)]
  change (next_val w (lastwindow a) b) % D w=_
  exact Nat.mod_eq_of_lt (next_bound hw _ _)

theorem prefix_more {w h : Nat} (R : Rows) (a : Fin (H w h)) (b : Fin 2) :
    prefix_ok R w (h+1) (append_bit a b).val ↔ prefix_ok R w h a.val ∧
      R h ((lastwindow a).val+D w*b.val)=true := by
  unfold prefix_ok
  rw [List.range_succ,List.all_append,Bool.and_eq_true]
  simp only [List.all_cons,List.all_nil,Bool.and_true,digit_step]
  apply and_congr_left
  intro _
  simp only [List.all_eq_true,List.mem_range]
  exact ⟨fun h i hi => digit_keep a b hi ▸ h i hi,fun h i hi => (digit_keep a b hi).symm ▸ h i hi⟩

noncomputable def step (R : Rows) (w h : Nat) : Matrix (State w) (State w) Nat :=
  fun u z => (Finset.univ.filter (fun b : Fin 2 => next_val w u b=z.val ∧ R h (u.val+D w*b.val)=true)).card

theorem step_le {w : Nat} (hw : 0<w) (R : Rows) (h : Nat) (u z : State w) : step R w h u z≤1 := by
  have he : 0<D w/2 := by
    have hD := D_even hw
    have hp := dpos w
    omega
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have hi' := (Finset.mem_filter.mp hi).2.1
  have hj' := (Finset.mem_filter.mp hj).2.1
  unfold next_val at hi' hj'
  apply Fin.ext
  exact Nat.eq_of_mul_eq_mul_left he (Nat.add_left_cancel (hi'.trans hj'.symm))

theorem M_step {w : Nat} (hw : 0<w) (R : Rows) (h : Nat) :
    M R w (h+1)=M R w h * step R w h := by
  classical
  ext s z
  obtain ⟨e,he⟩ := digit_equiv w h
  let F (a : Fin (H w h)) := a.val % D w=s.val ∧ prefix_ok R w h a.val
  let W (a : Fin (H w h)) (b : Fin 2) := hist_ok R w (h+1) s z (e (a,b))
  have hE (a : Fin (H w h)) (b : Fin 2) : W a b ↔ F a ∧
      (next_val w (lastwindow a) b=z.val ∧ R h ((lastwindow a).val+D w*b.val)=true) := by
    unfold W hist_ok F
    rw [he,digit_seed,digit_tail hw,prefix_more]
    tauto
  have hZ (a : Fin (H w h)) :
      (∑ b : Fin 2, if W a b then (1:Nat) else 0) =
        if F a then step R w h (lastwindow a) z else 0 := by
    by_cases hh : F a
    · rw [ite_eq_left hh,step,Finset.card_filter]
      apply Finset.sum_congr rfl
      intro b _
      have he := (hE a b).trans (and_iff_right hh)
      by_cases h : W a b
      · simp [h,he.mp h]
      · simp [h,show ¬_ from fun hb => h (he.mpr hb)]
    · rw [ite_eq_right hh]
      exact Finset.sum_eq_zero fun b _ => ite_eq_right (fun he => hh ((hE a b).mp he).1)
  have hA (u : State w) :
      M R w h s u=∑ a : Fin (H w h), if F a ∧ lastwindow a=u then (1:Nat) else 0 := by
    unfold M
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro a _
    have he : hist_ok R w h s u a ↔ F a ∧ lastwindow a=u := by
      unfold hist_ok F
      rw [lastwindow_val,Fin.ext_iff]
      tauto
    by_cases h : hist_ok R w h s u a
    · simp [h,he.mp h]
    · simp [h,show ¬_ from fun hn => h (he.mpr hn)]
  calc
    _ = ∑ a : Fin (H w h), ∑ b : Fin 2, if W a b then (1:Nat) else 0 := by
      unfold M
      rw [Finset.card_filter,← Fintype.sum_prod_type' (fun a b => if W a b then (1:Nat) else 0)]
      apply (Fintype.sum_equiv e _ _ _).symm
      intro x
      rcases x with ⟨a,b⟩
      by_cases h : W a b <;> simp_all [W]
    _ = ∑ a : Fin (H w h), if F a then step R w h (lastwindow a) z else 0 :=
      Finset.sum_congr rfl (fun a _ => hZ a)
    _ = ∑ a : Fin (H w h), ∑ u : State w, (if F a ∧ lastwindow a=u then (1:Nat) else 0)*step R w h u z := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : F a
      · rw [ite_eq_left ha]
        simp only [ha,true_and,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      · simp [ha]
    _ = _ := by
      rw [Matrix.mul_apply,Finset.sum_comm]
      simp only [hA,Finset.sum_mul]

abbrev Mat (w : Nat) := Matrix (State w) (State w) Nat

def parity {w : Nat} (M : Mat w) : Matrix (State w) (State w) (ZMod 2) :=
  fun i j => M i j

theorem parity_mul {w : Nat} (A B : Mat w) : parity (A*B)=parity A*parity B := by
  ext i j
  simp only [parity,Matrix.mul_apply,Nat.cast_sum,Nat.cast_mul]

theorem odd_nonzero (n : Nat) : n.testBit 0=true ↔ (n : ZMod 2)≠0 := by
  have h : (n : ZMod 2)=0 ↔ n % 2=0 :=
    (ZMod.natCast_eq_zero_iff n 2).trans Nat.dvd_iff_mod_eq_zero
  constructor
  · intro hn he
    have hh := Nat.mod_two_eq_one_iff_testBit_zero.mpr hn
    have hz := h.mp he
    omega
  · intro hn
    apply Nat.mod_two_eq_one_iff_testBit_zero.mp
    have hh : n % 2≠0 := fun h' => hn (h.mpr h')
    omega

noncomputable def occupied {w : Nat} (A : Mat w) : Finset (State w × State w) :=
  Finset.univ.filter (fun p => (A p.1 p.2).testBit 0=true)

theorem occupied_mem {w : Nat} (A : Mat w) (s z : State w) :
    (s,z)∈occupied A ↔ (A s z).testBit 0=true := by simp [occupied]

def width_raw (R : Rows) (w h : Nat) :=
  ((List.range (D w*D w)).filter (fun key =>
    (mass_raw R w h (key % D w) (key / D w)).testBit 0)).length

theorem square_equiv (d : Nat) (hd : 0<d) :
    ∃ e : Fin (d*d) ≃ Fin d × Fin d, ∀ i, (e i).1.val=i.val % d ∧ (e i).2.val=i.val/d := by
  let g (i : Fin (d*d)) : Fin d × Fin d :=
    (⟨i.val % d,Nat.mod_lt _ hd⟩,⟨i.val/d,(Nat.div_lt_iff_lt_mul hd).mpr i.isLt⟩)
  have hi : Function.Injective g := by
    intro i j he
    have h₁ : i.val % d=j.val % d := congrArg (fun x : Fin d × Fin d => x.1.val) he
    have h₂ : i.val/d=j.val/d := congrArg (fun x : Fin d × Fin d => x.2.val) he
    apply Fin.ext
    calc
      i.val = i.val % d + d*(i.val/d) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [h₁,h₂,Nat.mod_add_div]
  have hc : Fintype.card (Fin (d*d))=Fintype.card (Fin d × Fin d) := by simp [Fintype.card_prod]
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,hc⟩),fun _ => ⟨rfl,rfl⟩⟩

theorem width_card (R : Rows) (w h : Nat) : width_raw R w h=(occupied (M R w h)).card := by
  classical
  obtain ⟨e,he⟩ := square_equiv (D w) (dpos w)
  unfold width_raw
  rw [range_count,← Fin.sum_univ_eq_sum_range (fun a : Nat =>
    if (mass_raw R w h (a % D w) (a/D w)).testBit 0 then (1:Nat) else 0)]
  unfold occupied
  rw [Finset.card_filter]
  apply Fintype.sum_equiv e
  intro a
  rw [M_raw,(he a).1,(he a).2]

noncomputable def rowsupp {w : Nat} (A : Mat w) (s : State w) :=
  Finset.univ.filter (fun z => (A s z).testBit 0=true)

theorem rowsupp_mem {w : Nat} (A : Mat w) (s z : State w) :
    z∈rowsupp A s ↔ (A s z).testBit 0=true := by simp [rowsupp]

theorem occ_sum {w : Nat} (A : Mat w) :
    (occupied A).card = ∑ i, (rowsupp A i).card := by
  classical
  simp only [occupied,rowsupp,Finset.card_filter,Fintype.sum_prod_type]

theorem rowsupp_one {w : Nat} (A : Mat w) (hdet : (parity A).det≠0)
    (hCap : (occupied A).card≤D w) (s : State w) : (rowsupp A s).card=1 := by
  classical
  have hPos (u : State w) : 1≤(rowsupp A u).card := by
    by_contra! h
    have he : rowsupp A u=∅ := Finset.card_eq_zero.mp (by omega)
    apply hdet
    apply Matrix.det_eq_zero_of_row_eq_zero u
    intro j
    by_contra hn
    have hh := (rowsupp_mem A u j).mpr ((odd_nonzero _).mpr hn)
    rw [he] at hh
    exact Finset.notMem_empty _ hh
  have hE : ∑ _ : State w, (1:Nat)=D w := by simp
  have hUpper : ∑ i, (rowsupp A i).card ≤ ∑ _ : State w, (1:Nat) := by
    rw [hE,← occ_sum]
    exact hCap
  by_contra he
  have hh := Finset.sum_lt_sum (s:=(Finset.univ : Finset (State w)))
    (fun u _ => hPos u) ⟨s,Finset.mem_univ _,lt_of_le_of_ne (hPos s) (Ne.symm he)⟩
  exact (not_lt_of_ge hUpper) hh

theorem backward_det {w : Nat} (hw : 0<w) (R : Rows) (L : Nat)
    (hdet : (parity (M R w L)).det≠0) (i : Nat) (hi : i≤L) :
    (parity (M R w i)).det≠0 := by
  induction L with
  | zero =>
    have hZ : i=0 := by omega
    simpa [hZ] using hdet
  | succ L ih =>
    by_cases he : i=L+1
    · simpa [he] using hdet
    · rw [M_step hw,parity_mul,Matrix.det_mul] at hdet
      exact ih (mul_ne_zero_iff.mp hdet).1 (by omega)

theorem perm_final_det {w : Nat} (A : Mat w) (p : Equiv.Perm (State w))
    (h : ∀ s z, (A s z).testBit 0=true ↔ z=p s) : (parity A).det≠0 := by
  classical
  have hM : parity A=(1 : Matrix (State w) (State w) (ZMod 2)).submatrix p id := by
    ext s z
    by_cases hz : z=p s
    · have hn : parity A s z≠0 := (odd_nonzero _).mp ((h s z).mpr hz)
      have hOne : parity A s z=1 := by
        generalize parity A s z = u at hn ⊢
        fin_cases u
        · exact (hn rfl).elim
        · rfl
      rw [hOne,Matrix.submatrix_apply,Matrix.one_apply]
      simp [hz]
    · have hn : parity A s z=0 := Classical.not_not.mp (fun h' => hz ((h s z).mp ((odd_nonzero _).mpr h')))
      simp [hn,Matrix.submatrix_apply,Matrix.one_apply,hz,Ne.symm hz]
  rw [hM,Matrix.det_permute,Matrix.det_one,mul_one]
  exact Units.ne_zero (Units.map (Int.castRingHom (ZMod 2)).toMonoidHom (Equiv.Perm.sign p))

theorem cap_unsigned {w : Nat} (hw : 0<w) (R : Rows) (L : Nat) (p : Equiv.Perm (State w))
    (h : ∀ s z, (M R w L s z).testBit 0=true ↔ z=p s)
    (hPos : ∀ s z, 0<M R w L s z)
    (hCap : ∀ h≤L, (occupied (M R w h)).card≤D w) : False := by
  classical
  have hD := perm_final_det _ p h
  have hMono (i : Nat) (hi : i≤L) (s : State w) :
      ∃ a, rowsupp (M R w i) s={a} :=
    Finset.card_eq_one.mp (rowsupp_one _ (backward_det hw R L hD i hi) (hCap i hi) _)
  have hun (i : Nat) (hi : i≤L) : ∀ s z, M R w i s z≤1 := by
    induction i with
    | zero => intro s z; rw [M_zero,Matrix.one_apply]; split <;> simp
    | succ i ih =>
      intro s z
      obtain ⟨a,ha⟩ := hMono i (by omega) s
      have hh := ih (by omega) s
      have hE (b : State w) : M R w i s b=if b=a then 1 else 0 := by
        by_cases hb : b=a
        · have hOdd := (rowsupp_mem _ _ _).mp (ha.symm ▸ Finset.mem_singleton.mpr hb)
          cases he : M R w i s b with
          | zero => rw [he] at hOdd; contradiction
          | succ n =>
            have hN : n=0 := by have := hh b; omega
            simp [hb,he,hN]
        · have hEven : (M R w i s b).testBit 0=false := by
            apply Bool.eq_false_of_not_eq_true
            intro he
            have he' := (rowsupp_mem _ _ _).mpr he
            rw [ha] at he'
            exact hb (Finset.mem_singleton.mp he')
          cases he : M R w i s b with
          | zero => simp [hb]
          | succ n =>
            have hN : n=0 := by have := hh b; omega
            rw [he,hN] at hEven
            contradiction
      rw [M_step hw,Matrix.mul_apply]
      simp only [hE,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      exact step_le hw R i a z
  let s : State w := ⟨0,dpos w⟩
  have hTwo : ∃ z : State w, z≠p s := by
    have hS : 1<D w := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
      change 1<2^k*2
      have hp : 0<(2:Nat)^k := by positivity
      omega
    let o : State w := ⟨1,hS⟩
    by_cases he : p s=s
    · exact ⟨o,fun h => Nat.one_ne_zero (congrArg Fin.val (h.trans he))⟩
    · exact ⟨s,Ne.symm he⟩
  obtain ⟨z,hz⟩ := hTwo
  have hEq : M R w L s z=1 := by have := hun L le_rfl s z; have := hPos s z; omega
  exact hz ((h s z).mp (hEq ▸ rfl))

abbrev Bits (w : Nat) := Fin w → Bool

def toBits {w : Nat} (u : State w) : Bits w := fun i => u.val.testBit i.val

theorem toBits_inj {w : Nat} : Function.Injective (@toBits w) := by
  intro u v h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<w
  · exact congrFun h ⟨i,hi⟩
  · have hb : (2:Nat)^w≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le u.isLt hb),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le v.isLt hb)]

noncomputable def bitsEq (w : Nat) : State w ≃ Bits w :=
  Equiv.ofBijective toBits ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨toBits_inj,by simp [Fintype.card_fun]⟩)

theorem bitsEq_apply {w : Nat} (u : State w) : bitsEq w u=toBits u := rfl

def Near {w : Nat} (k : Fin w) (s z : State w) : Prop :=
  ∀ j : Fin w, j≠k → toBits s j=toBits z j

def coord {w : Nat} (hw : 0<w) (t : Nat) : Equiv.Perm (Fin w) :=
  letI : NeZero w := ⟨hw.ne'⟩
  Equiv.addRight ⟨t % w,Nat.mod_lt _ hw⟩

theorem coord_val {w : Nat} (hw : 0<w) (t : Nat) (i : Fin w) :
    (coord hw t i).val=(i.val+t) % w := by
  change (i.val+t % w) % w=_
  exact (Nat.add_mod_mod _ _ _)

theorem coord_zero {w : Nat} (hw : 0<w) (i : Fin w) : coord hw 0 i=i := by
  apply Fin.ext
  simp [coord_val,Nat.mod_eq_of_lt i.isLt]

def axis {w : Nat} (hw : 0<w) (t : Nat) : Fin w := ⟨t % w,Nat.mod_lt _ hw⟩

theorem coord_step {w : Nat} (hw : 0<w) (t : Nat) (i : Fin w) (hi : i.val+1<w) :
    coord hw (t+1) i=coord hw t ⟨i.val+1,hi⟩ := by
  apply Fin.ext
  simp only [coord_val]
  congr 1
  omega

theorem coord_last {w : Nat} (hw : 0<w) (t : Nat) (i : Fin w) (hi : i.val+1=w) :
    coord hw (t+1) i=axis hw t := by
  apply Fin.ext
  change (coord hw (t+1) i).val=t % w
  rw [coord_val,show i.val+(t+1)=w+t by omega]
  simp

noncomputable def frame {w : Nat} (hw : 0<w) (t : Nat) : Equiv.Perm (State w) :=
  (bitsEq w).trans (((Equiv.arrowCongr (coord hw t).symm (Equiv.refl Bool))).trans (bitsEq w).symm)

theorem frame_bit {w : Nat} (hw : 0<w) (t : Nat) (s : State w) (i : Fin w) :
    toBits (frame hw t s) i=toBits s (coord hw t i) := by
  change bitsEq w (frame hw t s) i=_
  simp [frame,bitsEq_apply,Equiv.arrowCongr]

theorem frame_zero {w : Nat} (hw : 0<w) (s : State w) : frame hw 0 s=s := by
  apply toBits_inj
  funext i
  rw [frame_bit,coord_zero]

theorem next_bits {k : Nat} (u z : State (k+1)) (b : Fin 2) :
    next_val (k+1) u b=z.val ↔
      (∀ j : Fin k, toBits z j.castSucc=toBits u j.succ) ∧
      (toBits z (Fin.last k)=decide (b.val=1)) := by
  have hk : D (k+1)/2=D k := by
    change (2^k*2)/2=2^k
    simp
  have hu : u.val/2 < D k := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
    exact u.isLt
  have hh (i : Nat) :
      (next_val (k+1) u b).testBit i =
        if i < k then (u.val/2).testBit i else b.val.testBit (i-k) := by
    have he := Nat.testBit_two_pow_mul_add b.val hu i
    simpa [next_val,hk,Nat.add_comm,Nat.mul_comm,D] using he
  have hb : b.val.testBit 0=decide (b.val=1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp [Nat.mod_eq_of_lt b.isLt]
  constructor
  · intro he
    constructor
    · intro j
      have hj := hh j.val
      simpa [he,j.isLt,toBits,Nat.testBit_div_two] using hj
    · have h := hh k
      simpa [he,toBits,hb] using h
  · rintro ⟨ha,hb'⟩
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i<k
    · rw [hh,if_pos hi,Nat.testBit_div_two]
      exact (ha ⟨i,hi⟩).symm
    · by_cases he : i=k
      · subst i
        simpa [hh,hb,toBits] using hb'.symm
      · have hc : 2^(k+1)≤(2:Nat)^i := Nat.pow_le_pow_right (by decide) (by omega)
        have hw : 0<k+1 := Nat.succ_pos _
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (next_bound hw u b) hc),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le z.isLt hc)]

theorem next_near {w : Nat} (hw : 0<w) (t : Nat) (s z : State w) :
    (∃ b : Fin 2, next_val w (frame hw t s) b=(frame hw (t+1) z).val) ↔
      Near (axis hw t) s z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  let u := frame hw t s
  let v := frame hw (t+1) z
  have he (j : Fin k) : coord hw (t+1) j.castSucc=coord hw t j.succ :=
    coord_step hw t j.castSucc (Nat.succ_lt_succ j.isLt)
  have hne (j : Fin k) : coord hw t j.succ≠axis hw t := by
    have h0 : coord hw t (0 : Fin (k+1))=axis hw t := by
      ext
      simp [coord_val,axis]
    rw [← h0]
    exact fun h => Fin.succ_ne_zero j ((coord hw t).injective h)
  constructor
  · rintro ⟨b,hb⟩ j hj
    have hb' := (next_bits u v b).mp hb
    let j' := (coord hw (t+1)).symm j
    have hJ : coord hw (t+1) j'=j := (coord hw (t+1)).apply_symm_apply _
    have hL : j'≠Fin.last k := by
      intro h
      have hE := coord_last hw t (Fin.last k) (by simp)
      exact hj (hJ.symm.trans (h ▸ hE))
    obtain ⟨l,hl⟩ := Fin.eq_castSucc_of_ne_last hL
    have hE := hb'.1 l
    rw [show toBits v l.castSucc=toBits z (coord hw (t+1) l.castSucc) from frame_bit _ _ _ _,
      show toBits u l.succ=toBits s (coord hw t l.succ) from frame_bit _ _ _ _,
      ←he l,hl,hJ] at hE
    exact hE.symm
  · intro h
    let b : Fin 2 := if toBits v (Fin.last k) then 1 else 0
    refine ⟨b,(next_bits u v b).mpr ⟨?_,?_⟩⟩
    · intro j
      dsimp [u,v]
      rw [frame_bit,frame_bit,he]
      exact (h _ (hne j)).symm
    · unfold b
      cases toBits v (Fin.last k) <;> decide

def Good {w : Nat} (k : Fin w) (Q : Mat w) :=
  (∀ s z, Q s z≤1) ∧ ∀ s z, Q s z≠0 → Near k s z

noncomputable def physical {w : Nat} (hw : 0<w) (G : Nat → Mat w) : Rows :=
  fun t n =>
    let u : State w := ⟨n % D w,Nat.mod_lt _ (dpos w)⟩
    let b : Fin 2 := ⟨(n/D w) % 2,Nat.mod_lt _ (by decide)⟩
    let v : State w := ⟨next_val w u b,next_bound hw u b⟩
    decide (G t ((frame hw t).symm u) ((frame hw (t+1)).symm v)=1)

theorem physical_key {w : Nat} (hw : 0<w) (G : Nat → Mat w) (t : Nat) (u : State w) (b : Fin 2) :
    physical hw G t (u.val+D w*b.val) = decide (G t ((frame hw t).symm u)
        ((frame hw (t+1)).symm ⟨next_val w u b,next_bound hw u b⟩)=1) := by
  have he : (⟨(u.val+D w*b.val) % D w,Nat.mod_lt _ (dpos w)⟩ : State w)=u := by
    apply Fin.ext
    simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u.isLt]
  have hf : (⟨((u.val+D w*b.val)/D w) % 2,Nat.mod_lt _ (by decide)⟩ : Fin 2)=b := by
    apply Fin.ext
    simp [Nat.add_mul_div_left _ _ (dpos w),Nat.div_eq_of_lt u.isLt,Nat.mod_eq_of_lt b.isLt]
  unfold physical
  rw [he,hf]

theorem physical_step {w : Nat} (hw : 0<w) (G : Nat → Mat w) (t : Nat)
    (hg : Good (axis hw t) (G t)) (s z : State w) :
    step (physical hw G) w t (frame hw t s) (frame hw (t+1) z)=G t s z := by
  classical
  let u := frame hw t s
  let v := frame hw (t+1) z
  have he (b : Fin 2) (hb : next_val w u b=v.val) :
      physical hw G t (u.val+D w*b.val)=decide (G t s z=1) := by
    have hV : (⟨next_val w u b,next_bound hw u b⟩ : State w)=v := Fin.ext hb
    rw [physical_key,hV]
    simp [u,v]
  change step (physical hw G) w t u v=_
  by_cases hN : G t s z=0
  · rw [hN,step]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hb).2
    rw [he b h₁,hN] at h₂
    contradiction
  · have h1 : G t s z=1 := by have := hg.1 s z; omega
    rw [h1]
    apply le_antisymm (step_le hw _ _ _ _)
    obtain ⟨b,hb⟩ := (next_near hw t s z).mpr (hg.2 s z hN)
    apply Finset.card_pos.mpr
    exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _ ,hb,by rw [he b hb,h1]; decide⟩⟩

theorem reindex_mul {w : Nat} (A B : Mat w) (a b c : Equiv.Perm (State w)) :
    (A*B).submatrix a c=(A.submatrix a b)*(B.submatrix b c) := by
  ext s z
  simp only [Matrix.submatrix_apply,Matrix.mul_apply]
  exact (Fintype.sum_equiv b _ _ (fun _ => rfl)).symm

theorem occ_reindex {w : Nat} (A : Mat w) (a b : Equiv.Perm (State w)) :
    (occupied (A.submatrix a b)).card=(occupied A).card := by
  classical
  simp only [occupied,Finset.card_filter]
  apply Fintype.sum_equiv (a.prodCongr b)
  intro x
  rfl

def Trace {w : Nat} (hw : 0<w) (K n l : Nat) (A B : Mat w) :=
  ∃ F G : Nat → Mat w, F 0=A ∧ F l=B ∧
    (∀ i≤l, (occupied (F i)).card≤K) ∧
    ∀ i<l, Good (axis hw (n+i)) (G i) ∧ F (i+1)=F i*G i

theorem trace_run {w : Nat} (hw : 0<w) (K L : Nat) (B : Mat w)
    (h : Trace hw K 0 L 1 B) :
    ∃ R : Rows, (∀ i≤L, (occupied (M R w i)).card≤K) ∧
      (M R w L).submatrix (Equiv.refl _) (frame hw L)=B := by
  obtain ⟨F,G,h0,hL,hcap,hstep⟩ := h
  let R := physical hw G
  have hF (i : Nat) (hi : i≤L) :
      (M R w i).submatrix (Equiv.refl _) (frame hw i)=F i := by
    induction i with
    | zero =>
      rw [M_zero,h0]
      ext s z
      change (1:Mat w) s (frame hw 0 z)=(1:Mat w) s z
      rw [frame_zero]
    | succ i ih =>
      obtain ⟨hg,he⟩ := hstep i (by omega)
      rw [M_step hw,he,reindex_mul (a:=Equiv.refl _) (b:=frame hw i),ih (by omega)]
      congr 1
      ext s z
      exact physical_step hw G i (by simpa using hg) s z
  refine ⟨R,fun i hi => ?_,(hF L le_rfl).trans hL⟩
  rw [← occ_reindex _ (Equiv.refl _) (frame hw i),hF i hi]
  exact hcap i hi

theorem trace_append {w : Nat} {hw : 0<w} {K n l r : Nat} {A B C : Mat w}
    (h : Trace hw K n l A B) (h' : Trace hw K (n+l) r B C) :
    Trace hw K n (l+r) A C := by
  obtain ⟨F,G,h0,hL,hC,hS⟩ := h
  obtain ⟨F',G',h0',hR,hC',hS'⟩ := h'
  have hE : F l=F' 0 := hL.trans h0'.symm
  let FF (i : Nat) := if i<l then F i else F' (i-l)
  let GG (i : Nat) := if i<l then G i else G' (i-l)
  have hEq (i : Nat) (hi : i≤l) : FF i=F i := by
    by_cases h : i<l
    · simp [FF,h]
    · have hi' : i=l := by omega
      simp [FF,hi',hE]
  refine ⟨FF,GG,(hEq 0 (by omega)).trans h0,?_,?_,?_⟩
  · simp [FF,Nat.not_lt.mpr (by omega : l≤l+r),hR,show l+r-l=r by omega]
  · intro i hi
    by_cases h : i<l
    · rw [hEq i h.le]; exact hC i h.le
    · simpa [FF,h] using hC' (i-l) (by omega)
  · intro i hi
    by_cases h : i<l
    · rw [hEq (i+1) (by omega),hEq i h.le]
      simpa [GG,h] using hS i h
    · have he : n+l+(i-l)=n+i := by omega
      have hf : i+1-l=i-l+1 := by omega
      simpa [FF,GG,h,Nat.not_lt.mpr (by omega : l ≤ i+1),he,hf] using hS' (i-l) (by omega)

theorem good_one {w : Nat} (i : Fin w) : Good i (1 : Mat w) := by
  classical
  constructor
  · intro s z; rw [Matrix.one_apply]; split <;> simp
  · intro s z h j _
    by_cases he : s=z
    · rw [he]
    · simp [Matrix.one_apply,he] at h

theorem trace_idle {w : Nat} (hw : 0<w) (K n l : Nat) (A : Mat w)
    (hA : (occupied A).card≤K) : Trace hw K n l A A :=
  ⟨fun _ => A,fun _ => 1,rfl,rfl,fun _ _ => hA,fun _ _ => ⟨good_one _,(Matrix.mul_one A).symm⟩⟩

theorem trace_one {w : Nat} (hw : 0<w) (K n : Nat) (A Q : Mat w)
    (hg : Good (axis hw n) Q) (hA : (occupied A).card≤K)
    (hQ : (occupied (A*Q)).card≤K) : Trace hw K n 1 A (A*Q) := by
  refine ⟨fun i => if i=0 then A else A*Q,fun _ => Q,by simp,by simp,?_,?_⟩
  · intro i _
    dsimp
    split <;> assumption
  · intro i hi
    have : i=0 := by omega
    subst i
    simpa using hg

theorem trace_shift {w : Nat} {hw : 0<w} {K n n' l : Nat} {A B : Mat w}
    (h : Trace hw K n l A B) (he : n' % w=n % w) : Trace hw K n' l A B := by
  obtain ⟨F,G,h0,hL,hC,hS⟩ := h
  refine ⟨F,G,h0,hL,hC,fun i hi => ?_⟩
  have he' : axis hw (n' + i)=axis hw (n+i) := by
    apply Fin.ext
    change (n' + i) % w=(n+i) % w
    rw [Nat.add_mod n' i,Nat.add_mod n i,he]
  simpa [he'] using hS i hi

theorem trace_slot {w : Nat} (hw : 0<w) (K n : Nat) (A Q : Mat w) (j : Fin w)
    (hg : Good j Q) (hA : (occupied A).card≤K)
    (hQ : (occupied (A*Q)).card≤K) : Trace hw K n w A (A*Q) := by
  let i := (coord hw n).symm j
  have hi := i.isLt
  have he : axis hw (n+i.val)=j := by
    have hE := (coord hw n).apply_symm_apply j
    have hh : (coord hw n i).val=j.val := congrArg Fin.val hE
    rw [coord_val,Nat.add_comm] at hh
    apply Fin.ext
    exact hh
  have h₁ := trace_append (trace_idle hw K n i.val A hA)
    (trace_one hw K (n+i.val) A Q (he.symm ▸ hg) hA hQ)
  have h₂ := trace_append h₁ (trace_idle hw K (n+(i.val+1)) (w-(i.val+1)) (A*Q) hQ)
  rwa [show i.val+1+(w-(i.val+1))=w by omega] at h₂

noncomputable def pm {w : Nat} (p : Equiv.Perm (State w)) : Mat w :=
  fun s z => if z=p s then 1 else 0

theorem pm_reindex {w : Nat} (p : Equiv.Perm (State w)) :
    pm p=(1 : Mat w).submatrix (Equiv.refl _) p.symm := by
  classical
  ext s z
  simp [pm,Matrix.one_apply,Equiv.eq_symm_apply,eq_comm]

theorem mul_pm {w : Nat} (A : Mat w) (p : Equiv.Perm (State w)) (s z : State w) :
    (A*pm p) s z=A s (p.symm z) := by
  classical
  have h (j : State w) : z=p j ↔ p.symm z=j := by
    constructor
    · intro he; rw [he,p.symm_apply_apply]
    · intro he; rw [←he,p.apply_symm_apply]
  simp only [Matrix.mul_apply,pm,h,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem pm_mul {w : Nat} (p : Equiv.Perm (State w)) (A : Mat w) (s z : State w) :
    (pm p*A) s z=A (p s) z := by
  classical
  simp only [Matrix.mul_apply,pm,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem pm_comp {w : Nat} (p q : Equiv.Perm (State w)) : pm p*pm q=pm (p.trans q) := by
  classical
  ext s z
  rw [pm_mul]
  rfl

theorem pm_id {w : Nat} : pm (Equiv.refl (State w))=1 := by
  ext a b
  simp [pm,Matrix.one_apply,eq_comm]

theorem occ_pm {w : Nat} (A : Mat w) (p : Equiv.Perm (State w)) :
    (occupied (A*pm p)).card=(occupied A).card := by
  have h : A*pm p=A.submatrix (Equiv.refl _) p.symm := by
    ext s z
    exact mul_pm A p s z
  rw [h,occ_reindex]

theorem good_pm {w : Nat} (p : Equiv.Perm (State w)) (k : Fin w)
    (h : ∀ s, Near k s (p s)) : Good k (pm p) := by
  classical
  constructor
  · intro s z; unfold pm; split <;> simp
  · intro s z
    unfold pm
    split <;> simp_all

theorem occ_mod {w : Nat} (A : Mat w) (s z : State w) :
    (s,z)∈occupied A ↔ parity A s z≠0 :=
  (occupied_mem A s z).trans (odd_nonzero _)

noncomputable def diag (w : Nat) : Finset (State w × State w) :=
  Finset.univ.image fun i => (i,i)

theorem diag_mem {w : Nat} (s z : State w) : (s,z)∈diag w ↔ s=z := by
  classical
  simp only [diag,Finset.mem_image,Finset.mem_univ,true_and,Prod.mk.injEq]
  exact ⟨fun ⟨_,hs,hz⟩ => hs.symm.trans hz,fun h => ⟨s,rfl,h⟩⟩

theorem diag_card (w : Nat) : (diag w).card=D w := by
  classical
  rw [diag,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

theorem parity_one {w : Nat} : parity (1 : Mat w)=1 := by
  classical
  ext a b
  by_cases h : a=b <;> simp [parity,Matrix.one_apply,h]

theorem occ_ident {w : Nat} (A : Mat w) (h : parity A=1) :
    (occupied A).card=D w := by
  have he : occupied A=diag w := by
    ext ⟨s,z⟩
    rw [occ_mod,h,diag_mem,Matrix.one_apply]
    split <;> simp_all
  rw [he,diag_card]

noncomputable def onePoint {w : Nat} (x y : State w) : Mat w :=
  fun s z => if s=x ∧ z=y then 1 else 0

noncomputable def shear {w : Nat} (x y : State w) : Mat w := 1+onePoint x y

theorem shear_apply {w : Nat} (A : Mat w) (x y s z : State w) :
    (A*shear x y) s z = A s z + if z=y then A s x else 0 := by
  classical
  rw [shear,mul_add,mul_one,Matrix.add_apply,Matrix.mul_apply]
  by_cases hz : z=y
  · subst z
    simp [onePoint,mul_ite]
  · simp [onePoint,hz]

theorem shear_good {w : Nat} (x y : State w) (i : Fin w) (hne : x≠y)
    (h : Near i x y) : Good i (shear x y) := by
  classical
  constructor
  · intro s z
    rw [shear,Matrix.add_apply,Matrix.one_apply,onePoint]
    split
    · rename_i he
      have he' : ¬ (s=x ∧ z=y) := fun h => hne (h.1.symm.trans (he.trans h.2))
      rw [if_neg he']
    · split <;> decide
  · intro s z hsz
    by_cases he : s=z
    · rw [he]; intro j _; rfl
    · by_cases he' : s=x ∧ z=y
      · simpa [he'.1,he'.2] using h
      · simp [shear,Matrix.one_apply,onePoint,he,he'] at hsz

theorem occ_shear {w : Nat} (A : Mat w) (x y : State w) (hA : parity A=1) :
    (occupied (A*shear x y)).card≤D w+1 := by
  classical
  have hh : occupied (A*shear x y) ⊆ insert (x,y) (diag w) := by
    rintro ⟨s,z⟩ hz
    rw [Finset.mem_insert,diag_mem]
    by_contra hn
    push_neg at hn
    apply (occ_mod _ s z).mp hz
    have hD (a b : State w) (he : a≠b) : (A a b : ZMod 2)=0 := by
      change parity A a b=0
      simp [hA,Matrix.one_apply,he]
    change ((A*shear x y) s z : ZMod 2)=0
    rw [shear_apply,Nat.cast_add,hD s z hn.2,zero_add]
    split
    · rename_i he
      have hs : s≠x := fun hs => hn.1 (Prod.ext hs he)
      exact hD s x hs
    · simp
  exact (Finset.card_le_card hh).trans (by
    simpa [diag_card,Nat.succ_eq_add_one] using Finset.card_insert_le (a:=(x,y)) (s:=diag w))

noncomputable def doubled {w : Nat} (x y : State w) : Mat w := shear x y * shear x y

theorem doubled_apply {w : Nat} (A : Mat w) (x y s z : State w) (h : x≠y) :
    (A*doubled x y) s z = A s z + if z=y then 2*A s x else 0 := by
  rw [doubled,← mul_assoc,shear_apply,shear_apply,shear_apply]
  by_cases he : z=y <;> simp [he,h] <;> omega

theorem doubled_parity {w : Nat} (A : Mat w) (x y : State w) (h : x≠y) :
    parity (A*doubled x y)=parity A := by
  ext s z
  simp only [parity,doubled_apply _ _ _ _ _ h,Nat.cast_add]
  split
  · simp only [Nat.cast_mul,Nat.cast_ofNat,show (2:ZMod 2)=0 by decide,zero_mul,add_zero]
  · simp

theorem doubled_mono {w : Nat} (A : Mat w) (x y s z : State w) (h : x≠y) :
    A s z≤(A*doubled x y) s z := by
  rw [doubled_apply _ _ _ _ _ h]
  omega

abbrev EdgeWord (w : Nat) := List (State w × State w)

def ValidPair {w : Nat} (p : State w × State w) :=
  p.1≠p.2 ∧ ∃ i, Near i p.1 p.2

noncomputable def effect {w : Nat} : EdgeWord w → Mat w
  | [] => 1
  | p::ps => doubled p.1 p.2 * effect ps

theorem effect_append {w : Nat} (xs ys : EdgeWord w) :
    effect (xs++ys)=effect xs*effect ys := by
  induction xs with
  | nil => simp [effect]
  | cons x xs ih => simp [effect,ih,mul_assoc]

theorem effect_parity {w : Nat} (A : Mat w) (xs : EdgeWord w)
    (H : ∀ p∈xs, ValidPair p) : parity (A*effect xs)=parity A := by
  induction xs generalizing A with
  | nil => simp [effect]
  | cons p ps ih =>
    rw [effect,← mul_assoc,ih,doubled_parity _ _ _ (H p (by simp)).1]
    exact fun q h => H q (by simp [h])

theorem trace_word {w : Nat} (hw : 0<w) (K n : Nat) (A : Mat w) (xs : EdgeWord w)
    (hk : D w+1≤K) (hA : parity A=1) (hW : ∀ p∈xs, ValidPair p) :
    Trace hw K n (2*w*xs.length) A (A*effect xs) := by
  induction xs generalizing A n with
  | nil =>
    simpa [effect] using trace_idle hw K n 0 A (by rw [occ_ident _ hA]; omega)
  | cons p ps ih =>
    obtain ⟨hp,i,hi⟩ := hW p (by simp)
    have hg := shear_good _ _ _ hp hi
    have he := (doubled_parity A _ _ hp).trans hA
    have h₁ : (occupied A).card≤K := by rw [occ_ident _ hA]; omega
    have h₂ := (occ_shear A p.1 p.2 hA).trans hk
    have h₃ : (occupied ((A*shear p.1 p.2)*shear p.1 p.2)).card≤K := by
      rw [mul_assoc,← doubled,occ_ident _ he]
      omega
    have t₁ := trace_slot hw K n A _ i hg h₁ h₂
    have t₂ := trace_slot hw K (n+w) (A*shear p.1 p.2) _ i hg h₂ h₃
    have t₃ := trace_append t₁ t₂
    have t₄ := ih (n+(w+w)) (A*doubled p.1 p.2) he (fun x hx => hW x (by simp [hx]))
    rw [mul_assoc,← doubled] at t₃
    have hLen : w+w+2*w*ps.length=2*w*(p::ps).length := by simp [Nat.mul_succ]; omega
    have hTr := trace_append t₃ t₄
    rw [hLen] at hTr
    simpa only [effect,mul_assoc] using hTr

theorem effect_transpose {w : Nat} (xs : EdgeWord w) :
    (effect xs).transpose=effect (xs.reverse.map Prod.swap) := by
  have hS (x y : State w) : (shear x y).transpose=shear y x := by
    classical
    ext s z
    simp [shear,onePoint,Matrix.one_apply,eq_comm, and_comm]
  induction xs with
  | nil => simp [effect]
  | cons p ps ih =>
    simp [effect,List.reverse_cons,effect_append,Matrix.transpose_mul,ih,doubled,hS]

noncomputable def plusCols {w : Nat} (A : Mat w) (s : State w) : Finset (State w) :=
  Finset.univ.filter fun z => 0<A s z

theorem plus_mem {w : Nat} (A : Mat w) (s z : State w) :
    z∈plusCols A s ↔ 0<A s z := by simp [plusCols]

noncomputable def diffBits {w : Nat} (x z : State w) : Finset (Fin w) :=
  Finset.univ.filter fun i => toBits x i≠toBits z i

theorem cut_neighbor {w : Nat} (S : Finset (State w)) (a b : State w)
    (ha : a∈S) (hb : b∉S) : ∃ x∈S, ∃ y∉S, ValidPair (x,y) := by
  classical
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image S (fun x => (diffBits x b).card) ⟨a,ha⟩
  have hxb : x≠b := fun he => hb (he ▸ hx)
  have hne : ¬ ∀ i, toBits x i=toBits b i := fun hh => hxb (toBits_inj (funext hh))
  push_neg at hne
  obtain ⟨i,hi⟩ := hne
  let y := (bitsEq w).symm (Function.update (toBits x) i (toBits b i))
  have hy : toBits y=Function.update (toBits x) i (toBits b i) := (bitsEq w).apply_symm_apply _
  have hxy : x≠y := by
    intro he
    apply hi
    have hval := congrFun hy i
    simpa [he] using hval
  have hlocal : Near i x y := by
    intro j hj
    rw [hy,Function.update_of_ne hj]
  have hdiff : diffBits y b ⊂ diffBits x b := by
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro j hj
      simp only [diffBits,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
      by_cases h : j=i
      · subst j; simp [hy] at hj
      · simpa [hy,Function.update_of_ne h] using hj
    · intro he
      have hm : i∈diffBits x b := by simp [diffBits,hi]
      rw [← he] at hm
      simp [diffBits,hy] at hm
  exact ⟨x,hx,y,fun h => (not_lt_of_ge (hmin y h)) (Finset.card_lt_card hdiff),hxy,i,hlocal⟩

theorem flood {w : Nat} (s : State w) (N : Nat) (A : Mat w)
    (hS : 0<A s s) (hN : D w≤N+(plusCols A s).card) :
    ∃ xs : EdgeWord w, xs.length≤N ∧ (∀ p∈xs, ValidPair p) ∧
      ∀ z, 0<(A*effect xs) s z := by
  classical
  induction N generalizing A with
  | zero =>
    have he : plusCols A s=Finset.univ := Finset.eq_univ_of_card _ (by
      have hh := Finset.card_le_univ (plusCols A s)
      simp at hh
      simpa using le_antisymm hh (by omega))
    refine ⟨[],by simp,by simp,fun z => ?_⟩
    simpa [effect] using (plus_mem A s z).mp (he.symm ▸ Finset.mem_univ z)
  | succ N ih =>
    by_cases ha : ∀ z, 0<A s z
    · exact ⟨[],by simp,by simp,by simpa [effect] using ha⟩
    · push_neg at ha
      obtain ⟨z,hz⟩ := ha
      obtain ⟨x,hx,y,hy,hp⟩ := cut_neighbor (plusCols A s) s z ((plus_mem _ _ _).mpr hS)
        (fun h => (not_lt_of_ge hz) ((plus_mem _ _ _).mp h))
      let B := A*doubled x y
      have hm (v : State w) : A s v≤B s v := doubled_mono _ _ _ _ _ hp.1
      have hB : insert y (plusCols A s) ⊆ plusCols B s := by
        intro v hv
        rw [plus_mem]
        rcases Finset.mem_insert.mp hv with he|he
        · subst v
          dsimp [B]
          rw [doubled_apply _ _ _ _ _ hp.1,if_pos rfl]
          have hX := (plus_mem _ _ _).mp hx
          change 0 < A s y + 2*A s x
          omega
        · exact lt_of_lt_of_le ((plus_mem _ _ _).mp he) (hm v)
      have hc := Finset.card_le_card hB
      rw [Finset.card_insert_of_notMem hy] at hc
      obtain ⟨xs,hxL,hxV,hpos⟩ := ih B (lt_of_lt_of_le hS (hm s)) (by omega)
      refine ⟨(x,y)::xs,by simp [hxL],?_,?_⟩
      · intro p h
        rcases List.mem_cons.mp h with he|he
        · simpa [he] using hp
        · exact hxV p he
      · simpa only [B,effect,mul_assoc] using hpos

theorem positive_trace {w : Nat} (hw : 0<w) (K : Nat) (hk : D w+1≤K) :
    ∃ B : Mat w, Trace hw K 0 (4*w*D w) 1 B ∧ parity B=1 ∧ ∀ s z, 0<B s z := by
  classical
  let s : State w := ⟨0,dpos w⟩
  have hId : (0:Nat)<(1:Mat w) s s := by simp
  have hSeed : 1≤(plusCols (1:Mat w) s).card :=
    Finset.card_pos.mpr ⟨s,(plus_mem _ _ _).mpr hId⟩
  obtain ⟨xs,hxs,hW,hpos⟩ := flood s (D w-1) 1 hId (by omega)
  simp only [one_mul] at hpos
  let ys := xs.reverse.map Prod.swap
  have hY : ∀ p∈ys, ValidPair p := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hn,i,hi⟩ := hW q (List.mem_reverse.mp hq)
    exact ⟨Ne.symm hn,i,fun j hj => (hi j hj).symm⟩
  let B := effect ys * effect xs
  have hP : parity (effect ys)=1 := by simpa [parity_one] using effect_parity 1 ys hY
  have hBP : parity B=1 := (effect_parity (effect ys) xs hW).trans hP
  have h₁ : Trace hw K 0 (2*w*ys.length) 1 (effect ys) := by
    simpa using trace_word hw K 0 1 ys hk parity_one hY
  have h₂ := trace_word hw K (2*w*ys.length) (effect ys) xs hk hP hW
  have hTr : Trace hw K 0 (2*w*ys.length+2*w*xs.length) 1 B :=
    trace_append h₁ (by simpa using h₂)
  have hL : 2*w*ys.length+2*w*xs.length≤4*w*D w := by
    simp only [ys,List.length_map,List.length_reverse]
    calc
      _ = (4*w)*xs.length := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have h₃ := trace_append hTr
    (trace_idle hw K _ (4*w*D w-(2*w*ys.length+2*w*xs.length)) B (by rw [occ_ident _ hBP]; omega))
  rw [show 2*w*ys.length+2*w*xs.length+(4*w*D w-(2*w*ys.length+2*w*xs.length))=4*w*D w by omega] at h₃
  refine ⟨B,h₃,hBP,fun a b => ?_⟩
  change 0<(effect ys*effect xs) a b
  rw [show effect ys=(effect xs).transpose from (effect_transpose xs).symm,Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  exact lt_of_lt_of_le (Nat.mul_pos (hpos a) (hpos b))
    (Finset.single_le_sum (f:=fun j => effect xs j a*effect xs j b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))

def toggle {α : Type} (c : α → Bool) : Equiv.Perm (Bool × α) where
  toFun p := (p.1 ^^ c p.2,p.2)
  invFun p := (p.1 ^^ c p.2,p.2)
  left_inv := by
    rintro ⟨b,a⟩
    change ((b ^^ c a) ^^ c a,a)=(b,a)
    cases b <;> cases c a <;> rfl
  right_inv := by
    rintro ⟨b,a⟩
    change ((b ^^ c a) ^^ c a,a)=(b,a)
    cases b <;> cases c a <;> rfl

def side {α : Type} (p q : Equiv.Perm α) : Equiv.Perm (Bool × α) where
  toFun x := (x.1,if x.1 then q x.2 else p x.2)
  invFun x := (x.1,if x.1 then q.symm x.2 else p.symm x.2)
  left_inv := by rintro ⟨b,a⟩; cases b <;> simp
  right_inv := by rintro ⟨b,a⟩; cases b <;> simp

theorem split_permutation {α : Type} [Fintype α] (p : Equiv.Perm (Bool × α)) :
    ∃ (u v : α→Bool) (f g : Equiv.Perm α),
      (toggle u).trans ((side f g).trans (toggle v))=p := by
  classical
  let nbr (a : α) := (Finset.univ : Finset Bool).image fun b => (p (b,a)).2
  have hall (A : Finset α) : A.card≤(A.biUnion nbr).card := by
    have hs : ((Finset.univ : Finset Bool).product A).image p ⊆
        (Finset.univ : Finset Bool).product (A.biUnion nbr) := by
      intro z hz
      obtain ⟨⟨b,a⟩,hp,rfl⟩ := Finset.mem_image.mp hz
      have ha := (Finset.mem_product.mp hp).2
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr
        ⟨a,ha,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩⟩
    have hc := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ p.injective] at hc
    have hc' : 2*A.card≤2*(A.biUnion nbr).card := by simpa using hc
    omega
  obtain ⟨f,hfi,hfm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hall
  let ff : Equiv.Perm α := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hfi)
  have hm (a : α) : ∃ b : Bool, (p (b,a)).2=ff a := by
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp (hfm a)
    exact ⟨b,hb⟩
  choose u hu using hm
  let v (b : α) := (p (u (ff.symm b), ff.symm b)).1
  have picked (a : α) : p (u a,a)=(v (ff a),ff a) := by
    apply Prod.ext
    · simp [v]
    · exact hu a
  let g (a : α) := (p (!(u a),a)).2
  have other (a : α) : p (!(u a),a)=(!(v (g a)),g a) := by
    apply Prod.ext
    · have hne : (p (!(u a),a)).1≠v (g a) := by
        intro he
        have he' : p (!(u a),a)=p (u (ff.symm (g a)), ff.symm (g a)) := by
          rw [picked,ff.apply_symm_apply]
          exact Prod.ext he rfl
        have hEq := p.injective he'
        have hA := congrArg Prod.snd hEq
        have hBit := congrArg Prod.fst hEq
        change (!(u a))=u (ff.symm (g a)) at hBit
        change a=ff.symm (g a) at hA
        rw [←hA] at hBit
        cases h : u a <;> simp [h] at hBit
      generalize (p (!(u a),a)).1=t at hne ⊢
      generalize v (g a)=r at hne ⊢
      cases t <;> cases r <;> simp_all
    · rfl
  have hgi : Function.Injective g := by
    intro a b he
    have hab : p (!(u a),a)=p (!(u b),b) := by rw [other,other,he]
    exact congrArg Prod.snd (p.injective hab)
  let gg : Equiv.Perm α := Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hgi)
  refine ⟨u,v,ff,gg,?_⟩
  apply Equiv.ext
  intro x
  obtain ⟨⟨b,a⟩,rfl⟩ := (toggle u).surjective x
  change (toggle v) (side ff gg (toggle u (toggle u (b,a))))=p (toggle u (b,a))
  have htw : toggle u (toggle u (b,a))=(b,a) := (toggle u).symm_apply_apply _
  rw [htw]
  cases b
  · change (false ^^ v (ff a),ff a)=p (false ^^ u a,a)
    simpa using (picked a).symm
  · change (true ^^ v (g a),g a)=p (true ^^ u a,a)
    simpa using (other a).symm

def splitBits (n : Nat) : Bits (n+1) ≃ Bool × Bits n where
  toFun x := (x 0,Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv := by rintro ⟨b,x⟩; simp

def liftBits {n : Nat} (p : Equiv.Perm (Bool × Bits n)) : Equiv.Perm (Bits (n+1)) :=
  (splitBits n).trans (p.trans (splitBits n).symm)

theorem liftBits_trans {n : Nat} (p q : Equiv.Perm (Bool × Bits n)) :
    liftBits (p.trans q)=(liftBits p).trans (liftBits q) := by
  ext x j
  change (splitBits n).symm (q (p (splitBits n x))) j =
    (splitBits n).symm (q (splitBits n ((splitBits n).symm (p (splitBits n x))))) j
  rw [Equiv.apply_symm_apply]

theorem side_trans {α : Type} (p p' q q' : Equiv.Perm α) :
    side (p.trans p') (q.trans q')=(side p q).trans (side p' q') := by
  apply Equiv.ext
  rintro ⟨b,a⟩
  cases b <;> rfl

def AtSwitch {n : Nat} (i : Fin n) (p : Equiv.Perm (Bits n)) :=
  ∀ x j, j≠i → x j=p x j

theorem toggle_at {n : Nat} (c : Bits n → Bool) : AtSwitch 0 (liftBits (toggle c)) := by
  intro x j hj
  obtain ⟨i,rfl⟩ := Fin.eq_succ_of_ne_zero hj
  simp [liftBits,splitBits,toggle,Fin.tail]

theorem side_at {n : Nat} (i : Fin n) (p q : Equiv.Perm (Bits n))
    (hp : AtSwitch i p) (hq : AtSwitch i q) : AtSwitch i.succ (liftBits (side p q)) := by
  intro x j hj
  refine Fin.cases ?_ (fun k => ?_) j hj
  · intro _
    simp [liftBits,splitBits,side]
  · intro hk
    have hk' : k≠i := fun e => hk (congrArg Fin.succ e)
    cases h : x 0
    · simpa [liftBits,splitBits,side,h,Fin.tail] using hp (Fin.tail x) k hk'
    · simpa [liftBits,splitBits,side,h,Fin.tail] using hq (Fin.tail x) k hk'

inductive Route (n : Nat) : List (Fin n) → Equiv.Perm (Bits n) → Prop
  | nil : Route n [] (Equiv.refl _)
  | cons {i : Fin n} {is : List (Fin n)} {p q : Equiv.Perm (Bits n)} :
    AtSwitch i p → Route n is q → Route n (i::is) (p.trans q)

theorem route_append {n : Nat} {a b : List (Fin n)} {p q : Equiv.Perm (Bits n)}
    (hp : Route n a p) (hq : Route n b q) : Route n (a++b) (p.trans q) := by
  induction hp with
  | nil => simpa using hq
  | @cons i is p q' hP _ ih =>
    simpa [List.cons_append,Equiv.trans_assoc] using Route.cons (n:=n) hP ih

theorem route_single {n : Nat} {i : Fin n} {p : Equiv.Perm (Bits n)}
    (h : AtSwitch i p) : Route n [i] p := by
  simpa using Route.cons (n:=n) h Route.nil

theorem route_side {n : Nat} {is : List (Fin n)} {p q : Equiv.Perm (Bits n)}
    (hp : Route n is p) (hq : Route n is q) :
    Route (n+1) (is.map Fin.succ) (liftBits (side p q)) := by
  induction hp generalizing q with
  | nil =>
    cases hq
    have he : liftBits (side (Equiv.refl (Bits n)) (Equiv.refl (Bits n)))=Equiv.refl _ := by
      ext x j
      simp [liftBits,side]
    simpa [he] using (Route.nil (n:=n+1))
  | @cons i is p₁ p₂ h₁ h₂ ih =>
    cases hq with
    | @cons _ _ q₁ q₂ h₃ h₄ =>
      rw [side_trans,liftBits_trans]
      exact Route.cons (side_at i p₁ q₁ h₁ h₃) (ih h₄)

def axes : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => [0] ++ (axes n).map Fin.succ ++ [0]

theorem axes_len (n : Nat) : (axes n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [axes,ih]; omega

theorem route_all (n : Nat) (p : Equiv.Perm (Bits n)) : Route n (axes n) p := by
  induction n with
  | zero =>
    have hp : p=Equiv.refl _ := by
      apply Equiv.ext
      intro x
      funext j
      exact Fin.elim0 j
    rw [hp]
    exact Route.nil
  | succ n ih =>
    let q := (splitBits n).symm.trans (p.trans (splitBits n))
    obtain ⟨u,v,f,g,h⟩ := split_permutation q
    have hP : liftBits q=p := by
      ext x j
      simp [q,liftBits]
    rw [←hP,←h,liftBits_trans,liftBits_trans]
    have hF := route_single (toggle_at u)
    have hG := route_side (ih f) (ih g)
    have hL := route_single (toggle_at v)
    simpa only [axes,Equiv.trans_assoc] using route_append (route_append hF hG) hL

noncomputable def bitPerm {w : Nat} (p : Equiv.Perm (Bits w)) : Equiv.Perm (State w) :=
  (bitsEq w).trans (p.trans (bitsEq w).symm)

theorem bitPerm_bits {w : Nat} (p : Equiv.Perm (Bits w)) (s : State w) :
    toBits (bitPerm p s)=p (toBits s) :=
  (bitsEq w).apply_symm_apply _

theorem bitPerm_trans {w : Nat} (p q : Equiv.Perm (Bits w)) :
    bitPerm (p.trans q)=(bitPerm p).trans (bitPerm q) := by
  apply Equiv.ext
  intro x
  apply toBits_inj
  change toBits (bitPerm (p.trans q) x)=toBits (bitPerm q (bitPerm p x))
  simp only [bitPerm_bits,Equiv.trans_apply]

theorem route_trace {w : Nat} (hw : 0<w) (K : Nat) {is : List (Fin w)} {p : Equiv.Perm (Bits w)}
    (h : Route w is p) (n : Nat) (A : Mat w) (hA : (occupied A).card≤K) :
    Trace hw K n (w*is.length) A (A*pm (bitPerm p)) := by
  induction h generalizing n A with
  | nil =>
    have he : bitPerm (Equiv.refl (Bits w))=Equiv.refl _ := by
      ext x
      simp [bitPerm]
    simpa [he,pm_id] using trace_idle hw K n 0 A hA
  | @cons i is p q hp _ ih =>
    have hg : Good i (pm (bitPerm p)) := by
      apply good_pm
      intro s j hj
      rw [bitPerm_bits]
      exact hp _ _ hj
    have hK : (occupied (A*pm (bitPerm p))).card≤K := by rwa [occ_pm]
    have h₁ := trace_slot hw K n A _ i hg hA hK
    have h₂ := ih (n+w) (A*pm (bitPerm p)) hK
    have hL : w+w*is.length=w*(i::is).length := by simp [Nat.mul_succ,Nat.add_comm]
    simpa only [hL,mul_assoc,pm_comp,bitPerm_trans] using trace_append h₁ h₂

theorem perm_trace {w : Nat} (hw : 0<w) (K n : Nat) (A : Mat w)
    (hA : (occupied A).card≤K) (p : Equiv.Perm (State w)) :
    Trace hw K n (w*(2*w)) A (A*pm p) := by
  let q := (bitsEq w).symm.trans (p.trans (bitsEq w))
  have hq : bitPerm q=p := by
    ext x
    simp [bitPerm,q]
  simpa only [axes_len,hq] using route_trace hw K (route_all w q) n A hA

theorem half_D (k : Nat) : D (k+1)/2=D k := by
  change (2^k*2)/2=2^k
  simp

noncomputable def lowSplit (k : Nat) : State (k+1) ≃ Bool × Bits k :=
  (bitsEq _).trans (splitBits k)

noncomputable def joinLow {k : Nat} (b : Bool) (s : Bits k) : State (k+1) :=
  (lowSplit k).symm (b,s)

noncomputable def lead {k : Nat} (s : State (k+1)) : Bool := (lowSplit k s).1

noncomputable def payload {k : Nat} (s : State (k+1)) : Bits k := (lowSplit k s).2

theorem lead_join {k : Nat} (b : Bool) (x : Bits k) : lead (joinLow b x)=b :=
  congrArg Prod.fst ((lowSplit k).apply_symm_apply (b,x))

theorem payload_join {k : Nat} (b : Bool) (x : Bits k) : payload (joinLow b x)=x :=
  congrArg Prod.snd ((lowSplit k).apply_symm_apply (b,x))

theorem join_self {k : Nat} (s : State (k+1)) : joinLow (lead s) (payload s)=s :=
  (lowSplit k).symm_apply_apply s

theorem lead_false {k : Nat} (s : State (k+1)) : lead s=false ↔ s.val % 2=0 :=
  (Nat.mod_two_eq_zero_iff_testBit_zero (x:=s.val)).symm

theorem lead_true {k : Nat} (s : State (k+1)) : lead s=true ↔ s.val % 2=1 :=
  (Nat.mod_two_eq_one_iff_testBit_zero (x:=s.val)).symm

def tailCode {k : Nat} (s : State (k+1)) : State k :=
  ⟨s.val/2,(Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr s.isLt⟩

theorem payload_code {k : Nat} (s : State (k+1)) : payload s=bitsEq k (tailCode s) := by
  funext j
  exact (Nat.testBit_div_two s.val j.val).symm

theorem bits_lead {k : Nat} (s : State (k+1)) : toBits s 0=lead s := rfl

theorem bits_payload {k : Nat} (s : State (k+1)) (i : Fin k) :
    toBits s i.succ=payload s i := rfl

abbrev Wanted {k : Nat} (marks : Finset (Nat×Nat)) (s z : State (k+1)) :=
  s.val % 2=0 ∧ z.val % 2=1 ∧ (s.val/2,z.val/2)∈marks

theorem wanted_diff {k : Nat} (marks : Finset (Nat×Nat)) (s z : State (k+1)) :
    Wanted marks s z → s≠z := by
  rintro ⟨h0,h1,_⟩ rfl
  omega

def markLabel (k : Nat) (p : Nat×Nat) : State (k+1)×State (k+1) :=
  (⟨(2*p.1) % D (k+1),Nat.mod_lt _ (dpos _)⟩,
    ⟨(2*p.2+1) % D (k+1),Nat.mod_lt _ (dpos _)⟩)

theorem markLabel_vals (k : Nat) (p : Nat×Nat) (hb : p.1<D k ∧ p.2<D k) :
    (markLabel k p).1.val=2*p.1 ∧ (markLabel k p).2.val=2*p.2+1 := by
  have hh : D (k+1)=2*D k := by change 2^k*2=2*2^k; omega
  constructor <;> apply Nat.mod_eq_of_lt <;> omega

theorem mark_support (k : Nat) (marks : Finset (Nat×Nat))
    (hb : ∀ p∈marks,p.1<D k ∧ p.2<D k) (s z : State (k+1)) :
    (s,z)∈marks.image (markLabel k) ↔ Wanted marks s z := by
  classical
  constructor
  · intro h
    obtain ⟨p,hp,h⟩ := Finset.mem_image.mp h
    have he := markLabel_vals k p (hb p hp)
    have h₁ : s.val=2*p.1 := (congrArg (fun q : State (k+1)×State (k+1) => q.1.val) h).symm.trans he.1
    have h₂ : z.val=2*p.2+1 := (congrArg (fun q : State (k+1)×State (k+1) => q.2.val) h).symm.trans he.2
    exact ⟨by omega,by omega,by
      rw [show s.val/2=p.1 by omega,show z.val/2=p.2 by omega]
      exact hp⟩
  · rintro ⟨h0,h1,hm⟩
    obtain ⟨he,hf⟩ := markLabel_vals k _ (hb _ hm)
    refine Finset.mem_image.mpr ⟨_,hm,Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · change (markLabel k (s.val/2,z.val/2)).1.val=s.val
      rw [he]
      omega
    · change (markLabel k (s.val/2,z.val/2)).2.val=z.val
      rw [hf]
      omega

theorem mark_union_card (k : Nat) (marks : Finset (Nat×Nat))
    (hb : ∀ p∈marks,p.1<D k ∧ p.2<D k) :
    (diag (k+1) ∪ marks.image (markLabel k)).card=D (k+1)+marks.card := by
  classical
  have hi : Set.InjOn (markLabel k) (marks : Set (Nat×Nat)) := by
    intro p hp q hq he
    have hP := markLabel_vals k p (hb p hp)
    have hQ := markLabel_vals k q (hb q hq)
    rw [he] at hP
    exact Prod.ext (by omega) (by omega)
  have hd : Disjoint (diag (k+1)) (marks.image (markLabel k)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨s,z⟩ ha hb'
    exact wanted_diff marks s z ((mark_support k marks hb s z).mp hb') ((diag_mem s z).mp ha)
  rw [Finset.card_union_of_disjoint hd,diag_card,Finset.card_image_of_injOn hi]

theorem mark_final_card {k : Nat} (marks : Finset (Nat×Nat)) (A : Mat (k+1))
    (hb : ∀ p∈marks,p.1<D k ∧ p.2<D k)
    (hP : ∀ s z, (A s z).testBit 0=true ↔ s=z ∨ Wanted marks s z) :
    (occupied A).card=D (k+1)+marks.card := by
  classical
  have he : occupied A=diag (k+1)∪marks.image (markLabel k) := by
    ext ⟨s,z⟩
    rw [occupied_mem,hP,Finset.mem_union,diag_mem,mark_support _ _ hb]
  rw [he,mark_union_card _ _ hb]

def bxor {k : Nat} (a b : Bits k) : Bits k := fun i => a i ^^ b i

theorem bxor_cancel {k : Nat} (a b c : Bits k) :
    a=bxor b c ↔ bxor a b=c := by
  constructor
  · intro he; subst a
    funext i
    unfold bxor
    cases b i <;> cases c i <;> rfl
  · intro he
    funext i
    have hx := congrFun he i
    change (a i ^^ b i)=c i at hx
    change a i=(b i ^^ c i)
    rw [←hx]
    cases a i <;> cases b i <;> rfl

def xorPerm (k : Nat) (m : Bits k) : Equiv.Perm (Bool × Bits k) where
  toFun p := (p.1,if p.1 then bxor p.2 m else p.2)
  invFun p := (p.1,if p.1 then bxor p.2 m else p.2)
  left_inv := by
    rintro ⟨b,x⟩
    cases b
    · rfl
    · change ((true,bxor (bxor x m) m) : Bool × Bits k)=(true,x)
      refine Prod.ext rfl ?_
      funext i
      change (x i ^^ m i ^^ m i)=x i
      cases x i <;> cases m i <;> rfl
  right_inv := by
    rintro ⟨b,x⟩
    cases b
    · rfl
    · change ((true,bxor (bxor x m) m) : Bool × Bits k)=(true,x)
      refine Prod.ext rfl ?_
      funext i
      change (x i ^^ m i ^^ m i)=x i
      cases x i <;> cases m i <;> rfl

noncomputable def shiftPay {k : Nat} (m : Bits k) : Equiv.Perm (State (k+1)) :=
  (lowSplit k).trans ((xorPerm k m).trans (lowSplit k).symm)

theorem shift_inv {k : Nat} (m : Bits k) : (shiftPay m).symm=shiftPay m := by
  apply Equiv.ext
  intro s
  rfl

theorem shift_join {k : Nat} (m : Bits k) (b : Bool) (x : Bits k) :
    shiftPay m (joinLow b x)=joinLow b (if b then bxor x m else x) := by
  unfold shiftPay joinLow
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem shift_lead {k : Nat} (m : Bits k) (s : State (k+1)) : lead (shiftPay m s)=lead s := by
  conv_lhs => rw [←join_self s,shift_join,lead_join]

theorem shift_payload {k : Nat} (m : Bits k) (s : State (k+1)) :
    payload (shiftPay m s)=if lead s then bxor (payload s) m else payload s := by
  conv_lhs => rw [←join_self s,shift_join,payload_join]

theorem shift_even {k : Nat} (m : Bits k) (s : State (k+1)) (h : lead s=false) :
    shiftPay m s=s := by
  rw [←join_self s,shift_join,h]
  rfl

noncomputable def maskAt (k i : Nat) : Bits k :=
  bitsEq k ⟨i % D k,Nat.mod_lt _ (dpos k)⟩

noncomputable def maskIndex {k : Nat} (m : Bits k) : Nat := ((bitsEq k).symm m).val

theorem mask_index_eq {k i : Nat} (hi : i<D k) (m : Bits k) :
    maskIndex m=i ↔ m=maskAt k i := by
  unfold maskAt maskIndex
  simp only [Nat.mod_eq_of_lt hi]
  constructor
  · intro h
    exact ((bitsEq k).apply_symm_apply m).symm.trans (congrArg (bitsEq k) (Fin.ext h))
  · intro h; rw [h,Equiv.symm_apply_apply]

theorem mask_zero (k : Nat) : maskAt k 0=(fun _ => false) := by
  funext j
  simp [maskAt,bitsEq_apply,toBits]

theorem mask_wrap (k : Nat) : maskAt k (D k)=maskAt k 0 := by
  simp [maskAt]

theorem shift_zero (k : Nat) : shiftPay (maskAt k 0)=Equiv.refl _ := by
  apply Equiv.ext
  intro s
  rw [mask_zero]
  have h (x : Bits k) : bxor x (fun _ => false)=x := by
    funext i
    change (x i ^^ false)=x i
    cases x i <;> rfl
  change shiftPay (fun _ => false) s=s
  conv_lhs => rw [←join_self s,shift_join,h,ite_self,join_self]

noncomputable def markMat (k : Nat) (marks : Finset (Nat×Nat)) (i : Nat) :
    Matrix (State (k+1)) (State (k+1)) (ZMod 2) :=
  fun s z => if s=z ∨ (Wanted marks s z ∧ maskIndex (bxor (payload s) (payload z)) < i) then 1 else 0

def MarkPhase {k : Nat} (marks : Finset (Nat×Nat)) (i : Nat) (m : Bits k) (A : Mat (k+1)) :=
  ∀ s z, parity A s (shiftPay m z)=markMat k marks i s z

theorem phase_cap {k : Nat} (marks : Finset (Nat×Nat))
    (hb : ∀ p∈marks,p.1<D k ∧ p.2<D k) (i : Nat) (m : Bits k) (A : Mat (k+1))
    (hA : MarkPhase marks i m A) : (occupied A).card≤D (k+1)+marks.card := by
  classical
  rw [←occ_reindex A (Equiv.refl _) (shiftPay m),←mark_union_card k marks hb]
  apply Finset.card_le_card
  rintro ⟨s,z⟩ h
  have he := (occ_mod _ _ _).mp h
  change parity A s (shiftPay m z)≠0 at he
  rw [hA,markMat] at he
  rw [Finset.mem_union,diag_mem,mark_support _ _ hb]
  split at he
  · rename_i hB
    exact hB.imp_right And.left
  · exact (he rfl).elim

noncomputable def evenOf {k : Nat} (z : State (k+1)) : State (k+1) :=
  joinLow false (payload z)

noncomputable def contactInc {k : Nat} (marks : Finset (Nat×Nat)) (m : Bits k) : Mat (k+1) :=
  fun a z => if a=evenOf z ∧ Wanted marks a (shiftPay m z) then 1 else 0

noncomputable def contact {k : Nat} (marks : Finset (Nat×Nat)) (m : Bits k) : Mat (k+1) :=
  1 + contactInc marks m

theorem contact_good {k : Nat} (marks : Finset (Nat×Nat)) (m : Bits k) :
    Good 0 (contact marks m) := by
  classical
  have hN (s z : State (k+1)) (h : s=evenOf z ∧ Wanted marks s (shiftPay m z)) :
      s≠z ∧ Near 0 s z := by
    have hB : lead s=false := by rw [h.1,evenOf,lead_join]
    have hC := (lead_true (shiftPay m z)).mpr h.2.2.1
    rw [shift_lead] at hC
    constructor
    · intro he; rw [he,hC] at hB; contradiction
    · intro i hi
      obtain ⟨j,rfl⟩ := Fin.eq_succ_of_ne_zero hi
      rw [bits_payload,bits_payload,h.1,evenOf,payload_join]
  constructor
  · intro s z
    unfold contact
    rw [Matrix.add_apply,Matrix.one_apply,contactInc]
    split
    · rename_i he
      have hh : ¬ (s=evenOf z ∧ Wanted marks s (shiftPay m z)) := fun h => (hN s z h).1 he
      rw [if_neg hh]
    · split <;> decide
  · intro s z hsz
    by_cases he : s=z
    · intro j _; rw [he]
    · by_cases hh : s=evenOf z ∧ Wanted marks s (shiftPay m z)
      · exact (hN s z hh).2
      · have hh' : contact marks m s z=0 := by
          rw [contact,Matrix.add_apply,Matrix.one_apply,contactInc,if_neg he,if_neg hh]
        exact (hsz hh').elim

theorem contact_apply {k : Nat} (marks : Finset (Nat×Nat)) (m : Bits k) (A : Mat (k+1)) (s z : State (k+1)) :
    (A*contact marks m) s z = A s z +
      if Wanted marks (evenOf z) (shiftPay m z) then A s (evenOf z) else 0 := by
  classical
  unfold contact
  rw [mul_add,mul_one,Matrix.add_apply,Matrix.mul_apply]
  rw [Finset.sum_eq_single (evenOf z)]
  · simp [contactInc,mul_ite]
  · intro j _ hj
    simp [contactInc,hj]
  · simp

theorem contact_positive {k : Nat} (marks : Finset (Nat×Nat)) (m : Bits k) (A : Mat (k+1))
    (hA : ∀ s z, 0<A s z) : ∀ s z, 0<(A*contact marks m) s z := by
  intro s z
  rw [contact_apply]
  exact lt_of_lt_of_le (hA s z) (Nat.le_add_right _ _)

theorem xor_contact {k : Nat} (marks : Finset (Nat×Nat)) (i : Nat) (hi : i<D k) (A : Mat (k+1))
    (hA : MarkPhase marks i (maskAt k i) A) :
    MarkPhase marks (i+1) (maskAt k i) (A*contact marks (maskAt k i)) := by
  classical
  intro s z
  let m := maskAt k i
  let b := evenOf (shiftPay m z)
  have hB0 : lead b=false := lead_join _ _
  have hB : b.val % 2=0 := (lead_false b).mp hB0
  have hShift : shiftPay m (shiftPay m z)=z := by
    conv_lhs => rw [←shift_inv m]
    exact (shiftPay m).symm_apply_apply z
  have hAB : parity A s b=if s=b then 1 else 0 := by
    have hp : parity A s (shiftPay m b)=markMat k marks i s b := hA _ _
    rw [shift_even m b hB0] at hp
    rw [hp,markMat]
    have hw : ¬Wanted marks s b := fun h => by have := h.2.1; omega
    simp [hw]
  have hPayload (hz : lead z=true) : payload b=bxor (payload z) m := by
    simp [b,evenOf,payload_join,shift_payload,hz]
  have hT : Wanted marks b z ∧ s=b ↔
      Wanted marks s z ∧ maskIndex (bxor (payload s) (payload z))=i := by
    constructor
    · rintro ⟨h,he⟩
      subst s
      exact ⟨h,(mask_index_eq hi _).mpr ((bxor_cancel _ _ _).mp
        (hPayload ((lead_true z).mpr h.2.1)))⟩
    · rintro ⟨h,he⟩
      have hs : s=b := by
        apply (lowSplit k).injective
        apply Prod.ext
        · change lead s=lead b
          rw [hB0]
          exact (lead_false s).mpr h.1
        · change payload s=payload b
          rw [hPayload ((lead_true z).mpr h.2.1)]
          exact (bxor_cancel _ _ _).mpr ((mask_index_eq hi _).mp he)
      exact ⟨hs ▸ h,hs⟩
  have ha : parity A s (shiftPay m z)=markMat k marks i s z := hA _ _
  have he : parity (A*contact marks m) s (shiftPay m z)=
      parity A s (shiftPay m z) + if Wanted marks b z then parity A s b else 0 := by
    change ((A*contact marks m) s (shiftPay m z) : ZMod 2)=_
    rw [contact_apply,Nat.cast_add]
    change _ + ((if Wanted marks b (shiftPay m (shiftPay m z)) then A s b else 0 : Nat) : ZMod 2)=_
    rw [hShift]
    split <;> simp [parity]
  change parity (A*contact marks m) s (shiftPay m z)=_
  rw [he,ha,hAB]
  have hNested : (if Wanted marks b z then (if s=b then (1:ZMod 2) else 0) else 0)=
      if Wanted marks b z ∧ s=b then 1 else 0 := by
    by_cases hw : Wanted marks b z <;> by_cases hb : s=b <;> simp [hw,hb]
  have hE : (if Wanted marks b z ∧ s=b then (1:ZMod 2) else 0)=
      if Wanted marks s z ∧ maskIndex (bxor (payload s) (payload z))=i then 1 else 0 := by
    by_cases ht : Wanted marks b z ∧ s=b
    · rw [if_pos ht,if_pos (hT.mp ht)]
    · rw [if_neg ht,if_neg (fun hc => ht (hT.mpr hc))]
  rw [hNested,hE]
  unfold markMat
  by_cases hd : s=z
  · have hW : ¬(Wanted marks s z ∧ maskIndex (bxor (payload s) (payload z))=i) :=
      fun h => wanted_diff marks s z h.1 hd
    rw [if_neg hW]
    simp only [hd,true_or,ite_true,add_zero]
  · by_cases hW : Wanted marks s z
    · let j := maskIndex (bxor (payload s) (payload z))
      change (if s=z ∨ (Wanted marks s z ∧ j < i) then (1:ZMod 2) else 0) +
        (if Wanted marks s z ∧ j=i then 1 else 0) =
        if s=z ∨ (Wanted marks s z ∧ j < i+1) then 1 else 0
      rcases lt_trichotomy j i with hj|hj|hj
      · simp [hd,hW,hj,hj.ne,show j < i+1 by omega]
      · simp [hd,hW,hj]
      · simp [hd,hW,hj.not_gt,hj.ne',show ¬j < i+1 by omega]
    · simp [hd,hW]

def mixMask {k : Nat} (s t : Bits k) (j : Nat) : Bits k :=
  fun i => if i.val < j then t i else s i

theorem mix_zero {k : Nat} (s t : Bits k) : mixMask s t 0=s := by
  funext j
  simp [mixMask]

theorem mix_all {k : Nat} (s t : Bits k) : mixMask s t k=t := by
  funext j
  simp [mixMask,j.isLt]

theorem shift_good {k : Nat} (s t : Bits k) (i : Fin k)
    (he : ∀ j : Fin k, j≠i → s j=t j) :
    Good i.succ (pm ((shiftPay s).symm.trans (shiftPay t))) := by
  apply good_pm
  intro x j hj
  change toBits x j=toBits (shiftPay t ((shiftPay s).symm x)) j
  rw [shift_inv]
  refine Fin.cases ?_ (fun r => ?_) j hj
  · intro _
    rw [bits_lead,bits_lead,shift_lead,shift_lead]
  · intro hr
    have hne : r≠i := fun h => hr (congrArg Fin.succ h)
    rw [bits_payload,bits_payload,shift_payload,shift_lead,shift_payload]
    cases h : lead x
    · simp [h]
    · simp only [h,ite_true,bxor,←he r hne]
      cases payload x r <;> cases s r <;> rfl

theorem trace_translate {k : Nat} (hw : 0<k+1) (K n : Nat) (A : Mat (k+1))
    (hn : n % (k+1)=0) (hA : (occupied A).card≤K) (s t : Bits k) :
    Trace hw K (n+1) k A (A*pm ((shiftPay s).symm.trans (shiftPay t))) := by
  let e (i : Nat) := shiftPay (mixMask s t i)
  let F (i : Nat) := A*pm ((shiftPay s).symm.trans (e i))
  let G (i : Nat) := pm ((e i).symm.trans (e (i+1)))
  refine ⟨F,G,by simp [F,e,mix_zero,pm_id],by simp [F,e,mix_all],
    fun _ _ => by simpa [F,occ_pm] using hA,?_⟩
  intro i hi
  have he : axis hw (n+1+i)=(⟨i,hi⟩ : Fin k).succ := by
    apply Fin.ext
    change (n+1+i) % (k+1)=i+1
    rw [show n+1+i=n+(i+1) by omega,Nat.add_mod n,hn,zero_add,Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rw [he]
    apply shift_good
    intro j hj
    have hv : j.val≠i := fun h => hj (Fin.ext h)
    unfold mixMask
    by_cases hj' : j.val < i
    · simp [hj',show j.val < i+1 by omega]
    · simp [hj',show ¬j.val < i+1 by omega]
  · unfold F G
    rw [mul_assoc,pm_comp,Equiv.trans_assoc,←Equiv.trans_assoc (e i)]
    simp

theorem mark_trace {k : Nat} (hw : 0<k+1) (K n : Nat) (B : Mat (k+1))
    (hn : n % (k+1)=0) (marks : Finset (Nat×Nat))
    (hb : ∀ p∈marks,p.1<D k ∧ p.2<D k) (hK : D (k+1)+marks.card≤K)
    (hB : parity B=1) (hPos : ∀ s z, 0<B s z) :
    ∃ A : Mat (k+1), Trace hw K n ((k+1)*D k) B A ∧ (∀ s z, 0<A s z) ∧
      ∀ s z, (A s z).testBit 0=true ↔ s=z ∨ Wanted marks s z := by
  classical
  have hI (i : Nat) (hi : i≤D k) : ∃ A : Mat (k+1), Trace hw K n ((k+1)*i) B A ∧
      MarkPhase marks i (maskAt k i) A ∧ ∀ s z, 0<A s z := by
    induction i with
    | zero =>
      have hCap : (occupied B).card≤K := by rw [occ_ident _ hB]; omega
      refine ⟨B,by simpa using trace_idle hw K n 0 B hCap,?_,hPos⟩
      intro s z
      rw [shift_zero]
      change parity B s z=_
      simp [hB,markMat,Matrix.one_apply]
    | succ i ih =>
      obtain ⟨A,hA,hP,hPosA⟩ := ih (by omega)
      let n' := n+(k+1)*i
      have hn' : n' % (k+1)=0 := by simp [n',Nat.add_mul_mod_self_left,hn]
      have hAxis : axis hw n'=0 := Fin.ext (by simpa [axis] using hn')
      let s := maskAt k i
      let t := maskAt k (i+1)
      let C := A*contact marks s
      have hC : MarkPhase marks (i+1) s C := xor_contact marks i (by omega) A hP
      have hA' : (occupied A).card≤K := (phase_cap marks hb i s A hP).trans hK
      have hC' : (occupied C).card≤K := (phase_cap marks hb (i+1) s C hC).trans hK
      have hS : Trace hw K n' 1 A C := trace_one hw K n' A _ (hAxis.symm ▸ contact_good marks s) hA' hC'
      have hT := trace_translate hw K n' C hn' hC' s t
      let F := C*pm ((shiftPay s).symm.trans (shiftPay t))
      refine ⟨F,?_,?_,?_⟩
      · have hQ := trace_append hA (trace_append hS hT)
        have he : (k+1)*i+(1+k)=(k+1)*(i+1) := by rw [Nat.mul_succ]; omega
        rw [he] at hQ
        exact hQ
      · intro u v
        have he : ((shiftPay s).symm.trans (shiftPay t)).symm (shiftPay t v)=shiftPay s v := by simp
        unfold F
        change ((C*pm ((shiftPay s).symm.trans (shiftPay t))) u (shiftPay t v) : ZMod 2)=_
        rw [mul_pm,he]
        exact hC u v
      · intro u v
        unfold F
        rw [mul_pm]
        exact contact_positive marks s A hPosA _ _
  obtain ⟨A,hA,hP,hAPos⟩ := hI (D k) le_rfl
  refine ⟨A,hA,hAPos,fun s z => ?_⟩
  have h := hP s z
  rw [mask_wrap,shift_zero] at h
  change parity A s z=_ at h
  rw [odd_nonzero]
  change parity A s z≠0 ↔ _
  rw [h,markMat]
  have hIdx : maskIndex (bxor (payload s) (payload z)) < D k := ((bitsEq k).symm _).isLt
  by_cases hh : s=z ∨ Wanted marks s z <;> simp [hIdx,hh]

theorem width_le_pow (k : Nat) : k+1≤D k := by
  induction k with
  | zero => decide
  | succ k ih =>
    change k+1+1≤2^k*2
    have hi : k+1≤2^k := ih
    omega

theorem window_result (k : Nat) :
    ∀ (L K : Nat), 4*(k+1)*D (k+1)+3*(k+1)*D k≤L →
    ∀ (p : Equiv.Perm (State (k+1))) (marks : Finset (Nat×Nat)),
      (∀ a∈marks,a.1<D k ∧ a.2<D k) →
      ((∃ R : Rows, (∀ h≤L,width_raw R (k+1) h≤K) ∧
        ∀ s z : State (k+1), 0 < mass_raw R (k+1) L s.val z.val ∧
          ((mass_raw R (k+1) L s.val z.val).testBit 0=true ↔
            s.val=(p.symm z).val ∨ Wanted marks s (p.symm z))) ↔ D (k+1)+max 1 marks.card≤K) := by
  classical
  intro L K hL p marks hb
  have hw : 0<k+1 := Nat.succ_pos k
  constructor
  · rintro ⟨R,hCap,hEnd⟩
    have hCapM (h : Nat) (hh : h≤L) : (occupied (M R (k+1) h)).card≤K := by
      rw [←width_card]
      exact hCap h hh
    let A := (M R (k+1) L).submatrix (Equiv.refl _) p
    have he (s z : State (k+1)) : (A s z).testBit 0=true ↔ s=z ∨ Wanted marks s z := by
      have hh := (hEnd s (p z)).2
      rw [p.symm_apply_apply] at hh
      change (M R (k+1) L s (p z)).testBit 0=true ↔ _
      simpa only [M_raw,Fin.ext_iff] using hh
    have hm := mark_final_card marks A hb he
    have hUpper : (occupied A).card≤K := by
      rw [occ_reindex]
      exact hCapM L le_rfl
    have hOne : D (k+1)+1≤K := by
      by_contra! h
      have hl : marks.card=0 := by omega
      have hEmpty := Finset.card_eq_zero.mp hl
      have hPos (s z : State (k+1)) : 0<M R (k+1) L s z := by
        rw [M_raw]
        exact (hEnd s z).1
      have hPerm (s z : State (k+1)) : (M R (k+1) L s z).testBit 0=true ↔ z=p s := by
        rw [M_raw,(hEnd s z).2,hEmpty]
        simp only [Wanted,Finset.notMem_empty,and_false,or_false]
        constructor
        · intro hh
          have hs := Fin.ext hh
          rw [hs,p.apply_symm_apply]
        · intro hZ
          rw [hZ,p.symm_apply_apply]
      exact cap_unsigned hw R L p hPerm hPos (fun i hi => le_trans (hCapM i hi) (by omega))
    rcases le_total 1 marks.card with hh|hh
    · rw [max_eq_right hh]; omega
    · rw [max_eq_left hh]; exact hOne
  · intro hK
    have hOne : D (k+1)+1≤K := (Nat.add_le_add_left (le_max_left _ _) _).trans hK
    have hMk : D (k+1)+marks.card≤K := (Nat.add_le_add_left (le_max_right _ _) _).trans hK
    obtain ⟨B,hB,hP,hBP⟩ := positive_trace hw K hOne
    let n := 4*(k+1)*D (k+1)
    have hn : n % (k+1)=0 := by
      dsimp [n]
      rw [show 4*(k+1)*D (k+1)=4*D (k+1)*(k+1) by ring,Nat.mul_mod_left]
    obtain ⟨A,hA,hPos,hAm⟩ := mark_trace hw K n B hn marks hb hMk hP hBP
    have hT : Trace hw K 0 (n+(k+1)*D k) 1 A :=
      trace_append (l:=n) hB (by simpa only [Nat.zero_add] using hA)
    have hACap : (occupied A).card≤K := by
      rw [mark_final_card marks A hb hAm]
      exact hMk
    let q := p.trans (frame hw L).symm
    have hR := perm_trace hw K (n+(k+1)*D k) A hACap q
    let ℓ := n+(k+1)*D k+(k+1)*(2*(k+1))
    have hAll : Trace hw K 0 ℓ 1 (A*pm q) :=
      trace_append hT (by simpa only [Nat.zero_add] using hR)
    have hLen : ℓ≤L := by
      have he : (k+1)*(2*(k+1))≤2*(k+1)*D k := by
        calc
          _ = (2*(k+1))*(k+1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (width_le_pow _)
      have hf : 3*(k+1)*D k=(k+1)*D k+2*(k+1)*D k := by ring
      rw [hf] at hL
      change n+(k+1)*D k+(k+1)*(2*(k+1))≤L
      change n+((k+1)*D k+2*(k+1)*D k)≤L at hL
      omega
    have hFinalCap : (occupied (A*pm q)).card≤K := by rwa [occ_pm]
    have hLast : Trace hw K 0 (ℓ+(L-ℓ)) 1 (A*pm q) :=
      trace_append hAll (by simpa only [Nat.zero_add] using trace_idle hw K ℓ (L-ℓ) _ hFinalCap)
    rw [show ℓ+(L-ℓ)=L by omega] at hLast
    obtain ⟨R,hRC,hRE⟩ := trace_run hw K L _ hLast
    refine ⟨R,fun i hi => ?_,fun s z => ?_⟩
    · rw [width_card]
      exact hRC i hi
    · have hEnd := congrArg (fun X : Mat (k+1) => X s ((frame hw L).symm z)) hRE
      change M R (k+1) L s (frame hw L ((frame hw L).symm z))=(A*pm q) s ((frame hw L).symm z) at hEnd
      rw [Equiv.apply_symm_apply,mul_pm] at hEnd
      have he : q.symm ((frame hw L).symm z)=p.symm z := by simp [q]
      rw [he,M_raw] at hEnd
      rw [hEnd]
      exact ⟨hPos _ _,by simpa only [Fin.ext_iff] using hAm s (p.symm z)⟩

end PEqualNP.Outside.L_lib_25600_aux

theorem PEqualNP.Outside.L_lib_25600 :
    ∀ (w : Nat), 0 < w →
  let D := 2^w
  let Rows := Nat → Nat → Bool
  let mass := fun (rows : Rows) (h seed tail : Nat) =>
    ((List.range (2^(w+h))).filter (fun bits =>
      bits % D == seed && (bits >>> h) % D == tail &&
      (List.range h).all (fun i => rows i ((bits >>> i) % (2*D))))).length
  let widthAt := fun (rows : Rows) (h : Nat) =>
    ((List.range (D*D)).filter (fun key => (mass rows h (key % D) (key / D)).testBit 0)).length
  let m := D/2
  ∀ (L K : Nat), 4*w*D+3*w*m ≤ L →
    ∀ (perm : Equiv.Perm (Fin D)) (marks : Finset (Nat × Nat)),
      (∀ p ∈ marks, p.1 < m ∧ p.2 < m) →
      Iff (∃ rows : Rows,
        (∀ h ≤ L, widthAt rows h ≤ K) ∧
        ∀ s z : Fin D, 0 < mass rows L s.val z.val ∧
          ((mass rows L s.val z.val).testBit 0 = true ↔
            let old := (perm.symm z).val
            s.val = old ∨ (s.val % 2 = 0 ∧ old % 2 = 1 ∧ (s.val/2, old/2) ∈ marks)))
        (D + max 1 marks.card ≤ K) := by
  intro w hw
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  simpa only [PEqualNP.Outside.L_lib_25600_aux.half_D,
    PEqualNP.Outside.L_lib_25600_aux.width_raw,PEqualNP.Outside.L_lib_25600_aux.mass_raw,
    PEqualNP.Outside.L_lib_25600_aux.Wanted,PEqualNP.Outside.L_lib_25600_aux.H,
    PEqualNP.Outside.L_lib_25600_aux.D,PEqualNP.Outside.L_lib_25600_aux.State] using
    PEqualNP.Outside.L_lib_25600_aux.window_result k
