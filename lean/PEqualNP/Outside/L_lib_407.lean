import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_407_aux.Window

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

end PEqualNP.Outside.L_lib_407_aux.Window


namespace PEqualNP.Outside.L_lib_407_aux

open Finset
open scoped Classical

noncomputable section Counts

def capped {α : Type} [DecidableEq α] (X : Finset α) (k : ℕ) :=
  X.powerset.filter (fun A => A.card≤k)

lemma cap_card {α : Type} [DecidableEq α] (X : Finset α) (k : ℕ) :
    (capped X k).card = ∑ j∈range (k+1), X.card.choose j := by
  let C := capped X k
  have e : ∑ j ∈ range (k+1), (C.filter (fun s => s.card=j)).card=C.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    apply congrArg card
    refine filter_eq_self.mpr fun s hs => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hs).2)
  rw [← e]
  apply sum_congr rfl
  intro j hj
  have h := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have e : C.filter (fun s => s.card=j)=X.powersetCard j := by
    ext s
    simp only [C,capped,mem_filter,mem_powerset,mem_powersetCard]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨hs,rfl⟩
      exact ⟨⟨hs,h⟩,rfl⟩
  rw [e,card_powersetCard]

lemma split_cap {α : Type} [DecidableEq α] [Fintype α] (j s t : ℕ)
    (h : j ≤ s+t) :
    (capped (univ : Finset α) j).card ≤
      (capped (univ : Finset α) s).card*(capped (univ : Finset α) t).card := by
  let X := capped (univ : Finset α) j
  let L := capped (univ : Finset α) s
  let R := capped (univ : Finset α) t
  have incl : X⊆(L ×ˢ R).image (fun x => x.1∪x.2) := by
    intro Q hQ
    have hcard : Q.card≤j := (mem_filter.mp hQ).2
    obtain ⟨P,hP,hp⟩ := exists_subset_card_eq (s:=Q) (min_le_left Q.card s)
    let R' := Q\P
    have hR : R'.card≤t := by
      have hs := card_sdiff_add_card_eq_card hP
      change R'.card+P.card=Q.card at hs
      omega
    have hS : P.card ≤ s := hp ▸ min_le_right _ _
    refine mem_image.mpr ⟨(P,R'),mem_product.mpr ⟨?_,?_⟩,union_sdiff_of_subset hP⟩
    · exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hS⟩
    · exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hR⟩
  exact (card_le_card incl).trans (card_image_le.trans_eq (card_product L R))

lemma cap_cut {α : Type} [DecidableEq α] [Fintype α] (X : Finset α) (k : ℕ) :
    capped X (min X.card k)=capped X k := by
  ext s
  rw [capped,capped,mem_filter,mem_filter]
  constructor
  · rintro ⟨hs,hc⟩
    exact ⟨hs,hc.trans (min_le_right _ _)⟩
  · rintro ⟨hs,hc⟩
    exact ⟨hs,le_min (card_le_card (mem_powerset.mp hs)) hc⟩

lemma four_caps {α : Type} [DecidableEq α] [Fintype α] (r : ℕ) :
    (capped (univ : Finset (Fin 4 × α)) r).card ≤ (capped (univ : Finset α) r).card^4 := by
  let X := capped (univ : Finset (Fin 4 × α)) r
  let P := capped (univ : Finset α) r
  let f (S : X) (i : Fin 4) : P :=
    ⟨(univ : Finset α).filter (fun j => (i,j)∈S.val),by
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
      have hS := (mem_filter.mp S.property).2
      apply le_trans _ hS
      rw [← card_map (f:=⟨fun j : α => (i,j),fun _ _ e => congrArg Prod.snd e⟩)]
      apply card_le_card
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hj).2⟩
  have hi : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    ext ⟨i,j⟩
    have he := congrArg Subtype.val (congrFun e i)
    change (univ.filter (fun j => (i,j)∈a.val))=(univ.filter (fun j => (i,j)∈b.val)) at he
    have eq := Iff.of_eq (congrArg (fun t : Finset α => j∈t) he)
    simpa only [mem_filter,mem_univ,true_and] using eq
  have h := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_pi_const,Fintype.card_coe] at h
  exact h

lemma pow_le_fact (d : ℕ) (h : 2≤d) : d^(2*d)≤(d.factorial)^8 := by
  let a := d/2
  have ap : 0<a := by omega
  have h1 : d≤(a+1)^2 := by
    have hd : d≤2*a+1 := by dsimp [a]; omega
    exact hd.trans (by nlinarith only [sq_nonneg (a:ℤ)])
  have h2 := Nat.factorial_mul_pow_le_factorial (m:=a) (n:=d-a)
  have h3 : (a+1)^(d-a)≤d.factorial := by
    have he : a+(d-a)=d := by dsimp [a]; omega
    rw [he] at h2
    have hF := Nat.factorial_pos a
    exact (Nat.le_mul_of_pos_left _ hF).trans h2
  calc
    _ ≤ ((a+1)^2)^(2*d) := Nat.pow_le_pow_left h1 _
    _ = (a+1)^(4*d) := by rw [← pow_mul]; congr 1; omega
    _ ≤ (a+1)^(8*(d-a)) := Nat.pow_le_pow_right (by omega) (by dsimp [a]; omega)
    _ = ((a+1)^(d-a))^8 := by rw [← pow_mul]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_left h3 _

end Counts

end PEqualNP.Outside.L_lib_407_aux

namespace PEqualNP.Outside.L_lib_407_aux

open Finset
open scoped Classical

noncomputable section Size

def CappedNat (n k : ℕ) : ℕ := (capped (univ : Finset (Fin n)) k).card

lemma sum_caps (n k : ℕ) : CappedNat n k = ((List.range (k+1)).map (fun j => n.choose j)).sum := by
  unfold CappedNat
  rw [cap_card,card_univ,Fintype.card_fin]
  have h : ∀ k : ℕ, (∑ j∈range k,n.choose j)=((List.range k).map (fun j => n.choose j)).sum := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,List.sum_range_succ,ih]
  exact h (k+1)

lemma one_per_sequence (n k : ℕ) (hn : 0<n) : CappedNat n k≤(n+1)^k := by
  let lim := capped (univ : Finset (Fin n)) k
  let f (A : lim) (i : Fin k) : Option (Fin n) := (A.val.sort (· ≤ ·))[i.val]?
  have fi : Function.Injective f := by
    intro A B h
    apply Subtype.ext
    have ha := (mem_filter.mp A.property).2
    have hb := (mem_filter.mp B.property).2
    have e : A.val.sort (· ≤ ·) = B.val.sort (· ≤ ·) := by
      apply List.ext_getElem?
      intro j
      by_cases hj : j<k
      · exact congrFun h ⟨j,hj⟩
      · have hA : (A.val.sort (· ≤ ·)).length≤j := by rw [length_sort]; omega
        have hB : (B.val.sort (· ≤ ·)).length≤j := by rw [length_sort]; omega
        rw [List.getElem?_eq_none hA,List.getElem?_eq_none hB]
    ext x
    have eq := congrArg (fun L : List (Fin n) => x∈L) e
    simpa using Iff.of_eq eq
  have hh := Fintype.card_le_of_injective f fi
  simpa [CappedNat,lim] using hh

lemma cap_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X≃Y) (r : ℕ) :
    (capped (univ : Finset X) r).card=(capped (univ : Finset Y) r).card := by
  rw [cap_card,cap_card,card_univ,card_univ,Fintype.card_congr e]

lemma slice_bound (m k : ℕ) :
    CappedNat ((2*m)*(2*m)) k ≤ (CappedNat (m*m) k)^4 := by
  let E := Fintype.equivFinOfCardEq (show Fintype.card (Fin 4 × Fin (m*m)) = (2*m)*(2*m) by
    simp only [Fintype.card_prod,Fintype.card_fin]
    ring)
  unfold CappedNat
  have eq : (capped (univ : Finset (Fin ((2*m)*(2*m)))) k).card =
      (capped (univ : Finset (Fin 4 × Fin (m*m))) k).card := (cap_equiv E k).symm
  exact eq ▸ four_caps k

lemma at_least_one (n k : ℕ) : 1≤CappedNat n k := by
  apply card_pos.mpr
  exact ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩⟩

lemma exponent_on_factorial (d : ℕ) (hd : 2≤d) :
    (d*d+1)^d ≤ d.factorial^12 := by
  have a : d*d+1 ≤ d^3 := by
    have h := Nat.mul_le_mul_right (d*d) hd
    rw [show d*(d*d)=d^3 by ring] at h
    have hp : 0<d*d := Nat.mul_pos (by omega) (by omega)
    omega
  let A := d/2
  have hb : d≤(A+1)^2 := by
    have he : d≤2*A+1 := by dsimp [A]; omega
    exact he.trans (by nlinarith only [sq_nonneg (A:ℤ)])
  have hf' : (A+1)^(d-A)≤d.factorial := by
    have e := Nat.factorial_mul_pow_le_factorial (m:=A) (n:=d-A)
    rw [show A+(d-A)=d by dsimp [A]; omega] at e
    exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos A)).trans e
  calc
    _ ≤ (d^3)^d := Nat.pow_le_pow_left a _
    _ = d^(3*d) := by rw [← pow_mul]
    _ ≤ ((A+1)^2)^(3*d) := Nat.pow_le_pow_left hb _
    _ = (A+1)^(6*d) := by rw [← pow_mul]; congr 1; omega
    _ ≤ (A+1)^((d-A)*12) := Nat.pow_le_pow_right (by omega) (by dsimp [A]; omega)
    _ = ((A+1)^(d-A))^12 := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left hf' _

lemma cyclic_size_bound (d k : ℕ) (hd : 2≤d) (he : d=2*(d/2)) (hk : d≤k) :
    CappedNat (d*d) k ≤ (d.factorial*CappedNat ((d/2)*(d/2)) (min ((d/2)*(d/2)) (k-d)))^12 := by
  let m := d/2
  let C := CappedNat (m*m) (k-d)
  have hm : d=2*m := he
  have split := split_cap (α:=Fin (d*d)) k d (k-d) (by omega)
  have first := (one_per_sequence (d*d) d (Nat.mul_pos (by omega) (by omega))).trans
    (exponent_on_factorial d hd)
  have second : CappedNat (d*d) (k-d)≤C^4 := by
    rw [show d*d=(2*m)*(2*m) by conv_lhs => rw [hm]]
    exact slice_bound m (k-d)
  have hC : 1≤C := at_least_one _ _
  have mid : C^4≤C^12 := Nat.pow_le_pow_right (by omega) (by decide)
  have cap : CappedNat (m*m) (min (m*m) (k-d))=C := by
    change (capped (univ : Finset (Fin (m*m))) (min (m*m) (k-d))).card =
      (capped (univ : Finset (Fin (m*m))) (k-d)).card
    have h := cap_cut (univ : Finset (Fin (m*m))) (k-d)
    simpa only [card_univ,Fintype.card_fin] using congrArg card h
  change CappedNat (d*d) k≤(d.factorial*CappedNat (m*m) (min (m*m) (k-d)))^12
  rw [cap,mul_pow]
  exact split.trans (Nat.mul_le_mul first (second.trans mid))

end Size

end PEqualNP.Outside.L_lib_407_aux

namespace PEqualNP.Outside.L_lib_407_aux

open Finset
open scoped Classical

noncomputable section Words

abbrev Rows := ℕ→ℕ→Bool

def numericalPat (n : ℕ) (word site width : ℕ) :=
  (List.range width).foldl (fun acc b => acc ||| ((word.testBit ((site+b)%n)).toNat <<< b)) 0

lemma testBit_bool_shift (a : Bool) (b i : ℕ) :
    (a.toNat <<< b).testBit i = if b=i then a else false := by
  cases a
  · simp
  · rw [Nat.shiftLeft_eq,show true.toNat=1 from rfl,Nat.one_mul,Nat.testBit_two_pow]
    by_cases h : b=i <;> simp [h]

lemma testBit_fold (n word site : ℕ) (s : List ℕ) (acc i : ℕ) :
    (s.foldl (fun acc b => acc ||| ((word.testBit ((site+b)%n)).toNat <<< b)) acc).testBit i =
      (acc.testBit i || (decide (i∈s) && word.testBit ((site+i)%n))) := by
  induction s generalizing acc with
  | nil => simp
  | cons b s ih =>
    rw [List.foldl_cons,ih,Nat.testBit_or,testBit_bool_shift]
    by_cases h : b=i
    · subst b
      cases hi : word.testBit ((site+i)%n) <;> simp [hi]
    · simp [h,Ne.symm h]

lemma testBit_pat (n word site width i : ℕ) :
    (numericalPat n word site width).testBit i =
      (decide (i<width) && word.testBit ((site+i)%n)) := by
  simp [numericalPat,testBit_fold]

lemma intPat (n word site width : ℕ) (h : site+width≤n) :
    numericalPat n word site width = (word >>> site) % 2^width := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_pat,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hj : j<width
  · rw [Nat.mod_eq_of_lt (by omega : site+j<n)]
  · simp [hj]

def seed (w word : ℕ) := word % 2^w
def last (w L word : ℕ) := (word >>> L) % 2^w
def rightBits (w L word : ℕ) := seed w word * 2^w + last w L word

lemma patRight (w L word i : ℕ) (hi : i<w) (hL : w≤L) :
    numericalPat (L+w) word (L+i) (w+1) = (rightBits w L word >>> i) % 2^(w+1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_pat,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases h : j<w+1
  · simp only [decide_eq_true h,Bool.true_and]
    unfold rightBits
    rw [Nat.mul_comm (seed w word) (2^w)]
    have hs : last w L word < 2^w := Nat.mod_lt _ (Nat.two_pow_pos w)
    rw [Nat.testBit_two_pow_mul_add _ hs]
    by_cases hh : i+j<w
    · rw [if_pos hh,Nat.mod_eq_of_lt (by omega : L+i+j<L+w)]
      rw [last,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
      simp [hh,add_assoc]
    · rw [if_neg hh,seed,Nat.testBit_mod_two_pow]
      have hsmall : i+j-w<w := by omega
      have hdiv : (L+i+j)%(L+w)=i+j-w := by
        have e : L+i+j=(i+j-w)+(L+w) := by omega
        rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      rw [hdiv]
      simp [hsmall]
  · simp [h]

def acceptLeft (w L : ℕ) (rows : Rows) (word : ℕ) :=
  (List.range L).all (fun i => rows i ((word >>> i) % (2*2^w)))

def acceptRight (w : ℕ) (rows : Rows) (seed tail : ℕ) :=
  (List.range w).all (fun i => rows i (((seed*2^w+tail) >>> i) % (2*2^w)))

def acceptBoth (w L : ℕ) (rows right : Rows) (word : ℕ) :=
  (List.range (L+w)).all (fun i =>
    let p := numericalPat (L+w) word i (w+1)
    if i<L then rows i p else right (i-L) p)

lemma accept_split (w L : ℕ) (hL : w≤L) (rows right : Rows) (word : ℕ) :
    acceptBoth w L rows right word =
      (acceptLeft w L rows word && acceptRight w right (seed w word) (last w L word)) := by
  unfold acceptBoth acceptLeft acceptRight
  rw [List.range_add,List.all_append]
  congr 1
  · apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor <;> intro h i hi
    · have hlt := List.mem_range.mp hi
      have hh := h i hi
      rwa [if_pos hlt,intPat _ _ _ _ (by omega),pow_succ,Nat.mul_comm] at hh
    · have hlt := List.mem_range.mp hi
      rw [if_pos hlt,intPat _ _ _ _ (by omega),pow_succ,Nat.mul_comm]
      exact h i hi
  · rw [List.all_map]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor <;> intro h i hi
    · have hh := h i hi
      change (if L+i<L then rows (L+i) _ else right (L+i-L) _)=true at hh
      rwa [if_neg (by omega : ¬ L+i<L),Nat.add_sub_cancel_left,
        patRight w L word i (List.mem_range.mp hi) hL,pow_succ,Nat.mul_comm] at hh
    · change (if L+i<L then rows (L+i) _ else right (L+i-L) _)=true
      rw [if_neg (by omega : ¬ L+i<L),Nat.add_sub_cancel_left,
        patRight w L word i (List.mem_range.mp hi) hL,pow_succ,Nat.mul_comm]
      exact h i hi

def mass (w L : ℕ) (rows : Rows) (s z : ℕ) :=
  ((List.range (2^(w+L))).filter (fun bits =>
    seed w bits == s && last w L bits == z && acceptLeft w L rows bits)).length

lemma filter_range_eq (n : ℕ) (f : ℕ→Bool) :
    ((List.range n).filter f).length = ((range n).filter (fun i => f i=true)).card := by
  have hh : ((List.range n).filter f).Nodup := List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hh]
  apply congrArg card
  ext i
  simp [List.mem_range]

lemma mass_fibres (w L : ℕ) (hL : w≤L) (rows right : Rows) :
    ((List.range (2^(L+w))).filter (acceptBoth w L rows right)).length =
      ∑ p : Fin (2^w)×Fin (2^w),
        if acceptRight w right p.1.val p.2.val then mass w L rows p.1.val p.2.val else 0 := by
  let F := (range (2^(L+w))).filter (fun i => acceptBoth w L rows right i=true)
  let proj : ℕ→Fin (2^w)×Fin (2^w) := fun i => (⟨seed w i,Nat.mod_lt _ (Nat.two_pow_pos w)⟩,
    ⟨last w L i,Nat.mod_lt _ (Nat.two_pow_pos w)⟩)
  rw [filter_range_eq]
  change F.card=_
  have eq : F.card=∑ p : Fin (2^w)×Fin (2^w), (F.filter (fun i => proj i=p)).card := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  rw [eq]
  apply sum_congr rfl
  rintro ⟨s,z⟩ _
  by_cases h : acceptRight w right s.val z.val=true
  · rw [if_pos h,mass,filter_range_eq,Nat.add_comm w L]
    apply congrArg card
    ext i
    have ee : proj i=(s,z) ↔ seed w i=s.val ∧ last w L i=z.val := by simp [proj,Prod.mk.injEq,Fin.ext_iff]
    simp only [F,mem_filter,mem_range,accept_split w L hL,ee,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨⟨hi,hp,he⟩,hs,hz⟩
      exact ⟨hi,⟨hs,hz⟩,hp⟩
    · rintro ⟨hi,⟨hs,hz⟩,hp⟩
      exact ⟨⟨hi,hp,by rwa [hs,hz]⟩,hs,hz⟩
  · rw [if_neg h]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨_,ha⟩ := mem_filter.mp hi
    have hs : seed w i=s.val := congrArg (fun p : Fin (2^w)×Fin (2^w) => p.1.val) he
    have hz : last w L i=z.val := congrArg (fun p : Fin (2^w)×Fin (2^w) => p.2.val) he
    rw [accept_split w L hL rows right i,hs,hz,Bool.and_eq_true] at ha
    exact h ha.2

end Words

end PEqualNP.Outside.L_lib_407_aux

namespace PEqualNP.Outside.L_lib_407_aux

open Finset
open scoped Classical

noncomputable section Family

abbrev State (w : ℕ) := Window.State w
abbrev D (w : ℕ) := Window.D w

def closes (w L : ℕ) (l r : Rows) :=
  ((List.range (2^(L+w))).filter (acceptBoth w L l r)).length.testBit 0

def supports (w L : ℕ) (rows : Rows) := Window.occupied (Window.M rows w L)

def goodRows (w L K : ℕ) (l : Rows) :=
  (∀ h ≤ L, Window.width_raw l w h ≤ K) ∧
    ∀ s z : State w, 0 < mass w L l s.val z.val

lemma supports_mem {w L : ℕ} (l : Rows) (s z : State w) :
    (s,z) ∈ supports w L l ↔ (mass w L l s.val z.val).testBit 0=true := by
  rw [supports,Window.occupied_mem,Window.M_raw]
  rfl

lemma to01 : ∀ a : ZMod 2, a ≠ 0 → a=1 := by decide

def countEval {w : ℕ} (A : Finset (State w × State w)) (r : Rows) : Bool :=
  decide ((∑ q : State w × State w,
    if q ∈ A ∧ acceptRight w r q.1.val q.2.val=true then (1:ZMod 2) else 0) ≠ 0)

lemma eval_support (w L : ℕ) (hw : w≤L) (l r : Rows) :
    closes w L l r=countEval (supports w L l) r := by
  apply Bool.eq_iff_iff.mpr
  unfold closes countEval
  rw [Window.odd_nonzero,mass_fibres w L hw,Nat.cast_sum,decide_eq_true_eq]
  have eq :
      (∑ p : State w × State w, ((if acceptRight w r p.1.val p.2.val=true
        then mass w L l p.1.val p.2.val else 0 : ℕ) : ZMod 2)) =
      ∑ p : State w × State w,
        if p ∈ supports w L l ∧ acceptRight w r p.1.val p.2.val=true then (1:ZMod 2) else 0 := by
    apply sum_congr rfl
    rintro ⟨s,z⟩ _
    simp only [supports_mem,Window.odd_nonzero]
    by_cases e : acceptRight w r s.val z.val=true
    · by_cases he : (mass w L l s.val z.val : ZMod 2) = 0
      · simp [e,he]
      · simp [e,he,to01 _ he]
    · simp [e]
  rw [eq]

lemma cap_pair (m r : ℕ) :
    (capped (univ : Finset (Fin m×Fin m)) r).card=CappedNat (m*m) r :=
  cap_equiv finProdFinEquiv r

lemma exact_upper (w L K : ℕ) (hw : w≤L) :
    ∃ enc : Rows→Fin (CappedNat (D w*D w) K),
      ∃ dec : Fin (CappedNat (D w*D w) K)→Rows→Bool,
        ∀ l r, goodRows w L K l → dec (enc l) r=closes w L l r := by
  let A := capped (univ : Finset (State w × State w)) K
  let e : A ≃ Fin (CappedNat (D w*D w) K) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact cap_pair _ _)
  have e0 : (∅ : Finset (State w × State w)) ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩
  let enc (l : Rows) : A := if h : (supports w L l).card ≤ K then
    ⟨supports w L l,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h⟩⟩ else ⟨∅,e0⟩
  refine ⟨fun l => e (enc l),fun c r => countEval (e.symm c).val r,?_⟩
  intro l r hl
  change countEval (e.symm (e (enc l))).val r=closes w L l r
  rw [e.symm_apply_apply,eval_support w L hw]
  have he : (supports w L l).card ≤ K := by rw [supports,← Window.width_card]; exact hl.1 L le_rfl
  simp [enc,he]

def markEmb (k : ℕ) : (State k × State k) ↪ (ℕ × ℕ) :=
  ⟨fun p => (p.1.val,p.2.val),fun _ _ h => Prod.ext (Fin.ext (congrArg Prod.fst h))
    (Fin.ext (congrArg Prod.snd h))⟩

abbrev MarkSet (k r : ℕ) := ↥(capped (univ : Finset (State k×State k)) r)
abbrev Inputs (k r : ℕ) := Equiv.Perm (State (k+1)) × MarkSet k r

def marks {k r : ℕ} (a : MarkSet k r) := a.val.map (markEmb k)

def familyNum (k r : ℕ) := (D (k+1)).factorial * CappedNat (D k*D k) r

lemma inputs_card (k r : ℕ) : Fintype.card (Inputs k r)=familyNum k r := by
  simp only [familyNum,Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Fintype.card_coe]
  rw [cap_pair]

lemma mark_bound {k r : ℕ} (x : MarkSet k r) : ∀ a ∈ marks x, a.1 < D k ∧ a.2 < D k := by
  intro a ha
  obtain ⟨⟨s,z⟩,_,rfl⟩ := mem_map.mp ha
  exact ⟨s.isLt,z.isLt⟩

lemma mark_card_le {k r : ℕ} (x : MarkSet k r) : (marks x).card ≤ r := by
  rw [marks,card_map]
  exact (mem_filter.mp x.property).2

lemma marks_inj {k r : ℕ} : Function.Injective (marks (k:=k) (r:=r)) := by
  intro x y he
  apply Subtype.ext
  exact map_injective _ he

def described {k : ℕ} (p : Equiv.Perm (State (k+1))) (A : Finset (ℕ×ℕ))
    (s z : State (k+1)) : Prop := s=p.symm z ∨ Window.Wanted A s (p.symm z)

lemma described_inj {k r : ℕ} (x y : Inputs k r)
    (h : ∀ s z, described x.1 (marks x.2) s z ↔ described y.1 (marks y.2) s z) : x=y := by
  have lookup (s : State (k+1)) : s=y.1.symm (x.1 s) ∨
      Window.Wanted (marks y.2) s (y.1.symm (x.1 s)) :=
    (h s (x.1 s)).mp (Or.inl (x.1.symm_apply_apply s).symm)
  have odd (s : State (k+1)) (he : s.val % 2=1) : x.1 s=y.1 s := by
    rcases lookup s with hh|hh
    · exact (y.1.apply_symm_apply _).symm.trans (congrArg y.1 hh).symm
    · have hh' := hh.1
      omega
  have hp : x.1=y.1 := by
    apply Equiv.ext
    intro s
    rcases lookup s with e|hm
    · exact (y.1.apply_symm_apply _).symm.trans (congrArg y.1 e).symm
    · let t := y.1.symm (x.1 s)
      have ht : t.val % 2=1 := hm.2.1
      have hval : y.1 t=x.1 s := y.1.apply_symm_apply _
      have hsame : t=s := x.1.injective ((odd t ht).trans hval)
      exact hval.symm.trans (congrArg y.1 hsame)
  apply Prod.ext hp
  apply marks_inj
  ext a
  by_cases hb : a.1 < D k ∧ a.2 < D k
  · have dd : D (k+1)=2*D k := by change 2^(k+1)=2*2^k; rw [pow_succ,Nat.mul_comm]
    let s : State (k+1) := ⟨2*a.1,by change 2*a.1 < D (k+1); rw [dd]; omega⟩
    let t : State (k+1) := ⟨2*a.2+1,by change 2*a.2+1 < D (k+1); rw [dd]; omega⟩
    have hne : s≠t := by intro ee; have := congrArg Fin.val ee; dsimp [s,t] at this; omega
    have e := h s (x.1 t)
    unfold described Window.Wanted at e
    rw [← hp,x.1.symm_apply_apply] at e
    have er : s.val % 2=0 ∧ t.val % 2=1 ∧ (s.val/2,t.val/2)=a := by
      obtain ⟨u,v⟩ := a
      simp [s,t] <;> omega
    simpa [hne,er.1,er.2.1,er.2.2] using e
  · exact iff_of_false (fun ha => hb (mark_bound _ a ha)) (fun ha => hb (mark_bound _ a ha))

lemma divisible_budget (k : ℕ) : D (k+1)/2=D k := Window.half_D k

lemma choose_rows (k L K r : ℕ) (hL : 4*(k+1)*D (k+1)+3*(k+1)*D k ≤ L)
    (hK : D (k+1) < K) (hr : r ≤ K-D (k+1)) :
    ∃ f : Inputs k r → Rows, (∀ x, goodRows (k+1) L K (f x)) ∧
      (∀ x s z, (s,z) ∈ supports (k+1) L (f x) ↔ described x.1 (marks x.2) s z) := by
  have h (x : Inputs k r) :
      ∃ l, goodRows (k+1) L K l ∧
        ∀ s z, (s,z) ∈ supports (k+1) L l ↔ described x.1 (marks x.2) s z := by
    have hC := mark_card_le x.2
    have w := (Window.window_result k L K hL x.1 (marks x.2) (mark_bound x.2)).mpr
      (show D (k+1)+max 1 (marks x.2).card ≤ K by omega)
    obtain ⟨l,hCap,hEnd⟩ := w
    refine ⟨l,⟨hCap,fun s z => (hEnd s z).1⟩,fun s z => ?_⟩
    rw [supports_mem]
    simpa only [described,Fin.ext_iff,mass,seed,last,acceptLeft,Window.mass_raw,Window.H,Window.D]
      using (hEnd s z).2
  choose f h1 h2 using h
  exact ⟨f,h1,h2⟩

lemma input_masks {k L r : ℕ} {f : Inputs k r→Rows}
    (h : ∀ x s z, (s,z) ∈ supports (k+1) L (f x) ↔ described x.1 (marks x.2) s z) :
    Function.Injective (fun x => supports (k+1) L (f x)) := by
  intro x y he
  change supports (k+1) L (f x)=supports (k+1) L (f y) at he
  apply described_inj x y
  intro s z
  rw [← h x,← h y,he]

end Family

end PEqualNP.Outside.L_lib_407_aux

namespace PEqualNP.Outside.L_lib_407_aux

open Finset
open scoped Classical

noncomputable section Rects

abbrev F2 := ZMod 2
abbrev Masks (A : Type) := (A→F2)×(A→F2)

def rectRows (k : ℕ) (q : Masks (State (k+1))) : Rows :=
  fun i pat =>
    (if i=0 then decide (q.2 ⟨seed (k+1) pat,Nat.mod_lt _ (Window.dpos _)⟩ ≠ 0) else true) &&
    (if i=k then decide (q.1 ⟨last (k+1) 1 pat,Nat.mod_lt _ (Window.dpos _)⟩ ≠ 0) else true)

lemma rect_left (k : ℕ) (s z : State (k+1)) :
    seed (k+1) ((s.val*D (k+1)+z.val) % (2*D (k+1)))=z.val := by
  change ((s.val*D (k+1)+z.val)%(2*D (k+1)))%D (k+1)=z.val
  rw [Nat.mul_comm 2,Nat.mod_mul_right_mod,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt z.isLt]

lemma rect_right (k : ℕ) (s z : State (k+1)) :
    last (k+1) 1 (((s.val*D (k+1)+z.val) >>> k) % (2*D (k+1)))=s.val := by
  change ((((s.val*D (k+1)+z.val) >>> k)%(2*D (k+1))) >>> 1)%D (k+1)=s.val
  simp only [Nat.shiftRight_eq_div_pow,show 2^1=2 from rfl]
  rw [Nat.mul_comm 2,Nat.mod_mul_left_div_self,Nat.mod_mod,Nat.div_div_eq_div_mul]
  change ((s.val*D (k+1)+z.val)/D (k+1))%D (k+1)=s.val
  rw [Nat.add_comm,Nat.mul_comm s.val,Nat.add_mul_div_left _ _ (Window.dpos _),
    Nat.div_eq_of_lt z.isLt,zero_add,Nat.mod_eq_of_lt s.isLt]

lemma accept_rect (k : ℕ) (q : Masks (State (k+1))) (s z : State (k+1)) :
    acceptRight (k+1) (rectRows k q) s.val z.val=true ↔ q.1 s≠0 ∧ q.2 z≠0 := by
  rw [acceptRight,List.all_eq_true]
  let p (i : ℕ) := ((s.val*D (k+1)+z.val) >>> i)%(2*D (k+1))
  have h0 : (⟨seed (k+1) (p 0),Nat.mod_lt _ (Window.dpos _)⟩ : State (k+1))=z :=
    Fin.ext (rect_left k s z)
  have hk : (⟨last (k+1) 1 (p k),Nat.mod_lt _ (Window.dpos _)⟩ : State (k+1))=s :=
    Fin.ext (rect_right k s z)
  constructor
  · intro h
    have a : rectRows k q 0 (p 0)=true := h 0 (List.mem_range.mpr (by omega))
    have b : rectRows k q k (p k)=true := h k (List.mem_range.mpr (by omega))
    unfold rectRows at a b
    rw [if_pos rfl,h0,Bool.and_eq_true,decide_eq_true_eq] at a
    rw [if_pos rfl,hk,Bool.and_eq_true,decide_eq_true_eq] at b
    exact ⟨b.2,a.1⟩
  · rintro ⟨hs,hz⟩ i _
    change rectRows k q i (p i)=true
    unfold rectRows
    rw [Bool.and_eq_true]
    constructor
    · by_cases e : i=0
      · subst i
        simp [h0,hz]
      · simp [e]
    · by_cases e : i=k
      · subst i
        simp [hk,hs]
      · simp [e]

def pattern {A : Type} (s : Finset (A×A)) (p : A×A) : F2 :=
  if p ∈ s then 1 else 0

def form {A : Type} [Fintype A] (M : A×A→F2) (x y : A→F2) : F2 :=
  ∑ p : A×A, M p * x p.1 * y p.2

lemma eval_rect (k : ℕ) (P : Finset (State (k+1)×State (k+1)))
    (q : Masks (State (k+1))) :
    countEval P (rectRows k q) = decide (form (pattern P) q.1 q.2 ≠ 0) := by
  unfold countEval form
  congr 2
  apply sum_congr rfl
  rintro ⟨s,z⟩ _
  simp only [accept_rect,Prod.fst,Prod.snd]
  by_cases a : q.1 s=0
  · simp [a]
  by_cases b : q.2 z=0
  · simp [b]
  by_cases h : (s,z)∈P <;> simp [pattern,h,to01 _ a,to01 _ b]

lemma form_add_x {A : Type} [Fintype A] (M : A×A→F2) (x u y : A→F2) :
    form M (x+u) y=form M x y+form M u y := by
  simp [form,Pi.add_apply,mul_add,add_mul,sum_add_distrib]

lemma form_add_y {A : Type} [Fintype A] (M : A×A→F2) (x y v : A→F2) :
    form M x (y+v)=form M x y+form M x v := by
  simp [form,Pi.add_apply,mul_add,sum_add_distrib]

lemma form_add_m {A : Type} [Fintype A] (P Q : A×A→F2) (x y : A→F2) :
    form (P+Q) x y=form P x y+form Q x y := by
  simp [form,Pi.add_apply,add_mul,sum_add_distrib]

def pulse {A : Type} (s : A) (x : A) : F2 := if x=s then 1 else 0

lemma form_pulse {A : Type} [Fintype A] (M : A×A→F2) (s z : A) :
    form M (pulse s) (pulse z)=M (s,z) := by
  unfold form
  rw [sum_eq_single (s,z)]
  · simp [pulse]
  · rintro ⟨x,y⟩ _ h
    by_cases hx : x=s <;> by_cases hy : y=z <;> simp [pulse,hx,hy] at h ⊢
  · simp

def flipRow {A : Type} (s : A) : Equiv.Perm (Masks A) where
  toFun q := (q.1+pulse s,q.2)
  invFun q := (q.1+pulse s,q.2)
  left_inv q := Prod.ext (by ext x; change (q.1 x+pulse s x)+pulse s x=q.1 x; exact
    (show ∀ a b : F2, a+b+b=a by decide) _ _) rfl
  right_inv q := Prod.ext (by ext x; change (q.1 x+pulse s x)+pulse s x=q.1 x; exact
    (show ∀ a b : F2, a+b+b=a by decide) _ _) rfl

def flipCol {A : Type} (z : A) : Equiv.Perm (Masks A) where
  toFun q := (q.1,q.2+pulse z)
  invFun q := (q.1,q.2+pulse z)
  left_inv q := Prod.ext rfl (by ext x; change (q.2 x+pulse z x)+pulse z x=q.2 x; exact
    (show ∀ a b : F2, a+b+b=a by decide) _ _)
  right_inv q := Prod.ext rfl (by ext x; change (q.2 x+pulse z x)+pulse z x=q.2 x; exact
    (show ∀ a b : F2, a+b+b=a by decide) _ _)

lemma form_square {A : Type} [Fintype A] (M : A×A→F2) (s z : A) (q : Masks A) :
    form M q.1 q.2 + form M (flipRow s q).1 (flipRow s q).2 +
      form M (flipCol z q).1 (flipCol z q).2 +
      form M ((flipRow s).trans (flipCol z) q).1 ((flipRow s).trans (flipCol z) q).2 =
      M (s,z) := by
  change form M q.1 q.2 + form M (q.1+pulse s) q.2 +
    form M q.1 (q.2+pulse z) + form M (q.1+pulse s) (q.2+pulse z) = M (s,z)
  simp only [form_add_x,form_add_y,form_pulse]
  exact (show ∀ a b c d : F2, a+(a+b)+(a+c)+((a+b)+(c+d))=d by decide) _ _ _ _

lemma disagree_count {A : Type} [DecidableEq A] [Fintype A] (P Q : Finset (A×A)) (hn : P≠Q) :
    Fintype.card (Masks A) ≤ 4*((univ : Finset (Masks A)).filter (fun q =>
      decide (form (pattern P) q.1 q.2≠0) ≠ decide (form (pattern Q) q.1 q.2≠0))).card := by
  have hnon : ∃ s z, (pattern P + pattern Q) (s,z)≠0 := by
    by_contra! h
    apply hn
    ext ⟨s,z⟩
    have hh := h s z
    change pattern P (s,z)+pattern Q (s,z)=0 at hh
    by_cases hp : (s,z)∈P <;> by_cases hq : (s,z)∈Q <;> simp [pattern,hp,hq] at hh ⊢
  obtain ⟨s,z,hh⟩ := hnon
  let V := pattern P+pattern Q
  change V (s,z)≠0 at hh
  let f (q : Masks A) : ℕ := if form V q.1 q.2≠0 then 1 else 0
  have bad (q : Masks A) :
      (decide (form (pattern P) q.1 q.2≠0) ≠ decide (form (pattern Q) q.1 q.2≠0)) ↔
        form V q.1 q.2≠0 := by
    rw [form_add_m]
    exact (show ∀ a b : F2, (decide (a≠0) ≠ decide (b≠0)) ↔ a+b≠0 by decide) _ _
  have hpoint (q : Masks A) :
      1 ≤ f q + f (flipRow s q) + f (flipCol z q) + f ((flipRow s).trans (flipCol z) q) := by
    by_contra! hn
    have e (x : Masks A) (hp : f x = 0) : form V x.1 x.2=0 := by
      by_contra! hzz
      simp [f,hzz] at hp
    have h := form_square V s z q
    rw [e _ (by omega),e _ (by omega),e _ (by omega),e _ (by omega)] at h
    exact hh (by simpa using h.symm)
  simp_rw [bad]
  rw [card_eq_sum_ones,sum_filter]
  change Fintype.card (Masks A) ≤ 4*(∑ q, f q)
  calc
    _ = ∑ _ : Masks A, (1:ℕ) := by simp
    _ ≤ ∑ q : Masks A, (f q + f (flipRow s q) + f (flipCol z q) +
          f ((flipRow s).trans (flipCol z) q)) := sum_le_sum fun q _ => hpoint q
    _ = _ := by
      simp only [sum_add_distrib]
      rw [Equiv.sum_comp (flipRow s) f,Equiv.sum_comp (flipCol z) f,
        Equiv.sum_comp ((flipRow s).trans (flipCol z)) f]
      ring

end Rects

end PEqualNP.Outside.L_lib_407_aux

namespace PEqualNP.Outside.L_lib_407_aux

open Finset
open scoped Classical

noncomputable section Amplify

def numTrue {A : Type} [Fintype A] (f : A→Bool) : ℕ :=
  ∑ a : A, (f a).toNat

lemma numTrue_card {A : Type} [Fintype A] (f : A→Bool) :
    numTrue f=((univ : Finset A).filter (fun a => f a=true)).card := by
  rw [numTrue,card_eq_sum_ones,sum_filter]
  exact sum_congr rfl fun a _ => by cases h : f a <;> simp [h]

lemma numTrue_not {A : Type} [Fintype A] (f : A→Bool) :
    numTrue (fun a => !f a)+numTrue f=Fintype.card A := by
  rw [numTrue,numTrue,← sum_add_distrib,← card_univ,card_eq_sum_ones]
  exact sum_congr rfl fun a _ => by cases h : f a <;> simp [h]

def atLeast {R : ℕ} (bad : Fin R→Bool) (n j : ℕ) : ℕ :=
  ∑ ts : Fin n→Fin R, if j ≤ numTrue (fun i => bad (ts i)) then 1 else 0

def ideal : ℕ → ℕ → ℕ
  | n,0 => 3^n
  | 0,_+1 => 0
  | n+1,j+1 => 2*ideal n (j+1)+ideal n j

lemma ideal_step (n j : ℕ) : ideal (n+1) (j+1)=2*ideal n (j+1)+ideal n j := rfl

lemma ideal_mono (n j : ℕ) : ideal n (j+1) ≤ ideal n j := by
  induction n generalizing j with
  | zero => cases j <;> simp [ideal]
  | succ n ih =>
    cases j with
    | zero =>
      change 2*ideal n 1+ideal n 0 ≤ 3^(n+1)
      have hp : 2*ideal n 1 ≤ 2*ideal n 0 := Nat.mul_le_mul_left 2 (ih 0)
      rw [show ideal n 0=3^n by simp [ideal]] at hp ⊢
      rw [pow_succ]
      omega
    | succ j =>
      exact Nat.add_le_add (Nat.mul_le_mul_left 2 (ih (j+1))) (ih j)

lemma atLeast_step {R : ℕ} (bad : Fin R→Bool) (n j : ℕ) :
    atLeast bad (n+1) (j+1) =
      (R-numTrue bad)*atLeast bad n (j+1)+numTrue bad*atLeast bad n j := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin R)
  unfold atLeast
  rw [← e.sum_comp,Fintype.sum_prod_type]
  let A := atLeast bad n (j+1)
  let B := atLeast bad n j
  have eq (a : Fin R) (ts : Fin n→Fin R) :
      numTrue (fun i => bad (e (a,ts) i)) = (bad a).toNat+numTrue (fun i => bad (ts i)) := by
    rw [numTrue,Fin.sum_univ_succ]
    simp [e,Fin.consEquiv,numTrue]
  simp_rw [eq]
  change (∑ a : Fin R, ∑ ts : Fin n→Fin R, if j+1 ≤ (bad a).toNat+numTrue
    (fun i => bad (ts i)) then (1:ℕ) else 0) =
      (R-numTrue bad)*A+numTrue bad*B
  have hh (a : Fin R) :
      (∑ ts : Fin n→Fin R, if j+1 ≤ (bad a).toNat+numTrue (fun i => bad (ts i))
        then (1:ℕ) else 0) = (if bad a then B else A) := by
    cases ha : bad a
    · simp [ha,A,atLeast]
    · simp only [ha,Bool.toNat_true,ite_true]
      unfold B at *
      unfold atLeast
      apply sum_congr rfl
      intro ts _
      have e : j+1 ≤ 1+numTrue (fun i => bad (ts i)) ↔
          j ≤ numTrue (fun i => bad (ts i)) := by omega
      simp only [e]
  simp_rw [hh]
  calc
    _ = ∑ a : Fin R, ((1-(bad a).toNat)*A+(bad a).toNat*B) := by
      apply sum_congr rfl
      intro a _
      cases h : bad a <;> simp [h]
    _ = _ := by
      rw [sum_add_distrib,← sum_mul,← sum_mul]
      change (∑ a : Fin R, (1 - (bad a).toNat))*A+numTrue bad*B=_
      have e : (∑ a : Fin R, (1 - (bad a).toNat)) = numTrue (fun a => !bad a) := by
        apply sum_congr rfl
        intro a _
        cases h : bad a <;> simp [h]
      rw [e]
      have h := numTrue_not bad
      simp only [Fintype.card_fin] at h
      have he : numTrue (fun a => !bad a)=R-numTrue bad := by omega
      rw [he]

lemma mixture (R q A B : ℕ) (hq : 3*q ≤ R) (h : A ≤ B) :
    3*(R-q)*A + (3*q)*B ≤ R*(2*A+B) := by
  let C := B-A
  have hB : B=A+C := by dsimp [C]; omega
  have hR : R-q+q=R := by omega
  calc
    _ = 3*(R-q+q)*A+(3*q)*C := by rw [hB]; ring
    _ = R*(3*A)+(3*q)*C := by rw [hR]; ring
    _ ≤ R*(3*A)+R*C := Nat.add_le_add_left (Nat.mul_le_mul_right _ hq) _
    _ = _ := by rw [hB]; ring

lemma atLeast_bound {R : ℕ} (bad : Fin R→Bool) (hbad : 3*numTrue bad ≤ R) (n j : ℕ) :
    3^n * atLeast bad n j ≤ R^n * ideal n j := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp [atLeast,numTrue,ideal]
  | succ n ih =>
    cases j with
    | zero => simp [atLeast,ideal,nsmul_eq_mul,Nat.mul_comm,Fintype.card_pi_const]
    | succ j =>
      rw [atLeast_step]
      let q := numTrue bad
      let T := atLeast bad n (j+1)
      let U := atLeast bad n j
      let A := ideal n (j+1)
      let B := ideal n j
      change 3^(n+1)*((R-q)*T+q*U) ≤ R^(n+1)*(2*A+B)
      calc
        _ = (3*(R-q))*(3^n*T)+(3*q)*(3^n*U) := by rw [pow_succ]; ring
        _ ≤ (3*(R-q))*(R^n*A)+(3*q)*(R^n*B) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (ih (j+1))) (Nat.mul_le_mul_left _ (ih j))
        _ = R^n*(3*(R-q)*A+(3*q)*B) := by ring
        _ ≤ R^n*(R*(2*A+B)) := Nat.mul_le_mul_left _ (mixture _ _ _ _ hbad (ideal_mono n j))
        _ = _ := by rw [pow_succ]; ring

set_option maxRecDepth 4096 in
lemma ideal_twenty_one : 16*ideal 21 11 ≤ 3^21 := by
  have e0_11 : ideal 0 11 = 0 := rfl
  have e0_10 : ideal 0 10 = 0 := rfl
  have e1_11 : ideal 1 11 = 0 := by
    rw [ideal_step 0 10,e0_11,e0_10]
  have e0_9 : ideal 0 9 = 0 := rfl
  have e1_10 : ideal 1 10 = 0 := by
    rw [ideal_step 0 9,e0_10,e0_9]
  have e2_11 : ideal 2 11 = 0 := by
    rw [ideal_step 1 10,e1_11,e1_10]
  have e0_8 : ideal 0 8 = 0 := rfl
  have e1_9 : ideal 1 9 = 0 := by
    rw [ideal_step 0 8,e0_9,e0_8]
  have e2_10 : ideal 2 10 = 0 := by
    rw [ideal_step 1 9,e1_10,e1_9]
  have e3_11 : ideal 3 11 = 0 := by
    rw [ideal_step 2 10,e2_11,e2_10]
  have e0_7 : ideal 0 7 = 0 := rfl
  have e1_8 : ideal 1 8 = 0 := by
    rw [ideal_step 0 7,e0_8,e0_7]
  have e2_9 : ideal 2 9 = 0 := by
    rw [ideal_step 1 8,e1_9,e1_8]
  have e3_10 : ideal 3 10 = 0 := by
    rw [ideal_step 2 9,e2_10,e2_9]
  have e4_11 : ideal 4 11 = 0 := by
    rw [ideal_step 3 10,e3_11,e3_10]
  have e0_6 : ideal 0 6 = 0 := rfl
  have e1_7 : ideal 1 7 = 0 := by
    rw [ideal_step 0 6,e0_7,e0_6]
  have e2_8 : ideal 2 8 = 0 := by
    rw [ideal_step 1 7,e1_8,e1_7]
  have e3_9 : ideal 3 9 = 0 := by
    rw [ideal_step 2 8,e2_9,e2_8]
  have e4_10 : ideal 4 10 = 0 := by
    rw [ideal_step 3 9,e3_10,e3_9]
  have e5_11 : ideal 5 11 = 0 := by
    rw [ideal_step 4 10,e4_11,e4_10]
  have e0_5 : ideal 0 5 = 0 := rfl
  have e1_6 : ideal 1 6 = 0 := by
    rw [ideal_step 0 5,e0_6,e0_5]
  have e2_7 : ideal 2 7 = 0 := by
    rw [ideal_step 1 6,e1_7,e1_6]
  have e3_8 : ideal 3 8 = 0 := by
    rw [ideal_step 2 7,e2_8,e2_7]
  have e4_9 : ideal 4 9 = 0 := by
    rw [ideal_step 3 8,e3_9,e3_8]
  have e5_10 : ideal 5 10 = 0 := by
    rw [ideal_step 4 9,e4_10,e4_9]
  have e6_11 : ideal 6 11 = 0 := by
    rw [ideal_step 5 10,e5_11,e5_10]
  have e0_4 : ideal 0 4 = 0 := rfl
  have e1_5 : ideal 1 5 = 0 := by
    rw [ideal_step 0 4,e0_5,e0_4]
  have e2_6 : ideal 2 6 = 0 := by
    rw [ideal_step 1 5,e1_6,e1_5]
  have e3_7 : ideal 3 7 = 0 := by
    rw [ideal_step 2 6,e2_7,e2_6]
  have e4_8 : ideal 4 8 = 0 := by
    rw [ideal_step 3 7,e3_8,e3_7]
  have e5_9 : ideal 5 9 = 0 := by
    rw [ideal_step 4 8,e4_9,e4_8]
  have e6_10 : ideal 6 10 = 0 := by
    rw [ideal_step 5 9,e5_10,e5_9]
  have e7_11 : ideal 7 11 = 0 := by
    rw [ideal_step 6 10,e6_11,e6_10]
  have e0_3 : ideal 0 3 = 0 := rfl
  have e1_4 : ideal 1 4 = 0 := by
    rw [ideal_step 0 3,e0_4,e0_3]
  have e2_5 : ideal 2 5 = 0 := by
    rw [ideal_step 1 4,e1_5,e1_4]
  have e3_6 : ideal 3 6 = 0 := by
    rw [ideal_step 2 5,e2_6,e2_5]
  have e4_7 : ideal 4 7 = 0 := by
    rw [ideal_step 3 6,e3_7,e3_6]
  have e5_8 : ideal 5 8 = 0 := by
    rw [ideal_step 4 7,e4_8,e4_7]
  have e6_9 : ideal 6 9 = 0 := by
    rw [ideal_step 5 8,e5_9,e5_8]
  have e7_10 : ideal 7 10 = 0 := by
    rw [ideal_step 6 9,e6_10,e6_9]
  have e8_11 : ideal 8 11 = 0 := by
    rw [ideal_step 7 10,e7_11,e7_10]
  have e0_2 : ideal 0 2 = 0 := rfl
  have e1_3 : ideal 1 3 = 0 := by
    rw [ideal_step 0 2,e0_3,e0_2]
  have e2_4 : ideal 2 4 = 0 := by
    rw [ideal_step 1 3,e1_4,e1_3]
  have e3_5 : ideal 3 5 = 0 := by
    rw [ideal_step 2 4,e2_5,e2_4]
  have e4_6 : ideal 4 6 = 0 := by
    rw [ideal_step 3 5,e3_6,e3_5]
  have e5_7 : ideal 5 7 = 0 := by
    rw [ideal_step 4 6,e4_7,e4_6]
  have e6_8 : ideal 6 8 = 0 := by
    rw [ideal_step 5 7,e5_8,e5_7]
  have e7_9 : ideal 7 9 = 0 := by
    rw [ideal_step 6 8,e6_9,e6_8]
  have e8_10 : ideal 8 10 = 0 := by
    rw [ideal_step 7 9,e7_10,e7_9]
  have e9_11 : ideal 9 11 = 0 := by
    rw [ideal_step 8 10,e8_11,e8_10]
  have e0_1 : ideal 0 1 = 0 := rfl
  have e1_2 : ideal 1 2 = 0 := by
    rw [ideal_step 0 1,e0_2,e0_1]
  have e2_3 : ideal 2 3 = 0 := by
    rw [ideal_step 1 2,e1_3,e1_2]
  have e3_4 : ideal 3 4 = 0 := by
    rw [ideal_step 2 3,e2_4,e2_3]
  have e4_5 : ideal 4 5 = 0 := by
    rw [ideal_step 3 4,e3_5,e3_4]
  have e5_6 : ideal 5 6 = 0 := by
    rw [ideal_step 4 5,e4_6,e4_5]
  have e6_7 : ideal 6 7 = 0 := by
    rw [ideal_step 5 6,e5_7,e5_6]
  have e7_8 : ideal 7 8 = 0 := by
    rw [ideal_step 6 7,e6_8,e6_7]
  have e8_9 : ideal 8 9 = 0 := by
    rw [ideal_step 7 8,e7_9,e7_8]
  have e9_10 : ideal 9 10 = 0 := by
    rw [ideal_step 8 9,e8_10,e8_9]
  have e10_11 : ideal 10 11 = 0 := by
    rw [ideal_step 9 10,e9_11,e9_10]
  have e0_0 : ideal 0 0 = 1 := rfl
  have e1_1 : ideal 1 1 = 1 := by
    rw [ideal_step 0 0,e0_1,e0_0]
  have e2_2 : ideal 2 2 = 1 := by
    rw [ideal_step 1 1,e1_2,e1_1]
  have e3_3 : ideal 3 3 = 1 := by
    rw [ideal_step 2 2,e2_3,e2_2]
  have e4_4 : ideal 4 4 = 1 := by
    rw [ideal_step 3 3,e3_4,e3_3]
  have e5_5 : ideal 5 5 = 1 := by
    rw [ideal_step 4 4,e4_5,e4_4]
  have e6_6 : ideal 6 6 = 1 := by
    rw [ideal_step 5 5,e5_6,e5_5]
  have e7_7 : ideal 7 7 = 1 := by
    rw [ideal_step 6 6,e6_7,e6_6]
  have e8_8 : ideal 8 8 = 1 := by
    rw [ideal_step 7 7,e7_8,e7_7]
  have e9_9 : ideal 9 9 = 1 := by
    rw [ideal_step 8 8,e8_9,e8_8]
  have e10_10 : ideal 10 10 = 1 := by
    rw [ideal_step 9 9,e9_10,e9_9]
  have e11_11 : ideal 11 11 = 1 := by
    rw [ideal_step 10 10,e10_11,e10_10]
  have e1_0 : ideal 1 0 = 3 := rfl
  have e2_1 : ideal 2 1 = 5 := by
    rw [ideal_step 1 0,e1_1,e1_0]
  have e3_2 : ideal 3 2 = 7 := by
    rw [ideal_step 2 1,e2_2,e2_1]
  have e4_3 : ideal 4 3 = 9 := by
    rw [ideal_step 3 2,e3_3,e3_2]
  have e5_4 : ideal 5 4 = 11 := by
    rw [ideal_step 4 3,e4_4,e4_3]
  have e6_5 : ideal 6 5 = 13 := by
    rw [ideal_step 5 4,e5_5,e5_4]
  have e7_6 : ideal 7 6 = 15 := by
    rw [ideal_step 6 5,e6_6,e6_5]
  have e8_7 : ideal 8 7 = 17 := by
    rw [ideal_step 7 6,e7_7,e7_6]
  have e9_8 : ideal 9 8 = 19 := by
    rw [ideal_step 8 7,e8_8,e8_7]
  have e10_9 : ideal 10 9 = 21 := by
    rw [ideal_step 9 8,e9_9,e9_8]
  have e11_10 : ideal 11 10 = 23 := by
    rw [ideal_step 10 9,e10_10,e10_9]
  have e12_11 : ideal 12 11 = 25 := by
    rw [ideal_step 11 10,e11_11,e11_10]
  have e2_0 : ideal 2 0 = 9 := rfl
  have e3_1 : ideal 3 1 = 19 := by
    rw [ideal_step 2 0,e2_1,e2_0]
  have e4_2 : ideal 4 2 = 33 := by
    rw [ideal_step 3 1,e3_2,e3_1]
  have e5_3 : ideal 5 3 = 51 := by
    rw [ideal_step 4 2,e4_3,e4_2]
  have e6_4 : ideal 6 4 = 73 := by
    rw [ideal_step 5 3,e5_4,e5_3]
  have e7_5 : ideal 7 5 = 99 := by
    rw [ideal_step 6 4,e6_5,e6_4]
  have e8_6 : ideal 8 6 = 129 := by
    rw [ideal_step 7 5,e7_6,e7_5]
  have e9_7 : ideal 9 7 = 163 := by
    rw [ideal_step 8 6,e8_7,e8_6]
  have e10_8 : ideal 10 8 = 201 := by
    rw [ideal_step 9 7,e9_8,e9_7]
  have e11_9 : ideal 11 9 = 243 := by
    rw [ideal_step 10 8,e10_9,e10_8]
  have e12_10 : ideal 12 10 = 289 := by
    rw [ideal_step 11 9,e11_10,e11_9]
  have e13_11 : ideal 13 11 = 339 := by
    rw [ideal_step 12 10,e12_11,e12_10]
  have e3_0 : ideal 3 0 = 27 := rfl
  have e4_1 : ideal 4 1 = 65 := by
    rw [ideal_step 3 0,e3_1,e3_0]
  have e5_2 : ideal 5 2 = 131 := by
    rw [ideal_step 4 1,e4_2,e4_1]
  have e6_3 : ideal 6 3 = 233 := by
    rw [ideal_step 5 2,e5_3,e5_2]
  have e7_4 : ideal 7 4 = 379 := by
    rw [ideal_step 6 3,e6_4,e6_3]
  have e8_5 : ideal 8 5 = 577 := by
    rw [ideal_step 7 4,e7_5,e7_4]
  have e9_6 : ideal 9 6 = 835 := by
    rw [ideal_step 8 5,e8_6,e8_5]
  have e10_7 : ideal 10 7 = 1161 := by
    rw [ideal_step 9 6,e9_7,e9_6]
  have e11_8 : ideal 11 8 = 1563 := by
    rw [ideal_step 10 7,e10_8,e10_7]
  have e12_9 : ideal 12 9 = 2049 := by
    rw [ideal_step 11 8,e11_9,e11_8]
  have e13_10 : ideal 13 10 = 2627 := by
    rw [ideal_step 12 9,e12_10,e12_9]
  have e14_11 : ideal 14 11 = 3305 := by
    rw [ideal_step 13 10,e13_11,e13_10]
  have e4_0 : ideal 4 0 = 81 := rfl
  have e5_1 : ideal 5 1 = 211 := by
    rw [ideal_step 4 0,e4_1,e4_0]
  have e6_2 : ideal 6 2 = 473 := by
    rw [ideal_step 5 1,e5_2,e5_1]
  have e7_3 : ideal 7 3 = 939 := by
    rw [ideal_step 6 2,e6_3,e6_2]
  have e8_4 : ideal 8 4 = 1697 := by
    rw [ideal_step 7 3,e7_4,e7_3]
  have e9_5 : ideal 9 5 = 2851 := by
    rw [ideal_step 8 4,e8_5,e8_4]
  have e10_6 : ideal 10 6 = 4521 := by
    rw [ideal_step 9 5,e9_6,e9_5]
  have e11_7 : ideal 11 7 = 6843 := by
    rw [ideal_step 10 6,e10_7,e10_6]
  have e12_8 : ideal 12 8 = 9969 := by
    rw [ideal_step 11 7,e11_8,e11_7]
  have e13_9 : ideal 13 9 = 14067 := by
    rw [ideal_step 12 8,e12_9,e12_8]
  have e14_10 : ideal 14 10 = 19321 := by
    rw [ideal_step 13 9,e13_10,e13_9]
  have e15_11 : ideal 15 11 = 25931 := by
    rw [ideal_step 14 10,e14_11,e14_10]
  have e5_0 : ideal 5 0 = 243 := rfl
  have e6_1 : ideal 6 1 = 665 := by
    rw [ideal_step 5 0,e5_1,e5_0]
  have e7_2 : ideal 7 2 = 1611 := by
    rw [ideal_step 6 1,e6_2,e6_1]
  have e8_3 : ideal 8 3 = 3489 := by
    rw [ideal_step 7 2,e7_3,e7_2]
  have e9_4 : ideal 9 4 = 6883 := by
    rw [ideal_step 8 3,e8_4,e8_3]
  have e10_5 : ideal 10 5 = 12585 := by
    rw [ideal_step 9 4,e9_5,e9_4]
  have e11_6 : ideal 11 6 = 21627 := by
    rw [ideal_step 10 5,e10_6,e10_5]
  have e12_7 : ideal 12 7 = 35313 := by
    rw [ideal_step 11 6,e11_7,e11_6]
  have e13_8 : ideal 13 8 = 55251 := by
    rw [ideal_step 12 7,e12_8,e12_7]
  have e14_9 : ideal 14 9 = 83385 := by
    rw [ideal_step 13 8,e13_9,e13_8]
  have e15_10 : ideal 15 10 = 122027 := by
    rw [ideal_step 14 9,e14_10,e14_9]
  have e16_11 : ideal 16 11 = 173889 := by
    rw [ideal_step 15 10,e15_11,e15_10]
  have e6_0 : ideal 6 0 = 729 := rfl
  have e7_1 : ideal 7 1 = 2059 := by
    rw [ideal_step 6 0,e6_1,e6_0]
  have e8_2 : ideal 8 2 = 5281 := by
    rw [ideal_step 7 1,e7_2,e7_1]
  have e9_3 : ideal 9 3 = 12259 := by
    rw [ideal_step 8 2,e8_3,e8_2]
  have e10_4 : ideal 10 4 = 26025 := by
    rw [ideal_step 9 3,e9_4,e9_3]
  have e11_5 : ideal 11 5 = 51195 := by
    rw [ideal_step 10 4,e10_5,e10_4]
  have e12_6 : ideal 12 6 = 94449 := by
    rw [ideal_step 11 5,e11_6,e11_5]
  have e13_7 : ideal 13 7 = 165075 := by
    rw [ideal_step 12 6,e12_7,e12_6]
  have e14_8 : ideal 14 8 = 275577 := by
    rw [ideal_step 13 7,e13_8,e13_7]
  have e15_9 : ideal 15 9 = 442347 := by
    rw [ideal_step 14 8,e14_9,e14_8]
  have e16_10 : ideal 16 10 = 686401 := by
    rw [ideal_step 15 9,e15_10,e15_9]
  have e17_11 : ideal 17 11 = 1034179 := by
    rw [ideal_step 16 10,e16_11,e16_10]
  have e7_0 : ideal 7 0 = 2187 := rfl
  have e8_1 : ideal 8 1 = 6305 := by
    rw [ideal_step 7 0,e7_1,e7_0]
  have e9_2 : ideal 9 2 = 16867 := by
    rw [ideal_step 8 1,e8_2,e8_1]
  have e10_3 : ideal 10 3 = 41385 := by
    rw [ideal_step 9 2,e9_3,e9_2]
  have e11_4 : ideal 11 4 = 93435 := by
    rw [ideal_step 10 3,e10_4,e10_3]
  have e12_5 : ideal 12 5 = 195825 := by
    rw [ideal_step 11 4,e11_5,e11_4]
  have e13_6 : ideal 13 6 = 384723 := by
    rw [ideal_step 12 5,e12_6,e12_5]
  have e14_7 : ideal 14 7 = 714873 := by
    rw [ideal_step 13 6,e13_7,e13_6]
  have e15_8 : ideal 15 8 = 1266027 := by
    rw [ideal_step 14 7,e14_8,e14_7]
  have e16_9 : ideal 16 9 = 2150721 := by
    rw [ideal_step 15 8,e15_9,e15_8]
  have e17_10 : ideal 17 10 = 3523523 := by
    rw [ideal_step 16 9,e16_10,e16_9]
  have e18_11 : ideal 18 11 = 5591881 := by
    rw [ideal_step 17 10,e17_11,e17_10]
  have e8_0 : ideal 8 0 = 6561 := rfl
  have e9_1 : ideal 9 1 = 19171 := by
    rw [ideal_step 8 0,e8_1,e8_0]
  have e10_2 : ideal 10 2 = 52905 := by
    rw [ideal_step 9 1,e9_2,e9_1]
  have e11_3 : ideal 11 3 = 135675 := by
    rw [ideal_step 10 2,e10_3,e10_2]
  have e12_4 : ideal 12 4 = 322545 := by
    rw [ideal_step 11 3,e11_4,e11_3]
  have e13_5 : ideal 13 5 = 714195 := by
    rw [ideal_step 12 4,e12_5,e12_4]
  have e14_6 : ideal 14 6 = 1483641 := by
    rw [ideal_step 13 5,e13_6,e13_5]
  have e15_7 : ideal 15 7 = 2913387 := by
    rw [ideal_step 14 6,e14_7,e14_6]
  have e16_8 : ideal 16 8 = 5445441 := by
    rw [ideal_step 15 7,e15_8,e15_7]
  have e17_9 : ideal 17 9 = 9746883 := by
    rw [ideal_step 16 8,e16_9,e16_8]
  have e18_10 : ideal 18 10 = 16793929 := by
    rw [ideal_step 17 9,e17_10,e17_9]
  have e19_11 : ideal 19 11 = 27977691 := by
    rw [ideal_step 18 10,e18_11,e18_10]
  have e9_0 : ideal 9 0 = 19683 := rfl
  have e10_1 : ideal 10 1 = 58025 := by
    rw [ideal_step 9 0,e9_1,e9_0]
  have e11_2 : ideal 11 2 = 163835 := by
    rw [ideal_step 10 1,e10_2,e10_1]
  have e12_3 : ideal 12 3 = 435185 := by
    rw [ideal_step 11 2,e11_3,e11_2]
  have e13_4 : ideal 13 4 = 1080275 := by
    rw [ideal_step 12 3,e12_4,e12_3]
  have e14_5 : ideal 14 5 = 2508665 := by
    rw [ideal_step 13 4,e13_5,e13_4]
  have e15_6 : ideal 15 6 = 5475947 := by
    rw [ideal_step 14 5,e14_6,e14_5]
  have e16_7 : ideal 16 7 = 11302721 := by
    rw [ideal_step 15 6,e15_7,e15_6]
  have e17_8 : ideal 17 8 = 22193603 := by
    rw [ideal_step 16 7,e16_8,e16_7]
  have e18_9 : ideal 18 9 = 41687369 := by
    rw [ideal_step 17 8,e17_9,e17_8]
  have e19_10 : ideal 19 10 = 75275227 := by
    rw [ideal_step 18 9,e18_10,e18_9]
  have e20_11 : ideal 20 11 = 131230609 := by
    rw [ideal_step 19 10,e19_11,e19_10]
  have e10_0 : ideal 10 0 = 59049 := rfl
  have e11_1 : ideal 11 1 = 175099 := by
    rw [ideal_step 10 0,e10_1,e10_0]
  have e12_2 : ideal 12 2 = 502769 := by
    rw [ideal_step 11 1,e11_2,e11_1]
  have e13_3 : ideal 13 3 = 1373139 := by
    rw [ideal_step 12 2,e12_3,e12_2]
  have e14_4 : ideal 14 4 = 3533689 := by
    rw [ideal_step 13 3,e13_4,e13_3]
  have e15_5 : ideal 15 5 = 8551019 := by
    rw [ideal_step 14 4,e14_5,e14_4]
  have e16_6 : ideal 16 6 = 19502913 := by
    rw [ideal_step 15 5,e15_6,e15_5]
  have e17_7 : ideal 17 7 = 42108355 := by
    rw [ideal_step 16 6,e16_7,e16_6]
  have e18_8 : ideal 18 8 = 86495561 := by
    rw [ideal_step 17 7,e17_8,e17_7]
  have e19_9 : ideal 19 9 = 169870299 := by
    rw [ideal_step 18 8,e18_9,e18_8]
  have e20_10 : ideal 20 10 = 320420753 := by
    rw [ideal_step 19 9,e19_10,e19_9]
  have e21_11 : ideal 21 11 = 582881971 := by
    rw [ideal_step 20 10,e20_11,e20_10]
  rw [e21_11]
  decide

lemma amplification_tail {R : ℕ} (bad : Fin R→Bool) (hbad : 3*numTrue bad≤R) :
    16*atLeast bad 21 11 ≤ R^21 := by
  have h := Nat.mul_le_mul_left 16 (atLeast_bound bad hbad 21 11)
  apply Nat.le_of_mul_le_mul_left (c:=3^21) _ (by positivity)
  calc
    _ = 16*(3^21*atLeast bad 21 11) := by ring
    _ ≤ 16*(R^21*ideal 21 11) := h
    _ = R^21*(16*ideal 21 11) := by ring
    _ ≤ R^21*3^21 := Nat.mul_le_mul_left _ ideal_twenty_one
    _ = _ := by ring

def vote (messages : Fin 21→Bool) : Bool := decide (11≤numTrue messages)

lemma vote_bad (messages : Fin 21→Bool) (v : Bool) :
    (vote messages != v).toNat = if 11≤numTrue (fun i => messages i != v) then 1 else 0 := by
  have e := numTrue_not messages
  simp only [Fintype.card_fin] at e
  cases v
  · simp [vote]
    split <;> simp_all
  · have hh : (11≤numTrue (fun i => !messages i)) ↔ ¬ 11≤numTrue messages := by omega
    simp [vote,hh]
    split <;> simp_all

lemma fixed_errors {R : ℕ} (f : Fin R→Bool) (v : Bool)
    (hgood : 2*R≤3*numTrue (fun i => f i == v)) :
    16*numTrue (fun ts : Fin 21→Fin R => vote (fun i => f (ts i)) != v) ≤ R^21 := by
  let bad : Fin R→Bool := fun i => f i != v
  have eq : numTrue bad+numTrue (fun i => f i == v)=R := by
    have ee : (fun i => !(f i == v)) = bad := by
      funext i
      change (!(f i == v)) = (f i != v)
      cases v <;> cases (f i) <;> rfl
    have hh := numTrue_not (fun i => f i == v)
    rw [ee] at hh
    simpa only [Fintype.card_fin] using hh
  have hbad : 3*numTrue bad ≤ R := by omega
  have h := amplification_tail bad hbad
  unfold numTrue
  simp_rw [vote_bad]
  exact h

end Amplify

end PEqualNP.Outside.L_lib_407_aux

namespace PEqualNP.Outside.L_lib_407_aux

open Finset
open scoped Classical

noncomputable section Final

def distance {Y : Type} [Fintype Y] (f g : Y→Bool) :=
  numTrue (fun y => f y != g y)

lemma dist_symm {Y : Type} [Fintype Y] (f g : Y→Bool) : distance f g=distance g f := by
  exact sum_congr rfl fun y _ => by cases a : f y <;> cases b : g y <;> simp [a,b]

lemma dist_triangle {Y : Type} [Fintype Y] (f g k : Y→Bool) :
    distance f g ≤ distance f k+distance k g := by
  unfold distance numTrue
  rw [← sum_add_distrib]
  exact sum_le_sum fun y _ => by
    cases a : f y <;> cases b : g y <;> cases c : k y <;> simp [a,b,c]

lemma pick_error_bound {C X Y : Type} [Fintype C] [Fintype X] [Fintype Y] [Nonempty C]
    (f : C→X→Y→ℕ) (a : ℕ)
    (h : ∀ x y, a*(∑ c, f c x y)≤Fintype.card C) :
    ∃ c, a*(∑ x, ∑ y, f c x y)≤Fintype.card X*Fintype.card Y := by
  have hg :
      (∑ c : C, a*(∑ x, ∑ y, f c x y))≤Fintype.card C*(Fintype.card X*Fintype.card Y) := by
    have eq : (∑ x : X, ∑ y : Y, Fintype.card C) =
        Fintype.card C*(Fintype.card X*Fintype.card Y) := by simp [nsmul_eq_mul,mul_comm,mul_left_comm]
    rw [← eq]
    simp_rw [mul_sum]
    calc
      _ = ∑ x : X, ∑ c : C, ∑ y : Y, a * f c x y := sum_comm
      _ = ∑ x : X, ∑ y : Y, ∑ c : C, a * f c x y :=
        sum_congr rfl (fun _ _ => sum_comm)
      _ ≤ _ := sum_le_sum fun x _ => sum_le_sum fun y _ => by rw [← mul_sum]; exact h x y
  by_contra! hn
  let v : C := Classical.choice inferInstance
  have hp := sum_lt_sum (s:=(univ : Finset C)) (fun c _ => (hn c).le)
    ⟨v,mem_univ _,hn v⟩
  simp only [sum_const,card_univ,nsmul_eq_mul] at hp
  exact (not_lt_of_ge hg) hp

lemma half_decode {X Y C : Type} [Fintype X] [Fintype Y] [Fintype C] [Nonempty Y]
    (eval : X→Y→Bool)
    (sep : ∀ {x z}, x≠z → Fintype.card Y ≤ 4*distance (eval x) (eval z))
    (send : X→C) (dec : C→Y→Bool)
    (he : 16*(∑ x, distance (dec (send x)) (eval x))≤Fintype.card X*Fintype.card Y) :
    Fintype.card X ≤ 2*Fintype.card C := by
  let N := Fintype.card X
  let M := Fintype.card Y
  let pred (x : X) := dec (send x)
  let err (x : X) := distance (pred x) (eval x)
  let G : Finset X := univ.filter (fun x => 8*err x < M)
  let B : Finset X := univ.filter (fun x => ¬8*err x < M)
  change 16*(∑ x, err x)≤N*M at he
  have hM : 0<M := Fintype.card_pos
  have hb : B.card*M≤8*(∑ x, err x) := by
    rw [mul_sum]
    calc
      _ = ∑ _ ∈ B, M := by simp [nsmul_eq_mul]
      _ ≤ ∑ x ∈ B, 8*err x := sum_le_sum fun x hx => le_of_not_gt (mem_filter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; exact Nat.zero_le _)
  have hn : 2*B.card≤N := by
    apply Nat.le_of_mul_le_mul_right (c:=M) _ hM
    calc
      _ = 2*(B.card*M) := by ring
      _ ≤ 2*(8*(∑ x, err x)) := Nat.mul_le_mul_left 2 hb
      _ = 16*(∑ x, err x) := by ring
      _ ≤ _ := he
  have hGB : G.card+B.card=N := by
    simpa [G,B,N] using card_filter_add_card_filter_not (s:=(univ : Finset X)) (fun x => 8*err x<M)
  have hi : Function.Injective (fun x : G => send x.val) := by
    intro x z hz
    have hdecode : pred x.val=pred z.val := congrArg dec hz
    apply Subtype.ext
    by_contra hn
    have hz' : M≤4*distance (eval x.val) (eval z.val) := sep hn
    have ht := dist_triangle (eval x.val) (eval z.val) (pred x.val)
    rw [dist_symm (eval x.val) (pred x.val)] at ht
    have ht' : distance (eval x.val) (eval z.val)≤err x.val+err z.val := by
      calc
        _ ≤ err x.val+distance (pred x.val) (eval z.val) := ht
        _ = _ := congrArg (fun p => err x.val+distance p (eval z.val)) hdecode
    have hx : 8*err x.val<M := by
      simpa only [G,mem_filter,mem_univ,true_and] using x.property
    have hy : 8*err z.val<M := by
      simpa only [G,mem_filter,mem_univ,true_and] using z.property
    have hb := hz'.trans (Nat.mul_le_mul_left 4 ht')
    rw [Nat.mul_add] at hb
    omega
  have hcard := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe] at hcard
  omega

lemma protocol_limit {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (eval : X→Y→Bool)
    (sep : ∀ {x z}, x≠z → Fintype.card Y ≤ 4*distance (eval x) (eval z))
    {S R : ℕ} (hR : 0<R) (send : Fin R→X→Fin S) (dec : Fin R→Fin S→Y→Bool)
    (h : ∀ x y, 2*R≤3*numTrue (fun i => dec i (send i x) y == eval x y)) :
    Fintype.card X ≤ 2*S^21 := by
  let dec21 (c : Fin 21→Fin R) (f : Fin 21→Fin S) (y : Y) :=
    vote (fun j => dec (c j) (f j) y)
  let send21 (c : Fin 21→Fin R) (x : X) : Fin 21→Fin S := fun j => send (c j) x
  let bad (c : Fin 21→Fin R) (x : X) (y : Y) := (dec21 c (send21 c x) y != eval x y).toNat
  have hh (x : X) (y : Y) : 16*(∑ c, bad c x y) ≤ Fintype.card (Fin 21→Fin R) := by
    simpa only [bad,send21,dec21,numTrue,Fintype.card_pi_const,Fintype.card_fin] using
      fixed_errors (fun i => dec i (send i x) y) (eval x y) (h x y)
  letI : Nonempty (Fin 21→Fin R) := ⟨fun _ => ⟨0,hR⟩⟩
  obtain ⟨c,hc⟩ := pick_error_bound bad 16 hh
  have H := half_decode eval sep (send21 c) (dec21 c) hc
  simpa only [Fintype.card_pi_const,Fintype.card_fin] using H

lemma finRange_count {R : ℕ} (f : Fin R→Bool) :
    numTrue f=((List.finRange R).filter f).length := by
  rw [numTrue_card,← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange R))]
  apply congrArg card
  ext i
  simp

lemma form_distance {A : Type} [DecidableEq A] [Fintype A] (P Q : Finset (A×A)) (hne : P≠Q) :
    Fintype.card (Masks A) ≤
      4*distance (fun q : Masks A => decide (form (pattern P) q.1 q.2≠0))
        (fun q => decide (form (pattern Q) q.1 q.2≠0)) := by
  unfold distance
  rw [numTrue_card]
  simpa only [bne_iff_ne] using disagree_count P Q hne

lemma profile_sep {k L r : ℕ} {f : Inputs k r→Rows} (hw : k+1≤L)
    (hi : Function.Injective (fun x => supports (k+1) L (f x))) {x z : Inputs k r} (hn : x≠z) :
    Fintype.card (Masks (State (k+1))) ≤
      4*distance (fun q => closes (k+1) L (f x) (rectRows k q))
        (fun q => closes (k+1) L (f z) (rectRows k q)) := by
  let kEval (a : Inputs k r) (q : Masks (State (k+1))) := closes (k+1) L (f a) (rectRows k q)
  let sEval (a : Inputs k r) (q : Masks (State (k+1))) :=
    decide (form (pattern (supports (k+1) L (f a))) q.1 q.2≠0)
  have ee (a : Inputs k r) : kEval a=sEval a := funext fun q =>
    (eval_support _ _ hw (f a) (rectRows k q)).trans (eval_rect _ _ _)
  change Fintype.card (Masks (State (k+1))) ≤ 4*distance (kEval x) (kEval z)
  rw [ee x,ee z]
  exact form_distance (supports (k+1) L (f x)) (supports (k+1) L (f z)) (fun h => hn (hi h))

def randomCorrect (w L K S R : ℕ)
    (send : Fin R→Rows→Fin S) (dec : Fin R→Fin S→Rows→Bool) :=
  ∀ l r, goodRows w L K l →
    2*R≤3*((List.finRange R).filter (fun c => dec c (send c l) r == closes w L l r)).length

def Limit (w L K total family : ℕ) :=
  total ≤ family^12 ∧
      (∃ enc : Rows→Fin total, ∃ dec : Fin total→Rows→Bool,
        ∀ l q, goodRows w L K l → dec (enc l) q=closes w L l q) ∧
      (∀ S (send : Rows→Fin S) (dec : Fin S→Rows→Bool),
        (∀ l q, goodRows w L K l → dec (send l) q=closes w L l q) →
        family≤S) ∧
      ∀ S R, 0<R → ∀ (send : Fin R→Rows→Fin S) (dec : Fin R→Fin S→Rows→Bool),
        randomCorrect w L K S R send dec → family≤2*S^21

lemma main_bound (k L K : ℕ) (hL : 4*(k+1)*D (k+1)+3*(k+1)*D k≤L)
    (hK : D (k+1)<K) :
    Limit (k+1) L K (CappedNat (D (k+1)*D (k+1)) K)
      (familyNum k (min (D k*D k) (K-D (k+1)))) := by
  unfold Limit
  let r := min (D k*D k) (K-D (k+1))
  let F := familyNum k r
  have hw : k+1≤L := by
    have pos : 0<D (k+1) := Window.dpos _
    nlinarith only [hL,Nat.mul_le_mul_left (4*(k+1)) (show 1≤D (k+1) by omega),
      Nat.zero_le (3*(k+1)*D k)]
  have hsize : CappedNat (D (k+1)*D (k+1)) K ≤ F^12 := by
    have h2 : 2≤D (k+1) := by
      change 2≤2^(k+1)
      rw [pow_succ]
      have pos := Nat.two_pow_pos k
      omega
    have e := cyclic_size_bound (D (k+1)) K h2 (Window.D_even (Nat.succ_pos _)) hK.le
    simpa only [F,r,familyNum,Window.half_D] using e
  refine ⟨hsize,exact_upper (k+1) L K hw,?_⟩
  obtain ⟨f,hf,hd⟩ := choose_rows k L K r hL hK (min_le_right _ _)
  let eval (x : Inputs k r) (q : Masks (State (k+1))) := closes (k+1) L (f x) (rectRows k q)
  have sep {x z : Inputs k r} (hn : x≠z) :
      Fintype.card (Masks (State (k+1))) ≤ 4*distance (eval x) (eval z) :=
    profile_sep hw (input_masks hd) hn
  have hpos : 0<Fintype.card (Masks (State (k+1))) := Fintype.card_pos
  constructor
  · intro S send dec h
    have hh : Function.Injective (fun x => send (f x)) := by
      intro x z he
      by_contra hn
      have es (q : Masks (State (k+1))) : eval x q=eval z q := by
        calc
          _ = dec (send (f x)) (rectRows k q) := (h _ _ (hf x)).symm
          _ = dec (send (f z)) (rectRows k q) := congrArg (fun a => dec a (rectRows k q)) he
          _ = _ := h _ _ (hf z)
      have hm : distance (eval x) (eval z)=0 := by simp [distance,numTrue,es]
      have hs := sep hn
      omega
    have hc := Fintype.card_le_of_injective _ hh
    simpa only [inputs_card,Fintype.card_fin] using hc
  · intro S R hR send dec h
    let send' (i : Fin R) (x : Inputs k r) := send i (f x)
    let dec' (i : Fin R) (a : Fin S) (q : Masks (State (k+1))) := dec i a (rectRows k q)
    have hgood (x : Inputs k r) (q : Masks (State (k+1))) :
        2*R≤3*numTrue (fun i => dec' i (send' i x) q == eval x q) := by
      rw [finRange_count]
      exact h (f x) (rectRows k q) (hf x)
    simpa only [inputs_card] using protocol_limit eval sep hR send' dec' hgood

end Final

end PEqualNP.Outside.L_lib_407_aux

theorem PEqualNP.Outside.L_lib_407 :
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
  ∀ (L K : Nat), 4*w*D+3*w*m ≤ L → D < K → K ≤ D*D →
    let n := L+w
    let total := ((List.range (K+1)).map (fun j => Nat.choose (D*D) j)).sum
    let budget := min (m*m) (K-D)
    let family := Nat.factorial D * ((List.range (budget+1)).map (fun i => Nat.choose (m*m) i)).sum
    let good := fun (rows : Rows) =>
      (∀ h ≤ L, widthAt rows h ≤ K) ∧ ∀ s z : Fin D, 0 < mass rows L s.val z.val
    let closesOdd := fun (left right : Rows) =>
      ((List.range (2^n)).filter (fun word => (List.range n).all (fun site =>
        let pat := (List.range (w+1)).foldl (fun (acc bit : Nat) =>
          acc ||| ((word.testBit ((site+bit)%n)).toNat <<< bit)) 0
        if site < L then left site pat else right (site-L) pat))).length.testBit 0
    total ≤ family^12 ∧
    (∃ (encode : Rows → Fin total) (decode : Fin total → Rows → Bool),
      ∀ l r : Rows, good l → decode (encode l) r = closesOdd l r) ∧
    (∀ (S : Nat) (send : Rows → Fin S) (answer : Fin S → Rows → Bool),
      (∀ left right : Rows, good left → answer (send left) right = closesOdd left right) →
      family ≤ S) ∧
    ∀ (S R : Nat), 0 < R →
      ∀ (send : Fin R → Rows → Fin S) (answer : Fin R → Fin S → Rows → Bool),
        (∀ left right : Rows, good left →
          2*R ≤ 3*((List.finRange R).filter (fun coin =>
            answer coin (send coin left) right == closesOdd left right)).length) →
        family ≤ 2*S^21 := by
  intro w hw
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  dsimp only
  intro L K hL hK _
  have hl := hL
  rw [PEqualNP.Outside.L_lib_407_aux.Window.half_D k] at hl
  let d := (2:Nat)^(k+1)
  let m := d/2
  let u := ((List.range (K+1)).map (fun j => Nat.choose (d*d) j)).sum
  let f := d.factorial * ((List.range (min (m*m) (K-d)+1)).map (fun i => Nat.choose (m*m) i)).sum
  change PEqualNP.Outside.L_lib_407_aux.Limit (k+1) L K u f
  have hu : PEqualNP.Outside.L_lib_407_aux.CappedNat (d*d) K=u :=
    PEqualNP.Outside.L_lib_407_aux.sum_caps _ _
  have hf : PEqualNP.Outside.L_lib_407_aux.familyNum k
      (min (PEqualNP.Outside.L_lib_407_aux.D k*PEqualNP.Outside.L_lib_407_aux.D k) (K-d))=f := by
    have hm : PEqualNP.Outside.L_lib_407_aux.D k=m :=
      (PEqualNP.Outside.L_lib_407_aux.Window.half_D k).symm
    unfold PEqualNP.Outside.L_lib_407_aux.familyNum
    rw [hm,PEqualNP.Outside.L_lib_407_aux.sum_caps]
  have h := PEqualNP.Outside.L_lib_407_aux.main_bound k L K hl hK
  change PEqualNP.Outside.L_lib_407_aux.Limit (k+1) L K
    (PEqualNP.Outside.L_lib_407_aux.CappedNat (d*d) K) _ at h
  rw [hu,hf] at h
  exact h
