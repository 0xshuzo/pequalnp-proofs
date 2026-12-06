import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2136_aux

private abbrev Color := ℕ → ℕ → Fin 3
private abbrev Hole := Fin 2 × Fin 2

private def ell (a : ℕ) := 6*a
private def period (a : ℕ) := 1+ell a
private def width (a : ℕ) := 2*period a+1
private def off (a : ℕ) (i : Fin 2) := i.val*period a
private abbrev core (a x : ℕ) := period a ≤ x ∧ x ≤ period a+1
private abbrev band (a x : ℕ) := x ≤ 1 ∨ core a x ∨ 2*period a ≤ x
private def len (a : ℕ) (i : Fin 2) := period a+i.val
private def start (a : ℕ) (i : Fin 2) := off a i+1

private def mesh (a x y : ℕ) := x%period a ≤ 1 ∨ y%period a ≤ 1

private def proper (a : ℕ) (f : Color) :=
  ∀ x ≤ width a, ∀ y ≤ width a, mesh a x y →
    (x < width a → mesh a (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < width a → mesh a x (y+1) → f x y ≠ f x (y+1))

private def rim (a : ℕ) (f : Color) :=
  ∀ x ≤ width a, ∀ y ≤ width a,
    (x=0 ∨ x=width a ∨ y=0 ∨ y=width a) → (f x y).val=(x+y)%2

private def step (u v : Fin 3) : ℤ := if (u.val+1)%3=v.val then 1 else -1

private noncomputable def classStep (u v : Fin 3) : ℤ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if (u.val+1)%3=v.val then 1 else -1

private theorem class_step : classStep=step := by
  funext u v
  by_cases h : (u.val+1)%3=v.val <;> simp [classStep,step,h]

private def seg (d : ℕ → ℤ) (s n : ℕ) : ℤ := ∑ i ∈ Finset.range n, d (s+i)
private def hseg (f : Color) (x y n : ℕ) := seg (fun j => step (f j y) (f (j+1) y)) x n
private def vseg (f : Color) (x y n : ℕ) := seg (fun j => step (f x j) (f x (j+1))) y n

private def wire (f : Color) (x y m n : ℕ) :=
  hseg f x y m+vseg f (x+m) y n-hseg f x (y+n) m-vseg f x y n

private def faceOf (step : Fin 3→Fin 3→ℤ) (a : ℕ) (f : Color) (q : Hole) :=
  ∑ i ∈ Finset.range (ell a),
      (step (f (start a q.1+i) (start a q.2)) (f (start a q.1+i+1) (start a q.2)) +
       step (f (start a q.1+ell a) (start a q.2+i)) (f (start a q.1+ell a) (start a q.2+i+1)) -
       step (f (start a q.1+i) (start a q.2+ell a)) (f (start a q.1+i+1) (start a q.2+ell a)) -
       step (f (start a q.1) (start a q.2+i)) (f (start a q.1) (start a q.2+i+1)))

private def face := faceOf step

private theorem face_wire (a : ℕ) (f : Color) (q : Hole) :
    face a f q = wire f (start a q.1) (start a q.2) (ell a) (ell a) := by
  simp only [face,faceOf,Finset.sum_add_distrib,Finset.sum_sub_distrib,wire,hseg,vseg,seg]

private theorem p_pos {a : ℕ} (ha : 0 < a) : 1 < period a := by unfold period ell; omega

private theorem band_iff {a x : ℕ} (ha : 0 < a) (hx : x ≤ width a) :
    x%period a ≤ 1 ↔ band a x := by
  have hp := p_pos ha
  have hw : width a=2*period a+1 := rfl
  unfold band core
  by_cases h0 : x < period a
  · rw [Nat.mod_eq_of_lt h0]
    omega
  · by_cases h1 : x < 2*period a
    · have he : x=period a+(x-period a) := by omega
      have ht : x-period a < period a := by omega
      have hv : x%period a=x-period a := by
        conv_lhs => rw [he]
        simp [Nat.add_mod,Nat.mod_eq_of_lt ht]
      rw [hv]
      omega
    · have he : x=2*period a+(x-2*period a) := by omega
      have ht : x-2*period a < period a := by omega
      have hv : x%period a=x-2*period a := by
        conv_lhs => rw [he]
        simp [Nat.add_mod,Nat.mod_eq_of_lt ht]
      rw [hv]
      omega

private theorem mesh_iff {a x y : ℕ} (ha : 0 < a) (hx : x ≤ width a) (hy : y ≤ width a) :
    mesh a x y ↔ band a x ∨ band a y := by rw [mesh,band_iff ha hx,band_iff ha hy]

private theorem end_data (a : ℕ) (i : Fin 2) :
    off a i+len a i ≤ width a ∧ (off a i=0 ∨ off a i+len a i=width a) := by
  fin_cases i <;> simp [off,len,width] <;> omega

private theorem start_band (a : ℕ) (i : Fin 2) {x : ℕ}
    (h0 : off a i ≤ x) (h1 : x ≤ off a i+1) : band a x := by
  fin_cases i <;> simp [off] at h0 h1 <;> unfold band core <;> omega

private theorem end_band (a : ℕ) (i : Fin 2) {x : ℕ}
    (h0 : start a i+ell a ≤ x) (h1 : x ≤ start a i+ell a+i.val) : band a x := by
  have he : period a=ell a+1 := by unfold period; omega
  fin_cases i <;> simp [start,off] at h0 h1 <;> unfold band core <;> omega

private theorem seg_add (d : ℕ→ℤ) (s m n : ℕ) :
    seg d s (m+n)=seg d s m+seg d (s+m) n := by
  simp only [seg,Finset.sum_range_add,Nat.add_assoc]

private theorem seg_telescope (d : ℕ→ℤ) (s n : ℕ) :
    seg (fun j => d (j+1)-d j) s n=d (s+n)-d s := by
  induction n with
  | zero => simp [seg]
  | succ n ih =>
    simp only [seg,Finset.sum_range_succ] at ih ⊢
    rw [ih]
    simp only [Nat.succ_eq_add_one,Nat.add_assoc]
    omega

private theorem seg_bound (d : ℕ→ℤ) (h : ∀ j, -1 ≤ d j ∧ d j ≤ 1) (s n : ℕ) :
    -(n:ℤ) ≤ seg d s n ∧ seg d s n ≤ (n:ℤ) := by
  induction n with
  | zero => simp [seg]
  | succ n ih =>
    have hn := h (s+n)
    simp only [seg,Finset.sum_range_succ,Nat.cast_succ] at ih ⊢
    omega

private theorem step_bound (u v : Fin 3) : -1 ≤ step u v ∧ step u v ≤ 1 := by
  unfold step
  split <;> omega

private theorem hbound (f : Color) (x y n : ℕ) : -(n:ℤ) ≤ hseg f x y n ∧ hseg f x y n ≤ (n:ℤ) :=
  seg_bound _ (fun _ => step_bound _ _) _ _

private theorem vbound (f : Color) (x y n : ℕ) : -(n:ℤ) ≤ vseg f x y n ∧ vseg f x y n ≤ (n:ℤ) :=
  seg_bound _ (fun _ => step_bound _ _) _ _

private theorem wire_add_x (f : Color) (x y m k n : ℕ) :
    wire f x y (m+k) n=wire f x y m n+wire f (x+m) y k n := by
  simp only [wire,hseg,seg_add,Nat.add_assoc]
  ring

private def trans (f : Color) : Color := fun x y => f y x

private theorem wire_trans (f : Color) (x y m n : ℕ) : wire (trans f) x y m n = -wire f y x n m := by
  unfold wire hseg vseg trans
  ring

private theorem wire_add_y (f : Color) (x y m n k : ℕ) :
    wire f x y m (n+k)=wire f x y m n+wire f x (y+n) m k := by
  have h := wire_add_x (trans f) y x n k m
  simp only [wire_trans] at h
  omega

private theorem proper_trans {a : ℕ} {f : Color} (h : proper a f) : proper a (trans f) := by
  intro x hx y hy hm
  obtain ⟨h₁,h₂⟩ := h y hy x hx (by simpa only [mesh,or_comm] using hm)
  exact ⟨fun hxm ha => h₂ hxm (by simpa only [mesh,or_comm] using ha),
    fun hym ha => h₁ hym (by simpa only [mesh,or_comm] using ha)⟩

private theorem cell_zero : ∀ a b c d : Fin 3, a≠b → b≠c → d≠c → a≠d →
    step a b+step b c-step d c-step a d=0 := by decide +kernel

private theorem zero_cells (f : Color) (x y m n : ℕ)
    (h : ∀ i < m, ∀ j < n, wire f (x+i) (y+j) 1 1=0) : wire f x y m n=0 := by
  have hz (i : ℕ) (hi : i < m) (k : ℕ) (hk : k ≤ n) : wire f (x+i) y 1 k=0 := by
    induction k with
    | zero => simp [wire,hseg,vseg,seg]
    | succ k ih =>
      rw [show k+1=k+1 by rfl,wire_add_y,ih (by omega),h i hi k (by omega),add_zero]
  induction m with
  | zero => simp [wire,hseg,vseg,seg]
  | succ m ih =>
    rw [wire_add_x,ih (fun i hi j hj => h i (by omega) j hj)
      (fun i hi k hk => hz i (by omega) k hk),hz m (by omega) n le_rfl,add_zero]

private theorem zero_box {a x y m n : ℕ} {f : Color} (hf : proper a f)
    (hx : x+m ≤ width a) (hy : y+n ≤ width a)
    (h : ∀ u, x ≤ u → u ≤ x+m → ∀ v, y ≤ v → v ≤ y+n → mesh a u v) :
    wire f x y m n=0 := by
  apply zero_cells
  intro i hi j hj
  have h00 := h (x+i) (by omega) (by omega) (y+j) (by omega) (by omega)
  have h10 := h (x+i+1) (by omega) (by omega) (y+j) (by omega) (by omega)
  have h01 := h (x+i) (by omega) (by omega) (y+j+1) (by omega) (by omega)
  have h11 := h (x+i+1) (by omega) (by omega) (y+j+1) (by omega) (by omega)
  have h0 := hf _ (by omega) _ (by omega) h00
  have h1 := (hf _ (by omega) _ (by omega) h10).2 (by omega) h11
  have h2 := (hf _ (by omega) _ (by omega) h01).1 (by omega) h11
  simpa [wire,hseg,vseg,seg,Finset.sum_range_succ] using
    cell_zero _ _ _ _ (h0.1 (by omega) h10) h1 h2 (h0.2 (by omega) h01)

private theorem trim_x {a y n : ℕ} (ha : 0 < a) {f : Color} (hf : proper a f) (i : Fin 2)
    (hy : y+n ≤ width a) : wire f (off a i) y (len a i) n=wire f (start a i) y (ell a) n := by
  have hb := (end_data a i).1
  have he : len a i=1+(ell a+i.val) := by unfold len period; omega
  have h₁ : wire f (off a i) y 1 n=0 := by
    apply zero_box hf (by omega) hy
    intro u hu hu' v hv hv'
    exact (mesh_iff ha (by omega) (by omega)).mpr (Or.inl (start_band a i hu hu'))
  have h₂ : wire f (start a i+ell a) y i.val n=0 := by
    have hW : start a i+ell a+i.val ≤ width a := by unfold start; omega
    apply zero_box hf hW hy
    intro u hu hu' v hv hv'
    exact (mesh_iff ha (by omega) (by omega)).mpr (Or.inl (end_band a i hu hu'))
  rw [he,wire_add_x,h₁,zero_add]
  change wire f (start a i) y (ell a+i.val) n=_
  rw [wire_add_x,h₂,add_zero]

private theorem quad {a : ℕ} (ha : 0 < a) {f : Color} (hf : proper a f) (i j : Fin 2) :
    wire f (off a i) (off a j) (len a i) (len a j)=face a f (i,j) := by
  rw [trim_x ha hf i (end_data a j).1,face_wire]
  have hb : start a i+ell a ≤ width a := by
    have h := (end_data a i).1
    unfold start len period at *
    omega
  have h := trim_x ha (proper_trans hf) j hb
  simp only [wire_trans] at h
  exact neg_injective h

private def point (f : Color) (x y : ℕ) : ℤ := (f x y).val

private theorem rim01 {a x y : ℕ} {f : Color} (h : rim a f)
    (hx : x ≤ width a) (hy : y ≤ width a)
    (hb : x=0 ∨ x=width a ∨ y=0 ∨ y=width a) : 0 ≤ point f x y ∧ point f x y ≤ 1 := by
  have h0 := h x hx y hy hb
  unfold point
  omega

private theorem step01 : ∀ u v : Fin 3, u.val≤1 → v.val≤1 → u≠v →
    step u v=(v.val:ℤ)-u.val := by decide +kernel

private theorem rim_step {a x y u v : ℕ} {f : Color} (h : rim a f)
    (hx : x ≤ width a) (hy : y ≤ width a) (hu : u ≤ width a) (hv : v ≤ width a)
    (hx' : x=0 ∨ x=width a ∨ y=0 ∨ y=width a) (hu' : u=0 ∨ u=width a ∨ v=0 ∨ v=width a)
    (hs : x+y+1=u+v) : step (f x y) (f u v)=point f u v-point f x y := by
  have h1 := h x hx y hy hx'
  have h2 := h u hu v hv hu'
  apply step01 _ _ (by omega) (by omega)
  intro he
  have he' := congrArg Fin.val he
  omega

private theorem rim_h {a x y m : ℕ} {f : Color} (h : rim a f)
    (hx : x+m ≤ width a) (hy : y ≤ width a) (hb : y=0 ∨ y=width a) :
    hseg f x y m=point f (x+m) y-point f x y := by
  rw [←seg_telescope (fun j => point f j y) x m]
  unfold hseg seg
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact rim_step h (by omega) hy (by omega) hy (Or.inr (Or.inr hb)) (Or.inr (Or.inr hb)) (by omega)

private theorem rim_v {a x y n : ℕ} {f : Color} (h : rim a f)
    (hx : x ≤ width a) (hy : y+n ≤ width a) (hb : x=0 ∨ x=width a) :
    vseg f x y n=point f x (y+n)-point f x y := by
  rw [←seg_telescope (point f x) y n]
  unfold vseg seg
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact rim_step h hx (by omega) hx (by omega) (by rcases hb with hb|hb <;> tauto)
    (by rcases hb with hb|hb <;> tauto) (by omega)

private theorem corner_bound {a x y m n : ℕ} {f : Color} (h : rim a f)
    (hx : x+m ≤ width a) (hy : y+n ≤ width a)
    (bx : x=0 ∨ x+m=width a) (by' : y=0 ∨ y+n=width a) :
    |wire f x y m n| ≤ (m:ℤ)+n+1 := by
  unfold wire
  have H0 := hbound f x y m
  have H1 := hbound f x (y+n) m
  have V0 := vbound f x y n
  have V1 := vbound f (x+m) y n
  rw [abs_le]
  rcases bx with bx|bx <;> rcases by' with by'|by'
  · rw [rim_h (x:=x) (y:=y) (m:=m) h hx (by omega) (Or.inl by'),
      rim_v (x:=x) (y:=y) (n:=n) h (by omega) hy (Or.inl bx)]
    have h1 := rim01 (x:=x+m) (y:=y) h hx (by omega) (Or.inr (Or.inr (Or.inl by')))
    have h2 := rim01 (x:=x) (y:=y+n) h (by omega) hy (Or.inl bx)
    omega
  · rw [rim_h (x:=x) (y:=y+n) (m:=m) h hx hy (Or.inr by'),
      rim_v (x:=x) (y:=y) (n:=n) h (by omega) hy (Or.inl bx)]
    have h1 := rim01 (x:=x+m) (y:=y+n) h hx hy (Or.inr (Or.inr (Or.inr by')))
    have h2 := rim01 (x:=x) (y:=y) h (by omega) (by omega) (Or.inl bx)
    omega
  · rw [rim_h (x:=x) (y:=y) (m:=m) h hx (by omega) (Or.inl by'),
      rim_v (x:=x+m) (y:=y) (n:=n) h hx hy (Or.inr bx)]
    have h1 := rim01 (x:=x) (y:=y) h (by omega) (by omega) (Or.inr (Or.inr (Or.inl by')))
    have h2 := rim01 (x:=x+m) (y:=y+n) h hx hy (Or.inr (Or.inl bx))
    omega
  · rw [rim_h (x:=x) (y:=y+n) (m:=m) h hx hy (Or.inr by'),
      rim_v (x:=x+m) (y:=y) (n:=n) h hx hy (Or.inr bx)]
    have h1 := rim01 (x:=x) (y:=y+n) h (by omega) hy (Or.inr (Or.inr (Or.inr by')))
    have h2 := rim01 (x:=x+m) (y:=y) h hx (by omega) (Or.inr (Or.inl bx))
    omega

private theorem hstripe_bound {a y n : ℕ} {f : Color} (h : rim a f)
    (hy : y+n ≤ width a) (hb : y=0 ∨ y+n=width a) :
    |wire f 0 y (width a) n| ≤ (width a:ℤ)+1 := by
  have hx : 0+width a ≤ width a := by simp
  unfold wire
  rw [rim_v (x:=0) (y:=y) (n:=n) h (by omega) hy (Or.inl rfl),
    rim_v (x:=0+width a) (y:=y) (n:=n) h hx hy (Or.inr (by simp))]
  have hh₁ := hbound f 0 y (width a)
  have hh₂ := hbound f 0 (y+n) (width a)
  rw [abs_le]
  rcases hb with hb|hb
  · rw [rim_h (x:=0) (y:=y) (m:=width a) h hx (by omega) (Or.inl hb)]
    have h1 := rim01 (x:=0+width a) (y:=y+n) h hx hy (Or.inr (Or.inl (by simp)))
    have h2 := rim01 (x:=0) (y:=y+n) h (by omega) hy (Or.inl rfl)
    omega
  · rw [rim_h (x:=0) (y:=y+n) (m:=width a) h hx hy (Or.inr hb)]
    have h1 := rim01 (x:=0+width a) (y:=y) h hx (by omega) (Or.inr (Or.inl (by simp)))
    have h2 := rim01 (x:=0) (y:=y) h (by omega) (by omega) (Or.inl rfl)
    omega

private theorem vstripe_bound {a x n : ℕ} {f : Color} (h : rim a f)
    (hx : x+n ≤ width a) (hb : x=0 ∨ x+n=width a) :
    |wire f x 0 n (width a)| ≤ (width a:ℤ)+1 := by
  have ht : rim a (trans f) := by
    intro u hu v hv hb
    unfold trans
    rw [Nat.add_comm]
    apply h _ hv _ hu
    tauto
  simpa [wire_trans] using hstripe_bound ht hx hb

private theorem rim_wire_zero {a : ℕ} {f : Color} (h : rim a f) :
    wire f 0 0 (width a) (width a)=0 := by
  unfold wire
  have hx : 0+width a ≤ width a := by simp
  rw [rim_h h hx (by omega) (Or.inl rfl),rim_h h hx hx (Or.inr (by simp)),
    rim_v h hx hx (Or.inr (by simp)),rim_v h (by omega) hx (Or.inl rfl)]
  omega

private theorem horiz_pair (a : ℕ) (f : Color) (j : Fin 2) :
    wire f 0 (off a j) (width a) (len a j)=
      wire f (off a 0) (off a j) (len a 0) (len a j)+
      wire f (off a 1) (off a j) (len a 1) (len a j) := by
  have h : period a+(period a+1)=width a := by unfold width; omega
  simpa only [h,off,len,Fin.val_zero,Fin.val_one,zero_mul,one_mul,add_zero,zero_add] using
    wire_add_x f 0 (off a j) (period a) (period a+1) (len a j)

private theorem vert_pair (a : ℕ) (f : Color) (i : Fin 2) :
    wire f (off a i) 0 (len a i) (width a)=
      wire f (off a i) (off a 0) (len a i) (len a 0)+
      wire f (off a i) (off a 1) (len a i) (len a 1) := by
  have h : period a+(period a+1)=width a := by unfold width; omega
  simpa only [h,off,len,Fin.val_zero,Fin.val_one,zero_mul,one_mul,add_zero,zero_add] using
    wire_add_y f (off a i) 0 (len a i) (period a) (period a+1)

private def admissible (a : ℕ) (w : Hole→ℤ) :=
  (∑ q : Hole,w q)=0 ∧ (∀ q, |w q|≤2*(a:ℤ)) ∧
    ∀ q t : Hole, q≠t → (q.1=t.1 ∨ q.2=t.2) → |w q+w t|≤2*(a:ℤ)

private theorem sum_holes (w : Hole→ℤ) :
    (∑ q : Hole,w q)=w (0,0)+w (0,1)+(w (1,0)+w (1,1)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

private theorem two_fin (i : Fin 2) : i=0 ∨ i=1 := by
  have hi := i.isLt
  by_cases h : i.val=0
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (by change i.val=1; omega))

private theorem necessary {a : ℕ} (ha : 0 < a) (w : Hole→ℤ) (f : Color)
    (hp : proper a f) (hr : rim a f) (hw : ∀ q, face a f q=6*w q) : admissible a w := by
  have Q (i j : Fin 2) : wire f (off a i) (off a j) (len a i) (len a j)=6*w (i,j) :=
    (quad ha hp i j).trans (hw _)
  have H (j : Fin 2) : wire f 0 (off a j) (width a) (len a j)=6*(w (0,j)+w (1,j)) := by
    rw [horiz_pair,Q,Q]
    ring
  have V (i : Fin 2) : wire f (off a i) 0 (len a i) (width a)=6*(w (i,0)+w (i,1)) := by
    rw [vert_pair,Q,Q]
    ring
  have hx : period a+(period a+1)=width a := by unfold width; omega
  have he := wire_add_y f 0 0 (width a) (period a) (period a+1)
  rw [hx,rim_wire_zero hr,zero_add] at he
  have he0 : wire f 0 0 (width a) (period a)=6*(w (0,0)+w (1,0)) := by simpa [off,len] using H 0
  have he1 : wire f 0 (period a) (width a) (period a+1)=6*(w (0,1)+w (1,1)) := by simpa [off,len] using H 1
  try simp only [Nat.zero_add] at he
  rw [he0,he1] at he
  have hq (i j : Fin 2) : |w (i,j)| ≤ 2*(a:ℤ) := by
    have h := corner_bound hr (end_data a i).1 (end_data a j).1 (end_data a i).2 (end_data a j).2
    rw [Q,abs_le] at h
    have hi := i.isLt
    have hj := j.isLt
    simp only [len,period,ell,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
    rw [abs_le]
    omega
  have hH (j : Fin 2) : |w (0,j)+w (1,j)|≤2*(a:ℤ) := by
    have h := hstripe_bound hr (end_data a j).1 (end_data a j).2
    rw [H,abs_le] at h
    simp only [width,period,ell,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
    rw [abs_le]
    omega
  have hV (i : Fin 2) : |w (i,0)+w (i,1)|≤2*(a:ℤ) := by
    have h := vstripe_bound hr (end_data a i).1 (end_data a i).2
    rw [V,abs_le] at h
    simp only [width,period,ell,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
    rw [abs_le]
    omega
  refine ⟨by rw [sum_holes]; omega,fun q => hq q.1 q.2,?_⟩
  rintro ⟨i,j⟩ ⟨r,s⟩ hne h
  have ha := abs_le.mp (hH 0)
  have hb := abs_le.mp (hH 1)
  have hc := abs_le.mp (hV 0)
  have hd := abs_le.mp (hV 1)
  rcases two_fin i with rfl|rfl <;> rcases two_fin j with rfl|rfl <;>
    rcases two_fin r with rfl|rfl <;> rcases two_fin s with rfl|rfl <;>
    simp at hne h <;> rw [abs_le] <;> omega

private theorem find_flows {a : ℕ} {w : Hole→ℤ} (hw : admissible a w) :
    ∃ H V : Fin 2→ℤ, (∀ i, -(a:ℤ) ≤ H i ∧ H i ≤ a) ∧
      (∀ i, -(a:ℤ) ≤ V i ∧ V i ≤ a) ∧
      V 0-H 0=w (0,0) ∧ -H 1-V 0=w (1,0) ∧ H 0+V 1=w (0,1) ∧ H 1-V 1=w (1,1) := by
  classical
  have hsum := hw.1
  rw [sum_holes] at hsum
  have h00 := abs_le.mp (hw.2.1 (0,0))
  have h10 := abs_le.mp (hw.2.1 (1,0))
  have h01 := abs_le.mp (hw.2.1 (0,1))
  have h11 := abs_le.mp (hw.2.1 (1,1))
  have hc0 := abs_le.mp (hw.2.2 (0,0) (0,1) (by decide) (Or.inl rfl))
  have hc1 := abs_le.mp (hw.2.2 (0,0) (1,0) (by decide) (Or.inr rfl))
  let C : Finset ℤ := {0,w (0,0),-w (1,0),w (0,0)+w (0,1)}
  have hC : C.Nonempty := ⟨0,by simp [C]⟩
  obtain ⟨m,hm,hM⟩ := Finset.exists_max_image C id hC
  have dh : ∀ c∈C, ∀ d∈C, c-d ≤ 2*(a:ℤ) := by
    intro c hc d hd
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hc hd
    rcases hc with rfl|rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl|rfl <;> omega
  let t := m-(a:ℤ)
  have ht (c : ℤ) (hc : c∈C) : -(a:ℤ) ≤ t-c ∧ t-c ≤ a := by
    have h₁ : c ≤ m := hM _ hc
    have h₂ := dh _ hm _ hc
    dsimp [t]
    omega
  have ht0 := ht 0 (by simp [C])
  have ht1 := ht (w (0,0)) (by simp [C])
  have ht2 := ht (-w (1,0)) (by simp [C])
  have ht3 := ht (w (0,0)+w (0,1)) (by simp [C])
  let H : Fin 2→ℤ := ![t-w (0,0),-t-w (1,0)]
  let V : Fin 2→ℤ := ![t,w (0,0)+w (0,1)-t]
  refine ⟨H,V,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [H] <;> omega
  · intro i
    fin_cases i <;> simp [V] <;> omega
  · simp [H,V]
    omega

private def paint (z : ℤ) : Fin 3 := ⟨(z%3).toNat,by omega⟩

private theorem paint_eq {u v : ℤ} : paint u=paint v ↔ u%3=v%3 := by
  rw [Fin.ext_iff]
  change (u%3).toNat=(v%3).toNat ↔ _
  omega

private theorem paint_slope (x y : ℤ) (h : y=x+1 ∨ y=x-1) :
    paint x≠paint y ∧ step (paint x) (paint y)=y-x := by
  refine ⟨fun h' => ?_,?_⟩
  · have he := paint_eq.mp h'
    rcases h with h|h <;> omega
  · unfold step
    change (if ((x%3).toNat+1)%3=(y%3).toNat then (1:ℤ) else -1)=y-x
    split <;> rcases h with h|h <;> omega

private def checker (x y : ℕ) : Fin 3 := ⟨(x+y)%2,by omega⟩

private theorem checker_symm (x y : ℕ) : checker x y=checker y x := by
  apply Fin.ext
  simp [checker,Nat.add_comm]

private theorem checker_ne (x y : ℕ) : checker x y≠checker (x+1) y := by
  intro h
  have hv : (x+y)%2=(x+1+y)%2 := congrArg Fin.val h
  omega

private theorem checker_base (x y : ℕ) : paint (point checker x y)=checker x y := by
  apply Fin.ext
  change ((((x+y)%2:ℕ):ℤ)%3).toNat=(x+y)%2
  omega

private theorem checker_end (a x y : ℕ) : checker (x+ell a) y=checker x y := by
  apply Fin.ext
  change (x+ell a+y)%2=(x+y)%2
  unfold ell
  omega

private theorem checker_h (a x y : ℕ) : hseg checker x y (ell a)=0 := by
  have hh : hseg checker x y (ell a)=point checker (x+ell a) y-point checker x y := by
    rw [←seg_telescope (fun j => point checker j y) x (ell a)]
    unfold hseg seg
    apply Finset.sum_congr rfl
    intro i hi
    apply step01 _ _ (by change (x+i+y)%2≤1; omega) (by change (x+i+1+y)%2≤1; omega)
      (checker_ne _ _)
  rw [hh,point,point,checker_end,sub_self]

private def peak (a : ℕ) (t : ℤ) := 3*(a:ℤ)+3*t
private def height (a : ℕ) (t : ℤ) (d : ℕ) : ℤ := 2*min (d:ℤ) (peak a t)-(d:ℤ)
private def ink (a : ℕ) (t z : ℤ) (d : ℕ) := paint (z+height a t d)

private theorem height_zero {a : ℕ} {t : ℤ} (h : -(a:ℤ) ≤ t) : height a t 0=0 := by
  have hP : 0 ≤ peak a t := by unfold peak; omega
  simp [height,min_eq_left hP]

private theorem height_end {a : ℕ} {t : ℤ} (h : t ≤ a) : height a t (ell a)=6*t := by
  have hP : peak a t ≤ ell a := by push_cast [ell]; unfold peak; omega
  rw [height,min_eq_right hP]
  simp only [peak,ell,Nat.cast_mul,Nat.cast_ofNat]
  omega

private theorem height_step (a : ℕ) (t : ℤ) (d : ℕ) :
    height a t (d+1)=height a t d+1 ∨ height a t (d+1)=height a t d-1 := by
  unfold height
  push_cast
  by_cases h : (d:ℤ) < peak a t
  · rw [min_eq_left (by omega : (d:ℤ)+1 ≤ peak a t),min_eq_left h.le]
    left
    omega
  · rw [min_eq_right (by omega : peak a t ≤ (d:ℤ)+1),min_eq_right (by omega : peak a t ≤ (d:ℤ))]
    right
    omega

private theorem line_ink_step (a : ℕ) (t b : ℤ) (i : ℕ) :
    ink a t b i≠ink a t b (i+1) ∧
      step (ink a t b i) (ink a t b (i+1))=height a t (i+1)-height a t i := by
  unfold ink
  have h := paint_slope (b+height a t i) (b+height a t (i+1)) (by
    rcases height_step a t i with he|he
    · left; omega
    · right; omega)
  exact ⟨h.1,h.2.trans (by omega)⟩

private theorem cross_ink_ne (a : ℕ) (t : ℤ) (d x y : ℕ) :
    ink a t (point checker x y) d≠ink a t (point checker x (y+1)) d := by
  unfold ink
  apply (paint_slope _ _ ?_).1
  unfold point
  change ((x+(y+1))%2:ℕ)+(height a t d)=((x+y)%2:ℕ)+height a t d+1 ∨
    ((x+(y+1))%2:ℕ)+height a t d=((x+y)%2:ℕ)+height a t d-1
  omega

private def loc (a x : ℕ) : Fin 2 := if x < period a then 0 else 1

private def build (a : ℕ) (H V : Fin 2→ℤ) : Color :=
  fun x y =>
    if ¬band a x ∧ core a y then
      ink a (H (loc a x)) (point checker (start a (loc a x)) y) (x-start a (loc a x))
    else if ¬band a y ∧ core a x then
      ink a (V (loc a y)) (point checker (start a (loc a y)) x) (y-start a (loc a y))
    else checker x y

private theorem center_band {a x : ℕ} (h : core a x) : band a x := Or.inr (Or.inl h)

private theorem build_trans (a : ℕ) (H V : Fin 2→ℤ) : trans (build a H V)=build a V H := by
  funext x y
  unfold trans build
  by_cases h : ¬band a x ∧ core a y
  · have h' : ¬(¬band a y ∧ core a x) := fun hh => hh.1 (center_band h.2)
    rw [if_neg h',if_pos h,if_pos h]
  · by_cases h' : ¬band a y ∧ core a x
    · rw [if_neg h,if_pos h',if_pos h',if_neg h]
    · rw [if_neg h,if_neg h',if_neg h,if_neg h',checker_symm y x]

private theorem bad_core {a x : ℕ} (h : band a x) (h' : ¬core a x) (H V : Fin 2→ℤ) (u : ℕ) :
    build a H V u x=checker u x := by simp [build,h,h']

private theorem segment_bands {a : ℕ} (ha : 0 < a) (i : Fin 2) {x : ℕ}
    (hl : start a i ≤ x) (hr : x ≤ start a i+ell a) :
    band a x ↔ x=start a i ∨ x=start a i+ell a := by
  have hp : period a=ell a+1 := by unfold period; omega
  have hL : 1 < ell a := by unfold ell; omega
  fin_cases i <;> simp [start,off] at hl hr ⊢ <;> unfold band core <;> omega

private theorem segment_loc {a : ℕ} (i : Fin 2) {x : ℕ} (hl : start a i ≤ x) (hr : x < start a i+ell a) :
    loc a x=i := by
  have hp : period a=ell a+1 := by unfold period; omega
  fin_cases i
  · simp [start,off] at hl hr
    have hh : x < period a := by omega
    simp [loc,hh]
  · simp [start,off] at hl hr
    have hh : ¬x < period a := by omega
    simp [loc,hh]

private theorem build_h_at {a : ℕ} (ha : 0 < a) {H V : Fin 2→ℤ} (i : Fin 2)
    (hH : -(a:ℤ) ≤ H i ∧ H i ≤ a) {x y : ℕ} (hy : core a y)
    (hl : start a i ≤ x) (hr : x ≤ start a i+ell a) :
    build a H V x y=ink a (H i) (point checker (start a i) y) (x-start a i) := by
  have hB := center_band hy
  by_cases hx : band a x
  · have hx' : ¬(¬band a x ∧ core a y) := fun h => h.1 hx
    have hy' : ¬(¬band a y ∧ core a x) := fun h => h.1 hB
    rw [build,if_neg hx',if_neg hy']
    rcases (segment_bands ha i hl hr).mp hx with he|he
    · rw [he,Nat.sub_self,ink,height_zero hH.1,add_zero,checker_base]
    · rw [he,show start a i+ell a-start a i=ell a by omega,ink,height_end hH.2,checker_end]
      rw [←checker_base (start a i) y]
      apply paint_eq.mpr
      omega
  · have hu : x < start a i+ell a := lt_of_le_of_ne hr (fun he => hx ((segment_bands ha i hl hr).mpr (Or.inr he)))
    have hh : ¬band a x ∧ core a y := ⟨hx,hy⟩
    rw [build,if_pos hh,segment_loc i hl hu]

private theorem axis_cases {a x : ℕ} (hx : x < width a) :
    (∃ i : Fin 2, start a i ≤ x ∧ x < start a i+ell a) ∨
    x=0 ∨ x=period a ∨ x=2*period a := by
  have hP : period a=ell a+1 := by unfold period; omega
  have hW : width a=2*period a+1 := rfl
  by_cases h0 : 1 ≤ x ∧ x < period a
  · left
    refine ⟨0,?_⟩
    simp [start,off]
    omega
  · by_cases h1 : period a+1 ≤ x ∧ x < 2*period a
    · left
      refine ⟨1,?_⟩
      simp [start,off]
      omega
    · right
      omega

private theorem connector_band {a x : ℕ} (h : x=0 ∨ x=period a ∨ x=2*period a) :
    band a x ∧ band a (x+1) := by rcases h with rfl|rfl|rfl <;> unfold band core <;> omega

private theorem center_pair {a x : ℕ} (ha : 0 < a) (h : band a x) (h' : band a (x+1)) :
    core a x ↔ core a (x+1) := by
  have hp : 2 < period a := by unfold period ell; omega
  unfold band core at *
  omega

private theorem build_h_proper {a : ℕ} (ha : 0 < a) {H V : Fin 2→ℤ}
    (hH : ∀ i, -(a:ℤ) ≤ H i ∧ H i ≤ a) {x y : ℕ} (hx : x < width a)
    (hb : band a x ∨ band a y) (hb' : band a (x+1) ∨ band a y) :
    build a H V x y ≠ build a H V (x+1) y := by
  by_cases hy : band a y
  · by_cases hc : core a y
    · rcases axis_cases hx with ⟨i,hl,hr⟩|h
      · rw [build_h_at ha i (hH i) hc hl hr.le,build_h_at ha i (hH i) hc (by omega) (by omega)]
        rw [show x+1-start a i=(x-start a i)+1 by omega]
        exact (line_ink_step a (H i) (point checker (start a i) y) _).1
      · obtain ⟨h1,h2⟩ := connector_band h
        simpa [build,h1,h2,hy] using checker_ne x y
    · rw [bad_core hy hc, bad_core hy hc]
      exact checker_ne x y
  · have h1 := hb.resolve_right hy
    have h2 := hb'.resolve_right hy
    by_cases hc : core a x
    · have hc' := (center_pair ha h1 h2).mp hc
      unfold build
      rw [if_neg (show ¬(¬band a x ∧ core a y) from fun h => h.1 h1),
        if_neg (show ¬(¬band a (x+1) ∧ core a y) from fun h => h.1 h2),
        if_pos (show ¬band a y ∧ core a x from ⟨hy,hc⟩),
        if_pos (show ¬band a y ∧ core a (x+1) from ⟨hy,hc'⟩)]
      exact cross_ink_ne a (V (loc a y)) (y-start a (loc a y)) (start a (loc a y)) x
    · have hc' : ¬core a (x+1) := fun h => hc ((center_pair ha h1 h2).mpr h)
      simpa [build,h1,h2,hy,hc,hc'] using checker_ne x y

private theorem build_proper {a : ℕ} (ha : 0 < a) {H V : Fin 2→ℤ}
    (hH : ∀ i, -(a:ℤ) ≤ H i ∧ H i ≤ a) (hV : ∀ i, -(a:ℤ) ≤ V i ∧ V i ≤ a) :
    proper a (build a H V) := by
  intro x hx y hy hm
  have h := (mesh_iff ha hx hy).mp hm
  constructor
  · intro hl h'
    exact build_h_proper ha hH hl h ((mesh_iff ha (by omega) hy).mp h')
  · intro hl h'
    have hh := (mesh_iff ha hx (by omega : y+1 ≤ width a)).mp h'
    have ht := build_h_proper (H:=V) (V:=H) ha hV hl (h.elim Or.inr Or.inl) (hh.elim Or.inr Or.inl)
    have he : trans (build a H V) y x≠trans (build a H V) (y+1) x := by rwa [build_trans]
    exact he

private theorem build_rim {a : ℕ} (ha : 0 < a) (H V : Fin 2→ℤ) : rim a (build a H V) := by
  have p := p_pos ha
  have eq : width a=2*period a+1 := rfl
  have hB {u : ℕ} (h : u=0 ∨ u=width a) : band a u ∧ ¬core a u := by unfold band core; omega
  intro x hx y hy hb
  rcases hb with h|h|h|h
  · have hh := hB (Or.inl h)
    have he := bad_core hh.1 hh.2 V H y
    rw [←build_trans] at he
    exact congrArg Fin.val (he.trans (checker_symm y x))
  · have hh := hB (Or.inr h)
    have he := bad_core hh.1 hh.2 V H y
    rw [←build_trans] at he
    exact congrArg Fin.val (he.trans (checker_symm y x))
  · exact congrArg Fin.val (bad_core (hB (Or.inl h)).1 (hB (Or.inl h)).2 H V x)
  · exact congrArg Fin.val (bad_core (hB (Or.inr h)).1 (hB (Or.inr h)).2 H V x)

private theorem build_h_core {a : ℕ} (ha : 0 < a) {H V : Fin 2→ℤ} (i : Fin 2)
    (hi : -(a:ℤ) ≤ H i ∧ H i ≤ a) {y : ℕ} (hy : core a y) :
    hseg (build a H V) (start a i) y (ell a)=6*H i := by
  have he : hseg (build a H V) (start a i) y (ell a)=
      seg (fun j => height a (H i) (j+1)-height a (H i) j) 0 (ell a) := by
    unfold hseg seg
    apply Finset.sum_congr rfl
    intro j hj
    have hJ := Finset.mem_range.mp hj
    dsimp only
    rw [build_h_at (V:=V) ha i hi hy (by omega : start a i ≤ start a i+j) (by omega),
      build_h_at (V:=V) ha i hi hy (by omega : start a i ≤ start a i+j+1) (by omega)]
    rw [show start a i+j-start a i=j by omega,show start a i+j+1-start a i=j+1 by omega]
    simpa only [Nat.zero_add] using (line_ink_step a (H i) (point checker (start a i) y) j).2
  rw [he,seg_telescope,zero_add,height_end hi.2,height_zero hi.1,sub_zero]

private theorem build_h_end {a : ℕ} (H V : Fin 2→ℤ) (x : ℕ) {y : ℕ}
    (hy : band a y) (hy' : ¬core a y) : hseg (build a H V) x y (ell a)=0 := by
  have he : hseg (build a H V) x y (ell a)=hseg checker x y (ell a) := by
    unfold hseg seg
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    rw [bad_core hy hy',bad_core hy hy']
  exact he.trans (checker_h a x y)

private theorem construct {a : ℕ} (ha : 0 < a) (w : Hole→ℤ) (hw : admissible a w) :
    ∃ f : Color, proper a f ∧ rim a f ∧ ∀ q, face a f q=6*w q := by
  obtain ⟨H,V,hH,hV,h0,h1,h2,h3⟩ := find_flows hw
  let f := build a H V
  have pp := p_pos ha
  have e0 : start a 0=1 := by simp [start,off]
  have e1 : start a 1=period a+1 := by simp [start,off]
  have e2 : start a 0+ell a=period a := by simp [e0,period]
  have e3 : start a 1+ell a=2*period a := by rw [e1]; unfold period; omega
  have b0 : band a (start a 0) ∧ ¬core a (start a 0) := by rw [e0]; unfold band core; omega
  have b3 : band a (start a 1+ell a) ∧ ¬core a (start a 1+ell a) := by rw [e3]; unfold band core; omega
  have c1 : core a (start a 0+ell a) := by rw [e2]; unfold core; omega
  have c2 : core a (start a 1) := by rw [e1]; unfold core; omega
  have HH0 (i : Fin 2) : hseg f (start a i) (start a 0) (ell a)=0 := build_h_end H V _ b0.1 b0.2
  have HH1 (i : Fin 2) : hseg f (start a i) (start a 0+ell a) (ell a)=6*H i := build_h_core ha i (hH i) c1
  have HH2 (i : Fin 2) : hseg f (start a i) (start a 1) (ell a)=6*H i := build_h_core ha i (hH i) c2
  have HH3 (i : Fin 2) : hseg f (start a i) (start a 1+ell a) (ell a)=0 := build_h_end H V _ b3.1 b3.2
  have TV (x y : ℕ) : vseg f x y (ell a)=hseg (build a V H) y x (ell a) := by
    rw [←build_trans]
    rfl
  have VV0 (i : Fin 2) : vseg f (start a 0) (start a i) (ell a)=0 := by rw [TV, build_h_end V H _ b0.1 b0.2]
  have VV1 (i : Fin 2) : vseg f (start a 0+ell a) (start a i) (ell a)=6*V i := by rw [TV, build_h_core ha i (hV i) c1]
  have VV2 (i : Fin 2) : vseg f (start a 1) (start a i) (ell a)=6*V i := by rw [TV, build_h_core ha i (hV i) c2]
  have VV3 (i : Fin 2) : vseg f (start a 1+ell a) (start a i) (ell a)=0 := by rw [TV, build_h_end V H _ b3.1 b3.2]
  refine ⟨f,build_proper ha hH hV,build_rim ha H V,?_⟩
  rintro ⟨i,j⟩
  rcases two_fin i with rfl|rfl <;> rcases two_fin j with rfl|rfl <;>
    simp only [face_wire,wire,HH0,HH1,HH2,HH3,VV0,VV1,VV2,VV3] <;> omega

end PEqualNP.Outside.L_lib_2136_aux

theorem PEqualNP.Outside.L_lib_2136 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ a : Nat, 0 < a →
  let b := 1
  let l := 6*a
  let p := b+l
  let D := 2*p+b
  let C := Nat → Nat → Fin 3
  let F := Fin 2 × Fin 2
  let mesh := fun (x y : Nat) => x % p ≤ b ∨ y % p ≤ b
  let proper := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D,
    (x = 0 ∨ x = D ∨ y = 0 ∨ y = D) → (f x y).val = (x+y) % 2
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let face := fun (f : C) (q : F) =>
    let x := q.1.val*p+b
    let y := q.2.val*p+b
    ∑ i ∈ Finset.range l,
      (step (f (x+i) y) (f (x+i+1) y) + step (f (x+l) (y+i)) (f (x+l) (y+i+1)) -
       step (f (x+i) (y+l)) (f (x+i+1) (y+l)) - step (f x (y+i)) (f x (y+i+1)))
  let attainable := fun (w : F → Int) =>
    ∃ f : C, proper f ∧ rim f ∧ ∀ q, face f q = 6*w q
  ∀ w : F → Int, attainable w ↔
    (∑ q : F, w q) = 0 ∧
    (∀ q, |w q| ≤ 2*(a : Int)) ∧
    (∀ q t : F, q ≠ t → (q.1 = t.1 ∨ q.2 = t.2) → |w q + w t| ≤ 2*(a : Int)) := by
  dsimp only
  intro a ha w
  change (∃ f, L_lib_2136_aux.proper a f ∧ L_lib_2136_aux.rim a f ∧
    ∀ q, L_lib_2136_aux.faceOf L_lib_2136_aux.classStep a f q=6*w q) ↔ L_lib_2136_aux.admissible a w
  rw [L_lib_2136_aux.class_step]
  constructor
  · rintro ⟨f,hp,hr,hw⟩
    exact L_lib_2136_aux.necessary ha w f hp hr hw
  · exact L_lib_2136_aux.construct ha w
