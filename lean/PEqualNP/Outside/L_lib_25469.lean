import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25469

open Finset
open scoped symmDiff

private abbrev Mask := Finset ℕ
private abbrev Sub (T : Mask) := ↥T.powerset

private def enc (A : Mask) := ∑ p ∈ A, 2^p
private theorem enc_bit (A : Mask) (p : ℕ) : (enc A).testBit p = decide (p ∈ A) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, ← Nat.mem_bitIndices, ← List.mem_toFinset]
  simp [enc]

private theorem enc_lt {A : Mask} {N : ℕ} (ha : A ⊆ range N) : enc A < 2^N := by
  have hs : ∑ p ∈ range N, 2^p < 2^N := by
    clear ha
    induction N with
    | zero => simp
    | succ n ih => rw [sum_range_succ,pow_succ]; omega
  exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg ha (by simp)) hs

private theorem enc_flip (A : Mask) (i : ℕ) : enc (A ∆ {i}) = enc A ^^^ 2^i := by
  apply Nat.eq_of_testBit_eq
  intro p
  simp only [enc_bit,Nat.testBit_xor,Nat.testBit_two_pow]
  apply Bool.eq_iff_iff.mpr
  by_cases hi : p = i <;> by_cases ha : p ∈ A <;> simp_all [mem_symmDiff,eq_comm]

private def sgn (D : Mask) (p : ℕ) : ℂ := (-1 : ℂ)^(D.filter (· < p)).card
private def MG (N : ℕ) (F : Mask → ℂ) : Prop :=
  ∀ A ⊆ range N, ∀ B ⊆ range N,
    ∑ p ∈ A ∆ B, sgn (A ∆ B) p * F (A ∆ {p}) * F (B ∆ {p}) = 0

private theorem diff_sub {A B T : Mask} (a : A ⊆ T) (b : B ⊆ T) : A ∆ B ⊆ T := by
  intro i hi
  rcases mem_symmDiff.mp hi with h | h
  · exact a h.1
  · exact b h.1

private theorem mg_of_nat (N : ℕ) (G : ℕ → ℂ)
    (h : ∀ x y : ℕ, x < 2^N → y < 2^N → ∑ p ∈ range N,
      (if (x ^^^ y).testBit p = true then
        (-1 : ℂ)^((range p).filter (fun q => (x ^^^ y).testBit q = true)).card *
          G (x ^^^ 2^p) * G (y ^^^ 2^p) else 0) = 0) : MG N (G ∘ enc) := by
  intro A ha B hb
  have bit (p : ℕ) : (enc A ^^^ enc B).testBit p = decide (p ∈ A ∆ B) := by
    rw [Nat.testBit_xor,enc_bit,enc_bit]
    by_cases a : p ∈ A <;> by_cases b : p ∈ B <;> simp [a,b,mem_symmDiff]
  have eqs (p : ℕ) : ((range p).filter fun q => q ∈ A ∆ B) =
      (A ∆ B).filter (· < p) := by ext q; simp [and_comm]
  have hh := h (enc A) (enc B) (enc_lt ha) (enc_lt hb)
  simp only [bit,decide_eq_true_eq,eqs,← enc_flip] at hh
  rw [← Finset.sum_filter] at hh
  have he : (range N).filter (· ∈ A ∆ B) = A ∆ B := by
    ext q
    exact mem_filter.trans (and_iff_right_of_imp (fun h => diff_sub ha hb h))
  simpa [he,Function.comp_def,sgn] using hh

private def det2 (F : Mask → ℂ) (r s c d : Mask) :=
  F (r ∪ c) * F (s ∪ d) - F (s ∪ c) * F (r ∪ d)

private def low (L : ℕ) := range L
private def high (L N : ℕ) := Ico L N
private def small (F : Mask → ℂ) (L N e : ℕ) :=
  ∀ r ⊆ low L, ∀ s ⊆ low L, r.card % 2 = e → s.card % 2 = e →
    ∀ c ⊆ high L N, ∀ d ⊆ high L N, det2 F r s c d = 0

private theorem togsub {T A : Mask} (ha : A ⊆ T) {i : ℕ} (hi : i ∈ T) : A ∆ {i} ⊆ T :=
  diff_sub ha (singleton_subset_iff.mpr hi)

private theorem togpar (A : Mask) (i : ℕ) : (A ∆ {i}).card % 2 = 1 - A.card % 2 := by
  by_cases hi : i ∈ A
  · have h : A ∆ {i} = A.erase i := by ext x; simp [mem_symmDiff]; grind
    rw [h,card_erase_of_mem hi]
    have := card_pos.mpr ⟨i,hi⟩
    omega
  · have h : A ∆ {i} = insert i A := by ext x; simp [mem_symmDiff]; grind
    rw [h,card_insert_of_notMem hi]
    omega

private theorem low_high {r c : Mask} {L N : ℕ} (hr : r ⊆ low L) (hc : c ⊆ high L N) :
    Disjoint r c := by
  apply Finset.disjoint_left.mpr
  intro x hx hxc
  exact (mem_range.mp (hr hx)).not_ge (mem_Ico.mp (hc hxc)).1

private theorem union_ok {L N : ℕ} (hl : L ≤ N) {r c : Mask}
    (hr : r ⊆ low L) (hc : c ⊆ high L N) : r ∪ c ⊆ range N := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact mem_range.mpr ((mem_range.mp (hr h)).trans_le hl)
  · exact mem_range.mpr (mem_Ico.mp (hc h)).2

private theorem pairs {L N : ℕ} {r s c d : Mask} (hr : r ⊆ low L) (hs : s ⊆ low L)
    (hc : c ⊆ high L N) (hd : d ⊆ high L N) :
    (r ∪ c) ∆ (s ∪ d) = (r ∆ s) ∪ (c ∆ d) := by
  have h₁ := disjoint_left.mp (low_high hr hd)
  have h₂ := disjoint_left.mp (low_high hs hc)
  ext x
  simp only [mem_union,mem_symmDiff]
  grind

private theorem flip_union {r c : Mask} {p : ℕ} (hp : p ∉ c) :
    (r ∪ c) ∆ {p} = (r ∆ {p}) ∪ c := by
  ext x
  simp only [mem_union,mem_singleton,mem_symmDiff]
  grind

-- Swapping the low masks preserves every sign. Subtraction cancels the high-bit terms
-- because they are minors of the assumed one-dimensional row parity.
private theorem transfer {F : Mask → ℂ} {L N e : ℕ} (hl : L ≤ N) (mg : MG N F)
    (sm : small F L N e) {r s c d : Mask} (hr : r ⊆ low L) (hs : s ⊆ low L)
    (hc : c ⊆ high L N) (hd : d ⊆ high L N) (er : r.card % 2 = e) (es : s.card % 2 = e) :
    ∑ p ∈ r ∆ s, sgn (r ∆ s) p * det2 F (r ∆ {p}) (s ∆ {p}) c d = 0 := by
  let A := r ∆ s
  let B := c ∆ d
  have hA : A ⊆ low L := diff_sub hr hs
  have hB : B ⊆ high L N := diff_sub hc hd
  have ident (p : ℕ) (hp : p ∈ A) : sgn (A ∪ B) p = sgn A p := by
    unfold sgn
    congr 2
    ext x
    have hp' := mem_range.mp (hA hp)
    have hh (hx : x ∈ B) := (mem_Ico.mp (hB hx)).1
    simp only [mem_filter,mem_union]
    grind
  have h₁ := mg _ (union_ok hl hr hc) _ (union_ok hl hs hd)
  have h₂ := mg _ (union_ok hl hs hc) _ (union_ok hl hr hd)
  rw [pairs hr hs hc hd] at h₁
  rw [pairs hs hr hc hd, symmDiff_comm s r] at h₂
  let Z := fun p => sgn (A ∪ B) p *
      (F ((r ∪ c) ∆ {p}) * F ((s ∪ d) ∆ {p}) - F ((s ∪ c) ∆ {p}) * F ((r ∪ d) ∆ {p}))
  have hz : ∑ p ∈ A ∪ B, Z p = 0 := by
    have hz := congrArg₂ (fun a b : ℂ => a-b) h₁ h₂
    rw [← sum_sub_distrib,sub_self] at hz
    convert hz using 1
    apply sum_congr rfl
    intro p _
    dsimp [Z,A,B]
    ring
  rw [sum_union (low_high hA hB)] at hz
  have highZ : ∑ p ∈ B, Z p = 0 := by
    apply sum_eq_zero
    intro p hp
    have hpc := hB hp
    have nr : p ∉ r := fun h => disjoint_left.mp (low_high hr hB) h hp
    have ns : p ∉ s := fun h => disjoint_left.mp (low_high hs hB) h hp
    have hh := sm r hr s hs er es _ (togsub hc hpc) _ (togsub hd hpc)
    unfold Z
    simp only [union_comm r c,union_comm s d,union_comm s c,union_comm r d,
      flip_union nr,flip_union ns]
    rw [← mul_zero (sgn (A ∪ B) p)]
    congr 1
    simpa only [det2,union_comm r,union_comm s] using hh
  rw [highZ,add_zero] at hz
  refine Eq.trans (sum_congr rfl ?_) hz
  intro p hp
  have nc : p ∉ c := fun h => disjoint_left.mp (low_high hA hc) hp h
  have nd : p ∉ d := fun h => disjoint_left.mp (low_high hA hd) hp h
  simp only [Z,ident p hp,flip_union nc,flip_union nd,det2,A]

private theorem toggle_diff (r s : Mask) (i : ℕ) :
    (r ∆ {i}) ∆ (s ∆ {i}) = r ∆ s := by
  rw [symmDiff_symmDiff_symmDiff_comm]
  simp

private theorem twice_diff (r s : Mask) {i j : ℕ} (hi : i ∈ r ∆ s)
    (hj : j ∈ r ∆ s) (hij : i ≠ j) :
    ((r ∆ {i}) ∆ {j}) ∆ s = ((r ∆ s).erase i).erase j := by
  ext p
  simp only [mem_symmDiff,mem_singleton,mem_erase] at *
  grind

private theorem twice_swap (r s : Mask) {i j : ℕ} (hij : i ≠ j)
    (hh : r ∆ s = {i,j}) : r ∆ {i} ∆ {j} = s := by
  ext p
  have h := Finset.ext_iff.mp hh p
  simp only [mem_symmDiff,mem_singleton,mem_insert] at *
  grind

-- Among nonzero minors of the opposite parity, choose one of least row distance.
-- At distance two the signed contributions coincide. At larger distances the
-- intermediate row vanishes in both selected columns by minimality.
private theorem propagate {F : Mask → ℂ} {L N e : ℕ} (hl : L ≤ N) (mg : MG N F)
    (he : e < 2) (sm : small F L N (1-e)) : small F L N e := by
  intro r hr s hs er es c hc d hd
  generalize hnum : (r ∆ s).card = n
  induction n using Nat.strong_induction_on generalizing r s with
  | ind n ih =>
    by_contra bad
    have ne : (r ∆ s).Nonempty := by
      by_contra! h
      have heq : r = s := by
        ext p
        have hh : p ∉ r ∆ s := by simp [h]
        simp only [mem_symmDiff] at hh
        tauto
      subst s
      simp [det2] at bad
    obtain ⟨i,hi⟩ := ne
    have hL := diff_sub hr hs
    have ii := hL hi
    have tr := transfer hl mg sm (togsub hr ii) (togsub hs ii) hc hd
      (by rw [togpar,er]) (by rw [togpar,es])
    rw [toggle_diff] at tr
    by_cases pair : ∃ j, i ≠ j ∧ r ∆ s = {i,j}
    · obtain ⟨j,hij,hp⟩ := pair
      have hq : s ∆ r = {i,j} := by rw [symmDiff_comm,hp]
      have hn := twice_swap r s hij hp
      have hn' := twice_swap s r hij hq
      have sg : sgn {i,j} i = -(sgn {i,j} j) := by
        rcases lt_or_gt_of_ne hij with h | h <;>
          simp [sgn,filter_insert,Finset.filter_singleton, h,not_lt.mpr h.le]
      rw [hp,sum_insert (by simpa using hij),sum_singleton,hn,hn'] at tr
      simp only [symmDiff_symmDiff_cancel_right] at tr
      have opp : det2 F s r c d = -det2 F r s c d := by unfold det2; ring
      rw [opp,← neg_eq_iff_eq_neg.mpr sg] at tr
      have z : 2 * sgn {i,j} i * det2 F r s c d = 0 := by linear_combination tr
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by simp [sgn])) bad z
    · have zero (p : ℕ) (hp : p ∈ r ∆ s) (hpi : p ≠ i) :
          det2 F (r ∆ {i} ∆ {p}) (s ∆ {i} ∆ {p}) c d = 0 := by
        let w := r ∆ {i} ∆ {p}
        have pw : {i,p} ⊂ r ∆ s := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨by simpa [insert_subset_iff,singleton_subset_iff] using And.intro hi hp,?_⟩
          intro hh
          exact pair ⟨p,hpi.symm,hh.symm⟩
        have wL : w ⊆ low L := togsub (togsub hr ii) (hL hp)
        have we : w.card % 2 = e := by dsimp [w]; rw [togpar,togpar,er]; omega
        have wR : w ∆ r = {i,p} := by
          ext a
          simp only [w,mem_symmDiff,mem_singleton,mem_insert]
          grind
        have wr := ih (w ∆ r).card (by
          rw [← hnum,wR]
          exact card_lt_card pw) w wL r hr we er rfl
        have ws := ih (w ∆ s).card (by
          rw [← hnum,show w ∆ s = _ from twice_diff r s hi hp hpi.symm]
          exact lt_of_le_of_lt (card_le_card (erase_subset _ _)) (card_lt_card (erase_ssubset hi))) w wL s hs we es rfl
        have zc : F (w ∪ c) * det2 F r s c d = 0 := by
          unfold det2 at *
          linear_combination F (r ∪ c) * ws - F (s ∪ c) * wr
        have zd : F (w ∪ d) * det2 F r s c d = 0 := by
          unfold det2 at *
          linear_combination F (r ∪ d) * ws - F (s ∪ d) * wr
        change det2 F w _ c d = 0
        simp [det2,(mul_eq_zero.mp zc).resolve_right bad,(mul_eq_zero.mp zd).resolve_right bad]
      rw [sum_eq_single i (fun p hp hn => by rw [zero p hp hn,mul_zero])
        (fun h => (h hi).elim)] at tr
      simp only [symmDiff_symmDiff_cancel_right] at tr
      exact mul_ne_zero (by simp [sgn]) bad tr

private def mat (F : Mask → ℂ) (L N : ℕ) : Matrix (Sub (low L)) (Sub (high L N)) ℂ :=
  fun r c => F (r.val ∪ c.val)
private def row (F : Mask → ℂ) (L N : ℕ) (r : Mask) (c : Sub (high L N)) := F (r ∪ c.val)
private def W (F : Mask → ℂ) (L N e : ℕ) : Submodule ℂ (Sub (high L N) → ℂ) :=
  Submodule.span ℂ {z | ∃ r ⊆ low L, r.card % 2 = e ∧ z = row F L N r}

private theorem row_mem {F : Mask → ℂ} {L N e : ℕ} {r : Mask} (hr : r ⊆ low L) (er : r.card % 2 = e) :
    row F L N r ∈ W F L N e := Submodule.subset_span ⟨r,hr,er,rfl⟩

private theorem dim_small {F : Mask → ℂ} {L N e : ℕ} :
    Module.finrank ℂ (W F L N e) ≤ 1 ↔ small F L N e := by
  classical
  constructor
  · intro h r hr s hs er es c hc d hd
    obtain ⟨z,hz⟩ := finrank_le_one_iff.mp h
    obtain ⟨a,ha⟩ := hz ⟨_,row_mem hr er⟩
    obtain ⟨b,hb⟩ := hz ⟨_,row_mem hs es⟩
    let C : Sub (high L N) := ⟨c,mem_powerset.mpr hc⟩
    let D : Sub (high L N) := ⟨d,mem_powerset.mpr hd⟩
    have eqr (x) : a * z.val x = row F L N r x := congrFun (congrArg Subtype.val ha) x
    have eqs (x) : b * z.val x = row F L N s x := congrFun (congrArg Subtype.val hb) x
    change row F L N r C * row F L N s D - row F L N s C * row F L N r D = 0
    rw [← eqr C,← eqs D,← eqs C,← eqr D]
    ring
  · intro h
    by_cases piv : ∃ r ⊆ low L, r.card % 2 = e ∧ ∃ d : Sub (high L N), row F L N r d ≠ 0
    · obtain ⟨r,hr,er,d,hd⟩ := piv
      have le : W F L N e ≤ Submodule.span ℂ {row F L N r} := by
        apply Submodule.span_le.mpr
        rintro z ⟨s,hs,es,rfl⟩
        apply Submodule.mem_span_singleton.mpr
        refine ⟨row F L N s d / row F L N r d, ?_⟩
        funext c
        have hh := h r hr s hs er es c.val (mem_powerset.mp c.property) d.val (mem_powerset.mp d.property)
        change row F L N r c * row F L N s d - row F L N s c * row F L N r d = 0 at hh
        change _ / _ * _ = _
        field_simp
        linear_combination hh
      have hn : row F L N r ≠ 0 := fun he => hd (by simp [he])
      exact (Submodule.finrank_mono le).trans_eq (finrank_span_singleton hn)
    · have he : W F L N e = ⊥ := by
        apply le_antisymm _ bot_le
        apply Submodule.span_le.mpr
        rintro z ⟨r,hr,er,rfl⟩
        apply (Submodule.mem_bot ℂ).mpr
        funext d
        by_contra hn
        exact piv ⟨r,hr,er,d,hn⟩
      exact (Submodule.finrank_eq_zero.mpr he).le.trans (by decide)

private theorem rank_obstruction {F : Mask → ℂ} {L N b : ℕ} (hl : L ≤ N) (hb : b < 2)
    (par : ∀ A ⊆ range N, A.card % 2 = b → F A = 0) (mg : MG N F) :
    (mat F L N).rank ≠ 3 := by
  classical
  let U := W F L N
  have span_eq : Submodule.span ℂ (Set.range (mat F L N).row) = U 0 ⊔ U 1 := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨r,rfl⟩
      have hm : row F L N r.val ∈ U (r.val.card % 2) := row_mem (mem_powerset.mp r.property) rfl
      rcases (show r.val.card % 2 = 0 ∨ r.val.card % 2 = 1 by omega) with he | he
      · rw [he] at hm
        exact Submodule.mem_sup_left hm
      · rw [he] at hm
        exact Submodule.mem_sup_right hm
    · apply sup_le <;> apply Submodule.span_le.mpr <;> rintro _ ⟨r,hr,_,rfl⟩ <;>
        exact Submodule.subset_span ⟨⟨r,mem_powerset.mpr hr⟩,rfl⟩
  have eval0 (e : ℕ) (c : Sub (high L N)) (hc : (e+c.val.card)%2 = b) :
      U e ≤ LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Sub (high L N) => ℂ) c) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,hr,er,rfl⟩
    change F (r ∪ c.val) = 0
    have hc' := mem_powerset.mp c.property
    apply par _ (union_ok hl hr hc')
    rw [card_union_of_disjoint (low_high hr hc')]
    omega
  have dis : Disjoint (U 0) (U 1) := by
    apply Submodule.disjoint_def.mpr
    intro z hz hz'
    funext c
    by_cases he : (0 + c.val.card)%2 = b
    · exact eval0 0 c he hz
    · exact eval0 1 c (by omega) hz'
  have sumdim := Submodule.finrank_sup_add_finrank_inf_eq (U 0) (U 1)
  rw [dis.eq_bot,finrank_bot,add_zero,← span_eq,← Matrix.rank_eq_finrank_span_row] at sumdim
  intro H
  have eqv : Module.finrank ℂ (U 0) ≤ 1 ↔ Module.finrank ℂ (U 1) ≤ 1 := by
    constructor
    · intro h
      exact dim_small.mpr (propagate hl mg (e := 1) (by decide) (dim_small.mp h))
    · intro h
      exact dim_small.mpr (propagate hl mg (e := 0) (by decide) (dim_small.mp h))
  omega

private def box (k l : ℕ) (A : Mask) := (enc A / 2^(k*l)) % 2^k
private def seg (k o m : ℕ) := Ico (k*o) (k*(o+m))
private def leg (k o m : ℕ) (T : Mask) (M : Fin 3 → ℕ → ℂ) :
    Matrix (Sub T) (Fin 3) ℂ := fun r a => ∏ j ∈ range m, M a (box k (o+j) r.val)

private theorem bit_box (k l : ℕ) (A : Mask) (q : ℕ) :
    (box k l A).testBit q = decide (q < k ∧ q+k*l ∈ A) := by
  simp [box,Nat.testBit_div_two_pow,enc_bit]

private theorem in_seg {q k j o m : ℕ} (hq : q < k) (hj : j < m) :
    q+k*(o+j) ∈ seg k o m := by
  apply mem_Ico.mpr
  constructor
  · have := Nat.mul_le_mul_left k (show o ≤ o+j by omega)
    omega
  · calc
      q+k*(o+j) < k+k*(o+j) := by omega
      _ = k*(o+j+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left k (by omega)

private theorem box_pack {k o m : ℕ} (hk : 0 < k) (f : ℕ → ℕ) (hf : ∀ j, f j < 2^k) :
    ∃ A ⊆ seg k o m, ∀ j < m, box k (o+j) A = f j := by
  let A := (seg k o m).filter fun i => (f (i/k-o)).testBit (i%k) = true
  refine ⟨A,filter_subset _ _,?_⟩
  intro j hj
  apply Nat.eq_of_testBit_eq
  intro q
  rw [bit_box]
  by_cases hq : q < k
  · have hseg := in_seg (o := o) hq hj
    simp [A,hq,hseg,Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt hq,Nat.mod_eq_of_lt hq]
  · have hh := Nat.testBit_lt_two_pow ((hf j).trans_le (Nat.pow_le_pow_right (by decide) (by omega : k ≤ q)))
    simp [hq,hh]

private theorem box_local {k o m j : ℕ} (hj : j < m) {A B : Mask}
    (h : ∀ p ∈ seg k o m, p ∈ A ↔ p ∈ B) : box k (o+j) A = box k (o+j) B := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [bit_box,bit_box]
  by_cases hq : q < k
  · simp [hq, h _ (in_seg hq hj)]
  · simp [hq]

-- Each determinant vanishes on one competing colour. Their product selects
-- the target colour using evaluations on two independently chosen legs.
private theorem isolate (M : Fin 3 → ℕ → ℂ) (B m : ℕ)
    (hn : ∀ a b : Fin 3, a ≠ b → ∃ i j, i < B ∧ j < B ∧ M a i * M b j ≠ M a j * M b i)
    (t : Fin 3 → ℂ)
    (eqn : ∀ i < B, ∀ j < B, ∀ z < B, ∑ b, M b i * M b j * M b z ^ m * t b = 0) :
    t = 0 := by
  funext a
  let b := a + 1
  let c := a + 2
  have hab : a ≠ b := by dsimp [b]; fin_cases a <;> decide
  have hac : a ≠ c := by dsimp [c]; fin_cases a <;> decide
  have cover (x : Fin 3) : x = a ∨ x = b ∨ x = c := by dsimp [b,c]; fin_cases a <;> fin_cases x <;> decide
  obtain ⟨i,I,hi,hI,hb⟩ := hn a b hab
  obtain ⟨j,J,hj,hJ,hc⟩ := hn a c hac
  obtain ⟨z,hz,hza⟩ : ∃ z < B, M a z ≠ 0 := by
    by_contra! h
    exact hb (by simp [h i hi,h I hI])
  let P (x : Fin 3) := (M x i*M b I - M x I*M b i)*(M x j*M c J - M x J*M c j)* M x z ^ m*t x
  have hzsum : ∑ x, P x = 0 := by
    calc
      _ = M b I*M c J * (∑ x, M x i*M x j*M x z ^ m*t x) -
          M b i*M c J * (∑ x, M x I*M x j*M x z ^ m*t x) -
          M b I*M c j * (∑ x, M x i*M x J*M x z ^ m*t x) +
          M b i*M c j * (∑ x, M x I*M x J*M x z ^ m*t x) := by
            simp only [Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
            apply sum_congr rfl
            intro x _
            unfold P
            ring
      _ = 0 := by rw [eqn _ hi _ hj _ hz,eqn _ hI _ hj _ hz,eqn _ hi _ hJ _ hz,eqn _ hI _ hJ _ hz]; ring
  rw [sum_eq_single a (fun x _ hn => by
    rcases (cover x).resolve_left hn with rfl | rfl <;> simp [P,mul_comm]) (by simp)] at hzsum
  exact (mul_eq_zero.mp hzsum).resolve_left (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hb)
      (sub_ne_zero.mpr hc)) (pow_ne_zero _ hza))

private theorem leg_inj {k o m : ℕ} (hk : 0 < k) (hm : 2 ≤ m) (T : Mask) (hT : seg k o m ⊆ T)
    (M : Fin 3 → ℕ → ℂ) (hn : ∀ a b : Fin 3, a ≠ b → ∃ i j, i < 2^k ∧ j < 2^k ∧
        M a i*M b j ≠ M a j*M b i) : Function.Injective (leg k o m T M).mulVecLin := by
  rw [← LinearMap.ker_eq_bot,Matrix.ker_mulVecLin_eq_bot_iff]
  intro t ht
  apply isolate M (2^k) (m-2) hn t
  intro i hi j hj z hz
  let f := fun l : ℕ => if l = 0 then i else if l = 1 then j else z
  obtain ⟨A,hA,hget⟩ := box_pack (o := o) (m := m) hk f (by intro l; dsimp [f]; split <;> first | assumption | split <;> assumption)
  let U : Sub T := ⟨A,mem_powerset.mpr (hA.trans hT)⟩
  have hmul (x : Fin 3) : leg k o m T M U x = M x i * M x j * M x z^(m-2) := by
    change (∏ l ∈ range m, M x (box k (o+l) A)) = _
    have hh : (∏ l ∈ range m, M x (box k (o+l) A)) = ∏ l ∈ range m, M x (f l) := by
      apply prod_congr rfl
      intro l hl
      rw [hget l (mem_range.mp hl)]
    rw [hh,show m = 2+(m-2) by omega,prod_range_add]
    simp [prod_range_succ,f,show ∀ l : ℕ, 2+l ≠ 1 by omega]
  have hU := congrFun ht U
  change ∑ x, leg k o m T M U x * t x = 0 at hU
  simpa only [hmul] using hU

private def signature (k D : ℕ) (M : Fin 3 → ℕ → ℂ) (v : Fin 3 → ℂ) (x : ℕ) :=
  ∑ a, v a * ∏ l ∈ range D, M a ((x / 2^(k*l)) % 2^k)

private theorem rank_three (k D : ℕ) (M : Fin 3 → ℕ → ℂ) (v : Fin 3 → ℂ)
    (hk : 0 < k) (hD : 4 ≤ D) (hv : ∀ a, v a ≠ 0)
    (hn : ∀ a b : Fin 3, a ≠ b → ∃ i j, i < 2^k ∧ j < 2^k ∧
        M a i*M b j ≠ M a j*M b i) :
    (mat (signature k D M v ∘ enc) (k*2) (D*k)).rank = 3 := by
  classical
  let L := k*2
  let N := D*k
  have hd : 2+(D-2) = D := by omega
  have hL : seg k 0 2 = low L := by simp [seg,low,L]
  have hR : seg k 2 (D-2) = high L N := by simp [seg,high,L,N,hd,Nat.mul_comm k D]
  let A := leg k 0 2 (low L) M
  let B := leg k 2 (D-2) (high L N) M
  have injA : Function.Injective A.mulVecLin := leg_inj hk (by decide) _ hL.le M hn
  have injB : Function.Injective B.mulVecLin := leg_inj hk (by omega) _ hR.le M hn
  have fac : mat (signature k D M v ∘ enc) L N = A * (Matrix.diagonal v * B.transpose) := by
    funext r c
    have hr := mem_powerset.mp r.property
    have hc := mem_powerset.mp c.property
    have head (j) (hj : j < 2) : box k j (r.val ∪ c.val) = box k j r.val := by
      simpa using box_local (k := k) (o := 0) hj (A := r.val ∪ c.val) (B := r.val) (by
        intro p hp
        rw [hL] at hp
        have hh : p ∉ c.val := fun h => (mem_range.mp hp).not_ge (mem_Ico.mp (hc h)).1
        simp [hh])
    have tail (j) (hj : j < D-2) : box k (2+j) (r.val ∪ c.val) = box k (2+j) c.val := by
      apply box_local hj
      intro p hp
      rw [hR] at hp
      have hh : p ∉ r.val := fun h => (mem_range.mp (hr h)).not_ge (mem_Ico.mp hp).1
      simp [hh]
    have sep (a) : (∏ l ∈ range D, M a (box k l (r.val ∪ c.val))) = A r a * B c a := by
      calc
        _ = (∏ j ∈ range 2, M a (box k j (r.val ∪ c.val))) *
            (∏ j ∈ range (D-2), M a (box k (2+j) (r.val ∪ c.val))) := by
              simpa only [hd] using prod_range_add (fun l => M a (box k l (r.val ∪ c.val))) 2 (D-2)
        _ = _ := by
          apply congrArg₂ (· * ·)
          · apply prod_congr rfl
            intro j hj
            simp [head j (mem_range.mp hj)]
          · apply prod_congr rfl
            intro j hj
            rw [tail j (mem_range.mp hj)]
    change ∑ a, v a * (∏ l ∈ range D, M a (box k l (r.val ∪ c.val))) = _
    rw [Matrix.mul_apply]
    apply sum_congr rfl
    intro a _
    rw [sep,Matrix.diagonal_mul,Matrix.transpose_apply]
    ring
  have surB : Function.Surjective B.transpose.mulVecLin :=
    LinearIndependent.mulVec_surjective (M := B.transpose) (Matrix.mulVec_injective_iff.mp injB)
  have surv : Function.Surjective (Matrix.diagonal v).mulVecLin := by
    intro q
    refine ⟨fun a => q a/v a, ?_⟩
    funext a
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec_diagonal]
    rw [mul_comm, div_mul_cancel₀ _ (hv a)]
  have surP : Function.Surjective (Matrix.diagonal v * B.transpose).mulVecLin := by
    rw [Matrix.mulVecLin_mul]
    exact surv.comp surB
  change (mat _ L N).rank = _
  rw [fac,Matrix.rank,Matrix.mulVecLin_mul,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr surP),
    LinearMap.finrank_range_of_inj injA]
  simp

private theorem main : ∀ (k D : ℕ) (M : Fin 3 → ℕ → ℂ) (v : Fin 3 → ℂ), 1 ≤ k → 4 ≤ D →
  (∀ a : Fin 3, v a ≠ 0) →
  (∀ a b : Fin 3, a ≠ b → ∃ i j : ℕ, i < 2 ^ k ∧ j < 2 ^ k ∧ M a i * M b j ≠ M a j * M b i) →
  let N : ℕ := D * k
  let G : ℕ → ℂ := fun x =>
    (Finset.univ : Finset (Fin 3)).sum (fun a : Fin 3 =>
      v a * (Finset.range D).prod (fun l => M a ((x / 2 ^ (k * l)) % 2 ^ k)))
  let wt : ℕ → ℕ := fun x => ((Finset.range N).filter (fun q => Nat.testBit x q = true)).card
  ¬ (((∀ x : ℕ, x < 2 ^ N → wt x % 2 = 1 → G x = 0) ∨ (∀ x : ℕ, x < 2 ^ N → wt x % 2 = 0 → G x = 0)) ∧
     (∀ x y : ℕ, x < 2 ^ N → y < 2 ^ N →
        (Finset.range N).sum (fun p =>
          if Nat.testBit (x ^^^ y) p = true then
            (-1 : ℂ) ^ (((Finset.range p).filter (fun q => Nat.testBit (x ^^^ y) q = true)).card)
              * G (x ^^^ (2 ^ p)) * G (y ^^^ (2 ^ p))
          else 0) = 0)) := by
  intro k D M v hk hD hv hn
  dsimp only
  rintro ⟨hp,hm⟩
  let G := signature k D M v
  let F := G ∘ enc
  have mg : MG (D*k) F := mg_of_nat _ G hm
  have ht {A : Mask} (hA : A ⊆ range (D*k)) :
      ((range (D*k)).filter (fun p => (enc A).testBit p = true)) = A := by
    ext p
    simp only [mem_filter,enc_bit,decide_eq_true_eq]
    exact and_iff_right_of_imp fun h => hA h
  have par : ∃ b < 2, ∀ A ⊆ range (D*k), A.card % 2 = b → F A = 0 := by
    rcases hp with h | h
    · refine ⟨1,by decide,fun A hA e => h (enc A) (enc_lt hA) ?_⟩
      rw [ht hA,e]
    · refine ⟨0,by decide,fun A hA e => h (enc A) (enc_lt hA) ?_⟩
      rw [ht hA,e]
  obtain ⟨b,hb,hpar⟩ := par
  have hl : k*2 ≤ D*k := by rw [Nat.mul_comm D]; exact Nat.mul_le_mul_left _ (by omega)
  exact rank_obstruction hl hb hpar mg (rank_three k D M v hk hD hv hn)

end PEqualNP.Outside.L_lib_25469

theorem PEqualNP.Outside.L_lib_25469 : ∀ (k D : ℕ) (M : Fin 3 → ℕ → ℂ) (v : Fin 3 → ℂ), 1 ≤ k → 4 ≤ D →
  (∀ a : Fin 3, v a ≠ 0) →
  (∀ a b : Fin 3, a ≠ b → ∃ i j : ℕ, i < 2 ^ k ∧ j < 2 ^ k ∧ M a i * M b j ≠ M a j * M b i) →
  let N : ℕ := D * k
  let G : ℕ → ℂ := fun x =>
    (Finset.univ : Finset (Fin 3)).sum (fun a : Fin 3 =>
      v a * (Finset.range D).prod (fun l => M a ((x / 2 ^ (k * l)) % 2 ^ k)))
  let wt : ℕ → ℕ := fun x => ((Finset.range N).filter (fun q => Nat.testBit x q = true)).card
  ¬ (((∀ x : ℕ, x < 2 ^ N → wt x % 2 = 1 → G x = 0) ∨ (∀ x : ℕ, x < 2 ^ N → wt x % 2 = 0 → G x = 0)) ∧
     (∀ x y : ℕ, x < 2 ^ N → y < 2 ^ N →
        (Finset.range N).sum (fun p =>
          if Nat.testBit (x ^^^ y) p = true then
            (-1 : ℂ) ^ (((Finset.range p).filter (fun q => Nat.testBit (x ^^^ y) q = true)).card)
              * G (x ^^^ (2 ^ p)) * G (y ^^^ (2 ^ p))
          else 0) = 0)) := by
  exact PEqualNP.Outside.L_lib_25469.main
