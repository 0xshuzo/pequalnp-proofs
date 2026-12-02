import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_pcx_619

namespace PEqualNP.Outside.L_pcx_620.Count
theorem image_card {X Y P : Type*} [Fintype P] (S : Set X) (F : X→Y)
    (key : S→P) (onto : Function.Surjective key)
    (same : ∀ a b : S, F a.val=F b.val ↔ key a=key b) :
    (F '' S).ncard=Fintype.card P := by
  classical
  choose rep spec using onto
  let act (p : P) : ↥(F '' S) := ⟨F (rep p).val,⟨(rep p).val,(rep p).property,rfl⟩⟩
  have inj : Function.Injective act := by
    intro i j h
    have e : F (rep i).val = F (rep j).val := congrArg Subtype.val h
    simpa only [spec] using (same _ _).mp e
  have sur : Function.Surjective act := by
    rintro ⟨z,x,hx,rfl⟩
    let a : S := ⟨x,hx⟩
    refine ⟨key a,Subtype.ext ?_⟩
    exact (same (rep (key a)) a).mpr (spec _)
  let e := Equiv.ofBijective act ⟨inj,sur⟩
  rw [← Nat.card_coe_set_eq]
  simpa only [Nat.card_eq_fintype_card] using (Nat.card_congr e.symm)

def allowed (s a b : Nat) : Finset Nat :=
  (Finset.range (s+1)).filter fun p => (a+p+2*(s-p)) % 3=b

theorem mem_allowed {s a b p : Nat} :
    p∈allowed s a b ↔ p ≤ s ∧ (a+p+2*(s-p)) % 3=b := by
  simp [allowed,Nat.lt_succ_iff]
theorem card_allowed (s a b : Nat) :
    (allowed s a b).card=(List.range (s+1)).countP (fun p => (a+p+2*(s-p)) % 3==b) := by
  rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup ((show (List.range (s+1)).Nodup from List.nodup_range).filter _)]
  congr 1
  ext p
  simp [allowed]
def width {r W : Nat} (q : Fin (r+1)→Fin (W+1)) (i : Fin r) := (q i.succ).val-(q i.castSucc).val
abbrev Keys {r W : Nat} (q : Fin (r+1)→Fin (W+1)) (s : Fin (r+1)→Fin 3) :=
  ∀ i : Fin r, ↥(allowed (width q i) (s i.castSucc).val (s i.succ).val)

theorem card_keys {r W : Nat} (q : Fin (r+1)→Fin (W+1)) (s : Fin (r+1)→Fin 3) :
    Fintype.card (Keys q s) =
      (List.ofFn (fun i : Fin r => (List.range (width q i+1)).countP
        (fun p => ((s i.castSucc).val+p+2*(width q i-p)) % 3 == (s i.succ).val))).prod := by
  rw [List.prod_ofFn,Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_coe,card_allowed]

theorem encode (s : Nat) (a b : Fin 3) (loHeight hiHeight : ℤ)
    (hl : loHeight % 3=(a.val:ℤ)) (hr : hiHeight % 3=(b.val:ℤ))
    (bound : |hiHeight-loHeight| ≤ (s:ℤ)) (even : (hiHeight-loHeight-(s:ℤ)) % 2=0) :
    ∃ p : ↥(allowed s a.val b.val), hiHeight-loHeight=2*(p.val:ℤ)-(s:ℤ) := by
  let p := ((hiHeight-loHeight+(s:ℤ))/2).toNat
  have abs := abs_le.mp bound
  have ep : hiHeight-loHeight=2*(p:ℤ)-(s:ℤ) := by dsimp [p];omega
  have cap : p ≤ s := by omega
  have congr : (a.val+p+2*(s-p)) % 3=b.val := by
    have := a.isLt
    have := b.isLt
    omega
  exact ⟨⟨p,mem_allowed.mpr ⟨cap,congr⟩⟩,ep⟩

theorem integrate {r : Nat} {H K : Fin (r+1)→ℤ}
    (steps : ∀ i : Fin r, H i.succ-H i.castSucc=K i.succ-K i.castSucc) :
    ∀ i j, H i-H j=K i-K j := by
  have norm (i : Fin (r+1)) : H i-H 0=K i-K 0 := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih => have := steps i;omega
  intro i j
  have := norm i
  have := norm j
  omega
end PEqualNP.Outside.L_pcx_620.Count
