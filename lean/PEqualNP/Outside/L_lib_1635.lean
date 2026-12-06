import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1635

def cstep (x y : Fin 3) : Int :=
  if (x.val + 1) % 3 = y.val then 1 else -1

def upBit (x y : Fin 3) : Nat :=
  if (x.val + 1) % 3 = y.val then 1 else 0

lemma cstep_eq_one_or_neg_one (x y : Fin 3) : cstep x y = 1 ∨ cstep x y = -1 := by
  unfold cstep
  split_ifs <;> simp

lemma cstep_eq_two_upBit_sub_one (x y : Fin 3) :
    cstep x y = 2 * (upBit x y : Int) - 1 := by
  unfold cstep upBit
  split_ifs <;> omega

lemma cstep_mod (x y : Fin 3) (hxy : x ≠ y) :
    ((x.val : Int) + cstep x y) % 3 = (y.val : Int) := by
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  have hne : x ≠ y := fun h => hxy (Fin.ext h)
  unfold cstep
  split_ifs <;> omega

lemma cstep_four_cycle (a b c d : Fin 3)
    (hab : a ≠ b) (hbc : b ≠ c) (hdc : d ≠ c) (had : a ≠ d) :
    cstep a b + cstep b c = cstep a d + cstep d c := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  rcases c with ⟨c, hc⟩
  rcases d with ⟨d, hd⟩
  have hab' : a ≠ b := fun h => hab (Fin.ext h)
  have hbc' : b ≠ c := fun h => hbc (Fin.ext h)
  have hdc' : d ≠ c := fun h => hdc (Fin.ext h)
  have had' : a ≠ d := fun h => had (Fin.ext h)
  unfold cstep
  split_ifs <;> omega

def upCount {V : Type*} (h : Nat) (f : Fin (h + 1) → V → Fin 3) (v : V) : Nat :=
  ∑ i : Fin h, upBit (f i.castSucc v) (f i.succ v)

lemma upCount_le {V : Type*} (h : Nat) (f : Fin (h + 1) → V → Fin 3) (v : V) :
    upCount h f v ≤ h := by
  unfold upCount
  have hle : ∀ i : Fin h, upBit (f i.castSucc v) (f i.succ v) ≤ 1 := by
    intro i
    unfold upBit
    split_ifs <;> omega
  calc
    ∑ i : Fin h, upBit (f i.castSucc v) (f i.succ v)
      ≤ ∑ _i : Fin h, (1 : Nat) := Finset.sum_le_sum (fun i _ => hle i)
    _ = h := by simp

lemma upCount_succ {V : Type*} (h : Nat) (f : Fin (h + 2) → V → Fin 3) (v : V) :
    upCount (h + 1) f v =
      upCount h (fun i => f i.castSucc) v +
        upBit (f (Fin.last h).castSucc v) (f (Fin.last (h + 1)) v) := by
  unfold upCount
  rw [Fin.sum_univ_castSucc]
  congr 1

lemma upCount_mod {V : Type*} :
    ∀ (h : Nat) (f : Fin (h + 1) → V → Fin 3),
      (∀ i : Fin h, ∀ v, f i.castSucc v ≠ f i.succ v) →
      ∀ v, (((f 0 v).val : Int) + 2 * (upCount h f v : Int) - (h : Int)) % 3 =
        ((f (Fin.last h) v).val : Int)
  | 0, f, _, v => by
    have hv : (f 0 v).val < 3 := (f 0 v).isLt
    simp [upCount]
    omega
  | h + 1, f, hvert, v => by
    have hvert' : ∀ i : Fin h, ∀ w, (fun j : Fin (h + 1) => f j.castSucc) i.castSucc w ≠
        (fun j : Fin (h + 1) => f j.castSucc) i.succ w := by
      intro i w
      exact hvert i.castSucc w
    have ih := upCount_mod h (fun j => f j.castSucc) hvert' v
    have hstep := cstep_mod (f (Fin.last h).castSucc v) (f (Fin.last (h + 1)) v)
      (hvert (Fin.last h) v)
    have hcs := cstep_eq_two_upBit_sub_one (f (Fin.last h).castSucc v) (f (Fin.last (h + 1)) v)
    have hsum := upCount_succ h f v
    rw [Fin.castSucc_zero] at ih
    rw [hsum]
    push_cast
    omega

lemma upCount_edge_diff {V : Type*} :
    ∀ (h : Nat) (f : Fin (h + 1) → V → Fin 3) (u w : V),
      (∀ i : Fin (h + 1), f i u ≠ f i w) →
      (∀ i : Fin h, f i.castSucc u ≠ f i.succ u) →
      (∀ i : Fin h, f i.castSucc w ≠ f i.succ w) →
      2 * ((upCount h f w : Int) - (upCount h f u : Int)) =
        cstep (f (Fin.last h) u) (f (Fin.last h) w) - cstep (f 0 u) (f 0 w)
  | 0, f, u, w, _, _, _ => by
    simp [upCount]
  | h + 1, f, u, w, hhor, hvu, hvw => by
    have ih := upCount_edge_diff h (fun j => f j.castSucc) u w
      (fun i => hhor i.castSucc)
      (fun i => hvu i.castSucc)
      (fun i => hvw i.castSucc)
    have hfc := cstep_four_cycle
      (f (Fin.last h).castSucc u)
      (f (Fin.last h).castSucc w)
      (f (Fin.last (h + 1)) w)
      (f (Fin.last (h + 1)) u)
      (hhor (Fin.last h).castSucc)
      (hvw (Fin.last h))
      (hhor (Fin.last (h + 1)))
      (hvu (Fin.last h))
    have hcsu := cstep_eq_two_upBit_sub_one
      (f (Fin.last h).castSucc u) (f (Fin.last (h + 1)) u)
    have hcsw := cstep_eq_two_upBit_sub_one
      (f (Fin.last h).castSucc w) (f (Fin.last (h + 1)) w)
    have hsu := upCount_succ h f u
    have hsw := upCount_succ h f w
    rw [Fin.castSucc_zero] at ih
    rw [hsu, hsw]
    push_cast
    omega

lemma const_of_adj_eq {n m : Nat} {src dst : Fin m → Fin (n + 1)}
    (hconn : ∀ v : Fin (n + 1),
      Relation.ReflTransGen
        (fun u v => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) 0 v)
    {α : Type*} (g : Fin (n + 1) → α)
    (hedge : ∀ e, g (src e) = g (dst e)) (v : Fin (n + 1)) :
    g v = g 0 := by
  have hrel := hconn v
  induction hrel with
  | refl => rfl
  | tail _ hab ih =>
    rcases hab with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hedge e).symm.trans ih
    · exact (hedge e).trans ih

lemma mod3_const {n m : Nat} {src dst : Fin m → Fin (n + 1)}
    (hconn : ∀ v : Fin (n + 1),
      Relation.ReflTransGen
        (fun u v => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) 0 v)
    {A B : Fin (n + 1) → Fin 3}
    (hAB : ∀ e, A (src e) ≠ A (dst e) ∧ B (src e) ≠ B (dst e))
    {p : Fin (n + 1) → Nat}
    (hpedge : ∀ e, 2 * ((p (dst e) : Int) - (p (src e) : Int)) =
      cstep (B (src e)) (B (dst e)) - cstep (A (src e)) (A (dst e)))
    (v : Fin (n + 1)) :
    (((A v).val : Int) + 2 * (p v : Int) - ((B v).val : Int)) % 3 =
      (((A 0).val : Int) + 2 * (p 0 : Int) - ((B 0).val : Int)) % 3 := by
  apply const_of_adj_eq hconn
    (fun x => (((A x).val : Int) + 2 * (p x : Int) - ((B x).val : Int)) % 3)
  intro e
  have hA := cstep_mod (A (src e)) (A (dst e)) (hAB e).1
  have hB := cstep_mod (B (src e)) (B (dst e)) (hAB e).2
  have hp := hpedge e
  omega

def mkColor {V : Type*} (A : V → Fin 3) (h : Nat) (r : V → Nat)
    (i : Fin (h + 1)) (v : V) : Fin 3 :=
  ⟨((((A v).val : Int) + 2 * ((min i.val (r v) : Nat) : Int) - (i.val : Int)) % 3).toNat, by
    omega⟩

lemma mkColor_val {V : Type*} (A : V → Fin 3) (h : Nat) (r : V → Nat)
    (i : Fin (h + 1)) (v : V) :
    ((mkColor A h r i v).val : Int) =
      (((A v).val : Int) + 2 * ((min i.val (r v) : Nat) : Int) - (i.val : Int)) % 3 := by
  unfold mkColor
  simp only
  omega

lemma mkColor_valid {n m h : Nat} {src dst : Fin m → Fin (n + 1)}
    {A B : Fin (n + 1) → Fin 3}
    (hAB : ∀ e, A (src e) ≠ A (dst e) ∧ B (src e) ≠ B (dst e))
    (r : Fin (n + 1) → Nat)
    (hr_le : ∀ v, r v ≤ h)
    (hr_edge : ∀ e, 2 * ((r (dst e) : Int) - (r (src e) : Int)) =
      cstep (B (src e)) (B (dst e)) - cstep (A (src e)) (A (dst e)))
    (hr_mod : ∀ v, (((A v).val : Int) + 2 * (r v : Int) - (h : Int)) % 3 = ((B v).val : Int)) :
    mkColor A h r 0 = A ∧
    mkColor A h r (Fin.last h) = B ∧
    (∀ i e, mkColor A h r i (src e) ≠ mkColor A h r i (dst e)) ∧
    (∀ i : Fin h, ∀ v, mkColor A h r i.castSucc v ≠ mkColor A h r i.succ v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext v
    apply Fin.ext
    have hval := mkColor_val A h r 0 v
    have hlt : (A v).val < 3 := (A v).isLt
    simp only [Fin.val_zero, Nat.zero_min, Nat.cast_zero] at hval
    omega
  · funext v
    apply Fin.ext
    have hval := mkColor_val A h r (Fin.last h) v
    have hmin : min h (r v) = r v := Nat.min_eq_right (hr_le v)
    have hmv := hr_mod v
    simp only [Fin.val_last, hmin] at hval
    omega
  · intro i e heq
    have h1 := mkColor_val A h r i (src e)
    have h2 := mkColor_val A h r i (dst e)
    have heqv : ((mkColor A h r i (src e)).val : Int) = ((mkColor A h r i (dst e)).val : Int) := by
      rw [heq]
    have hA := cstep_mod (A (src e)) (A (dst e)) (hAB e).1
    have hre := hr_edge e
    rcases cstep_eq_one_or_neg_one (A (src e)) (A (dst e)) with hAs | hAs <;>
    rcases cstep_eq_one_or_neg_one (B (src e)) (B (dst e)) with hBs | hBs <;>
    omega
  · intro i v heq
    have h1 := mkColor_val A h r i.castSucc v
    have h2 := mkColor_val A h r i.succ v
    have heqv : ((mkColor A h r i.castSucc v).val : Int) = ((mkColor A h r i.succ v).val : Int) := by
      rw [heq]
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega

lemma exists_shift_of_height {A0 B0 : Fin 3} {p0 R h : Nat}
    (hh : R + 2 ≤ h ∨
      (h = R ∧ (((A0.val : Int) + 2 * (p0 : Int) - (R : Int)) % 3 = (B0.val : Int))) ∨
      (h = R + 1 ∧ ¬(((A0.val : Int) + 2 * (p0 : Int) - (R : Int)) % 3 = (B0.val : Int)))) :
    ∃ c : Nat, R + c ≤ h ∧
      (((A0.val : Int) + 2 * ((p0 + c : Nat) : Int) - (h : Int)) % 3 = (B0.val : Int)) := by
  have hB : B0.val < 3 := B0.isLt
  rcases hh with h2 | ⟨rfl, hfits⟩ | ⟨rfl, hnofits⟩
  · by_cases hc0 : (((A0.val : Int) + 2 * ((p0 + 0 : Nat) : Int) - (h : Int)) % 3 = (B0.val : Int))
    · exact ⟨0, by omega, hc0⟩
    · by_cases hc1 : (((A0.val : Int) + 2 * ((p0 + 1 : Nat) : Int) - (h : Int)) % 3 = (B0.val : Int))
      · exact ⟨1, by omega, hc1⟩
      · refine ⟨2, by omega, ?_⟩
        omega
  · refine ⟨0, by omega, ?_⟩
    simpa using hfits
  · by_cases hc0 : (((A0.val : Int) + 2 * ((p0 + 0 : Nat) : Int) - ((R + 1 : Nat) : Int)) % 3 = (B0.val : Int))
    · exact ⟨0, by omega, hc0⟩
    · refine ⟨1, by omega, ?_⟩
      omega

end PEqualNP.Outside.L_lib_1635

theorem PEqualNP.Outside.L_lib_1635 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n m : Nat) (src dst : Fin m → Fin (n+1)),
  let V := Fin (n+1)
  let adj := fun u v : V => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
  (∀ v : V, Relation.ReflTransGen adj 0 v) →
  ∀ A B : V → Fin 3,
  (∀ e, A (src e) ≠ A (dst e) ∧ B (src e) ≠ B (dst e)) →
  let step := fun (c : V → Fin 3) (e : Fin m) =>
    if ((c (src e)).val + 1) % 3 = (c (dst e)).val then (1 : Int) else -1
  let valid := fun (h : Nat) (f : Fin (h+1) → V → Fin 3) =>
    f 0 = A ∧ f (Fin.last h) = B ∧
    (∀ i e, f i (src e) ≠ f i (dst e)) ∧ (∀ i : Fin h, ∀ v, f i.castSucc v ≠ f i.succ v)
  let extend := fun h => ∃ f, valid h f
  let potential := fun (p : V → Nat) (R : Nat) =>
    (∃ u, p u = 0) ∧ (∃ v, p v = R) ∧ (∀ v, p v ≤ R) ∧
    ∀ e, 2*((p (dst e) : Int) - (p (src e) : Int)) = step B e - step A e
  ((∃ h, extend h) ↔ ∃ p R, potential p R) ∧
  (∀ p R, potential p R →
    let fits := (((A 0).val : Int) + 2*(p 0 : Int) - (R : Int)) % 3 = ((B 0).val : Int)
    ∀ h, extend h ↔ R+2 ≤ h ∨ (h=R ∧ fits) ∨ (h=R+1 ∧ ¬fits)) ∧
  ∀ h, extend h → ∃ (f : Fin (h+1) → V → Fin 3) (r : V → Nat),
    valid h f ∧ (∀ v, r v ≤ h) ∧ ∀ i v,
      ((f i v).val : Int) = (((A v).val : Int) + 2*((min i.val (r v) : Nat) : Int) - (i.val : Int)) % 3
  ) := by
  dsimp only
  intro n m src dst hconn A B hAB
  have hstep_eq : ∀ (x y : Fin 3) (inst : Decidable ((x.val + 1) % 3 = y.val)),
      (@ite Int ((x.val + 1) % 3 = y.val) inst 1 (-1)) =
        PEqualNP.Outside.L_lib_1635.cstep x y := by
    intro x y inst
    unfold PEqualNP.Outside.L_lib_1635.cstep
    split_ifs <;> rfl
  simp_rw [hstep_eq]
  have hpart2 :
      ∀ (p : Fin (n + 1) → Nat) (R : Nat),
        ((∃ u, p u = 0) ∧ (∃ v, p v = R) ∧ (∀ v, p v ≤ R) ∧
          ∀ e, 2 * ((p (dst e) : Int) - (p (src e) : Int)) =
            PEqualNP.Outside.L_lib_1635.cstep (B (src e)) (B (dst e)) -
              PEqualNP.Outside.L_lib_1635.cstep (A (src e)) (A (dst e))) →
        ∀ h,
          (∃ f : Fin (h + 1) → Fin (n + 1) → Fin 3,
            f 0 = A ∧ f (Fin.last h) = B ∧
            (∀ i e, f i (src e) ≠ f i (dst e)) ∧
            (∀ i : Fin h, ∀ v, f i.castSucc v ≠ f i.succ v)) ↔
          R + 2 ≤ h ∨
            (h = R ∧ (((A 0).val : Int) + 2 * (p 0 : Int) - (R : Int)) % 3 = ((B 0).val : Int)) ∨
            (h = R + 1 ∧ ¬((((A 0).val : Int) + 2 * (p 0 : Int) - (R : Int)) % 3 = ((B 0).val : Int))) := by
    intro p R ⟨⟨v0, hv0⟩, ⟨v1, hv1⟩, hp_le, hpedge⟩ h
    constructor
    · rintro ⟨f, hf0, hflast, hhor, hvert⟩
      let u := PEqualNP.Outside.L_lib_1635.upCount h f
      have hu_le : ∀ v, u v ≤ h := PEqualNP.Outside.L_lib_1635.upCount_le h f
      have hu_edge : ∀ e, 2 * ((u (dst e) : Int) - (u (src e) : Int)) =
          PEqualNP.Outside.L_lib_1635.cstep (B (src e)) (B (dst e)) -
            PEqualNP.Outside.L_lib_1635.cstep (A (src e)) (A (dst e)) := by
        intro e
        have hd := PEqualNP.Outside.L_lib_1635.upCount_edge_diff h f (src e) (dst e)
          (fun i => hhor i e) (fun i => hvert i (src e)) (fun i => hvert i (dst e))
        rw [hf0, hflast] at hd
        exact hd
      have hdiff : ∀ v, (u v : Int) - (p v : Int) = (u 0 : Int) - (p 0 : Int) := by
        intro v
        apply PEqualNP.Outside.L_lib_1635.const_of_adj_eq hconn
          (fun x => (u x : Int) - (p x : Int))
        intro e
        have h1 := hu_edge e
        have h2 := hpedge e
        omega
      have hv0eq := hdiff v0
      have hv1eq := hdiff v1
      have hc_le : R + u v0 ≤ h := by
        have h1 := hu_le v1
        omega
      have hu0 : (u 0 : Int) = (p 0 : Int) + (u v0 : Int) := by omega
      have hmod0 := PEqualNP.Outside.L_lib_1635.upCount_mod h f hvert 0
      rw [hf0, hflast] at hmod0
      change (((A 0).val : Int) + 2 * (u 0 : Int) - (h : Int)) % 3 = ((B 0).val : Int) at hmod0
      rw [hu0] at hmod0
      by_cases h2 : R + 2 ≤ h
      · exact Or.inl h2
      · by_cases h0 : h = R
        · right
          left
          refine ⟨h0, ?_⟩
          omega
        · right
          right
          refine ⟨by omega, ?_⟩
          omega
    · intro hh
      rcases PEqualNP.Outside.L_lib_1635.exists_shift_of_height hh with ⟨c, hc_le, hc_mod⟩
      refine ⟨PEqualNP.Outside.L_lib_1635.mkColor A h (fun v => p v + c), ?_⟩
      apply PEqualNP.Outside.L_lib_1635.mkColor_valid hAB
      · intro v
        have hv := hp_le v
        omega
      · intro e
        have hpe := hpedge e
        push_cast
        omega
      · intro v
        have hmc := PEqualNP.Outside.L_lib_1635.mod3_const hconn hAB hpedge v
        have hBv : (B v).val < 3 := (B v).isLt
        have hB0 : (B 0).val < 3 := (B 0).isLt
        push_cast at hc_mod ⊢
        omega
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨h, f, hf0, hflast, hhor, hvert⟩
      let u := PEqualNP.Outside.L_lib_1635.upCount h f
      have hu_edge : ∀ e, 2 * ((u (dst e) : Int) - (u (src e) : Int)) =
          PEqualNP.Outside.L_lib_1635.cstep (B (src e)) (B (dst e)) -
            PEqualNP.Outside.L_lib_1635.cstep (A (src e)) (A (dst e)) := by
        intro e
        have hd := PEqualNP.Outside.L_lib_1635.upCount_edge_diff h f (src e) (dst e)
          (fun i => hhor i e) (fun i => hvert i (src e)) (fun i => hvert i (dst e))
        rw [hf0, hflast] at hd
        exact hd
      rcases Finset.exists_min_image Finset.univ u Finset.univ_nonempty with ⟨vmin, _, hvmin⟩
      rcases Finset.exists_max_image Finset.univ u Finset.univ_nonempty with ⟨vmax, _, hvmax⟩
      refine ⟨fun v => u v - u vmin, u vmax - u vmin, ?_, ?_, ?_, ?_⟩
      · exact ⟨vmin, by dsimp only; omega⟩
      · exact ⟨vmax, rfl⟩
      · intro v
        dsimp only
        have h1 := hvmin v (Finset.mem_univ v)
        have h2 := hvmax v (Finset.mem_univ v)
        omega
      · intro e
        dsimp only
        have h1 := hvmin (src e) (Finset.mem_univ (src e))
        have h2 := hvmin (dst e) (Finset.mem_univ (dst e))
        have he := hu_edge e
        omega
    · rintro ⟨p, R, hp⟩
      exact ⟨R + 2, (hpart2 p R hp (R + 2)).2 (Or.inl (Nat.le_refl _))⟩
  · exact hpart2
  · intro h ⟨f0, hf0, hflast, hhor, hvert⟩
    let r := PEqualNP.Outside.L_lib_1635.upCount h f0
    refine ⟨PEqualNP.Outside.L_lib_1635.mkColor A h r, r, ?_, ?_, ?_⟩
    · apply PEqualNP.Outside.L_lib_1635.mkColor_valid hAB
      · exact PEqualNP.Outside.L_lib_1635.upCount_le h f0
      · intro e
        have hd := PEqualNP.Outside.L_lib_1635.upCount_edge_diff h f0 (src e) (dst e)
          (fun i => hhor i e) (fun i => hvert i (src e)) (fun i => hvert i (dst e))
        rw [hf0, hflast] at hd
        exact hd
      · intro v
        have hmv := PEqualNP.Outside.L_lib_1635.upCount_mod h f0 hvert v
        rw [hf0, hflast] at hmv
        exact hmv
    · exact PEqualNP.Outside.L_lib_1635.upCount_le h f0
    · intro i v
      exact PEqualNP.Outside.L_lib_1635.mkColor_val A h r i v
