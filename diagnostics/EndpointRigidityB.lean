import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_238.Endpoint
open Polynomial
variable {K : Type*} [Field K]
abbrev P := Polynomial K

def On (S : Finset ℕ) (p : P (K:=K)) : Prop :=
  ∀ n, n ∉ S → p.coeff n = 0

theorem on_subset {S T : Finset ℕ} {p : P (K:=K)} (h : On S p) (e : S⊆T) : On T p :=
  fun n hn => h n (fun hs => hn (e hs))

theorem nd_on {S : Finset ℕ} {p : P (K:=K)} (h : On S p) (pn : p≠0) : p.natDegree ∈ S := by
  by_contra e
  exact (leadingCoeff_ne_zero.mpr pn) (h _ e)

theorem sub_scaled {S : Finset ℕ} {p q : P (K:=K)} (a : K) (hp : On S p) (hq : On S q) :
    On S (p-C a*q) := by
  intro n hn
  simp [coeff_sub,coeff_C_mul,hp n hn,hq n hn]

theorem square_rigid {H L D : P (K:=K)} {T B S : Finset ℕ}
    (ht : T ⊆ B) (bs : B ⊆ S) (hH : On T H) (hL : On B L) (hD : On S D)
    (hn : H ≠ 0) (eq : H*D = L^2)
    (test : ∀ h ∈ T, ∀ l ∈ B, ∀ d ∈ S, h ≠ l → h+d≠2*l) :
    ∃ c : K, L=C c*H := by
  classical
  let c : K := L.coeff H.natDegree / H.leadingCoeff
  let V := L-C c*H
  by_cases vz : V=0
  · exact ⟨c,sub_eq_zero.mp vz⟩
  have hc : H.coeff H.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have van : V.coeff H.natDegree=0 := by
    change (L-C c*H).coeff _=0
    rw [coeff_sub, coeff_C_mul]
    change L.coeff H.natDegree - (L.coeff H.natDegree / H.coeff H.natDegree) * H.coeff H.natDegree = 0
    rw [div_mul_cancel₀ _ hc,sub_self]
  have dv : H.natDegree ≠ V.natDegree := by
    intro e
    have ne : V.coeff V.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr vz
    exact ne (e ▸ van)
  let E := D-C (2*c)*L+C (c^2)*H
  have he : H*E=V^2 := by
    dsimp [E,V]
    simp only [map_mul,map_pow,map_ofNat]
    linear_combination eq
  have en : E≠0 := by
    intro z; rw [z,mul_zero] at he; exact pow_ne_zero 2 vz he.symm
  have vs := sub_scaled c hL (on_subset hH ht)
  have es : On S E := by
    intro n e
    simp only [E,coeff_add,coeff_sub,coeff_C_mul,hD n e,(on_subset hL bs) n e,
      (on_subset hH (ht.trans bs)) n e,mul_zero,sub_zero,add_zero]
  have deg := congrArg natDegree he
  rw [natDegree_mul hn en,natDegree_pow] at deg
  exact False.elim (test _ (nd_on hH hn) _ (nd_on vs vz) _ (nd_on es en) dv (by omega))

theorem cube_rigid {H Z D : P (K:=K)} {A B Cc S : Finset ℕ}
    (asub : A⊆S) (bsub : B⊆S) (csub : Cc⊆S)
    (hH : On A H) (hZ : On B Z) (hD : On Cc D) (hn : H≠0) (zn : Z≠0)
    (three : (3:K)≠0) (eq : H^2*D=Z^3)
    (first : ∀ h∈A, ∀ z∈B, ∀ d∈Cc, h≠z → 2*h+d≠3*z)
    (second : ∀ h∈A, h∈B → ∀ l∈A∪B, ∀ d∈S, l<h → h+d≠2*l) :
    ∃ c : K, Z=C c*H := by
  classical
  have dn : D≠0 := by
    intro e; rw [e,mul_zero] at eq; exact pow_ne_zero 3 zn eq.symm
  have deg := congrArg natDegree eq
  rw [natDegree_mul (pow_ne_zero _ hn) dn,natDegree_pow,natDegree_pow] at deg
  have zd : H.natDegree=Z.natDegree := by
    by_contra e
    exact first _ (nd_on hH hn) _ (nd_on hZ zn) _ (nd_on hD dn) e (by omega)
  let c : K := Z.leadingCoeff / H.leadingCoeff
  let V := Z-C c*H
  by_cases vz : V=0
  · exact ⟨c,sub_eq_zero.mp vz⟩
  have cn : c≠0 := div_ne_zero (leadingCoeff_ne_zero.mpr zn) (leadingCoeff_ne_zero.mpr hn)
  have Cne (u : K) (h : u≠0) : (C u : K[X])≠0 := by
    intro z; apply h; simpa using congrArg (fun f : K[X] => f.coeff 0) z
  have chdeg : (C c*H).natDegree=H.natDegree := by
    rw [natDegree_mul (Cne c cn) hn,natDegree_C,zero_add]
  have drop : V.natDegree < H.natDegree := by
    have le := natDegree_sub_le Z (C c*H)
    rw [chdeg,←zd,max_self] at le
    apply lt_of_le_of_ne le
    intro same
    have van : V.coeff H.natDegree=0 := by
      change (Z-C c*H).coeff _=0
      rw [coeff_sub,coeff_C_mul,zd]
      change Z.leadingCoeff - (Z.leadingCoeff / H.leadingCoeff) * H.coeff Z.natDegree = 0
      rw [←zd]
      change Z.leadingCoeff - (Z.leadingCoeff / H.leadingCoeff) * H.leadingCoeff = 0
      rw [div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hn),sub_self]
    have ne : V.coeff V.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr vz
    apply ne
    change V.natDegree=H.natDegree at same
    rwa [same]
  let E := D-C (c^3)*H-C (3*c^2)*V
  let J := C (3*c)*H+V
  have he : H^2*E=V^2*J := by
    dsimp [E,V,J]
    simp only [map_mul,map_pow,map_ofNat]
    linear_combination eq
  have nc : 3*c≠0 := mul_ne_zero three cn
  have jdeg1 : (C (3*c)*H).natDegree=H.natDegree := by
    rw [natDegree_mul (Cne (3*c) nc) hn,natDegree_C,zero_add]
  have jd : J.natDegree=H.natDegree := by
    unfold J
    rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [jdeg1])]
    exact jdeg1
  have jn : J≠0 := by
    intro w
    rw [w,natDegree_zero] at jd
    omega
  have en : E≠0 := by
    intro z; rw [z,mul_zero] at he;exact (mul_ne_zero (pow_ne_zero 2 vz) jn) he.symm
  have von : On (A∪B) V :=
    sub_scaled c (on_subset hZ Finset.subset_union_right) (on_subset hH Finset.subset_union_left)
  have eon : On S E :=
    sub_scaled _ (sub_scaled _ (on_subset hD csub) (on_subset hH asub))
      (on_subset von (Finset.union_subset asub bsub))
  have dd := congrArg natDegree he
  rw [natDegree_mul (pow_ne_zero _ hn) en,natDegree_mul (pow_ne_zero _ vz) jn,
      natDegree_pow,natDegree_pow,jd] at dd
  exact False.elim (second _ (nd_on hH hn) (zd.symm ▸ nd_on hZ zn) _
      (nd_on von vz) _ (nd_on eon en) drop (by omega))

end PEqualNP.Outside.L_gct_238.Endpoint
