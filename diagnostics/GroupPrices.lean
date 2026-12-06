import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_26063_aux
structure Network (I V : Type) where
  size : I → Nat
  var : (i : I) → Fin (size i) → V
  neg : (i : I) → Fin (size i) → Bool

abbrev Port {I V} (B : Network I V) := (i : I) × Fin (B.size i)

def NAE {P : Type} (b : P → Bool) := ∃ p q, b p ≠ b q

def works {I V} (B : Network I V) (A : V → Bool) (i : I) :=
  NAE (fun p => xor (A (B.var i p)) (B.neg i p))

def Bad {I V : Type} (sat : (V → Bool) → I → Prop) :=
  ¬ ∃ A, ∀ i, sat A i

def Minimal {I V : Type} (sat : (V → Bool) → I → Prop) :=
  ∀ i, ∃ A, ∀ j, j≠i → sat A j


abbrev PosN (Cl : List (List Nat)) (c : Nat) := Fin ((Cl.getD c []).length)
def raw (Cl : List (List Nat)) (c p : Nat) := ((Cl.getD c []).getD p 0)
def phys (Cl : List (List Nat)) (A : Nat → Bool) (c : Nat) : Prop :=
  ∃ p < (Cl.getD c []).length, ∃ q < (Cl.getD c []).length,
    (A (raw Cl c p / 2) != (raw Cl c p % 2 == 1)) ≠
    (A (raw Cl c q / 2) != (raw Cl c q % 2 == 1))

noncomputable def code {V : Type} [Fintype V] (v : V) (s : Bool) :=
  2 * ((Fintype.equivFin V) v).val + s.toNat

noncomputable def emit {I V : Type} [Fintype I] [Fintype V] (B : Network I V) : List (List Nat) :=
  List.ofFn fun i : Fin (Fintype.card I) =>
    let c := (Fintype.equivFin I).symm i
    List.ofFn fun p : Fin (B.size c) => code (B.var c p) (B.neg c p)

theorem emit_len {I V : Type} [Fintype I] [Fintype V] (B : Network I V) :
    (emit B).length=Fintype.card I := by simp [emit]

theorem emit_row {I V : Type} [Fintype I] [Fintype V] (B : Network I V) (c : I) :
    (emit B).getD ((Fintype.equivFin I) c).val [] =
       List.ofFn fun p : Fin (B.size c) => code (B.var c p) (B.neg c p) := by
  rw [List.getD_eq_getElem _ _ (by simpa [emit_len] using ((Fintype.equivFin I) c).isLt)]
  simp [emit]

theorem emit_at {I V : Type} [Fintype I] [Fintype V] (B : Network I V) (c : I)
    (p : Fin (B.size c)) : raw (emit B) ((Fintype.equivFin I) c).val p.val =
      code (B.var c p) (B.neg c p) := by
  rw [raw,emit_row,List.getD_eq_getElem _ _ (by simpa using p.isLt)]
  simp

theorem code_parts {V : Type} [Fintype V] (v : V) (s : Bool) :
    code v s / 2=((Fintype.equivFin V) v).val ∧ (code v s % 2 == 1)=s := by
  cases s <;> simp [code,Bool.toNat] <;> omega

theorem bne_xor (a b : Bool) : (a != b)=xor a b := by cases a <;> cases b <;> rfl

theorem phys_iff {I V : Type} [Fintype I] [Fintype V] (B : Network I V) (c : I)
    (A : Nat → Bool) : phys (emit B) A ((Fintype.equivFin I) c).val ↔
    works B (fun v => A ((Fintype.equivFin V) v).val) c := by
  have len : ((emit B).getD ((Fintype.equivFin I) c).val []).length=B.size c := by simp [emit_row]
  have val (p : Fin (B.size c)) :
      (A (raw (emit B) ((Fintype.equivFin I) c).val p.val/2) !=
          (raw (emit B) ((Fintype.equivFin I) c).val p.val%2 == 1)) =
          xor (A ((Fintype.equivFin V) (B.var c p)).val) (B.neg c p) := by
    rw [emit_at, (code_parts _ _).1,(code_parts _ _).2,bne_xor]
  constructor
  · rintro ⟨p,hp,q,hq,ne⟩
    rw [len] at hp hq
    exact ⟨⟨p,hp⟩,⟨q,hq⟩,by simpa only [←val] using ne⟩
  · rintro ⟨p,q,ne⟩
    exact ⟨p.val,len.symm ▸ p.isLt,q.val,len.symm ▸ q.isLt,by simpa only [val] using ne⟩

def Square (Cl : List (List Nat)) : Prop :=
  (∀ c, c < Cl.length → ∀ p, p < (Cl.getD c []).length → raw Cl c p / 2 < Cl.length) ∧
  (∀ v, v < Cl.length → ∃ c < Cl.length, ∃ p < (Cl.getD c []).length, raw Cl c p / 2=v)

def img (f : Nat → Nat) (l : Nat) := 2*(f (l/2)/2)+(f (l/2)%2+l%2)%2

def On (Cp Cl : List (List Nat)) (f : Nat → Nat) : Prop :=
  ∀ c, c<Cp.length → ∃ d < Cl.length, (Cp.getD c []).map (img f) = Cl.getD d []

def normalNet (Cp : List (List Nat)) (hs : Square Cp) (f : Nat → Nat) :
    Network (Fin Cp.length) (Fin Cp.length) where
  size := fun r => (Cp.getD r.val []).length
  var := fun r p => ⟨raw Cp r.val p.val / 2,hs.1 r.val r.isLt p.val p.isLt⟩
  neg := fun r p => xor (raw Cp r.val p.val % 2 == 1) (f (raw Cp r.val p.val / 2) % 2 == 1)

theorem normal_occ (Cp : List (List Nat)) (hs : Square Cp) (f : Nat → Nat) :
    ∀ v, ∃ r p,(normalNet Cp hs f).var r p=v := by
  intro v
  obtain ⟨c,hc,p,hp,eq⟩ := hs.2 v.val v.isLt
  exact ⟨⟨c,hc⟩,⟨p,hp⟩,Fin.ext eq⟩

theorem normal_iff (Cp : List (List Nat)) (hs : Square Cp) (f : Nat → Nat)
    (a : Nat → Bool) (r : Fin Cp.length) : phys Cp a r.val ↔
    works (normalNet Cp hs f) (fun w => xor (a w.val) (f w.val%2==1)) r := by
  have cancel (x y z : Bool) : xor (xor x z) (xor y z) = (x != y) := by
    cases x <;> cases y <;> cases z <;> rfl
  constructor
  · rintro ⟨p,hp,q,hq,ne⟩
    exact ⟨⟨p,hp⟩,⟨q,hq⟩,by simpa [normalNet,cancel] using ne⟩
  · rintro ⟨p,q,ne⟩
    exact ⟨p.val,p.isLt,q.val,q.isLt,by simpa [normalNet,cancel] using ne⟩

theorem normal_bad (Cp : List (List Nat)) (hs : Square Cp) (f : Nat → Nat)
    (bad : ¬∃ A,∀ c<Cp.length,phys Cp A c) : Bad (works (normalNet Cp hs f)) := by
  classical
  rintro ⟨A,good⟩
  let a (w : Nat) := if h : w<Cp.length then xor (A ⟨w,h⟩) (f w%2==1) else false
  have eq : (fun w : Fin Cp.length => xor (a w.val) (f w.val%2==1))=A := by
    funext w
    simp only [a,dif_pos w.isLt]
    cases A w <;> cases (f w.val%2==1) <;> rfl
  apply bad
  exact ⟨a,fun c hc => (normal_iff Cp hs f a ⟨c,hc⟩).mpr (eq.symm ▸ good ⟨c,hc⟩)⟩

theorem normal_min (Cp : List (List Nat)) (hs : Square Cp) (f : Nat → Nat)
    (mini : ∀ c<Cp.length,∃ A,∀ d<Cp.length,d≠c → phys Cp A d) :
    Minimal (works (normalNet Cp hs f)) := by
  intro c
  obtain ⟨A,ha⟩ := mini c.val c.isLt
  exact ⟨_,fun d hd => (normal_iff Cp hs f A d).mp (ha d.val d.isLt (fun e => hd (Fin.ext e)))⟩

namespace Expansion
def Good (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p, p < len c ∧ ∃ q, q < len c ∧
    (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))

def sgn (l : ℕ) : ℚ := if l % 2 = 1 then -1 else 1

def mix (w : ℕ → ℚ) (A : ℕ → Bool) (v : ℕ) : Bool :=
  if w v = 0 then A v else decide (0 < w v)

def row (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (w : ℕ → ℚ) (c : ℕ) : ℚ :=
  ∑ p ∈ Finset.range (len c), sgn (lit c p) * w (lit c p / 2)

theorem bit_pos {w : ℕ → ℚ} (A : ℕ → Bool) {l : ℕ} (h : 0 < sgn l * w (l / 2)) :
    (mix w A (l / 2) != (l % 2 == 1)) = true := by
  by_cases e : l % 2 = 1
  · simp [sgn, e] at h
    simp [mix, e, ne_of_lt h, not_lt_of_gt h]
  · simp [sgn, e] at h
    simp [mix, e, ne_of_gt h, h]

theorem bit_neg {w : ℕ → ℚ} (A : ℕ → Bool) {l : ℕ} (h : sgn l * w (l / 2) < 0) :
    (mix w A (l / 2) != (l % 2 == 1)) = false := by
  by_cases e : l % 2 = 1
  · simp [sgn, e] at h
    simp [mix, e, ne_of_gt h, h]
  · simp [sgn, e] at h
    simp [mix, e, ne_of_lt h, not_lt_of_gt h]

theorem touched {len lit w c} (A : ℕ → Bool) (h : row len lit w c = 0)
    (hit : ∃ p, p < len c ∧ w (lit c p / 2) ≠ 0) : Good len lit (mix w A) c := by
  let f := fun p => sgn (lit c p) * w (lit c p / 2)
  change ∑ p ∈ Finset.range (len c), f p = 0 at h
  obtain ⟨i, hi, hn⟩ := hit
  have hne : f i ≠ 0 := mul_ne_zero (by simp [sgn]; split <;> norm_num) hn
  have hp : ∃ p ∈ Finset.range (len c), 0 < f p := by
    by_contra! hh
    exact hne ((Finset.sum_eq_zero_iff_of_nonpos hh).mp h i (Finset.mem_range.mpr hi))
  have hq : ∃ q ∈ Finset.range (len c), f q < 0 := by
    by_contra! hh
    exact hne ((Finset.sum_eq_zero_iff_of_nonneg hh).mp h i (Finset.mem_range.mpr hi))
  obtain ⟨p, pl, pp⟩ := hp
  obtain ⟨q, ql, qq⟩ := hq
  exact ⟨p, Finset.mem_range.mp pl, q, Finset.mem_range.mp ql, by
    rw [bit_pos A pp, bit_neg A qq]; decide⟩

theorem transfer {len lit A B c} (h : Good len lit A c)
    (e : ∀ p, p < len c → B (lit c p / 2) = A (lit c p / 2)) : Good len lit B c := by
  obtain ⟨p, hp, q, hq, hn⟩ := h
  exact ⟨p, hp, q, hq, by rw [e p hp, e q hq]; exact hn⟩

theorem combine {len lit w A c} (h : row len lit w c = 0)
    (g : Good len lit A c) : Good len lit (mix w A) c := by
  by_cases hit : ∃ p, p < len c ∧ w (lit c p / 2) ≠ 0
  · exact touched A h hit
  · push Not at hit
    exact transfer g fun p hp => by simp [mix, hit p hp]

def coord (X : Finset ℕ) (v : ℕ) : (X → ℚ) →ₗ[ℚ] ℚ :=
  if h : v ∈ X then LinearMap.proj (R := ℚ) ⟨v, h⟩ else 0

noncomputable def mat (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (X Y : Finset ℕ) :
    (X → ℚ) →ₗ[ℚ] (Y → ℚ) :=
  LinearMap.pi fun c => ∑ p ∈ Finset.range (len c), sgn (lit c p) • coord X (lit c p / 2)

theorem mat_apply {len lit} {X Y : Finset ℕ} (x : X → ℚ) (c : Y) :
    mat len lit X Y x c = row len lit (fun v => coord X v x) c := by
  simp [mat, row, LinearMap.sum_apply]

theorem row_add {len lit} (u w : ℕ → ℚ) (c : ℕ) :
    row len lit (fun v => u v + w v) c = row len lit u c + row len lit w c := by
  simp [row, mul_add, Finset.sum_add_distrib]

theorem bound (m n : ℕ) (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (S V : Finset ℕ)
    (cov : ∀ v, v < n → ∃ c, c < m ∧ ∃ p, p < len c ∧ lit c p / 2 = v)
    (bad : ¬ ∃ A, ∀ c, c < m → Good len lit A c)
    (minimal : ∀ c, c < m → ∃ A, ∀ d, d < m → d ≠ c → Good len lit A d)
    (sub : S ⊆ Finset.range m) (non : S.Nonempty) (proper : S ≠ Finset.range m)
    (mem : ∀ c ∈ S, ∀ p, p < len c → lit c p / 2 ∈ V) :
    S.card + n < V.card + m := by
  classical
  let X := Finset.range n \ V
  let Y := Finset.range m \ S
  let F := mat len lit X Y
  have outside (c) (hc : c ∈ S) (p) (hp : p < len c) : lit c p / 2 ∉ X :=
    fun h => (Finset.mem_sdiff.mp h).2 (mem c hc p hp)
  have ker (x : X → ℚ) (hx : F x = 0) : x = 0 := by
    funext v
    change x v = 0
    by_contra hv
    let w := fun i => coord X i x
    have zero (d) (hd : d < m) : row len lit w d = 0 := by
      by_cases ds : d ∈ S
      · apply Finset.sum_eq_zero
        intro p hp
        simp [w, coord, outside d ds p (Finset.mem_range.mp hp)]
      · let j : Y := ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hd, ds⟩⟩
        exact (mat_apply x j).symm.trans (congrFun hx j)
    obtain ⟨c, hc, p, hp, he⟩ := cov v (Finset.mem_range.mp (Finset.mem_sdiff.mp v.property).1)
    obtain ⟨A, ha⟩ := minimal c hc
    apply bad
    refine ⟨mix w A, fun d hd => ?_⟩
    by_cases e : d = c
    · subst d
      apply touched A (zero c hc)
      exact ⟨p, hp, by simpa [he, w, coord, v.property, LinearMap.proj_apply] using hv⟩
    · exact combine (zero d hd) (ha d hd e)
  have inj : Function.Injective F := by
    intro x y h
    exact sub_eq_zero.mp (ker (x - y) (by rw [map_sub, h, sub_self]))
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_pi, Fintype.card_coe] at dim
  by_contra! fail
  have xn := Finset.card_le_card_sdiff_add_card (s := Finset.range n) (t := V)
  have ym := Finset.card_sdiff_add_card_eq_card sub
  change X.card + V.card ≥ (Finset.range n).card at xn
  change Y.card + S.card = (Finset.range m).card at ym
  rw [Finset.card_range] at xn ym
  have eq : X.card = Y.card := by omega
  have onto : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simpa only [Module.finrank_pi, Fintype.card_coe] using eq)).mp inj
  obtain ⟨c, hc⟩ := (Finset.sdiff_nonempty.mpr (fun h => proper (Finset.Subset.antisymm sub h)) :
    Y.Nonempty)
  obtain ⟨A, ha⟩ := minimal c (Finset.mem_range.mp (Finset.mem_sdiff.mp hc).1)
  let b := fun v => if A v then (1 : ℚ) else -1
  obtain ⟨x, hx⟩ := onto (fun j => -row len lit b j)
  let w := fun v => coord X v x + b v
  obtain ⟨s, hs⟩ := non
  obtain ⟨B, hb⟩ := minimal s (Finset.mem_range.mp (sub hs))
  apply bad
  refine ⟨mix w B, fun d hd => ?_⟩
  by_cases ds : d ∈ S
  · apply transfer (ha d hd (fun h => (Finset.mem_sdiff.mp hc).2 (h ▸ ds)))
    intro p hp
    cases e : A (lit d p / 2) <;> simp [mix, w, coord, outside d ds p hp, b, e]
  · apply combine _ (hb d hd (fun h => ds (h ▸ hs)))
    let j : Y := ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hd, ds⟩⟩
    have he := (mat_apply x j).symm.trans (congrFun hx j)
    exact (row_add (fun v => coord X v x) b d).trans (by rw [show row len lit (fun v => coord X v x) d = -row len lit b d from he, neg_add_cancel])

end Expansion

def partCard {A Z : Type} [Fintype A] [DecidableEq Z] (f : A → Z) (z : Z) :=
  Fintype.card {a // f a=z}

theorem groupSum {A I V : Type} [Fintype A] [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (f : A → I ⊕ V) : Fintype.card A = (∑ i, partCard f (.inl i)) + ∑ v,partCard f (.inr v) := by
  classical
  let split : (Σ z, {x : A // f x=z}) ≃ A :=
    { toFun := fun s => s.2.val
      invFun := fun x => ⟨f x,⟨x,rfl⟩⟩
      left_inv := by rintro ⟨z,⟨x,rfl⟩⟩;rfl
      right_inv := fun _ => rfl }
  simpa [Fintype.card_sigma,Fintype.sum_sum_type,partCard] using (Fintype.card_congr split).symm

theorem physicalPrice {Z : Type} [DecidableEq Z] (Cp : List (List Nat))
    (hs : Square Cp) (f : Nat → Nat)
    (bad : ¬∃ A,∀ c<Cp.length,phys Cp A c)
    (mini : ∀ c<Cp.length,∃ A,∀ d<Cp.length,d≠c → phys Cp A d)
    (gr gw : Fin Cp.length → Z) (z : Z)
    (here : ∃ r,gr r=z) (other : ∃ r,gr r≠z)
    (owned : ∀ r p,gw ((normalNet Cp hs f).var r p)=z → gr r=z) :
    partCard gw z + 1 ≤ partCard gr z := by
  classical
  let m := Cp.length
  let R := Finset.univ.filter (fun r : Fin m => gr r=z)
  let W := Finset.univ.filter (fun w : Fin m => gw w=z)
  let rs := (Finset.univ \ R).map Fin.valEmbedding
  let ws := (Finset.univ \ W).map Fin.valEmbedding
  have sub : rs ⊆ Finset.range m := by
    intro x hx;obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx;exact Finset.mem_range.mpr u.isLt
  obtain ⟨rh,hrh⟩ := here
  obtain ⟨ro,hro⟩ := other
  have memR : (rh : Fin m)∈R := by simp [R,hrh]
  have nmemR : (ro : Fin m)∉R := by simp [R,hro]
  have emem (x : Fin m) : x.val∈rs ↔ x∉R := by simp [rs]
  have mem : rs.Nonempty := ⟨ro.val,(emem ro).mpr nmemR⟩
  have prop : rs≠Finset.range m := by
    intro e
    have := (emem rh).mp (e ▸ Finset.mem_range.mpr rh.isLt)
    exact this memR
  have ins (d : Nat) (hd : d∈rs) (p : Nat) (hp : p<(Cp.getD d []).length) :
      raw Cp d p/2∈ws := by
    let r : Fin m := ⟨d,Finset.mem_range.mp (sub hd)⟩
    let w : Fin m := (normalNet Cp hs f).var r ⟨p,hp⟩
    have out : w∉W := by
      intro hw
      apply (emem r).mp hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,owned r ⟨p,hp⟩ (Finset.mem_filter.mp hw).2⟩
    exact Finset.mem_map.mpr ⟨w,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,out⟩,rfl⟩
  have bound := PEqualNP.Outside.L_lib_26063_aux.Expansion.bound m m
    (fun c => (Cp.getD c []).length) (raw Cp) rs ws hs.2 bad mini sub mem prop ins
  have ar := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
  have aw := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
  simp only [Finset.card_map,rs,ws,Finset.card_univ,Fintype.card_fin] at bound ar aw
  have rcard : partCard gr z=R.card := by simp [partCard,R,Fintype.card_subtype]
  have wcard : partCard gw z=W.card := by simp [partCard,W,Fintype.card_subtype]
  omega


end PEqualNP.Outside.L_lib_26063_aux
