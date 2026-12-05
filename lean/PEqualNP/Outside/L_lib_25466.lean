import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25466

def Tr (E : ℕ → ℕ → Prop) (s : ℕ → ℕ → ℤ) (u v l : ℕ) (d : ℤ) : Prop :=
  ∃ w : ℕ → ℕ, w 0 = u ∧ w l = v ∧ (∀ i < l, E (w i) (w (i+1))) ∧
    ∑ i ∈ Finset.range l, s (w i) (w (i+1)) = d

theorem idle {E s} (u : ℕ) : Tr E s u u 0 0 :=
  ⟨fun _ => u,rfl,rfl,by simp,by simp⟩

theorem snoc {E s u v l d y} (p : Tr E s u v l d) (e : E v y) :
    Tr E s u y (l+1) (d+s v y) := by
  obtain ⟨w,h0,hl,hw,hs⟩ := p
  let z := fun i => if i ≤ l then w i else y
  have hz (i : ℕ) (h : i ≤ l) : z i = w i := if_pos h
  have hz' : z (l+1) = y := if_neg (by omega)
  refine ⟨z,(hz 0 (by omega)).trans h0,hz',?_,?_⟩
  · intro i hi
    by_cases h : i < l
    · rw [hz _ (by omega),hz _ (by omega)]; exact hw i h
    · have : i = l := by omega
      subst i; rwa [hz _ (by omega),hl,hz']
  · rw [Finset.sum_range_succ,hz _ (by omega),hl,hz',← hs]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.1 hi
    rw [hz _ (by omega),hz _ (by omega)]

theorem join {E s u v l d y k f} (p : Tr E s u v l d) (q : Tr E s v y k f) :
    Tr E s u y (l+k) (d+f) := by
  obtain ⟨w,h0,hk,hw,hs⟩ := q
  subst y; subst f
  induction k with
  | zero => simpa [h0] using p
  | succ k ih =>
    rw [Finset.sum_range_succ]
    simp only [← Int.add_assoc]
    exact snoc (ih (fun i hi => hw i (by omega))) (hw k (by omega))

theorem rev {E s u v l d} (he : ∀ x y, E x y → E y x)
    (hs : ∀ x y, s y x = -s x y) (p : Tr E s u v l d) : Tr E s v u l (-d) := by
  obtain ⟨w,h0,hl,hw,hd⟩ := p
  subst v; subst u; subst d
  induction l with
  | zero => simpa using (idle (E := E) (s := s) (w 0))
  | succ k ih =>
    have a := snoc (idle (E := E) (s := s) (w (k+1))) (he _ _ (hw k (by omega)))
    have b := join a (ih (fun i hi => hw i (by omega)))
    simpa [Finset.sum_range_succ,hs (w k) (w (k+1)),add_comm,neg_add_rev] using b

def delta (x y : Fin 3) : ℤ :=
  if x = y then 0 else if (y.val : ℤ) % 3 = (x.val + 1 : ℤ) % 3 then 1 else -1

theorem delta_sym (x y : Fin 3) : delta y x = -delta x y := by
  fin_cases x <;> fin_cases y <;> decide

theorem delta_ok (x y : Fin 3) (h : x ≠ y) :
    ((x.val : ℤ) + delta x y) % 3 = y.val ∧ (delta x y = 1 ∨ delta x y = -1) := by
  revert h
  fin_cases x <;> fin_cases y <;> decide

theorem quad (c : Fin 4 → Fin 3) (h : ∀ j, c j ≠ c (j+1)) :
    ∑ j, delta (c j) (c (j+1)) = 0 := by
  have main : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → c ≠ d → d ≠ a →
      delta a b + delta b c + delta c d + delta d a = 0 := by decide
  simpa [Fin.sum_univ_four,add_assoc] using main (c 0) (c 1) (c 2) (c 3) (h 0) (h 1) (h 2) (h 3)

def bit (s : Bool) : ℤ := if s then 1 else 0

theorem bit_step {s t : Bool} (h : s ≠ t) : (bit s + 1) % 2 = bit t := by
  revert h; cases s <;> cases t <;> decide

theorem integrate {E : ℕ → ℕ → Prop} {s : ℕ → ℕ → ℤ}
    (sym : ∀ x y, E x y → E y x) (anti : ∀ x y, s y x = -s x y)
    (closed : ∀ u l d, Tr E s u u l d → d = 0)
    (base : ℕ → ℤ) :
    ∃ H : ℕ → ℤ, (∀ x y, E x y → H y = H x + s x y) ∧
      ∀ v, ∃ r l d, Tr E s r v l d ∧ H v = base r + d := by
  classical
  let reach := fun u v => ∃ l d, Tr E s u v l d
  have self (v) : reach v v := ⟨0,0,idle v⟩
  let root := fun v => Nat.find (show ∃ r, reach r v from ⟨v,self v⟩)
  have hr (v) : reach (root v) v := Nat.find_spec (show ∃ r, reach r v from ⟨v,self v⟩)
  choose l d hd using hr
  refine ⟨fun v => base (root v) + d v,?_,fun v => ⟨_,_,_,hd v,rfl⟩⟩
  intro x y e
  have rr (a b : ℕ) (ee : E a b) : root b ≤ root a :=
    Nat.find_min' _ ⟨_,_,snoc (hd a) ee⟩
  have eq := le_antisymm (rr x y e) (rr y x (sym _ _ e))
  have py := hd y
  rw [eq] at py
  have loop := join (snoc (hd x) e) (rev sym anti py)
  have := closed _ _ _ loop
  dsimp only; rw [eq]; omega

theorem trace_ind {E s u v l d} {F : ℕ → ℕ → ℤ → Prop} (p : Tr E s u v l d)
    (start : F u 0 0) (step : ∀ x y k z, F x k z → E x y → F y (k+1) (z+s x y)) :
    F v l d := by
  obtain ⟨w,h0,hl,hw,hd⟩ := p
  subst v; subst d
  induction l with
  | zero => simpa [h0] using start
  | succ l ih =>
    rw [Finset.sum_range_succ]
    exact step _ _ _ _ (ih (fun i hi => hw i (by omega))) (hw l (by omega))

def Zwalk (E : ℕ → ℕ → Prop) (x y l : ℕ) := Tr E (fun _ _ => 0) x y l 0

theorem extend (E : ℕ → ℕ → Prop) (side : ℕ → Bool) (pin : ℕ → Prop) (H : ℕ → ℤ)
    (sym : ∀ x y, E x y → E y x) (bip : ∀ x y, E x y → side x ≠ side y)
    (par : ∀ x, pin x → H x % 2 = bit (side x))
    (bounded : ∃ B : ℤ, ∀ x, pin x → B ≤ H x)
    (lip : ∀ x y l, pin x → pin y → Zwalk E x y l → |H x - H y| ≤ (l : ℤ)) :
    ∃ G : ℕ → ℤ, (∀ x, pin x → G x = H x) ∧
      ∀ x y, E x y → G y = G x + 1 ∨ G y = G x - 1 := by
  classical
  let S (v : ℕ) : Set ℤ := {z | ∃ x l, pin x ∧ Zwalk E x v l ∧ z = H x + l}
  obtain ⟨B,hB⟩ := bounded
  have bdd (v) : BddBelow (S v) := by
    refine ⟨B,?_⟩
    rintro _ ⟨x,l,hx,_,rfl⟩
    exact le_trans (hB x hx) (by omega)
  let G := fun v => if (S v).Nonempty then sInf (S v) else bit (side v)
  have minmem {v} (hv : (S v).Nonempty) : G v ∈ S v := by
    simpa [G,hv] using Int.csInf_mem hv (bdd v)
  have upper {v z} (hz : z ∈ S v) : G v ≤ z := by
    have hv : (S v).Nonempty := ⟨_,hz⟩
    simpa [G,hv] using csInf_le (bdd v) hz
  have shift {x y z} (e : E x y) (hz : z ∈ S x) : z+1 ∈ S y := by
    obtain ⟨a,l,ha,hw,rfl⟩ := hz
    refine ⟨a,l+1,ha,?_,by push_cast; omega⟩
    simpa [Zwalk] using (snoc hw e)
  have parity (v) : G v % 2 = bit (side v) := by
    by_cases h : (S v).Nonempty
    · obtain ⟨x,l,hx,p,eq⟩ := minmem h
      rw [eq]
      apply trace_ind (F := fun y k _ => (H x + (k : ℤ)) % 2 = bit (side y)) p
      · simpa using par x hx
      · intro a b k z ih e
        have t := bit_step (bip _ _ e); push_cast; omega
    · cases he : side v <;> simp [G,h,bit,he]
  refine ⟨G,?_,?_⟩
  · intro x hx
    have hz : H x ∈ S x := ⟨x,0,hx,idle x,by simp⟩
    apply le_antisymm (upper hz)
    obtain ⟨y,l,hy,p,eq⟩ := minmem (show (S x).Nonempty from ⟨_,hz⟩)
    have := (abs_le.mp (lip y x l hy hx p)).1
    omega
  · intro x y e
    have e' := sym _ _ e
    have t := bit_step (bip _ _ e)
    have px := parity x
    have py := parity y
    by_cases h : (S x).Nonempty
    · have q := shift e (minmem h)
      have b1 := upper q
      have b2 := upper (shift e' (minmem (show (S y).Nonempty from ⟨_,q⟩)))
      omega
    · have h' : ¬ (S y).Nonempty := fun hh => h ⟨_,shift e' (minmem hh)⟩
      have b := bip _ _ e
      cases sx : side x <;> cases sy : side y <;> simp_all [G,bit]

end PEqualNP.Outside.L_lib_25466

open PEqualNP.Outside.L_lib_25466

theorem PEqualNP.Outside.L_lib_25466 : ∀ (n m : ℕ) (side P : ℕ → Bool) (p : ℕ → Fin 3),
  (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → side u ≠ side v) →
  (∀ (L : ℕ) (w : ℕ → ℕ), w L = w 0 →
    (∀ i : ℕ, i < L → w i < n ∧ w (i + 1) < n ∧ PEqualNP.UniformTemplate.adj m (w i) (w (i + 1)) = true) →
    ∃ (k : ℕ) (q : Fin k → Fin 4 → ℕ) (lam : Fin k → ℤ) (N : ℤ), N ≠ 0 ∧
      (∀ (i : Fin k) (j : Fin 4), q i j < n ∧ PEqualNP.UniformTemplate.adj m (q i j) (q i (j + 1)) = true) ∧
      ∀ s : ℕ → ℕ → ℤ, (∀ x y : ℕ, s y x = - s x y) →
        N * (∑ i ∈ Finset.range L, s (w i) (w (i + 1))) =
          ∑ i : Fin k, lam i * ∑ j : Fin 4, s (q i j) (q i (j + 1))) →
  let walk : ℕ → ℕ → ℕ → Prop := fun u v L =>
    ∃ w : ℕ → ℕ, w 0 = u ∧ w L = v ∧
      ∀ i : ℕ, i < L → w i < n ∧ w (i + 1) < n ∧ PEqualNP.UniformTemplate.adj m (w i) (w (i + 1)) = true
  ((∃ col : ℕ → Fin 3, (∀ v : ℕ, v < n → P v = true → col v = p v) ∧
      ∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → col u ≠ col v) ↔
    ∃ H : ℕ → ℤ,
      (∀ v : ℕ, v < n → P v = true →
        H v % 3 = ((p v).val : ℤ) ∧ H v % 2 = (if side v = true then (1 : ℤ) else 0)) ∧
      ∀ u v L : ℕ, u < n → v < n → P u = true → P v = true → walk u v L → |H u - H v| ≤ (L : ℤ)) := by
  classical
  intro n m side P p hb hc
  dsimp only
  let E := fun x y => x < n ∧ y < n ∧ PEqualNP.UniformTemplate.adj m x y = true
  have sym : ∀ x y, E x y → E y x := by
    rintro x y ⟨hx,hy,h⟩
    refine ⟨hy,hx,?_⟩
    have comm : PEqualNP.UniformTemplate.adj m y x = PEqualNP.UniformTemplate.adj m x y := by
      unfold PEqualNP.UniformTemplate.adj PEqualNP.UniformTemplate.pairIdx
      rw [min_comm, max_comm]
      congr 1
      rw [Bool.eq_iff_iff]
      simp [ne_comm]
    exact comm.trans h
  have bip : ∀ x y, E x y → side x ≠ side y := fun x y e => hb x y e.1 e.2.1 e.2.2
  constructor
  · rintro ⟨col,pins,proper⟩
    let s := fun x y => delta (col x) (col y)
    have anti : ∀ x y, s y x = -s x y := fun x y => delta_sym _ _
    have closed : ∀ u l d, Tr E s u u l d → d = 0 := by
      rintro u l d ⟨w,h0,hl,hw,hd⟩
      obtain ⟨k,q,lam,N,hN,hq,hs⟩ := hc l w (hl.trans h0.symm) hw
      have hz (i : Fin k) : ∑ j, s (q i j) (q i (j+1)) = 0 := by
        apply quad
        intro j
        exact proper _ _ (hq i j).1 (hq i (j+1)).1 (hq i j).2
      have z := hs s anti
      simp only [hz,mul_zero,Finset.sum_const_zero,hd] at z
      exact (mul_eq_zero.mp z).resolve_left hN
    let base (v : ℕ) : ℤ := 4 * (col v).val + 3 * bit (side v)
    obtain ⟨H,edge,path⟩ := integrate sym anti closed base
    have ds (x y) (h : E x y) := delta_ok _ _ (proper _ _ h.1 h.2.1 h.2.2)
    have residue (v) : H v % 3 = (col v).val ∧ H v % 2 = bit (side v) := by
      obtain ⟨r,l,d,hp,eq⟩ := path v
      rw [eq]
      apply trace_ind (F := fun x _ z => (base r + z) % 3 = (col x).val ∧
        (base r + z) % 2 = bit (side x)) hp
      · have := (col r).isLt
        cases he : side r <;> simp [base,bit,he] <;> omega
      · intro x y k z ih e
        obtain ⟨p3,p2⟩ := ds x y e
        have t := bit_step (bip x y e)
        change ((col x).val + s x y : ℤ) % 3 = _ at p3
        change s x y = 1 ∨ s x y = -1 at p2
        constructor <;> omega
    refine ⟨H,fun v hv hp => ⟨(residue v).1.trans (by rw [pins v hv hp]),(residue v).2⟩,?_⟩
    rintro u v l _ _ _ _ ⟨w,h0,hl,hw⟩
    have walk : Zwalk E u v l := ⟨w,h0,hl,hw,by simp⟩
    apply trace_ind (F := fun y k _ => |H u - H y| ≤ (k : ℤ)) walk
    · simp
    · intro x y k z ih e
      have t := edge x y e
      have p2 := (ds x y e).2
      change s x y = 1 ∨ s x y = -1 at p2
      rw [abs_le] at ih ⊢
      push_cast
      omega
  · rintro ⟨H,pins,lip⟩
    let pin := fun v => v < n ∧ P v = true
    have bounded : ∃ B : ℤ, ∀ x, pin x → B ≤ H x := by
      refine ⟨-(∑ i ∈ Finset.range n, |H i|),?_⟩
      intro x hx
      have t : |H x| ≤ ∑ i ∈ Finset.range n, |H i| :=
        Finset.single_le_sum (fun i _ => abs_nonneg (H i)) (Finset.mem_range.mpr hx.1)
      have := neg_abs_le (H x); omega
    obtain ⟨G,fix,unit⟩ := extend E side pin H sym bip
      (fun v h => (pins v h.1 h.2).2) bounded (by
        rintro x y l hx hy ⟨w,hw,hl,h,_⟩
        exact lip x y l hx.1 hy.1 hx.2 hy.2 ⟨w,hw,hl,h⟩)
    let C (x : ℕ) : Fin 3 := ⟨(G x % 3).toNat,by omega⟩
    have val (x) : ((C x).val : ℤ) = G x % 3 := by dsimp [C]; omega
    refine ⟨C,?_,?_⟩
    · intro x hx hP
      apply Fin.ext
      have e := (pins x hx hP).1
      have t := val x
      rw [fix x ⟨hx,hP⟩] at t; omega
    · intro x y hx hy h e
      have d := unit x y ⟨hx,hy,h⟩
      have t := val x
      rw [e] at t
      have := val y
      omega
