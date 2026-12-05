import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25468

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

def delta (x y : Fin 3) : ℤ :=
  if x = y then 0 else if (y.val : ℤ) % 3 = (x.val + 1 : ℤ) % 3 then 1 else -1

theorem delta_ok (x y : Fin 3) (h : x ≠ y) :
    ((x.val : ℤ) + delta x y) % 3 = y.val ∧ (delta x y = 1 ∨ delta x y = -1) := by
  revert h
  fin_cases x <;> fin_cases y <;> decide

def bit (s : Bool) : ℤ := if s then 1 else 0

theorem bit_step {s t : Bool} (h : s ≠ t) : (bit s + 1) % 2 = bit t := by
  revert h; cases s <;> cases t <;> decide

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


open PEqualNP.UniformTemplate

-- Boolean colouring equivalence from the checked outside row L-lib-24594.
def Proper (m : ℕ) (S : ℕ → Prop) (col : ℕ → Fin 3) : Prop :=
  ∀ u v, S u → S v → adj m u v = true → col u ≠ col v

lemma adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm]
  congr 1
  rw [Bool.eq_iff_iff]
  simp [ne_comm]

lemma adj_self (m u : ℕ) : adj m u u = false := by
  simp [adj]

lemma threeCol_iff (n m : ℕ) : threeCol n m = true ↔ ∃ col, Proper m (fun v => v < n) col := by
  unfold threeCol
  simp only [List.any_eq_true, List.mem_range, List.all_eq_true]
  constructor
  · rintro ⟨c, _, h⟩
    refine ⟨fun u => ⟨dig 3 c (u+1), Nat.mod_lt _ (by norm_num)⟩, fun u v hu hv ha he => ?_⟩
    have := h u hu v hv
    exact absurd (congrArg Fin.val he) (by simpa [ha] using this)
  · rintro ⟨col, h⟩
    set c := finFunctionFinEquiv (fun i : Fin n => col i.val) with hc
    have hd : ∀ u < n, dig 3 c.val (u+1) = (col u).val := by
      intro u hu
      have : ((finFunctionFinEquiv.symm c) ⟨u, hu⟩).val = c.val / 3 ^ u % 3 := rfl
      rw [hc, Equiv.symm_apply_apply] at this
      simp only [dig, Nat.add_sub_cancel]
      exact this.symm
    refine ⟨c.val, c.isLt, fun u hu v hv => ?_⟩
    rw [hd u hu, hd v hv]
    by_cases ha : adj m u v = true
    · have := h u v hu hv ha
      simp [ha, Fin.val_inj, this]
    · simp [ha]


def level (col : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  4 * (col 0 0).val + (∑ i ∈ Finset.range x, delta (col i 0) (col (i+1) 0)) +
    ∑ j ∈ Finset.range y, delta (col x j) (col x (j+1))

theorem level_y (col : ℕ → ℕ → Fin 3) (x y : ℕ) :
    level col x (y+1) = level col x y + delta (col x y) (col x (y+1)) := by
  simp [level,Finset.sum_range_succ,add_assoc]

theorem curl (p q r s : Fin 3) (h1 : p ≠ q) (h2 : q ≠ r) (h3 : r ≠ s) (h4 : s ≠ p) :
    delta p q + delta q r = delta p s + delta s r := by
  revert p q r s; decide

theorem level_x {col : ℕ → ℕ → Fin 3} {a b : ℕ}
    (hor : ∀ x y, x+1 < a → y < b → col x y ≠ col (x+1) y)
    (ver : ∀ x y, x < a → y+1 < b → col x y ≠ col x (y+1))
    (x y : ℕ) (hx : x+1 < a) (hy : y < b) :
    level col (x+1) y = level col x y + delta (col x y) (col (x+1) y) := by
  induction y with
  | zero => simp [level,Finset.sum_range_succ,add_assoc]
  | succ y ih =>
    have h := curl _ _ _ _ (hor x y hx (by omega)) (ver (x+1) y hx hy)
      (hor x (y+1) hx hy).symm (ver x y (by omega) hy).symm
    rw [level_y,level_y,ih (by omega)]
    omega

theorem lineBound (F : ℕ → ℤ) (d : ℕ) (step : ∀ i, i+1 < d → |F (i+1) - F i| ≤ 1)
    (x y : ℕ) (hx : x < d) (hy : y < d) : |F x - F y| ≤ (Nat.dist x y : ℕ) := by
  have ordered : ∀ i j, i ≤ j → j < d → F j - F i ≤ (j : ℤ) - i ∧
      F i - F j ≤ (j : ℤ) - i := by
    intro i j
    induction j with
    | zero =>
      intro h _
      have hi : i = 0 := by omega
      subst i
      simp
    | succ j ih =>
      intro h hj
      by_cases e : i = j+1
      · subst i; simp
      · have p := ih (by omega) (by omega)
        have q := abs_le.mp (step j hj)
        push_cast; omega
  rw [abs_le]
  rcases le_total x y with h | h
  · have p := ordered x y h hy
    rw [Nat.dist_eq_sub_of_le h]; omega
  · have p := ordered y x h hx
    rw [Nat.dist_eq_sub_of_le_right h]; omega

theorem liftGrid {col : ℕ → ℕ → Fin 3} {a b : ℕ}
    (hor : ∀ x y, x+1 < a → y < b → col x y ≠ col (x+1) y)
    (ver : ∀ x y, x < a → y+1 < b → col x y ≠ col x (y+1)) :
    (∀ x y, x < a → y < b → level col x y % 3 = (col x y).val ∧
      level col x y % 2 = ((x : ℤ) + y) % 2) ∧
    ∀ x y z t, x < a → y < b → z < a → t < b →
      |level col x y - level col z t| ≤ (Nat.dist x z : ℤ) + Nat.dist y t := by
  have step {X : ℤ} {x y : Fin 3} (hne : x ≠ y) (h : X % 3 = x.val) :
      (X + delta x y) % 3 = y.val ∧ (X + delta x y) % 2 = (X+1) % 2 := by
    have := delta_ok x y hne
    constructor <;> omega
  constructor
  · intro x y hx hy
    induction y with
    | zero =>
      induction x with
      | zero =>
        have h := (col 0 0).isLt
        simp [level]; omega
      | succ x ih =>
        rw [level_x hor ver x 0 hx hy]
        obtain ⟨h1,h2⟩ := ih (by omega)
        have h := step (hor x 0 hx hy) h1
        push_cast; omega
    | succ y ih =>
      rw [level_y]
      obtain ⟨h1,h2⟩ := ih (by omega)
      have h := step (ver x y hx hy) h1
      push_cast; omega
  · intro x y z t hx hy hz ht
    have H := lineBound (fun i => level col i y) a (fun i hi => by
      rw [level_x hor ver i y hi hy]
      have h := (delta_ok _ _ (hor i y hi hy)).2
      rw [abs_le]; omega) x z hx hz
    have V := lineBound (fun j => level col z j) b (fun j hj => by
      rw [level_y]
      have h := (delta_ok _ _ (ver z j hz hj)).2
      rw [abs_le]; omega) y t hy ht
    rw [abs_le] at H V ⊢
    omega

def idx (a x y : ℕ) := x + a*y

theorem coord {a b x y : ℕ} (ha : 0 < a) (hx : x < a) (hy : y < b) :
    idx a x y < a*b ∧ idx a x y % a = x ∧ idx a x y / a = y := by
  unfold idx
  have h := Nat.mul_le_mul_left a (show y+1 ≤ b by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  refine ⟨by omega,?_,?_⟩
  · simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
  · simp [Nat.add_mul_div_left _ _ ha,Nat.div_eq_of_lt hx,ha]

end PEqualNP.Outside.L_lib_25468

open PEqualNP.Outside.L_lib_25468 PEqualNP.UniformTemplate

theorem PEqualNP.Outside.L_lib_25468 : ∀ a b m : ℕ, 1 ≤ a → 1 ≤ b →
  PEqualNP.UniformTemplate.adj m 0 1 = true → PEqualNP.UniformTemplate.adj m 0 2 = true → PEqualNP.UniformTemplate.adj m 1 2 = true →
  (∀ u v : ℕ, u < a * b → v < a * b →
    (PEqualNP.UniformTemplate.adj m (u + 3) (v + 3) = true ↔
      (u / a = v / a ∧ (u % a + 1 = v % a ∨ v % a + 1 = u % a)) ∨
      (u % a = v % a ∧ (u / a + 1 = v / a ∨ v / a + 1 = u / a)))) →
  (∀ u : ℕ, u < a * b →
    (∀ i : ℕ, i < 3 → PEqualNP.UniformTemplate.adj m i (u + 3) = false) ∨
    (∃ j : ℕ, j < 3 ∧ PEqualNP.UniformTemplate.adj m j (u + 3) = false ∧
      ∀ i : ℕ, i < 3 → i ≠ j → PEqualNP.UniformTemplate.adj m i (u + 3) = true)) →
  let tied : ℕ → Prop := fun u =>
    u < a * b ∧ ∃ i : ℕ, i < 3 ∧ PEqualNP.UniformTemplate.adj m i (u + 3) = true
  (PEqualNP.UniformTemplate.threeCol (a * b + 3) m = true ↔
    ∃ H : ℕ → ℤ,
      (∀ u j : ℕ, tied u → j < 3 → PEqualNP.UniformTemplate.adj m j (u + 3) = false →
        H u % 3 = (j : ℤ) ∧ H u % 2 = ((u % a + u / a : ℕ) : ℤ) % 2) ∧
      ∀ u v : ℕ, tied u → tied v →
        |H u - H v| ≤ ((Nat.dist (u % a) (v % a) + Nat.dist (u / a) (v / a) : ℕ) : ℤ)) := by
  classical
  intro a b m ha hb h01 h02 h12 grid attachment
  let bound := a*b
  let tied := fun u => u < bound ∧ ∃ i, i < 3 ∧ adj m i (u+3) = true
  change threeCol (bound+3) m = true ↔ ∃ H : ℕ → ℤ, _ ∧ _
  have missing (u) (hu : tied u) : ∃ j, j < 3 ∧ adj m j (u+3) = false ∧
      ∀ i, i < 3 → i ≠ j → adj m i (u+3) = true := by
    rcases attachment u hu.1 with none | some
    · obtain ⟨i,hi,h⟩ := hu.2
      simp [none i hi] at h
    · exact some
  let X := fun u => u % a
  let Y := fun u => u / a
  have inX (u) : X u < a := Nat.mod_lt _ (by omega)
  have inY (u) (hu : u < bound) : Y u < b :=
    (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [bound,Nat.mul_comm] using hu)
  have reconstruct (u) : idx a (X u) (Y u) = u := Nat.mod_add_div u a
  rw [threeCol_iff]
  constructor
  · rintro ⟨raw,proper⟩
    let tri : Fin 3 → Fin 3 := fun i => raw i.val
    have pair01 := proper 0 1 (by omega) (by omega) h01
    have pair02 := proper 0 2 (by omega) (by omega) h02
    have pair12 := proper 1 2 (by omega) (by omega) h12
    have inj : Function.Injective tri := by
      intro i j e
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact False.elim (pair01 e)
        | exact False.elim (pair02 e)
        | exact False.elim (pair12 e)
        | exact False.elim (pair01 e.symm)
        | exact False.elim (pair02 e.symm)
        | exact False.elim (pair12 e.symm)
    let perm := Equiv.ofBijective tri ((Finite.injective_iff_bijective).1 inj)
    let C := fun u => perm.symm (raw (u+3))
    have norm (i : Fin 3) : perm.symm (raw i.val) = i := perm.symm_apply_apply i
    have pinned (u j) (hu : tied u) (hj : j < 3) (no : adj m j (u+3) = false) :
        C u = ⟨j,hj⟩ := by
      obtain ⟨k,hk,hno,all⟩ := missing u hu
      have eq : j = k := by by_contra h; simp [all j hj h] at no
      subst k
      apply Fin.ext
      by_contra hn
      let i := C u
      have he := all i.val i.isLt hn
      have bad := proper i.val (u+3) (by have := i.isLt; omega) (by have := hu.1; omega) he
      apply bad
      apply perm.symm.injective
      exact norm i
    let col := fun x y => C (idx a x y)
    have coords := @coord a b
    have rawEdge (u v) (hu : u < bound) (hv : v < bound) (e : adj m (u+3) (v+3) = true) :
        C u ≠ C v := fun eq => proper _ _ (by omega) (by omega) e (perm.symm.injective eq)
    have hor : ∀ x y, x+1 < a → y < b → col x y ≠ col (x+1) y := by
      intro x y hx hy
      have h := coords (x := x) (y := y) (by omega) (by omega) hy
      have h' := coords (x := x+1) (y := y) (by omega) hx hy
      apply rawEdge _ _ h.1 h'.1
      exact (grid _ _ h.1 h'.1).2 (Or.inl ⟨h.2.2.trans h'.2.2.symm,Or.inl (by rw [h.2.1,h'.2.1])⟩)
    have ver : ∀ x y, x < a → y+1 < b → col x y ≠ col x (y+1) := by
      intro x y hx hy
      have h := coords (x := x) (y := y) (by omega) hx (by omega : y < b)
      have h' := coords (x := x) (y := y+1) (by omega) hx hy
      apply rawEdge _ _ h.1 h'.1
      exact (grid _ _ h.1 h'.1).2 (Or.inr ⟨h.2.1.trans h'.2.1.symm,Or.inl (by rw [h.2.2,h'.2.2])⟩)
    obtain ⟨res,dist⟩ := liftGrid hor ver
    refine ⟨fun u => level col (X u) (Y u),?_,?_⟩
    · intro u j hu hj no
      have r := res (X u) (Y u) (inX u) (inY u hu.1)
      have eq : col (X u) (Y u) = ⟨j,hj⟩ := by
        dsimp only [col]; rw [reconstruct]; exact pinned u j hu hj no
      rw [eq] at r
      simpa [X,Y] using r
    · intro u v hu hv
      simpa [X,Y] using dist (X u) (Y u) (X v) (Y v) (inX u) (inY u hu.1) (inX v) (inY v hv.1)
  · rintro ⟨H,pins,lip⟩
    let E := fun u v => u < bound ∧ v < bound ∧ adj m (u+3) (v+3) = true
    let side := fun u => decide (((X u : ℤ) + Y u) % 2 = 1)
    have sideval (u) : bit (side u) = ((X u : ℤ) + Y u) % 2 := by
      simp only [bit,side,decide_eq_true_eq]
      split <;> omega
    have sym : ∀ x y, E x y → E y x := fun x y e => ⟨e.2.1,e.1, (adj_symm m _ _).trans e.2.2⟩
    have axis (u v) (e : E u v) :
        (Y u = Y v ∧ (X u+1 = X v ∨ X v+1 = X u)) ∨
        (X u = X v ∧ (Y u+1 = Y v ∨ Y v+1 = Y u)) := (grid _ _ e.1 e.2.1).1 e.2.2
    have bip : ∀ x y, E x y → side x ≠ side y := by
      intro x y e eq
      have h := congrArg bit eq
      rw [sideval,sideval] at h
      rcases axis _ _ e with ⟨_,_ | _⟩ | ⟨_,_ | _⟩ <;> omega
    have parity (u) (hu : tied u) : H u % 2 = bit (side u) := by
      obtain ⟨j,hj,no,_⟩ := missing u hu
      simpa [sideval,X,Y] using (pins u j hu hj no).2
    have bounded : ∃ B : ℤ, ∀ x, tied x → B ≤ H x := by
      refine ⟨-(∑ i ∈ Finset.range bound, |H i|),?_⟩
      intro x hx
      have t : |H x| ≤ ∑ i ∈ Finset.range bound, |H i| :=
        Finset.single_le_sum (fun i _ => abs_nonneg (H i)) (Finset.mem_range.mpr hx.1)
      have := neg_abs_le (H x); omega
    obtain ⟨G,fix,unit⟩ := extend E side tied H sym bip parity bounded (by
      intro x y l hx hy p
      have ds : Nat.dist (X x) (X y) + Nat.dist (Y x) (Y y) ≤ l := by
        apply trace_ind (F := fun y k _ => Nat.dist (X x) (X y) + Nat.dist (Y x) (Y y) ≤ k) p
        · simp
        · intro u v k z ih e
          rcases axis _ _ e with ⟨_,_ | _⟩ | ⟨_,_ | _⟩ <;> unfold Nat.dist at * <;> omega
      exact le_trans (lip x y hx hy) (by exact_mod_cast ds))
    let gc (u : ℕ) : Fin 3 := ⟨(G u % 3).toNat,by omega⟩
    have val (u) : ((gc u).val : ℤ) = G u % 3 := by dsimp [gc]; omega
    have cross (i u) (hi : i < 3) (hu : u < bound) (he : adj m i (u+3) = true) :
        (⟨i,hi⟩ : Fin 3) ≠ gc u := by
      have ht : tied u := ⟨hu,i,hi,he⟩
      obtain ⟨j,hj,no,_⟩ := missing u ht
      have ne : i ≠ j := by rintro rfl; simp [no] at he
      have eq := (pins u j ht hj no).1
      have t := val u
      rw [fix u ht] at t
      intro h; have := congrArg Fin.val h; simp only at this; omega
    let C (v : ℕ) : Fin 3 := if h : v < 3 then ⟨v,h⟩ else gc (v-3)
    refine ⟨C,?_⟩
    intro x y hx hy he
    by_cases h1 : x < 3 <;> by_cases h2 : y < 3
    · intro eq
      have e := congrArg Fin.val eq
      simp [C,h1,h2] at e
      subst y; simp [adj_self] at he
    · have t := cross x (y-3) h1 (by omega) (by simpa [Nat.sub_add_cancel (by omega : 3 ≤ y)] using he)
      simpa [C,h1,h2] using t
    · have t := cross y (x-3) h2 (by omega) (by rw [Nat.sub_add_cancel (by omega : 3 ≤ x),adj_symm]; exact he)
      simpa [C,h1,h2] using t.symm
    · have e : E (x-3) (y-3) := ⟨by omega,by omega,by
        simpa [Nat.sub_add_cancel (by omega : 3 ≤ x),Nat.sub_add_cancel (by omega : 3 ≤ y)] using he⟩
      have d := unit _ _ e
      intro eq
      simp only [C,dif_neg h1,dif_neg h2] at eq
      have t := val (x-3)
      rw [eq] at t
      have := val (y-3)
      omega
