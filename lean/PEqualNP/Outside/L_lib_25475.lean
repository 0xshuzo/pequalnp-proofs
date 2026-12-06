import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25475

abbrev C := Fin 3
abbrev V (m : ℕ) := C × C × Fin (m+1)
abbrev D (m : ℕ) := V m → C
def adj {m} (x y : V m) := decide ((x.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1) ∨
  (x = (0,0,0) ∧ y = (0,1,0)) ∨ (x = (0,1,0) ∧ y = (0,0,0)))
def cost {m} (d : D m) := (Finset.univ.filter (fun e : V m × V m =>
  adj e.1 e.2 = true ∧ d e.1 = d e.2)).card
def step {m} (d d' : D m) : Prop :=
  (∃ (v : V m) (a : C), d' = fun z => if z = v then a else d z) ∨
  (∃ (a b : C) (K : Finset (V m)), a ≠ b ∧
    (∀ x ∈ K, d x = a ∨ d x = b) ∧
    (∀ x y, adj x y = true → x ∈ K → (d y = a ∨ d y = b) → d x ≠ d y → y ∈ K) ∧
    d' = fun z => if z ∈ K then (if d z = a then b else a) else d z) ∨
  (∃ S : Finset (V m), (∀ x y, x ∈ S → adj x y = true → d y = d x + 1 → y ∈ S) ∧
    d' = fun z => if z ∈ S then d z + 1 else d z)
abbrev reach {m} (B : ℕ) := Relation.ReflTransGen (fun d d' : D m => step d d' ∧ cost d' ≤ B)

def loc (s : Fin 4) : C × C := ![(0,0),(1,1),(0,2),(2,1)] s
def val (s : Fin 4) : C := ![1,0,1,0] s
def table : ℕ → C × C → C
  | 0, p => p.1
  | k+1, p => if h : k < 4 then
      if p = loc ⟨k,h⟩ then val ⟨k,h⟩ else table k p else table k p
def cell {m} (x : V m) : C × C := (x.1,x.2.1)
def mix {m} (s : Fin 4) (T : Finset (Fin (m+1))) (x : V m) : C :=
  table (s.val + (if x.2.2 ∈ T then 1 else 0)) (cell x)
def edge (p q : C × C) : Bool := decide ((p.1 ≠ q.1 ∧ p.2 ≠ q.2) ∨
  (p = (0,0) ∧ q = (0,1)) ∨ (p = (0,1) ∧ q = (0,0)))
private theorem edge_of {m} {x y : V m} (h : adj x y = true) : edge (cell x) (cell y) = true := by
  simp only [adj, decide_eq_true_eq] at h
  rcases h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact decide_eq_true (Or.inl h)
  all_goals rfl

def layerCount (s : Fin 4) (u v : Bool) : ℕ :=
  ∑ i : C, ∑ j : C, ∑ k : C, ∑ l : C,
    if edge (i,j) (k,l) = true ∧ table (s.val + u.toNat) (i,j) =
      table (s.val + v.toNat) (k,l) then 1 else 0
private theorem layer_bound : ∀ s u v, layerCount s u v ≤ 4 := by decide +kernel

private theorem mix_bound {m} (s : Fin 4) (T : Finset (Fin (m+1))) :
    cost (mix s T) ≤ 4 * (m+1)^2 := by
  let g (i j : C) (x : Fin (m+1)) (k l : C) (y : Fin (m+1)) : ℕ :=
    if edge (i,j) (k,l) = true ∧ mix s T (i,j,x) = mix s T (k,l,y) then 1 else 0
  have h (x y : Fin (m+1)) : (∑ i, ∑ j, ∑ k, ∑ l, g i j x k l y) ≤ 4 := by
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
    all_goals first
      | simpa [layerCount,g,mix,cell,hx,hy] using layer_bound s true true
      | simpa [layerCount,g,mix,cell,hx,hy] using layer_bound s true false
      | simpa [layerCount,g,mix,cell,hx,hy] using layer_bound s false true
      | simpa [layerCount,g,mix,cell,hx,hy] using layer_bound s false false
  calc
    _ ≤ ∑ i, ∑ j, ∑ x, ∑ k, ∑ l, ∑ y, g i j x k l y := by
      simp only [cost,Finset.card_filter,Fintype.sum_prod_type]
      repeat' apply Finset.sum_le_sum; intro _ _
      dsimp [g]
      split_ifs with a b b <;> try omega
      exact (b ⟨edge_of a.1,a.2⟩).elim
    _ = ∑ x, ∑ y, ∑ i, ∑ j, ∑ k, ∑ l, g i j x k l y := by
      have pull {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℕ) :
          (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
        simp_rw [Finset.sum_comm (f := fun b c => f _ b c)]
        rw [Finset.sum_comm]
      simp_rw [pull (fun k l y => g _ _ _ k l y)]
      rw [pull]
      apply Finset.sum_congr rfl
      intro x _
      rw [pull]
    _ ≤ ∑ _x : Fin (m+1), ∑ _y : Fin (m+1), 4 := by
      exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h x y
    _ = _ := by simp; ring

private theorem stages {m} (s : Fin 4) : reach (4*(m+1)^2)
    (fun x : V m => table s.val (cell x)) (fun x => table (s.val+1) (cell x)) := by
  have path (T : Finset (Fin (m+1))) : reach (4*(m+1)^2)
      (fun x : V m => table s.val (cell x)) (mix s T) := by
    induction T using Finset.induction_on with
    | empty =>
      have he : mix s (∅ : Finset (Fin (m+1))) = fun x => table s.val (cell x) := by
        funext x; simp [mix]
      rw [he]
    | @insert t T ht ih =>
      refine ih.tail ⟨Or.inl ⟨((loc s).1,(loc s).2,t),val s,?_⟩,mix_bound _ _⟩
      funext ⟨i,j,x⟩
      by_cases he : (i,j) = loc s <;> by_cases hx : x = t <;>
        simp_all [mix,cell,table,Prod.ext_iff,s.isLt]
  have hu : mix s (Finset.univ : Finset (Fin (m+1))) = fun x => table (s.val+1) (cell x) := by
    funext x; simp [mix]
  exact hu ▸ path Finset.univ

def region (p : C × C) : Bool := decide (p = (0,0) ∨ p = (2,2) ∨ p = (1,0))
def finalCol (p : C × C) : C := ![2,0,1] p.2
private theorem repair_rules :
    (∀ p, region p = true → table 4 p = 1 ∨ table 4 p = 2) ∧
    (∀ p q, edge p q = true → region p = true → (table 4 q = 1 ∨ table 4 q = 2) →
      table 4 p ≠ table 4 q → region q = true) ∧
    (∀ p, finalCol p = if region p = true then (if table 4 p = 1 then 2 else 1) else table 4 p) ∧
    (∀ p q, edge p q = true → finalCol p ≠ finalCol q) := by decide +kernel

private theorem upper (m : ℕ) : ∃ e : D m, cost e = 0 ∧ reach (4*(m+1)^2) (fun x => x.1) e := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := repair_rules
  let e : D m := fun x => finalCol (cell x)
  have hz : cost e = 0 := by
    simp only [cost, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun p _ ⟨h,eq⟩ => h₄ _ _ (edge_of h) eq
  refine ⟨e,hz,((((stages (m:=m) 0).trans (stages 1)).trans (stages 2)).trans (stages 3)).tail
    ⟨Or.inr (Or.inl ⟨1,2,Finset.univ.filter (fun x => region (cell x) = true),by decide,?_,?_,?_⟩),
      hz ▸ Nat.zero_le _⟩⟩
  · simpa using fun (x : V m) => h₁ (cell x)
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact fun x y h => h₂ _ _ (edge_of h)
  · funext x
    simpa [e] using h₃ (cell x)

def bad {m} (p : Equiv.Perm C) (d : D m) := Finset.univ.filter (fun x => d x ≠ p x.1)
def row {m : ℕ} (r : C) (S : Finset (V m)) := S.filter (fun x => x.1 = r)
def near {m : ℕ} (r j : C) := (Finset.univ : Finset (V m)).filter (fun x => x.1 = r ∧ x.2.1 ≠ j)
private theorem near_card {m} (r j : C) : (near (m:=m) r j).card = 2*(m+1) := by
  simp only [near,Finset.card_filter,Fintype.sum_prod_type,Fin.sum_univ_three]
  fin_cases r <;> fin_cases j <;> simp <;> omega

def hits {m} (p : Equiv.Perm C) (d : D m) (x : V m) :=
  near (p.symm (d x)) x.2.1 \ bad p d
private theorem hit_edge {m} {p : Equiv.Perm C} {d : D m} {x y}
    (hx : x ∈ bad p d) (hy : y ∈ hits p d x) :
    adj x y = true ∧ adj y x = true ∧ d x = d y ∧ y ∉ bad p d := by
  obtain ⟨hn,hy⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨hr,hj⟩ := (Finset.mem_filter.mp hn).2
  have eq : d y = p y.1 := by simpa [bad] using hy
  have ed : d x = d y := by rw [eq,hr,p.apply_symm_apply]
  have ne : x.1 ≠ y.1 := by
    intro he
    exact (Finset.mem_filter.mp hx).2 (ed.trans (eq.trans (congrArg p he.symm)))
  exact ⟨decide_eq_true (Or.inl ⟨ne,hj.symm⟩),decide_eq_true (Or.inl ⟨ne.symm,hj⟩),ed,hy⟩

private theorem double_hits {m} (p : Equiv.Perm C) (d : D m) :
    2 * (∑ x ∈ bad p d, (hits p d x).card) ≤ cost d := by
  classical
  let I (x y : V m) : ℕ := if x ∈ bad p d ∧ y ∈ hits p d x then 1 else 0
  have hI : (∑ x, ∑ y, I x y) = ∑ x ∈ bad p d, (hits p d x).card := by
    rw [show (bad p d) = Finset.univ.filter (fun x => x ∈ bad p d) by ext; simp,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : x ∈ bad p d <;> simp [I,h]
  have lexy (x y : V m) : I x y + I y x ≤
      if adj x y = true ∧ d x = d y then 1 else 0 := by
    dsimp [I]
    split_ifs with a b c c b c c <;> try omega
    all_goals first
      | exact False.elim ((hit_edge a.1 a.2).2.2.2 b.1)
      | exact False.elim (c ⟨(hit_edge a.1 a.2).1,(hit_edge a.1 a.2).2.2.1⟩)
      | exact False.elim (c ⟨(hit_edge b.1 b.2).2.1,(hit_edge b.1 b.2).2.2.1.symm⟩)
  rw [← hI,two_mul,Finset.sum_comm (f := I) (s := Finset.univ) (t := Finset.univ)]
  calc
    _ = ∑ x, ∑ y, (I x y + I y x) := by
      simp only [Finset.sum_add_distrib]; rw [Finset.sum_comm (f := I)]
    _ ≤ _ := by
      conv_rhs => rw [cost,Finset.card_filter,Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => lexy x y

private theorem barrier {m} (p : Equiv.Perm C) (d : D m)
    (ht : (bad p d).card = 2*(m+1)) : 4*(m+1)^2 ≤ cost d := by
  classical
  let E := bad p d
  obtain ⟨r,_,hm⟩ := Finset.exists_max_image Finset.univ (fun r => (row r E).card) Finset.univ_nonempty
  let U := row r E
  let W := E \ U
  have sub : U ⊆ E := Finset.filter_subset _ _
  have hw : W.card + U.card = 2*(m+1) := by
    simpa [W,Finset.card_sdiff_of_subset sub,E] using (show E.card - U.card + U.card = 2*(m+1) by
      rw [Nat.sub_add_cancel (Finset.card_le_card sub)]; exact ht)
  have each (x : V m) (hx : x ∈ E) : (if x ∈ U then U.card else W.card) ≤ (hits p d x).card := by
    let N := near (m:=m) (p.symm (d x)) x.2.1
    have part := Finset.card_sdiff_add_card_inter N E
    have hn : N.card = 2*(m+1) := near_card _ _
    change (if x ∈ U then U.card else W.card) ≤ (N \ E).card
    split_ifs with hu
    · have hsub : N ∩ E ⊆ W := by
        intro y hy
        obtain ⟨hy,he⟩ := Finset.mem_inter.mp hy
        apply Finset.mem_sdiff.mpr ⟨he,?_⟩
        intro h
        have h1 := (Finset.mem_filter.mp (show y ∈ row r E from h)).2
        have h2 := (Finset.mem_filter.mp (show y ∈ N from hy)).2.1
        have h3 := (Finset.mem_filter.mp (show x ∈ row r E from hu)).2
        apply (Finset.mem_filter.mp (show x ∈ bad p d from hx)).2
        rw [h3,← h1,h2,p.apply_symm_apply]
      have := Finset.card_le_card hsub
      omega
    · have hsub : N ∩ E ⊆ row (p.symm (d x)) E := by
        intro y hy
        obtain ⟨hy,he⟩ := Finset.mem_inter.mp hy
        exact Finset.mem_filter.mpr ⟨he,(Finset.mem_filter.mp hy).2.1⟩
      have hle : (N ∩ E).card ≤ U.card := (Finset.card_le_card hsub).trans (hm _ (Finset.mem_univ _))
      omega
  have hsum := Finset.sum_le_sum each
  rw [Finset.sum_ite] at hsum
  have fu : E.filter (fun x => x ∈ U) = U := by ext; simp [U,row]
  have fw : E.filter (fun x => x ∉ U) = W := by ext; simp [W]
  simp only [fu,fw,Finset.sum_const,smul_eq_mul] at hsum
  have hs := double_hits p d
  change 2 * (∑ x ∈ E, (hits p d x).card) ≤ _ at hs
  nlinarith [sq_nonneg ((U.card : ℤ) - W.card),congrArg (fun z : ℕ => z*z) hw]

abbrev P := C × C
def label {m} (p : Equiv.Perm C) (x : V m) : P := (p x.1,x.2.1)
def band {m} (p : Equiv.Perm C) (u : P) :=
  (Finset.univ : Finset (Fin (m+1))).image (fun t => (p.symm u.1,u.2,t))
private theorem band_size {m} (p : Equiv.Perm C) (u : P) : (band (m:=m) p u).card = m+1 := by
  rw [band,Finset.card_image_of_injective]
  · simp
  · intro x y h; exact congrArg (fun z : V m => z.2.2) h
private theorem band_mem {m} (p : Equiv.Perm C) (u : P) (x : V m) :
    x ∈ band p u ↔ label p x = u := by
  simp only [band,Finset.mem_image,Finset.mem_univ,true_and,label,Prod.ext_iff]
  constructor
  · rintro ⟨t,h,j,_⟩; exact ⟨by rw [← h,p.apply_symm_apply],j.symm⟩
  · rintro ⟨h,j⟩; exact ⟨x.2.2,by rw [← h,p.symm_apply_apply],j.symm,rfl⟩

private theorem populated {m} (p : Equiv.Perm C) (d : D m) (ht : (bad p d).card < 2*(m+1)) :
    ∃ b : P, ∀ u ≠ b, ∃ x : V m, label p x = u ∧ d x = p x.1 := by
  classical
  by_contra! no
  obtain ⟨b,_,hb⟩ := no (0,0)
  obtain ⟨u,hu,hh⟩ := no b
  have sub : band p u ∪ band p b ⊆ bad p d := by
    intro x hx
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hx with h|h
    · exact hh x ((band_mem _ _ _).mp h)
    · exact hb x ((band_mem _ _ _).mp h)
  have dis : Disjoint (band (m:=m) p u) (band p b) := by
    apply Finset.disjoint_left.mpr
    intro x h k; exact hu (((band_mem _ _ _).mp h).symm.trans ((band_mem _ _ _).mp k))
  have := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,band_size,band_size] at this
  omega

def arc (q : C → C) (u v : P) : Bool := decide (u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ q u.1 = v.1)
def conn (q : C → C) (b : P) : ℕ → P → P → Bool
  | 0, x, y => arc q x y
  | n+1, x, y => conn q b n x y || decide (∃ z : P, z ≠ b ∧
      conn q b n x z = true ∧ conn q b n z y = true)

private theorem connected : ∀ (q : C → C), (∀ i j, q i = q j → i = j) →
    ∀ (b x y : P), q x.1 ≠ x.1 → q y.1 ≠ y.1 → conn q b 3 x y = true := by
  decide +kernel

private theorem uniformity {m} (p : Equiv.Perm C) (q : Equiv.Perm C) (d : D m)
    (ht : (bad p d).card < 2*(m+1)) (S : Finset (V m))
    (closed : ∀ x y, x ∈ S → adj x y = true → q (d x) ≠ d x → q (d x) = d y → y ∈ S) :
    (∀ x : V m, d x = p x.1 → q (d x) ≠ d x → x ∈ S) ∨
    (∀ x : V m, d x = p x.1 → q (d x) ≠ d x → x ∉ S) := by
  classical
  obtain ⟨b,hb⟩ := populated p d ht
  have lift (n : ℕ) (x y : V m) (hx : d x = p x.1) (hy : d y = p y.1)
      (h : conn q b n (label p x) (label p y) = true) (hs : x ∈ S) : y ∈ S := by
    induction n generalizing x y with
    | zero =>
      obtain ⟨hne,hj,hq⟩ := of_decide_eq_true h
      have ne : x.1 ≠ y.1 := fun e => hne (congrArg p e)
      exact closed x y hs (decide_eq_true (Or.inl ⟨ne,hj⟩)) (by rw [hx]; exact hq ▸ hne.symm)
        (by rw [hx,hy]; exact hq)
    | succ n ih =>
      simp only [conn,Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with h|⟨z,hz,ha,hc⟩
      · exact ih _ _ hx hy h hs
      · obtain ⟨w,hw,hd⟩ := hb z hz
        rw [← hw] at ha hc
        exact ih _ _ hd hy hc (ih _ _ hx hd ha hs)
  by_cases h : ∃ x : V m, d x = p x.1 ∧ q (d x) ≠ d x ∧ x ∈ S
  · obtain ⟨x,hx,hq,hs⟩ := h
    left; intro y hy hqy
    exact lift 3 x y hx hy (connected q (fun _ _ h => q.injective h) _ _ _
      (by simpa only [label,← hx] using hq) (by simpa only [label,← hy] using hqy)) hs
  · right; exact fun x hx hq hs => h ⟨x,hx,hq,hs⟩

def close {m} (d : D m) := ∃ p : Equiv.Perm C, (bad p d).card < 2*(m+1)

private theorem stay {m} {d : D m} (p q : Equiv.Perm C) (ht : (bad p d).card < 2*(m+1))
    (S : Finset (V m))
    (hc : ∀ x y, x ∈ S → adj x y = true → q (d x) ≠ d x → q (d x) = d y → y ∈ S) :
    close (fun x => if x ∈ S then q (d x) else d x) := by
  rcases uniformity p q d ht S hc with allIn|allOut
  · refine ⟨p.trans q,lt_of_le_of_lt (Finset.card_le_card ?_) ht⟩
    intro x h
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro eq
    apply (Finset.mem_filter.mp h).2
    change (if x ∈ S then q (d x) else d x) = q (p x.1)
    split_ifs with hx
    · rw [eq]
    · by_cases he : q (d x) = d x
      · rw [← eq,he]
      · exact (hx (allIn x eq he)).elim
  · refine ⟨p,lt_of_le_of_lt (Finset.card_le_card ?_) ht⟩
    intro x h
    simp only [bad,Finset.mem_filter,Finset.mem_univ,true_and] at h ⊢
    intro eq
    apply h
    split_ifs with hx
    · by_cases he : q (d x) = d x
      · exact he.trans eq
      · exact (allOut x eq he hx).elim
    · exact eq

def rotate : Equiv.Perm C where
  toFun i := i+1
  invFun i := i+2
  left_inv := by decide
  right_inv := by decide

private theorem preserved {m} {d d' : D m} (hc : close d) (hs : step d d')
    (hl : cost d' < 4*(m+1)^2) : close d' := by
  obtain ⟨p,hp⟩ := hc
  rcases hs with ⟨v,a,rfl⟩|⟨a,b,K,hab,hK,cl,rfl⟩|⟨S,cl,rfl⟩
  · let d' : D m := fun z => if z = v then a else d z
    refine ⟨p,?_⟩
    change (bad p d').card < _
    have sub : bad p d' ⊆ insert v (bad p d) := by
      intro x h; by_cases hx : x = v <;> simp_all [bad,d']
    have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    by_contra! hn
    have he : (bad p d').card = 2*(m+1) := by omega
    exact (Nat.not_le_of_lt hl) (barrier p d' he)
  · let q := Equiv.swap a b
    have h := stay p q hp K (by
      intro x y hx ha hq he
      obtain h|h := hK x hx
      · have hy : d y = b := by simpa [q,h] using he.symm
        exact cl x y ha hx (Or.inr hy) (by rwa [h,hy])
      · have hy : d y = a := by simpa [q,h] using he.symm
        exact cl x y ha hx (Or.inl hy) (by rw [h,hy]; exact hab.symm))
    convert h using 1
    funext x
    by_cases hx : x ∈ K
    · obtain he|he := hK x hx <;> simp [hx,q,he,hab.symm]
    · simp [hx]
  · exact stay p rotate hp S (fun x y hx ha _ he => cl x y hx ha he.symm)

private theorem positive {m} {d : D m} (hc : close d) : cost d ≠ 0 := by
  obtain ⟨p,hp⟩ := hc
  intro hz
  have none : ∀ x y, adj x y = true → d x ≠ d y := by
    simp only [cost,Finset.card_eq_zero,Finset.filter_eq_empty_iff] at hz
    exact fun x y h eq => @hz (x,y) (Finset.mem_univ _) ⟨h,eq⟩
  have good (x : V m) : d x = p x.1 := by
    by_contra hn
    have hx : x ∈ bad p d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
    have sub : near (m:=m) (p.symm (d x)) x.2.1 ⊆ bad p d := by
      intro y hy
      by_contra he
      have ⟨h,_,eq,_⟩ := hit_edge hx (Finset.mem_sdiff.mpr ⟨hy,he⟩)
      exact none x y h eq
    have := Finset.card_le_card sub
    rw [near_card] at this; omega
  exact none (0,0,0) (0,1,0) (decide_eq_true (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    ((good (0,0,0)).trans (good (0,1,0)).symm)

private theorem lower {m B} (e : D m) (hz : cost e = 0) (h : reach B (fun x => x.1) e) :
    4*(m+1)^2 ≤ B := by
  by_contra! hB
  apply positive (d:=e) _ hz
  clear hz
  induction h with
  | refl => exact ⟨Equiv.refl _,by simp [bad]⟩
  | tail _ edge ih => exact preserved ih edge.1 (lt_of_le_of_lt edge.2 hB)

end PEqualNP.Outside.L_lib_25475

theorem PEqualNP.Outside.L_lib_25475 : (∀ (m : ℕ),
  let A : Fin 3 × Fin 3 × Fin (m + 1) → Fin 3 × Fin 3 × Fin (m + 1) → Bool := fun x y =>
    decide ((x.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1) ∨
      (x = (0, 0, 0) ∧ y = (0, 1, 0)) ∨ (x = (0, 1, 0) ∧ y = (0, 0, 0)))
  let f : (Fin 3 × Fin 3 × Fin (m + 1) → Fin 3) → ℕ := fun d =>
    (Finset.univ.filter (fun e : (Fin 3 × Fin 3 × Fin (m + 1)) × (Fin 3 × Fin 3 × Fin (m + 1)) =>
      A e.1 e.2 = true ∧ d e.1 = d e.2)).card
  let step : (Fin 3 × Fin 3 × Fin (m + 1) → Fin 3) → (Fin 3 × Fin 3 × Fin (m + 1) → Fin 3) → Prop :=
    fun d d' =>
      (∃ (v : Fin 3 × Fin 3 × Fin (m + 1)) (a : Fin 3), d' = fun z => if z = v then a else d z) ∨
      (∃ (a b : Fin 3) (K : Finset (Fin 3 × Fin 3 × Fin (m + 1))), a ≠ b ∧
        (∀ x ∈ K, d x = a ∨ d x = b) ∧
        (∀ x y, A x y = true → x ∈ K → (d y = a ∨ d y = b) → d x ≠ d y → y ∈ K) ∧
        d' = fun z => if z ∈ K then (if d z = a then b else a) else d z) ∨
      (∃ S : Finset (Fin 3 × Fin 3 × Fin (m + 1)),
        (∀ x y, x ∈ S → A x y = true → d y = d x + 1 → y ∈ S) ∧
        d' = fun z => if z ∈ S then d z + 1 else d z)
  IsLeast {B : ℕ | ∃ e : Fin 3 × Fin 3 × Fin (m + 1) → Fin 3, f e = 0 ∧
      Relation.ReflTransGen (fun d d' => step d d' ∧ f d' ≤ B) (fun x => x.1) e}
    (4 * (m + 1) ^ 2)) := by
  intro m
  change IsLeast {B | ∃ e : L_lib_25475.D m, L_lib_25475.cost e = 0 ∧
    L_lib_25475.reach B (fun x => x.1) e} _
  exact ⟨L_lib_25475.upper m,fun _ ⟨e,hz,h⟩ => L_lib_25475.lower e hz h⟩
