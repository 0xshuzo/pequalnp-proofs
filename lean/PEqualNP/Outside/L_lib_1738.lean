import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1738

open Finset

abbrev Mask (p : Nat) := Finset (Fin p)
abbrev Idl {p} (r : Fin p → Fin p → Prop) (X : Mask p) :=
  ∀ i j, r i j → j ∈ X → i ∈ X
abbrev Hit {p} (r : Fin p → Fin p → Prop) (Q : Finset (Mask p)) :=
  ∀ A B : Mask p, (∀ i ∈ A, ∀ j ∈ B, r i j) → ∃ X ∈ Q, A ⊆ X ∧ Disjoint B X
abbrev Chain {p} (r : Fin p → Fin p → Prop) (A : Mask p) :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → r i j ∨ r j i

noncomputable def height {p} (r : Fin p → Fin p → Prop) : Nat := by
  classical
  exact univ.sup (fun A : Mask p => if Chain r A then A.card else 0)

theorem sizeTest {p} (r : Fin p → Fin p → Prop) (irr : ∀ i, ¬ r i i)
    (tr : ∀ i j t, r i j → r j t → r i t) (k : Nat) :
    (∃ Q : Finset (Mask p), Q.card ≤ k ∧ (∀ X ∈ Q, Idl r X) ∧ Hit r Q) ↔
      height r + 1 ≤ k := by
  classical
  let ht := univ.sup (fun A : Mask p => if Chain r A then A.card else 0)
  change _ ↔ ht + 1 ≤ k
  constructor
  · rintro ⟨Q, sz, _, hit⟩
    obtain ⟨E, hE, disE⟩ := hit ∅ univ (by simp)
    have bound (A : Mask p) (hc : Chain r A) : A.card + 1 ≤ Q.card := by
      have get (i : Fin p) : ∃ X ∈ Q, i ∈ X ∧ ∀ j, r i j → j ∉ X := by
        obtain ⟨X,h,sub,dis⟩ := hit {i} (univ.filter (r i)) (by simp)
        exact ⟨X,h,sub (by simp),fun j hj => disjoint_left.mp dis (by simpa using hj)⟩
      choose f hf inc exc using get
      have hj : Set.InjOn f A := by
        intro i hi j hj eq
        by_contra ne
        rcases hc i hi j hj ne with h|h
        · exact exc i j h (eq.symm ▸ inc j)
        · exact exc j i h (eq ▸ inc i)
      have off : E ∉ A.image f := by
        rintro h
        obtain ⟨i,_,ei⟩ := mem_image.mp h
        exact disjoint_left.mp disE.2 (mem_univ i) (ei ▸ inc i)
      have sub : insert E (A.image f) ⊆ Q := by
        simpa [insert_subset_iff, image_subset_iff] using And.intro hE (fun i (_ : i ∈ A) => hf i)
      simpa [card_insert_of_notMem off, card_image_of_injOn hj] using card_le_card sub
    have hpos : 0 < Q.card := card_pos.mpr ⟨E,hE⟩
    have small : ht ≤ Q.card - 1 := by
      apply Finset.sup_le
      intro A _
      split_ifs with h
      · have := bound A h; omega
      · omega
    omega
  · intro hk
    let score (i : Fin p) (A : Mask p) := if Chain r A ∧ ∀ j ∈ A, r j i then A.card else 0
    let rank (i : Fin p) := univ.sup (score i)
    have grow (i : Fin p) : ∃ A : Mask p, Chain r A ∧ (∀ j ∈ A, r j i) ∧ rank i = A.card := by
      obtain ⟨A,_,eq⟩ := exists_mem_eq_sup (univ : Finset (Mask p)) univ_nonempty (score i)
      change rank i = score i A at eq
      unfold score at eq
      split_ifs at eq with h
      · exact ⟨A,h.1,h.2,eq⟩
      · exact ⟨∅,by simp [Chain],by simp,by simpa using eq⟩
    have extend {i} {A : Mask p} (hc : Chain r A) (hb : ∀ j ∈ A, r j i) :
        Chain r (insert i A) := by
      intro x hx y hy ne
      rcases mem_insert.mp hx with ex|hx'
      · subst x
        exact Or.inr (hb _ ((mem_insert.mp hy).resolve_left (Ne.symm ne)))
      · rcases mem_insert.mp hy with ey|hy'
        · subst y; exact Or.inl (hb _ hx')
        · exact hc _ hx' _ hy' ne
    have mono {i j} (h : r i j) : rank i < rank j := by
      obtain ⟨A,hc,hb,eq⟩ := grow i
      have ok : ∀ x ∈ insert i A, r x j := by
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact h
        · exact tr _ _ _ (hb _ hx) h
      have le : score j (insert i A) ≤ rank j := le_sup (mem_univ _)
      rw [show score j (insert i A) = A.card+1 by
        unfold score
        rw [if_pos ⟨extend hc hb,ok⟩,card_insert_of_notMem (fun hi => irr i (hb i hi))]] at le
      omega
    have maxr (i) : rank i < ht := by
      obtain ⟨A,hc,hb,eq⟩ := grow i
      have le : (if Chain r (insert i A) then (insert i A).card else 0) ≤ ht :=
        le_sup (f := fun S : Mask p => if Chain r S then S.card else 0) (mem_univ _)
      rw [if_pos (extend hc hb),card_insert_of_notMem (fun hi => irr i (hb i hi))] at le
      omega
    let cut (t : Nat) := univ.filter (fun i => rank i < t)
    refine ⟨(range (ht+1)).image cut, (card_image_le.trans (by simpa using hk)), ?_, ?_⟩
    · intro X h
      obtain ⟨t,_,rfl⟩ := mem_image.mp h
      intro i j hij hj
      exact mem_filter.mpr ⟨mem_univ _,(mono hij).trans (mem_filter.mp hj).2⟩
    · intro A B sep
      let t := A.sup (fun i => rank i + 1)
      have le : t ≤ ht := Finset.sup_le (fun i _ => maxr i)
      refine ⟨cut t, mem_image.mpr ⟨t,mem_range.mpr (by omega),rfl⟩,?_,?_⟩
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _,le_sup (f := fun j => rank j + 1) hi⟩
      · apply disjoint_left.mpr
        intro j hj inC
        have h : t ≤ rank j := Finset.sup_le (fun i hi => mono (sep i hi j hj))
        exact (not_lt_of_ge h) (mem_filter.mp inC).2

abbrev Cov {n} (G : Finset (Fin n × Fin n)) (C : Mask n) :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
abbrev Best {n} (G : Finset (Fin n × Fin n)) (w : Fin n → Nat) (C : Mask n) :=
  Cov G C ∧ ∀ T, Cov G T → C.sum w ≤ T.sum w
noncomputable def readMask {p n} (s : Fin p → Fin n) (C : Mask n) : Mask p :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun i => s i ∉ C)
noncomputable def fiber {p n} (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
    (s : Fin p → Fin n) (X : Mask p) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun C : Mask n => Cov G C ∧ readMask s C = X ∧ ∀ T, Cov G T → C.sum w ≤ T.sum w)
def Host {p} (a : Fin p → Nat) (m : Mask p → Nat) (cap : Option Nat) :=
  ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat) (S : Mask n),
    cap.elim True (fun t => n ≤ t) ∧ Function.Injective s ∧ (∀ i, w (s i) = a i ∧ s i ∈ S) ∧
    (∀ e ∈ G, e.1 < e.2 ∧ (e.1 ∈ S ↔ e.2 ∉ S)) ∧ ∀ X, (fiber G w s X).card = m X
theorem memFib {p n G w} {s : Fin p → Fin n} {X C} :
    C ∈ fiber G w s X ↔ Best G w C ∧ readMask s C = X := by
  simp only [fiber,mem_filter,mem_univ,true_and,Best]
  tauto
theorem read_mem {p n} {s : Fin p → Fin n} {C i} : i ∈ readMask s C ↔ s i ∉ C := by
  simp [readMask]

def flip {n} (S Z : Mask n) := univ.filter (fun i => if i ∈ S then i ∉ Z else i ∈ Z)
theorem flipMem {n} {S Z : Mask n} {i} : i ∈ flip S Z ↔ (if i ∈ S then i ∉ Z else i ∈ Z) := by
  simp [flip]
theorem flipInv {n} (S Z : Mask n) : flip S (flip S Z) = Z := by
  ext i
  by_cases h : i ∈ S <;> simp [flipMem,h]
theorem lattice {n} {G : Finset (Fin n × Fin n)} {S Z W : Mask n} {w : Fin n → Nat}
    (side : ∀ e ∈ G, e.1 ∈ S ↔ e.2 ∉ S)
    (z : Best G w (flip S Z)) (u : Best G w (flip S W)) :
    Best G w (flip S (Z ∪ W)) ∧ Best G w (flip S (Z ∩ W)) := by
  have cov (e) (he : e ∈ G) :=
    And.intro (z.1 e he) (u.1 e he)
  have step (e) (he : e ∈ G) :
      (e.1 ∈ flip S (Z ∪ W) ∨ e.2 ∈ flip S (Z ∪ W)) ∧
      (e.1 ∈ flip S (Z ∩ W) ∨ e.2 ∈ flip S (Z ∩ W)) := by
    have h := cov e he
    have b := side e he
    by_cases x : e.1 ∈ S <;> by_cases y : e.2 ∈ S <;>
      simp only [flipMem,x,y,ite_true,ite_false,mem_union,mem_inter] at * <;> tauto
  have cu : Cov G (flip S (Z ∪ W)) := fun e he => (step e he).1
  have ci : Cov G (flip S (Z ∩ W)) := fun e he => (step e he).2
  have eq : (flip S (Z ∪ W)).sum w + (flip S (Z ∩ W)).sum w =
      (flip S Z).sum w + (flip S W).sum w := by
    simp only [flip,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases l : i ∈ S <;> by_cases v : i ∈ Z <;> by_cases t : i ∈ W <;> simp [l,v,t]
  have h1 := z.2 _ cu
  have h2 := u.2 _ ci
  exact ⟨⟨cu,fun T h => by have := z.2 T h; omega⟩,⟨ci,fun T h => by have := u.2 T h; omega⟩⟩

theorem leastRow {n} (R : Mask n → Prop) (ex : ∃ Z,R Z)
    (meet : ∀ Z W,R Z → R W → R (Z ∩ W)) : ∃ Z,R Z ∧ ∀ W,R W → Z ⊆ W := by
  classical
  let f (k : Nat) := ∃ Z,R Z ∧ Z.card = k
  have h : ∃ k,f k := by obtain ⟨Z,ok⟩ := ex; exact ⟨_,Z,ok,rfl⟩
  obtain ⟨Z,ok,eq⟩ := Nat.find_spec h
  refine ⟨Z,ok,fun W hw => ?_⟩
  have b := Nat.find_min' h (show f (Z ∩ W).card from ⟨_,meet _ _ ok hw,rfl⟩)
  rw [← eq] at b
  exact (eq_of_subset_of_card_le (inter_subset_left : Z ∩ W ⊆ Z) b) ▸
    (inter_subset_right : Z ∩ W ⊆ W)

theorem certified {p a m} {r : Fin p → Fin p → Prop} {Q} (hit : Hit r Q)
    (tr : ∀ i j t,r i j → r j t → r i t)
    (host : Host a m none) (supp : ∀ X,0 < m X ↔ Idl r X)
    (one : ∀ X ∈ Q,m X = 1) (X) (ideal : Idl r X) : m X = 1 := by
  classical
  obtain ⟨n,G,s,w,S,_,_,ports,edges,cnt⟩ := host
  let R (Z : Mask n) := Best G w (flip S Z)
  have lat {Z W} (z : R Z) (u : R W) : R (Z ∪ W) ∧ R (Z ∩ W) :=
    lattice (fun e he => (edges e he).2) z u
  have vis (Z : Mask n) (i) : i ∈ readMask s (flip S Z) ↔ s i ∈ Z := by
    simp [read_mem,flipMem,(ports i).2]
  have row (Y) (ok : Idl r Y) : ∃ Z,R Z ∧ readMask s (flip S Z) = Y := by
    have h := (supp Y).mpr ok
    rw [← cnt,card_pos] at h
    obtain ⟨C,hC⟩ := h
    exact ⟨flip S C,by simpa [R,flipInv] using (memFib.mp hC).1,
      by simpa [flipInv] using (memFib.mp hC).2⟩
  rw [← cnt,card_eq_one]
  obtain ⟨Z,z,hz⟩ := row X ideal
  refine ⟨flip S Z,eq_singleton_iff_unique_mem.mpr ⟨memFib.mpr ⟨z,hz⟩,?_⟩⟩
  intro C hc
  let W := flip S C
  have wc : flip S W = C := flipInv _ _
  have wR : R W := by change Best G w (flip S W); rw [wc]; exact (memFib.mp hc).1
  have hw : readMask s (flip S W) = X := wc.symm ▸ (memFib.mp hc).2
  suffices eq : W = Z by rw [← wc,eq]
  ext d
  by_contra diff
  have varying : (∃ V,R V ∧ d ∈ V) ∧ ∃ V,R V ∧ d ∉ V := by
    by_cases hd : d ∈ W
    · exact ⟨⟨_,wR,hd⟩,⟨_,z,fun v => diff (iff_of_true hd v)⟩⟩
    · exact ⟨⟨_,z,by by_contra no; exact diff (iff_of_false hd no)⟩,⟨_,wR,hd⟩⟩
  obtain ⟨L,⟨l,dl⟩,low⟩ := leastRow (fun V => R V ∧ d ∈ V) varying.1
    (fun _ _ h j => ⟨(lat h.1 j.1).2,mem_inter.mpr ⟨h.2,j.2⟩⟩)
  obtain ⟨U,⟨u,du⟩,up'⟩ := leastRow (fun V => R Vᶜ ∧ d ∉ Vᶜ)
    (by obtain ⟨V,h⟩ := varying.2; exact ⟨Vᶜ,by simpa using h⟩)
    (fun _ _ h j => by simpa using And.intro (lat h.1 j.1).1 (not_or.mpr ⟨h.2,j.2⟩ : ¬ (_ ∨ _)))
  have up {V} (v : R V) (dv : d ∉ V) : V ⊆ Uᶜ := by
    have hh := up' Vᶜ (by simpa using And.intro v dv)
    intro x hx
    exact mem_compl.mpr (fun xu => mem_compl.mp (hh xu) hx)
  let A := readMask s (flip S L)
  let B := (readMask s (flip S Uᶜ))ᶜ
  have sep (i) (hi : i ∈ A) (j) (hj : j ∈ B) : r i j := by
    let Y := univ.filter (fun t => t = j ∨ r t j)
    obtain ⟨V,v,hv⟩ := row Y (by
      intro x y h hy
      rcases (mem_filter.mp hy).2 with rfl|t
      · exact mem_filter.mpr ⟨mem_univ _,Or.inr h⟩
      · exact mem_filter.mpr ⟨mem_univ _,Or.inr (tr _ _ _ h t)⟩)
    have jv := (vis V j).mp (hv.symm ▸ (show j ∈ Y by simp [Y]))
    have dv : d ∈ V := by
      by_contra no
      exact mem_compl.mp hj ((vis _ j).mpr (up v no jv))
    have iy : i ∈ Y := hv ▸ (vis V i).mpr (low V ⟨v,dv⟩ ((vis L i).mp hi))
    rcases (mem_filter.mp iy).2 with eq|h
    · subst j
      have agree {T} (rt : R T) : d ∈ T ↔ s i ∈ T :=
        ⟨fun dt => low T ⟨rt,dt⟩ ((vis L i).mp hi),fun it => by
          by_contra no; exact mem_compl.mp hj ((vis _ i).mpr (up rt no it))⟩
      exact (diff ((agree wR).trans (((vis W i).symm.trans (by rw [hw,← hz])).trans
        ((vis Z i).trans (agree z).symm)))).elim
    · exact h
  obtain ⟨Y,hy,sub,dis⟩ := hit A B sep
  have yy : 0 < m Y := by rw [one Y hy]; decide
  obtain ⟨V,v,hv⟩ := row Y ((supp Y).mp yy)
  have fiber1 : flip S (V ∪ L) ∈ fiber G w s Y := by
    refine memFib.mpr ⟨(lat v l).1,?_⟩
    ext i
    rw [vis,mem_union,← vis V, hv,← vis L]
    exact or_iff_left_of_imp (fun h => sub h)
  have fiber2 : flip S (V ∩ Uᶜ) ∈ fiber G w s Y := by
    refine memFib.mpr ⟨(lat v u).2,?_⟩
    ext i
    rw [vis,mem_inter,← vis V,hv,← vis]
    exact and_iff_left_of_imp (fun h => by by_contra no; exact disjoint_left.mp dis (mem_compl.mpr no) h)
  obtain ⟨T,ht⟩ := card_eq_one.mp ((cnt Y).trans (one Y hy))
  rw [ht,mem_singleton] at fiber1 fiber2
  have eq := congrArg (flip S) (fiber1.trans fiber2.symm)
  simp only [flipInv] at eq
  exact du (mem_inter.mp (eq ▸ mem_union_right V dl)).2

section
variable {D : Type} {n : Nat} (e : D ⊕ D ≃ Fin n)

noncomputable def graph (rel : D → D → Prop) : Finset (Fin n × Fin n) := by
  classical
  exact univ.filter (fun t => ∃ i j, rel i j ∧ t = (e (.inl i),e (.inr j)))
theorem graphMem (rel : D → D → Prop) {t} (h : t ∈ graph e rel) :
    ∃ i j, rel i j ∧ t = (e (.inl i),e (.inr j)) := by
  simpa [graph] using h
theorem coverGraph (rel : D → D → Prop) (C : Mask n) :
    Cov (graph e rel) C ↔ ∀ i j, rel i j → e (.inl i) ∈ C ∨ e (.inr j) ∈ C := by
  classical
  constructor
  · intro h i j ij
    exact h _ (mem_filter.mpr ⟨mem_univ _,i,j,ij,rfl⟩)
  · intro h t ht
    obtain ⟨i,j,ij,rfl⟩ := (mem_filter.mp ht).2
    exact h i j ij
noncomputable def pack (P : D → Prop) : Mask n := by
  classical
  exact univ.filter (fun t => (e.symm t).elim (fun i => ¬ P i) P)
theorem packL (P : D → Prop) (i : D) : e (.inl i) ∈ pack e P ↔ ¬ P i := by simp [pack]
theorem packR (P : D → Prop) (i : D) : e (.inr i) ∈ pack e P ↔ P i := by simp [pack]
def price (v : D → Nat) (x : Fin n) := (e.symm x).elim v v
theorem packCost [Fintype D] (P : D → Prop) (v : D → Nat) : (pack e P).sum (price e v) = ∑ i,v i := by
  classical
  rw [pack,sum_filter,← e.sum_comp,Fintype.sum_sum_type,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : P i <;> simp [price,h]
theorem packCov (rel : D → D → Prop) (P : D → Prop) :
    Cov (graph e rel) (pack e P) ↔ ∀ i j, rel i j → P i → P j := by
  rw [coverGraph]
  simp only [packL,packR]
  classical
  simp only [Classical.or_iff_not_imp_left,not_not]
theorem packOpt [Fintype D] (rel : D → D → Prop) (diag : ∀ i,rel i i) (v : D → Nat) (pos : ∀ i,0 < v i)
    (C : Mask n) : Best (graph e rel) (price e v) C ↔
      ∃ P : D → Prop, (∀ i j,rel i j → P i → P j) ∧ C = pack e P := by
  classical
  let sel (H : Mask n) (i : D) := e (.inr i) ∈ H
  have sub (H) (h : Cov (graph e rel) H) : pack e (sel H) ⊆ H := by
    intro t ht
    obtain ⟨x,rfl⟩ := e.surjective t
    cases x with
    | inl i => exact ((coverGraph e rel H).mp h i i (diag i)).resolve_right ((packL e _ i).mp ht)
    | inr i => exact (packR e _ i).mp ht
  have lower (H) (h : Cov (graph e rel) H) : (∑ i,v i) ≤ H.sum (price e v) := by
    rw [← packCost e (sel H) v]
    exact sum_le_sum_of_subset_of_nonneg (sub H h) (by intros; omega)
  constructor
  · intro best
    have upper := best.2 _ ((packCov e rel (fun _ => False)).mpr (by tauto))
    rw [packCost] at upper
    have eq : C = pack e (sel C) := by
      apply Subset.antisymm _ (sub C best.1)
      intro x hx
      by_contra no
      have pv : 0 < price e v x := by
        obtain ⟨i|i,rfl⟩ := e.surjective x <;> simpa [price] using pos i
      have h := sum_lt_sum_of_subset (sub C best.1) hx no pv (fun _ _ _ => Nat.zero_le _)
      rw [packCost] at h
      exact (not_lt_of_ge upper) h
    exact ⟨_,(packCov e rel _).mp (eq ▸ best.1),eq⟩
  · rintro ⟨P,closed,rfl⟩
    exact ⟨(packCov e rel _).mpr closed,fun H h => (packCost e P v) ▸ lower H h⟩
end

def link {p} (r : Fin p → Fin p → Prop) (A B : Mask p) :
    Option (Fin p) → Option (Fin p) → Prop
  | none, none => True
  | some j, some i => i = j ∨ r i j
  | none, some i => i ∈ A
  | some j, none => j ∈ B
def state {p} (X : Mask p) (b : Bool) : Option (Fin p) → Prop
  | none => b = true
  | some i => i ∈ X
theorem closedState {p} (r : Fin p → Fin p → Prop) (A B X : Mask p) (b : Bool) :
    (∀ i j,link r A B i j → state X b i → state X b j) ↔
    Idl r X ∧ (b = true → A ⊆ X) ∧ (b = false → Disjoint B X) := by
  constructor
  · intro h
    refine ⟨fun i j hij => h (some j) (some i) (Or.inr hij),fun hb i hi => h none (some i) hi hb,?_⟩
    intro hb
    exact disjoint_left.mpr (fun i hi hx => Bool.noConfusion (hb.symm.trans (h (some i) none hi hx)))
  · rintro ⟨idl,on,off⟩ ( _ | j) ( _ | i) h hj
    · exact hj
    · exact on hj h
    · cases b
      · exact (disjoint_left.mp (off rfl) h hj).elim
      · rfl
    · rcases h with rfl|ij
      · exact hj
      · exact idl i j ij hj

theorem counter {p} {a : Fin p → Nat} (pos : ∀ i,0 < a i) {r : Fin p → Fin p → Prop}
    (irr : ∀ i,¬ r i i) (tr : ∀ i j t,r i j → r j t → r i t)
    {Q : Finset (Mask p)} (valid : ∀ X ∈ Q, Idl r X) (miss : ¬ Hit r Q) :
    ∃ m, Host a m (some (2*(p+1))) ∧ (∀ X,0 < m X ↔ Idl r X) ∧
      (∀ X ∈ Q,m X = 1) ∧ (∀ X,m X ≤ 2) ∧ ∃ X,m X = 2 := by
  classical
  unfold Hit at miss
  push Not at miss
  obtain ⟨A,B,sep,bad⟩ := miss
  let D := Option (Fin p)
  let n := (p+1)+(p+1)
  let f := (finSuccEquiv p).symm
  let e : D ⊕ D ≃ Fin n := (Equiv.sumCongr f f).trans finSumFinEquiv
  let v : D → Nat := fun x => x.elim 1 a
  let g := link r A B
  let s (i : Fin p) := e (.inl (some i))
  let S : Mask n := univ.filter (fun x => (e.symm x).isLeft)
  let opts (X : Mask p) := univ.filter (fun b : Bool =>
    Idl r X ∧ (b = true → A ⊆ X) ∧ (b = false → Disjoint B X))
  let m (X : Mask p) := (opts X).card
  have diag (x : D) : g x x := by cases x <;> simp [g,link]
  have pv (x : D) : 0 < v x := by cases x with
    | none => exact Nat.zero_lt_one
    | some i => exact pos i
  have cnt (X : Mask p) : (fiber (graph e g) (price e v) s X).card = m X := by
    let cv (b : Bool) := pack e (state X b)
    have inj : Function.Injective cv := by
      intro b c eq
      have h : (b = true) ↔ (c = true) :=
        (packR e (state X b) none).symm.trans ((by rw [eq]) :
          e (.inr none) ∈ cv b ↔ e (.inr none) ∈ cv c) |>.trans (packR e (state X c) none)
      cases b <;> cases c <;> simp_all
    have eq : fiber (graph e g) (price e v) s X = (opts X).image cv := by
      ext C
      constructor
      · intro h
        obtain ⟨best,hx⟩ := memFib.mp h
        obtain ⟨P,cl,rfl⟩ := (packOpt e g diag v pv C).mp best
        let b := decide (P none)
        have eqP : P = state X b := by
          funext i
          apply propext
          cases i with
          | none => simp [state,b]
          | some j =>
            have h := (read_mem (s := s) (C := pack e P) (i := j))
            rw [hx] at h
            simpa [s,packL,state] using h.symm
        exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, (closedState r A B X b).mp (eqP ▸ cl)⟩,
          congrArg (pack e) eqP.symm⟩
      · intro h
        obtain ⟨b,hb,rfl⟩ := mem_image.mp h
        refine memFib.mpr ⟨(packOpt e g diag v pv _).mpr ⟨_,(closedState r A B X b).mpr (mem_filter.mp hb).2,rfl⟩,?_⟩
        ext i
        simp [read_mem,s,cv,packL,state]
    rw [eq,card_image_of_injective _ inj]
  have two (X : Mask p) (ok : Idl r X) (sub : A ⊆ X) (dis : Disjoint B X) : m X = 2 := by
    have h : opts X = univ := by
      apply eq_univ_of_forall
      intro b; exact mem_filter.mpr ⟨mem_univ _,ok,fun _ => sub,fun _ => dis⟩
    simp [m,h]
  have either (X : Mask p) (ok : Idl r X) : A ⊆ X ∨ Disjoint B X := by
    by_cases h : Disjoint B X
    · exact Or.inr h
    · obtain ⟨j,hj,hx⟩ := not_disjoint_iff.mp h
      exact Or.inl (fun i hi => ok i j (sep i hi j hj) hx)
  refine ⟨m,⟨n,graph e g,s,price e v,S,by change n ≤ 2*(p+1); dsimp [n]; omega,
    fun i j h => Option.some.inj (Sum.inl.inj (e.injective h)),?_,?_,cnt⟩,?_,?_,?_,?_⟩
  · intro i
    simp [s,price,v,S]
  · intro t ht
    obtain ⟨i,j,_,rfl⟩ := graphMem e g ht
    refine ⟨?_,by simp [S]⟩
    change (f i).castAdd (p+1) < Fin.natAdd (p+1) (f j)
    change (f i).val < (p+1) + (f j).val
    omega
  · intro X
    change 0 < (opts X).card ↔ _
    rw [card_pos]
    constructor
    · rintro ⟨b,h⟩; exact (mem_filter.mp h).2.1
    · intro ok
      rcases either X ok with sub|dis
      · exact ⟨true,mem_filter.mpr ⟨mem_univ _,ok,fun _ => sub,by simp⟩⟩
      · exact ⟨false,mem_filter.mpr ⟨mem_univ _,ok,by simp,fun _ => dis⟩⟩
  · intro X hx
    have ok := valid X hx
    rcases either X ok with sub|dis
    · have nd := bad X hx sub
      have eq : opts X = {true} := by
        ext b; cases b <;> simp only [opts,mem_filter,mem_univ,true_and,mem_singleton] <;> simp_all
        exact ok
      simp [m,eq]
    · have ns : ¬ A ⊆ X := fun h => bad X hx h dis
      have eq : opts X = {false} := by
        ext b; cases b <;> simp only [opts,mem_filter,mem_univ,true_and,mem_singleton] <;> simp_all
        exact ok
      simp [m,eq]
  · intro X; exact (card_le_univ (opts X)).trans_eq (by decide)
  · let X := univ.filter (fun i => ∃ j ∈ A,i = j ∨ r i j)
    refine ⟨X,two X ?_ ?_ ?_⟩
    · intro i j ij hj
      obtain ⟨t,ht,eq|jt⟩ := (mem_filter.mp hj).2
      · exact mem_filter.mpr ⟨mem_univ _,t,ht,Or.inr (eq ▸ ij)⟩
      · exact mem_filter.mpr ⟨mem_univ _,t,ht,Or.inr (tr _ _ _ ij jt)⟩
    · intro i hi; exact mem_filter.mpr ⟨mem_univ _,i,hi,Or.inl rfl⟩
    · apply disjoint_left.mpr
      intro j hj hx
      obtain ⟨i,hi,eq|ji⟩ := (mem_filter.mp hx).2
      · subst j; exact irr i (sep i hi i hj)
      · exact irr i (tr _ _ _ (sep i hi j hj) ji)

abbrev Cert {p} (a : Fin p → Nat) (r : Fin p → Fin p → Prop) (Q : Finset (Mask p)) :=
  ∀ m, Host a m none → (∀ X,0 < m X ↔ Idl r X) → (∀ X ∈ Q,m X = 1) →
    ∀ X,Idl r X → m X = 1
theorem criterion {p} {a : Fin p → Nat} (pos : ∀ i,0 < a i) {r : Fin p → Fin p → Prop}
    (irr : ∀ i,¬ r i i) (tr : ∀ i j t,r i j → r j t → r i t)
    {Q} (valid : ∀ X ∈ Q, Idl r X) : Cert a r Q ↔ Hit r Q := by
  constructor
  · intro cert
    by_contra miss
    obtain ⟨m,⟨n,G,s,w,S,_,h⟩,supp,one,_,X,two⟩ := counter pos irr tr valid miss
    have z := cert m ⟨n,G,s,w,S,trivial,h⟩ supp one X ((supp X).mp (by omega))
    omega
  · exact fun hit m host supp one X ok => certified hit tr host supp one X ok

end PEqualNP.Outside.L_lib_1738

open PEqualNP.Outside.L_lib_1738 in

theorem PEqualNP.Outside.L_lib_1738 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p : Nat) (a : Fin p → Nat), (∀ i, 0 < a i) →
let V := Fin p
let Mask := Finset V
let host := fun (m : Mask → Nat) (cap : Option Nat) =>
  ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : V → Fin n)
    (w : Fin n → Nat) (shore : Finset (Fin n)),
    cap.elim True (fun t => n ≤ t) ∧ Function.Injective s ∧
    (∀ i, w (s i) = a i ∧ s i ∈ shore) ∧
    (∀ e ∈ G, e.1 < e.2 ∧ (e.1 ∈ shore ↔ e.2 ∉ shore)) ∧
    ∀ X : Mask,
      let cover := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      (Finset.univ.filter (fun C : Finset (Fin n) =>
        cover C ∧ Finset.univ.filter (fun i => s i ∉ C) = X ∧
        ∀ T, cover T → C.sum w ≤ T.sum w)).card = m X
let ideal := fun (r : V → V → Prop) (X : Mask) =>
  ∀ i j : V, r i j → j ∈ X → i ∈ X
let hits := fun (r : V → V → Prop) (Q : Finset Mask) =>
  ∀ A B : Mask, (∀ i ∈ A, ∀ j ∈ B, r i j) → ∃ X ∈ Q, A ⊆ X ∧ Disjoint B X
∀ r : V → V → Prop, (∀ i, ¬ r i i) →
(∀ i j t, r i j → r j t → r i t) →
let height := Finset.univ.sup (fun A : Mask =>
  if ∀ i ∈ A, ∀ j ∈ A, i ≠ j → r i j ∨ r j i then A.card else 0)
let certifies := fun (Q : Finset Mask) =>
  ∀ m : Mask → Nat, host m none → (∀ X, 0 < m X ↔ ideal r X) →
    (∀ X ∈ Q, m X = 1) → ∀ X, ideal r X → m X = 1
(∀ Q : Finset Mask, (∀ X ∈ Q, ideal r X) → (certifies Q ↔ hits r Q)) ∧
(∀ k : Nat, (∃ Q : Finset Mask, Q.card ≤ k ∧ (∀ X ∈ Q, ideal r X) ∧
  certifies Q) ↔ height + 1 ≤ k) ∧
(∀ Q : Finset Mask, (∀ X ∈ Q, ideal r X) → ¬ hits r Q →
  ∃ m : Mask → Nat, host m (some (2*(p+1))) ∧
    (∀ X, 0 < m X ↔ ideal r X) ∧ (∀ X ∈ Q, m X = 1) ∧
    (∀ X, m X ≤ 2) ∧ ∃ X, m X = 2)) := by
  classical
  intro p a pos
  dsimp only
  intro r irr tr
  refine ⟨fun Q valid => criterion pos irr tr valid,?_,fun Q valid => counter pos irr tr valid⟩
  intro k
  calc
    _ ↔ ∃ Q : Finset (Mask p), Q.card ≤ k ∧ (∀ X ∈ Q, Idl r X) ∧ Hit r Q :=
      exists_congr (fun Q => and_congr_right (fun _ => ⟨fun ⟨h,c⟩ =>
        ⟨h,(criterion pos irr tr h).mp c⟩,fun ⟨h,c⟩ => ⟨h,(criterion pos irr tr h).mpr c⟩⟩))
    _ ↔ height r + 1 ≤ k := sizeTest r irr tr k
    _ ↔ _ := by unfold height; congr!
