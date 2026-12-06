import PEqualNP.Defs
import Mathlib.Combinatorics.Pigeonhole

namespace PEqualNP.Outside.L_lib_2814

open Finset

abbrev Bl := Fin 18
abbrev Side (n : ℕ) := Bl × Fin n
abbrev Cell (n : ℕ) := Side n × Side n
abbrev Vt (n : ℕ) := Fin (36*n+3)
abbrev Edge (n : ℕ) := {e : Vt n × Vt n // e.1 < e.2}

def idx {n : ℕ} (a : Side n) : ℕ := a.1.val*n+a.2.val

theorem bound {n : ℕ} (a : Side n) : idx a < 18*n := by
  have := Nat.mul_le_mul_right n (show a.1.val+1 ≤ 18 by omega)
  dsimp [idx]; nlinarith [a.2.isLt]

theorem idxInj {n : ℕ} : Function.Injective (@idx n) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  change a.val*n+i.val = b.val*n+j.val at h
  have eq : a.val = b.val := by
    rcases lt_trichotomy a.val b.val with hab|hab|hab
    · have := Nat.mul_le_mul_right n (show a.val+1 ≤ b.val by omega)
      nlinarith [i.isLt]
    · exact hab
    · have := Nat.mul_le_mul_right n (show b.val+1 ≤ a.val by omega)
      nlinarith [j.isLt]
  exact Prod.ext (Fin.ext eq) (Fin.ext (show i.val = j.val by rw [eq] at h; omega))

def left {n : ℕ} (a : Side n) : Vt n := ⟨idx a, by have := bound a; omega⟩
def right {n : ℕ} (a : Side n) : Vt n := ⟨18*n+idx a, by have := bound a; omega⟩
def edge {n : ℕ} (z : Cell n) : Edge n :=
  ⟨(left z.1, right z.2), by change idx z.1 < 18*n+idx z.2; have := bound z.1; omega⟩

theorem leftInj {n : ℕ} : Function.Injective (@left n) := fun _ _ h => idxInj (congrArg Fin.val h)
theorem rightInj {n : ℕ} : Function.Injective (@right n) := by
  intro a b h
  exact idxInj (Nat.add_left_cancel (congrArg Fin.val h))

def cells {n d : ℕ} (loc : Edge n ↪ Fin d) : Cell n ↪ Fin d where
  toFun z := loc (edge z)
  inj' := by
    intro a b h
    have hh := congrArg Subtype.val (loc.injective h)
    exact Prod.ext (leftInj (congrArg Prod.fst hh)) (rightInj (congrArg Prod.snd hh))

def tile {n : ℕ} (b : Bl × Bl) : Fin n × Fin n ↪ Cell n where
  toFun z := ((b.1,z.1),(b.2,z.2))
  inj' := fun _ _ h => Prod.ext (congrArg (fun t : Cell n => t.1.2) h)
    (congrArg (fun t : Cell n => t.2.2) h)

theorem board {n : ℕ} (hn : 0 < n) (red blue : Finset (Cell n))
    (hr : (18*n)^2 ≤ 3*red.card) (hb : (18*n)^2 ≤ 3*blue.card) :
    ∃ (b : Bl × Bl) (T : Finset (Fin n × Fin n)) (locks : Fin (2*n) → Cell n),
      n^2 ≤ 3*T.card ∧ (∀ z ∈ T, tile b z ∈ red) ∧
      (∀ i, locks i ∈ blue ∧ (locks i).1.1 ≠ b.1 ∧ (locks i).2.1 ≠ b.2) ∧
      Function.Injective (fun i => (locks i).1) := by
  classical
  let block := fun z : Cell n => (z.1.1,z.2.1)
  obtain ⟨b,-,big⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := red) (t := (univ : Finset (Bl × Bl))) (f := block) (n := (n^2-1)/3)
    (fun _ _ => mem_univ _) (by
      simp [Bl]; rw [mul_pow] at hr; have := Nat.pow_pos hn (n := 2); omega)
  let T := univ.filter fun z => tile b z ∈ red
  have tileEq : red.filter (fun z => block z = b) = T.map (tile b) := by
    ext z
    simp only [T, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨hz,h⟩
      have e : tile b (z.1.2,z.2.2) = z := by
        rw [← h]; rfl
      exact ⟨_, e.symm ▸ hz,e⟩
    · rintro ⟨y,hy,rfl⟩; exact ⟨hy,rfl⟩
  rw [tileEq, card_map] at big
  let good := blue.filter fun z => z.1.1 ≠ b.1 ∧ z.2.1 ≠ b.2
  let sides := good.image Prod.fst
  let A : Finset (Cell n) := (({b.1} : Finset Bl) ×ˢ (univ : Finset (Fin n))) ×ˢ univ
  let C : Finset (Cell n) := univ ×ˢ (({b.2} : Finset Bl) ×ˢ (univ : Finset (Fin n)))
  have cover : blue ⊆ (sides ×ˢ univ) ∪ A ∪ C := by
    intro z hz
    by_cases h : z.1.1 = b.1
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr
        ⟨mem_product.mpr ⟨mem_singleton.mpr h,mem_univ _⟩,mem_univ _⟩))
    by_cases k : z.2.1 = b.2
    · exact mem_union_right _ (mem_product.mpr
        ⟨mem_univ _,mem_product.mpr ⟨mem_singleton.mpr k,mem_univ _⟩⟩)
    have mem : z.1 ∈ sides := mem_image_of_mem _ (show z ∈ good by simp [good,h,k,hz])
    simp [mem]
  have hc := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  simp [A,C,Side,Bl] at hc
  have enough : 2*n ≤ Fintype.card ↥sides := by
    rw [Fintype.card_coe]
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_right h hn
    nlinarith
  let pick (i : Fin (2*n)) : ↥sides := (Fintype.equivFin ↥sides).symm (Fin.castLE enough i)
  have hp (i : Fin (2*n)) := mem_image.mp (pick i).property
  choose locks hl he using hp
  refine ⟨b,T,locks,by omega,fun z hz => (mem_filter.mp hz).2,?_,?_⟩
  · intro i; exact mem_filter.mp (hl i)
  · intro i j h
    change (locks i).1 = (locks j).1 at h
    rw [he,he] at h
    have h' := (Fintype.equivFin ↥sides).symm.injective (show pick i = pick j from Subtype.ext h)
    exact Fin.ext (congrArg (fun v : Fin (Fintype.card ↥sides) => v.val) h')

def ri {n : ℕ} (i : Fin n) : Fin (2*n) := ⟨i.val,by omega⟩
def ci {n : ℕ} (i : Fin n) : Fin (2*n) := ⟨n+i.val,by omega⟩
def tone {n : ℕ} (i : Fin (2*n)) : Fin 3 := if i.val < n then 0 else 1
def other {n : ℕ} (i : Fin (2*n)) : Fin 3 := if i.val < n then 1 else 0
def pin {n : ℕ} (q : Fin 3) : Vt n := ⟨36*n+q.val,by omega⟩

structure Layout (n : ℕ) where
  dataV : Fin (2*n) → Vt n
  auxV : Fin (2*n) → Vt n
  tip : Fin (2*n) → Vt n
  paint : (Fin (2*n) → Bool) → Vt n → Fin 3
  dataC : ∀ s k, paint s (dataV k) = if s k then 2 else tone k
  auxC : ∀ s k, paint s (auxV k) = if s k then tone k else 2
  tipC : ∀ s k, paint s (tip k) = 2
  pinC : ∀ s q, paint s (pin q) = q

def dataVertex {n : ℕ} (b : Bl × Bl) (i : Fin (2*n)) : Vt n :=
  if h : i.val < n then left (b.1,⟨i.val,h⟩) else right (b.2,⟨i.val-n,by omega⟩)

theorem dr {n : ℕ} (b : Bl × Bl) (i : Fin n) :
    dataVertex b (ri i) = left (b.1,i) := by simp [dataVertex,ri,i.isLt]

theorem dc {n : ℕ} (b : Bl × Bl) (i : Fin n) :
    dataVertex b (ci i) = right (b.2,i) := by simp [dataVertex,ci]

theorem sep {n : ℕ} (a b : Side n) : left a ≠ right b := by
  intro h; have hh := congrArg Fin.val h
  change idx a = 18*n+idx b at hh
  have := bound a; omega

noncomputable def layout {n : ℕ} (b : Bl × Bl) (l : Fin (2*n) → Cell n)
    (hl : ∀ k, (l k).1.1 ≠ b.1 ∧ (l k).2.1 ≠ b.2)
    (inj : Function.Injective (fun k => (l k).1)) : Layout n := by
  classical
  let dv := dataVertex (n := n) b
  let av := fun k => left (l k).1
  let tv := fun k => right (l k).2
  have ad (i j) : av i ≠ dv j := by
    dsimp [av,dv,dataVertex]; split
    · intro h; exact (hl i).1 (congrArg Prod.fst (leftInj h))
    · apply sep
  have td (i j) : tv i ≠ dv j := by
    dsimp [tv,dv,dataVertex]; split
    · exact (sep _ _).symm
    · intro h; exact (hl i).2 (congrArg Prod.fst (rightInj h))
  have di : Function.Injective dv := by
    intro i j h
    dsimp [dv,dataVertex] at h
    split at h <;> split at h
    · exact Fin.ext (congrArg (fun t : Side n => t.2.val) (leftInj h))
    · exact (sep _ _ h).elim
    · exact (sep _ _ h.symm).elim
    · have := congrArg (fun t : Side n => t.2.val) (rightInj h)
      dsimp at this; apply Fin.ext; omega
  have ai : Function.Injective av := fun _ _ h => inj (leftInj h)
  have lp (a : Side n) (q : Fin 3) : left a ≠ pin q := by
    intro h; have hh := congrArg Fin.val h
    change idx a = 36*n+q.val at hh; have := bound a; omega
  have rp (a : Side n) (q : Fin 3) : right a ≠ pin q := by
    intro h; have hh := congrArg Fin.val h
    change 18*n+idx a = 36*n+q.val at hh; have := bound a; omega
  have dp (i q) : dv i ≠ pin q := by dsimp [dv,dataVertex]; split <;> first | apply lp | apply rp
  let paint := fun (s : Fin (2*n) → Bool) (v : Vt n) =>
    if h : ∃ k, dv k = v then (if s h.choose then (2 : Fin 3) else tone h.choose)
    else if h : ∃ k, av k = v then (if s h.choose then tone h.choose else 2)
    else if v = pin 0 then 0 else if v = pin 1 then 1 else 2
  refine ⟨dv,av,tv,paint,?_,?_,?_,?_⟩
  · intro s k
    have h : ∃ j, dv j = dv k := ⟨k,rfl⟩
    simp only [paint,dite_eq_left h,di h.choose_spec]
  · intro s k
    have h : ∃ j, av j = av k := ⟨k,rfl⟩
    simp only [paint,not_exists.mpr (fun j => (ad k j).symm),dite_false,dite_eq_left h,ai h.choose_spec]
  · intro s k
    simp [paint,not_exists.mpr (fun j => (td k j).symm),
      not_exists.mpr (fun j => sep (l j).1 (l k).2),tv,av,rp]
  · intro s q
    have pi : Function.Injective (@pin n) := by
      intro i j h; exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
    simp only [paint,not_exists.mpr (fun j => dp j q),not_exists.mpr (fun j => lp (l j).1 q),
      dite_false,pi.eq_iff,av]
    fin_cases q <;> decide

def Apart {n : ℕ} (g : Layout n) (u v : Vt n) := ∀ s, g.paint s u ≠ g.paint s v

theorem three : ∀ a b v w : Fin 3, a ≠ b → v ≠ a → v ≠ b → w ≠ a → w ≠ b → v = w := by
  decide +kernel

theorem active {n : ℕ} (g : Layout n) (c : Vt n → Fin 3)
    (proper : ∀ u v, Apart g u v → c u ≠ c v) (k : Fin (2*n))
    (locked : c (g.auxV k) ≠ c (g.tip k)) : c (g.dataV k) = c (pin 2) := by
  have pal {a b : Fin 3} (h : a ≠ b) : c (pin a) ≠ c (pin b) :=
    proper _ _ (fun s => by simpa only [g.pinC] using h)
  have to2 : tone k ≠ 2 := by unfold tone; split <;> decide
  have ot2 : other k ≠ 2 := by unfold other; split <;> decide
  have toOt : tone k ≠ other k := by unfold tone other; split <;> simp_all
  have := to2.symm
  have := ot2.symm
  have tip := three _ _ _ _ (pal toOt)
    (proper (g.tip k) (pin (tone k)) (fun s => by simpa only [g.tipC,g.pinC] using to2.symm))
    (proper (g.tip k) (pin (other k)) (fun s => by simpa only [g.tipC,g.pinC] using ot2.symm))
    (pal to2.symm) (pal ot2.symm)
  have aux := three _ _ _ _ (pal ot2)
    (proper (g.auxV k) (pin (other k)) (fun s => by rw [g.auxC,g.pinC]; split <;> assumption))
    (tip ▸ locked : c (g.auxV k) ≠ c (pin 2)) (pal toOt) (pal to2)
  apply three _ _ _ _ (pal toOt) _ _ (pal to2.symm) (pal ot2.symm)
  · rw [← aux]; apply proper; intro s; rw [g.dataC,g.auxC]; split <;> simp_all
  · apply proper; intro s; rw [g.dataC,g.pinC]; split <;> simp_all

theorem fullProper {n : ℕ} (g : Layout n) (c : Vt n → Fin 3)
    (h : ∀ e : Edge n, Apart g e.val.1 e.val.2 → c e.val.1 ≠ c e.val.2) :
    ∀ u v, Apart g u v → c u ≠ c v := by
  intro u v ap
  rcases lt_trichotomy u v with uv|rfl|vu
  · exact h ⟨(u,v),uv⟩ ap
  · exact (ap (fun _ => false) rfl).elim
  · exact (h ⟨(v,u),vu⟩ (fun s => (ap s).symm)).symm

noncomputable def fixedBits {n d : ℕ} (g : Layout n) (loc : Edge n ↪ Fin d)
    (base : Fin d → Bool) (j : Fin d) : Bool := by
  classical
  exact if h : ∃ e, loc e = j then decide (¬ Apart g h.choose.val.1 h.choose.val.2) else base j

theorem fixedEdge {n d : ℕ} (g : Layout n) (loc : Edge n ↪ Fin d)
    (base : Fin d → Bool) (e : Edge n) :
    fixedBits g loc base (loc e) = true ↔ ¬ Apart g e.val.1 e.val.2 := by
  classical
  simp [fixedBits]

theorem fixedOutside {n d : ℕ} (g : Layout n) (loc : Edge n ↪ Fin d)
    (base : Fin d → Bool) (j : Fin d) (h : ∀ e, loc e ≠ j) :
    fixedBits g loc base j = base j := by classical simp [fixedBits,not_exists.mpr h]

theorem ri_ne_ci {n : ℕ} (a b : Fin n) : ri a ≠ ci b := by
  intro h; have hh := congrArg Fin.val h
  change a.val = n+b.val at hh; omega

theorem decode {n : ℕ} (g : Layout n) (T : Finset (Fin n × Fin n))
    (data : Fin n × Fin n → Edge n) (lock : Fin (2*n) → Edge n)
    (hd : ∀ z, (data z).val = (g.dataV (ri z.1),g.dataV (ci z.2)))
    (hl : ∀ k, (lock k).val = (g.auxV k,g.tip k))
    (t : Fin n × Fin n) (y : Edge n → Bool)
    (hy : ∀ k, y (lock k) = decide (k ≠ ri t.1 ∧ k ≠ ci t.2))
    (hfix : ∀ e, (∀ z ∈ T, data z ≠ e) → (∀ k, lock k ≠ e) →
      (y e = true ↔ ¬Apart g e.val.1 e.val.2)) :
    (∃ c : Vt n → Fin 3, ∀ e, y e = true ∨ c e.val.1 ≠ c e.val.2) ↔ y (data t) = true := by
  classical
  constructor
  · rintro ⟨c,hc⟩
    have pr := fullProper g c (by
      intro e ap
      have nd (z) (_ : z ∈ T) : data z ≠ e := by
        rintro rfl; have h := ap (fun _ => true); simp [hd,g.dataC] at h
      have nl (k) : lock k ≠ e := by
        rintro rfl; have h := ap (fun _ => false); simp [hl,g.auxC,g.tipC] at h
      exact (hc e).resolve_left (fun h => (hfix e nd nl).mp h ap))
    have forced (k) (hk : k = ri t.1 ∨ k = ci t.2) : c (g.dataV k) = c (pin 2) := by
      apply active g c pr
      have := (hc (lock k)).resolve_left (by rw [hy]; rcases hk with h|h <;> simp [h])
      simpa only [hl] using this
    apply (hc (data t)).resolve_right
    simp only [hd,forced _ (Or.inl rfl),forced _ (Or.inr rfl),not_ne_iff]
  · intro yes
    let s := fun k => decide (k = ri t.1 ∨ k = ci t.2)
    refine ⟨g.paint s,?_⟩
    intro e
    by_cases de : ∃ z ∈ T, data z = e
    · obtain ⟨z,_,rfl⟩ := de
      by_cases eq : z = t
      · exact Or.inl (eq ▸ yes)
      right; rw [hd,g.dataC,g.dataC]
      have rs (a b : Fin n) : ri a = ri b ↔ a = b :=
        ⟨fun h => Fin.ext (congrArg (fun v : Fin (2*n) => v.val) h), congrArg ri⟩
      have cs (a b : Fin n) : ci a = ci b ↔ a = b :=
        ⟨fun h => Fin.ext (Nat.add_left_cancel (congrArg (fun v : Fin (2*n) => v.val) h)),congrArg ci⟩
      have diff : ¬(z.1 = t.1 ∧ z.2 = t.2) := fun h => eq (Prod.ext h.1 h.2)
      have ns (a b : Fin n) := (ri_ne_ci a b).symm
      simp only [s,decide_eq_true_eq,rs,cs,ri_ne_ci,ns,or_false,false_or]
      have rt : tone (ri z.1) = 0 := by simp [tone,ri]
      have ct : tone (ci z.2) = 1 := by simp [tone,ci]
      by_cases a : z.1 = t.1 <;> by_cases b : z.2 = t.2 <;> simp_all
    · by_cases le : ∃ k, lock k = e
      · obtain ⟨k,rfl⟩ := le
        by_cases h : k = ri t.1 ∨ k = ci t.2
        · right; rw [hl,g.auxC,g.tipC]; simp only [s,h,decide_true,ite_true]
          unfold tone; split <;> decide
        · left; simp_all [not_or]
      · exact or_iff_not_imp_left.mpr fun no => by
          have ap : Apart g e.val.1 e.val.2 := by
            by_contra h
            exact no ((hfix e (by simpa using de) (not_exists.mp le)).mpr h)
          exact ap s

end PEqualNP.Outside.L_lib_2814

open Finset PEqualNP.Outside.L_lib_2814

theorem PEqualNP.Outside.L_lib_2814 : (∀ n d : ℕ, 0 < n →
  let V := Fin (36*n+3)
  let E := {e : V × V // e.1 < e.2}
  ∀ loc : E ↪ Fin d,
    ∃ marks : Finset (Fin d), marks.card = (18*n)^2 ∧
      (∀ j ∈ marks, ∃ e, loc e = j) ∧
      ∀ (base : Fin d → Bool) (B : (Fin d → Bool) → Bool),
        (∀ x : Fin d → Bool,
          (∀ j, (∀ e, loc e ≠ j) → x j = base j) →
          (B x = true ↔ ∃ c : V → Fin 3, ∀ e : E,
            x (loc e) = true ∨ c e.val.1 ≠ c e.val.2)) →
        ∀ S : Finset (Fin d), marks.card ≤ 3*(marks ∩ S).card →
          marks.card ≤ 3*(marks \ S).card →
          ∃ D P Q : Finset (Fin d), D ⊆ marks ∩ S ∧ P ∪ Q ⊆ marks \ S ∧
            Disjoint P Q ∧ n^2 ≤ 3*D.card ∧ P.card = n ∧ Q.card = n ∧
            ∃ (fixed : Fin d → Bool) (row col : ↥D → Fin d),
              (∀ j, (∀ e, loc e ≠ j) → fixed j = base j) ∧
              (∀ i, row i ∈ P ∧ col i ∈ Q) ∧
              Function.Injective (fun i => (row i, col i)) ∧
              ∀ (x : Fin d → Bool) (i : ↥D),
                B (fun j => if j ∈ D then x j else if j ∈ P ∪ Q then
                  decide (j ≠ row i ∧ j ≠ col i) else fixed j) = x i.val) := by
  classical
  intro n d hn
  dsimp only
  intro loc
  let f := cells loc
  let marks := univ.map f
  refine ⟨marks,by simp [marks,Cell,Side,Bl,pow_two],?_,?_⟩
  · intro j hj; obtain ⟨z,_,rfl⟩ := mem_map.mp hj; exact ⟨edge z,rfl⟩
  intro base B hB S hred hblue
  let red := univ.filter fun z => f z ∈ S
  let blue := univ.filter fun z => f z ∉ S
  have eqR : red.map f = marks ∩ S := by
    ext j; simp [red,marks]; aesop
  have eqB : blue.map f = marks \ S := by
    ext j; simp [blue,marks]; aesop
  have size : marks.card = (18*n)^2 := by simp [marks,Cell,Side,Bl,pow_two]
  rw [size,← eqR,card_map] at hred
  rw [size,← eqB,card_map] at hblue
  obtain ⟨b,T,l,hT,rT,bl,inj⟩ := board hn red blue hred hblue
  let g := layout b l (fun k => (bl k).2) inj
  let dat := (tile (n := n) b).trans f
  let key : Fin (2*n) ↪ Fin d := ⟨fun k => f (l k),fun _ _ h =>
    inj (congrArg Prod.fst (f.injective h))⟩
  let re : Fin n ↪ Fin (2*n) := ⟨ri,fun _ _ h => Fin.ext (congrArg (fun v : Fin (2*n) => v.val) h)⟩
  let ce : Fin n ↪ Fin (2*n) := ⟨ci,fun _ _ h =>
    Fin.ext (Nat.add_left_cancel (congrArg (fun v : Fin (2*n) => v.val) h))⟩
  let P := univ.map (re.trans key)
  let Q := univ.map (ce.trans key)
  let D := T.map dat
  have dsub : D ⊆ marks ∩ S := by
    rw [← eqR]; intro j hj; obtain ⟨z,hz,rfl⟩ := mem_map.mp hj
    exact mem_map.mpr ⟨_,rT z hz,rfl⟩
  have pm (i : Fin n) : key (ri i) ∈ P := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have qm (i : Fin n) : key (ci i) ∈ Q := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have um (j) : j ∈ P ∪ Q ↔ ∃ k, key k = j := by
    constructor
    · intro h; rcases mem_union.mp h with h|h
      · obtain ⟨a,_,rfl⟩ := mem_map.mp h; exact ⟨ri a,rfl⟩
      · obtain ⟨a,_,rfl⟩ := mem_map.mp h; exact ⟨ci a,rfl⟩
    · rintro ⟨k,rfl⟩
      by_cases h : k.val < n
      · have eq : k = ri ⟨k.val,h⟩ := Fin.ext rfl
        rw [eq]; exact mem_union_left _ (pm _)
      · let a : Fin n := ⟨k.val-n,by omega⟩
        have eq : k = ci a := Fin.ext (show k.val = n+(k.val-n) by omega)
        rw [eq]; exact mem_union_right _ (qm _)
  have usub : P ∪ Q ⊆ marks \ S := by
    rw [← eqB]; intro j hj; obtain ⟨k,rfl⟩ := (um _).mp hj
    exact mem_map.mpr ⟨_,(bl k).1,rfl⟩
  have dis : Disjoint P Q := by
    apply disjoint_left.mpr; intro j jp jq
    obtain ⟨a,_,rfl⟩ := mem_map.mp jp
    obtain ⟨b,_,h⟩ := mem_map.mp jq
    exact ri_ne_ci a b (key.injective h.symm)
  refine ⟨D,P,Q,dsub,usub,dis,by simpa [D] using hT,by simp [P],by simp [Q],?_⟩
  have ex (i : ↥D) := mem_map.mp i.property
  choose pos hmem hit using ex
  let row := fun i => key (ri (pos i).1)
  let col := fun i => key (ci (pos i).2)
  refine ⟨fixedBits g loc base,row,col,fixedOutside g loc base,fun i => ⟨pm _,qm _⟩,?_,?_⟩
  · intro i j h
    have r := re.injective (key.injective (congrArg Prod.fst h))
    have c := ce.injective (key.injective (congrArg Prod.snd h))
    exact Subtype.ext ((hit i).symm.trans ((congrArg dat (Prod.ext r c)).trans (hit j)))
  intro x i
  let y := fun j => if j ∈ D then x j else if j ∈ P ∪ Q then
    decide (j ≠ row i ∧ j ≠ col i) else fixedBits g loc base j
  change B y = x i.val
  have outside (j) (h : ∀ e, loc e ≠ j) : j ∉ marks := by
    intro hj; obtain ⟨z,_,rfl⟩ := mem_map.mp hj; exact h (edge z) rfl
  have spec := hB y (by
    intro j h
    have nd : j ∉ D := fun hj => outside j h (mem_inter.mp (dsub hj)).1
    have nu : j ∉ P ∪ Q := fun hj => outside j h (mem_sdiff.mp (usub hj)).1
    simpa only [y,ite_eq_right nd,ite_eq_right nu] using fixedOutside g loc base j h)
  let data := fun z : Fin n × Fin n => edge (tile b z)
  let lock := fun k => edge (l k)
  have hd (z) : (data z).val = (g.dataV (ri z.1),g.dataV (ci z.2)) := by
    change (left (b.1,z.1),right (b.2,z.2)) = (dataVertex b (ri z.1),dataVertex b (ci z.2))
    rw [dr,dc]
  have hl (k) : (lock k).val = (g.auxV k,g.tip k) := rfl
  have ans := decode g T data lock hd hl (pos i) (fun e => y (loc e)) (by
    intro k
    have hu := (um _).mpr ⟨k,rfl⟩
    have nd : key k ∉ D := fun hj => (mem_sdiff.mp (usub hu)).2 (mem_inter.mp (dsub hj)).2
    change y (key k) = _
    simp only [y,ite_eq_right nd,ite_eq_left hu,row,col,ne_eq,key.injective.eq_iff]) (by
    intro e ed el
    have nd : loc e ∉ D := by
      intro hj; obtain ⟨z,hz,he⟩ := mem_map.mp hj
      exact ed z hz (loc.injective he)
    have nu : loc e ∉ P ∪ Q := by
      intro hj; obtain ⟨k,he⟩ := (um _).mp hj
      exact el k (loc.injective he)
    simpa only [y,ite_eq_right nd,ite_eq_right nu] using fixedEdge g loc base e)
  have result := spec.trans ans
  change B y = true ↔ y (dat (pos i)) = true at result
  rw [hit] at result
  apply Bool.eq_iff_iff.mpr
  simpa only [y,ite_eq_left i.property] using result
