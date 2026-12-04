import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10009.Translation

abbrev F := ZMod 5
abbrev P := F × F
abbrev D := Fin 6
def value (d : D) (p : P) : F := if d=5 then p.1 else p.2 + (d.val:F)*p.1
def cross (d : D) (x : F) : P := if d=5 then (x,0) else (0,x)
def shifts (a : Finset P) (t : P) := a.image (fun p => p+t)

theorem value_add (d : D) (p t : P) : value d (p+t)=value d p+value d t := by
  by_cases h : d=5 <;> simp [value,h, mul_add] <;> ring
theorem value_cross (d : D) (x : F) : value d (cross d x)=x := by
  by_cases h : d=5 <;> simp [value,cross,h]
theorem value_mul (d : D) (t : P) (n : Nat) : value d (n • t)=(n:F)*value d t := by
  induction n with
  | zero => simp [value]
  | succ n ih => rw [succ_nsmul,value_add,ih,Nat.cast_succ,add_mul,one_mul]
theorem separate : ∀ d e : D, d≠e → ∀ t : P, value d t=0 → value e t=0 → t=0 := by
  decide +kernel
private theorem hits : ∀ a b c : F, b≠0 → ∃ n : Fin 5, a+(n.val:F)*b=c := by
  decide +kernel

theorem value_eq_of_shifts (a : Finset P) (p : P) (hp : p∈a) (d : D) (c : F)
    (avoid : ∀ q∈a,value d q≠c) (u v : P) (eq : shifts a u=shifts a v) :
    value d u=value d v := by
  let t := u-v
  have stays (q : P) (hq : q∈a) : q+t∈a := by
    have hm : q+u∈shifts a u := Finset.mem_image.mpr ⟨q,hq,rfl⟩
    rw [eq] at hm
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hm
    have hrq : r=q+t := by
      dsimp [t]
      calc
        r=(r+v)-v := by abel
        _=(q+u)-v := by rw [he]
        _=_ := by abel
    exact hrq ▸ hr
  have alln (n : Nat) : p+n • t∈a := by
    induction n with
    | zero => simpa using hp
    | succ n ih => simpa only [succ_nsmul,add_assoc] using stays (p+n • t) ih
  have hz : value d t=0 := by
    by_contra h
    obtain ⟨n,hn⟩ := hits (value d p) (value d t) c h
    exact avoid _ (alln n.val) (by rwa [value_add,value_mul])
  have ht : t+v=u := by dsimp [t]; abel
  rw [←ht,value_add,hz,zero_add]

theorem wide_injective (a : Finset P) (p : P) (hp : p∈a) (d e : D) (hne : d≠e)
    (x y : F) (hx : ∀ q∈a,value d q≠x) (hy : ∀ q∈a,value e q≠y) :
    Function.Injective (shifts a) := by
  intro u v eq
  have hu := value_eq_of_shifts a p hp d x hx u v eq
  have hv := value_eq_of_shifts a p hp e y hy u v eq
  have hz (k : D) (h : value k u=value k v) : value k (u-v)=0 := by
    have t := value_add k (u-v) v
    rw [sub_add_cancel,h] at t
    exact add_right_cancel (show value k (u-v)+value k v=0+value k v by simpa using t.symm)
  exact sub_eq_zero.mp (separate d e hne (u-v) (hz d hu) (hz e hv))

end PEqualNP.Outside.L_meta_10009.Translation

namespace PEqualNP.Outside.L_meta_10009.Translation
def heads (b : Finset (D × F)) : Finset D := b.image Prod.fst

def bothWays (x y : Fin 8) : Bool :=
  (List.finRange 3).any (fun b => x.val.testBit b.val && !y.val.testBit b.val)
theorem antichain (a b c d : Fin 8) :
    ¬ (bothWays a b && bothWays b a && bothWays a c && bothWays c a &&
       bothWays a d && bothWays d a && bothWays b c && bothWays c b &&
       bothWays b d && bothWays d b && bothWays c d && bothWays d c) = true := by
  revert a b c d
  decide +kernel
def code (g : Fin 3 → Bool) : Fin 8 :=
  ⟨(if g 0 then 1 else 0) + (if g 1 then 2 else 0) + (if g 2 then 4 else 0), by
    split <;> split <;> split <;> decide⟩
private theorem evalCode (g : Fin 3 → Bool) (t : Fin 3) :
    (code g).val.testBit t.val = g t := by
  fin_cases t <;> cases h0 : g 0 <;> cases h1 : g 1 <;> cases h2 : g 2 <;>
    simp [code,h0,h1,h2] <;> decide
private theorem impossible (g : Fin 4 → Fin 3 → Bool)
    (sep : ∀ a b, a ≠ b → ∃ t, g a t = true ∧ g b t = false) : False := by
  have facts (a b : Fin 4) (h : a ≠ b) : bothWays (code (g a)) (code (g b)) = true := by
    obtain ⟨t,ht,hs⟩ := sep a b h
    apply List.any_eq_true.mpr
    exact ⟨t,by simp, by simp [evalCode,ht,hs]⟩
  exact (antichain (code (g 0)) (code (g 1)) (code (g 2)) (code (g 3))) (by
    simp [facts _ _ (by decide : (0:Fin 4) ≠ 1), facts _ _ (by decide : (1:Fin 4) ≠ 0),
      facts _ _ (by decide : (0:Fin 4) ≠ 2), facts _ _ (by decide : (2:Fin 4) ≠ 0),
      facts _ _ (by decide : (0:Fin 4) ≠ 3), facts _ _ (by decide : (3:Fin 4) ≠ 0),
      facts _ _ (by decide : (1:Fin 4) ≠ 2), facts _ _ (by decide : (2:Fin 4) ≠ 1),
      facts _ _ (by decide : (1:Fin 4) ≠ 3), facts _ _ (by decide : (3:Fin 4) ≠ 1),
      facts _ _ (by decide : (2:Fin 4) ≠ 3), facts _ _ (by decide : (3:Fin 4) ≠ 2)])


-- The four rows of the crown have to be separated in both directions.
theorem count_four {n : Nat} (s : Finset (Fin n)) (a : Fin 4 → Fin n → Bool)
    (sep : ∀ i j, i≠j → ∃ t∈s,a i t=true ∧ a j t=false) : 4≤s.card := by
  classical
  by_contra hc
  have small : s.card≤3 := by omega
  let e : {i // i∈s} ≃ Fin s.card := Fintype.equivFinOfCardEq (by simp)
  let code (i : Fin 4) (j : Fin 3) :=
    if h : j.val<s.card then a i (e.symm ⟨j.val,h⟩).val else false
  apply impossible code
  intro i j h
  obtain ⟨t,ht,yes,no⟩ := sep i j h
  let v := e ⟨t,ht⟩
  refine ⟨⟨v.val,by have := v.isLt; omega⟩,?_,?_⟩
  · simpa [code,v,e] using yes
  · simpa [code,v,e] using no

theorem affine_lower {n : Nat} (A : Fin n → Finset P) (B : Fin n → Finset (D×F))
    (H : Fin n → Finset D)
    (safe : ∀ i p, p∈A i → ∀ l∈B i, value l.1 p ≠ l.2)
    (safeH : ∀ i d, d∈H i → d∉heads (B i))
    (full : ∀ p d x,value d p≠x → ∃ i,p∈A i ∧ (d,x)∈B i)
    (fullH : ∀ d e : D,d≠e → ∃ i,d∈H i ∧ (e,0)∈B i)
    (closed : ∀ i t,∃ j,A j=shifts (A i) t ∧ heads (B j)=heads (B i)) : 29≤n := by
  classical
  choose idx rowAt dirAt using closed
  have member {i : Fin n} {d : D} {x : F} (h : (d,x)∈B i) : d∈heads (B i) :=
    Finset.mem_image.mpr ⟨(d,x),h,rfl⟩
  by_cases hw : ∃ i p d e x y, p∈A i ∧ (d,x)∈B i ∧ (e,y)∈B i ∧ d≠e
  · obtain ⟨i,p,d,e,x,y,hp,hd,he,hne⟩ := hw
    have inj : Function.Injective (idx i) := by
      intro t u eq
      apply wide_injective (A i) p hp d e hne x y (fun q h => safe i q h _ hd) (fun q h => safe i q h _ he)
      rw [←rowAt,←rowAt,eq]
    let O : Finset (Fin n) := Finset.univ.image (idx i)
    let S := Finset.univ \ O
    have sizeO : O.card=25 := by simp [O,Finset.card_image_of_injective _ inj] <;> decide
    have same {j : Fin n} (h : j∈O) : heads (B j)=heads (B i) := by
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
      exact dirAt i t
    have sizeS : 4≤S.card := by
      by_cases every : ∀ z : D, z∈heads (B i)
      · let dir (t : Fin 4) : D := ⟨t.val,by omega⟩
        apply count_four S (fun a j => decide (dir a∈H j))
        intro a b hab
        have ne : dir a≠dir b := by intro eq; exact hab (Fin.ext (congrArg (fun v : D => v.val) eq))
        obtain ⟨j,yes,hl⟩ := fullH _ _ ne
        have no : dir b∉H j := fun h => safeH j _ h (member hl)
        have out : j∉O := by intro ho; exact safeH j _ yes ((same ho).symm ▸ every (dir a))
        exact ⟨j,by simp [S,out],by simpa using yes,by simpa using no⟩
      · push Not at every
        obtain ⟨z,hz⟩ := every
        let val (t : Fin 4) : F := (t.val:F)
        have inj4 : Function.Injective val := by decide +kernel
        apply count_four S (fun a j => decide (cross z (val a)∈A j))
        intro a b hab
        have ne : value z (cross z (val a))≠val b := by simpa only [value_cross] using (fun h => hab (inj4 h))
        obtain ⟨j,yes,hl⟩ := full _ _ _ ne
        have no : cross z (val b)∉A j := fun h => safe j _ h _ hl (value_cross _ _)
        have out : j∉O := by intro ho; exact hz (same ho ▸ member hl)
        exact ⟨j,by simp [S,out],by simpa using yes,by simpa using no⟩
    have count := Finset.card_sdiff_of_subset (Finset.subset_univ O)
    have le := Finset.card_le_card (Finset.subset_univ O)
    simp only [Finset.card_univ,Fintype.card_fin] at count le
    dsimp only [S] at sizeS
    omega
  · have cover0 (d : D) : ∃ i,(0:P)∈A i ∧ (d,(1:F))∈B i :=
      full 0 d 1 (by simp [value] <;> decide +kernel)
    choose anchor contains line using cover0
    have only (d z : D) (h : z∈heads (B (anchor d))) : z=d := by
      obtain ⟨⟨e,y⟩,he,eq⟩ := Finset.mem_image.mp h
      change e=z at eq
      subst e
      by_contra hn
      exact hw ⟨anchor d,0,z,d,y,1,contains d,he,line d,hn⟩
    let f (p : D×F) : Fin n := idx (anchor p.1) (cross p.1 p.2)
    have inj : Function.Injective f := by
      rintro ⟨d,x⟩ ⟨e,y⟩ eq
      change idx (anchor d) (cross d x)=idx (anchor e) (cross e y) at eq
      have dirs := congrArg (fun j => heads (B j)) eq
      rw [dirAt,dirAt] at dirs
      have de : d=e := only e d (dirs ▸ member (line d))
      subst e
      have rows := congrArg A eq
      rw [rowAt,rowAt] at rows
      have xy := value_eq_of_shifts (A (anchor d)) 0 (contains d) d 1
        (fun q h => safe _ q h _ (line d)) _ _ rows
      simp only [value_cross] at xy
      subst y
      rfl
    have enough := Fintype.card_le_of_injective f inj
    norm_num at enough
    omega
end PEqualNP.Outside.L_meta_10009.Translation

namespace PEqualNP.Outside.L_meta_10009.Translation
abbrev I := Fin 31
abbrev Box := Finset I × Finset I
def board : List Nat := [1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736]
def points : List Nat := [0, 1, 12, 8, 18, 2, 5, 14, 20, 10, 7, 27, 29, 26, 13, 30, 25, 23, 9, 22, 17, 24, 19, 16, 28]
def horizon : List Nat := [11, 4, 6, 21, 15, 3]
def lines : List Nat := [6, 0, 18, 15, 17, 30, 8, 11, 3, 24, 26, 5, 1, 12, 13, 20, 27, 16, 28, 25, 4, 21, 19, 14, 22, 7, 9, 2, 29, 23]
def look (table : List Nat) (n : Nat) : I := ⟨(table.getD n 0)%31,Nat.mod_lt _ (by decide)⟩
def point (p : P) : I := look points (5*p.1.val+p.2.val)
def far (d : D) : I := look horizon d.val
def line (d : D) (x : F) : I := look lines (5*d.val+x.val)
def bit (i j : I) := (board.getD i.val 0).testBit j.val
theorem diagram : ∀ p : P,∀ d : D,∀ x : F,bit (point p) (line d x)=decide (value d p=x) := by decide +kernel
theorem horizonDiagram : ∀ d e : D,∀ x : F,bit (far d) (line e x)=decide (d=e) := by decide +kernel
def pts (r : Box) := Finset.univ.filter (fun p : P => point p∈r.1)
def lns (r : Box) := Finset.univ.filter (fun l : D×F => line l.1 l.2∈r.2)
def atInf (r : Box) := Finset.univ.filter (fun d : D => far d∈r.1)

theorem physicalLower {n : Nat} (c : Fin n → Box)
    (legal : ∀ i p,p∈(c i).1 → ∀ l∈(c i).2,bit p l=false)
    (full : ∀ p l,bit p l=false → ∃ i,p∈(c i).1 ∧ l∈(c i).2)
    (closed : ∀ i t,∃ j,pts (c j)=shifts (pts (c i)) t ∧ heads (lns (c j))=heads (lns (c i))) :
    29≤n := by
  apply affine_lower (fun i => pts (c i)) (fun i => lns (c i)) (fun i => atInf (c i)) _ _ _ _ closed
  · intro i p hp l hl eq
    have h := legal i (point p) (Finset.mem_filter.mp hp).2 (line l.1 l.2) (Finset.mem_filter.mp hl).2
    simpa [diagram,eq] using h
  · intro i d hd hm
    obtain ⟨⟨z,x⟩,hl,eq⟩ := Finset.mem_image.mp hm
    change z=d at eq
    subst z
    have h := legal i (far d) (Finset.mem_filter.mp hd).2 (line d x) (Finset.mem_filter.mp hl).2
    simpa [horizonDiagram] using h
  · intro p d x h
    obtain ⟨i,hp,hl⟩ := full (point p) (line d x) (by simp [diagram,h])
    exact ⟨i,by simpa [pts] using hp,by simpa [lns] using hl⟩
  · intro d e h
    obtain ⟨i,hp,hl⟩ := full (far d) (line e 0) (by simp [horizonDiagram,h])
    exact ⟨i,by simpa [atInf] using hp,by simpa [lns] using hl⟩
end PEqualNP.Outside.L_meta_10009.Translation
