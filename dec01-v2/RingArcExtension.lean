import Mathlib

set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

namespace RingContraction

abbrev Clause := Finset (ℕ × Bool)

def Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
  ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C

def Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))

def Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))

open Finset

def phi (f : ℕ → ℕ) (c : Clause) : Clause := c.image (fun p => (f p.1,p.2))

def regular (z : Clause) : Prop := ∀ p ∈ z, (p.1,!p.2) ∉ z
instance (z : Clause) : Decidable (regular z) := inferInstanceAs (Decidable (∀ p ∈ z, (p.1,!p.2) ∉ z))

private theorem reg_sub {s t : Clause} (h : s⊆t) (hr : regular t) : regular s :=
  fun p hp hc => hr p (h hp) (h hc)

private theorem reg_ins (t : Clause) (hr : regular t) (x : ℕ) (b : Bool)
    (absent : (x,!b)∉t) : regular (insert (x,b) t) := by
  intro p hp hc
  rcases mem_insert.mp hp with rfl|inT
  · rcases mem_insert.mp hc with eq|h
    · cases b <;> simp_all
    · exact absent h
  · rcases mem_insert.mp hc with eq|h
    · rcases p with ⟨j,k⟩
      cases k <;> cases b <;> simp_all
    · exact hr p inT h

private theorem safe_parent (R : Clause → Prop) (D t : Clause) (sub : D⊆t)
    (reg : regular t) (claim : ¬regular D ∨ ∃c,R c ∧ c⊆D) : ∃c,R c ∧ c⊆t := by
  rcases claim with h|⟨c,rc,sc⟩
  · exact (h (reg_sub sub reg)).elim
  · exact ⟨c,rc,sc.trans sub⟩

private theorem push (R : Clause → Prop) (w : ℕ)
    (rule : ∀ P N x, R P → R N → (x,true)∈P → (x,false)∈N →
      (¬ ∃ y : ℕ, (y,true)∈P.erase (x,true)∪N.erase (x,false) ∧
        (y,false)∈P.erase (x,true)∪N.erase (x,false)) →
      (P.erase (x,true)∪N.erase (x,false)).card≤w → R (P.erase (x,true)∪N.erase (x,false)))
    (P N t : Clause) (x : ℕ) (rp : ¬regular P ∨ ∃c,R c ∧ c⊆P)
    (rn : ¬regular N ∨ ∃c,R c ∧ c⊆N)
    (sp : P⊆insert (x,true) t) (sn : N⊆insert (x,false) t)
    (reg : regular t) (cap : t.card≤w) : ∃c,R c ∧ c⊆t := by
  by_cases hp : (x,true) ∈ t
  · exact safe_parent R P t (by simpa [insert_eq_of_mem hp] using sp) reg rp
  by_cases hn : (x,false) ∈ t
  · exact safe_parent R N t (by simpa [insert_eq_of_mem hn] using sn) reg rn
  obtain ⟨p,pR,ps⟩ := safe_parent R P _ sp (reg_ins t reg x true hn) rp
  obtain ⟨n,nR,ns⟩ := safe_parent R N _ sn (reg_ins t reg x false hp) rn
  have pe : p.erase (x,true) ⊆ t := by
    intro j hj
    exact (mem_insert.mp (ps (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
  have ne : n.erase (x,false) ⊆ t := by
    intro j hj
    exact (mem_insert.mp (ns (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
  by_cases Pp : (x,true)∈p
  · by_cases Nn : (x,false)∈n
    · have sub := union_subset pe ne
      refine ⟨_,rule p n x pR nR Pp Nn ?_ ((card_le_card sub).trans cap),sub⟩
      rintro ⟨v,h₁,h₂⟩
      exact reg (v,true) (sub h₁) (sub h₂)
    · exact ⟨n,nR,by simpa [erase_eq_of_notMem Nn] using ne⟩
  · exact ⟨p,pR,by simpa [erase_eq_of_notMem Pp] using pe⟩

theorem projection (F G : List Clause) (w : ℕ) (f : ℕ → ℕ)
    (axes : ∀ c ∈ F, ¬regular (phi f c) ∨ phi f c ∈ G)
    (proof : Der F w ∅) : Der G w ∅ := by
  intro R ax rule
  let Q := fun c => ¬regular (phi f c) ∨ ∃z,R z ∧ z ⊆ phi f c
  have de : Q ∅ := by
    apply proof Q
    · intro c hc
      rcases axes c hc with h|h
      · exact Or.inl h
      · exact Or.inr ⟨_,ax _ h,Subset.rfl⟩
    · intro p n x hP hN _ _ _ small
      let z := p.erase (x,true) ∪ n.erase (x,false)
      by_cases good : regular (phi f z)
      · apply Or.inr
        apply push R w rule _ _ _ (f x) hP hN _ _ good ((card_image_le).trans small)
        · intro j hj
          rcases mem_image.mp hj with ⟨q,hq,rfl⟩
          by_cases eq : q=(x,true)
          · subst q;exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_image_of_mem _ (mem_union_left _ (mem_erase.mpr ⟨eq,hq⟩)))
        · intro j hj
          rcases mem_image.mp hj with ⟨q,hq,rfl⟩
          by_cases eq : q=(x,false)
          · subst q;exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_image_of_mem _ (mem_union_right _ (mem_erase.mpr ⟨eq,hq⟩)))
      · exact Or.inl good
  change ¬regular (phi f ∅) ∨ ∃z,R z ∧ z⊆phi f ∅ at de
  rcases de with h|⟨z,hz,s⟩
  · exact (h (by simp [regular,phi])).elim
  · have ez : z=∅ := by simpa [phi] using s
    simpa [ez] using hz


end RingContraction
namespace RingContraction

def rowClause (u : Nat) (N : Finset Nat) (b : Bool) : Clause :=
  insert (u,!b) (N.image (fun z=>(z,b)))

private theorem map_clause (f : Nat→Nat) (u : Nat) (N : Finset Nat) (b : Bool) :
    phi f (rowClause u N b)=rowClause (f u) (N.image f) b := by
  unfold phi rowClause
  rw [Finset.image_insert, Finset.image_image, Finset.image_image]
  rfl

private theorem row_member (G : List (List Nat)) (s t u : Nat) (hu : u < G.length) (b : Bool) :
    rowClause u (G.getD u []).toFinset b ∈ Cls G s t := by
  cases b with
  | true =>
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map_of_mem (List.mem_range.mpr hu)
  | false =>
    apply List.mem_append_right
    exact List.mem_map_of_mem (List.mem_range.mpr hu)

theorem covers_graph (F G : List (List Nat)) (s t w : Nat) (f : Nat→Nat)
    (hl : ∀ u < F.length, f u < G.length)
    (hn : ∀ u < F.length, (F.getD u []).toFinset.image f=(G.getD (f u) []).toFinset) :
    Der (Cls F s t) w ∅ → Der (Cls G (f s) (f t)) w ∅ := by
  apply projection _ _ w f
  intro c hc
  apply Or.inr
  unfold Cls at hc
  rcases List.mem_append.mp hc with hs|hnr
  · rcases List.mem_append.mp hs with hpin|hrow
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hpin
      rcases hpin with rfl|rfl <;> simp [phi,Cls]
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hrow
      have l := List.mem_range.mp hu
      change phi f (rowClause u _ true) ∈ _
      rw [map_clause,hn u l]
      exact row_member G _ _ _ (hl u l) true
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hnr
    have l := List.mem_range.mp hu
    change phi f (rowClause u _ false) ∈ _
    rw [map_clause,hn u l]
    exact row_member G _ _ _ (hl u l) false

def nbors (k m v : Nat) : List Nat :=
  (v/m*m + (v%m+1)%m) ::
    ((if (v%m)%2=0 ∧ v/m+1<k then [v+m] else []) ++
     (if (v%m)%2=1 ∧ 1≤v/m then [v-m] else []))

private theorem head_tail {u k m : Nat} (h:u < k*m) : (Ring k m).getD u [] = nbors k m u := by
  simp [Ring,nbors,List.getD_eq_getElem?_getD,h]


end RingContraction
namespace RingContraction

private theorem loop_unusable (v : Nat) (N : Finset Nat) (b : Bool) (self : v∈N) :
    ¬regular (rowClause v N b) := by
  intro h
  have head : (v,!b)∈rowClause v N b := Finset.mem_insert_self ..
  have mate : (v,b)∈rowClause v N b :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ self)
  have bad := h (v,!b) head
  apply bad
  simpa using mate

theorem stutter_graph (F G : List (List Nat)) (s t w : Nat) (f : Nat→Nat)
    (hl : ∀ u < F.length, f u < G.length)
    (hn : ∀ u < F.length, f u ∈ (F.getD u []).toFinset.image f ∨
       (F.getD u []).toFinset.image f=(G.getD (f u) []).toFinset) :
    Der (Cls F s t) w ∅ → Der (Cls G (f s) (f t)) w ∅ := by
  apply projection _ _ w f
  have actual (u : Nat) (hu : u<F.length) (b : Bool) :
       ¬regular (phi f (rowClause u (F.getD u []).toFinset b)) ∨
        phi f (rowClause u (F.getD u []).toFinset b) ∈ Cls G (f s) (f t) := by
    rw [map_clause]
    rcases hn u hu with mem|eqn
    · exact Or.inl (loop_unusable _ _ _ mem)
    · rw [eqn]
      exact Or.inr (row_member G _ _ _ (hl u hu) b)
  intro c hc
  unfold Cls at hc
  rcases List.mem_append.mp hc with hs|hnr
  · rcases List.mem_append.mp hs with hpin|hrow
    · apply Or.inr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hpin
      rcases hpin with rfl|rfl <;> simp [phi,Cls]
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hrow
      exact actual _ (List.mem_range.mp hu) true
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hnr
    exact actual _ (List.mem_range.mp hu) false

def clip (v : Nat) := min 8 (v/20)*20 + v%20

private theorem clip_neighbors (k u : Nat) (hk : 9≤k) (hu : u<k*20) :
    clip u ∈ (nbors k 20 u).toFinset.image clip ∨
    (nbors k 20 u).toFinset.image clip=(nbors 9 20 (clip u)).toFinset := by
  let r := u/20
  let j := u%20
  let h := r*20 + (j+1)%20
  have rad : (clip u)/20=min 8 r := by dsimp [clip,r];omega
  have col : (clip u)%20=j := by dsimp [clip,j];omega
  have hor : clip h=min 8 r*20+(j+1)%20 := by dsimp [h,clip,j,r];omega
  have ou : nbors k 20 u = h ::
      ((if j%2=0 ∧ r+1<k then [u+20] else []) ++ (if j%2=1 ∧ 1≤r then [u-20] else [])) := rfl
  have tar : nbors 9 20 (clip u) = (min 8 r*20+(j+1)%20) ::
     ((if j%2=0 ∧ min 8 r+1<9 then [clip u+20] else []) ++
      (if j%2=1 ∧ 1 ≤ min 8 r then [clip u-20] else [])) := by unfold nbors; rw [rad,col]
  rw [ou,tar]
  by_cases up : j%2=0 ∧ r+1<k
  · have dn : ¬(j%2=1 ∧ 1≤r) := by omega
    by_cases outer : 8≤r
    · left
      have eqn : clip (u+20)=clip u := by dsimp [clip,r] at *;omega
      simp [up,dn,eqn]
    · right
      have tu : j%2=0 ∧ min 8 r+1<9 := by omega
      have td : ¬(j%2=1 ∧ 1 ≤ min 8 r) := by omega
      have eqn : clip (u+20)=clip u+20 := by dsimp [clip,r] at *;omega
      simp [if_pos up,if_neg dn,if_pos tu,if_neg td,hor,eqn]
  · by_cases dn : j%2=1 ∧ 1≤r
    · by_cases outer : 8<r
      · left
        have eqn : clip (u-20)=clip u := by dsimp [clip,r] at *;omega
        simp [if_neg up,if_pos dn,eqn]
      · right
        have tu : ¬(j%2=0 ∧ min 8 r+1<9) := by omega
        have td : j%2=1 ∧ 1 ≤ min 8 r := by omega
        have eqn : clip (u-20)=clip u-20 := by dsimp [clip,r] at *;omega
        simp [if_neg up,if_pos dn,if_neg tu,if_pos td,hor,eqn]
    · right
      have tu : ¬(j%2=0 ∧ min 8 r+1<9) := by omega
      have td : ¬(j%2=1 ∧ 1 ≤ min 8 r) := by omega
      simp [if_neg up,if_neg dn,if_neg tu,if_neg td,hor]

theorem radial_cover (k w : Nat) (hk : 9≤k) :
    Der (Cls (Ring k 20) 0 10) w ∅ → Der (Cls (Ring 9 20) 0 10) w ∅ := by
  intro pr
  apply stutter_graph _ _ 0 10 w clip _ _ pr
  · intro u _
    simp [Ring,clip]
    omega
  · intro u hu
    simp [Ring] at hu
    have lt : clip u < 9*20 := by unfold clip;omega
    rw [head_tail hu,head_tail lt]
    exact clip_neighbors k u hk hu
end RingContraction
namespace RingContraction
def ang (a j : Nat) := if j < a then min 10 j else (10 + min 10 (j-(a+a%2)))%20

private theorem ang_lt (a j : Nat) : ang a j < 20 := by unfold ang;split <;>omega

private theorem arc_step (a b j : Nat) (ha : 10≤a) (hb : 10+a%2≤b) (hj : j < a+b) :
    ang a ((j+1)%(a+b)) = ang a j ∨
     (ang a ((j+1)%(a+b))=(ang a j+1)%20 ∧ j%2=(ang a j)%2) := by
  by_cases mid : j+1 < a+b
  · rw [Nat.mod_eq_of_lt mid]
    unfold ang
    simp only [Nat.min_def]
    split_ifs <;> omega
  · have wrap : j+1=a+b := by omega
    rw [wrap,Nat.mod_self]
    unfold ang
    simp only [Nat.min_def]
    split_ifs <;> omega

def arcMap (a b v : Nat) := v/(a+b)*20 + ang a (v%(a+b))
private theorem arcMap_rc {a b r j : Nat} (hj : j < a+b) :
    arcMap a b (r*(a+b)+j)=r*20+ang a j := by
  have pos : 0 < a+b := by omega
  unfold arcMap
  rw [Nat.mul_comm r (a+b)]
  simp [Nat.mul_add_div pos,Nat.mod_eq_of_lt hj,Nat.div_eq_of_lt hj]

private theorem arc_rows (height a b u : Nat) (ha : 10≤a) (hb : 10+a%2≤b) :
    arcMap a b u ∈ (nbors height (a+b) u).toFinset.image (arcMap a b) ∨
    (nbors height (a+b) u).toFinset.image (arcMap a b)=(nbors height 20 (arcMap a b u)).toFinset := by
  let m := a+b
  let r := u/m
  let j := u%m
  let f := arcMap a b
  have pos : 0 < m := by dsimp [m];omega
  have jl : j < m := Nat.mod_lt _ pos
  have rj : r*m+j=u := Nat.div_add_mod' u m
  have old : nbors height m u=(r*m+(j+1)%m)::
    ((if j%2=0 ∧ r+1 < height then [u+m] else [])++(if j%2=1 ∧ 1≤r then [u-m] else [])) := rfl
  have mapU : f u=r*20+ang a j := rj ▸ arcMap_rc jl
  have mapped : f (r*m+(j+1)%m)=r*20+ang a ((j+1)%m) := arcMap_rc (Nat.mod_lt _ pos)
  have small := ang_lt a j
  have div : (f u)/20=r := by rw [mapU];omega
  have mod : (f u)%20=ang a j := by rw [mapU];omega
  change f u ∈ (nbors height m u).toFinset.image f ∨ _= (nbors height 20 (f u)).toFinset
  rw [old]
  rcases arc_step a b j ha hb jl with wait|⟨go,par⟩
  · left
    apply Finset.mem_image.mpr
    exact ⟨_,by simp, mapped.trans ((congrArg (fun p=>r*20+p) wait).trans mapU.symm)⟩
  right
  have hor := mapped.trans (congrArg (fun p => r*20+p) go)
  have pu : f (u+m)=f u+20 := by
    have t : u+m=(r+1)*m+j := by rw [←rj,Nat.add_mul];omega
    change arcMap a b (u+m)=f u+20
    rw [t,arcMap_rc jl,mapU];omega
  have md (h : 1≤r) : f (u-m)=f u-20 := by
    have t : u-m=(r-1)*m+j := by
      have h1 : r=(r-1)+1 := by omega
      conv_lhs => rw [←rj]; lhs;lhs;lhs;rw [h1]
      rw [Nat.add_mul];simp;omega
    change arcMap a b (u-m)=f u-20
    rw [t,arcMap_rc jl,mapU];omega
  unfold nbors
  rw [div,mod,←par]
  by_cases up : j%2=0 ∧ r+1 < height
  · have dn : ¬(j%2=1 ∧ 1≤r) := by omega
    simp only [if_pos up,if_neg dn,List.cons_append,List.nil_append,List.toFinset_cons,
      List.toFinset_nil,Finset.image_insert,Finset.image_empty,hor,pu]
  · by_cases dn : j%2=1 ∧ 1≤r
    · simp only [if_neg up,if_pos dn,List.cons_append,List.nil_append,List.toFinset_cons,
       List.toFinset_nil,Finset.image_insert,Finset.image_empty,hor,md dn.2]
    · simp only [if_neg up,if_neg dn,List.cons_append,List.nil_append,List.toFinset_cons,
       List.toFinset_nil,Finset.image_insert,Finset.image_empty,hor]

theorem arch_projection (height a b w : Nat) (ha : 10≤a) (hb : 10+a%2≤b) :
    Der (Cls (Ring height (a+b)) 0 a) w ∅ → Der (Cls (Ring height 20) 0 10) w ∅ := by
  have ma : a < a+b := by omega
  have pos : 0 < a+b := by omega
  have f0 : arcMap a b 0=0 := by simp [arcMap,ang,show 0 < a by omega]
  have fa : arcMap a b a=10 := by
    simp [arcMap,Nat.div_eq_of_lt ma,Nat.mod_eq_of_lt ma,ang]
  have heights (u : Nat) (hu : u < height*(a+b)) : arcMap a b u < height*20 := by
    have hr := (Nat.div_lt_iff_lt_mul pos).mpr hu
    have lab := ang_lt a (u%(a+b))
    unfold arcMap
    omega
  intro pr
  rw [←f0,←fa]
  apply stutter_graph _ _ _ _ w _ _ _ pr
  · intro u hu
    simp [Ring] at hu ⊢
    exact heights u hu
  · intro u hu
    simp [Ring] at hu
    rw [head_tail hu,head_tail (heights u hu)]
    exact arc_rows height a b u ha hb
end RingContraction
