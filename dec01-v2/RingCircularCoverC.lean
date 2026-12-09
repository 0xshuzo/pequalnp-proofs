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

def wrap (m v : Nat) := v/m*20 + v%m%20

private theorem wrap_rc {m r j : Nat} (h : j < m) : wrap m (r*m+j) = r*20+j%20 := by
  have pos : 0 < m := by omega
  unfold wrap
  rw [Nat.mul_comm r m]
  simp [Nat.mul_add_div pos,Nat.mul_add_mod,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]

private theorem wrap_neighbors {m u : Nat} (mult : 20 ∣ m) (pos : 0 < m) (bound : u < 9*m) :
    (nbors 9 m u).toFinset.image (wrap m)=(nbors 9 20 (wrap m u)).toFinset := by
  let r := u/m
  let j := u%m
  have jl : j < m := Nat.mod_lt _ pos
  have rj : r*m+j=u := by dsimp [r,j]; exact Nat.div_add_mod' u m
  have rl : r < 9 := (Nat.div_lt_iff_lt_mul pos).mpr bound
  have small : j%20<20 := Nat.mod_lt _ (by decide)
  have pj : (j%20)%2=j%2 := Nat.mod_mod_of_dvd j (by decide)
  have inc : ((j+1)%m)%20=(j%20+1)%20 := by
    rw [Nat.mod_mod_of_dvd _ mult]
    omega
  have mapU : wrap m u=r*20+j%20 := rj ▸ wrap_rc jl
  have old : nbors 9 m u = (r*m+(j+1)%m)::
    ((if j%2=0 ∧ r+1<9 then [u+m] else []) ++ (if j%2=1 ∧ 1≤r then [u-m] else [])) := rfl
  have plus : wrap m (u+m)=(r+1)*20+j%20 := by
    have t : u+m=(r+1)*m+j := by rw [←rj, Nat.add_mul]; omega
    rw [t,wrap_rc jl]
  have minus (hr:1≤r) : wrap m (u-m)=(r-1)*20+j%20 := by
    have t : u-m=(r-1)*m+j := by
      have h : r=(r-1)+1 := by omega
      conv_lhs => rw [←rj]; lhs;lhs;lhs;rw [h]
      rw [Nat.add_mul];simp;omega
    rw [t,wrap_rc jl]
  have target : nbors 9 20 (wrap m u)= (r*20+(j%20+1)%20)::
    ((if j%2=0 ∧ r+1<9 then [r*20+j%20+20] else []) ++
     (if j%2=1 ∧ 1≤r then [r*20+j%20-20] else [])) := by
    rw [mapU]
    unfold nbors
    have d : (r*20+j%20)/20=r := by omega
    have q : (r*20+j%20)%20=j%20 := by omega
    rw [d,q,pj]
  rw [old,target]
  have horizontal : wrap m (r*m+(j+1)%m) = r*20+(j%20+1)%20 := by rw [wrap_rc (Nat.mod_lt (j+1) pos),inc]
  have pu : wrap m (u+m)=r*20+j%20+20 := by rw [plus];omega
  have md (hr : 1≤r) : wrap m (u-m)=r*20+j%20-20 := by rw [minus hr];omega
  by_cases up : j%2=0 ∧ r+1<9
  · have dn : ¬(j%2=1 ∧ 1≤r) := by omega
    simp only [if_pos up,if_neg dn,List.cons_append,List.nil_append,List.toFinset_cons,
       List.toFinset_nil,Finset.image_insert,Finset.image_empty,horizontal,pu]
  · by_cases dn : j%2=1 ∧ 1≤r
    · simp only [if_neg up,if_pos dn,List.cons_append,List.nil_append,List.toFinset_cons,
       List.toFinset_nil,Finset.image_insert,Finset.image_empty,horizontal,md dn.2]
    · simp only [if_neg up,if_neg dn,List.cons_append,List.nil_append,List.toFinset_cons,
       List.toFinset_nil,Finset.image_insert,Finset.image_empty,horizontal]

theorem circular_cover (n k w : Nat) (hn : n>0) (hk : k%(20*n)%20 = 10) :
    Der (Cls (Ring 9 (20*n)) 0 (k%(20*n))) w ∅ → Der (Cls (Ring 9 20) 0 10) w ∅ := by
  let m := 20*n
  have pos : 0 < m := Nat.mul_pos (by decide) hn
  have mult : 20∣m := dvd_mul_right _ _
  have h0 : wrap m 0=0 := by simp [wrap]
  have ht : wrap m (k%m)=10 := by
    have lt := Nat.mod_lt k pos
    simpa only [wrap,Nat.div_eq_of_lt lt,Nat.zero_mul,Nat.zero_add,Nat.mod_eq_of_lt lt] using hk
  intro proof
  rw [←h0,←ht]
  apply covers_graph _ _ _ _ _ (wrap m) _ _ proof
  · intro u hu
    simp [Ring] at hu ⊢
    have h := (Nat.div_lt_iff_lt_mul pos).mpr hu
    unfold wrap
    omega
  · intro u hu
    simp [Ring] at hu
    have h := (Nat.div_lt_iff_lt_mul pos).mpr hu
    have l : wrap m u<9*20 := by unfold wrap;omega
    rw [head_tail hu, head_tail l]
    exact wrap_neighbors mult pos hu
end RingContraction
