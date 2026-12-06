import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace CliqueIndex

open PEqualNP

open CircuitLowerBounds

private def msg (p : ℕ → Bool) (a : ℕ → Bool) (g : Gate) : Bool :=
  g.op.eval ((g.inputs.filter p).map a)

private theorem gate_eq {p a a' u v : ℕ → Bool} {g : Gate}
    (op : g.op = .and ∨ g.op = .or)
    (hl : ∀ i, p i = true → u i = a i ∧ v i = a' i)
    (hr : ∀ i, p i = false → u i = v i)
    (hm : msg p a g = msg p a' g) :
    g.op.eval (g.inputs.map u) = g.op.eval (g.inputs.map v) := by
  apply Bool.eq_iff_iff.mpr
  replace hm := Bool.eq_iff_iff.mp hm
  rcases op with h | h
  · simp only [msg, h, GateOp.eval, List.all_map, Function.id_comp,
      List.all_eq_true, List.mem_filter] at hm ⊢
    constructor <;> intro h i hi <;> cases hp : p i <;> grind
  · simp only [msg, h, GateOp.eval, List.any_map, Function.id_comp,
      List.any_eq_true, List.mem_filter] at hm ⊢
    constructor <;> rintro ⟨i, hi, hv⟩ <;> cases hp : p i <;> grind

private theorem run_eq (gs : List Gate) (p a a' : ℕ → Bool)
    (w z : List Bool) (hsize : w.length = z.length)
    (hp : ∀ i, p i = true → i < w.length)
    (hl : ∀ i, p i = true → w.getD i false = a i ∧ z.getD i false = a' i)
    (hr : ∀ i, p i = false → w.getD i false = z.getD i false)
    (hops : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (hm : ∀ g ∈ gs, msg p a g = msg p a' g) :
    ∀ i, p i = false →
      (gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) w).getD i false =
      (gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) z).getD i false := by
  induction gs generalizing w z with
  | nil => exact hr
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have he := gate_eq (hops g (by simp)) hl hr (hm g (by simp))
    rw [he]
    apply ih
    · simp [hsize]
    · intro i hi
      simp only [List.length_append, List.length_singleton]
      exact Nat.lt_succ_of_lt (hp i hi)
    · intro i hi
      rw [List.getD_append _ _ _ _ (hp i hi), List.getD_append _ _ _ _ (hsize ▸ hp i hi)]
      exact hl i hi
    · intro i hi
      by_cases hw : i < w.length
      · rw [List.getD_append _ _ _ _ hw, List.getD_append _ _ _ _ (hsize ▸ hw)]
        exact hr i hi
      · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hsize]
    · exact fun g hg => hops g (by simp [hg])
    · exact fun g hg => hm g (by simp [hg])

def row (N : ℕ) (p a b : ℕ → Bool) : List Bool :=
  List.ofFn fun i : Fin N => if p i then a i else b i

private def owner (N : ℕ) (p : ℕ → Bool) (i : ℕ) : Bool :=
  decide (i < 2*N) && p (if i < N then i else i-N)

private def literal (N : ℕ) (a : ℕ → Bool) (i : ℕ) : Bool :=
  if i < N then a i else !(a (i-N))

private theorem read_row (N : ℕ) (p a b : ℕ → Bool) (i : ℕ) :
    let x := row N p a b
    (x ++ x.map (fun v => !v)).getD i false =
      if i < 2*N then
        if owner N p i then literal N a i else literal N b i
      else false := by
  dsimp only
  by_cases h : i < N
  · rw [List.getD_append _ _ _ _ (by simpa [row] using h)]
    simp [row, owner, literal, List.getD_eq_getElem?_getD, h,
      show i < 2*N by omega]
  · rw [List.getD_append_right _ _ _ _ (by simpa [row] using Nat.le_of_not_gt h)]
    by_cases hh : i < 2*N
    · cases hv : p (i-N) <;> simp [row, List.map_ofFn, List.getD_eq_getElem?_getD,
        owner, literal, h, hh, show i-N < N by omega, hv]
    · simp [row, List.map_ofFn, List.getD_eq_getElem?_getD,
        hh, show ¬ i-N < N by omega]

private theorem indist {C : Circuit} {N : ℕ} {p a a' b : ℕ → Bool}
    (ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or) (ho : owner N p C.output = false)
    (hm : ∀ g ∈ C.gates, msg (owner N p) (literal N a) g = msg (owner N p) (literal N a') g) :
    let x := row N p a b
    let y := row N p a' b
    C.eval (x ++ x.map (fun v => !v)) = C.eval (y ++ y.map (fun v => !v)) := by
  apply run_eq C.gates (owner N p) (literal N a) (literal N a')
  · simp [row]
  · intro i hi
    simp [owner] at hi
    simp [row]; omega
  · intro i hi
    have hh : i < 2*N := by simpa [owner] using (Bool.and_eq_true_iff.mp hi).1
    rw [read_row, read_row]; simp [hh, hi]
  · intro i hi
    rw [read_row, read_row]; simp [hi]
  · exact ops
  · exact hm
  · exact ho

private theorem inputStable (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < w.length) :
    (gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) w).getD j false
      = w.getD j false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    dsimp only [List.foldl_cons]
    rw [ih _ (by simp; omega)]
    exact List.getD_append _ _ _ _ hj

theorem indexCost (t N : ℕ) (ht : 2≤t) (C : Circuit) (p : ℕ → Bool)
    (a : (Fin t → Bool) → ℕ → Bool) (b : Fin t → ℕ → Bool)
    (ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or)
    (query : ∀ r i, let x := row N p (a r) (b i)
      C.eval (x ++ x.map (fun u => !u)) = true ↔ r i = true) : t ≤ C.size := by
  classical
  have off : owner N p C.output=false := by
    cases ho : owner N p C.output with
    | false => rfl
    | true =>
      exfalso
      have hi : C.output<2*N := by simpa [owner] using (Bool.and_eq_true_iff.mp ho).1
      let i : Fin t := ⟨0,by omega⟩
      let j : Fin t := ⟨1,by omega⟩
      let r := fun z : Fin t => decide (z.val=0)
      have same (z : Fin t) : let x := row N p (a r) (b z)
          C.eval (x ++ x.map (fun u => !u)) = literal N (a r) C.output := by
        dsimp only
        rw [Circuit.eval,Circuit.wires,inputStable]
        · rw [read_row]; simp only [hi,ho,ite_true]
        · simpa [row, two_mul] using hi
      have one := (query r i).mpr (by rfl)
      have two := (query r j).mp ((same j).trans ((same i).symm.trans one))
      simp [r,j] at two
  let sig := fun (r : Fin t → Bool) (i : Fin C.size) =>
    msg (owner N p) (literal N (a r)) (C.gates[i.val]'i.isLt)
  have hinj : Function.Injective sig := by
    intro r r' hh
    have hm : ∀ g ∈ C.gates, msg (owner N p) (literal N (a r)) g =
        msg (owner N p) (literal N (a r')) g := by
      intro g hg
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
      exact congrFun hh ⟨i, hi⟩
    funext i
    have e := indist (b:=b i) ops off hm
    exact Bool.eq_iff_iff.mpr ((query r i).symm.trans ((Bool.eq_iff_iff.mp e).trans (query r' i)))
  have hcard := Fintype.card_le_of_injective sig hinj
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hcard

end CliqueIndex

namespace CliqueHost

def H (e : Fin t → Fin n × Fin n) (i j : Fin n) := ∃ u, e u=(i,j)
def selected (e : Fin t → Fin n × Fin n) (r : Fin t → Bool) (i j : Fin n) :=
  ∃ u, e u=(i,j) ∧ r u=true

def hasK (n k : ℕ) (rel : Fin n → Fin n → Prop) :=
  ∃ S : Finset (Fin n), S.card=k ∧ ∀ i∈S, ∀ j∈S, i.val<j.val → rel i j

def Q (A : Finset (Fin n)) (e : Fin t → Fin n × Fin n) (q : Fin t) :=
  insert (e q).1 (insert (e q).2 A)

theorem query (e : Fin t → Fin n × Fin n) (A : Finset (Fin n)) (k : ℕ)
    (card : A.card+2=k) (inj : Function.Injective e)
    (ord : ∀ u, (e u).1.val<(e u).2.val)
    (out : ∀ u, (e u).1∉A ∧ (e u).2∉A)
    (noK : ¬hasK n k (H e)) (r : Fin t → Bool) (q : Fin t) :
    hasK n k (fun i j => (H e i j ∧ selected e r i j) ∨
       (¬H e i j ∧ i∈Q A e q ∧ j∈Q A e q)) ↔ r q=true := by
  classical
  have sep : (e q).1 ≠ (e q).2 := fun eq => (Nat.ne_of_lt (ord q)) (congrArg Fin.val eq)
  have pair {i j : Fin n} (hi : i ∈ Q A e q) (hj : j ∈ Q A e q)
      (ia : i∉A) (ja : j∉A) (lt : i.val<j.val) : e q=(i,j) := by
    have mem {v : Fin n} (h : v∈Q A e q) (na : v∉A) : v=(e q).1 ∨ v=(e q).2 := by
      simpa [Q,na] using h
    rcases mem hi ia with h1|h1 <;> rcases mem hj ja with h2|h2
    · rw [h1,h2] at lt; omega
    · rw [h1,h2]
    · rw [h1,h2] at lt; have := ord q; omega
    · rw [h1,h2] at lt; omega
  have qcard : (Q A e q).card=k := by
    rw [Q,Finset.card_insert_of_notMem (by simpa [sep] using (out q).1),
      Finset.card_insert_of_notMem (out q).2]; omega
  constructor
  · rintro ⟨S,sc,cl⟩
    have inside : S⊆Q A e q := by
      by_contra h
      obtain ⟨v,vs,vq⟩ := Finset.not_subset.mp h
      have va : v∉A := fun av => vq (by simp [Q,av])
      have none (a : Fin n) (as' : a∈S) : a∉A := by
        intro aa
        have ne : a≠v := fun e => va (e ▸ aa)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with av|vv
        · rcases cl a as' v vs av with ⟨⟨u,hu⟩,_⟩|⟨_,_,hv⟩
          · exact (out u).1 ((congrArg Prod.fst hu).symm ▸ aa)
          · exact vq hv
        · rcases cl v vs a as' vv with ⟨⟨u,hu⟩,_⟩|⟨_,hv,_⟩
          · exact (out u).2 ((congrArg Prod.snd hu).symm ▸ aa)
          · exact vq hv
      apply noK
      refine ⟨S,sc,fun i hi j hj lt => ?_⟩
      rcases cl i hi j hj lt with ⟨he,_⟩|⟨_,qi,qj⟩
      · exact he
      · exact ⟨q,pair qi qj (none i hi) (none j hj) lt⟩
    have eq := Finset.eq_of_subset_of_card_le inside (by omega)
    have lc : (e q).1∈S := by rw [eq]; simp [Q]
    have rc : (e q).2∈S := by rw [eq]; simp [Q]
    rcases cl _ lc _ rc (ord q) with ⟨_,u,eu,ru⟩|⟨nh,_⟩
    · have eq' : u=q := inj (by simpa using eu)
      exact eq' ▸ ru
    · exact False.elim (nh ⟨q,rfl⟩)
  · intro hit
    refine ⟨Q A e q,qcard,fun i hi j hj lt => ?_⟩
    by_cases h : H e i j
    · obtain ⟨u,hu⟩ := h
      have ia : i∉A := fun ai => (out u).1 ((congrArg Prod.fst hu).symm ▸ ai)
      have ja : j∉A := fun aj => (out u).2 ((congrArg Prod.snd hu).symm ▸ aj)
      have key := pair hi hj ia ja lt
      exact Or.inl ⟨⟨q,key⟩,q,key,hit⟩
    · exact Or.inr ⟨h,hi,hj⟩

end CliqueHost

namespace CliqueHost
open PEqualNP.CircuitLowerBounds
private def idx (i j : ℕ) := j.choose 2 + i

private theorem idx_lt {i j l : ℕ} (h : i < j) (h' : j < l) :
    idx i j < l.choose 2 := by
  have hh := Nat.choose_le_choose 2 (show j+1 ≤ l by omega)
  rw [Nat.choose_succ_succ j 1, Nat.choose_one_right] at hh
  change j + j.choose 2 ≤ l.choose 2 at hh
  unfold idx
  omega

private theorem idx_inj {i j u v : ℕ} (h : i < j) (h' : u < v)
    (e : idx i j = idx u v) : i = u ∧ j = v := by
  have hh : j = v := by
    rcases lt_trichotomy j v with hj | hj | hj
    · have := idx_lt h hj
      unfold idx at e this; omega
    · exact hj
    · have := idx_lt h' hj
      unfold idx at e this; omega
  subst v
  exact ⟨Nat.add_left_cancel e, rfl⟩

noncomputable def bits (R : Fin n → Fin n → Prop) (u : ℕ) : Bool := by
  classical
  exact decide (∃ i j : Fin n, i.val<j.val ∧ idx i.val j.val=u ∧ R i j)

private theorem bit_iff (R : Fin n → Fin n → Prop) {i j : Fin n} (lt : i.val<j.val) :
    bits R (idx i.val j.val)=true ↔ R i j := by
  classical
  simp only [bits,decide_eq_true_eq]
  constructor
  · rintro ⟨u,v,uv,eq,h⟩
    obtain ⟨hi,hj⟩ := idx_inj uv lt eq
    exact (Fin.ext hi : u=i) ▸ (Fin.ext hj : v=j) ▸ h
  · exact fun h => ⟨i,j,lt,rfl,h⟩

theorem physical (n k t : ℕ) (C : Circuit) (ht : 2≤t)
    (ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or)
    (spec : ∀ x : List Bool, x.length=n.choose 2 →
      (C.eval (x ++ x.map (fun u => !u))=true ↔ ∃ S : Finset (Fin n),
        S.card=k ∧ ∀ i∈S, ∀ j∈S, i.val<j.val →
        x.getD (j.val*(j.val-1)/2+i.val) false=true))
    (e : Fin t → Fin n × Fin n) (A : Finset (Fin n))
    (card : A.card+2=k) (inj : Function.Injective e)
    (ord : ∀ u, (e u).1.val<(e u).2.val)
    (out : ∀ u, (e u).1∉A ∧ (e u).2∉A)
    (noK : ¬hasK n k (H e)) : t≤C.size := by
  classical
  apply CliqueIndex.indexCost t (n.choose 2) ht C (bits (H e)) (fun r => bits (selected e r))
    (fun q => bits (fun i j => i∈Q A e q ∧ j∈Q A e q)) ops
  intro r q
  let x := CliqueIndex.row (n.choose 2) (bits (H e)) (bits (selected e r))
    (bits (fun i j => i∈Q A e q ∧ j∈Q A e q))
  have atEdge (i j : Fin n) (lt : i.val<j.val) :
      x.getD (j.val*(j.val-1)/2+i.val) false=true ↔
        (H e i j ∧ selected e r i j) ∨ (¬H e i j ∧ i∈Q A e q ∧ j∈Q A e q) := by
    have le := idx_lt lt j.isLt
    rw [← Nat.choose_two_right]
    change x.getD (idx i.val j.val) false=true ↔ _
    simp only [x,CliqueIndex.row,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
      dite_eq_left le,Option.getD_some]
    by_cases h : H e i j
    · rw [if_pos ((bit_iff _ lt).mpr h),bit_iff _ lt]; simp [h]
    · rw [if_neg (fun v => h ((bit_iff _ lt).mp v)),bit_iff _ lt]; simp [h]
  apply (spec x (by simp [x,CliqueIndex.row])).trans
  apply Iff.trans _ (query e A k card inj ord out noK r q)
  constructor
  · rintro ⟨S,sc,h⟩
    exact ⟨S,sc,fun i hi j hj lt => (atEdge i j lt).mp (h i hi j hj lt)⟩
  · rintro ⟨S,sc,h⟩
    exact ⟨S,sc,fun i hi j hj lt => (atEdge i j lt).mpr (h i hi j hj lt)⟩

end CliqueHost
namespace CliqueHost
open PEqualNP.CircuitLowerBounds

theorem colorObstruction (e : Fin t → Fin n × Fin n) (color : Fin n → Fin s)
    (small : s<k) (proper : ∀ u, color (e u).1 ≠ color (e u).2) : ¬hasK n k (H e) := by
  rintro ⟨S,sc,cl⟩
  have sep {x y : Fin n} (h : H e x y) : color x ≠ color y := by
    obtain ⟨u,hu⟩ := h
    have l : (e u).1=x := congrArg Prod.fst hu
    have r : (e u).2=y := congrArg Prod.snd hu
    rw [←l,←r]; exact proper u
  have mono : Function.Injective (fun i : S => color i.val) := by
    intro i j h
    apply Subtype.ext
    by_contra ne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with lt|lt
    · exact sep (cl _ i.property _ j.property lt) h
    · exact sep (cl _ j.property _ i.property lt) h.symm
  have count := Fintype.card_le_of_injective _ mono
  simp only [Fintype.card_fin, Fintype.card_coe] at count
  omega

theorem bipartite (n k m : ℕ) (C : Circuit) (hk : 3≤k) (hm : 2≤m) (room : 2*m+(k-2)≤n)
    (ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or)
    (spec : ∀ x : List Bool, x.length=n.choose 2 →
      (C.eval (x ++ x.map (fun u => !u))=true ↔ ∃ S : Finset (Fin n),
        S.card=k ∧ ∀ i∈S, ∀ j∈S, i.val<j.val →
        x.getD (j.val*(j.val-1)/2+i.val) false=true)) : m*m≤C.size := by
  classical
  have pos : 0<m := by omega
  have left (v : Fin (m*m)) : v.val/m<m :=
    (Nat.div_lt_iff_lt_mul pos).mpr v.isLt
  have right (v : Fin (m*m)) : v.val%m<m := Nat.mod_lt _ pos
  let e (v : Fin (m*m)) : Fin n × Fin n :=
    (⟨v.val/m,by have := left v; omega⟩, ⟨m+v.val%m,by have := right v; omega⟩)
  let pad : Fin (k-2) ↪ Fin n :=
    ⟨fun i => ⟨2*m+i.val,by have := i.isLt; omega⟩,
      fun i j eq => Fin.ext (by have h := congrArg Fin.val eq; dsimp at h; omega)⟩
  let A := Finset.univ.map pad
  have away {i : Fin n} (bound : i.val<2*m) : i∉A := by
    intro h
    obtain ⟨j,_,eq⟩ := Finset.mem_map.mp h
    have eq' := congrArg Fin.val eq
    change 2*m+j.val=i.val at eq'
    omega
  have inj : Function.Injective e := by
    intro u v eq
    have l := congrArg (fun p : Fin n × Fin n => p.1.val) eq
    have r := congrArg (fun p : Fin n × Fin n => p.2.val) eq
    dsimp [e] at l r
    have r' : u.val%m=v.val%m := by omega
    apply Fin.ext
    calc u.val = u.val%m+m*(u.val/m) := (Nat.mod_add_div _ _).symm
         _ = v.val%m+m*(v.val/m) := by rw [l,r']
         _ = v.val := Nat.mod_add_div _ _
  have large : 2≤m*m := calc 2 ≤ 2*2 := by decide
                               _ ≤ m*m := Nat.mul_le_mul hm hm
  apply physical n k (m*m) C large ops spec e A
  · simp [A]; omega
  · exact inj
  · intro i; dsimp [e]; have := left i; omega
  · intro i; exact ⟨away (by dsimp [e]; have := left i; omega),
                     away (by dsimp [e]; have := right i; omega)⟩
  · let color (v : Fin n) : Fin 2 := if v.val<m then 0 else 1
    apply colorObstruction e color (by omega : 2<k)
    intro u
    simp [color,e,left u,show ¬m+u.val%m<m by omega]

end CliqueHost
namespace CliqueHost
open PEqualNP.CircuitLowerBounds

theorem boundedK (K : ℕ) : ∃ c : ℝ, 0<c ∧ ∀ (d k : ℕ), 3≤k → k≤K → ∃ n0 : ℕ,
    ∀ (n : ℕ) (C : Circuit), n0≤n →
    (∀ g ∈ C.gates, g.op = .and ∨ g.op = .or) → C.depth (2*n.choose 2)≤d →
    (∀ x : List Bool, x.length=n.choose 2 →
      (C.eval (x ++ x.map (fun u => !u))=true ↔ ∃ S : Finset (Fin n),
        S.card=k ∧ ∀ i∈S, ∀ j∈S, i.val<j.val →
          x.getD (j.val*(j.val-1)/2+i.val) false=true)) → (n:ℝ)^(c*(k:ℝ))≤(C.size:ℝ) := by
  refine ⟨((K:ℝ)+1)⁻¹,by positivity,?_⟩
  intro d k hk hkK
  refine ⟨2*k+16,?_⟩
  intro n C hn ops _ spec
  let m := (n-(k-2))/2
  have mm : 4≤m := by dsimp [m]; omega
  have nm : n≤4*m := by dsimp [m]; omega
  have sq := bipartite n k m C hk (by omega) (by dsimp [m]; omega) ops spec
  have hnC : n≤C.size := nm.trans ((Nat.mul_le_mul_right m mm).trans sq)
  have base : (1:ℝ)≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have exp : ((K:ℝ)+1)⁻¹*(k:ℝ)≤1 := by
    have bound : (k:ℝ)≤(K:ℝ)+1 := by exact_mod_cast (show k≤K+1 by omega)
    rw [mul_comm,←div_eq_mul_inv]
    exact (div_le_one (by positivity)).2 bound
  calc (n:ℝ)^(((K:ℝ)+1)⁻¹*(k:ℝ)) ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le base exp
       _ = n := Real.rpow_one _
       _ ≤ (C.size:ℝ) := by exact_mod_cast hnC

end CliqueHost
