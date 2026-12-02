import PEqualNP.Defs
namespace PEqualNP.Outside.Sweep32577.Energy
open scoped BigOperators

theorem list_sq {B : Type*} [DecidableEq B] (L : List B) (d : B→ℝ) :
    (L.map d).sum^2 ≤ (L.length:ℝ)^2 * ∑b∈L.toFinset,(d b)^2 := by
  classical
  have one (i : Fin L.length) :
      (d (L.get i))^2 ≤ ∑b∈L.toFinset,(d b)^2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg (d b)) (List.mem_toFinset.mpr (List.get_mem L i))
  have a := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L.length))
    (fun _ => (1:ℝ)) (fun i => d (L.get i))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at a
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  have e : (L.map d).sum=∑i:Fin L.length,d (L.get i) := by
    conv_lhs => rw [←List.ofFn_get L,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [e]
  calc
    _ ≤ _ := a
    _ ≤ (L.length:ℝ) * ((L.length:ℝ) * ∑b∈L.toFinset,(d b)^2) :=
      mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)
    _ = _ := by ring

theorem sum_load {A B : Type*} [DecidableEq A] [DecidableEq B]
    (pairs : Finset A) (edges : Finset B) (paths : A→List B) (length load : Nat)
    (len : ∀p∈pairs,(paths p).length≤length)
    (use : ∀p∈pairs,∀b∈paths p,b∈edges)
    (traffic : ∀b∈edges,(pairs.filter (fun p => b∈paths p)).card≤load) (d : B→ℝ) :
    (∑p∈pairs,((paths p).map d).sum^2) ≤ (length:ℝ)^2 * load * (∑b∈edges,(d b)^2) := by
  classical
  have lift (p : A) (hp : p∈pairs) :
      (∑b∈(paths p).toFinset,(d b)^2)=∑b∈edges,if b∈paths p then (d b)^2 else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext b
    simp only [List.mem_toFinset,Finset.mem_filter]
    exact ⟨fun h => ⟨use p hp b h,h⟩,And.right⟩
  have gather (b : B) : (∑p∈pairs,if b∈paths p then (d b)^2 else 0) =
      ((pairs.filter (fun p => b∈paths p)).card:ℝ)*(d b)^2 := by
    rw [←Finset.sum_filter]
    simp
  calc
    _ ≤ ∑p∈pairs,(length:ℝ)^2*(∑b∈(paths p).toFinset,(d b)^2) := by
      apply Finset.sum_le_sum
      intro p hp
      apply (list_sq (paths p) d).trans
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      gcongr
      exact_mod_cast len p hp
    _ = (length:ℝ)^2*(∑b∈edges, ((pairs.filter (fun p => b∈paths p)).card:ℝ)*(d b)^2) := by
      rw [←Finset.mul_sum]
      congr 1
      calc
        _ = ∑p∈pairs,∑b∈edges,if b∈paths p then (d b)^2 else 0 :=
          Finset.sum_congr rfl lift
        _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun b _ => gather b)
    _ ≤ (length:ℝ)^2*(∑b∈edges,(load:ℝ)*(d b)^2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro b hb
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast traffic b hb) (sq_nonneg _)
    _ = _ := by rw [←Finset.mul_sum,mul_assoc]
end PEqualNP.Outside.Sweep32577.Energy
