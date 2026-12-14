import FoldOpenMass

/-!
# Open-path deadline via the short-list reservoir

Do not wait to exhaust the whole pool. After subtracting the lag
needed to forget the input's preterminal history, each unrepeated
short list earns its deficit at most once. Long lists cannot supply
that deficit. Thus a sufficiently long live prefix has a repeated
list, with no global drift or period input. The lag correction is
the only change to the closed-orbit bound.
-/

namespace LangtonsAnt.FreshPieces.Fold

def openCapacity (B : Nat) :=
  (4*reservoir B + (B-2)*lag B)/(4*(quota B+1)+2-B)

def deadline (B : Nat) := lag B + (openCapacity B+1)

variable {B k : Nat} {l : List Int}

private theorem charge (xs : List (List Int)) (K : Nat) :
    (K+1)*xs.length≤(xs.map List.length).sum+
      credit (K+1) (xs.filter (fun r => decide (r.length≤K))) := by
  induction xs with
  | nil => simp [credit]
  | cons x xs ih =>
    by_cases hx : x.length≤K <;>
      simp only [credit,List.map_cons,List.sum_cons,List.filter_cons,hx,
        List.length_cons,Nat.mul_succ,decide_true,decide_false,Bool.false_eq_true,
        ite_true,ite_false] at ih ⊢ <;> omega

theorem Prefix.open_bound (h : Prefix B l (lag B+k)) (hd : (trail B l k).Nodup) :
    k≤openCapacity B := by
  have hg := charge (trail B l k) (quota B)
  rw [trail_length] at hg
  have hu : (trail B l k).filter (fun r => decide (r.length≤quota B)) ⊆ starts B := by
    intro r hr
    obtain ⟨hm,hq⟩ := List.mem_filter.mp hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have hh := List.mem_range.mp hi
    have := lag_succ (live_minimum h.head)
    exact starts_iff.mpr ⟨of_decide_eq_true hq,h.pool (by omega) (by omega)⟩
  have hc := credit_mono (K:=quota B+1) (hd.sublist List.filter_sublist) hu
  have hb := h.budget
  have hm := Nat.mul_le_mul_right k (live_minimum h.head)
  have hp : 0<4*(quota B+1)+2-B := by unfold quota;omega
  rw [openCapacity,reservoir]
  apply (Nat.le_div_iff_mul_le hp).mpr
  rw [Nat.mul_comm,Nat.sub_mul,Nat.add_mul,Nat.mul_assoc]
  rw [Nat.mul_add,Nat.sub_mul (B) 2 k] at hb
  omega

theorem Prefix.collision (h : Prefix B l (deadline B)) :
    ∃ i j, depth B≤i ∧ i<j ∧ j≤deadline B ∧ climb B l i=climb B l j := by
  apply Classical.byContradiction
  intro hn
  have hd : (trail B l (openCapacity B+1)).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j _ hj hij
    simp only [trail,List.getElem_map,List.getElem_range]
    intro he
    rw [trail_length] at hj
    have := lag_succ (live_minimum h.head)
    exact hn ⟨_,_,by omega,by omega,by rw [deadline];omega,he⟩
  exact Nat.not_succ_le_self _ (h.open_bound hd)

#print axioms Prefix.open_bound
#print axioms Prefix.collision

end LangtonsAnt.FreshPieces.Fold
