import FoldPool

/-!
# Primitive length from the short-list reservoir

Write K=floor((B−2)/4)+1. An orbit of length m has total list
length (P−2m)/4 ≤ (B−2)m/4. The deficit below K per entry can
come only from the short lists, and a primitive orbit cannot use
any list twice. This gives a period-independent bound involving just
the short-list reservoir, rather than the whole pool.
-/

namespace LangtonsAnt.FreshPieces.Fold

def credit (K : Nat) (xs : List (List Int)) :=
  (xs.map (fun l => K-l.length)).sum

def reservoir (B : Nat) := credit (quota B+1) (starts B)

def capacity (B : Nat) :=
  (4*reservoir B)/(4*(quota B+1)+2-B)

variable {v : Point} {P B K : Nat} {l : List Int} {xs ys : List (List Int)}

theorem credit_mono (hd : xs.Nodup) (hs : xs ⊆ ys) : credit K xs≤credit K ys := by
  induction xs generalizing ys with
  | nil => simp [credit]
  | cons x xs ih =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp hd
    obtain ⟨p,q,rfl⟩ := List.append_of_mem (hs List.mem_cons_self)
    have hu : xs ⊆ p++q := by
      intro y hy
      have hh := hs (List.mem_cons_of_mem x hy)
      rw [List.mem_append,List.mem_cons] at hh
      rw [List.mem_append]
      rcases hh with h|h|h
      · exact .inl h
      · exact (hx (h ▸ hy)).elim
      exact .inr h
    have hh := ih hd hu
    simp only [credit,List.map_cons,List.map_append,List.sum_append,List.sum_cons] at hh ⊢
    omega

private theorem clip (xs : List (List Int)) (K : Nat) :
    credit (K+1) xs=credit (K+1) (xs.filter (fun l => decide (l.length≤K))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x.length≤K
    · simp only [List.filter_cons,hx,decide_true,ite_true,credit,List.map_cons,
        List.sum_cons] at ih ⊢
      rw [ih]
    simp only [List.filter_cons,hx,decide_false,Bool.false_eq_true,ite_false,credit,
      List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem deficits (xs : List (List Int)) (K : Nat) :
    K*xs.length≤(xs.map List.length).sum+credit K xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [credit,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ] at ih ⊢
    omega

private theorem lengths (P : Nat) (l : List Int) (n : Nat) :
    (((List.range n).map (climb P l)).map List.length).sum+n=columnMass P l n := by
  induction n with
  | zero => simp [columnMass]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_append,List.sum_append,columnMass]
    simp only [List.map_singleton,List.sum_singleton]
    omega

theorem orbit_traffic (ht : test v P l=true) :
    4*((orbit v P l).map List.length).sum+2*v.1.toNat=P := by
  have hh := test_column_mass ht
  rw [←lengths] at hh
  rw [orbit]
  omega

theorem orbit_credit (ht : test v P l=true) (hmin : NoShorter (seed P l) P)
    (hb : horizon v P l≤B) : credit (quota B+1) (orbit v P l)≤reservoir B := by
  rw [reservoir,clip]
  apply credit_mono (List.Nodup.sublist List.filter_sublist ((orbit_nodup_iff ht).mpr hmin))
  intro r hr
  obtain ⟨hh,hq⟩ := List.mem_filter.mp hr
  exact starts_iff.mpr ⟨of_decide_eq_true hq,horizon_pool ht hb hh⟩

theorem primitive_capacity (ht : test v P l=true) (hmin : NoShorter (seed P l) P)
    (hb : horizon v P l≤B) : v.1.toNat≤capacity B := by
  have hh := deficits (orbit v P l) (quota B+1)
  rw [orbit_length] at hh
  have he := orbit_credit ht hmin hb
  have hm := orbit_traffic ht
  have hp := horizon_period ht hb
  have hd : 0<4*(quota B+1)+2-B := by unfold quota;omega
  apply (Nat.le_div_iff_mul_le hd).mpr
  rw [Nat.mul_comm,Nat.sub_mul,Nat.add_mul,Nat.mul_assoc]
  omega

theorem primitive_period (ht : test v P l=true) (hmin : NoShorter (seed P l) P)
    (hb : horizon v P l≤B) : P≤B*capacity B :=
  Nat.le_trans (horizon_period ht hb) (Nat.mul_le_mul_left B (primitive_capacity ht hmin hb))

#print axioms credit_mono
#print axioms orbit_traffic
#print axioms orbit_credit
#print axioms primitive_capacity
#print axioms primitive_period

end LangtonsAnt.FreshPieces.Fold
