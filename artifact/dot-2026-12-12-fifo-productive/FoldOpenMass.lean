import FoldPrefix

/-!
# Charging every sufficiently deep vertex in an open path

Start at the first depth D beyond the reach of preterminal launches.
The n vertices at depths D through D+n−1 are charged to a flight
of length at most B·(D+n−1). The earlier D−1 cuts, while not yet
known to have lost all preterminal arrivals, each cost at least
one east step too.
-/

namespace LangtonsAnt.FreshPieces.Fold

def lag (B : Nat) := depth B-1

def trail (B : Nat) (l : List Int) (k : Nat) :=
  (List.range k).map (fun i => climb B l (depth B+i))

variable {B n i k : Nat} {l : List Int}

theorem trail_length (B : Nat) (l : List Int) (k : Nat) :
    (trail B l k).length=k := by simp only [trail,List.length_map,List.length_range]

theorem lag_succ (hb : 2≤B) : lag B+1=depth B := by
  unfold lag depth
  omega

theorem Prefix.hits (h : Prefix B l n) (hi : i≤n) :
    i≤ledger (seed B l) 1 (elapsed B l n) i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hh := h.count (Nat.succ_pos _) hi (elapsed_mono B l hi)
    rw [ledger,show 1+(i:Int)=(↑(i+1:Nat):Int) by omega]
    exact Nat.add_le_add (ih (by omega)) hh

theorem Prefix.score (h : Prefix B l n) (hi : lag B+k≤n) :
    lag B+k+((trail B l k).map List.length).sum ≤
      ledger (seed B l) 1 (elapsed B l n) (lag B+k) := by
  have hd := lag_succ (live_minimum h.head)
  induction k with
  | zero =>
    simpa only [trail,List.range_zero,List.map_nil,List.sum_nil,Nat.add_zero]
      using h.hits hi
  | succ k ih =>
    have hc := h.traffic (show depth B≤depth B+k by omega)
      (by omega) (elapsed_mono B l (show depth B+k≤n by omega))
    have hp := ih (by omega)
    rw [←Nat.add_assoc,ledger,show 1+((lag B+k:Nat):Int)=((depth B+k:Nat):Int) by omega]
    have he : trail B l (k+1)=trail B l k ++ [climb B l (depth B+k)] := by
      rw [trail,List.range_succ,List.map_append];rfl
    rw [he,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    omega

theorem Prefix.total (h : Prefix B l n) :
    4*ledger (seed B l) 1 (elapsed B l n) n≤(B+2)*n := by
  obtain ⟨hx,hd⟩ := seed_pose B l
  have hh := ledger_bound (s:=seed B l) (by rw [hd];rfl) 1 (elapsed B l n) n
  rw [hx,h.entry.1] at hh
  rw [Nat.add_mul]
  have := elapsed_le B l n
  omega

theorem Prefix.budget (h : Prefix B l (lag B+k)) :
    4*((trail B l k).map List.length).sum≤(B-2)*(lag B+k) := by
  have hc := h.score (Nat.le_refl _)
  have ht := h.total
  have hb := live_minimum h.head
  rw [Nat.sub_mul]
  rw [Nat.add_mul] at ht
  omega

#print axioms Prefix.hits
#print axioms Prefix.score
#print axioms Prefix.total
#print axioms Prefix.budget

end LangtonsAnt.FreshPieces.Fold
