import PassageOccupation
import PassageUpperSpeed

/-!
# Effective finite speed threshold

The additive slack for requested charge k is at most
2^(2^(2*k-1)) for k positive. A run with no translating certificate pays
at least (k*distance - slack k)/2 steps at every scale, with no assumptions
on stack heights, fiber widths, or backtracking.
-/
namespace LangtonsAnt.FinitePassage
open Catalogue

/-- The slack counts short records (length at most k) remaining at the horizon. -/
def slack (k : Nat) : Nat := k*k*capacity k (k-1)

theorem catalogue_bound {s : State} {A : Int} {N : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hd : DistinctThrough s A N) (k : Nat)
    {xs : List Int} (hn : xs.Nodup)
    (hx : ∀ X ∈ xs, A ≤ X ∧ ∃ i ≤ N, X ≤ (run s i).pos.1) :
    k*xs.length ≤ 2*N + slack k := by
  by_cases hk : k = 0
  · simp [hk]
  obtain ⟨ys,zs,ny,nz,hl,hy,hz⟩ := split_list xs
    (fun X => k ≤ (stack X s N).length) hn
  have h1 := expensive_bound (s := s) (N := N) (D := k) ny (fun X h => (hy X h).2)
  obtain ⟨us,vs,nu,nv,hl',hu,hv⟩ := split_list zs (Expired s N k k) nz
  have h2 : k*us.length ≤ N := by
    have h := expired_bound h₀ hw hd (Nat.le_refl _) (k := k) (J := k) nu (by
      intro X h
      obtain ⟨hz',hh⟩ := hu X h
      exact ⟨(hx X (hz X hz').1).1,hh⟩)
    rw [Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by omega)
  have h3 : k*vs.length ≤ slack k := by
    unfold slack
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ (Nat.le_trans ?_ (library_length k))
    refine slot_bound h₀ hw hd (Nat.le_refl _) (fun _ h => library_ne_nil h) nv ?_
    intro X h
    obtain ⟨hz',hne⟩ := hv X h
    obtain ⟨hx',hs⟩ := hz X hz'
    obtain ⟨ha,hr⟩ := hx X hx'
    have hf : ∀ j < k, fee s X (shelf k j) N < deadline k j :=
      fun j hj => Nat.lt_of_not_le (fun hh => hne ⟨j,hj,hh⟩)
    have hp := reached_occupied (Int.lt_of_lt_of_le h₀ ha) hr
    obtain ⟨j,hj,_,hmem⟩ := (short_valid (Nat.le_refl _) hf (by omega)).resolve_left hp
    exact ⟨ha,List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,hmem⟩⟩
  rw [hl,hl',Nat.mul_add,Nat.mul_add]
  omega

theorem catalogue_reach {s : State} {A : Int} {N : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hd : DistinctThrough s A N) (k : Nat) {i : Nat} (hi : i ≤ N) :
    k*reach s A i ≤ 2*N + slack k := by
  let xs := (List.range (reach s A i)).map fun j : Nat => A + j
  have hn : xs.Nodup :=
    List.nodup_iff_pairwise_ne.mpr ((List.nodup_iff_pairwise_ne.mp List.nodup_range).map
      (fun j : Nat => A+j) (fun _ _ h => by omega))
  have hx : ∀ X ∈ xs, A ≤ X ∧ ∃ t ≤ N, X ≤ (run s t).pos.1 := by
    intro X h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hj
    unfold reach at this
    exact ⟨by omega,i,hi,by omega⟩
  simpa only [xs,List.length_map,List.length_range] using catalogue_bound h₀ hw hd k hn hx

theorem catalogue_trigger {s : State} {A : Int} {N k : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hfast : 2*N + slack k < k*reach s A N) :
    ∃ u P : Nat, ∃ v : Point, 0 < P ∧ u+P ≤ N ∧ 0 < v.1 ∧ HighwayFrom s u P v ∧
      ∀ j, readColor s (u+j+P) = readColor s (u+j) := by
  have h : ¬ DistinctThrough s A N := fun hd =>
    Nat.not_le.mpr hfast (catalogue_reach h₀ hw hd k (Nat.le_refl _))
  unfold DistinctThrough at h
  simp only [Classical.not_forall, Classical.not_not] at h
  obtain ⟨n,hn,X,Y,hx,hxy,hy,H,J,he⟩ := h
  obtain ⟨u,P,hp,hum,hh,hr⟩ := finite_passage_shift (s := s) (N := n)
    (Int.lt_of_lt_of_le h₀ hx) hxy (fun p h => hw p (Int.le_trans hx h)) hy he
  exact ⟨u,P,(Y-X,J-H-(Y-X)),hp,by omega,by dsimp; omega,hh,hr⟩

private theorem square_scale (k : Nat) : 2*(k*k)+1 ≤ 2^(2^k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hz : k = 0
    · subst k; decide
    have hp := Nat.le_mul_of_pos_left k (show 0 < k by omega)
    have hq := Nat.le_mul_of_pos_left (k*k) (show 0 < k*k by omega)
    rw [Nat.pow_succ,Nat.mul_two,Nat.pow_add]
    refine Nat.le_trans ?_ (Nat.mul_le_mul ih ih)
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    rw [Nat.mul_assoc 2 (k*k),Nat.mul_left_comm (k*k) 2]
    omega

/-- Explicit double-exponential upper bound, not merely an unspecified
constant depending on the desired speed. -/
theorem slack_bound {k : Nat} (hk : 0 < k) : slack k ≤ 2^(2^(2*k-1)) := by
  have hp : 0 < 2^(k-1) := Nat.pow_pos (by decide)
  calc
    slack k ≤ (2*(k*k)+1)*capacity k (k-1) := Nat.mul_le_mul_right _ (by omega)
    _ = (2*(k*k)+1)^(2^(k-1)) := by
      rw [capacity,Nat.mul_comm,← Nat.pow_succ,show Nat.succ (2^(k-1)-1)=2^(k-1) by omega]
    _ ≤ (2^(2^k))^(2^(k-1)) := Nat.pow_le_pow_left (square_scale k) _
    _ = 2^(2^(2*k-1)) := by
      rw [← Nat.pow_mul,← Nat.pow_add, show k+(k-1)=2*k-1 by omega]

theorem scale_fits {N : Nat} (h : 0 < N.log2.log2) :
    slack ((N.log2.log2+1)/2) ≤ N := by
  have hn : N ≠ 0 := by intro h';rw [h',Nat.log2_zero,Nat.log2_zero] at h;omega
  have hn' : N.log2 ≠ 0 := by intro h';rw [h',Nat.log2_zero] at h;omega
  apply Nat.le_trans (slack_bound (by omega))
  rw [← Nat.le_log2 hn,← Nat.le_log2 hn']
  omega

/-- Integer log-log bound for *every* record by time N. -/
theorem loglog_reach {s : State} {A : Int} {N : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hd : DistinctThrough s A N) {i : Nat} (hi : i ≤ N) :
    N.log2.log2 * reach s A i ≤ 6*N := by
  by_cases hz : N.log2.log2 = 0
  · simp [hz]
  let k := (N.log2.log2+1)/2
  have h := catalogue_reach h₀ hw hd k hi
  have hs : slack k ≤ N := scale_fits (by omega)
  have hm := Nat.mul_le_mul_right (reach s A i) (show N.log2.log2 ≤ 2*k by dsimp [k];omega)
  rw [Nat.mul_assoc] at hm
  omega

end LangtonsAnt.FinitePassage
