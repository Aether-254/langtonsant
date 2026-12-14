import LowThirteen
import NotchLargeCertificate
import NotchLargeStrip

/-!
# An eventual pointwise floor of seventeen black cells

In a cofinal cluster with cap sixteen the opposite eight-cell
charges force an empty persistent core. At cap seventeen an empty
core is still impossible; a singleton remains the only candidate.
These statements concern total marks, not seventeen marks outside an
arbitrary fixed region.
-/
namespace LangtonsAnt.LowBlack
open VirginCorner TimeReversal Notch

theorem Cluster.empty_eighteen {s : State} {k : Nat} (c : Cluster s k)
    (hf : FiniteSupport s.board) (he : c.marks = []) : 18 ≤ k := by
  apply Nat.le_of_not_lt
  intro hk
  let p := move c.pos (oppositeC c.dir)
  let d := oppositeC c.dir
  let w := localState d p (back s)
  have hw : FiniteSupport w.board := local_finite d p (s := back s) hf
  obtain ⟨xs,hx⟩ := hw
  obtain ⟨R,hR⟩ := radius_list (w.pos :: (back w).pos :: (back blank).pos :: xs)
  obtain ⟨J,hJ,hD⟩ := blank_distant (R+2500)
  obtain ⟨n,hn,j,hj,i,hi,hin,hq,hb⟩ := c.first_behind hf he J
  let v := localState d p (back (run s n))
  have hcore : c.core = whiteAt c.pos c.dir := by simp [core,he,whiteAt]
  have h₀ : localState d p (back c.core) = blank := by
    rw [hcore];exact local_reverse _ _
  have h₁ : localState d p c.core = back blank := by
    rw [hcore];exact local_forward _ _
  have hu : (back (run s n)).pos = (back c.core).pos := by
    simp only [back,core,(c.pose n hn).1,(c.pose n hn).2]
  have hd : (back (run s n)).dir = (back c.core).dir := congrArg oppositeC (c.pose n hn).2
  have hc : BlackContact blank v i := local_contact h₀ hu hd hb
  have hlast : run v n = w := by unfold v w;rw [localState_run,back_run]
  have hq' : v.board (run (back blank) j).pos = true := by
    rw [← h₁,localState_run]
    exact (local_black d p (back (run s n)) (run c.core j).pos).trans hq
  have hs : Small R (back (run v n)).pos := by rw [hlast];exact hR _ (by simp)
  have ht : Small R (back v).pos := by
    have hu' : (back v).pos = (back blank).pos := by simp only [back,hc.pos,hc.dir]
    rw [hu'];exact hR _ (by simp)
  have hf' : ∀ z, (run v n).board z = true → Small R z := by
    rw [hlast]
    exact fun z hz => hR z (by simp [hx z hz])
  have hm : Few v k := local_few d p (s := back (run s n)) (c.small n hn)
  obtain ⟨ys,hl,hy⟩ := hm
  have hsp : WideNotch.Sparse R v := by
    intro zs hz hm
    have hu' : zs ⊆ ys := fun z hh => hy z (hm z hh).2
    have := hz.length_le_of_subset hu'
    omega
  have hh := WideNotch.thin_of_reverse hs ht hf' ⟨ys,hy⟩ hsp
  obtain ⟨hpos,hneg⟩ := hD i hi j hj
  exact hh.blocked WideNotch.certified hc (by omega) (by omega)
    ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hq' (by rw [hlast];exact hR _ (by simp)) hf'

theorem Cluster.seventeen_singleton {s : State} (c : Cluster s 17) (hf : FiniteSupport s.board) :
    ∃ p, c.marks = [p] := by
  have hl := c.excess_sixteen
  cases he : c.marks with
  | nil => have := c.empty_eighteen hf he;omega
  | cons p ps =>
    rw [he,List.length_cons] at hl
    have hp : ps = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨p,by rw [hp]⟩

theorem eventual_seventeen (s : State) : Floor s 17 := by
  by_cases hf : FiniteSupport s.board
  · apply floor_of_no_cluster (k := 16) hf
    intro c
    have hl := c.excess_sixteen
    have he : c.marks = [] := List.length_eq_zero_iff.mp (by omega)
    have := c.empty_eighteen hf he
    omega
  · exact ⟨0,fun n _ xs hx => Nat.lt_of_not_le fun hl =>
      hf (finite_of_few (n := n) (k := 16) ⟨xs,hl,hx⟩)⟩

end LangtonsAnt.LowBlack
