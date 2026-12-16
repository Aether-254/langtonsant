import SpindleTrue

/-!
# A first graph return implies the exact first trial and full physical test
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle

open Corner.Tip Punch.Bright

variable {f : Nat → Option Nat} {x : Nat → Nat}
variable {m : List Bool} {i j C z k : Nat}

theorem propagate (h : Path f x) (he : x i=x j) (n : Nat) : x (i+n)=x (j+n) := by
  induction n with
  | zero => exact he
  | succ n ih =>
    have hx := h (i+n)
    rw [ih,h (j+n)] at hx
    exact (Option.some.inj hx).symm

theorem first_bound (h : Path f x) (hf : First x k) (hc : Closed f C) : k≤C := by
  by_cases hh : k≤C
  · exact hh
  obtain ⟨i,j,hij,hj,he⟩ := repeat_index (fun i _ => (hc _ _ (h i)).1)
  have ht := propagate h he (k-j)
  rw [Nat.add_sub_of_le (by omega : j≤k),hf.2.1] at ht
  have := hf.2.2 (i+(k-j)) (by omega) ht
  omega

theorem graph_test (h : Circuit (advance m) z k) :
    let p := half m.length
    let a := fee m
    let s := body m z
    z<card m ∧ k≤card m ∧ decode m z<limit p a ∧
      firstHit s p a=some k ∧ Pass s p a k := by
  obtain ⟨x,hx,rfl,hf⟩ := circuit_iff.mp h
  let p := half m.length
  let a := fee m
  let s := body m (x 0)
  have hk := first_bound hx hf (closed m)
  have hn : k≤limit p a := Nat.le_trans hk (book.bounded m)
  have ht := raw hx
  have hu := (same_first hx k).mpr hf
  have hp : Pass s p a k := ht.pass hu.1 hu.2.1
  refine ⟨(closed m _ _ (hx 0)).1,hk,(ht.valid 0).bound,?_,hp⟩
  have he : (firstHit s p a).isSome=true :=
    List.find?_isSome.mpr ⟨k,List.mem_range.mpr (by omega),candidate_iff.mpr ⟨hu.1,hp.same⟩⟩
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp he
  obtain ⟨hj',_,hm⟩ := hit_bounds hj
  have hle := first_le hj hu.1 hp.same
  have hr := rail_pass (ht.rail 0) hj' hm
  have hs := hu.2.2 j hj' ((ht.period j).mpr hr.period)
  have : j=k := by omega
  exact this ▸ hj

def ticket (m : List Bool) (z : Nat) :=
  seed (half m.length) (fee m) (decode m z)

def Stamp (m : List Bool) (z k : Nat) :=
  true∈m ∧ seen (boxed (ticket m z)) m (anchor m) (tick (half m.length) k)=true

def Accept (m : List Bool) (z k : Nat) :=
  Circuit (advance m) z k ∧ Stamp m z k

theorem Accept.pool (h : Accept m z k) : (decode m z,k)∈Check.pool m := by
  obtain ⟨hc,hm,hs⟩ := h
  obtain ⟨_,_,hd,hf,hp⟩ := graph_test hc
  have hv := seen_iff.mp hs
  have hz : m.length∣tick (half m.length) k :=
    Nat.dvd_trans (half_dvd _) (Nat.dvd_mul_right _ _)
  have ho : Occurs m := ⟨List.length_pos_of_mem hm,boxed (ticket m z),_,boxed_legit _,
    hv.sound (anchor_data hm).1 hp.positive hz hp.sound.1⟩
  exact pool_iff.mpr ⟨hm,price ho 0,price ho 1,hd,attempt_iff.mpr ⟨hf,hp,hv⟩⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.propagate
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.first_bound
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.graph_test
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Accept.pool
