import ChartMark

/-!
# The least vertex of a cycle, with a finite canonical selection rule
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

/-- The arbitrary finite search below constructs a certificate when needed.
    Its computation is not required to verify somebody else's chart. -/
def pivot (f : Nat → Option Nat) (C z : Nat) :=
  match Run.chase f z C z with
  | none => false
  | some k => (List.range k).all fun i => decide (z≤(walk f z i).getD z)

def Head (f : Nat → Option Nat) (z k : Nat) :=
  Circuit f z k ∧ ∀ i y, walk f z i=some y → z≤y

variable {f : Nat → Option Nat} {z y k i j C : Nat}

theorem shorten (hk : 0<k) (hl : walk f z k=some z) : ∃ j, Circuit f z j := by
  let s := (List.range (k+1)).filter (fun j => decide (0<j ∧ walk f z j=some z))
  have hs (j : Nat) : j∈s ↔ j≤k ∧ 0<j ∧ walk f z j=some z := by
    simp [s,Nat.lt_succ_iff]
  have hn := List.ne_nil_of_mem ((hs k).mpr ⟨Nat.le_refl k,hk,hl⟩)
  obtain ⟨ht,ha,hb⟩ := (hs _).mp (List.min_mem hn)
  refine ⟨s.min hn,ha,hb,fun j hj he => ?_⟩
  by_cases h : j≤k
  · exact List.min_le_of_mem ((hs j).mpr ⟨h,hj,he⟩)
  omega

theorem head_iff (hf : Closed f C) :
    pivot f C z=true ↔ ∃ k, Head f z k := by
  constructor
  · intro hp
    unfold pivot at hp
    cases he : Run.chase f z C z with
    | none => rw [he] at hp;contradiction
    | some k =>
      have hc : Circuit f z k := (Run.chase_iff.mp he).2
      refine ⟨k,hc,fun i y hw => ?_⟩
      rw [he] at hp
      have h := List.all_eq_true.mp hp (i%k) (List.mem_range.mpr (Nat.mod_lt _ hc.1))
      rw [Turns.loop_mod hc.2.1 i] at hw
      simpa [hw] using h
  rintro ⟨k,hc,hl⟩
  obtain ⟨x,hx,rfl,hk⟩ := circuit_iff.mp hc
  have he : Run.chase f (x 0) C (x 0)=some k :=
    Run.chase_iff.mpr ⟨first_bound hx hk hf,hc⟩
  rw [pivot,he]
  refine List.all_eq_true.mpr (fun i _ => ?_)
  simpa [follows_walk hx] using hl i (x i) (follows_walk hx i)

theorem least (hc : Circuit f z k) :
    ∃ i<k, ∃ y, walk f z i=some y ∧ Head f y k := by
  obtain ⟨x,hx,rfl,hk⟩ := circuit_iff.mp hc
  let s := (List.range k).map x
  have hs (y : Nat) : y∈s ↔ ∃ i<k, x i=y := by simp [s]
  have hn := List.ne_nil_of_mem ((hs _).mpr ⟨0,hk.1,rfl⟩)
  obtain ⟨i,hi,he⟩ := (hs _).mp (List.min_mem hn)
  have hw := follows_walk hx i
  refine ⟨i,hi,x i,hw,rotate hc hw,fun j y hy => ?_⟩
  have hh := split_walk f (x 0) i j
  rw [hw,Option.bind_some,hy] at hh
  rw [Turns.loop_mod hc.2.1 (i+j),follows_walk hx] at hh
  rw [he]
  exact List.min_le_of_mem ((hs _).mpr ⟨(i+j)%k,Nat.mod_lt _ hk.1,Option.some.inj hh⟩)

theorem only_head (hz : Head f z k) (hy : Head f y j) (hi : i<k)
    (hw : walk f z i=some y) : z=y :=
  Nat.le_antisymm (hz.2 _ _ hw) (hy.2 _ _ (back hz.1.2.1 (Nat.le_of_lt hi) hw))

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.shorten
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.head_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.least
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.only_head
