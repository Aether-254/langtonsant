import CurrentMass

/-!
# Currents at an arbitrary cut depth

Both moments are computed by the one-way crossings below the layer.
These formulas need no assumptions on the probabilities or numbers
of the two through directions.
-/
namespace LangtonsAnt.OddTransit.Current
open TwoCellDiagonal Light
variable {P : Nat} {r : Nat → Bool} {t : Int}

def Profile (P : Nat) (r : Nat → Bool) (t : Int) :=
  ((wordDrift P r).1 ∣ net P r t (x r) - spin P r t) ∧
  net P r t (score P r) =
    2*(mass P r t:Int)*(wordDrift P r).1 - (P:Int)*spin P r t

theorem profile_next (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (ht : Profile P r t) : Profile P r (t+1) := by
  constructor
  · have ha := Int.dvd_add (x_step h hz t) ht.1
    obtain ⟨u,hu⟩ := ha
    rw [spin_step]
    exact ⟨u,by omega⟩
  · rw [clock_step h hz,ht.2,mass_step,spin_step,Int.natCast_add,Int.mul_add,Int.mul_add,
      Int.add_mul,Int.mul_sub,← Int.mul_assoc (up P r t:Int),Int.mul_comm (up P r t:Int) 2,
      Int.mul_comm (up P r t:Int) (shift t * (P:Int)),
      Int.mul_comm (shift t) (P:Int),Int.mul_assoc (P:Int) (shift t),Int.mul_comm (shift t) (up P r t:Int)]
    omega

theorem profile (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (ht : botLayer P r ≤ t) : Profile P r t := by
  obtain ⟨d,hd⟩ : ∃ d : Nat, t = botLayer P r + d := ⟨(t-botLayer P r).toNat,by omega⟩
  rw [hd]
  clear hd ht
  induction d with
  | zero =>
    simp [Profile,no_below h hz,mass,spin,empty_below,weight]
  | succ d ih =>
    rw [Int.natCast_succ,← Int.add_assoc]
    exact profile_next h hz ih

theorem net_height (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (ht : topLayer P r ≤ t) (w : Nat → Int) : net P r t w=0 := by
  have he : port P r t (beta r) true = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨hi,hb,ha⟩ := (upper_mem _).mp hi
    have hh := layer_le_topLayer (w:=r) (nextPhase_lt (i:=i) h.period_pos)
    unfold atRow at ha
    rw [layer_wordPos_nextPhase_of_layer_zero hz hi,ha] at hh
    cases ho : outDir r i <;> simp [beta,ho,layerDelta] at hb hh <;> omega
  have hf : port P r t (alpha r) true = [] := by
    apply List.length_eq_zero_iff.mp
    exact (Spark.balance h hz _ true).trans (congrArg List.length he)
  rw [net,he,hf,Int.sub_self]

theorem full (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (ht : topLayer P r ≤ t) :
    2*mass P r t=P ∧ spin P r t = (wordDrift P r).1 := by
  have ha : lower P r t = (List.range P).filter (beta r) := by
    unfold lower
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨hi,hb⟩ := List.mem_filter.mp hi
    have hi := List.mem_range.mp hi
    have hh := layer_le_topLayer (w:=r) (nextPhase_lt (i:=i) h.period_pos)
    rw [layer_wordPos_nextPhase_of_layer_zero hz hi] at hh
    change decide (atRow r i < t)=true
    rw [decide_eq_true_eq,atRow]
    cases ho : outDir r i <;> simp [beta,ho,layerDelta] at hb hh <;> omega
  have hp := north_east P r
  rw [show atRow r P=0 from hz] at hp
  have he : 2*(mass P r t:Int) = P := by rw [mass,ha];omega
  have hg := (profile h hz (Int.le_trans (botLayer_le_topLayer h.period_pos) ht)).2
  rw [net_height h hz ht,he] at hg
  exact ⟨by omega,Int.eq_of_mul_eq_mul_left (show (P:Int)≠0 by have := h.period_pos;omega)
    (by omega)⟩

end LangtonsAnt.OddTransit.Current
