import QuietHueArea

/-!
# Simultaneously changed lists, partitioned by hue

Let m_C be the number of selected differences of hue C at n.
On [n+1−R,n+R), where R≥4m_C for every C, the selected points
alone contribute at least 4∑m_C²≥(∑m_C)² Hamming incidences.
The left endpoint is truncated at zero.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueArea
open RangePower.Root.Phase (Hue hue part total part_lengths)
open Tubes (area)
noncomputable section

def energy (xs : List Point) := total (fun C => (part C xs).length*(part C xs).length)

variable {s : State} {xs : List Point} {n R : Nat}

theorem same (C : Hue) (xs : List Point) : Uniform (part C xs) := by
  intro p hp q hq
  have ha : hue p=C := of_decide_eq_true (List.mem_filter.mp hp).2
  have hb : hue q=C := of_decide_eq_true (List.mem_filter.mp hq).2
  exact ha.trans hb.symm

theorem decompose (s : State) (xs : List Point) (m : Nat) :
    total (fun C => count s (part C xs) m)=count s xs m := by
  have he (C : Hue) : changes s (part C xs) m=part C (changes s xs m) := by
    simp only [changes,part,List.filter_filter]
    simp only [Bool.and_comm]
  simp only [count,he,part_lengths]

theorem partition (s : State) (xs : List Point) (a z : Nat) :
    total (fun C => area (count s (part C xs)) a z)=area (count s xs) a z := by
  have he : count s xs=fun m => total (fun C => count s (part C xs) m) :=
    funext fun m => (decompose _ _ _).symm
  rw [he]
  unfold total
  rw [Tubes.add,Tubes.add,Tubes.add]

theorem component (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (C : Hue) (hr : 4*(part C xs).length≤R) :
    4*(part C xs).length*(part C xs).length ≤ area (count s (part C xs)) (n+1-R) (n+R) := by
  by_cases he : part C xs=[]
  · simp [he]
  have hp := List.length_pos_iff.mpr he
  have hc : ∀ p∈part C xs, s.board p≠(run s n).board p :=
    fun p hx => hb p (List.mem_filter.mp hx).1
  have ht := (square (xs:=part C xs) (hd.filter _) (same C xs) hc).2
  exact Nat.le_trans ht (Tubes.subwindow _ (by omega) (by omega) (by omega))

theorem energy_bound (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (hr : ∀ C, 4*(part C xs).length≤R) :
    4*energy xs≤area (count s xs) (n+1-R) (n+R) := by
  have hc (C : Hue) := component hd hb C (hr C)
  rw [←partition]
  unfold energy total
  simp only [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hc _) (hc _)) (hc _)) (hc _)

theorem double (a b : Nat) : (a+b)*(a+b)≤2*(a*a+b*b) := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm d a]
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm d b]
  omega

theorem quad (a b c d : Nat) :
    (a+b+c+d)*(a+b+c+d)≤4*(a*a+b*b+c*c+d*d) := by
  have := double a b
  have := double c d
  have := double (a+b) (c+d)
  rw [Nat.add_assoc (a+b) c d]
  omega

theorem scalar (xs : List Point) : xs.length*xs.length≤4*energy xs := by
  have ht := part_lengths xs
  unfold total at ht
  rw [←ht]
  exact quad _ _ _ _

theorem footprint (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    xs.length*xs.length ≤ 4*energy xs ∧
    4*energy xs≤area (count s xs) (n+1-4*xs.length) (n+4*xs.length) :=
  ⟨scalar xs,energy_bound hd hb (fun _ => Nat.mul_le_mul_left _ (List.length_filter_le _ _))⟩

end
end LangtonsAnt.BlackCountBound.Sluice.HueArea
