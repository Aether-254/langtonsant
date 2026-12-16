import QuietFiveHue

/-!
# The exact one-bit correction

In the repeated hue there are two changes of size one. A hidden
up-and-down excursion occurs exactly when the first transition
adds a difference and the two endpoint counts agree. The two
queries need not be at the same point.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankFive
open RangePower.Root.Phase (Hue hue)
open RankUnion (load mass)
open XorArea (support)
noncomputable section

def Missing (s : State) (a : Nat) :=
  (run s a).pos∉support s a ∧ mass s (tone s a) a=mass s (tone s a) (a+5)

def fee (s : State) (a : Nat) :=
  if (run s a).pos∉support s a ∧ mass s (tone s a) a=mass s (tone s a) (a+5)
    then 1 else 0

variable {s : State} {a i : Nat}

theorem binary (s : State) (a : Nat) : fee s a=0 ∨ fee s a=1 := by
  unfold fee
  split <;> omega

theorem criterion : fee s a=1 ↔ Missing s a := by
  unfold fee Missing
  split <;> simp_all

theorem count_path {A B H L : Nat} (P : Prop) [Decidable P]
    (ha : if P then A=H+1 else H=A+1)
    (hb : B=H+1 ∨ H=B+1) (hl : A≤L+1 ∧ B≤L+1)
    (hr : ¬P → A≤L) (hu : L≤max A B) (ht : L≤H) :
    H=L+(if ¬P ∧ A=B then 1 else 0) := by
  by_cases hp : P
  · rw [ite_eq_left hp] at ha
    rw [ite_eq_right (by simp [hp] : ¬(¬P ∧ A=B))]
    omega
  rw [ite_eq_right hp] at ha
  have := hr hp
  by_cases he : A=B
  · rw [ite_eq_left ⟨hp,he⟩]
    omega
  rw [ite_eq_right (by simp [he] : ¬(¬P ∧ A=B))]
  omega

theorem balance (s : State) (a : Nat) :
    mass s (tone s a) (a+1)=load s (samples s a) (tone s a) (a+1)+fee s a := by
  have hf : mass s (tone s a) (a+5)=mass s (tone s a) (a+1)+1 ∨
      mass s (tone s a) (a+1)=mass s (tone s a) (a+5)+1 := by
    have hh := edge (twice s a)
    rw [show a+4+1=a+5 by omega,←RankUnion.steady (by omega : a+1≤a+4) (interior s a)] at hh
    split at hh <;> omega
  exact count_path ((run s a).pos∈support s a)
    (edge (s:=s) (a:=a) (C:=tone s a) rfl) hf (lips s a) (fun hn => lower hn _)
    (upper s a _ _) (RankUnion.bounded (valid s a) _ _)

theorem correction (s : State) (ha : a<i) (hz : i<a+5) :
    mass s (tone s a) i=load s (samples s a) (tone s a) i+fee s a := by
  obtain ⟨hm,hl⟩ := constant s ha hz
  rw [hm,hl,balance]

theorem corrected_hue (s : State) (C : Hue) (ha : a<i) (hz : i<a+5) :
    mass s C i=load s (samples s a) C i+(if C=tone s a then fee s a else 0) := by
  by_cases hc : C=tone s a
  · rw [ite_eq_left hc,hc,correction s ha hz]
  rw [ite_eq_right hc,Nat.add_zero,other (Nat.le_of_lt ha) (Nat.le_of_lt hz) hc]

end
end LangtonsAnt.BlackCountBound.Sluice.RankFive
