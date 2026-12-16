import QuietCountClock

/-!
# Three possibilities for a queried hue

Every hue except a repeated one is sampled on the correct side
of its unique possible query. For the repeated hue, unequal
endpoint counts determine the intermediate count by averaging.
A tied pair of zeros forces an intermediate count of one.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueDecode
open RangePower.Root.Phase (Hue hue)
open RankUnion (origin mass Clear)
open XorArea (support)
noncomputable section

def counts (s : State) (a : Nat) : Counts := fun C => mass s C a
def hit (s : State) (a : Nat) := decide ((run s a).pos∈support s a)

variable {s : State} {C : Hue} {a z i : Nat}

theorem unqueried (hi : i≤first (origin s) a C) : Clear s C a i := by
  intro t ht hu he
  have := visits he
  have := range (origin s) a C
  omega

theorem finished (hg : z≤a+5) (hs : ¬(z=a+5 ∧ C=channel (origin s) a))
    (hi : first (origin s) a C<i) : Clear s C i z := by
  intro t ht hu he
  have := visits he
  have := range (origin s) a C
  apply hs
  refine ⟨by omega,?_⟩
  rw [show t=a+4 by omega,RankFive.twice] at he
  rw [aligned,he]

theorem once (ha : a≤i) (hz : i≤z) (hg : z≤a+5)
    (hs : ¬(z=a+5 ∧ C=channel (origin s) a)) :
    (if i≤first (origin s) a C then mass s C a else mass s C z)=mass s C i := by
  split
  · rename_i he
    exact RankUnion.steady ha (unqueried he)
  rename_i he
  exact (RankUnion.steady hz (finished hg hs (by omega))).symm

theorem middle_eq {A B H : Nat} {b : Bool}
    (ha : if b then A=H+1 else H=A+1)
    (hb : B=H+1 ∨ H=B+1) : middle A B b=H := by
  cases b <;> simp only [middle,ite_true,Bool.false_eq_true,ite_false] at ha ⊢ <;>
    split <;> try omega
  all_goals split <;> omega

theorem repeated (s : State) (ha : a<i) (hz : i<a+5) :
    let C := channel (origin s) a
    middle (mass s C a) (mass s C (a+5)) (hit s a)=mass s C i := by
  rw [aligned]
  dsimp only
  rw [(RankFive.constant s ha hz).1]
  apply middle_eq
  · simpa only [hit,decide_eq_true_eq] using
      RankFive.edge (s:=s) (a:=a) (C:=RankFive.tone s a) rfl
  have hh := RankFive.edge (RankFive.twice s a)
  rw [show a+4+1=a+5 by omega,
    ←RankUnion.steady (by omega : a+1≤a+4) (RankFive.interior s a)] at hh
  split at hh <;> omega

theorem correct_hue (s : State) (C : Hue) (ha : a≤i) (hz : i≤z) (hg : z≤a+5) :
    read (origin s) (counts s a) (counts s z) a z i (hit s a) C=mass s C i := by
  unfold read counts
  split
  · rw [show i=a by omega]
  split
  · rw [show i=z by omega]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    exact repeated s (by omega) (by omega)
  exact once ha hz hg (by assumption)

end
end LangtonsAnt.BlackCountBound.Sluice.HueDecode
