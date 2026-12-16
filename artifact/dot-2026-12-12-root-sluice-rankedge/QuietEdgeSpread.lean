import QuietEdgeTight

/-!
# Where the excess comes from

The idle sum on the certified profile splits into the six
squared pairwise hue-count differences, plus four times the
radial surcharge above the ordinary four-hue square bill.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankEdge
open RangePower.Root.Phase (Hue part total part_lengths)
open RankClip (profile)
open RankArea (cost Regular)
open HueArea (energy)
open Tubes (area)
noncomputable section

def squareGap (a b : Nat) := ((a-b)+(b-a))*((a-b)+(b-a))

def variation (a b c d : Nat) :=
  squareGap a b+squareGap a c+squareGap a d+squareGap b c+squareGap b d+squareGap c d

def spread (xs : List Point) :=
  variation (part (false,false) xs).length (part (false,true) xs).length
    (part (true,false) xs).length (part (true,true) xs).length

def Balanced (xs : List Point) := ∀ C D : Hue, (part C xs).length=(part D xs).length

variable {s : State} {n : Nat} {xs : List Point}

theorem gap (a b : Nat) : a*a+b*b=2*(a*b)+squareGap a b := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [squareGap,show a-(a+u)=0 by omega,show a+u-a=u by omega,Nat.zero_add]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm u a]
    omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [squareGap,show b-(b+u)=0 by omega,show b+u-b=u by omega,Nat.add_zero]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm u b]
  omega

theorem gap_eq (a b : Nat) : squareGap a b=0 ↔ a=b := by
  constructor
  · intro he
    by_cases hh : 0<a-b+(b-a)
    · have := Nat.mul_pos hh hh
      unfold squareGap at he
      omega
    omega
  rintro rfl
  simp [squareGap]

theorem arithmetic (a b c d : Nat) :
    4*(a*a+b*b+c*c+d*d)=(a+b+c+d)*(a+b+c+d)+variation a b c d := by
  have := gap a b
  have := gap a c
  have := gap a d
  have := gap b c
  have := gap b d
  have := gap c d
  simp only [variation,Nat.add_mul,Nat.mul_add,Nat.mul_comm b a,Nat.mul_comm c a,
    Nat.mul_comm d a,Nat.mul_comm c b,Nat.mul_comm d b,Nat.mul_comm d c]
  omega

theorem spread_eq (xs : List Point) : 4*energy xs=xs.length*xs.length+spread xs := by
  rw [←part_lengths xs]
  exact arithmetic _ _ _ _

theorem balanced (xs : List Point) : spread xs=0 ↔ Balanced xs := by
  simp only [spread,variation,Nat.add_eq_zero_iff,gap_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨hab,hac⟩,had⟩,_⟩,_⟩,_⟩ ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> omega
  intro hb
  exact ⟨⟨⟨⟨⟨hb _ _,hb _ _⟩,hb _ _⟩,hb _ _⟩,hb _ _⟩,hb _ _⟩

theorem decomposition (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    area (idle (profile s n xs)) 0 (2*n+3)=spread xs+4*(cost s n xs-energy xs) := by
  have := identity hd hb
  have := spread_eq xs
  have := RankArea.energy_le hd s n
  omega

theorem geometric (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    profile s n xs=tent n xs.length ↔ Balanced xs ∧ ∀ C, Regular s n (part C xs) := by
  rw [←exact_triangle hd hb,←balanced,←RankArea.exact_bill hd]
  have := spread_eq xs
  have := RankArea.energy_le hd s n
  omega

theorem divisible (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (ht : profile s n xs=tent n xs.length) : xs.length%4=0 := by
  have hw := ((geometric hd hb).mp ht).1
  rw [←part_lengths xs,total,hw (false,true) (false,false),
    hw (true,false) (false,false),hw (true,true) (false,false)]
  omega

end
end LangtonsAnt.BlackCountBound.Sluice.RankEdge
