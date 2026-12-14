import FlintMass

/-!
# Telescoping any two-faced incidence ledger

Each odd layer buys a lower and an upper face at K per visit. The
adjoining faces across a seam pay S. We only need *lower* incidence
bounds, hence both physical tallies and exact cut profiles work.
-/
namespace LangtonsAnt.OddTransit
open TwoCellDiagonal Wall
variable {P K S : Nat} {r : Nat → Bool}

structure FaceLedger (P : Nat) (r : Nat → Bool) (K S : Nat) where
  ticket : Int → Bool → Nat
  row : ∀ t, botLayer P r < t → t < topLayer P r → t%2=1 →
    ticket t false + ticket t true ≤ K * visits P r t
  seam : ∀ t, ticket t true + ticket (t+2) false ≥ S

namespace FaceLedger
variable (C : FaceLedger P r K S)

/-- The profile need not be a probability distribution or be normalized
    at either end. Only two-cut increments enter the argument. -/
def Covers (P : Nat) (r : Nat → Bool) (M : Nat → Nat) :=
  ∀ j : Nat, 1 ≤ j → (j:Int)+1 < layerWidth P r → j%2=1 →
    M j + visits P r (botLayer P r+j+1) ≤ M (j+2)

theorem of_incidence {M : Nat → Nat} (hi : Flint.Incidence P r M) : Covers P r M := by
  intro j hj hu _
  rw [hi (j+1) (by omega) (by omega),Nat.add_sub_cancel]
  rw [show botLayer P r+((j+1:Nat):Int)=botLayer P r+j+1 by omega]
  exact Nat.le_refl _

theorem of_tally (hb : botLayer P r % 2 = 1) :
    Covers P r (fun j => tally P r (botLayer P r+j-1)) := by
  intro j _ _ _
  dsimp only
  rw [show botLayer P r+((j+2:Nat):Int)-1=botLayer P r+j+1 by omega]
  exact add_row P r (by omega) (by omega)

theorem telescope (hb : botLayer P r % 2 = 1)
    {M : Nat → Nat} (hi : Covers P r M) {d n : Nat} (hl : 1 ≤ d) (hd : d ≤ n)
    (hu : (n:Int) ≤ layerWidth P r) (ho : d%2=1) (he : n%2=1) :
    S*((n-d)/2) + K*M d + C.ticket (botLayer P r+n-1) true ≤
      K*M n + C.ticket (botLayer P r+d-1) true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases eq : n=d
    · rw [eq];simp
    obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
    have hp := ih j (by omega) (by omega) (by omega) (by omega)
    have hm := Nat.mul_le_mul_left K (hi j (by omega) (by omega) (by omega))
    rw [Nat.mul_add] at hm
    have hs := C.seam (botLayer P r+j-1)
    rw [show botLayer P r+j-1+2=botLayer P r+j+1 by omega] at hs
    have hc := C.row (botLayer P r+j+1) (by omega)
      (by unfold layerWidth at hu;omega) (by omega)
    rw [show botLayer P r+((j+2:Nat):Int)-1=botLayer P r+j+1 by omega,
      show (j+2-d)/2=(j-d)/2+1 by omega,Nat.mul_succ]
    omega

theorem gap (hb : botLayer P r % 2 = 1)
    {M : Nat → Nat} (hi : Covers P r M) {d n : Nat} (hl : 1 ≤ d) (hd : d ≤ n)
    (hu : (n:Int) ≤ layerWidth P r) (ho : d%2=1) (he : n%2=1)
    {F G : Nat} (range : ∀ t, F ≤ C.ticket t true ∧ C.ticket t true ≤ G) :
    S*((n-d)/2) + K*M d ≤ K*M n + (G-F) := by
  have := C.telescope hb hi hl hd hu ho he
  have := range (botLayer P r+n-1)
  have := range (botLayer P r+d-1)
  omega

/-- At a wall, the wall and its adjacent interior odd layer contribute
    B net of the ticket pointing back into the bulk. -/
def Ends (B : Nat) := ∀ b : Bool, B + C.ticket (Wall.row P r b 2) (!b) ≤
    K*(visits P r (Wall.row P r b 0)+visits P r (Wall.row P r b 2))

theorem half (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hw : 6 ≤ layerWidth P r) {B : Nat} (he : C.Ends B) :
    S*((layerWidth P r-6).toNat/2) + S + B+B ≤ K*(P/2) := by
  have ht := topLayer_odd_of_layer_zero h hz
  have hb := botLayer_odd_of_layer_zero h hz
  have h₆ := he true
  have h₀ := he false
  simp only [Wall.row,Bool.false_eq_true,↓reduceIte,Int.sub_zero,Int.add_zero,
    Bool.not_true,Bool.not_false,Nat.mul_add] at h₀ h₆
  have h₁ := Nat.mul_le_mul_left K (one_row P r hb)
  have h₂ := Nat.mul_le_mul_left K (add_row P r (t:=botLayer P r) (u:=botLayer P r+2)
    (by omega) (by omega))
  let n := (layerWidth P r-3).toNat
  have hn : n%2=1 := by
    unfold n layerWidth
    unfold layerWidth at hw
    omega
  have hm := C.telescope hb (of_tally hb) (d:=3) (n:=n) (by decide)
    (by unfold n;omega) (by unfold n;omega) (by decide) hn
  have eq : botLayer P r+(n:Int)-1=topLayer P r-4 := by
    unfold n layerWidth
    unfold layerWidth at hw
    omega
  rw [eq,show botLayer P r+(↑(3:Nat):Int)-1=botLayer P r+2 by omega,
    show n-3=(layerWidth P r-6).toNat by unfold n;omega] at hm
  have hs := C.seam (topLayer P r-4)
  rw [show topLayer P r-4+2=topLayer P r-2 by omega] at hs
  have h₃ := Nat.mul_le_mul_left K (add_row P r (t:=topLayer P r-4) (u:=topLayer P r-2)
    (by omega) (by omega))
  have h₄ := Nat.mul_le_mul_left K (add_row P r (t:=topLayer P r-2) (by omega) ht)
  have h₅ := Nat.mul_le_mul_left K (tally_le P r (topLayer P r))
  rw [Nat.mul_add] at h₂ h₃ h₄
  omega

end FaceLedger
end LangtonsAnt.OddTransit
