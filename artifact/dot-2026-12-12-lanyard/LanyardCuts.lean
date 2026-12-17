import DelayedHighway

/-!
# A deterministic parsing into paid cuts

Stand at record i. Consume one gap if that gap pays 28;
otherwise consume two if together they pay 56; otherwise
consume three. The release cost of each block will be imposed
separately. Intermediate indices are not cuts.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

def pay (τ : Nat → Nat) (i : Nat) : Int := (τ i:Int)-28*i

def advance (τ : Nat → Nat) (i : Nat) :=
  if τ i+28≤τ (i+1) then i+1 else
  if τ i+56≤τ (i+2) then i+2 else i+3

def cut (τ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => advance τ (cut τ i)

def Tile (τ : Nat → Nat) (i : Nat) :=
  τ (i+1)=τ i+28 ∨
  (τ (i+1)=τ i+10 ∧ τ (i+2)=τ (i+1)+46) ∨
  (τ (i+1)=τ i+22 ∧ τ (i+2)=τ (i+1)+34)

def Tight (τ : Nat → Nat) := ∃ J, ∀ n≥J, Tile τ (cut τ n)

def Often (τ : Nat → Nat) := ∃ C, ∀ J, ∃ i≥J, τ i≤28*i+C

structure Tariff (τ : Nat → Nat) : Prop where
  closed : ∀ i, pay τ i ≤ pay τ (advance τ i)
  debt : ∀ i j, i≤j → j<advance τ i → pay τ i ≤ pay τ j+18
  exactTile : ∀ i, pay τ i = pay τ (advance τ i) → Tile τ i

theorem step (τ : Nat → Nat) (i : Nat) : i<advance τ i ∧ advance τ i≤i+3 := by
  unfold advance;split
  · omega
  split <;> omega

theorem grows (τ : Nat → Nat) (n : Nat) : n≤cut τ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [cut]
    exact Nat.lt_of_le_of_lt ih (step τ _).1

theorem Tile.settled (t : Tile τ i) : pay τ i=pay τ (advance τ i) := by
  rcases t with h|⟨h,g⟩|⟨h,g⟩ <;> unfold pay advance <;> split <;>
    first | omega | split <;> omega

#print axioms step
#print axioms grows
#print axioms Tile.settled
end LangtonsAnt.Pigment.Lanyard
