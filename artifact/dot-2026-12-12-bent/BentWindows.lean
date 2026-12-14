import SiteRatio
import TenProof

/-!
# Bottlenecks recurring at bounded distances, with arbitrary lateral offsets
-/

namespace LangtonsAnt.Bent
open Mouth.Pocket.Ten (trace parity)
open AxialTen.Certified (aligned)

/-- In every R consecutive rows, S is confined to ten consecutive
columns for some subinterval of 21 rows. The columns and the chosen
subinterval can vary independently with the starting row. -/
def Windows (R : Nat) (S : Point → Prop) : Prop :=
  ∀ z : Int, ∃ Y X : Int, z≤Y ∧ Y+21≤z+R ∧
    ∀ p, Y≤p.2 → p.2<Y+21 → S p → X≤p.1 ∧ p.1<X+10

def Paid (S : Point → Prop) (s : State) (i : Nat) :=
  ¬ S (trace s i) ∨ s.board (trace s i)=true

variable {R n : Nat} {S : Point → Prop} {s : State} {z : Int}

theorem minimum (h : Windows R S) : 21≤R := by
  obtain ⟨_,_,_,_,_⟩ := h 0
  omega

private theorem lateral {i : Nat} {Y X : Int}
    (hw : ∀ p : Point, Y≤p.2 → p.2<Y+21 → S p → X≤p.1 ∧ p.1<X+10)
    (h₀ : Y≤(run s i).pos.2) (h₁ : (run s i).pos.2<Y+21)
    (hp : Mouth.Pocket.paid X 10 s i) : Paid S s i := by
  rcases hp with h|h
  · left
    intro hs
    obtain ⟨_,_⟩ := hw _ h₀ h₁ hs
    unfold Mouth.Local.beyond at h
    omega
  · exact Or.inr h

theorem north (h : Windows R S) (h₀ : s.pos.2<z) (h₁ : z+R≤(run s n).pos.2) :
    ∃ i, i<n ∧ z≤(run s i).pos.2 ∧ (run s i).pos.2<z+R ∧ Paid S s i := by
  obtain ⟨Y,X,hl,hu,hw⟩ := h z
  have hp : 0≤parity s ∧ parity s<2 := by unfold parity axisParity;omega
  have hy : ∃ y : Int, Y≤y ∧ y≤Y+1 ∧ (y-X)%2=parity s := by
    by_cases he : (Y-X)%2=parity s
    · exact ⟨Y,by omega⟩
    · exact ⟨Y+1,by omega⟩
  obtain ⟨y,hy,hy',he⟩ := hy
  obtain ⟨i,hi,hx,hx',hp'⟩ := Mouth.Pocket.Ten.north aligned (W:=10)
    (s:=s) (n:=n) (by omega) (by omega) (by omega) he
  exact ⟨i,hi,by omega,by omega,lateral hw (by omega) (by omega) hp'⟩

theorem south (h : Windows R S) (h₀ : -s.pos.2<z) (h₁ : z+R≤ -(run s n).pos.2) :
    ∃ i, i<n ∧ z≤ -(run s i).pos.2 ∧ -(run s i).pos.2<z+R ∧ Paid S s i := by
  obtain ⟨Y,X,hl,hu,hw⟩ := h (1-z-R)
  have hp : 0≤parity s ∧ parity s<2 := by unfold parity axisParity;omega
  have hy : ∃ y : Int, -Y-20≤y ∧ y≤ -Y-19 ∧ (y+X+1)%2=parity s := by
    by_cases he : (-Y-20+X+1)%2=parity s
    · exact ⟨-Y-20,by omega⟩
    · exact ⟨-Y-19,by omega⟩
  obtain ⟨y,hy,hy',he⟩ := hy
  obtain ⟨i,hi,hx,hx',hp'⟩ := Mouth.Pocket.Ten.south aligned (W:=10)
    (s:=s) (n:=n) (by omega) (by omega) (by omega) he
  exact ⟨i,hi,by omega,by omega,lateral hw (by omega) (by omega) hp'⟩

end LangtonsAnt.Bent
