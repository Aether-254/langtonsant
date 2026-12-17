import BasinLagoonTrack

/-!
# Taking the periodic profile without a boundary penalty

The selected sample has at most nR + DA starts, for D padded
periods. Its entire peak bill occurs within n plus a fixed number
of periods in the same selected residue classes.
-/
namespace LangtonsAnt.Basin.Lagoon
open Grid Gulf Pier Jetty Buoy Quay Marina Delta Estuary

structure Meter (A R Z : Nat) : Prop where
  plain : 3*A ≤ Z+R
  sharp : 11*A ≤ 3*Z+7*R

def Charge (s : State) (q : Bool) (P k : Nat) (r d : Int) : Prop :=
  Meter (phases s q P r 0).length (starts k (columns s q P k r)).length
    (matching s q P k r d).length

variable {s : State} {q : Bool} {r x y X : Int} {P k n i j b : Nat} {l : List Int}

theorem sample (h : March s q P k) (m : ∀ i, r≤rank s q i)
    (hc : Clear s X) (hs : s.pos.1<west s P k b-1)
    (hx : X≤west s P k b-1) (n : Nat) :
    Meter (n*(phases s q P r 0).length)
      (n*(starts k (columns s q P k r)).length)
      ((b+(n+(margin P+margin P))+2*P+3)*(matching s q P k r 1).length) := by
  let u := n+(margin P+margin P)
  have w : Rim s q (west s P k b) (Delta.east s P k b u) r :=
    ⟨hs,fun p hp => hc p (Int.le_trans hx hp),(width s P k b u).2,
      fun _ _ _ => missing m (by omega)⟩
  obtain ⟨d,_,nd,p,v,z,c⟩ := peaks w (h.selected m hs u)
  have t := bound h c
  have lim := Estuary.bound (disjoint h m hs nd p) (lengths k (columns s q P k r))
  have card : (columns s q P k r).length=(phases s q P r 0).length := List.length_map _
  rw [card] at lim
  rw [h.card] at v z
  unfold u at v z t
  rw [Nat.add_mul n] at v z
  constructor <;> omega

theorem cancel {A R Z D : Nat} (p : ∀ n, Meter (n*A) (n*R) ((n+D)*Z)) :
    Meter A R Z := by
  constructor
  · apply uniform (c:=D*Z)
    intro n
    have v := (p n).plain
    rw [Nat.add_mul] at v
    rw [Nat.mul_left_comm n 3,Nat.mul_add n Z]
    omega
  · apply uniform (c:=3*(D*Z))
    intro n
    have v := (p n).sharp
    rw [Nat.add_mul] at v
    rw [Nat.mul_left_comm n 11,Nat.mul_add n,Nat.mul_left_comm n 3,Nat.mul_left_comm n 7]
    omega

theorem lower (h : March s q P k) (hc : Clear s X)
    (e : ∀ i, i<P → r≤rank s q i) : Charge s q P k r 1 := by
  obtain ⟨b,hs,hx⟩ := Delta.offset s X P h.speed
  apply cancel (D:=b+(margin P+margin P)+2*P+3)
  intro n
  rw [show n+(b+(margin P+margin P)+2*P+3)=b+(n+(margin P+margin P))+2*P+3 by omega]
  exact sample h (h.floor e) hc hs hx n

theorem Charge.whole {d : Int} (a : Charge s q P k r d) :
    Meter (phases s q P r 0).length (starts k (columns s q P k r)).length
      (phases s q P (r+2*d) 0).length := by
  have t := size s q P k r d
  obtain ⟨v,w⟩ := a
  constructor <;> omega

end LangtonsAnt.Basin.Lagoon
