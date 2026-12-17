import BasinWeirTie

/-!
# Colors on the white three-edge return

The two visits to the high square that surround a low contact
have three intervening white reads. They cannot both be white.
The arm-arm endpoint always uses the right junction and the
leg-leg endpoint always uses the left; their chronological order
depends on the sign of the ordinate.
-/
namespace LangtonsAnt.Basin.Weir
open Grid Cone Cape Pier Jetty Buoy

variable {s : State} {q : Bool} {x y : Int} {t : Nat}

theorem return_loop (u : Turn s q x y t) :
    Touch s q (x+1) (y+1) (t-2) ∧ Touch s q (x+1) (y+1) (t+2) ∧
      ¬(readColor s (t-2)=false ∧ readColor s (t+2)=false) := by
  have := u.time
  obtain ⟨k,rfl⟩ : ∃ k,t=k+2 := ⟨t-2,by omega⟩
  rw [Nat.add_sub_cancel]
  have left := u.corner
  rw [Nat.add_sub_cancel] at left
  have a : readColor s (k+1)=false := by cases q;exact u.east.color;exact u.up.color
  have b := u.mid
  have c : readColor s (k+3)=false := by cases q;exact u.up.color;exact u.east.color
  have right : Touch s q (x+1) (y+1) (k+4) := (Buoy.orbit a b c).trans left
  refine ⟨left,right,?_⟩
  rintro ⟨l,r⟩
  have p : Pier.Hit s q (x+1) y k false := ⟨left,l⟩
  obtain ⟨n,l₁,l₂,w⟩ := p.between ⟨right,r⟩ (by omega : k<k+4)
  have ne := w.color
  change readColor s n=true at ne
  have hn : n=k+1 ∨ n=k+2 ∨ n=k+3 := by omega
  rcases hn with rfl|rfl|rfl
  · rw [a] at ne;contradiction
  · rw [b] at ne;contradiction
  rw [c] at ne;contradiction

theorem legs (u : Turn s q x y t) :
    Touch s q (x+1) (y+1) (arm q (arm q t)) ∧
    Touch s q (x+1) (y+1) (leg q (leg q t)) ∧
    R s q x y (arm q (arm q t)) ∧ L s q x y (leg q (leg q t)) ∧
    ¬(readColor s (arm q (arm q t))=false ∧ readColor s (leg q (leg q t))=false) := by
  obtain ⟨a,b,p⟩ := return_loop u
  have := u.time
  have v : R s q x y (arm q (arm q t)) := by
    have w := u.east.here
    rw [show y-1+1=y by omega] at w
    unfold R
    rwa [show leg q (arm q (arm q t))=arm q t by cases q <;> simp [arm,leg] <;> omega]
  have w : L s q x y (leg q (leg q t)) := by
    unfold L
    rw [show arm q (leg q (leg q t))=leg q t by cases q <;> simp [arm,leg] <;> omega]
    exact u.up.here
  refine ⟨?_,?_,v,w,?_⟩
  · cases q
    · rw [show arm false (arm false t)=t-2 by simp [arm];omega];exact a
    exact b
  · cases q
    · exact b
    rw [show leg true (leg true t)=t-2 by simp [leg];omega];exact a
  cases q
  · rw [show arm false (arm false t)=t-2 by simp [arm];omega];exact p
  rw [show leg true (leg true t)=t-2 by simp [leg];omega]
  exact fun h => p ⟨h.2,h.1⟩

end LangtonsAnt.Basin.Weir
