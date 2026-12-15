import SurgeGain

/-!
# Longitudinal transport under a transverse cap

A straight arm of length at most d costs only a factor four while the
transverse neighbors see at most B queries and the source exceeds 64dB.
Only the exterior neighbors of the patch are controlled beforehand.
-/

namespace LangtonsAnt.RangePower.Surge.Rate
open Patch (Guard Adj)
open AxialCurrent (row_bound port_axes)
noncomputable section

variable {A : List Point} {s : State} {n K B d : Nat} {x y : Int}

theorem straight (g : Guard s n A K) (hp : (x,y)∈A) (hk : K≤B) (hb : 0<B)
    (hd : 0<d) (hv : 64*d*B < visits s n (x,y)) (i : Nat) (hi : i≤d)
    (wall : ∀ j : Nat, j<i → (x+j,y)∈A → visits s n (x+j,y+1)≤B) :
    (x+i,y)∈A ∧ visits s n (x,y) ≤ 4*visits s n (x+i,y) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hc (j : Nat) (hj : j<i) : (x+j,y)∈A :=
      (ih j hj (by omega) (fun a ha => wall a (by omega))).1
    have ht := row_bound (s:=s) (p:=(x,y)) (d:=i) (n:=n) (K:=visits s n (x+i,y))
      (B:=B+4) (Nat.le_refl _) (by
        intro z hl hr
        dsimp only at hl hr ⊢
        have he : (z-x).toNat < i := by omega
        have hh := wall _ he (hc _ he)
        rw [show x+↑(z-x).toNat=z by omega] at hh
        exact Nat.add_le_add_right hh _)
    have ha := (port_axes s (x,y) n).1
    have hm := Nat.mul_le_mul hi (show 2*(B+4)≤10*B by omega)
    rw [Nat.mul_left_comm d 10] at hm
    have hh := Nat.le_mul_of_pos_left B hd
    rw [Nat.mul_assoc] at hv
    change _ = visits s n (x,y) at ha
    refine ⟨?_,by omega⟩
    cases i with
    | zero => simpa using hp
    | succ j =>
      apply g.next (hc j (by omega)) _ (by omega)
      unfold Adj
      dsimp only
      omega

theorem upright (g : Guard s n A K) (hp : (x,y)∈A) (hk : K≤B) (hb : 0<B)
    (hd : 0<d) (hv : 64*d*B < visits s n (x,y))
    (wall : ∀ j : Nat, j<d → (x,y+j)∈A → visits s n (x+1,y+j)≤B) :
    (∀ i : Nat, i≤d → (x,y+i)∈A) ∧ visits s n (x,y) ≤ 4*visits s n (x,y+d) := by
  have ht : (y,x)∈A.map (fun p => (p.2,p.1)) := List.mem_map.mpr ⟨_,hp,rfl⟩
  have hm {w : Int} (he : (w,x)∈A.map (fun p => (p.2,p.1))) : (x,w)∈A := by
    obtain ⟨⟨u,v⟩,hq,hr⟩ := List.mem_map.mp he
    simp only [Prod.mk.injEq] at hr
    rwa [hr.1,hr.2] at hq
  rw [←swap_visits] at hv
  have hs (i : Nat) (hi : i≤d) := straight g.transpose ht hk hb hd hv i hi
    (fun j hj he => by rw [swap_visits];exact wall j (by omega) (hm he))
  refine ⟨fun i hi => hm (hs i hi).1,?_⟩
  have := (hs d (Nat.le_refl _)).2
  rwa [swap_visits,swap_visits] at this

end
end LangtonsAnt.RangePower.Surge.Rate
