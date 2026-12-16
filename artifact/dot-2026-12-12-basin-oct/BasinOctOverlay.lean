import BasinOctForms

/-!
# Overlay of two independent island plans

Only the returned ink of the dormant plan must miss the active
plan's queries. The two active regions need not be disjoint.
-/
namespace LangtonsAnt.Basin.Oct

def Avoid (s : State) (N : Nat) (X Y : Int) (u : Form) :=
  ∀ j, Hit s N X (Y+j) → ¬u.stop j

def Ports (s : State) (N : Nat) (X Y Z : Int) (u v : Form) :=
  ∀ j, Hit s N X j → u.door (j-Y) ∨ v.door (j-Z)

variable {s : State} {N t m n z k : Nat} {X Y Z a : Int} {b : Board}
  {p : Point} {d : Direction} {A B : List Nat} {u v : Form}

theorem march.sound (he : X+12≤(run s N).pos.1) (hs : Avoid s N X Y u)
    (ha : Apart u v Y Z) (hv : Valid v a z B=true) (hn : n∈B)
    (hk : march u A k m p d=true)
    (h : Log s N X Y t p d b) (hb : Blend (Y-Z) m n b) :
    Return s N X (Layers X Y Z A B) t := by
  induction k generalizing t m p d b with
  | zero => simp [march] at hk
  | succ k ih =>
    rw [march] at hk
    split at hk
    · rename_i hw
      refine ⟨t,Nat.le_refl _,h.time,h.west hw,m,by simpa using hk,n,hn,?_⟩
      exact fun q hq => (h.ink q).trans (hb q hq)
    split at hk
    · rename_i hh
      exact False.elim (hs p.2 (h.hit (by omega) hh.1) hh.2)
    rw [Bool.and_eq_true,decide_eq_true_eq] at hk
    have hm := hk.1.1
    have hd := Valid.ink hv hn (ha _ hk.1.2)
    have hc : b p=m.testBit (cell p) := by
      rw [hb p hm.1,hd,Bool.or_false,ink,ite_eq_left hm]
    obtain ⟨j,hj,ht,hw,hr⟩ := ih hk.2 (onward h he hm hc) (hb.change hm hd)
    exact ⟨j,by omega,ht,hw,hr⟩

theorem enter (he : X+12≤(run s N).pos.1) (hs : Avoid s N X Y u)
    (ha : Apart u v Y Z) (hu : Valid u ((axisParity s-X-Y-1)%2) m A=true)
    (hv : Valid v a z B=true) (ht : t≤N) (hx : (run s t).pos.1=X)
    (hd : (run s t).dir=.east) (hb : Layers X Y Z A B (run s t).board)
    (hi : u.door ((run s t).pos.2-Y)) :
    Return s N X (Layers X Y Z A B) t := by
  obtain ⟨w,hw,n,hn,h⟩ := hb
  exact march.sound he hs ha hv hn (Valid.enter hu hw hi (parity _ hx hd))
    (arriving _ ht hx hd) h

theorem overlay (hs : s.pos.1<X) (hc : Clear s X) (he : X+12≤(run s N).pos.1)
    (hu : Ready u) (hv : Ready v) (h1 : Apart u v Y Z) (h2 : Apart v u Z Y)
    (h3 : Avoid s N X Y u) (h4 : Avoid s N X Z v)
    (h5 : Ports s N X Y Z u v) : False := by
  obtain ⟨m,A,hA⟩ := hu ((axisParity s-X-Y-1)%2) (by omega) (by omega)
  obtain ⟨n,B,hB⟩ := hv ((axisParity s-X-Z-1)%2) (by omega) (by omega)
  apply blockade hs (by omega : X+9≤(run s N).pos.1) (Layers X Y Z A B)
  · simp only [Valid,Bool.and_eq_true] at hA hB
    refine ⟨0,by simpa using hA.1.2,0,by simpa using hB.1.2,?_⟩
    intro q hq
    have hx : X≤(vec X Y q).1 := by dsimp [vec]; omega
    simp [view,hc _ hx,ink]
  · rintro a b ⟨r,hr,z,hz,ha⟩ hab
    refine ⟨r,hr,z,hz,?_⟩
    intro q hq
    have hx : X≤(vec X Y q).1 := by dsimp [vec]; omega
    rw [view,←hab _ hx]
    exact ha q hq
  · intro t ht hx hd hb
    have hh : Hit s N X (run s t).pos.2 := by
      have ht' : t<N := by
        by_cases h : t=N
        · rw [h] at hx;omega
        · omega
      exact ⟨t,ht',Prod.ext hx rfl⟩
    rcases h5 _ hh with h|h
    · exact enter he h3 h1 hA hB ht hx hd hb h
    · obtain ⟨j,hj,hj',hw,hb'⟩ := enter he h4 h2 hB hA ht hx hd hb.symm h
      exact ⟨j,hj,hj',hw,hb'.symm⟩

end LangtonsAnt.Basin.Oct
