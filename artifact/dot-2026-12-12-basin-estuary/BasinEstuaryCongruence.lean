import BasinDeltaReport

/-!
# Realizing one cyclic adjacency in physical time

The margin 2P+1 on each side works even for one step of x
drift. With no horizontal separation, the same argument shows
the projection of exposed phases to residues is injective.
-/
namespace LangtonsAnt.Basin.Estuary
open Grid Gulf Pier Jetty Buoy Quay Marina Delta

def margin (P : Nat) := 2*P+1

def columns (s : State) (q : Bool) (P k : Nat) (r : Int) : List Int :=
  (phases s q P r 0).map fun a => (run s a).pos.1 % (k:Int)

variable {s : State} {q : Bool} {r x y X : Int} {P k n i j b : Nat} {l : List Int}

theorem adjust {d : Nat} (a : 0<k) (u : -(d:Int)≤x-y) (v : x-y≤(d:Int))
    (e : x%(k:Int)=y%(k:Int)) :
    ∃ z : Nat, z≤d+d ∧ x+↑(d*k)=y+↑(z*k) := by
  let w := (x-y)/(k:Int)
  have p := Int.emod_add_ediv_mul (x-y) (k:Int)
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e,Int.zero_add] at p
  change w*(k:Int)=x-y at p
  have t : (d:Int)≤(d:Int)*k := by
    rw [←Int.natCast_mul]
    exact Int.ofNat_le.mpr (Nat.le_mul_of_pos_right d a)
  have k' : (0:Int)<k := by omega
  have lo : -(d:Int)≤w := by
    apply Int.le_of_not_gt
    intro h
    have l := Int.mul_lt_mul_of_pos_right h k'
    rw [Int.neg_mul] at l
    omega
  have hi : w≤d := by
    apply Int.le_of_not_gt
    intro h
    have := Int.mul_lt_mul_of_pos_right h k'
    omega
  refine ⟨((d:Int)+w).toNat,by omega,?_⟩
  rw [Int.natCast_mul,Int.natCast_mul,Int.toNat_of_nonneg (by omega),Int.add_mul,p]
  omega

theorem align (s : State) (a : 0<k) (hi : i<P) (hj : j<P)
    {u : Int} (hu : u=0 ∨ u=1)
    (he : ((run s i).pos.1-u)%(k:Int) = (run s j).pos.1%(k:Int)) :
    ∃ z : Nat, z≤margin P+margin P ∧
      (run s i).pos.1-u+↑(margin P*k)=(run s j).pos.1+↑(z*k) := by
  have p := distance s i
  have t := distance s j
  exact adjust a (by unfold margin;omega) (by unfold margin;omega) he

theorem distinct (h : March s q P k) (m : ∀ i, r≤rank s q i) :
    (columns s q P k r).Nodup := by
  unfold columns List.Nodup
  rw [List.pairwise_map]
  have hn : (phases s q P r 0).Nodup := List.nodup_range.sublist (List.filter_sublist)
  refine List.Pairwise.imp_of_mem ?_ hn
  intro i j hi hj ne e
  obtain ⟨li,ri⟩ := low.mp hi
  obtain ⟨lj,rj⟩ := low.mp hj
  obtain ⟨z,_,p⟩ := align s h.speed li lj (u:=0) (.inl rfl) (by rw [Int.sub_zero];exact e)
  rw [Int.sub_zero] at p
  have a := h.shift (margin P) i
  have c := h.shift z j
  have t := distance s i
  have g : P<margin P*k := Nat.lt_of_lt_of_le (by unfold margin;omega)
    (Nat.le_mul_of_pos_right _ h.speed)
  have u := Delta.unique m (show s.pos.1<(run s (margin P*P+i)).pos.1 from by omega)
  have eq := u _ _ (touch (a.2.trans ri) rfl) (touch (c.2.trans rj) (by omega))
  have rem := congrArg (fun n : Nat => n%P) eq
  simp only [Nat.mul_add_mod',Nat.mod_eq_of_lt li,Nat.mod_eq_of_lt lj] at rem
  exact ne rem

end LangtonsAnt.Basin.Estuary
