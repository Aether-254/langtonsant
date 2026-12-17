import BasinStrandBlock

/-!
# Realizing the requested block in a virgin half-plane

Each selected residue has a contact at every sufficiently eastern
copy. The contact times for the different columns need not lie
in the same period or be in increasing order.
-/
namespace LangtonsAnt.Basin.Strand
open Grid Gulf Pier Jetty Buoy Quay Marina Delta Estuary

variable {s : State} {q : Bool} {r c d x y X : Int} {P k m n i j b : Nat} {l : List Int}

theorem copy (h : March s q P k) (t : x%(k:Int)∈columns s q P k r)
    (p : s.pos.1+P≤x) : At s q x (r-x) := by
  obtain ⟨a,ha,e⟩ := List.mem_map.mp t
  obtain ⟨i,y⟩ := low.mp ha
  have := distance s a
  have u : (run s a).pos.1≤x := by omega
  let b := ((x-(run s a).pos.1)/(k:Int)).toNat
  have d := Int.emod_add_ediv_mul (x-(run s a).pos.1) (k:Int)
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e.symm,Int.zero_add] at d
  have w : ↑(b*k) = x-(run s a).pos.1 := by
    unfold b
    rw [Int.natCast_mul,Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))]
    exact d
  refine ⟨b*P+a,touch ((h.shift b a).2.trans y) ?_⟩
  rw [(h.shift b a).1,w]
  omega

theorem lift (h : March s q P k) (hc : Clear s X) (t : ∀ i, r≤rank s q i)
    (u : Block k (columns s q P k r) c m) :
    ∃ x : Int, x%(k:Int)=c%(k:Int) ∧ Run s q x r m := by
  let b := (s.pos.1+P+2-c).toNat+(X+1-c).toNat
  have hb : s.pos.1+P+2-c ≤ (b:Int) ∧ X+1-c ≤ (b:Int) := by
    unfold b
    omega
  have hw : (b:Int)≤↑(b*k) := Int.ofNat_le.mpr (Nat.le_mul_of_pos_right b h.speed)
  let x := c+↑(b*k)
  have p : s.pos.1+P+2≤x ∧ X+1≤x := by unfold x;omega
  have e : x%(k:Int)=c%(k:Int) := by
    unfold x
    rw [Int.natCast_mul,Int.add_mul_emod_self_right]
  refine ⟨x,e,⟨by omega,fun _ v => hc _ (by omega),by omega,
    fun _ _ _ => missing t (by omega)⟩,?_⟩
  intro z v g
  exact copy h (u.same e _ v g) (by omega)

end LangtonsAnt.Basin.Strand
