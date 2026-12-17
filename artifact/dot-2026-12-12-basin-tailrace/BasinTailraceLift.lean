import BasinSluiceReport

/-!
# Both neighboring gaps are real gaps on every lifted slab

Lift a maximal occupied run and *all* matching phases to the
same eastern representative. Use two free odd times for a
singleton, but three for every longer run.
-/
namespace LangtonsAnt.Basin.Tailrace
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

theorem lift (h : March s q P k) (hc : Clear s X) (t : ∀ i, r≤rank s q i)
    (u : Maximal k (columns s q P k r) c m) :
    ∃ x : Int, x%(k:Int)=c%(k:Int) ∧ Line s q x r m ∧
      Row s q (x+1) (r+2) m (Strand.bill s q P k r 1 c m).length := by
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
  have v : Run s q x r m := by
    refine ⟨⟨by omega,fun _ z => hc _ (by omega),by omega,
      fun _ _ _ => missing t (by omega)⟩,?_⟩
    intro z l g
    exact Strand.copy h (u.slab.same e _ l g) (by omega)
  refine ⟨x,e,⟨v.chain,?_,?_,missing t (by omega),missing t (by omega)⟩,
    Catchment.inside h (Nat.le_of_lt u.short) (by omega) e⟩
  · apply Spit.absent h (start_mem.mp u.first).2
    rw [Int.sub_emod,e,←Int.sub_emod]
  apply Spit.absent h u.gap
  rw [Int.add_emod,e,←Int.add_emod]

theorem payment (h : March s q P k) (hc : Clear s X) (t : ∀ i, r≤rank s q i)
    (hc' : c∈starts k (columns s q P k r)) :
    2*(extent k (columns s q P k r) c + (share s q P k r 1 c).length)+3 ≤
      (Catchment.pool s q P k r c).length +
        (if (c+1)%(k:Int)∉columns s q P k r then 1 else 0) := by
  have v := maximal (residues s q P h.speed r) hc'
  split
  · have := Catchment.payment h hc t hc'
    omega
  rename_i j
  have b : 2≤extent k (columns s q P k r) c := by
    have := mt (isolated v).mp j
    have := v.pos
    omega
  obtain ⟨x,e,a,p⟩ := lift h hc t v
  exact Catchment.projection h e v.short (Sluice.halo a b p)

end LangtonsAnt.Basin.Tailrace
