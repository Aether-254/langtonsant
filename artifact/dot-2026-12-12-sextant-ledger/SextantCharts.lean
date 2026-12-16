import SextantErase

/-!
# A canonical finite scan

If q is supported on [−t,t], read only this interval. Positive t≥3
is enough for the window to include 2. A cell outside the interval
is reconstructed as zero without reading anything.
-/
namespace LangtonsAnt.Pigment.Sextant
set_option maxHeartbeats 840000
variable {q a : Int → Nat} {l i : Int} {k m t : Nat}

structure Chart (q a : Int → Nat) (t : Nat) : Prop extends Ledger q a where
  late : 3≤t
  vanishes : ∀ i, i< -(t:Int) ∨ (t:Int)<i → q i=0

def read (q : Int → Nat) (t : Nat) (i : Int) (black : Bool) :=
  if i< -(t:Int) ∨ (t:Int)<i then 0 else
  decoder q (-(t:Int)) i ((t:Int)+i).toNat ((t:Int)-i).toNat black

theorem Chart.correct (c : Chart q a t) (i : Int) {black : Bool} (b : black=true ↔ q i%2=1) :
    read (erase q i) t i black=q i := by
  have w := c.late
  unfold read
  split
  · exact (c.vanishes _ (by assumption)).symm
  exact c.decode (by omega) (by omega) (by omega) (c.vanishes _ (by omega))
    (c.vanishes _ (by omega)) b

theorem Chart.total (c : Chart q a t) :
    scan (signed q) (-(t:Int)) (2*t+1)=charge q ∧
    scan (half q) (-(t:Int)) (2*t+1)=
      2*scan (fun i => (a i:Int)) (-(t:Int)) (2*t+1)+charge q := by
  have w := c.late
  exact c.whole (by omega) (by omega) (c.vanishes _ (by omega)) (c.vanishes _ (by omega))

theorem Chart.halves (c : Chart q a t) :
    scan (signed q) (-(t:Int)) (t+2)= -1 ∧
    scan (signed q) 3 (t-2)= -(a 2:Int) ∧
    (q 2=3 ↔ scan (half q) 3 (t-2)%2=0) := by
  have w := c.late
  have v : q (3+((t-2:Nat):Int))=0 := c.vanishes _ (by omega)
  exact ⟨c.left (by omega) (c.vanishes _ (by omega)),(c.right v).1,(c.silent v).2.1⟩

#print axioms Chart.correct
#print axioms Chart.total
#print axioms Chart.halves
end LangtonsAnt.Pigment.Sextant
