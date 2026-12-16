import SkegWindow

/-!
# A local edit from excess diagonal speed and a conditional global bound

SILL is tested only at the successor of a gap shorter than 24.
The speed obstruction under failure of Direct 2 uses one threshold
uniformly over all charts and all later endpoint times.
-/
namespace LangtonsAnt.Pigment.Skeg
open Inlet Tack Palette
set_option maxHeartbeats 750000
variable {f : FiniteState} {r : Direction} {o : Point} {t v N R : Nat}

theorem Opening.witness (a : Opening f r t v) (z : High f t r o) :
    ∃ j p, t+10≤j ∧ j≤v ∧ Bight.level r o+2≤Bight.level r p ∧
      Record f.toState j r p ∧ Sill.Vacant f.toState j r p := by
  obtain ⟨i,j,x,y,g,h,b,_,w⟩ := a
  have l : Bight.level r o≤Bight.level r x := by
    by_cases u : t=i
    · rw [←z.site.endAt,←b.first.site.endAt,u];omega
    have q := b.first.site.past t (by omega)
    rw [z.site.endAt] at q;omega
  have u := b.rise
  obtain ⟨k,q,m,_⟩ := Mast.credit b
  exact ⟨j,y,by omega,h,by omega,b.last,w⟩

theorem install (z : High f t r o) (l : t≤v)
    (fast : (v:Int)-t+4<12*(Bight.level r (run f.toState v).pos-Bight.level r o))
    (n : N≤t+8) (b : 2*(R:Int)≤Bight.level r o) :
    ∃ j p, t+10≤j ∧ j≤v+1 ∧ Record f.toState j r p ∧
      Dock.Extension f (Bight.add f r (Sill.pivot r p)) N R 2 := by
  obtain ⟨j,p,x,y,h,w,c⟩ := (release z l fast).witness z
  have m := z.high
  exact ⟨j,p,x,y,w,Sill.immediate w (by omega) c (by omega) (by omega)⟩

theorem conditional (e : ¬Quay.Direct f 2) :
    ∃ K : Nat, ∀ r t o v, (K:Int)<Bight.level r o → Record f.toState t r o → t≤v →
      let y := Bight.level r (run f.toState v).pos-Bight.level r o
      12*y ≤ (v:Int)-t+(if y%2=0 then 4 else -7) := by
  obtain ⟨k,h⟩ := Sluice.failure e
  refine ⟨k+2*radius f+3,?_⟩
  intro r t o v b z l
  have a : High f t r o := ⟨z,by omega⟩
  rcases window a l with w|g
  · obtain ⟨j,p,_,_,u,x,c⟩ := w.witness a
    have d := (h j r p (by omega) x).disabled
    exact False.elim (d ((Sluice.open_iff x (by omega)).mpr (.inr c)))
  exact g

#print axioms Opening.witness
#print axioms install
#print axioms conditional
end LangtonsAnt.Pigment.Skeg
