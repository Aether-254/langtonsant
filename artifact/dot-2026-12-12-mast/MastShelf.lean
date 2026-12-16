import MastRidge

/-!
# The exact remaining contact restrictions for the 22-step gap

These are restrictions on actual earlier contacts, without any
assumption of another record after the endpoint of the gap.
-/
namespace LangtonsAnt.Pigment.Mast
open Inlet Tack
set_option maxHeartbeats 670000
variable {s : State} {f : FiniteState} {r : Direction} {o p : Point}
  {t u : Nat}

theorem deeper (a : Wake.Lamps s) (z : Anchor s) (h : Pin s 16 (-4,2) .west)
    (g : Wake.Floor s (-2)) (b : Wake.Pale s) : Shelf s := by
  obtain ⟨p,r⟩ := deep a z h g
  have x := line (a:= -2) h (by decide)
  obtain ⟨j,k,v,w⟩ := ridge a h r b
  have white : (run s 19).board ((-2:Int)-1,-(-2:Int))=false :=
    carry (s:=s) 16 (by decide) w (fun _ l b => x.before l b) a.zero.atP
  intro i l y
  by_cases n : 16≤i
  · have q := x.clear z p white n l;omega
  by_cases c : i=0
  · rw [c,a.zero.atP,p];exact .inr rfl
  by_cases d : i<12
  · have m := fresh12 a i (by omega) d;omega
  rcases (show i=12 ∨ i=13 ∨ i=14 ∨ i=15 by omega) with rfl|rfl|rfl|rfl
  · rw [r.atP,p];exact .inl rfl
  · rw [j.atP] at y;exact absurd y (by decide)
  · rw [k.atP] at y;exact absurd y (by decide)
  rw [v.atP] at y;exact absurd y (by decide)

theorem shelf (z : Span f r t u o p) (l : u=t+22) : Shelf (viewed f.toState t r o) := by
  obtain ⟨v,b⟩ := launch z l
  obtain ⟨a,c⟩ := Wake.light z.first v
  have y := (anchor z l).1
  cases Wake.detour a c b with
  | west w m d => exact shallow a y (line w (by rw [m];decide)) (by decide) d
  | side w d => exact shallow a y (line w (by decide)) (by decide) d
  | deep w _ g => exact deeper a y w g c

#print axioms deeper
#print axioms shelf
end LangtonsAnt.Pigment.Mast
