import TriadShape

/-! A shape-only last row for a three-rail verifier. The test may omit
all event chronology at that row. It is necessary, not sufficient. -/
namespace LangtonsAnt.RankPorts.Triad.Terminal

def paint (a : Shape) (x y z : Nat) : Shape :=
  ⟨x-a.i,y-a.j,z-a.k,x-a.u,y-a.v,z-a.z⟩

def admit (p : Bool) (s : Bool) (a : Shape) (cap : Nat)
    (f : Nat → Shape → Bool) (x y z : Nat) : Bool :=
  let b := paint a x y z
  let j := total b
  decide (0<j ∧ j≤cap ∧ j=b.u+b.v+b.z) && compatible p a b && f j (shiftShape s p b)

def feasible (p s : Bool) (a : Shape) (cap : Nat)
    (f : Nat → Shape → Bool) : Bool :=
  (List.range (a.i+cap+1)).any fun x =>
    (List.range (a.j+cap+1)).any fun y =>
      (List.range (a.k+cap+1)).any fun z => admit p s a cap f x y z

private theorem equal_total {p : Bool} {a i b j : Nat}
    (h : laneOK p a i b j=true) : a+b=i+j := by
  simp only [laneOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  exact h.1.1.1.1.1

theorem may_continue {p s : Bool} {a b : Shape} {cap : Nat}
    {f : Nat → Shape → Bool} (hc : compatible p a b=true)
    (hb : valid b) (hp : 0<total b) (hcap : total b≤cap)
    (hf : f (total b) (shiftShape s p b)=true) :
    feasible p s a cap f=true := by
  let x := a.i+b.i
  let y := a.j+b.j
  let z := a.k+b.k
  have hl := equal_total (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
  have hm := equal_total (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2
  have hr := equal_total (Bool.and_eq_true_iff.mp hc).2
  have hx : x∈List.range (a.i+cap+1) := by
    apply List.mem_range.mpr
    unfold x total at *
    omega
  have hy : y∈List.range (a.j+cap+1) := by
    apply List.mem_range.mpr
    unfold y total at *
    omega
  have hz : z∈List.range (a.k+cap+1) := by
    apply List.mem_range.mpr
    unfold z total at *
    omega
  have he : paint a x y z=b := by
    have h1 : x-a.i=b.i := by dsimp [x];omega
    have h2 : y-a.j=b.j := by dsimp [y];omega
    have h3 : z-a.k=b.k := by dsimp [z];omega
    have h4 : x-a.u=b.u := by dsimp [x];omega
    have h5 : y-a.v=b.v := by dsimp [y];omega
    have h6 : z-a.z=b.z := by dsimp [z];omega
    unfold paint
    rw [h1,h2,h3,h4,h5,h6]
  simp only [feasible,List.any_eq_true]
  refine ⟨x,hx,y,hy,z,hz,?_⟩
  change total b = b.u+b.v+b.z at hb
  unfold admit
  simp only [he, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hp,hcap,hb⟩,hc⟩,hf⟩

#print axioms may_continue
end LangtonsAnt.RankPorts.Triad.Terminal
