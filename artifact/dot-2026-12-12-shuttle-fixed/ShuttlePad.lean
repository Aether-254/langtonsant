import ShuttleFive

/-!
# Invisible padding inside a fixed rectangle

All 22 spare cells lie outside the domain of every current or future
query. The first two pin the upper left and upper right corners of
the rectangle. A bottom mark survives every prefix under consideration.
-/
namespace LangtonsAnt.Shuttle.Pad

def ceiling (n : Nat) : Int := 2*(n:Int)+4

def Domain (n : Nat) (p : Point) :=
  p.2≤ceiling n ∧ Keep (floorY n) p

def Frame (n : Nat) (p : Point) :=
  0≤p.1 ∧ p.1≤4 ∧ floorY n-6≤p.2 ∧ p.2≤ceiling n+3

def loft : List Point :=
  [(0,3),(4,3),
   (0,2),(1,2),(2,2),(3,2),(4,2),
   (0,1),(1,1),(2,1),(3,1),(4,1)]

def cellar : List Point :=
  [(4,0),(4,-1),(4,-2),(4,-3),(4,-4),(4,-5),(4,-6),
   (3,-4),(3,-5),(3,-6)]

set_option maxRecDepth 12000 in
theorem templates : loft.Nodup ∧ cellar.Nodup ∧
    (∀ p ∈ loft, 0≤p.1 ∧ p.1≤4 ∧ 1≤p.2 ∧ p.2≤3) ∧
    (∀ p ∈ cellar, 3≤p.1 ∧ p.1≤4 ∧ -6≤p.2 ∧ p.2≤0 ∧
      (p.1=3 → p.2≤ -4)) := by decide +kernel

def spares (n : Nat) :=
  loft.map (addPoint (0,ceiling n)) ++ cellar.map (addPoint (0,floorY n))

theorem spares_length (n : Nat) : (spares n).length=22 := by
  rw [spares,List.length_append,List.length_map,List.length_map]
  rfl

theorem spares_nodup (n : Nat) : (spares n).Nodup := by
  rw [spares,List.nodup_append]
  have hinj : ∀ (a p q : Point), addPoint a p=addPoint a q → p=q := by
    intro a p q h
    apply Prod.ext <;> simp only [addPoint,Prod.mk.injEq] at h ⊢ <;> omega
  refine ⟨injective_list templates.1 _ (hinj _),
    injective_list templates.2.1 _ (hinj _),?_⟩
  intro p hp q hq he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
  have hu := templates.2.2.1 a ha
  have hl := templates.2.2.2 b hb
  simp only [addPoint,Prod.mk.injEq,floor_eq,ceiling] at he
  omega

theorem spares_safe {n : Nat} {p : Point} (hp : p ∈ spares n) :
    Frame n p ∧ ¬ Domain n p := by
  rw [spares,List.mem_append] at hp
  rcases hp with h|h
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    have := templates.2.2.1 q hq
    simp only [Frame,Domain,addPoint,floor_eq,ceiling]
    constructor
    · omega
    · rintro ⟨h₀,_⟩
      omega
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    have := templates.2.2.2 q hq
    simp only [Frame,Domain,Keep,Visible,subPoint,offset,addPoint,floor_eq,ceiling]
    omega

theorem corners (n k : Nat) (h : 2≤k) :
    (0,ceiling n+3) ∈ (spares n).take k ∧ (4,ceiling n+3) ∈ (spares n).take k := by
  rw [show k=k-2+1+1 by omega]
  exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem home (n j : Nat) : Domain n (run (thin n).toState j).pos := by
  rw [(thin_coupling n j).1]
  refine ⟨?_,keep_all n j⟩
  by_cases hj : j≤physicalStart n
  · exact (control n j hj).1.2.2.2
  · have ht : physicalStart n=splitTime n+1 := by unfold physicalStart splitTime epoch;omega
    let k := j-(splitTime n+2)
    rw [show j=splitTime n+1+(k+1) by unfold k;omega,((enters n).align (k+1)).1,
      show 79+(k+1)=80+k by omega]
    have := lower_future k
    simp only [addPoint,offset,ceiling,floor_eq]
    omega

theorem live (n j : Nat) (p : Point) (hp : (run (thin n).toState j).board p=true) :
    Domain n p := by
  induction j with
  | zero =>
    have h : p ∈ thinMarks n := of_decide_eq_true hp
    exact ⟨(thin_bound n p h).2.2.2,((thin_mem n p).mp h).2⟩
  | succ j ih =>
    by_cases he : p=(run (thin n).toState j).pos
    · rw [he]
      exact home n j
    · change flip (run (thin n).toState j).board (run (thin n).toState j).pos p=true at hp
      rw [flip_other _ he] at hp
      exact ih hp

theorem bottom (n d : Nat) (hd : d≤physicalStart n) :
    (2,floorY n-6) ∈ ((thin n).run d).black := by
  have h : (run (thin n).toState d).board (2,floorY n-6)=true := by
    induction d with
    | zero =>
      have he := (thin_rectangle n).2.2.2
      rw [show -(2*(n:Int)+11)=floorY n-6 by rw [floor_eq];omega] at he
      exact decide_eq_true he
    | succ d ih =>
      have hp : (2,floorY n-6) ≠ (run (thin n).toState d).pos := by
        rw [(thin_coupling n d).1]
        have hx := (control n d (by omega)).1.2.2.1
        intro e
        rw [← e] at hx
        simp only [floor_eq] at hx
        omega
      change flip (run (thin n).toState d).board (run (thin n).toState d).pos (2,floorY n-6) = true
      rw [flip_other _ hp]
      exact ih (by omega)
  rw [← FiniteState.toState_run] at h
  exact of_decide_eq_true h

end LangtonsAnt.Shuttle.Pad
