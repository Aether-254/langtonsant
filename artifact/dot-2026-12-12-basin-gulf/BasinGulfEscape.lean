import BasinReedReport

/-!
# A finite axial cap forces escape toward a fixed quadrant

No finite-support hypothesis. The state can be arbitrarily
colored, provided that site pairs of the full orbit obey Cap.
The sign is fixed once, not chosen afresh at each cutoff.
-/
namespace LangtonsAnt.Basin.Gulf
open Reed Grid Cone

def Gone (s : State) (q : Bool) :=
  ∀ D : Int, ∃ T : Nat, ∀ n, T≤n →
    D≤(run s n).pos.1 ∧ sign q (run s n).pos.2≤ -D

variable {s : State} {w : Nat} {q : Bool} {A X : Int}

theorem clear_column (h : Cap s w) (X : Int) :
    ∃ T, ∀ n, T≤n → (run s n).pos.1≠X := by
  have hr : ¬∃ u, Hot s u :=
    ((away_iff (F:=[])).mpr (show Tail s w from ⟨0,h⟩)).transient
  by_cases hp : ∃ z, Seen s X z
  · obtain ⟨z,hz⟩ := hp
    let cells := (List.range (2*w+1)).map fun i : Nat => (X,z-w+i)
    obtain ⟨T,hT⟩ := recurrent_tail (fun i => (run s i).pos) cells
    refine ⟨T,?_⟩
    intro n hn hx
    have hv : Seen s X (run s n).pos.2 := ⟨n,Prod.ext hx rfl⟩
    have := h.thin hv hz
    have := h.thin hz hv
    apply hr
    refine ⟨_,hT n hn ?_⟩
    exact List.mem_map.mpr ⟨((run s n).pos.2-z+w).toNat,List.mem_range.mpr (by omega),
      Prod.ext hx.symm (by dsimp;omega)⟩
  exact ⟨0,fun n _ hx => hp ⟨_,n,Prod.ext hx rfl⟩⟩

theorem through (h : Cap s w) (he : East s) (X : Int) :
    ∃ T, ∀ n, T≤n → X≤(run s n).pos.1 := by
  obtain ⟨T,hT⟩ := clear_column h X
  refine ⟨T,?_⟩
  intro n hn
  apply Int.le_of_not_gt
  intro hx
  obtain ⟨m,hm⟩ := he (max X (s.pos.1+n))
  have := prefix_bound s m
  have hnext : X≤(run (run s n) (m-n)).pos.1 := by
    rw [←run_add,show n+(m-n)=m by omega];omega
  obtain ⟨k,_,hk⟩ := Spray.crossing hx hnext
  exact hT (n+k) (by omega) (by rw [run_add];exact hk.1)

theorem turned (p : Point) (q : Bool) :
    (rotatePoint (Grid.roll q) p).1= -sign q p.2 ∧
    sign (!q) (rotatePoint (Grid.roll q) p).2= -p.1 := by
  cases q <;> simp [Grid.roll,sign,rotatePoint]

theorem gone (h : Cap s w) (hf : Far s q) : Gone s q := by
  intro D
  have he : East s := by
    intro z
    obtain ⟨x,y,hx,_,i,hi⟩ := hf z
    exact ⟨i,by rw [hi];exact hx⟩
  obtain ⟨T,hT⟩ := through h he D
  obtain ⟨R,hR⟩ := through (h.rotate _) hf.turn D
  refine ⟨max T R,?_⟩
  intro n hn
  have := hR n (by omega)
  rw [rotate_run] at this
  simp only [rotateState,(turned _ q).1] at this
  exact ⟨hT n (by omega),by omega⟩

theorem Gone.turn (g : Gone s q) : Gone (rotateState (Grid.roll q) s) (!q) := by
  intro D
  obtain ⟨T,hT⟩ := g D
  refine ⟨T,?_⟩
  intro n hn
  have := hT n hn
  rw [rotate_run]
  simp only [rotateState,(turned _ q).1,(turned _ q).2]
  omega

theorem escape (h : Cap s w) : ∃ r q, Gone (rotateState r s) q := by
  obtain ⟨r,he⟩ := facing s
  obtain ⟨q,hq⟩ := (h.rotate r).far he
  exact ⟨r,q,gone (h.rotate r) hq⟩

theorem Gone.spatial (g : Gone s q) (D : Int) :
    ∃ A : Int, ∀ ⦃x y⦄, A≤x → At s q x y → y≤ -D := by
  obtain ⟨T,hT⟩ := g D
  refine ⟨s.pos.1+T,?_⟩
  rintro x y hx ⟨n,hn⟩
  have h0 := prefix_bound s n
  rw [hn] at h0
  dsimp only at h0
  have h1 := (hT n (by omega)).2
  rwa [hn,show (x,sign q y).2=sign q y from rfl,sign_twice] at h1

end LangtonsAnt.Basin.Gulf
