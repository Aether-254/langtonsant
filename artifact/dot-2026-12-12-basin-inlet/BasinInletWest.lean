import BasinGulfReport

/-!
# The entire western region visited before an escape has a rank floor

Gone comes from a global finite axial cap after one orientation
choice. For any fixed western region, every visit occurs before
a finite time. Its signed ranks therefore have a common lower bound
regardless of support or transience assumptions on individual sites.
-/
namespace LangtonsAnt.Basin.Inlet
open Reed Gulf Grid Cone

def Wall (s : State) (q : Bool) (X y : Int) :=
  ∀ ⦃t z⦄, t<X → At s q t z → X+y+2≤t+z

def Shelf (s : State) (q : Bool) (X y : Int) :=
  ∀ ⦃t z⦄, t<X → At s q t z → y+3≤z

variable {s : State} {w : Nat} {q : Bool} {A K x a X y : Int}

theorem western (g : Gone s q) (A : Int) :
    ∃ (T : Nat) (K : Int), (∀ i, (run s i).pos.1<A → i<T ∧ K<rank s q i) ∧
      ∀ ⦃t z⦄, t<A → At s q t z → K<t+z := by
  obtain ⟨T,hT⟩ := g A
  have hh (i : Nat) (hi : (run s i).pos.1<A) : i<T :=
    Nat.lt_of_not_ge fun hn => Int.not_le_of_gt hi (hT i hn).1
  refine ⟨T,rank s q 0-T,fun i hi => ⟨hh i hi,?_⟩,?_⟩
  · have := rank_bound s q i
    have := hh i hi
    omega
  intro t z ht hp
  obtain ⟨i,hi,hz⟩ := at_rank hp
  have := hh i (by omega)
  have := rank_bound s q i
  omega

theorem Wall.shelf (u : Wall s q X y) : Shelf s q X y := by
  intro t z ht hp
  have := u ht hp
  omega

theorem drop_wall (d : Drop s q A X y) (b : Sharp s w q x a X y)
    (hs : s.pos.1<A) (hc : Clear s A)
    (ha : ∀ ⦃t z⦄, t<A → At s q t z → K<t+z)
    (hk : X+y+1≤K) : Wall s q X y := by
  have prev (t z) (ht : t<X) (hp : At s q t z) : X+y<t+z := by
    by_cases hv : t<A
    · have := ha hv hp;omega
    exact d.prior (by omega) ht hp
  intro t z ht hp
  apply Int.le_of_not_gt
  intro hu
  have he := prev _ _ ht hp
  have hl : A≤t := by
    by_cases hv : t<A
    · have := ha hv hp;omega
    omega
  have hm : Mark s q t z := by
    apply marked hp (by omega) (fun p hh => hc _ (by omega))
    exact .inl ⟨fun hh => by have := prev _ _ ht hh;omega,
      fun hh => by have := prev _ _ (by omega) hh;omega⟩
  have h₀ := b.first.origin
  cases q <;> simp [Mark,sign] at hm h₀ <;> omega

end LangtonsAnt.Basin.Inlet
