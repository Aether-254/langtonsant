import SignLocalOrder

/-!
# The finite phase order is a disjoint union of chains

When two lines have a common start or a common end their remaining
endpoints are comparable. Thus equality or comparability is itself
an equivalence relation, not merely the transitive closure of one.
-/

namespace LangtonsAnt.SignTrace.Grid.Local

def Linked (s : State) (P r t : Nat) := r=t ∨ Arc s P r t ∨ Arc s P t r

variable {s : State} {P r t u d e : Nat}

theorem cancel (h : (r+d)%P=(t+d)%P) : r%P=t%P := by
  obtain ⟨a,b,he⟩ := Nat.mod_eq_mod_iff.mp h
  exact Nat.mod_eq_mod_iff.mpr ⟨a,b,by omega⟩

theorem later (h : Line s P r d) (g : Line s P r e) (hl : d<e) :
    Arc s P ((r+d)%P) ((r+e)%P) := by
  obtain ⟨hr,_,B,hb⟩ := h
  obtain ⟨_,_,C,hc⟩ := g
  refine ⟨e-d,⟨Nat.mod_lt _ (by omega),by omega,max B C+d,?_⟩,?_⟩
  · intro i hi hm
    have ht : (i-d)%P=r := by
      have hh := cancel (show (i-d+d)%P=(r+d)%P by rwa [show i-d+d=i by omega])
      rwa [Nat.mod_eq_of_lt hr] at hh
    have ha := hb _ (by omega) ht
    have hu := hc _ (by omega) ht
    rw [Hit,Delta.Same,show i-d+d=i by omega] at ha
    rw [Hit,Delta.Same,show i-d+e=i+(e-d) by omega] at hu
    exact hu.trans ha.symm
  have hh := Nat.add_mod_eq_add_mod_right (e-d) (Nat.mod_mod (r+d) P)
  rwa [show r+d+(e-d)=r+e by omega] at hh

theorem earlier (h : Line s P r d) (g : Line s P t e)
    (he : (r+d)%P=(t+e)%P) (hl : d<e) : Arc s P t r := by
  obtain ⟨hr,_,B,hb⟩ := h
  obtain ⟨ht,_,C,hc⟩ := g
  have hm : (t+(e-d))%P=r := by
    have hh := cancel (show (t+(e-d)+d)%P=(r+d)%P by rw [show t+(e-d)+d=t+e by omega,he])
    rwa [Nat.mod_eq_of_lt hr] at hh
  refine ⟨e-d,⟨ht,by omega,max B C,?_⟩,hm⟩
  intro i hi hx
  have hs := (Nat.add_mod_eq_add_mod_right (e-d) (hx.trans (Nat.mod_eq_of_lt ht).symm)).trans hm
  have hu := hb (i+(e-d)) (by omega) hs
  have hv := hc i (by omega) hx
  rw [Hit,Delta.Same,show i+(e-d)+d=i+e by omega] at hu
  exact hu.symm.trans hv

theorem branch (h : Arc s P r t) (g : Arc s P r u) : Linked s P t u := by
  obtain ⟨d,hd,rfl⟩ := h
  obtain ⟨e,he,rfl⟩ := g
  by_cases hl : d<e
  · exact Or.inr (Or.inl (later hd he hl))
  by_cases hr : e<d
  · exact Or.inr (Or.inr (later he hd hr))
  exact Or.inl (by rw [show d=e by omega])

theorem confluence (h : Arc s P r u) (g : Arc s P t u) : Linked s P r t := by
  obtain ⟨d,hd,hx⟩ := h
  obtain ⟨e,he,hy⟩ := g
  by_cases hl : d<e
  · exact Or.inr (Or.inr (earlier hd he (hx.trans hy.symm) hl))
  by_cases hr : e<d
  · exact Or.inr (Or.inl (earlier he hd (hy.trans hx.symm) hr))
  have hh := cancel (hx.trans (by rw [show d=e by omega,hy]))
  rw [Nat.mod_eq_of_lt hd.1,Nat.mod_eq_of_lt he.1] at hh
  exact Or.inl hh

theorem Linked.symm (h : Linked s P r t) : Linked s P t r := by
  rcases h with h|h|h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  exact Or.inr (Or.inl h)

theorem Linked.trans (h : Linked s P r t) (g : Linked s P t u) : Linked s P r u := by
  rcases h with rfl|h|h
  · exact g
  · rcases g with rfl|g|g
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl (h.trans g))
    exact confluence h g
  rcases g with rfl|g|g
  · exact Or.inr (Or.inr h)
  · exact branch h g
  exact Or.inr (Or.inr (g.trans h))

end LangtonsAnt.SignTrace.Grid.Local
