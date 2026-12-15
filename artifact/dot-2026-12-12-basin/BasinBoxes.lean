import BasinSix

/-!
# Counting disjoint cut charges

The cover list need only contain the queried sites before N. The proof
adds disjoint first-coordinate fibres; even a cover with repetitions
must pay once for each distinct height witnessed in each column.
-/
namespace LangtonsAnt.Basin

def bill (L : List Point) (c : Int) : Nat := (L.filter fun p => decide (p.1=c)).length

def Covers (s : State) (N : Nat) (L : List Point) : Prop :=
  ∀ i, i<N → (run s i).pos ∈ L

variable {s : State} {N : Nat} {X : Int} {L : List Point}

theorem at_least (c : Int) (ys : List Int) (hn : ys.Nodup)
    (hm : ∀ y ∈ ys, (c,y)∈L) : ys.length≤bill L c := by
  have hsub : ys⊆(L.filter fun p => decide (p.1=c)).map Prod.snd := by
    intro y hy
    exact List.mem_map.mpr ⟨(c,y),List.mem_filter.mpr ⟨hm _ hy,by simp⟩,rfl⟩
  simpa only [List.length_map,bill] using hn.length_le_of_subset hsub

theorem partition (L : List Point) (c : Int) :
    bill L c+(L.filter fun p => decide (p.1≠c)).length=L.length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    unfold bill at *
    simp only [ne_eq,decide_not] at ih
    by_cases h : p.1=c <;> simp [h] <;> omega

theorem accumulate (X : Int) (n : Nat) (h : ∀ c, X≤c → c<X+n → 6≤bill L c) :
    6*n≤L.length := by
  induction n generalizing L with
  | zero => simp
  | succ n ih =>
    let c := X+(n:Int)
    have hh := h c (by unfold c;omega) (by unfold c;omega)
    have hl : 6*n≤(L.filter fun p => decide (p.1≠c)).length := by
      apply ih
      intro z hz hz'
      have hw := h z hz (by omega)
      have eq : bill (L.filter fun p => decide (p.1≠c)) z=bill L z := by
        unfold bill
        rw [List.filter_filter]
        have be : (fun p : Point => decide (p.1=z) && decide (p.1≠c)) =
            (fun p => decide (p.1=z)) := by
          funext p
          have : z≠c := by unfold c;omega
          by_cases h : p.1=z <;> simp [h,this]
        rw [be]
      exact eq.symm ▸ hw
    have := partition L c
    omega

theorem column (hs : s.pos.1<X) (hc : Clear s X) (he : X+9≤(run s N).pos.1)
    (hL : Covers s N L) : 6≤bill L X := by
  obtain ⟨ys,hd,hl,hy⟩ := six hs hc he
  rw [←hl]; apply at_least _ _ hd
  intro y h
  obtain ⟨i,hi,hp⟩ := hy _ h
  rw [←hp]
  exact hL i hi

theorem east (hs : s.pos.1<X) (hc : Clear s X) (n : Nat)
    (he : X+8+n≤(run s N).pos.1) (hL : Covers s N L) : 6*n≤L.length := by
  apply accumulate X
  intro c h₁ h₂
  exact column (by omega) (fun p hp => hc p (by omega)) (by omega) hL

theorem footprint (hs : s.pos.1<X) (hc : Clear s X) (hL : Covers s N L) :
    6*((run s N).pos.1-X-8).toNat≤L.length := by
  by_cases h : (run s N).pos.1<X+8
  · omega
  exact east hs hc _ (by omega) hL

end LangtonsAnt.Basin
