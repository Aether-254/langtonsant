import BasinOrigin

/-!
# Sparse launches before four consecutive sites

Without four consecutive queried sites in X, each returning launch has
one of two effects. It creates a vertical pair of black sites at X,
or (if that pair is already black) another pair one step northeast.
The next use of a completed pair forces a fourth consecutive site.
There is no bound on the number of separate launch components.
-/
namespace LangtonsAnt.Basin

def Four (s : State) (N : Nat) (X : Int) : Prop :=
  ∃ y, Hit s N X (y-1) ∧ Hit s N X y ∧ Hit s N X (y+1) ∧ Hit s N X (y+2)

structure Shelf (X A : Int) (b : Board) : Prop where
  pair : ∀ z, (X+z+1)%2=A → b (X,z-1)=b (X,z)
  shelf : ∀ z, (X+z+1)%2=A → b (X+1,z)=b (X+1,z+1)
  backing : ∀ z, (X+z+1)%2=A → b (X+1,z)=true → b (X,z)=true
  rest : ∀ p : Point, X+2≤p.1 → b p=false

variable {s : State} {N t : Nat} {a b : Board} {X Y A : Int}

theorem east_parity (hx : (run s t).pos.1=X) (hd : (run s t).dir=.east) :
    (X+(run s t).pos.2+1)%2=axisParity s := by
  have := axisParity_run s t
  simpa only [axisParity,weight,hx,hd,Direction.horizontal,↓reduceIte] using this

theorem Shelf.congr (h : Shelf X A a)
    (he : ∀ q : Point, X≤q.1 → a q=b q) : Shelf X A b := by
  have h0 (y : Int) := he (X,y) (by simp)
  have h1 (y : Int) := he (X+1,y) (by dsimp; omega)
  refine ⟨fun z hz => by rw [←h0,←h0,h.pair z hz],fun z hz => by rw [←h1,←h1,h.shelf z hz],?_,?_⟩
  · intro z hz
    rw [←h1,←h0]
    exact h.backing z hz
  · intro p hp
    rw [←he p (by omega)]
    exact h.rest p hp

theorem Shelf.first (h : Shelf X A a) (hy : (X+Y+1)%2=A)
    (he : ∀ q, b q=if q=(X,Y) ∨ q=(X,Y-1) then true else a q) : Shelf X A b := by
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    rw [he,he,h.pair z hz]
    simp only [Prod.mk.injEq,eq_self,true_and]
    congr 1 <;> first | apply propext; omega | rfl
  · intro z hz
    simpa [he,show X+1≠X by omega] using h.shelf z hz
  · intro z hz hb
    have ha : a (X+1,z)=true := by simpa [he,show X+1≠X by omega] using hb
    rw [he,h.backing z hz ha]
    simp
  · intro p hp
    rw [he,h.rest p hp]
    split
    · rename_i hi; rcases hi with rfl|rfl <;> dsimp at hp <;> omega
    · rfl

theorem Shelf.second (h : Shelf X A a) (hy : (X+Y+1)%2=A)
    (ha : a (X,Y)=true)
    (he : ∀ q, b q=if q=(X+1,Y) ∨ q=(X+1,Y+1) then true else a q) :
    Shelf X A b := by
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    simpa [he,show X≠X+1 by omega] using h.pair z hz
  · intro z hz
    rw [he,he,h.shelf z hz]
    simp only [Prod.mk.injEq,eq_self,true_and]
    congr 1 <;> first | apply propext; omega | rfl
  · intro z hz hb
    simp only [he,Prod.mk.injEq] at hb ⊢
    split at hb
    · have : z=Y := by omega
      rw [this,ha]
      simp
    · rw [h.backing z hz hb]
      simp
  · intro p hp
    rw [he,h.rest p hp]
    split
    · rename_i hi; rcases hi with rfl|rfl <;> dsimp at hp <;> omega
    · rfl

theorem Shelf.hole (h : Shelf X (axisParity s) (run s t).board) (hc : Clear s X)
    (ht : t≤N) (hf : ¬Four s N X) (hy : (X+Y+1)%2=axisParity s)
    (ha : (run s t).board (X,Y)=true) :
    (run s t).board (X,Y+1)=false ∧ (run s t).board (X+1,Y+2)=false := by
  have hp : (X+(Y+2)+1)%2=axisParity s := by omega
  have hl := h.pair (Y+2) hp
  rw [show Y+2-1=Y+1 by omega] at hl
  cases hs : (run s t).board (X,Y+2) with
  | false =>
    rw [hl,hs]
    exact ⟨rfl,Bool.eq_false_iff.mpr (fun he => by have := h.backing _ hp he; simp [hs] at this)⟩
  | true =>
    exact False.elim (hf ⟨Y,ink_witness hc ht ((h.pair Y hy).trans ha),ink_witness hc ht ha,
      ink_witness hc ht (hl.trans hs),ink_witness hc ht hs⟩)

end LangtonsAnt.Basin
