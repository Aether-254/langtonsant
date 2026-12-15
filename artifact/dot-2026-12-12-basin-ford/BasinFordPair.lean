import BasinTierCounts

/-!
# A two-site column that the ant eventually crosses

The two sites must start with opposite colors. If they began with
equal colors, the equal-pair return invariant would block every
eastward passage. The heights are not prescribed and do not need
to be assumed adjacent.
-/
namespace LangtonsAnt.Basin.Ford
open Tier Spray

def Sparse (s : State) (X : Int) := ∀ n, ¬Group s n X 3

structure Strip (s : State) (X y z : Int) : Prop where
  ne : y≠z
  hit : ∀ t, (run s t).pos.1=X → (run s t).pos.2=y ∨ (run s t).pos.2=z

def Opposite (s : State) (X y z : Int) := s.board (X,y)≠s.board (X,z)

variable {s : State} {X y z : Int} {N : Nat}

theorem Sparse.strip (h : Sparse s X) (hw : s.pos.1<X) (he : X<(run s N).pos.1) :
    ∃ y z, Strip s X y z := by
  obtain ⟨ys,hn,hl,hh⟩ := pair hw he
  obtain ⟨y,z,rfl⟩ : ∃ y z, ys=[y,z] := by
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      cases ys with
      | nil => simp at hl
      | cons z ys =>
        have heq : ys=[] := by simpa using hl
        exact ⟨y,z,by rw [heq]⟩
  have hne : y≠z := by simpa using hn
  refine ⟨y,z,hne,?_⟩
  intro t ht
  let w := (run s t).pos.2
  by_cases ha : w=y ∨ w=z
  · exact ha
  exfalso
  apply h (N+t+1)
  refine ⟨[w,y,z],by simp;omega,rfl,?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact ⟨t,by omega,Prod.ext ht rfl⟩
  · obtain ⟨j,hj,heq⟩ := hh _ hp
    exact ⟨j,by omega,heq⟩

theorem Strip.only (h : Strip s X y z) {w : Int} (hp : Hit s N X w) :
    w=y ∨ w=z := by
  obtain ⟨t,_,ht⟩ := hp
  have hh := h.hit t (by rw [ht])
  rwa [ht] at hh

theorem Strip.no_triple (h : Strip s X y z) (N : Nat) : ¬Triple s N X := by
  rintro ⟨w,h₁,h₂,h₃⟩
  have := h.only h₁
  have := h.only h₂
  have := h.only h₃
  omega

theorem Strip.initial (h : Strip s X y z) (hw : s.pos.1<X) (he : X<(run s N).pos.1) :
    Opposite s X y z := by
  intro same
  have mono (w : Int) (hp : Hit s N X w) : s.board (X,w)=s.board (X,z) := by
    rcases h.only hp with rfl|rfl
    · exact same
    · rfl
  apply sweep hw he (EqualPairs s N X)
  · exact fun a b ha hb _ => (mono a ha).trans (mono b hb).symm
  · intro a b ha hb u v hu hv huv
    rw [←hb (X,u) (by simp),←hb (X,v) (by simp)]
    exact ha _ _ hu hv huv
  · exact fun _ ht hx hd hb =>
      reset he (h.no_triple N) ht (Prod.ext hx rfl) hd hb

end LangtonsAnt.Basin.Ford
