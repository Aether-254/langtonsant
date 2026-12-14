import MoatLink

/-!
# A face protected from either side

The ant starts outside the channel box. A first arrival at the central
face from its western side needs an earlier query along an immediate
flank or an initially black site in the box. The eastern side can be
visited arbitrarily, subject only to no ingress onto that face.
-/

namespace LangtonsAnt.AxialTen.Local
open Generated (roster certified)

def Core (Z B : Int) (p : Point) : Prop :=
  Z-21≤p.1 ∧ p.1≤Z+21 ∧ Inside B p

def Toll (Z B : Int) (s : State) (p : Point) : Prop :=
  Z-21≤p.1 ∧ p.1≤Z+21 ∧
    (p.2=B-1 ∨ p.2=B+10 ∨ (Inside B p ∧ s.board p=true))

variable {A B Z : Int} {s : State} {n : Nat}

private theorem linked_start (ha : Z-21≤A)
    (hs : ¬Core Z B s.pos)
    (hz : ∀ p : Point, A≤p.1 → p.1<A+20 → B≤p.2 → p.2<B+10 → s.board p=false) :
    Linked roster A B Z s := by
  let t := {s with pos := (A-1,B)}
  have hw : t.pos.1<A := by change A-1<A;omega
  have hc := begin_phase (T:=roster) (X:=A) (B:=B) (s:=t) certified hw
  rw [show roster.width=20 by rfl] at hc
  have hp : Park roster A B s.board := park_west (s:=t) (hc hz) hw
  by_cases hx : Z<s.pos.1
  · exact Or.inr ⟨hx,hp⟩
  · refine Or.inl (Or.inl ⟨?_,hp⟩)
    unfold Away Inside
    unfold Core Inside at hs
    omega

theorem gate_pos (i : Nat) :
    Gate B Z (run s i) ↔ (Z<(run s i).pos.1 → (run s (i+1)).pos.1=Z →
      ¬Inside B (run s (i+1)).pos) := by
  rw [run_succ]
  rfl

theorem not_forward (hs : ¬Core Z B s.pos)
    (hc : ∀ i, i<n → ¬Toll Z B s (run s i).pos)
    (hg : ∀ i, i<n → Gate B Z (run s i))
    (hx : (run s n).pos.1=Z) (hy : Inside B (run s n).pos) : False := by
  let t : State := {s with board := fun p =>
    if Z-21≤p.1 ∧ p.1≤Z+21 ∧ B≤p.2 ∧ p.2<B+10 then false else s.board p}
  have hh : ∀ i, i≤n → (run s i).pos=(run t i).pos := by
    apply StripFour.replay_on_queries (s:=s) (t:=t) rfl rfl
    intro i hi
    change _ = if Z-21≤(run s i).pos.1 ∧ (run s i).pos.1≤Z+21 ∧
        B≤(run s i).pos.2 ∧ (run s i).pos.2<B+10 then false else _
    split
    · rename_i h
      cases hb : s.board (run s i).pos with
      | false => rfl
      | true => exact False.elim (hc i hi ⟨h.1,h.2.1,Or.inr (Or.inr ⟨h.2.2,hb⟩)⟩)
    · rfl
  have hpar : 0≤axisParity t ∧ axisParity t<2 := by unfold axisParity;omega
  have hs' : ∃ A : Int, Z-21≤A ∧ A≤Z-20 ∧ (A+B+1)%2=axisParity t := by
    by_cases hp : (Z-21+B+1)%2=axisParity t
    · exact ⟨Z-21,by omega⟩
    · exact ⟨Z-20,by omega⟩
  obtain ⟨A,hl,hu,hp⟩ := hs'
  have hr : Linked roster A B Z t := by
    apply linked_start (s:=t) hl hs
    intro p h₁ h₂ h₃ h₄
    exact ite_eq_left ⟨by omega,by omega,h₃,h₄⟩
  have hw : ∀ i, i≤n → Walls A B Z (run t i) := by
    intro i hi
    unfold Walls RimFree
    rw [←hh i hi]
    intro he hw
    by_cases hit : i<n
    · exact ⟨fun h => hc i hit ⟨by omega,by omega,Or.inl h⟩,
        fun h => hc i hit ⟨by omega,by omega,Or.inr (Or.inl h)⟩⟩
    · rw [show i=n by omega]
      unfold Inside at hy
      omega
  have hg' : ∀ i, i<n → Gate B Z (run t i) := by
    intro i hi
    rw [gate_pos,←hh i (by omega),←hh (i+1) (by omega)]
    exact (gate_pos i).mp (hg i hi)
  rw [hh n (by omega)] at hx hy
  have hh' := linked_barrier (T:=roster) (X:=A) (B:=B) (Z:=Z) (s:=t) (n:=n) certified
  rw [show roster.width=20 by rfl] at hh'
  have := hh' (by omega) hr hp hw hg' hy (by omega)
  omega

end LangtonsAnt.AxialTen.Local
