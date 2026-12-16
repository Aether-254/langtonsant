import BasinShelfWindow
import BasinCapeSplit

/-!
# Exact witnesses at a single frontier

If the signed low is queried before N, the vertical gap is realized
strictly before N. If it has not been queried by then, the proof
instead forces a prefix query at the high end, unless the gap is
already present elsewhere in the shelf. A full-trace endpoint is
not silently assumed to occur before a first crossing.
-/
namespace LangtonsAnt.Basin.Cone.Shelf
open Grid

def Nine (s : State) (N : Nat) (X : Int) : Prop :=
  ∃ i j, i<j ∧ j<N ∧ X≤(run s i).pos.1 ∧ (run s i).pos.1<X+12 ∧
    (run s i).pos.1=(run s j).pos.1 ∧ ((run s j).pos.2-(run s i).pos.2).natAbs=9

variable {s : State} {N : Nat} {X y : Int} {q : Bool}

theorem Gap.exact (g : Gap s N X) (ht : Cape.Tight s) : Nine s N X := by
  obtain ⟨i,j,hij,hn,hl,hr,hx,hg⟩ := g
  have hh : ¬10≤((run s j).pos.2-(run s i).pos.2).natAbs :=
    fun h => ht i j (.inl ⟨hx,h⟩)
  exact ⟨i,j,hij,hn,hl,hr,hx,by omega⟩

theorem single (tab : Closed 8 q) (ht : Cape.Tight s) (e : Cape.Single s q X y)
    (hy : Sample s N q X y) (he : X+12≤(run s N).pos.1) : Nine s N X := by
  rcases alternative tab e.edge.side e.edge.blank he hy with ⟨z,⟨i,_,hp⟩,hz⟩|hg
  · have := e.previous (z:=z) ⟨i,hp⟩
    omega
  exact hg.exact ht

theorem short (tab : Closed 8 q) (ht : Cape.Tight s) (e : Cape.Single s q X y)
    (he : X+12≤(run s N).pos.1) (hn : ¬Sample s N q X (y+9)) : Nine s N X := by
  by_cases hg : Gap s N X
  · exact hg.exact ht
  apply False.elim
  apply reject tab (narrow_of_no_gap hg) he (Y:=base 8 q y)
  refine ⟨e.edge.side,e.edge.blank,?_,?_,?_⟩
  · have h := e.origin
    cases q <;> simp [base,Mark,tag,sign] at h ⊢ <;> omega
  · rintro v ⟨i,hi,hp⟩
    have hh := e.interval (z:=sign q v) (by rw [At,sign_twice];exact ⟨i,hp⟩)
    have ne : sign q v≠y+9 := by
      intro hh
      apply hn
      rw [←hh,Sample,sign_twice]
      exact ⟨i,hi,hp⟩
    cases q <;> simp [base,sign] at hh ne ⊢ <;> omega
  rintro v ⟨i,_,hp⟩
  have hh := e.previous (z:=sign q v) (by rw [At,sign_twice];exact ⟨i,hp⟩)
  cases q <;> simp [base,sign,gate] at hh ⊢ <;> omega

theorem early_or_delayed (tab : Closed 8 q) (ht : Cape.Tight s) (e : Cape.Single s q X y)
    (he : X+12≤(run s N).pos.1) : Nine s N X ∨
      (Sample s N q X (y+9) ∧ ¬Sample s N q X y) := by
  by_cases h : Sample s N q X (y+9)
  · by_cases hp : Sample s N q X y
    · exact .inl (single tab ht e hp he)
    exact .inr ⟨h,hp⟩
  exact .inl (short tab ht e he h)

end LangtonsAnt.Basin.Cone.Shelf
