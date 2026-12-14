import PaletteCount

/-!
# Consequences for an observed span-sixteen passage

These estimates use only the witness road. The next module supplies
that road from the checked eighteen-column gap detector.
-/
namespace LangtonsAnt.Palette
set_option maxHeartbeats 0
variable {s : State} {B X : Int} {n N : Nat} {ps : List Point}

theorem types16 {l r : Point} (h : Pair s N X B 2 l r) :
    (weight l=B ∧ weight r=B+14) ∨
    (weight l=B ∧ weight r=B+16) ∨
    (weight l=B+2 ∧ weight r=B+16) ∨
    (weight l=B+1 ∧ weight r=B+15) := by
  have a := h.low.phase
  have b := h.high.phase
  have c := h.lw
  have d := h.rw
  have e := h.gap
  omega

theorem aligned16 {l r : Point} (h : Pair s N X B 2 l r)
    (ha : (B+1)%2=axisParity s) :
    (weight l=B ∨ weight r=B+16) ∧
    (weight l=B ∨ weight l=B+2) ∧ (weight r=B+14 ∨ weight r=B+16) := by
  have a := h.low.phase
  have b := h.high.phase
  have c := types16 h
  omega

def Cover16 (s : State) (N : Nat) (X B R : Int) (ps : List Point) : Prop :=
  ∀ p : Point, X-8≤p.1 → p.1≤R →
    (B≤weight p ∧ weight p≤B+2 ∨ B+14≤weight p ∧ weight p≤B+16) →
    Single s N p → p∈ps

theorem rate16 (road : Road s n X) (hn : n≤N)
    (band : ∀ i≤N, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+16)
    (start : s.pos.1<X-8)
    (fresh : ∀ p : Point, X-8≤p.1 → s.board p=false)
    (cover : Cover16 s N X B ((run s n).pos.1+2) ps) :
    (run s n).pos.1 < X+17+20*((ps.length+1)/2 : Nat) := by
  let M := (ps.length+1)/2+1
  by_cases far : X+(M*(2+18) : Nat)-(2:Nat)-1≤(run s n).pos.1
  · have bound : 2*M≤ps.length+1 := by
      apply record_cost (d:=2) (B:=B) (by omega) road hn _ (by omega)
        (fun p hp => fresh p (by omega)) far
      · intro p a b e
        exact cover p (by omega) (by omega) (by omega)
      intro i hi
      have h := band i hi
      omega
    unfold M at bound
    omega
  unfold M at far
  omega

theorem rate16_now (road : Road s N X)
    (band : ∀ i≤N, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+16)
    (start : s.pos.1<X-8)
    (fresh : ∀ p : Point, X-8≤p.1 → s.board p=false)
    (cover : Cover16 s N X B ((run s N).pos.1-1) ps) :
    (run s N).pos.1 < X+20+20*(ps.length/2 : Nat) := by
  let M := ps.length/2+1
  by_cases far : X+(M*(2+18) : Nat) ≤ (run s N).pos.1
  · have wide : ∀ i≤N, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+14+(2:Nat) := by
      intro i hi
      have h := band i hi
      omega
    obtain ⟨l,r⟩ := stacks (M:=M) (d:=2) road (Nat.le_refl _) wide (by omega)
      (fun p hp => fresh p (by omega)) (by omega)
    have bound : 2*M≤ps.length := by
      apply count (d:=2) (by omega) l r
      intro p a b e paid
      apply cover p (by omega) (by omega) (by omega)
      rcases paid with eq|h
      · rw [eq] at b;omega
      exact h
    unfold M at bound
    omega
  unfold M at far
  omega

#print axioms types16
#print axioms aligned16
#print axioms rate16
#print axioms rate16_now
end LangtonsAnt.Palette
