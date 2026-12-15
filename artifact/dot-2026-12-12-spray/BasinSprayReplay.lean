import BasinBoxes

/-!
# A nine-column first-crossing test on arbitrary boards

The cut at X is only tested up to the first arrival at X+9. Initial
colors need agree with white only at the sites actually queried in
X through X+8 before that arrival. The comparison erases the whole
east half-plane but replays only the certified prefix.
-/
namespace LangtonsAnt.Basin.Spray

def Erased (s : State) (X : Int) : State :=
  {s with board := fun p => if X≤p.1 then false else s.board p}

def Taint (s : State) (X : Int) (r : Nat) : Prop :=
  ∃ i, i<r ∧ X≤(run s i).pos.1 ∧ (run s i).pos.1<X+9 ∧ s.board (run s i).pos=true

def Drawn (s : State) (N : Nat) (D : List Point) : Prop :=
  ∀ i, i<N → s.board (run s i).pos=true → (run s i).pos∈D

def First (s : State) (Y : Int) (r : Nat) : Prop :=
  (run s r).pos.1=Y ∧ ∀ i, i<r → (run s i).pos.1<Y

variable {s b : State} {N r : Nat} {X Y : Int} {L D : List Point}

theorem first_time (P : Nat → Prop) (h : P N) :
    ∃ t, t≤N ∧ P t ∧ ∀ i, i<t → ¬ P i := by
  induction N using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : ∃ i, i<n ∧ P i
    · obtain ⟨i,hi,hp⟩ := he
      obtain ⟨t,ht,hh⟩ := ih i hi hp
      exact ⟨t,by omega,hh⟩
    · exact ⟨n,Nat.le_refl _,h,fun i hi hh => he ⟨i,hi,hh⟩⟩

theorem crossing (hs : s.pos.1<Y) (he : Y≤(run s N).pos.1) :
    ∃ r, r≤N ∧ First s Y r := by
  obtain ⟨r,hr,hr',hf⟩ := first_time (fun i => Y≤(run s i).pos.1) he
  have hi (i) (hi : i<r) : (run s i).pos.1<Y := Int.lt_of_not_ge (hf i hi)
  refine ⟨r,hr,?_,hi⟩
  have hz : r≠0 := by intro h;rw [h,run_zero] at hr';omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have hj := hi j (by omega)
  simp only [run_succ,step] at hr' ⊢
  cases h : turn ((run s j).board (run s j).pos) (run s j).dir <;>
    simp only [h,move] at hr' ⊢ <;> omega

theorem replay (hp : s.pos=b.pos) (hd : s.dir=b.dir)
    (ha : ∀ j, j<r → s.board (run s j).pos=b.board (run s j).pos)
    (i : Nat) (hi : i≤r) :
    (run s i).pos=(run b i).pos ∧ (run s i).dir=(run b i).dir ∧
    ∀ j, i≤j → j<r → (run s i).board (run s j).pos=(run b i).board (run s j).pos := by
  induction i with
  | zero => exact ⟨hp,hd,fun j _ => ha j⟩
  | succ i ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih (by omega)
    have he := h₃ i (Nat.le_refl _) hi
    simp only [run_succ,step,←h₁,h₂,he,true_and]
    intro j hj hk
    simp only [flip,h₃ j (by omega) hk]

theorem unchanged (hh : First s (X+9) r) (ht : ¬Taint s X r)
    (i : Nat) (hi : i≤r) : (run s i).pos=(run (Erased s X) i).pos := by
  have eq : ∀ j, j<r → s.board (run s j).pos=(Erased s X).board (run s j).pos := by
    intro j hj
    unfold Erased
    dsimp only
    split
    · rename_i hx
      exact Bool.eq_false_iff.mpr (fun h => ht ⟨j,hj,hx,hh.2 j hj,h⟩)
    · rfl
  exact (replay (s:=s) (b:=Erased s X) rfl rfl eq i hi).1

theorem clean (s : State) (X : Int) : Clear (Erased s X) X := by
  intro p hp; simp [Erased,hp]

theorem shortened (hr : r≤N) (hh : First s (X+9) r) (ht : ¬Taint s X r)
    (hL : Covers s N L) : Covers (Erased s X) r L := by
  intro i hi
  rw [←unchanged hh ht i (by omega)]
  exact hL _ (by omega)

theorem untouched_end (hh : First s (X+9) r) (ht : ¬Taint s X r) :
    X+9≤(run (Erased s X) r).pos.1 := by
  rw [←unchanged hh ht _ (Nat.le_refl _),hh.1]; omega

theorem six_or_tainted (hs : s.pos.1<X) (hh : First s (X+9) r)
    (hr : r≤N) (hL : Covers s N L) : 6≤bill L X ∨ Taint s X r := by
  by_cases ht : Taint s X r
  · exact Or.inr ht
  exact Or.inl (column (s:=Erased s X) hs (clean s X) (untouched_end hh ht) (shortened hr hh ht hL))

end LangtonsAnt.Basin.Spray
