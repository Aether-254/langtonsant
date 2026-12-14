import FoldProfile

/-!
# Composing and cancelling translated half-plane references

All comparisons include the complete board on x≥0 in the source
frame. Cancellation uses nonnegative intervening displacement.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {s q u : State} {v w : Point} {t i k T P e : Nat}
  {X Y : Int} {l : List Int}

theorem mirrors_join (h : Mirrors 0 v q s) (g : Mirrors 0 w u q) (hw : 0≤w.1) :
    Mirrors 0 (addPoint w v) u s := by
  refine ⟨by rw [h.1,g.1,addPoint_assoc],h.2.1.trans g.2.1,?_⟩
  intro p hp
  have hx : 0≤(addPoint p w).1 := by simp only [addPoint];omega
  rw [←addPoint_assoc,h.2.2 _ hx,g.2.2 _ hp]

theorem mirrors_cancel (h : Mirrors 0 v q s) (g : Mirrors 0 (addPoint w v) u s)
    (hw : 0≤w.1) : Mirrors 0 w u q := by
  refine ⟨?_,h.2.1.symm.trans g.2.1,?_⟩
  · apply (add_drift_inj v _ _).mp
    rw [←h.1,addPoint_assoc,g.1]
  · intro p hp
    have hx : 0≤(addPoint p w).1 := by simp only [addPoint];omega
    rw [←h.2.2 _ hx,addPoint_assoc,g.2.2 _ hp]

theorem Reference.refl (s : State) : Reference s 0 (0,0) s := by
  intro n
  rw [Nat.zero_add]
  exact ⟨⟨(addPoint_zero _).symm,rfl,fun p _ => by rw [addPoint_zero]⟩,rfl⟩

theorem Reference.compose (h : Reference s t v q) (g : Reference q i w u) (hw : 0≤w.1) :
    Reference s (t+i) (addPoint w v) u := by
  intro n
  rw [Nat.add_assoc]
  exact ⟨mirrors_join (h (i+n)).1 (g n).1 hw,(h (i+n)).2.trans (g n).2⟩

theorem Reference.cancel (h : Reference s t v q) (g : Reference s (t+i) (addPoint w v) u)
    (hw : 0≤w.1) : Reference q i w u := by
  intro n
  have hg := g n
  rw [Nat.add_assoc] at hg
  exact ⟨mirrors_cancel (h (i+n)).1 hg.1 hw,(h (i+n)).2.symm.trans hg.2⟩

theorem Reference.synced (h : Reference s t w u) : Synced s u t 0 w := by
  intro n
  rw [Nat.zero_add]
  exact ⟨(h n).1.1,(h n).1.2.1⟩

theorem Panel.emit_reference (h : Panel s T P v X) (hl : LastEastCrossing s X e)
    (hw : ∀ p : Point, X≤p.1 → s.board p=false)
    (hc : Emits s X (Y,l)) : Reference s (e+1) (X,Y) (seed P l) := by
  obtain ⟨a,is,he,ha,hi⟩ := h.unpack hl hc
  have hr : Reference s (e+1) (X,row s a)
      (seed P (is.map (fun j => row s j-row s a))) := h.reference hl hw he
  change row s a=Y at ha
  change is.map (fun j => row s j-row s a)=l at hi
  rwa [hi,ha] at hr

theorem test_block_reference (ht : test v P l=true) (k : Nat) :
    Reference (seed P l) (P*k) (scalePoint v k) (seed P l) := by
  obtain ⟨hm,hp⟩ := test_positive ht
  induction k with
  | zero =>
    simp only [Nat.mul_zero,scalePoint,Int.natCast_zero,Int.zero_mul]
    exact .refl _
  | succ k ih =>
    have h1 : Reference (seed P l) P v (seed P l) := by
      intro n
      rw [Nat.add_comm P n]
      exact ⟨((test_tile ht).lift hp (Int.le_of_lt hm) n).2,
        (test_highway ht).reads_periodic (Nat.zero_le _)⟩
    have he : scalePoint v (k+1:Nat)=addPoint v (scalePoint v k) := by
      apply Prod.ext <;> simp only [scalePoint,addPoint,Int.natCast_succ,
        Int.add_mul,Int.one_mul] <;> omega
    rw [Nat.mul_succ,he]
    exact ih.compose h1 (Int.le_of_lt hm)

#print axioms Reference.compose
#print axioms Reference.cancel
#print axioms Panel.emit_reference
#print axioms test_block_reference

end LangtonsAnt.FreshPieces.Fold
