import SnowTwinRecord

/-!
# Replay a prefix backwards through a reflection

Reversing a turn interchanges left and right. A reflection also
interchanges them. Thus the reflected reverse path uses exactly
the original colors in reverse order, not a geometric shortcut
with unconstrained reads.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin

structure Mirror where
  f : Point → Point
  rev : Direction → Direction
  inj : ∀ a b, f a=f b → a=b
  back : ∀ p h, move (f (move p h)) (rev h)=f p
  switched : ∀ c h, rev (turn c h)=turn (!c) (rev h)

variable {r s t w : Trace} {i j k : Nat} {F : Mirror}

theorem backward (c : Bool) (h : Direction) : turn (!c) (turn c h)=h := by
  cases c <;> cases h <;> rfl

theorem Mirror.cancel (F : Mirror) (c : Bool) (h : Direction) :
    turn c (F.rev (turn c h))=F.rev h := by
  rw [F.switched]
  simpa only [Bool.not_not] using backward (!c) (F.rev h)

theorem nextSite (s : Trace) (i : Nat) :
    site s (i+1)=move (site s i) (dir s (i+1)) := rfl

theorem nextDir (s : Trace) (i : Nat) :
    dir s (i+1)=turn (bit s i) (dir s i) := rfl

structure Cursor (r t : Trace) (F : Mirror) (k : Nat) : Prop where
  live : k<t.n
  point : r.head.pos=F.f (site t k)
  heading : r.head.dir=F.rev (dir t (k+1))
  free : ∀ j, j≤k → ¬r.hit (F.f (site t j))

theorem Cursor.take (h : Cursor r t F k) :
    ∃ s : Trace, s.n=r.n+1 ∧ s.cost=r.cost+coin (bit t k) ∧
      Preserves r s r.n ∧ atSite s r.n (F.f (site t k)) (bit t k) ∧
      ∀ i, k=i+1 → Cursor s t F i := by
  have hn : ¬r.hit r.head.pos := by
    rw [h.point]; exact h.free k (Nat.le_refl _)
  obtain ⟨s,hs,hc,hd,hp,ha,hb,hu⟩ := record hn (bit t k)
  rw [h.heading,nextDir,F.cancel] at hd hp
  rw [h.point] at hp hb
  refine ⟨s,hs,hc,ha,hb,?_⟩
  rintro i rfl
  have hk := h.live
  refine ⟨by omega,?_,hd,?_⟩
  · rw [hp,nextSite,F.back]
  · intro j hj he
    rcases hu _ he with hh|hh
    · exact h.free _ (by omega) hh
    rw [h.point] at hh
    exact t.fresh _ hk j (by omega) (F.inj _ _ hh)

theorem descend (h : Cursor r t F k) :
    ∃ w : Trace, w.n=r.n+(k+1) ∧ w.cost=r.cost+mass t (k+1) ∧
      Preserves r w r.n ∧
      ∀ j, j≤k → atSite w (r.n+(k-j)) (F.f (site t j)) (bit t j) := by
  induction k generalizing r with
  | zero =>
    obtain ⟨w,hn,hc,ha,hb,_⟩ := h.take
    refine ⟨w,hn,?_,ha,?_⟩
    · rw [succ h.live,show mass t 0=0 from rfl,Nat.zero_add,hc]
    · intro j hj
      rw [show j=0 by omega]
      exact hb
  | succ k ih =>
    obtain ⟨s,hn,hc,ha,hb,hg⟩ := h.take
    obtain ⟨w,hw,he,hp,hr⟩ := ih (hg k rfl)
    refine ⟨w,by omega,?_,ha.trans hp (by omega),?_⟩
    · rw [succ h.live]
      omega
    · intro j hj
      by_cases he : j=k+1
      · rw [he,Nat.sub_self,Nat.add_zero]
        exact hp.copy (by omega : r.n<s.n) hb
      rw [show r.n+(k+1-j)=s.n+(k-j) by omega]
      exact hr _ (by omega)

#print axioms backward
#print axioms Mirror.cancel
#print axioms Cursor.take
#print axioms descend
end LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin
