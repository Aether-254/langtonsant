import SignQuotaLive

/-!
# Every phase has a source at bounded lookback

Choose the largest incoming offset, not a shortest path in the
undirected graph. Any predecessor of its starting phase would extend
the line, contradicting maximality. Two sufficiently late equal
queries therefore share their source time if every late source is new.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota

open Bilateral Bilateral.Active

variable {s z : State} {T W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

theorem Base.source (h : Base s P T W) (t : Nat) :
    Source s P t ∨ ∃ r, Source s P r ∧ Arc s P r t := by
  by_cases hx : ∃ r, Arc s P r t
  · obtain ⟨r,d,hd,he⟩ := hx
    let A := fun a => ∃ r d, Line s P r d ∧ (r+d)%P=t ∧ W-d=a
    obtain ⟨a,⟨u,e,hl,hm,ha⟩,hs⟩ := exists_first_nat A ⟨_,r,d,hd,he,rfl⟩
    refine .inr ⟨u,?_,e,hl,hm⟩
    rintro k ⟨b,hb,he'⟩
    have hh := hb.plus (by rwa [he'] : Line s P ((k+b)%P) e)
    have hz : (k+(b+e))%P=t := by
      rw [←Nat.add_assoc,←Nat.mod_add_mod,he',hm]
    have := h.bound _ _ hh
    have := hb.2.1
    exact hs (W-(b+e)) (by omega) ⟨k,b+e,hh,hz,rfl⟩
  exact .inl (fun r he => hx ⟨r,he⟩)

theorem Base.anchor (h : Base s P T W) (hj : T+W≤j) :
    ∃ i, T≤i ∧ i≤j ∧ j≤i+W ∧ Mark s P i ∧
      (run s i).pos=(run s j).pos ∧ (run s (i+P)).pos=(run s (j+P)).pos := by
  rcases h.source (j%P) with hs|⟨r,hr,d,hd,he⟩
  · exact ⟨j,by omega,Nat.le_refl _,by omega,hs,rfl,rfl⟩
  obtain ⟨hi,hj',hm,hx⟩ := h.previous hj hd he
  have hw := h.bound _ _ hd
  have hv := h.live (j-d+P) d (by omega) (by rwa [Nat.add_mod_right,hm])
  rw [Hit,Delta.Same,show j-d+P+d=j+P by omega] at hv
  exact ⟨j-d,hi,by omega,by omega,by unfold Mark;rwa [hm],hx,hv.symm⟩

theorem First.inject (hi : a≤i) (hj : a≤j) (hx : First s a i) (hy : First s a j)
    (he : (run s i).pos=(run s j).pos) : i=j := by
  by_cases hu : i<j
  · exact False.elim (hy i hi hu he)
  by_cases hv : j<i
  · exact False.elim (hx j hj hv he.symm)
  omega

def New (s : State) (P a B : Nat) :=
  ∀ i, B≤i → Mark s P i → First s a i

theorem New.forward (h : New s P a B) (hc : Base s P T W) :
    Forward s (a+B+T+W) P := by
  intro i j hi hj he
  obtain ⟨x,_,_,hx,hm,hu,h₁⟩ := hc.anchor (by omega : T+W≤i)
  obtain ⟨y,_,_,hy,hn,hv,h₂⟩ := hc.anchor (by omega : T+W≤j)
  have ht := First.inject (by omega : a≤x) (by omega : a≤y)
    (h _ (by omega) hm) (h _ (by omega) hn) (hu.trans (he.trans hv.symm))
  rw [←h₁,←h₂,ht]

theorem New.geometry (h : New s P a B) (hp : 0<P) : ∃ T, Equal s s T (T+P) := by
  obtain ⟨T,W,hc⟩ := base s hp
  exact metric.mp ⟨_,h.forward hc⟩

end LangtonsAnt.SignTrace.Grid.Local.Quota
