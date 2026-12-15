import RelayGrowth

/-!
# Shape and cost of a network

Each axis span is at most the number of attachments times half the
clock, rounded up. The sum of both spans uses only the unrounded
clock, even if the two spans are witnessed by different pairs.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive.Relay
noncomputable section

variable {A B P Q : List Point} {p q x y u v : Point} {d r : Nat}

theorem Growth.stay (h : Growth p d B) (hp : p∈P)
    (hc : ∀ z∈B, z∈P ∨ z∈Q) (he : ∀ y∈P, ∀ x∈Q, ¬Near y x d) : B⊆P := by
  induction h with
  | start => simpa
  | @step B x y _ _ hy hl ih =>
    have hs := ih (fun z hz => hc z (List.mem_cons_of_mem _ hz))
    intro z hz
    rcases hc z hz with hw|hw
    · exact hw
    rcases List.mem_cons.mp hz with rfl|hz
    · exact (he y (hs hy) _ hw hl).elim
    · exact hs hz

theorem Growth.network (h : Growth p d B) : Network B d := by
  intro P Q ha hl hr
  apply Classical.byContradiction
  intro hn
  have he : ∀ u∈P, ∀ v∈Q, ¬Near u v d := fun u hu v hv ht => hn ⟨u,hu,v,hv,ht⟩
  rcases (ha.cover p).mp h.seed with hp|hp
  · have ht := h.stay hp (fun z hz => (ha.cover z).mp hz) he
    exact Nat.not_lt_of_ge (h.length_le ht) hl
  · have ht := h.stay hp (fun z hz => (ha.symm.cover z).mp hz)
      (fun v hv u hu ht => he u hu v hv ht.symm)
    exact Nat.not_lt_of_ge (h.length_le ht) hr

theorem Near.taxi (h : Near p q d) :
    (q.1-p.1).natAbs+(q.2-p.2).natAbs≤d := by
  unfold Near weight at h
  omega

private theorem bridge (f : Point → Int) (hy : y∈B)
    (hu : u∈x::B) (hv : v∈x::B) :
    ∃ s∈B, ∃ t∈B, f u-f v≤f s-f t+↑(f x-f y).natAbs := by
  rcases List.mem_cons.mp hu with rfl|ha <;> rcases List.mem_cons.mp hv with rfl|hb
  · exact ⟨y,hy,y,hy,by omega⟩
  · exact ⟨y,hy,v,hb,by omega⟩
  · exact ⟨u,ha,y,hy,by omega⟩
  · exact ⟨u,ha,v,hb,by omega⟩

theorem Growth.spans (h : Growth p d B) (hx : x∈B) (hy : y∈B) (hu : u∈B) (hv : v∈B) :
    x.1-y.1 ≤ ↑((B.length-1)*((d+1)/2)) ∧
    u.2-v.2 ≤ ↑((B.length-1)*((d+1)/2)) ∧
    x.1-y.1+(u.2-v.2) ≤ ↑((B.length-1)*d) := by
  induction h generalizing x y u v with
  | start =>
    simp only [List.mem_singleton] at hx hy hu hv
    simp [hx,hy,hu,hv]
  | @step B z w _ _ hw hl ih =>
    obtain ⟨q,hq,r,hr,h₁⟩ := bridge (fun p => p.1) hw hx hy
    obtain ⟨s,hs,t,ht,h₂⟩ := bridge (fun p => p.2) hw hu hv
    have hc := ih hq hr hs ht
    have hu := hl.box
    have hv := hl.symm.box
    have he := hl.taxi
    have hh (n : Nat) : ((z::B).length-1)*n=(B.length-1)*n+n := by
      have := List.length_pos_of_mem hw
      rw [List.length_cons,Nat.add_sub_cancel,←Nat.succ_mul,
        show (B.length-1).succ=B.length by omega]
    rw [hh,hh]
    omega

theorem Network.spans (h : Network A d) (hx : x∈A) (hy : y∈A) (hu : u∈A) (hv : v∈A) :
    x.1-y.1 ≤ ↑((A.length-1)*((d+1)/2)) ∧
    u.2-v.2 ≤ ↑((A.length-1)*((d+1)/2)) ∧
    x.1-y.1+(u.2-v.2) ≤ ↑((A.length-1)*d) := by
  obtain ⟨B,hg,hl,he⟩ := h.order hx
  rw [←hl]
  exact hg.spans ((he _).mp hx) ((he _).mp hy) ((he _).mp hu) ((he _).mp hv)

end
end LangtonsAnt.RangePower.Root.Adaptive.Relay
