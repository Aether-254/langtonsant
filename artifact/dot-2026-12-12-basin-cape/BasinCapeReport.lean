import BasinCapeSingle
import BasinCapeStandard
import BasinGridRemote
import BP162SharpWidth

/-!
# Axial gaps of at least ten, reduced to one local step law

No highway claim, no eventual periodicity and no assumption that
individual positions are transient. In the recurrent case the
outside-finite-set result follows directly from the recurrent-site
dichotomy and does not need either the law or finite support.
-/
namespace LangtonsAnt.Basin.Cape
open Grid

variable {s : State}

theorem Law.reject (l : Law) (hf : FiniteSupport s.board) (h : Tight s) : False := by
  obtain ⟨r,he⟩ := facing s
  have hs := finiteSupport_rotate hf r
  obtain ⟨q,B,T,ht⟩ := l.band hs he (h.rotate r)
  let a : Direction := if q then .west else .north
  have eq (p : Point) : weight (rotatePoint a p)=height q p := by
    unfold a
    cases q <;> simp [weight,rotatePoint,height,sign] <;> omega
  apply ((h.rotate r).rotate a).nonstandard
  apply Twelve.Certified.span_thirteen_standard (finiteSupport_rotate hs a) B T
  intro n hn
  have hh := ht n hn
  rw [rotate_run]
  simp only [rotateState,eq] at hh ⊢
  omega

theorem Law.some_pair (l : Law) (hf : FiniteSupport s.board) :
    ∃ i j, i<j ∧ Apart 10 (run s i).pos (run s j).pos := by
  apply Classical.byContradiction
  intro hn
  apply l.reject hf
  intro i j hu
  by_cases hi : i<j
  · exact hn ⟨i,j,hi,hu⟩
  by_cases he : i=j
  · subst j;unfold Apart at hu;omega
  exact hn ⟨j,i,by omega,by unfold Apart at *;omega⟩

theorem Law.after (l : Law) (hf : FiniteSupport s.board) (T : Nat) :
    ∃ i j, T≤i ∧ i<j ∧ Apart 10 (run s i).pos (run s j).pos := by
  obtain ⟨i,j,hi,hj⟩ := l.some_pair (finiteSupport_run _ hf T)
  exact ⟨T+i,T+j,by omega,by omega,by rw [run_add,run_add];exact hj⟩

theorem Law.outside (l : Law) (hf : FiniteSupport s.board) (F : List Point) (T : Nat) :
    ∃ i j, T≤i ∧ i<j ∧ (run s i).pos∉F ∧ (run s j).pos∉F ∧
      Apart 10 (run s i).pos (run s j).pos := by
  by_cases hr : ∃ p, Hot s p
  · obtain ⟨p,hp⟩ := hr
    obtain ⟨B,hB⟩ := Grid.bound F
    obtain ⟨u,v,hu,hv,h₁,h₂,hh⟩ := hp.separated B 9
    obtain ⟨i,hi,he⟩ := hu T
    obtain ⟨j,hj,hj'⟩ := hv (i+1)
    refine ⟨i,j,hi,hj,?_⟩
    dsimp only at he hj'
    rw [he,hj']
    exact ⟨fun hm => by have := hB _ hm;omega,fun hm => by have := hB _ hm;omega,
      by unfold Apart;omega⟩
  obtain ⟨N,hN⟩ := recurrent_tail (fun i => (run s i).pos) F
  obtain ⟨i,j,hi,hj,hh⟩ := l.after hf (max N T)
  exact ⟨i,j,by omega,hj,fun hm => hr ⟨_,hN i (by omega) hm⟩,
    fun hm => hr ⟨_,hN j (by omega) hm⟩,hh⟩

def Universal (k : Nat) : Prop :=
  ∀ s : State, FiniteSupport s.board → ∀ (F : List Point) (T : Nat),
    ∃ i j, T≤i ∧ i<j ∧ (run s i).pos∉F ∧ (run s j).pos∉F ∧
      Apart k (run s i).pos (run s j).pos

theorem upper_bound {k : Nat} (h : Universal k) : k≤10 := by
  obtain ⟨s,hf,hu⟩ := upper
  obtain ⟨i,j,_,_,_,_,hp⟩ := h s hf [] 0
  have := hu i j
  unfold Apart at hp this
  omega

theorem Law.threshold (l : Law) (k : Nat) : Universal k ↔ k≤10 := by
  refine ⟨upper_bound,?_⟩
  intro hk s hf F T
  obtain ⟨i,j,hi,hj,h₁,h₂,hp⟩ := l.outside hf F T
  refine ⟨i,j,hi,hj,h₁,h₂,?_⟩
  unfold Apart at hp ⊢
  omega

theorem conditional (low : Barrier false) (high : Barrier true) (k : Nat) :
    Universal k ↔ k≤10 := Law.threshold (laws low high) k

end LangtonsAnt.Basin.Cape
