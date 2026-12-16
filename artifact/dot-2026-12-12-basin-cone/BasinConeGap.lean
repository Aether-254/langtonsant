import BasinConeCeiling
import BasinGridRemote
import BP162SharpWidth

/-!
# Axial gaps of at least nine, reduced to one local step law

No highway claim, no eventual periodicity and no assumption that
individual positions are transient. In the recurrent case the
outside-finite-set result follows directly from the recurrent-site
dichotomy and does not need either the law or finite support.
-/
namespace LangtonsAnt.Basin.Cone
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
  obtain ⟨n,hn,hh⟩ := WhiteBarrier.escapes_ten_levels _ (finiteSupport_rotate hs a) B T
  rw [rotate_run] at hh
  have := ht n hn
  simp only [rotateState,eq] at hh this
  omega

theorem Law.some_pair (l : Law) (hf : FiniteSupport s.board) :
    ∃ i j, i<j ∧ Pair (run s i).pos (run s j).pos := by
  apply Classical.byContradiction
  intro hn
  apply l.reject hf
  intro i j hu
  by_cases hi : i<j
  · exact hn ⟨i,j,hi,hu⟩
  by_cases he : i=j
  · subst j;unfold Pair at hu;omega
  exact hn ⟨j,i,by omega,by unfold Pair at *;omega⟩

theorem Law.after (l : Law) (hf : FiniteSupport s.board) (T : Nat) :
    ∃ i j, T≤i ∧ i<j ∧ Pair (run s i).pos (run s j).pos := by
  obtain ⟨i,j,hi,hj⟩ := l.some_pair (finiteSupport_run _ hf T)
  exact ⟨T+i,T+j,by omega,by omega,by rw [run_add,run_add];exact hj⟩

theorem Law.outside (l : Law) (hf : FiniteSupport s.board) (F : List Point) (T : Nat) :
    ∃ i j, T≤i ∧ i<j ∧ (run s i).pos∉F ∧ (run s j).pos∉F ∧
      Pair (run s i).pos (run s j).pos := by
  by_cases hr : ∃ p, Hot s p
  · obtain ⟨p,hp⟩ := hr
    obtain ⟨B,hB⟩ := Grid.bound F
    obtain ⟨u,v,hu,hv,h₁,h₂,hh⟩ := hp.separated B 8
    obtain ⟨i,hi,he⟩ := hu T
    obtain ⟨j,hj,hj'⟩ := hv (i+1)
    refine ⟨i,j,hi,hj,?_⟩
    dsimp only at he hj'
    rw [he,hj']
    exact ⟨fun hm => by have := hB _ hm;omega,fun hm => by have := hB _ hm;omega,
      by unfold Pair;omega⟩
  obtain ⟨N,hN⟩ := recurrent_tail (fun i => (run s i).pos) F
  obtain ⟨i,j,hi,hj,hh⟩ := l.after hf (max N T)
  exact ⟨i,j,by omega,hj,fun hm => hr ⟨_,hN i (by omega) hm⟩,
    fun hm => hr ⟨_,hN j (by omega) hm⟩,hh⟩

end LangtonsAnt.Basin.Cone
