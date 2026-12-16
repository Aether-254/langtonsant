import BasinGridRidge
import BasinGridReport

/-!
# Pairs outside a prescribed finite set

The recurrent-site argument works without finite support: two
recurrent sites arbitrarily far apart on one axial line, with both
sites beyond any chosen weight cutoff. If there is no recurrent
site, the trajectory eventually avoids each prescribed finite set;
the separate eight-rate argument then applies to that tail.
-/
namespace LangtonsAnt.Basin.Grid

variable {s : State} {p : Point}

theorem Hot.separated (h : Hot s p) (B K : Int) :
    ∃ u v, Hot s u ∧ Hot s v ∧ B<weight u ∧ B<weight v ∧
      ((u.1=v.1 ∧ u.2+K<v.2) ∨ (u.2=v.2 ∧ u.1+K<v.1)) := by
  rcases h.dichotomy with ⟨x,hx⟩|⟨y,hy⟩
  · obtain ⟨y,hh,hu⟩ := hx (B-x)
    obtain ⟨z,hz,hv⟩ := hx (max (B-x) (y+K))
    exact ⟨_,_,hu,hv,by simp only [weight];omega,by simp only [weight];omega,
      .inl ⟨rfl,by dsimp;omega⟩⟩
  · let x := B-y+1
    let z := max x (x+K+1)
    exact ⟨_,_,(hy x).1,(hy z).1,by simp only [weight,x];omega,
      by simp only [weight,z,x];omega,.inr ⟨rfl,by dsimp only [z];omega⟩⟩

theorem bound (F : List Point) : ∃ B, ∀ p∈F, weight p≤B := by
  induction F with
  | nil => exact ⟨0,by simp⟩
  | cons p F ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨max (weight p) B,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hf
    · omega
    · have := hB _ hf;omega

theorem Hot.outside (h : Hot s p) (F : List Point) (T : Nat) :
    ∃ i j, T≤i ∧ i<j ∧ (run s i).pos∉F ∧ (run s j).pos∉F ∧
      Wide (run s i).pos (run s j).pos := by
  obtain ⟨B,hB⟩ := bound F
  obtain ⟨u,v,hu,hv,h₁,h₂,hh⟩ := h.separated B 7
  obtain ⟨i,hi,he⟩ := hu T
  obtain ⟨j,hj,hf⟩ := hv (i+1)
  refine ⟨i,j,hi,hj,?_⟩
  dsimp only at he hf
  rw [he,hf]
  exact ⟨fun hm => by have := hB _ hm;omega,fun hm => by have := hB _ hm;omega,
    by unfold Wide;omega⟩

theorem outside (o : Oct.Checked) (hf : FiniteSupport s.board)
    (F : List Point) (T : Nat) :
    ∃ i j, T≤i ∧ i<j ∧ (run s i).pos∉F ∧ (run s j).pos∉F ∧
      Wide (run s i).pos (run s j).pos := by
  by_cases hr : ∃ p, Hot s p
  · obtain ⟨p,hp⟩ := hr
    exact hp.outside F T
  obtain ⟨N,hN⟩ := recurrent_tail (fun i => (run s i).pos) F
  obtain ⟨i,j,hi,hj,hh⟩ := after o hf (max N T)
  exact ⟨i,j,by omega,hj,fun hm => hr ⟨_,hN i (by omega) hm⟩,
    fun hm => hr ⟨_,hN j (by omega) hm⟩,hh⟩

end LangtonsAnt.Basin.Grid
