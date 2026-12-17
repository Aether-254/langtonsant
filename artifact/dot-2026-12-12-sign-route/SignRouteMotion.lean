import SignRouteRadius

/-!
# Physical translation prevents sublinear retention

This direction has no supply or stability hypothesis. The signed
coordinate projection is selected from the actual translation vector.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route

open Age Bilateral Bilateral.Trim Bilateral.Active LangtonsAnt.Onset.Cost

variable {s : State} {P T A D B a b i j m t K : Nat} {xs : List Nat}

variable {v : Point}

theorem projection (h : HighwayFrom s T P v) (hp : 0<P) (o : Point) :
    ∃ f : Nat → Int, (∀ i, f i≤(radius o (site s i) : Int)) ∧
      ∀ i, T≤i → f i+1≤f (i+P) := by
  have hn := h.drift_ne_zero hp
  have he : v.1≠0 ∨ v.2≠0 := by
    by_cases hx : v.1=0
    · exact .inr (fun hy => hn (Prod.ext hx hy))
    exact .inl hx
  rcases he with hx|hy
  · by_cases hg : 0<v.1
    · refine ⟨fun i => (site s i).1-o.1,?_,?_⟩
      · intro i;dsimp only;unfold radius;omega
      intro i hi;dsimp only [site];rw [(h i hi).1];dsimp;omega
    refine ⟨fun i => o.1-(site s i).1,?_,?_⟩
    · intro i;dsimp only;unfold radius;omega
    intro i hi;dsimp only [site];rw [(h i hi).1];dsimp;omega
  by_cases hg : 0<v.2
  · refine ⟨fun i => (site s i).2-o.2,?_,?_⟩
    · intro i;dsimp only;unfold radius;omega
    intro i hi;dsimp only [site];rw [(h i hi).1];dsimp;omega
  refine ⟨fun i => o.2-(site s i).2,?_,?_⟩
  · intro i;dsimp only;unfold radius;omega
  intro i hi;dsimp only [site];rw [(h i hi).1];dsimp;omega

theorem translates (h : HighwayFrom s T P v) (hp : 0<P) (o : Point) : Escapes s o := by
  obtain ⟨f,hf,hg⟩ := projection h hp o
  have hs : ∀ k : Nat, f T+k≤f (T+k*P) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hm := hg (T+k*P) (by omega)
      rw [Nat.succ_mul,←Nat.add_assoc]
      omega
  refine ⟨(P+1)*2,?_⟩
  intro L
  let k := L+T+2*(f T).natAbs+1
  have hl : L<k := by unfold k; omega
  have ht : T≤k := by unfold k; omega
  have hh : 2*(f T).natAbs<k := by unfold k; omega
  have hm : k≤k*P := by simpa using Nat.mul_le_mul_left k hp
  refine ⟨T+k*P,by omega,?_⟩
  have hq : k<2*radius o (site s (T+k*P)) := by
    have := hs k
    have := hf (T+k*P)
    omega
  rw [Nat.mul_assoc]
  apply Nat.lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left hq (Nat.succ_pos P))
  rw [Nat.succ_mul P k,Nat.mul_comm P]
  omega

theorem motion (h : HighwayFrom s T P v) (hp : 0<P) : ¬Slow s :=
  (translates h hp (site s 0)).peaks.not_slow

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route
