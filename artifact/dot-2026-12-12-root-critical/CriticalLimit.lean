import CriticalMarks

/-!
# A single joint obstruction from arbitrarily long prefix tests

Both the trajectory and the monitored patch are held fixed on the
limiting side. This is convergence of finite observations. No support
condition is imposed on the limiting ant board.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive
open Phase (inside)
noncomputable section

variable {s t : State} {A B : List Point} {m a b M n : Nat}

def Tall (A : List Point) (s : State) (a b M : Nat) : Prop :=
  ∀ n≤M, b*n ≤ a*inside A s n

def Full (A : List Point) (s : State) (a b : Nat) : Prop :=
  ∀ n, b*n ≤ a*inside A s n

theorem replay_patch (hm : Match s t (probes s M))
    (hp : ∀ z∈probes s M, z∈A ↔ z∈B) (hn : n≤M) :
    inside A s n = inside B t n := by
  have hu := StripFour.replay_on_queries (n:=M) hm.1 hm.2.1 (by
    intro i hi
    exact hm.2.2 _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
  unfold inside Mouth.tally Mouth.times
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  have he : i<M := Nat.lt_of_lt_of_le (List.mem_range.mp hi) hn
  have hz := hp _ (List.mem_map.mpr ⟨i,List.mem_range.mpr he,rfl⟩)
  rw [←hu i (Nat.le_of_lt he)]
  simp [hz]

theorem compact_tall (S : Nat → State) (P : Nat → List Point)
    (hc : ∀ i, Canonical (S i)) (hm : ∀ i, (P i).length≤m)
    (h : ∀ i, Tall (P i) (S i) a b i) :
    ∃ (t : State) (A : List Point) (f : Nat → Nat),
      Canonical t ∧ A.length≤m ∧ A.Nodup ∧
      (∀ i, i≤f i) ∧ Limit (S ∘ f) t ∧ MarkLimit (P ∘ f) A ∧ Full A t a b := by
  obtain ⟨t,g,hp,hg,_,ht⟩ := compact S (p:=O) (fun i => (hc i).1)
  obtain ⟨A,e,hl,hn,he,_,ha⟩ := compact_marks (P ∘ g) (fun i => hm _)
  let f := g ∘ e
  have hf (i : Nat) : i≤f i := Nat.le_trans (he i) (hg _)
  have hs : Limit (S ∘ f) t := by
    intro W
    obtain ⟨N,hN⟩ := ht W
    exact ⟨N,fun k hk => hN _ (Nat.le_trans hk (he k))⟩
  obtain ⟨N,hN⟩ := ht []
  have hd := (hN N (Nat.le_refl _)).2.1
  refine ⟨t,A,f,⟨hp,hd.trans (hc _).2⟩,hl,hn,hf,hs,ha,?_⟩
  intro n
  obtain ⟨i,hi⟩ := hs (probes t n)
  obtain ⟨j,hj⟩ := ha (probes t n)
  let k := i+j+n
  have h₁ : i≤k := by unfold k;omega
  have h₂ : j≤k := by unfold k;omega
  rw [replay_patch (hi k h₁) (hj k h₂) (Nat.le_refl _)]
  exact h _ n (Nat.le_trans (by unfold k;omega : n≤k) (hf _))

end
end LangtonsAnt.RangePower.Root.Adaptive
