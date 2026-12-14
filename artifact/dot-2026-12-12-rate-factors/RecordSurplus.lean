import RecordFactor

/-!
# A diverging surplus over the linear factor bound

An occurrence of 0^n1 gives n distinct n-factors with first bit zero.
Each extra exact gap gives one more factor starting with one, once n
is large enough to see the next one. The argument applies afresh to
every suffix of a nontranslating run.
-/
namespace LangtonsAnt.FinitePassage.Span

variable {s : State} {a b c d : Int} {T n : Nat}

private theorem zero_starts (h : InkRectangle s a b c d) (hn : ¬PeriodicTail s) (T n : Nat) :
    ∃ ws : List (List Bool), ws.Nodup ∧ ws.length=n ∧
      ∀ w∈ws, ∃ t≥T, factor s a b c d t n=w ∧ record s a b c d t=false ∧ 0<n := by
  obtain ⟨u,hu,hz,he⟩ := zero_then_record h hn T n
  let f := fun i => factor s a b c d (u+i) n
  have hd : (List.range n).Pairwise (fun i j => f i≠f j) := by
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj hlt heq
    have hj' := List.mem_range.mp hj
    have hm := factor_eq.mp heq (n-j) (by omega)
    rw [Nat.add_assoc u i,show u+j+(n-j)=u+n by omega,hz _ (by omega),he] at hm
    contradiction
  refine ⟨(List.range n).map f, List.nodup_iff_pairwise_ne.mpr (hd.map f (fun _ _ h => h)),
    by simp,?_⟩
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  have ht := List.mem_range.mp hi
  exact ⟨u+i,by omega,rfl,hz _ ht,by omega⟩

private theorem add_starts (h : InkRectangle s a b c d) (hn : ¬PeriodicTail s)
    {ws : List (List Bool)} (hd : ws.Nodup)
    (hp : ∀ w∈ws, ∃ t≥T, factor s a b c d t n=w ∧ record s a b c d t=true) :
    HasFactors s a b c d T n (n+ws.length) := by
  obtain ⟨zs,hz,hl,hg⟩ := zero_starts h hn T n
  refine ⟨zs++ws,List.nodup_append.mpr ⟨hz,hd,?_⟩,by rw [List.length_append,hl],?_⟩
  · intro x hx y hy he
    obtain ⟨t,_,rfl,h0,hn⟩ := hg x hx
    obtain ⟨u,_,rfl,h1⟩ := hp y hy
    have hm := factor_eq.mp he 0 hn
    simp only [Nat.add_zero,h0,h1] at hm
    contradiction
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨t,ht,hf,_⟩ := hg x hx
      exact ⟨t,ht,hf⟩
    obtain ⟨t,ht,hf,_⟩ := hp x hx
    exact ⟨t,ht,hf⟩

/-- Each factor starts with a record and sees a second record strictly
before offset M. The next packet member can put its second one later. -/
private theorem extra (h : InkRectangle s a b c d) (hn : ¬PeriodicTail s) (T K : Nat) :
    ∃ M, ∀ n≥M, ∃ ws : List (List Bool), ws.Nodup ∧ ws.length=K ∧
      ∀ w∈ws, ∃ t≥T, factor s a b c d t n=w ∧ record s a b c d t=true ∧
        ∃ i, 1+i<M ∧ record s a b c d (t+1+i)=true := by
  induction K with
  | zero => exact ⟨0,fun _ _ => ⟨[],by simp⟩⟩
  | succ K ih =>
    obtain ⟨M,hm⟩ := ih
    obtain ⟨t,ht,k,hk,hg⟩ := long_gap h hn T M
    refine ⟨k+2,fun n hn' => ?_⟩
    obtain ⟨ws,hd,hl,hp⟩ := hm n (by omega)
    refine ⟨factor s a b c d t n::ws,List.nodup_cons.mpr ⟨?_,hd⟩,
      by rw [List.length_cons,hl],?_⟩
    · intro he
      obtain ⟨u,_,hf,_,i,hi,h1⟩ := hp _ he
      have hm := factor_eq.mp hf (1+i) (by omega)
      rw [←Nat.add_assoc,←Nat.add_assoc,h1,hg.silent i (by omega)] at hm
      contradiction
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact ⟨t,ht,rfl,hg.left,k,by omega,hg.right⟩
      obtain ⟨u,hu,hf,hr,i,hi,hs⟩ := hp _ hw
      exact ⟨u,hu,hf,hr,i,by omega,hs⟩

theorem linear_plus_one (h : InkRectangle s a b c d) (hn : ¬PeriodicTail s) (T n : Nat) :
    HasFactors s a b c d T n (n+1) := by
  obtain ⟨t,ht,he⟩ := later_record s a b c d T
  apply add_starts h hn (ws:=[factor s a b c d t n]) (by simp)
  intro w hw
  rw [List.mem_singleton.mp hw]
  exact ⟨t,ht,rfl,he⟩

theorem diverging_surplus (h : InkRectangle s a b c d) (hn : ¬PeriodicTail s) (T K : Nat) :
    ∃ M, ∀ n≥M, HasFactors s a b c d T n (n+K) := by
  obtain ⟨M,hm⟩ := extra h hn T K
  refine ⟨M,fun n hn' => ?_⟩
  obtain ⟨ws,hd,hl,hp⟩ := hm n hn'
  rw [←hl]
  apply add_starts h hn hd
  intro w hw
  obtain ⟨t,ht,hf,hr,_⟩ := hp w hw
  exact ⟨t,ht,hf,hr⟩

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.linear_plus_one
#print axioms LangtonsAnt.FinitePassage.Span.diverging_surplus
