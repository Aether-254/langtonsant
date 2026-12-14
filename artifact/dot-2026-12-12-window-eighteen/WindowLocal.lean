import WindowCluster

/-!
## Pointwise reduction to a bad subpattern of the actual snapshot

Given an excess bound on the good cores, every sufficiently late
violation outside a finite window exposes a non-good core. For this
time the core is obtained by retaining the entire window **plus
selected actual marks** from outside; adding arbitrary hypothetical
marks is not necessary. The support outside the retained subpattern
still pays at least sixteen.
-/
namespace LangtonsAnt.LowBlack.AtWindow

def crop (xs : List Point) (v : State) : State :=
  ⟨fun p => v.board p && decide (p ∈ xs),v.pos,v.dir⟩

def Covers (xs : List Point) (v : State) (ys : List Point) : Prop :=
  ∀ p, p ∉ xs → v.board p = true → p ∈ ys

def Exposed (P : State → Prop) (xs : List Point) (v : State) (ys : List Point) : Prop :=
  ∃ zs : List Point, zs.Nodup ∧ zs.length+16 ≤ ys.length ∧
    (∀ p ∈ zs, p ∉ xs ∧ v.board p = true ∧ p ∈ ys) ∧ ¬ P (crop (zs++xs) v)

variable {s : State} {k m n : Nat} {xs ys : List Point}

theorem restore (c : Cluster s k) (hn : c.sel n)
    (he : ∀ p ∈ xs, (run s n).board p = c.core.board p) :
    crop (added xs c.marks++xs) (run s n) = c.core := by
  have hb : (fun p => (run s n).board p && decide (p ∈ added xs c.marks++xs)) =
      (fun p => decide (p ∈ c.marks)) := by
    funext p
    by_cases hp : p ∈ xs
    · simpa [hp,Cluster.core] using he p hp
    · by_cases hm : p ∈ c.marks
      · simp [added,hp,hm,c.marked n hn p hm]
      · simp [added,hp,hm]
  unfold crop Cluster.core
  rw [hb,(c.pose n hn).1,(c.pose n hn).2]

private theorem price (c : Cluster s k) (hn : c.sel n) (hy : Covers xs (run s n) ys)
    {zs : List Point} (hd : zs.Nodup) (hl : zs.length = 16)
    (hm : ∀ p ∈ zs, p ∉ xs++c.marks ∧ (run s n).board p = true) :
    (added xs c.marks).length+16 ≤ ys.length := by
  have hh : (added xs c.marks++zs).Nodup := by
    refine List.nodup_append.mpr ⟨c.unique.filter _,hd,?_⟩
    intro p hp q hq he
    subst q
    exact (hm p hq).1 (List.mem_append_right _ (List.mem_filter.mp hp).1)
  have he : added xs c.marks++zs ⊆ ys := by
    intro p hp
    rcases List.mem_append.mp hp with ha | ha
    · obtain ⟨hb,hb'⟩ := List.mem_filter.mp ha
      exact hy _ (of_decide_eq_true hb') (c.marked n hn _ hb)
    · exact hy _ (fun hx => (hm p ha).1 (List.mem_append_left _ hx)) (hm p ha).2
  simpa only [List.length_append,hl] using hh.length_le_of_subset he

theorem expose (s : State) (xs : List Point) (P : State → Prop)
    (fee : ∀ {k} (c : Cluster s k), FiniteSupport s.board → P c.core → c.marks.length+m ≤ k) :
    ∃ T, ∀ n ≥ T, ∀ ys, Covers xs (run s n) ys → ys.length < m →
      Exposed P xs (run s n) ys := by
  let B := fun n => ∃ ys, Covers xs (run s n) ys ∧ ys.length < m ∧
    ¬ Exposed P xs (run s n) ys
  have hb : ¬ Cofinal B := by
    intro h
    obtain ⟨k,c,hc,hk,_⟩ := trimmed (xs := xs) (j := m-1) h (by
      intro n hn
      obtain ⟨ys,hy,hl,_⟩ := hn
      exact ⟨ys,by omega,hy⟩)
    obtain ⟨U,hU⟩ := c.stabilizes xs
    obtain ⟨V,hV⟩ := escaping_sixteen s (xs++c.marks)
    obtain ⟨n,hn,ht⟩ := c.often (U+V)
    obtain ⟨ys,hy,hl,hg⟩ := hc n ht
    obtain ⟨zs,hd,hz,hm⟩ := hV n (by omega)
    apply hg
    refine ⟨added xs c.marks,c.unique.filter _,price c ht hy hd hz hm,?_,?_⟩
    · intro p hp
      obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hp
      have ha : p ∉ xs := of_decide_eq_true h₂
      have he := c.marked n ht p h₁
      exact ⟨ha,he,hy _ ha he⟩
    · rw [restore c ht (hU n (by omega) ht)]
      intro he
      have hh := fee c (finite_of_few (c.small n ht)) he
      have := partition xs c.marks
      omega
  simp only [Cofinal,Classical.not_forall,not_exists,not_and] at hb
  obtain ⟨T,hT⟩ := hb
  refine ⟨T,fun n hn ys hy hl => ?_⟩
  exact Classical.byContradiction fun hh => hT n hn ⟨ys,hy,hl,hh⟩

end LangtonsAnt.LowBlack.AtWindow
