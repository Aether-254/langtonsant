import WideMass

namespace LangtonsAnt.RankPorts.WideWord

/-- Pairing consecutive cuts around each eligible even-depth interior
layer reserves two extra crossings per complete pair. -/
theorem mass_gap_of_pairs (w : WideWord) (s : Bool)
    (hp : ∀ k, 0<k → k<w.span → k%2=0 →
      4≤w.cross s (k-1)+w.cross s k)
    {d n : Nat} (hd : d≤n) (hn : n≤w.span) :
    w.mass s d+(n-d)+2*((n-1)/2-d/2)≤w.mass s n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n=d
    · subst n; omega
    by_cases he' : n=d+1
    · subst n
      have h := w.cross_pos s (d:=d) (by omega)
      rw [mass_step]
      omega
    by_cases hx : n%2=0
    · obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
      have hh := ih k (by omega) (by omega) (by omega)
      have h := w.cross_pos s (d:=k) (by omega)
      rw [mass_step]
      omega
    · obtain ⟨k,rfl⟩ : ∃ k, n=k+1+1 := ⟨n-2,by omega⟩
      have hh := ih k (by omega) (by omega) (by omega)
      have h := hp (k+1) (by omega) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at h
      rw [mass_step,mass_step]
      omega

#print axioms mass_gap_of_pairs
end LangtonsAnt.RankPorts.WideWord
