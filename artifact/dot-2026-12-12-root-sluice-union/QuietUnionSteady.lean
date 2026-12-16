import QuietUnionFlow

/-!
# Interpolating a hue between observations without a query

A view covers a hue if every difference in that hue is selected.
The other three hues need not be fully observed. From such a
view the rank union is exact for this hue until the first query
of the hue, and similarly going backwards.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankUnion
open RangePower.Root.Phase (Hue hue part total)
open RankClip (over)
open XorArea (support support_mem)
noncomputable section

def mass (s : State) (C : Hue) (i : Nat) := (part C (support s i)).length

def Covers (s : State) (E : List View) (C : Hue) (a : Nat) :=
  ∃ e∈E, e.time=a ∧ part C (support s a)⊆part C e.sites

def Clear (s : State) (C : Hue) (a z : Nat) :=
  ∀ t, a≤t → t<z → hue (run s t).pos≠C

variable {s : State} {E : List View} {e : View} {C : Hue} {a z i : Nat}

theorem bounded (h : Valid s E) (C : Hue) (i : Nat) : load s E C i≤mass s C i := by
  apply Nat.le_trans (grouped h C i)
  have hd : (HueArea.changes s (part C (pool E)) i).Nodup :=
    ((nodup E).filter _).filter _
  apply hd.length_le_of_subset
  intro p hp
  obtain ⟨hm,hc⟩ := HueArea.member.mp hp
  exact List.mem_filter.mpr ⟨support_mem.mpr hc,(List.mem_filter.mp hm).2⟩

theorem center (h : Sound s e) (C : Hue) :
    piece s e C e.time=count e C := by
  have ht (k : Nat) (hm : k≤count e C) :
      over (fun j => RankClip.pulse e.time (RankClip.phase s C)
        (RankArea.height s e.time (part C e.sites) j) e.time) k=k := by
    apply full_stack
    intro j hj hk
    obtain ⟨⟨_,hh⟩,_⟩ := RankClip.each h.1 h.2 C hj (Nat.le_trans hk hm)
    have := RankClip.endpoints hh
    exact ite_eq_left ⟨by omega,by omega⟩
  exact ht _ (Nat.le_refl _)

theorem observed (h : Valid s E) (hc : Covers s E C a) :
    load s E C a=mass s C a := by
  obtain ⟨e,he,rfl,hx⟩ := hc
  have hd : (part C (support s e.time)).Nodup := (XorArea.nodup _ _).filter _
  have ht := lower_piece h he C e.time
  rw [center (h _ he)] at ht
  exact Nat.le_antisymm (bounded h _ _) (Nat.le_trans (hd.length_le_of_subset hx) ht)

theorem stays (h : Valid s E) (ha : a≤z) (hc : Clear s C a z) :
    load s E C a=load s E C z := by
  induction z with
  | zero => rw [show a=0 by omega]
  | succ z ih =>
    by_cases he : a=z+1
    · rw [he]
    have hz : a≤z := by omega
    exact (ih hz (fun t ht hu => hc t ht (by omega))).trans (frozen h C z (hc z hz (by omega)))

theorem static (ha : a≤z) (hc : Clear s C a z) {p : Point} (hp : hue p=C) :
    (run s a).board p=(run s z).board p := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨t,ht,hu,rfl⟩ := HueArea.contact ha hn
  exact hc t ht hu hp

theorem steady (ha : a≤z) (hc : Clear s C a z) : mass s C a=mass s C z := by
  have he (p : Point) : p∈part C (support s a) ↔ p∈part C (support s z) := by
    by_cases hp : hue p=C
    · simp [part,support_mem,hp,static ha hc hp]
    simp [part,hp]
  have hd (k : Nat) : (part C (support s k)).Nodup := (XorArea.nodup _ _).filter _
  exact Nat.le_antisymm ((hd _).length_le_of_subset (fun {_} => (he _).mp))
    ((hd _).length_le_of_subset (fun {_} => (he _).mpr))

theorem bracket (ha : a≤i) (hz : i≤z) (hd : z≤a+4) (s : State) (C : Hue) :
    Clear s C a i ∨ Clear s C i z := by
  by_cases hc : Clear s C a i
  · exact Or.inl hc
  right
  intro t ht hu he
  apply hc
  intro v hv hw hx
  have := HueArea.phase (hx.trans he.symm)
  omega

theorem interpolate (h : Valid s E) (ha : a≤i) (hz : i≤z) (hd : z≤a+4)
    (hl : Covers s E C a) (hr : Covers s E C z) :
    load s E C i=mass s C i := by
  rcases bracket ha hz hd s C with hc|hc
  · rw [←stays h ha hc,←steady ha hc,observed h hl]
  rw [stays h hz hc,steady hz hc,observed h hr]

end
end LangtonsAnt.BlackCountBound.Sluice.RankUnion
