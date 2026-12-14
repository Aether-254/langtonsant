import LowSixteen
import LowFive

/-!
## A window-sensitive cluster

Keep an arbitrary side condition on the selected times. Once the finite
window stabilizes, charge the marks really inside it, not the window size.
-/
namespace LangtonsAnt.LowBlack.AtWindow

variable {s : State} {k j : Nat} {B : Nat → Prop} {xs : List Point}

/- Predicate-preserving version of the maximal-core extraction in LowSnapshots. -/
private theorem extract (p : Point) (d : Direction)
    (m : Nat) (P : Nat → Prop) (hp : Cofinal P) (hb₀ : ∀ n, P n → B n)
    (hs : ∀ n, P n → Few (run s n) k)
    (hq : ∀ n, P n → (run s n).pos = p ∧ (run s n).dir = d)
    (xs : List Point) (hd : xs.Nodup) (hb : ∀ n, P n → ∀ q ∈ xs, (run s n).board q = true)
    (hm : k < xs.length+m) : ∃ c : Cluster s k, ∀ n, c.sel n → B n := by
  induction m generalizing P xs with
  | zero =>
    obtain ⟨n,_,hn⟩ := hp 0
    obtain ⟨ys,hy,hc⟩ := hs n hn
    have hsub : xs ⊆ ys := fun q h => hc q (hb n hn q h)
    have := hd.length_le_of_subset hsub
    omega
  | succ m ih =>
    by_cases h : ∃ q, q ∉ xs ∧ Cofinal (fun n => P n ∧ (run s n).board q = true)
    · obtain ⟨q,hq',ht⟩ := h
      refine ih _ ht (fun n hn => hb₀ n hn.1) (fun n hn => hs n hn.1) (fun n hn => hq n hn.1)
        (q::xs) (List.nodup_cons.mpr ⟨hq',hd⟩) ?_ (by rw [List.length_cons];omega)
      intro n hn r hr
      rcases List.mem_cons.mp hr with rfl | he
      · exact hn.2
      · exact hb n hn.1 r he
    · exact ⟨⟨P,p,d,xs,hp,hs,hq,hd,hb,fun q hn ht => h ⟨q,hn,ht⟩⟩,hb₀⟩

theorem selected (hf : FiniteSupport s.board)
    (h : Cofinal B) (hs : ∀ n, B n → Few (run s n) k) :
    ∃ c : Cluster s k, ∀ n, c.sel n → B n := by
  obtain ⟨R,hR⟩ := bounded_heads hf k
  obtain ⟨p,hp⟩ := h.finite (fun n => (run s n).pos) _ (fun n hn => hR n (hs n hn))
  obtain ⟨d,hd⟩ := hp.finite (fun n => (run s n).dir) [.north,.east,.south,.west]
    (by intro n _;cases (run s n).dir <;> simp)
  exact extract p d (k+1) _ hd (fun _ hn => hn.1.1) (fun n hn => hs n hn.1.1) (fun _ hn => ⟨hn.1.2,hn.2⟩)
    [] List.nodup_nil (by simp) (by simp)

def SparseAt (xs : List Point) (j : Nat) (v : State) : Prop :=
  ∃ ys : List Point, ys.length ≤ j ∧ ∀ p, p ∉ xs → v.board p = true → p ∈ ys

def inside (xs ps : List Point) := ps.filter (fun p => decide (p ∈ xs))
def added (xs ps : List Point) := ps.filter (fun p => decide (p ∉ xs))

theorem partition (xs ps : List Point) :
    (inside xs ps).length + (added xs ps).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold inside added at *
    by_cases h : p ∈ xs <;> simp [h] at ih ⊢ <;> omega

theorem trimmed (h : Cofinal B) (hs : ∀ n, B n → SparseAt xs j (run s n)) :
    ∃ k, ∃ c : Cluster s k, (∀ n, c.sel n → B n) ∧
      k = (inside xs c.marks).length+j ∧ (added xs c.marks).length+16 ≤ j := by
  have hz (n) (hn : B n) : Few (run s n) (xs.length+j) := by
    obtain ⟨ys,hy,ht⟩ := hs n hn
    refine ⟨xs++ys,by rw [List.length_append];omega,fun p hp => ?_⟩
    by_cases hh : p ∈ xs
    · exact List.mem_append_left _ hh
    · exact List.mem_append_right _ (ht p hh hp)
  obtain ⟨n,_,hn⟩ := h 0
  obtain ⟨c,hc⟩ := selected (finite_of_few (hz n hn)) h hz
  obtain ⟨U,hU⟩ := c.stabilizes xs
  let m := (inside xs c.marks).length+j
  have ho : Cofinal (fun n => c.sel n ∧ U ≤ n) := by
    intro T
    obtain ⟨r,hr,ht⟩ := c.often (T+U)
    exact ⟨r,by omega,ht,by omega⟩
  have hm (r) (hr : c.sel r ∧ U ≤ r) : Few (run s r) m := by
    obtain ⟨ys,hy,ht⟩ := hs r (hc r hr.1)
    refine ⟨inside xs c.marks++ys,by rw [List.length_append];unfold m;omega,fun p hp => ?_⟩
    by_cases hh : p ∈ xs
    · rw [hU r hr.2 hr.1 p hh] at hp
      exact List.mem_append_left _ (List.mem_filter.mpr ⟨of_decide_eq_true hp,decide_eq_true hh⟩)
    · exact List.mem_append_right _ (ht p hh hp)
  let d : Cluster s m :=
    ⟨_,c.pos,c.dir,c.marks,ho,hm,fun r hr => c.pose r hr.1,c.unique,
      fun r hr => c.marked r hr.1,fun p hp hx => c.full p hp (by
        intro T
        obtain ⟨r,hr,ht,hh⟩ := hx T
        exact ⟨r,hr,ht.1,hh⟩)⟩
  refine ⟨m,d,fun r hr => hc r hr.1,rfl,?_⟩
  have hu : c.marks.length + 16 ≤ (inside xs c.marks).length+j := d.excess_sixteen
  change (added xs c.marks).length+16 ≤ j
  have := partition xs c.marks
  omega

end LangtonsAnt.LowBlack.AtWindow
