import SignRoutePack

/-!
# One retention estimate for all horizons

Once an earliest permitted stamp T is fixed, every long continuation
b→t admits a directed route from some already observed query p∈[T,b].
In particular, b=T forces p=T. No positive retention fraction survives.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route

open Age Bilateral Bilateral.Trim Bilateral.Active LangtonsAnt.Onset.Cost

variable {s : State} {P T A D B a b i j m t K : Nat} {xs : List Nat}

def Light (s : State) (T b t K k : Nat) :=
  ∃ p xs, T≤p ∧ p≤b ∧ Trace s p t xs ∧ K*xs.length≤t-b+k

theorem affine (h : Back s T A D B) (hb : B≤b)
    (hp : 0<A+D) (hk : K*(D-2)≤A+D) (ht : T≤t) :
    Light s T b t K (K*(D-2)) := by
  let q := A+D
  let m := (t-b)/q
  have hq : 0<q := hp
  have hm : t-b≤(m+1)*q := by
    have hu := Nat.mod_add_div (t-b) q
    have hv := Nat.mod_lt (t-b) hq
    rw [Nat.succ_mul,Nat.mul_comm m]
    unfold m
    omega
  obtain ⟨p,xs,hp',hb',hx,hl⟩ := pack h hb (m+1) ht
    (show t≤b+(m+1)*q by omega)
  refine ⟨p,xs,hp',hb',hx,Nat.le_trans (Nat.mul_le_mul_left K hl) ?_⟩
  rw [Nat.succ_mul,Nat.mul_add,Nat.mul_left_comm K m]
  have hn : m*q≤t-b := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le _ _
  exact Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_left m hk) hn) _

theorem late (h : FrequentOld s P D) (T K : Nat) :
    ∃ B, T≤B ∧ ∀ b, B≤b → ∀ t, T≤t → Light s T b t K (K*(D-2)) := by
  obtain ⟨B,hb,hh⟩ := back h T (K*(D-2)+1)
  exact ⟨B,hb,fun _ hl _ ht => affine hh hl (by omega) (by omega) ht⟩

theorem Light.weaken {k l : Nat} (h : Light s T b t K k) (hl : k≤l) :
    Light s T b t K l := by
  obtain ⟨p,xs,hp,hb,hx,hh⟩ := h
  exact ⟨p,xs,hp,hb,hx,by omega⟩

theorem Light.prepend {k : Nat} (h : Light s T B t K k) (hb : T≤b) (he : b≤B) :
    Light s T b t K (K*(B-b)+k) := by
  obtain ⟨p,xs,hp,hp',hx,hh⟩ := h
  by_cases hu : p≤b
  · exact ⟨p,xs,hp,hu,hx,by omega⟩
  have hv : b≤p := by omega
  refine ⟨b,_,hb,Nat.le_refl _,(between s hv).append hx,?_⟩
  rw [List.length_append,size,Nat.mul_add]
  have := Nat.mul_le_mul_left K (show p-b≤B-b by omega)
  omega

theorem uniform (h : FrequentOld s P D) (T K : Nat) :
    ∃ R, ∀ b t, T≤b → b≤t → Light s T b t K R := by
  obtain ⟨B,_,hh⟩ := late h T K
  refine ⟨K*B+K*(D-2),?_⟩
  intro b t hb ht
  by_cases hv : B≤b
  · exact (hh b hv t (by omega)).weaken (by omega)
  have hu := (hh B (Nat.le_refl _) t (by omega)).prepend hb (by omega)
  exact hu.weaken (Nat.add_le_add_right (Nat.mul_le_mul_left K (Nat.sub_le B b)) _)

def Slow (s : State) :=
  ∀ T K, ∃ L, ∀ b t, T≤b → b+L≤t → Light s T b t K 0

theorem slow (h : FrequentOld s P D) : Slow s := by
  intro T K
  obtain ⟨R,hh⟩ := uniform h T (2*K)
  refine ⟨R,?_⟩
  intro b t hb ht
  obtain ⟨p,xs,hp,hp',hx,hl⟩ := hh b t hb (by omega)
  rw [Nat.mul_assoc] at hl
  exact ⟨p,xs,hp,hp',hx,by omega⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route
