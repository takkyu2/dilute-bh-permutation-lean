module

public import Gas.DetTail
public import Gas.CubicResistance

/-!
# Directed bundles and local degrees on the two-layer cube
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Topology BH
namespace Dilute.Route

variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
variable {n : ℕ} {π : Equiv.Perm α} {K : Finset α} {i j : α} {m d r : ℝ}

structure Grid (α V : Type) (n : ℕ) where
  c : α → V
  A : Site n → V
  B : Site n → V
  ai : Function.Injective A
  bi : Function.Injective B
  sep : ∀ x y, B x ≠ A y

def link (x y : Site n) := y = x ∨ ∃ a, y = x + step n a

namespace Grid
variable (G : Grid α V n)

def rest := univ.filter fun i => G.c i ≠ G.A 0
def active := (univ.image G.A ∪ univ.image G.B).erase (G.A 0)
def bundle (π : Equiv.Perm α) (x y : Site n) :=
  univ.filter fun i => G.c i = G.A x ∧ G.c (π i) = G.B y
def size (v : V) := ((pool G.c univ v).card:ℝ)

structure Supply (π : Equiv.Perm α) (m d : ℝ) : Prop where
  lower : ∀ x y, link x y → m ≤ ((G.bundle π x y).card:ℝ)
  upper : ∀ v ∈ G.active, G.size v ≤ d

omit [DecidableEq α] [Fintype V] in
theorem in_rest : i ∈ G.rest ↔ G.c i ≠ G.A 0 := by simp [rest]

omit [Fintype α] [DecidableEq α] [Fintype V] in
theorem B_active (y : Site n) : G.B y ∈ G.active :=
  mem_erase.mpr ⟨G.sep _ _,mem_union_right _ (mem_image_of_mem _ (mem_univ _))⟩

omit [Fintype α] [DecidableEq α] [Fintype V] in
theorem active_cases {v : V} (hv : v ∈ G.active) :
    (∃ x, G.A x = v) ∨ ∃ y, G.B y = v := by
  simpa using (mem_erase.mp hv).2

omit [Fintype α] [DecidableEq α] [Fintype V] in
theorem active_card : (G.active.card:ℝ) ≤ 2 * volume n := by
  rw [two_mul,volume,← Nat.cast_add,Nat.cast_le,active]
  apply card_erase_le.trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (card_image_le.trans_eq (card_univ)) (card_image_le.trans_eq card_univ)

omit [DecidableEq α] [Fintype V] in
theorem in_bundle {x y : Site n} :
    i ∈ G.bundle π x y ↔ G.c i = G.A x ∧ G.c (π i) = G.B y := by simp [bundle]

omit [Fintype V] in
theorem retain (hs : K ⊆ G.rest) (hr : 0 ≤ r) (hk : Safe G.c G.active r K)
    (x y : Site n) (π : Equiv.Perm α) :
    ((G.bundle π x y).card:ℝ) ≤ ((G.bundle π x y \ K).card:ℝ) + r := by
  have hh : ((pool G.c K (G.A x)).card:ℝ) ≤ r := by
    by_cases h : G.A x = G.A 0
    · have he : pool G.c K (G.A x) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨hi,hc⟩ := (in_pool _ _).mp hi
        exact G.in_rest.mp (hs hi) (hc.trans h)
      simpa [he] using hr
    exact (hk _ (mem_erase.mpr ⟨h,mem_union_left _ (mem_image_of_mem _ (mem_univ _))⟩)).le
  have ht : G.bundle π x y ∩ K ⊆ pool G.c K (G.A x) := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_inter.mp hi
    exact (in_pool _ _).mpr ⟨he,(G.in_bundle.mp hi).1⟩
  have hu := add_le_add (le_refl (#(G.bundle π x y \ K):ℝ)) ((Nat.cast_le.mpr (card_le_card ht)).trans hh)
  rwa [← Nat.cast_add,card_sdiff_add_card_inter] at hu

variable {G}
omit [DecidableEq α] [Fintype V] in
theorem Supply.min_size (h : G.Supply π m d) {v : V} (hv : v ∈ G.active) :
    m ≤ G.size v := by
  rcases G.active_cases hv with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact (h.lower x x (Or.inl rfl)).trans (Nat.cast_le.mpr (card_le_card fun i hi =>
      (in_pool _ _).mpr ⟨mem_univ _,(G.in_bundle.mp hi).1⟩))
  apply (h.lower x x (Or.inl rfl)).trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn π _ π.injective.injOn
  exact fun i hi => (in_pool _ _).mpr ⟨mem_univ _,(G.in_bundle.mp hi).2⟩

omit [Fintype V] in
theorem Supply.remaining (h : G.Supply π m d) (hr : r < m) (hk : Safe G.c G.active r K)
    {v : V} (hv : v ∈ G.active) : 0 < ((pool G.c (G.rest \ K) v).card:ℝ) := by
  have he : pool G.c univ v \ pool G.c K v ⊆ pool G.c (G.rest \ K) v := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    obtain ⟨_,hc⟩ := (in_pool _ _).mp h1
    exact (in_pool _ _).mpr ⟨mem_sdiff.mpr ⟨G.in_rest.mpr (hc ▸ (mem_erase.mp hv).1),
      fun hh => h2 ((in_pool _ _).mpr ⟨hh,hc⟩)⟩,hc⟩
  apply Nat.cast_pos.mpr
  apply card_pos.mpr
  apply Nonempty.mono he
  exact sdiff_nonempty.mpr fun hu => (hk _ hv).not_ge
    ((hr.le.trans (h.min_size hv)).trans (Nat.cast_le.mpr (card_le_card hu)))

end Grid

end Dilute.Route
