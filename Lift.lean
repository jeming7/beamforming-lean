import Field
import Height

/-! Theorem 2, geometry and exact preservation of the coherent objective at
a single elevation. A horizontal response can be any vector in the space
of azimuthal fields. All equalities are before taking any limits. -/
namespace Beamforming
open scoped InnerProductSpace
open Height
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ}

def phase (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

theorem phase_unit (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

/-- The horizontal argument u is p dot v(θ), so the horizontal wavenumber
is k cos α. This identity is pointwise in azimuth. -/
theorem factor (k α h u : ℝ) :
    phase (k * (h * Real.sin α + Real.cos α * u)) =
    phase (k * h * Real.sin α) * phase (k * Real.cos α * u) := by
  rw [show k * (h * Real.sin α + Real.cos α * u) =
      k * h * Real.sin α + k * Real.cos α * u by ring]
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

def lifted (k α : ℝ) (h : Fin n → ℝ) (g : Fin n → V) (i : Fin n) : V :=
  phase (k * h i * Real.sin α) • g i

def rephase (k α : ℝ) (h : Fin n → ℝ) (a : Fin n → ℂ) (i : Fin n) : ℂ :=
  a i * phase (k * h i * Real.sin α)

theorem phase_surjective (k α : ℝ) (h : Fin n → ℝ) :
    Function.Surjective (rephase k α h) := by
  intro a
  refine ⟨fun i => a i / phase (k * h i * Real.sin α), ?_⟩
  funext i
  apply div_mul_cancel₀
  intro hz
  have hu := phase_unit (k * h i * Real.sin α)
  simp [hz] at hu

theorem lift_error (k α χ : ℝ) (h : Fin n → ℝ) (g : Fin n → V)
    (d : V) (a : Fin n → ℂ) :
    error χ d (lifted k α h g) a = error χ d g (rephase k α h a) := by
  have hf : field (lifted k α h g) a = field g (rephase k α h a) := by
    simp only [field, lifted, rephase, mul_smul]
  simp only [error, hf, rephase, Complex.norm_mul, phase_unit, mul_one]

theorem lift_power (k α : ℝ) (h : Fin n → ℝ) (g : Fin n → V)
    (z : V) (i : Fin n) :
    power z (lifted k α h g i) = power z (g i) := by
  unfold power lifted
  rw [norm_inner_symm, inner_smul_right, Complex.norm_mul, phase_unit, one_mul, norm_inner_symm]

/-- Equality of all attainable values implies equality of the minima for
this layout, regardless of the observation measure. -/
theorem layout_values (k α χ : ℝ) (h : Fin n → ℝ) (g : Fin n → V) (d : V) :
    Set.range (error χ d (lifted k α h g)) = Set.range (error χ d g) := by
  ext r
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨rephase k α h a, (lift_error k α χ h g d a).symm⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨b,rfl⟩ := phase_surjective k α h a
    exact ⟨b,lift_error k α χ h g d b⟩

abbrev Plane := ℝ × ℝ
abbrev Slab (n : ℕ) := (Fin n → Plane) × (Fin n → ℝ)

def inSlab (D : Set Plane) (δ H : ℝ) (X : Slab n) : Prop :=
    (∀ i, X.1 i ∈ D) ∧ Realizes X.1 δ H X.2

def slabError (n : ℕ) (k α χ δ H : ℝ) (D : Set Plane) (d : V) (g : Plane → V) : ℝ :=
    optimum χ d (inSlab (n := n) D δ H)
      (fun X => lifted k α X.2 (g ∘ X.1))

theorem slab_reduction (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (k α χ H : ℝ) (D : Set Plane) (d : V) (g : Plane → V) :
    slabError n k α χ δ H D d g =
      optimum χ d (fun P : Fin n → Plane => (∀ i, P i ∈ D) ∧ minHeight P δ ≤ H)
        (fun P => g ∘ P) := by
  unfold slabError optimum
  congr 1
  ext r
  constructor
  · rintro ⟨⟨P,h⟩, ⟨hp,hh⟩, a,rfl⟩
    exact ⟨P, ⟨hp,(feasible_iff P hn hδ).mp ⟨h,hh⟩⟩,rephase k α h a,
      (lift_error k α χ h (g ∘ P) d a).symm⟩
  · rintro ⟨P, ⟨hp,hspan⟩, a,rfl⟩
    obtain ⟨h,hh⟩ := (feasible_iff P hn hδ).mpr hspan
    obtain ⟨b,rfl⟩ := phase_surjective k α h a
    exact ⟨⟨P,h⟩,⟨hp,hh⟩,b,lift_error k α χ h (g ∘ P) d b⟩

theorem full_lift (hn : 0 < n) {δ H : ℝ} (hδ : 0 < δ)
    (hH : ((n-1 : ℕ) : ℝ)*δ ≤ H) (k α χ : ℝ) (D : Set Plane)
    (d : V) (g : Plane → V) :
    slabError n k α χ δ H D d g =
      optimum χ d (fun P : Fin n → Plane => ∀ i, P i ∈ D) (fun P => g ∘ P) := by
  rw [slab_reduction hn hδ]
  have he : (fun P : Fin n → Plane => (∀ i, P i ∈ D) ∧ minHeight P δ ≤ H) =
      (fun P : Fin n → Plane => ∀ i, P i ∈ D) := by
    funext P
    exact propext (and_iff_left ((universal_bound P hn hδ).trans hH))
  rw [he]
end
end Beamforming
