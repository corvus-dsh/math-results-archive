import Lake
open Lake DSL

package mathResultsArchive where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

@[default_target]
lean_lib Archive where
  roots := #[`Archive]
